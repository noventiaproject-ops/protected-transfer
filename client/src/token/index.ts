/**
 * TypeScript client for the Noventia protected-transfer TOKEN program
 * (program/ProtectedTransfer/Token.lean), classic SPL Token only.
 *
 * Like the SOL client, this module never creates, loads or asks for a keypair. Builders take plain
 * addresses; a kit `TransactionSigner` passed for the sender is attached to its account meta.
 * The program ID is always an argument.
 *
 * Mirrors Token.lean:
 *   op 0 create  data {op u8, nonce u32 LE, bump u8, pad u8×2, amount u64, delay u64, rent u64} (32 bytes)
 *                accounts: sender (S,W), state (W), recipient, mint, senderToken (W), vaultToken (W),
 *                          system program, token program, pause account, mint list       (n >= 10)
 *                Custom(2): new creates are paused. Custom(100): the mint is not on the program's list.
 *                Custom(3): the amount is above the mint's ceiling for one vault.
 *                state = PDA([nonce u32 LE, sender], programId); `rent` funds the 168-byte state account.
 *                vaultToken must already exist: an initialized token account of `mint` owned by `state`,
 *                empty, no delegate, no close authority, not native (use getCreateVaultTokenAccountInstruction).
 *                The program reads decimals from the mint and moves `amount` with TransferChecked.
 *   op 1 cancel  data [1]  accounts: sender (S,W), state (W), mint, vaultToken (W), senderToken (W), token  (n >= 6)
 *   op 2 release data [2]  accounts: state (W), mint, vaultToken (W), recipientToken (W), sender (W), token (n >= 6)
 *   op 3 reclaim data [3]  same accounts as cancel; from releaseAt + 7 days.
 *   op 4 create by an SPL delegate, same data as op 0 with op = 4
 *                accounts: authority (S,W), owner, state (W), recipient, mint, ownerToken (W), vaultToken (W),
 *                          system program, token program, pause account, mint list       (n >= 11)
 *                state = PDA([nonce u32 LE, owner], programId) and the state records the owner as the sender.
 *                The authority signs, pays the state rent and moves the tokens as the delegate of ownerToken.
 *                Cancel and reclaim belong to the owner; the refund goes to a token account of the owner.
 * Settle (cancel/release/reclaim) pays tokens with TransferChecked, then CloseAccount on vaultToken
 * (its rent -> sender), then empties the state account into the sender.
 * Token program: TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA only. Token-2022 is rejected by the program
 * and by this client.
 */
import {
  AccountRole,
  getAddressDecoder,
  getAddressEncoder,
  getProgramDerivedAddress,
  isTransactionSigner,
  type Address,
  type Instruction,
  type TransactionSigner,
} from "@solana/kit";
import { assertRentCovers, findPauseAddress, findProgramDataAddress, OP, RECLAIM_DELAY_SECONDS, resolveDelaySeconds, SYSTEM_PROGRAM_ADDRESS, type AddressOrSigner } from "../sol/index.ts";

export const TOKEN_PROGRAM_ADDRESS = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA" as Address;
export const TOKEN_2022_PROGRAM_ADDRESS = "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb" as Address;
export const ASSOCIATED_TOKEN_PROGRAM_ADDRESS = "ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL" as Address;

/** Token.lean `tSize`. */
export const TOKEN_STATE_SIZE = 168;
/** "NOPTKT01": first 8 bytes of a live state account; zeroed on settle. */
export const TOKEN_STATE_MAGIC = new TextEncoder().encode("NOPTKT01");
export const MINT_SIZE = 82;
/** "NOVMINT1": first 8 bytes of a made mint list account. */
export const MINT_LIST_MAGIC = new TextEncoder().encode("NOVMINT1");
/** Mints.lean `mSize`: 16 bytes of header and 8 entries of 40 bytes (mint, cap as u64 LE). */
export const MINT_LIST_SIZE = 336;
export const MINT_LIST_SLOTS = 8;
/** `ProgramError::Custom(100)`: the mint is not on the program's list. Create and create by a delegate only. */
export const ERR_MINT_NOT_LISTED = 100;
/** `ProgramError::Custom(3)`: the amount is above the mint's ceiling for one vault. */
export const ERR_AMOUNT_ABOVE_MINT_CAP = 3;
export const TOKEN_ACCOUNT_SIZE = 165;

const addr = (a: AddressOrSigner): Address => (typeof a === "string" ? a : a.address);

function signerMeta(s: AddressOrSigner) {
  return typeof s !== "string" && isTransactionSigner(s)
    ? { address: addr(s), role: AccountRole.WRITABLE_SIGNER, signer: s as TransactionSigner }
    : { address: addr(s), role: AccountRole.WRITABLE_SIGNER };
}

function u32le(n: number): Uint8Array {
  if (!Number.isInteger(n) || n < 0 || n > 0xffff_ffff) throw new RangeError("nonce must be a u32");
  const b = new Uint8Array(4);
  new DataView(b.buffer).setUint32(0, n, true);
  return b;
}

function u64(n: bigint, what: string): bigint {
  if (typeof n !== "bigint" || n < 0n || n > 0xffff_ffff_ffff_ffffn) throw new RangeError(`${what} must be a u64 bigint`);
  return n;
}

function classicOnly(tokenProgram: Address | undefined) {
  if (tokenProgram !== undefined && tokenProgram !== TOKEN_PROGRAM_ADDRESS) {
    throw new Error(
      tokenProgram === TOKEN_2022_PROGRAM_ADDRESS
        ? "Token-2022 is not supported: the program accepts classic SPL Token only"
        : `token program must be ${TOKEN_PROGRAM_ADDRESS}`,
    );
  }
  return { address: TOKEN_PROGRAM_ADDRESS, role: AccountRole.READONLY };
}

/** state = PDA([nonce as u32 LE, sender], programId), exactly the seeds Token.lean signs with. */
export async function findTokenStateAddress(p: { programId: Address; sender: Address; nonce: number }): Promise<readonly [Address, number]> {
  const [state, bump] = await getProgramDerivedAddress({
    programAddress: p.programId,
    seeds: [u32le(p.nonce), getAddressEncoder().encode(p.sender)],
  });
  return [state, bump] as const;
}

/** Associated token account of `owner` for `mint` under classic SPL Token (works for off-curve owners such as the state PDA). */
export async function findAssociatedTokenAddress(p: { owner: Address; mint: Address }): Promise<Address> {
  const enc = getAddressEncoder();
  const [ata] = await getProgramDerivedAddress({
    programAddress: ASSOCIATED_TOKEN_PROGRAM_ADDRESS,
    seeds: [enc.encode(p.owner), enc.encode(TOKEN_PROGRAM_ADDRESS), enc.encode(p.mint)],
  });
  return ata;
}

/** Associated Token Account program `CreateIdempotent` (data [1]) for `owner`/`mint`; the payer signs. */
export async function getCreateAssociatedTokenAccountIdempotentInstruction(p: {
  payer: AddressOrSigner; owner: Address; mint: Address;
}): Promise<Instruction & { tokenAccount: Address }> {
  const tokenAccount = await findAssociatedTokenAddress({ owner: p.owner, mint: p.mint });
  return {
    programAddress: ASSOCIATED_TOKEN_PROGRAM_ADDRESS,
    accounts: [
      signerMeta(p.payer),
      { address: tokenAccount, role: AccountRole.WRITABLE },
      { address: p.owner, role: AccountRole.READONLY },
      { address: p.mint, role: AccountRole.READONLY },
      { address: SYSTEM_PROGRAM_ADDRESS, role: AccountRole.READONLY },
      { address: TOKEN_PROGRAM_ADDRESS, role: AccountRole.READONLY },
    ],
    data: new Uint8Array([1]),
    tokenAccount,
  };
}

/** The vault token account `create` expects: the state PDA's ATA for `mint`. Send this before create. */
export async function getCreateVaultTokenAccountInstruction(p: {
  programId: Address; payer: AddressOrSigner; sender: Address; nonce: number; mint: Address;
}): Promise<Instruction & { tokenAccount: Address; state: Address }> {
  const [state] = await findTokenStateAddress({ programId: p.programId, sender: p.sender, nonce: p.nonce });
  const ix = await getCreateAssociatedTokenAccountIdempotentInstruction({ payer: p.payer, owner: state, mint: p.mint });
  return { ...ix, state };
}

export interface TokenCreateParams {
  programId: Address;
  sender: AddressOrSigner;
  recipient: Address;
  mint: Address;
  /** Sender's token account of `mint` (classic SPL Token, owned by the sender). */
  senderTokenAccount: Address;
  /** Vault token account: owned by the state PDA, empty. Defaults to the state PDA's ATA. */
  vaultTokenAccount?: Address;
  /** Any u32 the sender has not used for a live vault. One vault per (sender, nonce). */
  nonce: number;
  /** Token base units the recipient gets on release (> 0). */
  amount: bigint;
  /** Seconds until release is allowed. Optional: default 60 s; the SDK accepts 30..86400 (`resolveDelaySeconds`). */
  delaySeconds?: bigint;
  /** Rent-exempt minimum for the 168-byte state account: `getTokenStateRent(rpc)`. Goes back to the sender on settle. */
  rentLamports: bigint;
  /** Optional: the cluster's rent-exempt minimum for 168 bytes, when you hold it already. A smaller `rentLamports` is refused. */
  rentExemptMinimum?: bigint;
  /** Optional; anything other than classic SPL Token is rejected. */
  tokenProgram?: Address;
}

export async function getTokenCreateInstruction(p: TokenCreateParams): Promise<Instruction & { state: Address; bump: number; vaultTokenAccount: Address }> {
  const sender = addr(p.sender);
  if (sender === p.recipient) throw new Error("recipient must differ from sender");
  if (u64(p.amount, "amount") === 0n) throw new RangeError("amount must be > 0");
  const delaySeconds = resolveDelaySeconds(p.delaySeconds);
  assertRentCovers(u64(p.rentLamports, "rentLamports"), p.rentExemptMinimum, `${TOKEN_STATE_SIZE}-byte state account`, "getTokenStateRent(rpc)");
  const tokenMeta = classicOnly(p.tokenProgram);
  const [state, bump] = await findTokenStateAddress({ programId: p.programId, sender, nonce: p.nonce });
  const vaultTokenAccount = p.vaultTokenAccount ?? (await findAssociatedTokenAddress({ owner: state, mint: p.mint }));
  if (vaultTokenAccount === p.senderTokenAccount) throw new Error("vault token account must differ from the sender's token account");

  const data = new Uint8Array(32);
  const dv = new DataView(data.buffer);
  data[0] = OP.create;
  data.set(u32le(p.nonce), 1);
  data[5] = bump; // bytes 6..7 padding
  dv.setBigUint64(8, p.amount, true);
  dv.setBigUint64(16, delaySeconds, true);
  dv.setBigUint64(24, p.rentLamports, true);

  return {
    programAddress: p.programId,
    accounts: [
      signerMeta(p.sender),
      { address: state, role: AccountRole.WRITABLE },
      { address: p.recipient, role: AccountRole.READONLY },
      { address: p.mint, role: AccountRole.READONLY },
      { address: p.senderTokenAccount, role: AccountRole.WRITABLE },
      { address: vaultTokenAccount, role: AccountRole.WRITABLE },
      { address: SYSTEM_PROGRAM_ADDRESS, role: AccountRole.READONLY },
      tokenMeta,
      { address: (await findPauseAddress({ programId: p.programId }))[0], role: AccountRole.READONLY },
      { address: (await findMintListAddress({ programId: p.programId }))[0], role: AccountRole.READONLY },
    ],
    data,
    state,
    bump,
    vaultTokenAccount,
  };
}

/**
 * The mint list of the token program: PDA(["MINT", program id], programId). Both creates name it as their last
 * account, after the pause account. While it does not exist, the program lists no mint and refuses every create.
 */
export async function findMintListAddress(p: { programId: Address }): Promise<readonly [Address, number]> {
  const [list, bump] = await getProgramDerivedAddress({
    programAddress: p.programId,
    seeds: [new TextEncoder().encode("MINT"), getAddressEncoder().encode(p.programId)],
  });
  return [list, bump] as const;
}

/** One listed mint: `cap` is the most one create may lock, in the mint's base units. */
export interface ListedMint { mint: Address; cap: bigint }

/** Decode a mint list account; null when the data is no made mint list. */
export function decodeMintList(data: Uint8Array): ListedMint[] | null {
  if (data.length !== MINT_LIST_SIZE) return null;
  for (let i = 0; i < 8; i++) if (data[i] !== MINT_LIST_MAGIC[i]) return null;
  const dv = new DataView(data.buffer, data.byteOffset, data.byteLength);
  const out: ListedMint[] = [];
  for (let i = 0; i < MINT_LIST_SLOTS; i++) {
    const o = 16 + 40 * i;
    const cap = dv.getBigUint64(o + 32, true);
    if (cap !== 0n) out.push({ mint: getAddressDecoder().decode(data.subarray(o, o + 32)), cap });
  }
  return out;
}

/**
 * Read the mints the program accepts. An account that was not made yet, or is not owned by the program, reads as
 * an empty list: the same rule the program applies.
 */
export async function fetchMintList(rpc: Pick<TokenRpc, "getAccountInfo">, programId: Address): Promise<ListedMint[]> {
  const [list] = await findMintListAddress({ programId });
  const { value } = await rpc.getAccountInfo(list, { encoding: "base64" }).send();
  if (value === null || value.owner !== programId) return [];
  return decodeMintList(Uint8Array.from(atob(value.data[0]), (c) => c.charCodeAt(0))) ?? [];
}

/**
 * SetMintCap (op 7): signed by the upgrade authority of the program only. `cap` above 0 lists the mint with that
 * ceiling for one create, in base units, or replaces its ceiling; `cap` 0 removes the mint. `rentLamports`
 * (rent-exempt minimum of 336 bytes) is paid by the signer only when the list account is made, on first use.
 */
export async function getSetMintCapInstruction(p: { programId: Address; authority: AddressOrSigner; mint: Address; cap: bigint; rentLamports: bigint }): Promise<Instruction> {
  const [list] = await findMintListAddress({ programId: p.programId });
  const data = new Uint8Array(56);
  const dv = new DataView(data.buffer);
  data[0] = OP.setMintCap;
  dv.setBigUint64(8, u64(p.rentLamports, "rentLamports"), true);
  dv.setBigUint64(16, u64(p.cap, "cap"), true);
  data.set(getAddressEncoder().encode(p.mint), 24);
  return {
    programAddress: p.programId,
    accounts: [
      signerMeta(p.authority),
      { address: list, role: AccountRole.WRITABLE },
      { address: await findProgramDataAddress({ programId: p.programId }), role: AccountRole.READONLY },
      { address: SYSTEM_PROGRAM_ADDRESS, role: AccountRole.READONLY },
    ],
    data,
  };
}

/** Op code of the create that an SPL delegate signs (Token.lean `opCreateDelegated`). */
export const OP_CREATE_DELEGATED = 4;

export interface TokenCreateDelegatedParams {
  programId: Address;
  /** The SPL delegate of `ownerTokenAccount`. It signs, pays the state rent and authorises the token transfer. */
  authority: AddressOrSigner;
  /** The owner of `ownerTokenAccount`. It does not sign. It is recorded as the vault's sender. */
  owner: Address;
  recipient: Address;
  mint: Address;
  /** A token account of `mint` held by `owner` on which `authority` is the approved delegate. Any such account works; it does not have to be the associated one. */
  ownerTokenAccount: Address;
  /** Default: the associated token account of the state PDA. */
  vaultTokenAccount?: Address;
  /** Any u32 with no live vault of this owner. */
  nonce: number;
  amount: bigint;
  /** Seconds until release is allowed. Optional: default 60 s; the SDK accepts 30..86400. */
  delaySeconds?: bigint;
  /** Rent-exempt minimum for the 168-byte state account: `getTokenStateRent(rpc)`. Paid by the authority; it goes to the owner when the vault closes. */
  rentLamports: bigint;
  /** Optional: the cluster's rent-exempt minimum for 168 bytes, when you hold it already. A smaller `rentLamports` is refused. */
  rentExemptMinimum?: bigint;
  tokenProgram?: Address;
}

/**
 * Create (op 4) signed by an SPL delegate. The vault belongs to the owner: the state PDA is derived from the
 * owner, the state records the owner as the sender, and cancel, reclaim and every refund are the owner's.
 * The token program checks the delegation and its remaining amount when the tokens move.
 */
export async function getTokenCreateDelegatedInstruction(p: TokenCreateDelegatedParams): Promise<Instruction & { state: Address; bump: number; vaultTokenAccount: Address }> {
  const authority = addr(p.authority);
  if (authority === p.owner) throw new Error("authority and owner are the same account: use getTokenCreateInstruction");
  if (p.owner === p.recipient) throw new Error("recipient must differ from the owner");
  if (u64(p.amount, "amount") === 0n) throw new RangeError("amount must be > 0");
  const delaySeconds = resolveDelaySeconds(p.delaySeconds);
  assertRentCovers(u64(p.rentLamports, "rentLamports"), p.rentExemptMinimum, `${TOKEN_STATE_SIZE}-byte state account`, "getTokenStateRent(rpc)");
  const tokenMeta = classicOnly(p.tokenProgram);
  const [state, bump] = await findTokenStateAddress({ programId: p.programId, sender: p.owner, nonce: p.nonce });
  const vaultTokenAccount = p.vaultTokenAccount ?? (await findAssociatedTokenAddress({ owner: state, mint: p.mint }));
  if (vaultTokenAccount === p.ownerTokenAccount) throw new Error("vault token account must differ from the owner's token account");

  const data = new Uint8Array(32);
  const dv = new DataView(data.buffer);
  data[0] = OP_CREATE_DELEGATED;
  data.set(u32le(p.nonce), 1);
  data[5] = bump; // bytes 6..7 padding
  dv.setBigUint64(8, p.amount, true);
  dv.setBigUint64(16, delaySeconds, true);
  dv.setBigUint64(24, p.rentLamports, true);

  return {
    programAddress: p.programId,
    accounts: [
      signerMeta(p.authority),
      { address: p.owner, role: AccountRole.READONLY },
      { address: state, role: AccountRole.WRITABLE },
      { address: p.recipient, role: AccountRole.READONLY },
      { address: p.mint, role: AccountRole.READONLY },
      { address: p.ownerTokenAccount, role: AccountRole.WRITABLE },
      { address: vaultTokenAccount, role: AccountRole.WRITABLE },
      { address: SYSTEM_PROGRAM_ADDRESS, role: AccountRole.READONLY },
      tokenMeta,
      { address: (await findPauseAddress({ programId: p.programId }))[0], role: AccountRole.READONLY },
      { address: (await findMintListAddress({ programId: p.programId }))[0], role: AccountRole.READONLY },
    ],
    data,
    state,
    bump,
    vaultTokenAccount,
  };
}

interface SettleBase { programId: Address; state: Address; mint: Address; vaultTokenAccount: Address; tokenProgram?: Address }

/** Cancel (op 1): the stored sender, signing, before releaseAt. All tokens to `senderTokenAccount` (must be owned by the sender). */
export function getTokenCancelInstruction(p: SettleBase & { sender: AddressOrSigner; senderTokenAccount: Address }): Instruction {
  return {
    programAddress: p.programId,
    accounts: [
      signerMeta(p.sender),
      { address: p.state, role: AccountRole.WRITABLE },
      { address: p.mint, role: AccountRole.READONLY },
      { address: p.vaultTokenAccount, role: AccountRole.WRITABLE },
      { address: p.senderTokenAccount, role: AccountRole.WRITABLE },
      classicOnly(p.tokenProgram),
    ],
    data: new Uint8Array([OP.cancel]),
  };
}

/** Reclaim (op 3): same accounts as cancel; only once now >= releaseAt + 7 days. */
export function getTokenReclaimInstruction(p: SettleBase & { sender: AddressOrSigner; senderTokenAccount: Address }): Instruction {
  return { ...getTokenCancelInstruction(p), data: new Uint8Array([OP.reclaim]) };
}

/** Release (op 2): anyone may send it after releaseAt. Tokens to `recipientTokenAccount` (owned by the stored recipient); rents to `sender`. */
export function getTokenReleaseInstruction(p: SettleBase & { recipientTokenAccount: Address; sender: Address }): Instruction {
  return {
    programAddress: p.programId,
    accounts: [
      { address: p.state, role: AccountRole.WRITABLE },
      { address: p.mint, role: AccountRole.READONLY },
      { address: p.vaultTokenAccount, role: AccountRole.WRITABLE },
      { address: p.recipientTokenAccount, role: AccountRole.WRITABLE },
      { address: p.sender, role: AccountRole.WRITABLE },
      classicOnly(p.tokenProgram),
    ],
    data: new Uint8Array([OP.release]),
  };
}

export interface TokenVaultState {
  sender: Address;
  recipient: Address;
  mint: Address;
  vaultTokenAccount: Address;
  amount: bigint;
  releaseAt: bigint;
  bump: number;
  decimals: number;
  nonce: number;
}

/** Decode the 168-byte state (Token.lean offsets). Null if the size or magic is wrong (e.g. already settled). */
export function decodeTokenVault(data: Uint8Array): TokenVaultState | null {
  if (data.length !== TOKEN_STATE_SIZE) return null;
  for (let i = 0; i < 8; i++) if (data[i] !== TOKEN_STATE_MAGIC[i]) return null;
  const dv = new DataView(data.buffer, data.byteOffset, data.byteLength);
  const dec = getAddressDecoder();
  return {
    sender: dec.decode(data.subarray(8, 40)),
    recipient: dec.decode(data.subarray(40, 72)),
    mint: dec.decode(data.subarray(72, 104)),
    vaultTokenAccount: dec.decode(data.subarray(104, 136)),
    amount: dv.getBigUint64(136, true),
    releaseAt: dv.getBigUint64(144, true),
    bump: data[152],
    decimals: data[153],
    nonce: dv.getUint32(156, true),
  };
}

export const canCancelToken = (v: TokenVaultState, nowUnix: bigint) => nowUnix < v.releaseAt;
export const canReleaseToken = (v: TokenVaultState, nowUnix: bigint) => nowUnix >= v.releaseAt;
export const canReclaimToken = (v: TokenVaultState, nowUnix: bigint) => nowUnix >= v.releaseAt + RECLAIM_DELAY_SECONDS;

/** Minimal RPC surface; satisfied by `createSolanaRpc(url)`. */
export interface TokenRpc {
  getMinimumBalanceForRentExemption(size: bigint): { send(): Promise<bigint | number> };
  getAccountInfo(
    a: Address,
    c: { encoding: "base64" },
  ): { send(): Promise<{ value: { data: readonly [string, string] | [string, string]; owner: string } | null }> };
}

export async function getTokenStateRent(rpc: Pick<TokenRpc, "getMinimumBalanceForRentExemption">): Promise<bigint> {
  return BigInt(await rpc.getMinimumBalanceForRentExemption(BigInt(TOKEN_STATE_SIZE)).send());
}

async function readAccount(rpc: Pick<TokenRpc, "getAccountInfo">, a: Address) {
  const { value } = await rpc.getAccountInfo(a, { encoding: "base64" }).send();
  if (!value) return null;
  return { owner: value.owner, data: Uint8Array.from(Buffer.from(value.data[0], "base64")) };
}

export async function fetchTokenVault(rpc: Pick<TokenRpc, "getAccountInfo">, programId: Address, state: Address): Promise<TokenVaultState | null> {
  const acc = await readAccount(rpc, state);
  if (!acc || acc.owner !== programId) return null;
  return decodeTokenVault(acc.data);
}

function assertClassic(owner: string, what: string) {
  if (owner === TOKEN_2022_PROGRAM_ADDRESS) throw new Error(`${what} belongs to Token-2022, which is not supported`);
  if (owner !== TOKEN_PROGRAM_ADDRESS) throw new Error(`${what} is not owned by the classic SPL Token program`);
}

/** Classic SPL mint check (owner, size, initialized). Returns its decimals. */
export async function checkClassicMint(rpc: Pick<TokenRpc, "getAccountInfo">, mint: Address): Promise<number> {
  const acc = await readAccount(rpc, mint);
  if (!acc) throw new Error("mint not found");
  assertClassic(acc.owner, "mint");
  if (acc.data.length !== MINT_SIZE || acc.data[45] !== 1) throw new Error("mint is not an initialized 82-byte SPL mint");
  return acc.data[44];
}

/**
 * Same checks the program's `checkTokenAccount` makes (Token.lean L65–74): owned by classic SPL Token,
 * 165 bytes, mint field == mint, owner field == owner, state == 1 (initialized, not frozen).
 */
export async function checkClassicTokenAccount(
  rpc: Pick<TokenRpc, "getAccountInfo">, p: { tokenAccount: Address; mint: Address; owner: Address; what?: string },
): Promise<{ amount: bigint; data: Uint8Array }> {
  const what = p.what ?? "token account";
  const acc = await readAccount(rpc, p.tokenAccount);
  if (!acc) throw new Error(`${what} not found`);
  assertClassic(acc.owner, what);
  const d = acc.data;
  if (d.length !== TOKEN_ACCOUNT_SIZE) throw new Error(`${what} is not a 165-byte SPL token account`);
  const dec = getAddressDecoder();
  if (dec.decode(d.subarray(0, 32)) !== p.mint) throw new Error(`${what} is for a different mint`);
  if (dec.decode(d.subarray(32, 64)) !== p.owner) throw new Error(`${what} is not owned by ${p.owner}`);
  if (d[108] === 2) throw new Error(`${what} is frozen`);
  if (d[108] !== 1) throw new Error(`${what} is not initialized`);
  return { amount: new DataView(d.buffer, d.byteOffset).getBigUint64(64, true), data: d };
}

/**
 * Read the accounts first and refuse anything the program would refuse: Token-2022 or foreign mint /
 * accounts, wrong mint or owner, a non-empty vault, a vault with a delegate, close authority or native
 * flag, or a sender balance below `amount`. It also reads the cluster's rent-exempt minimum for the state
 * account and refuses a smaller `rentLamports`. Then build the create instruction.
 */
export async function prepareTokenCreate(rpc: Pick<TokenRpc, "getAccountInfo" | "getMinimumBalanceForRentExemption">, p: TokenCreateParams) {
  const ix = await getTokenCreateInstruction(p);
  const decimals = await checkClassicMint(rpc, p.mint);
  const s = await checkClassicTokenAccount(rpc, { tokenAccount: p.senderTokenAccount, mint: p.mint, owner: addr(p.sender), what: "sender token account" });
  if (s.amount < p.amount) throw new Error(`sender token account holds ${s.amount}, less than amount ${p.amount}`);
  const v = await checkClassicTokenAccount(rpc, { tokenAccount: ix.vaultTokenAccount, mint: p.mint, owner: ix.state, what: "vault token account" });
  const vd = new DataView(v.data.buffer, v.data.byteOffset);
  if (v.amount !== 0n) throw new Error("vault token account must be empty");
  if (vd.getUint32(72, true) !== 0) throw new Error("vault token account must have no delegate");
  if (vd.getUint32(109, true) !== 0) throw new Error("vault token account must not be native (wrapped SOL)");
  if (vd.getUint32(129, true) !== 0) throw new Error("vault token account must have no close authority");
  assertRentCovers(p.rentLamports, await getTokenStateRent(rpc), `${TOKEN_STATE_SIZE}-byte state account`, "getTokenStateRent(rpc)");
  return { ...ix, decimals };
}
