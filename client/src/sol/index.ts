/**
 * TypeScript client for the Noventia protected-transfer SOL program (program/ProtectedTransfer/Program.lean).
 *
 * This module never creates, loads or asks for a keypair. Instruction builders take plain
 * addresses; if you pass a kit `TransactionSigner` (e.g. from a wallet adapter) for the sender,
 * it is attached to the account meta so `signTransactionMessageWithSigners` can use it. Signing
 * and sending is the caller's job.
 *
 * Program rules this client mirrors (see Program.lean):
 *   create  : sender signs; vault = PDA(["nonce" u32 LE, sender], programId); 0 < delay <= 86400 s
 *             (this SDK is stricter: 30..86400 s, default 60 s; see `resolveDelaySeconds`);
 *             amount > 0; recipient != sender; caller passes rent-exempt lamports for 96 bytes.
 *   cancel  : only the stored sender, signing, and only while now < releaseAt; everything goes back to sender.
 *   release : anyone (any fee payer), only when now >= releaseAt; `amount` to recipient, rest (rent) to sender.
 *   reclaim : only the stored sender, signing, and only when now >= releaseAt + 7 days and nobody has
 *             released yet; everything goes back to the sender. Release stays possible until then and after.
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

export const SYSTEM_PROGRAM_ADDRESS = "11111111111111111111111111111111" as Address<"11111111111111111111111111111111">;
export const VAULT_SIZE = 96;
/** Program limit (`maxDelay` in Program.lean / Token.lean): create accepts 1..86400 s. */
export const MAX_DELAY_SECONDS = 86_400n;
/**
 * SDK timer policy, stricter than the program. The program accepts any delay from 1 s to 86,400 s and
 * computes releaseAt = Clock.unix_timestamp + delay itself (the caller never passes releaseAt). This SDK
 * uses 60 s when no delay is given and refuses anything under 30 s or over 24 hours, so a sender has time
 * to see the vault and cancel. Only the SDK enforces the 30-second floor: a caller who builds the 32-byte
 * create instruction by hand can still use 1..29 s (the program still caps 86,400 s).
 *
 * The timer is for payments that take the vault path (`chooseTransferPath` returns `vault`: a `review`
 * verdict, or an `allow` without a complete read). A known recipient (`allow` with a complete read) goes
 * direct and does not use this delay.
 */
export const SDK_DEFAULT_DELAY_SECONDS = 60n;
export const SDK_MIN_DELAY_SECONDS = 30n;
export const SDK_MAX_DELAY_SECONDS = MAX_DELAY_SECONDS;

/** The delay the SDK will encode: `SDK_DEFAULT_DELAY_SECONDS` when omitted, else 30..86400 s (bigint). */
export function resolveDelaySeconds(delaySeconds?: bigint): bigint {
  if (delaySeconds === undefined) return SDK_DEFAULT_DELAY_SECONDS;
  u64(delaySeconds, "delaySeconds");
  if (delaySeconds < SDK_MIN_DELAY_SECONDS || delaySeconds > SDK_MAX_DELAY_SECONDS) {
    throw new RangeError(`delaySeconds must be ${SDK_MIN_DELAY_SECONDS}..${SDK_MAX_DELAY_SECONDS} (SDK limit: 30 seconds to 24 hours), got ${delaySeconds}`);
  }
  return delaySeconds;
}
/** Grace period after releaseAt before the sender can reclaim an unreleased vault (program constant). */
export const RECLAIM_DELAY_SECONDS = 7n * 86_400n;
/**
 * Smallest `amount` the program accepts: mirrors `minAmount` in program/ProtectedTransfer/Program.lean
 * (the program rejects less with `Custom(1)`; a test checks the two values are equal). The client never
 * allows less than this. Why it exists: a 0-byte account must hold its rent-exempt minimum.
 * A release credits `amount` to the recipient; if the recipient is a brand-new (empty) address and
 * `amount` is below this, the runtime rejects the release (InsufficientFundsForRent), and since
 * cancel is only allowed before the timer the funds would sit until the 7-day reclaim.
 *
 * 1,000,000 is above every 0-byte rent-exempt minimum we know of: 890,880 at the legacy 6,960
 * lamports/byte rate (128 × 6,960), 650,240 on mainnet-beta and in LiteSVM, and 329,600 on devnet
 * (public RPC, 2026-12-01). `getMinimumAmount(rpc)` returns the larger of this and the live value.
 */
export const MIN_AMOUNT_LAMPORTS = 1_000_000n;
/** `ProgramError::Custom(1)`: the program's "amount below minimum" error. */
export const ERR_AMOUNT_BELOW_MINIMUM = 1;

/** "NOVPTV01" — first 8 bytes of a live vault; zeroed once the vault is cancelled or released. */
export const VAULT_MAGIC = new TextEncoder().encode("NOVPTV01");

export const OP = { create: 0, cancel: 1, release: 2, reclaim: 3 } as const;

export type AddressOrSigner = Address | TransactionSigner;
const addr = (a: AddressOrSigner): Address => (typeof a === "string" ? a : a.address);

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

/**
 * Refuses a `rentLamports` that cannot keep a new account alive: 0 always, and anything below `minimum` when the
 * caller passes the cluster's rent-exempt minimum. Throws `RangeError` before an instruction is built.
 */
export function assertRentCovers(rentLamports: bigint, minimum: bigint | undefined, what: string, how: string): void {
  if (minimum !== undefined) u64(minimum, "rentExemptMinimum");
  if (rentLamports === 0n) throw new RangeError(`rentLamports is 0: pass the rent-exempt minimum of the ${what}, read with ${how}`);
  if (minimum !== undefined && rentLamports < minimum) {
    throw new RangeError(`rentLamports ${rentLamports} is below the rent-exempt minimum ${minimum} of the ${what}; read it with ${how}`);
  }
}

/** vault = PDA([nonce as u32 LE, sender], programId). Returns the address and its bump. */
export async function findVaultAddress(p: { programId: Address; sender: Address; nonce: number }): Promise<readonly [Address, number]> {
  const [vault, bump] = await getProgramDerivedAddress({
    programAddress: p.programId,
    seeds: [u32le(p.nonce), getAddressEncoder().encode(p.sender)],
  });
  return [vault, bump] as const;
}

export interface CreateParams {
  programId: Address;
  sender: AddressOrSigner;
  recipient: Address;
  /** Any u32 the sender has not used for a live vault. One vault per (sender, nonce). */
  nonce: number;
  /** Lamports the recipient gets on release. */
  amount: bigint;
  /** Seconds until release is allowed. Optional: default 60 s; the SDK accepts 30..86400. */
  delaySeconds?: bigint;
  /** Rent-exempt minimum for 96 bytes; get it with `getVaultRent(rpc)`. Returned to the sender on cancel/release. */
  rentLamports: bigint;
  /** Optional: the cluster's rent-exempt minimum for 96 bytes, when you hold it already. A smaller `rentLamports` is refused. */
  rentExemptMinimum?: bigint;
  /**
   * Optional stricter minimum, e.g. `await getMinimumAmount(rpc)`. It can only RAISE the floor:
   * the effective minimum is `max(MIN_AMOUNT_LAMPORTS, minAmountLamports)`, so the client never
   * builds a create the program would reject for its amount.
   */
  minAmountLamports?: bigint;
}

export async function getCreateInstruction(p: CreateParams): Promise<Instruction & { vault: Address; bump: number }> {
  const sender = addr(p.sender);
  if (sender === p.recipient) throw new Error("recipient must differ from sender");
  if (u64(p.amount, "amount") === 0n) throw new RangeError("amount must be > 0");
  const extra = p.minAmountLamports ?? 0n;
  const min = extra > MIN_AMOUNT_LAMPORTS ? extra : MIN_AMOUNT_LAMPORTS;
  if (p.amount < min) {
    throw new RangeError(`amount ${p.amount} is below the minimum ${min} lamports (program minimum ${MIN_AMOUNT_LAMPORTS}; rent-exempt minimum of an empty recipient account)`);
  }
  const delaySeconds = resolveDelaySeconds(p.delaySeconds);
  assertRentCovers(u64(p.rentLamports, "rentLamports"), p.rentExemptMinimum, `${VAULT_SIZE}-byte vault account`, "getVaultRent(rpc)");
  if (p.amount + p.rentLamports > 0xffff_ffff_ffff_ffffn) throw new RangeError("amount + rent overflows u64");
  const [vault, bump] = await findVaultAddress({ programId: p.programId, sender, nonce: p.nonce });

  const data = new Uint8Array(32);
  const dv = new DataView(data.buffer);
  data[0] = OP.create;
  data.set(u32le(p.nonce), 1);
  data[5] = bump; // bytes 6..7 are padding
  dv.setBigUint64(8, p.amount, true);
  dv.setBigUint64(16, delaySeconds, true);
  dv.setBigUint64(24, p.rentLamports, true);

  return {
    programAddress: p.programId,
    accounts: [
      signerMeta(p.sender),
      { address: vault, role: AccountRole.WRITABLE },
      { address: p.recipient, role: AccountRole.READONLY },
      { address: SYSTEM_PROGRAM_ADDRESS, role: AccountRole.READONLY },
    ],
    data,
    vault,
    bump,
  };
}

export function getCancelInstruction(p: { programId: Address; sender: AddressOrSigner; vault: Address }): Instruction {
  return {
    programAddress: p.programId,
    accounts: [signerMeta(p.sender), { address: p.vault, role: AccountRole.WRITABLE }],
    data: new Uint8Array([OP.cancel]),
  };
}

/** Reclaim (op 3): same accounts as cancel. Only valid once now >= releaseAt + 7 days. */
export function getReclaimInstruction(p: { programId: Address; sender: AddressOrSigner; vault: Address }): Instruction {
  return { ...getCancelInstruction(p), data: new Uint8Array([OP.reclaim]) };
}

/** Release needs no signature from anyone in the accounts list; whoever pays the fee can send it. */
export function getReleaseInstruction(p: { programId: Address; vault: Address; recipient: Address; sender: Address }): Instruction {
  return {
    programAddress: p.programId,
    accounts: [
      { address: p.vault, role: AccountRole.WRITABLE },
      { address: p.recipient, role: AccountRole.WRITABLE },
      { address: p.sender, role: AccountRole.WRITABLE },
    ],
    data: new Uint8Array([OP.release]),
  };
}

function signerMeta(s: AddressOrSigner) {
  return typeof s !== "string" && isTransactionSigner(s)
    ? { address: addr(s), role: AccountRole.WRITABLE_SIGNER, signer: s as TransactionSigner }
    : { address: addr(s), role: AccountRole.WRITABLE_SIGNER };
}

export interface VaultState {
  sender: Address;
  recipient: Address;
  amount: bigint;
  /** Unix seconds; cancel allowed while now < releaseAt, release when now >= releaseAt. */
  releaseAt: bigint;
  bump: number;
}

/** Decode vault data. Returns null for a vault that was already cancelled/released (magic wiped) or wrong size. */
export function decodeVault(data: Uint8Array): VaultState | null {
  if (data.length !== VAULT_SIZE) return null;
  for (let i = 0; i < 8; i++) if (data[i] !== VAULT_MAGIC[i]) return null;
  const dv = new DataView(data.buffer, data.byteOffset, data.byteLength);
  const dec = getAddressDecoder();
  return {
    sender: dec.decode(data.subarray(8, 40)),
    recipient: dec.decode(data.subarray(40, 72)),
    amount: dv.getBigUint64(72, true),
    releaseAt: dv.getBigUint64(80, true),
    bump: data[88],
  };
}

export const canCancel = (v: VaultState, nowUnix: bigint) => nowUnix < v.releaseAt;
export const canRelease = (v: VaultState, nowUnix: bigint) => nowUnix >= v.releaseAt;
export const canReclaim = (v: VaultState, nowUnix: bigint) => nowUnix >= v.releaseAt + RECLAIM_DELAY_SECONDS;

/** Minimal RPC surface we need; satisfied by `createSolanaRpc("https://api.devnet.solana.com")`. */
export interface VaultRpc {
  getMinimumBalanceForRentExemption(size: bigint): { send(): Promise<bigint | number> };
  getAccountInfo(
    a: Address,
    c: { encoding: "base64" },
  ): { send(): Promise<{ value: { data: readonly [string, string] | [string, string]; owner: string } | null }> };
}

/** Smallest safe `amount`: the larger of the program minimum and the cluster's live 0-byte rent-exempt minimum. */
export async function getMinimumAmount(rpc: Pick<VaultRpc, "getMinimumBalanceForRentExemption">): Promise<bigint> {
  const live = BigInt(await rpc.getMinimumBalanceForRentExemption(0n).send());
  return live > MIN_AMOUNT_LAMPORTS ? live : MIN_AMOUNT_LAMPORTS;
}

export async function getVaultRent(rpc: Pick<VaultRpc, "getMinimumBalanceForRentExemption">): Promise<bigint> {
  return BigInt(await rpc.getMinimumBalanceForRentExemption(BigInt(VAULT_SIZE)).send());
}

/** Read and decode a vault. Returns null if the account is missing, not owned by `programId`, or already settled. */
export async function fetchVault(rpc: Pick<VaultRpc, "getAccountInfo">, programId: Address, vault: Address): Promise<VaultState | null> {
  const { value } = await rpc.getAccountInfo(vault, { encoding: "base64" }).send();
  if (!value || value.owner !== programId) return null;
  return decodeVault(Uint8Array.from(Buffer.from(value.data[0], "base64")));
}
