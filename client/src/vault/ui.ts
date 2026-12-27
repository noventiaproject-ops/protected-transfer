// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
/**
 * Helpers for a vault screen: one status per vault, the vaults of a wallet, the cost of a create before it is
 * signed, and a short text for every error the programs return. Read-only: nothing here builds or sends a
 * transaction, and nothing holds a key.
 */
import { getAddressEncoder, getBase58Encoder, type Address } from "@solana/kit";
import { MAX_AMOUNT_LAMPORTS, MIN_AMOUNT_LAMPORTS, RECLAIM_DELAY_SECONDS, VAULT_SIZE, decodeVault } from "../sol/index.ts";
import { TOKEN_ACCOUNT_SIZE, TOKEN_STATE_SIZE, decodeTokenVault } from "../token/index.ts";
import { DEVNET_PROGRAMS, errorText, parseVaultError, type VaultErrorCode, type VaultOperation } from "./index.ts";

// ---------------------------------------------------------------- states

/**
 * The states a vault screen shows. `check` and `choose` come before a vault exists and belong to the interface
 * alone: no function here returns them. The other five are read from the chain.
 */
export type VaultUiState = "check" | "choose" | VaultChainState;
export type VaultChainState = "held" | "cancelled" | "ready_to_release" | "released" | "reclaimable";
export const VAULT_UI_STATES: readonly VaultUiState[] = ["check", "choose", "held", "cancelled", "ready_to_release", "released", "reclaimable"];

export type VaultKind = "sol" | "token";
export type VaultCloseOperation = "cancel" | "release" | "reclaim";

export interface VaultStatus {
  kind: VaultKind;
  /** SOL vault: the vault account. Token vault: the state account. */
  vault: Address;
  state: VaultChainState;
  /** True while the account exists. A closed vault is read from the transactions of its address. */
  live: boolean;
  /** Cluster time in unix seconds that `state` and the seconds below were computed with. */
  now: bigint;
  /** Null for a closed vault whose create is outside the transactions that were read. */
  sender: Address | null;
  recipient: Address | null;
  /** Lamports (SOL vault) or base units of `mint` (token vault). */
  amount: bigint | null;
  /** Token vault only. */
  mint: Address | null;
  /** Token vault only, while live. */
  decimals: number | null;
  /** Unix seconds. Cancel is open before it, release from it on. Null for a closed vault. */
  releaseAt: bigint | null;
  /** `releaseAt` plus 7 days: from then on the sender can reclaim a vault nobody released. Null for a closed vault. */
  reclaimAt: bigint | null;
  /** Seconds left of the cancel window; 0 once it is over. Null for a closed vault. */
  secondsUntilRelease: bigint | null;
  /** Seconds until the sender can reclaim; 0 once reclaim is open. Null for a closed vault. */
  secondsUntilReclaim: bigint | null;
  /** What the programs accept at `now`. Cancel and reclaim also need the sender's signature. */
  can: { cancel: boolean; release: boolean; reclaim: boolean };
  /** How a closed vault ended. A reclaim reads as state `cancelled` with `by: "reclaim"`: the sender took everything back. */
  closed: { by: VaultCloseOperation; at: bigint | null; signature: string } | null;
  /** The create of this vault, when it was found in the transactions that were read. */
  created: { at: bigint | null; signature: string } | null;
}

/** The state of a live vault at a given time. */
export function liveVaultState(releaseAt: bigint, nowUnix: bigint): Extract<VaultChainState, "held" | "ready_to_release" | "reclaimable"> {
  if (nowUnix < releaseAt) return "held";
  return nowUnix >= releaseAt + RECLAIM_DELAY_SECONDS ? "reclaimable" : "ready_to_release";
}

// ---------------------------------------------------------------- RPC surface

type Sent<T> = { send(): Promise<T> };
type AccountValue = { data: readonly [string, string] | [string, string]; owner: string };
/** A transaction as `getTransaction` returns it with encoding "json". Only the fields read here. */
export interface RpcTransaction {
  blockTime?: bigint | number | null;
  meta?: {
    err?: unknown;
    innerInstructions?: readonly { instructions: readonly RpcInstruction[] }[] | null;
    loadedAddresses?: { writable: readonly string[]; readonly: readonly string[] } | null;
  } | null;
  transaction: { message: { accountKeys: readonly string[]; instructions: readonly RpcInstruction[] } };
}
export interface RpcInstruction { programIdIndex: number; accounts: readonly number[]; data: string }

/** What `getVaultStatus` needs. `createSolanaRpc(url)` from @solana/kit gives all of it. */
export interface VaultStatusRpc {
  getAccountInfo(a: Address, c: { encoding: "base64" }): Sent<{ value: AccountValue | null }>;
  getSignaturesForAddress(a: Address, c: { limit: number }): Sent<readonly { signature: string; blockTime?: bigint | number | null; err: unknown }[]>;
  getTransaction(signature: never, c: { encoding: "json"; maxSupportedTransactionVersion: 1 }): Sent<RpcTransaction | null>;
}
/** What the two list functions need. */
export interface VaultListRpc {
  getAccountInfo(a: Address, c: { encoding: "base64" }): Sent<{ value: AccountValue | null }>;
  getProgramAccounts(
    program: Address,
    c: { encoding: "base64"; filters: readonly ({ dataSize: bigint } | { memcmp: { offset: bigint; bytes: never; encoding: "base58" } })[] },
  ): Sent<readonly { pubkey: Address; account: AccountValue }[]>;
}

const CLOCK_SYSVAR = "SysvarC1ock11111111111111111111111111111111" as Address;
const b64 = (v: AccountValue) => Uint8Array.from(Buffer.from(v.data[0], "base64"));

/** The cluster's own time in unix seconds, read from the clock sysvar. The programs compare against this value. */
export async function getClusterTime(rpc: Pick<VaultStatusRpc, "getAccountInfo">): Promise<bigint> {
  const { value } = await rpc.getAccountInfo(CLOCK_SYSVAR, { encoding: "base64" }).send();
  if (!value) throw new Error("the clock sysvar could not be read");
  const d = b64(value);
  return new DataView(d.buffer, d.byteOffset, d.byteLength).getBigInt64(32, true);
}

// ---------------------------------------------------------------- status

/** Account positions of each instruction, in the order the programs read them (docs/vault-protocol.md). */
const LAYOUT: Record<VaultKind, Record<number, { op: "create" | VaultCloseOperation; vault: number; sender: number; recipient?: number; mint?: number; min: number }>> = {
  sol: {
    0: { op: "create", sender: 0, vault: 1, recipient: 2, min: 4 },
    1: { op: "cancel", sender: 0, vault: 1, min: 2 },
    2: { op: "release", vault: 0, recipient: 1, sender: 2, min: 3 },
    3: { op: "reclaim", sender: 0, vault: 1, min: 2 },
  },
  token: {
    0: { op: "create", sender: 0, vault: 1, recipient: 2, mint: 3, min: 8 },
    1: { op: "cancel", sender: 0, vault: 1, mint: 2, min: 6 },
    2: { op: "release", vault: 0, mint: 1, sender: 4, min: 6 },
    3: { op: "reclaim", sender: 0, vault: 1, mint: 2, min: 6 },
    // create by a delegate: account 0 is the signing delegate, account 1 the owner, which the vault records as its sender
    4: { op: "create", sender: 1, vault: 2, recipient: 3, mint: 4, min: 9 },
  },
};

interface Found { op: "create" | VaultCloseOperation; sender: Address; recipient: Address | null; mint: Address | null; amount: bigint | null }

/** The instructions of `kind`'s program in one transaction that name `vault`, in order. */
function vaultInstructions(tx: RpcTransaction, program: Address, kind: VaultKind, vault: Address): Found[] {
  const keys = [...tx.transaction.message.accountKeys, ...(tx.meta?.loadedAddresses?.writable ?? []), ...(tx.meta?.loadedAddresses?.readonly ?? [])];
  const all = [...tx.transaction.message.instructions];
  for (const inner of tx.meta?.innerInstructions ?? []) all.push(...inner.instructions);
  const out: Found[] = [];
  for (const ix of all) {
    if (keys[ix.programIdIndex] !== program) continue;
    const data = new Uint8Array(getBase58Encoder().encode(ix.data));
    const l = LAYOUT[kind][data[0]];
    if (!l || ix.accounts.length < l.min || keys[ix.accounts[l.vault]] !== vault) continue;
    const at = (i: number | undefined) => (i === undefined ? null : (keys[ix.accounts[i]] as Address));
    out.push({
      op: l.op, sender: at(l.sender)!, recipient: at(l.recipient), mint: at(l.mint),
      amount: l.op === "create" && data.length >= 16 ? new DataView(data.buffer, data.byteOffset, data.byteLength).getBigUint64(8, true) : null,
    });
  }
  return out;
}

function liveStatus(kind: VaultKind, vault: Address, now: bigint, v: { sender: Address; recipient: Address; amount: bigint; releaseAt: bigint; mint?: Address; decimals?: number }): VaultStatus {
  const state = liveVaultState(v.releaseAt, now);
  const reclaimAt = v.releaseAt + RECLAIM_DELAY_SECONDS;
  const left = (t: bigint) => (t > now ? t - now : 0n);
  return {
    kind, vault, state, live: true, now, sender: v.sender, recipient: v.recipient, amount: v.amount, mint: v.mint ?? null, decimals: v.decimals ?? null,
    releaseAt: v.releaseAt, reclaimAt, secondsUntilRelease: left(v.releaseAt), secondsUntilReclaim: left(reclaimAt),
    can: { cancel: state === "held", release: state !== "held", reclaim: state === "reclaimable" },
    closed: null, created: null,
  };
}

export interface VaultStatusOptions {
  /** Program ids; default: the devnet deployment. */
  programs?: { sol: Address; token: Address };
  /** Cluster time to use. Default: read from the clock sysvar. */
  nowUnix?: bigint;
  /** For a closed vault: how many of its latest transactions to read at most. Default 10. Each costs one RPC call. */
  maxTransactions?: number;
}

/**
 * The status of one vault, live or closed.
 *
 * A live vault is one account read plus the clock. A closed vault has no account any more, so its end is read
 * from the latest transactions of its address: the close (cancel, release or reclaim) and, when it is among the
 * transactions read, the create before it. An address can be used again after a close (same sender and nonce);
 * the status is that of the latest vault at the address.
 *
 * Returns null when the address holds no live vault and none of the transactions read closed one there.
 */
export async function getVaultStatus(rpc: VaultStatusRpc, vault: Address, o: VaultStatusOptions = {}): Promise<VaultStatus | null> {
  const programs = o.programs ?? DEVNET_PROGRAMS;
  const [{ value }, now] = await Promise.all([rpc.getAccountInfo(vault, { encoding: "base64" }).send(), o.nowUnix ?? getClusterTime(rpc)]);
  if (value) {
    if (value.owner === programs.sol) { const v = decodeVault(b64(value)); if (v) return liveStatus("sol", vault, now, v); }
    if (value.owner === programs.token) { const v = decodeTokenVault(b64(value)); if (v) return liveStatus("token", vault, now, v); }
  }
  const sigs = (await rpc.getSignaturesForAddress(vault, { limit: Math.max(1, o.maxTransactions ?? 10) }).send()).filter((s) => s.err == null);
  let closed: (Found & { at: bigint | null; signature: string; kind: VaultKind }) | null = null;
  let created: (Found & { at: bigint | null; signature: string }) | null = null;
  search: for (const s of sigs) { // newest first
    const tx = await rpc.getTransaction(s.signature as never, { encoding: "json", maxSupportedTransactionVersion: 1 }).send();
    if (!tx || tx.meta?.err != null) continue;
    const at = tx.blockTime == null ? null : BigInt(tx.blockTime);
    for (const kind of closed ? [closed.kind] : (["sol", "token"] as const)) {
      // inside one transaction the later instruction is the newer one
      for (const f of vaultInstructions(tx, programs[kind], kind, vault).reverse()) {
        if (!closed) { if (f.op === "create") return null; closed = { ...f, at, signature: s.signature, kind }; continue; }
        if (f.op === "create") { created = { ...f, at, signature: s.signature }; break search; }
        break search; // an older close: the create of the latest vault is not in what was read
      }
    }
  }
  if (!closed) return null;
  return {
    kind: closed.kind, vault, state: closed.op === "release" ? "released" : "cancelled", live: false, now,
    sender: closed.sender, recipient: created?.recipient ?? closed.recipient, amount: created?.amount ?? null, mint: created?.mint ?? closed.mint, decimals: null,
    releaseAt: null, reclaimAt: null, secondsUntilRelease: null, secondsUntilReclaim: null,
    can: { cancel: false, release: false, reclaim: false },
    closed: { by: closed.op as VaultCloseOperation, at: closed.at, signature: closed.signature },
    created: created ? { at: created.at, signature: created.signature } : null,
  };
}

// ---------------------------------------------------------------- lists

export interface VaultListOptions {
  programs?: { sol: Address; token: Address };
  nowUnix?: bigint;
  /** Default: both. */
  kinds?: readonly VaultKind[];
}

async function listBy(rpc: VaultListRpc, wallet: Address, offset: bigint, o: VaultListOptions): Promise<VaultStatus[]> {
  const programs = o.programs ?? DEVNET_PROGRAMS;
  const now = o.nowUnix ?? (await getClusterTime(rpc));
  const out: VaultStatus[] = [];
  getAddressEncoder().encode(wallet); // throws on a malformed address before any request goes out
  for (const kind of o.kinds ?? (["sol", "token"] as const)) {
    const size = kind === "sol" ? VAULT_SIZE : TOKEN_STATE_SIZE;
    const rows = await rpc.getProgramAccounts(programs[kind], { encoding: "base64", filters: [{ dataSize: BigInt(size) }, { memcmp: { offset, bytes: wallet as never, encoding: "base58" } }] }).send();
    for (const r of rows) {
      const v = kind === "sol" ? decodeVault(b64(r.account)) : decodeTokenVault(b64(r.account));
      if (v) out.push(liveStatus(kind, r.pubkey, now, v));
    }
  }
  return out.sort((a, b) => (a.releaseAt! < b.releaseAt! ? -1 : a.releaseAt! > b.releaseAt! ? 1 : a.vault < b.vault ? -1 : 1));
}

/**
 * The live vaults a wallet created, earliest release time first. One `getProgramAccounts` call per program, filtered
 * on the sender field. Closed vaults are not listed: their accounts are gone. Keep the addresses of the vaults your
 * interface created and ask `getVaultStatus` for each to show how they ended.
 */
export function listVaultsBySender(rpc: VaultListRpc, wallet: Address, o: VaultListOptions = {}): Promise<VaultStatus[]> {
  return listBy(rpc, wallet, 8n, o);
}

/** The live vaults that pay a wallet, earliest release time first. The same reading as `listVaultsBySender`, on the recipient field. */
export function listVaultsByRecipient(rpc: VaultListRpc, wallet: Address, o: VaultListOptions = {}): Promise<VaultStatus[]> {
  return listBy(rpc, wallet, 40n, o);
}

// ---------------------------------------------------------------- cost preview

/** The network's fee for one signature, in lamports. A priority fee, if the wallet adds one, comes on top. */
export const BASE_FEE_LAMPORTS_PER_SIGNATURE = 5000n;

export interface CreateCostPreview {
  kind: VaultKind;
  /** What the recipient gets on release: lamports (SOL vault) or base units of the mint (token vault). */
  amount: bigint;
  /** Rent of the accounts the create opens, in lamports. The sender gets all of it back when the vault closes, however it closes. */
  rent: { vaultAccount: bigint; vaultTokenAccount: bigint; total: bigint };
  /** Network fee of the create transaction with one signature, without a priority fee. */
  networkFee: bigint;
  /** The programs charge nothing. Always 0. */
  protocolFee: 0n;
  /** Lamports that leave the sender's wallet at create: SOL vault `amount + rent + fee`, token vault `rent + fee`. */
  lamportsOut: bigint;
  /** Token base units that leave the sender's token account at create. 0 for a SOL vault. */
  tokensOut: bigint;
  /** Lamports that come back to the sender when the vault closes: the rent. */
  lamportsBackOnClose: bigint;
  /** What the create costs the sender for good when the vault is released: the network fee. */
  netCostLamports: bigint;
  /** SOL vault: false when `amount` is under the program minimum of 1,000,000 lamports or above its ceiling of 5 SOL. A token vault: true for any amount > 0; the ceiling of the mint stands on the mint list and is not read here. */
  amountAccepted: boolean;
}

/**
 * What a create will cost, before anything is signed. Reads the rent of the accounts from the cluster; sends
 * nothing. A token release into a wallet that has no token account for the mint also needs the rent of that
 * account, paid by whoever sends the release; it is outside this preview.
 */
export async function previewCreateCost(
  rpc: { getMinimumBalanceForRentExemption(size: bigint): Sent<bigint | number> },
  p: { kind: VaultKind; amount: bigint; signatures?: number },
): Promise<CreateCostPreview> {
  if (typeof p.amount !== "bigint" || p.amount < 0n) throw new RangeError("amount must be a non-negative bigint");
  const rentOf = async (n: number) => BigInt(await rpc.getMinimumBalanceForRentExemption(BigInt(n)).send());
  const vaultAccount = await rentOf(p.kind === "sol" ? VAULT_SIZE : TOKEN_STATE_SIZE);
  const vaultTokenAccount = p.kind === "token" ? await rentOf(TOKEN_ACCOUNT_SIZE) : 0n;
  const total = vaultAccount + vaultTokenAccount;
  const networkFee = BASE_FEE_LAMPORTS_PER_SIGNATURE * BigInt(p.signatures ?? 1);
  return {
    kind: p.kind, amount: p.amount, rent: { vaultAccount, vaultTokenAccount, total }, networkFee, protocolFee: 0n,
    lamportsOut: (p.kind === "sol" ? p.amount : 0n) + total + networkFee,
    tokensOut: p.kind === "token" ? p.amount : 0n,
    lamportsBackOnClose: total, netCostLamports: networkFee,
    amountAccepted: p.kind === "sol" ? p.amount >= MIN_AMOUNT_LAMPORTS && p.amount <= MAX_AMOUNT_LAMPORTS : p.amount > 0n,
  };
}

// ---------------------------------------------------------------- error texts

/** The codes of the vault programs plus what the System Program and the SPL Token program answer inside a vault instruction. */
export type VaultUiErrorCode = VaultErrorCode | "InsufficientLamports" | "TokenInsufficientFunds" | "TokenOwnerMismatch" | "TokenAccountFrozen" | "TokenAmountAboveMaximum" | "VaultAlreadyExists";

export interface VaultErrorText {
  code: VaultUiErrorCode;
  /** A few words for a heading. */
  title: string;
  /** One or two sentences: what happened. */
  message: string;
  /** What the person can do next. */
  nextStep: string;
  /** True when the same request can go through later without a change (a matter of time or of balance). */
  retryLater: boolean;
}

type Entry = Omit<VaultErrorText, "code">;
const T = (title: string, message: string, nextStep: string, retryLater = false): Entry => ({ title, message, nextStep, retryLater });

/** One text per code. `explainVaultError` picks a narrower one from `VAULT_ERROR_TEXT_BY_OPERATION` when it knows the operation. */
export const VAULT_ERROR_TEXT: Readonly<Record<VaultUiErrorCode, Entry>> = {
  IncorrectProgramId: T("Wrong program", "The transaction names a program other than the vault program, the System Program or the classic SPL Token program.", "Update the app. Token-2022 mints are not supported."),
  InvalidInstructionData: T("Request not understood", "The vault program could not read the instruction.", "Update the app and try again."),
  NotEnoughAccountKeys: T("Request incomplete", "The instruction lists fewer accounts than the operation needs.", "Update the app and try again."),
  MissingRequiredSignature: T("Signature missing", "This step needs the signature of the wallet that created the vault.", "Connect the wallet that created the vault and sign again."),
  InvalidArgument: T("Not possible now", "A rule on the amount, the recipient or the time was not met.", "Check the amount, the recipient and the vault's times."),
  AmountBelowMinimum: T("Amount too small", "The SOL vault takes at least 0.001 SOL.", "Enter 0.001 SOL or more."),
  CreatesPaused: T("New vaults are paused", "The program is not taking new vaults now. Vaults that exist work as before: cancel, release and reclaim.", "Try again later."),
  AmountAboveMaximum: T("Amount too large", "One SOL vault takes at most 5 SOL.", "Enter 5 SOL or less, or split the amount."),
  MintNotListed: T("Token not supported yet", "The vault program does not take this token yet.", "Choose a token the vault supports."),
  TokenAmountAboveMaximum: T("Amount too large", "The amount is above the limit of one vault for this token.", "Enter a smaller amount, or split it."),
  InvalidAccountData: T("Account does not fit", "One of the accounts has the wrong shape: wrong mint, wrong owner, not ready, or listed twice.", "Check the token and the recipient, then try again."),
  IllegalOwner: T("Vault not found", "The address is not a live vault. A vault that was cancelled, released or reclaimed is closed and reads like this.", "Refresh the vault's status."),
  UninitializedAccount: T("Vault not found", "The address is not a live vault of this program.", "Refresh the vault's status."),
  InsufficientFunds: T("Vault balance too low", "The vault holds less than the amount it stores.", "Contact support with the vault address."),
  ArithmeticOverflow: T("Number too large", "An amount or a time does not fit into 64 bits.", "Enter a smaller amount."),
  UnsupportedSysvar: T("Clock not readable", "The program could not read the cluster clock.", "Try again in a moment.", true),
  InsufficientLamports: T("Not enough SOL", "The wallet does not hold enough SOL for the amount, the vault's rent and the network fee.", "Add SOL or lower the amount. The rent returns when the vault closes.", true),
  TokenInsufficientFunds: T("Not enough tokens", "The token account holds less than the amount, or the approved amount of a delegate is used up.", "Lower the amount or add tokens.", true),
  TokenOwnerMismatch: T("Token account of another wallet", "The token account is not held by the signing wallet, and the signer is not its approved delegate.", "Choose a token account of the signing wallet."),
  TokenAccountFrozen: T("Token account frozen", "The issuer of the token has frozen one of the token accounts, so tokens cannot move.", "A frozen recipient account blocks release; the sender can reclaim 7 days after the release time.", true),
  VaultAlreadyExists: T("Vault number in use", "A live vault with this number already exists for this wallet.", "Try again: the app picks another number."),
};

/** Narrower texts where the operation says what the code means. */
export const VAULT_ERROR_TEXT_BY_OPERATION: Readonly<Partial<Record<VaultOperation, Partial<Record<VaultUiErrorCode, Entry>>>>> = {
  create: {
    InvalidArgument: T("Check the details", "The recipient is the sender's own wallet, the amount is 0, or the cancel window is outside 1 second to 24 hours.", "Change the recipient, the amount or the window."),
    MissingRequiredSignature: T("Signature missing", "The sending wallet did not sign.", "Sign with the wallet that pays."),
    IllegalOwner: T("Token not supported", "The mint or a token account does not belong to the classic SPL Token program.", "Choose a classic SPL token."),
  },
  cancel: {
    InvalidArgument: T("Cancel window is over", "The release time has passed, so the payment can no longer be cancelled.", "The recipient can be paid now. If nobody releases, the sender can reclaim 7 days after the release time."),
    MissingRequiredSignature: T("Sender's signature needed", "A cancel needs the signature of the wallet that created the vault.", "Connect that wallet and sign again."),
  },
  release: {
    InvalidArgument: T("Not ready yet", "The release time has not come, or the recipient or sender in the request differs from the vault's.", "Wait for the release time and try again.", true),
  },
  reclaim: {
    InvalidArgument: T("Reclaim not open yet", "The sender can reclaim 7 days after the release time.", "Until then anyone can release the payment to the recipient.", true),
    MissingRequiredSignature: T("Sender's signature needed", "A reclaim needs the signature of the wallet that created the vault.", "Connect that wallet and sign again."),
  },
};

/** Every (code, operation) pair with its text: for a translation table or a test that nothing is missing. */
export function allVaultErrorTexts(): VaultErrorText[] {
  const out: VaultErrorText[] = [];
  for (const [code, e] of Object.entries(VAULT_ERROR_TEXT)) out.push({ code: code as VaultUiErrorCode, ...e });
  return out;
}

/**
 * A short text for a failed vault transaction, or null when the failure is not an instruction error
 * (a network error, an expired blockhash, a rejected signature request): keep your own message for those.
 *
 * `e` is what failed: the `err` value of an RPC answer, a thrown Error, or log text. Pass the operation that
 * was sent and the kind of vault. `Custom(1)` means three different things and the kind and the logs tell them
 * apart: the SOL vault's minimum amount, the System Program's "insufficient lamports", and the SPL Token
 * program's "insufficient funds".
 */
export function explainVaultError(e: unknown, o: { operation?: VaultOperation; kind?: VaultKind } = {}): VaultErrorText | null {
  const raw = errorText(e);
  if (!/InstructionError|custom program error|failed:/i.test(raw)) return null;
  const pick = (code: VaultUiErrorCode): VaultErrorText => ({ code, ...((o.operation && VAULT_ERROR_TEXT_BY_OPERATION[o.operation]?.[code]) ?? VAULT_ERROR_TEXT[code]) });
  if (/already in use/i.test(raw)) return pick("VaultAlreadyExists");
  if (/insufficient lamports/i.test(raw)) return pick("InsufficientLamports");
  const custom = /Custom\D{0,12}?(\d+)/.exec(raw) ?? /custom program error: 0x([0-9a-f]+)/i.exec(raw);
  if (custom) {
    const n = /0x/i.test(custom[0]) ? parseInt(custom[1], 16) : Number(custom[1]);
    if (n === 0) return pick("VaultAlreadyExists"); // System Program: the account already exists
    if (n === 1) {
      if (o.kind === "token" || /insufficient funds/i.test(raw)) return pick("TokenInsufficientFunds");
      return pick("AmountBelowMinimum");
    }
    // The vault programs' own codes. The SPL Token program uses 2 and 3 too (mint mismatch, owner mismatch);
    // the vault programs check both before any token call, so a create does not meet them.
    if (n === 2 && (o.operation === undefined || o.operation === "create")) return pick("CreatesPaused");
    if (n === 3 && (o.operation === undefined || o.operation === "create")) return pick(o.kind === "token" ? "TokenAmountAboveMaximum" : "AmountAboveMaximum");
    if (n === 100 && (o.operation === undefined || o.operation === "create")) return pick("MintNotListed");
    if (n === 4 && (o.kind === "token" || /owner does not match/i.test(raw))) return pick("TokenOwnerMismatch");
    if (n === 17 && (o.kind === "token" || /frozen/i.test(raw))) return pick("TokenAccountFrozen");
    return null;
  }
  const v = parseVaultError(e, o.operation ?? null);
  return v ? pick(v.code) : null;
}
