// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
/**
 * Protected Transfer in six calls: checkRecipient, createVault, cancel, release, reclaim, getVault.
 *
 * A vault holds SOL or a listed token for a recipient until a release time. Before that time the sender can
 * cancel and take everything back. From that time on anyone can release to the recipient. Seven days later the
 * sender can reclaim a vault nobody released.
 *
 * Every call that changes the chain returns instructions. You sign and send them with your own signer, or pass
 * them to `send`. This package creates, reads and stores no key.
 */
import {
  appendTransactionMessageInstructions, createTransactionMessage, getBase64EncodedWireTransaction, getSignatureFromTransaction, pipe,
  setTransactionMessageFeePayerSigner, setTransactionMessageLifetimeUsingBlockhash, signTransactionMessageWithSigners,
  type Address, type Instruction, type TransactionSigner,
} from "@solana/kit";
import { MAX_AMOUNT_LAMPORTS, MIN_AMOUNT_LAMPORTS, fetchPause } from "../../client/src/sol/index.ts";
import { fetchMintList, findAssociatedTokenAddress } from "../../client/src/token/index.ts";
import {
  DEVNET_PROGRAMS, VaultError, getVaultStatus, parseVaultError, solVault, tokenVault,
  type VaultErrorCode, type VaultOperation, type VaultStatus, type VaultStatusRpc,
} from "../../client/src/vault/index.ts";

export { DEVNET_PROGRAMS, VaultError, parseVaultError, MAX_AMOUNT_LAMPORTS, MIN_AMOUNT_LAMPORTS };
export type { VaultErrorCode, VaultOperation, VaultStatus };
export type Programs = { sol: Address; token: Address };

type Sent<T> = { send(): Promise<T> };
/** The RPC calls this package makes. `createSolanaRpc(url)` from @solana/kit gives all of them. */
export interface VaultSdkRpc extends VaultStatusRpc {
  getMinimumBalanceForRentExemption(size: bigint): Sent<bigint | number>;
}

// ---------------------------------------------------------------- errors

/** A vault that is not there, or an operation the vault's state does not allow. Thrown before anything is sent. */
export class VaultStateError extends Error {
  readonly code: "VaultNotFound" | "VaultClosed" | "NotTheSender";
  constructor(code: VaultStateError["code"], message: string) {
    super(message);
    this.name = "VaultStateError";
    this.code = code;
  }
}

/** The recipient check did not return a result: the service refused the call or could not be reached. */
export class RecipientCheckError extends Error {
  /** HTTP status, or 0 when no answer came. */
  readonly status: number;
  /** The service's error code, for example `unauthorized`, `rate_limited`, `invalid_address`; `network` when no answer came. */
  readonly code: string;
  constructor(status: number, code: string, message: string) {
    super(message);
    this.name = "RecipientCheckError";
    this.status = status;
    this.code = code;
  }
}

/** A transaction that was sent and failed, or was not confirmed in time. `vaultError` is set when a vault program refused it. */
export class SendError extends Error {
  readonly signature: string | null;
  readonly vaultError: VaultError | null;
  constructor(message: string, signature: string | null, vaultError: VaultError | null, cause?: unknown) {
    super(message, cause === undefined ? undefined : { cause });
    this.name = "SendError";
    this.signature = signature;
    this.vaultError = vaultError;
  }
}

const refused = (code: VaultErrorCode, operation: VaultOperation): VaultError =>
  new VaultError(code, { instructionIndex: null, operation, raw: `refused before sending: ${code}` });

// ---------------------------------------------------------------- recipient check

export interface RecipientCheck {
  /** `allow`: no warning found. `review`: read the reasons before you send. `block`: the address is not a wallet that can receive this payment. */
  decision: "allow" | "review" | "block";
  reasons: { code: string; text: string }[];
  /** `wallet`, `token_mint`, `program`, or null when the service did not say. */
  accountKind: string | null;
  /** The whole answer of the service. */
  raw: unknown;
}

export interface CheckRecipientParams {
  /** The address that will receive the payment. */
  to: string;
  /** The paying address. With it the check also says whether the two have a transfer between them. */
  from?: string;
  /** Your key from noventia.xyz/cabinet. Without one the call uses the limited endpoint with no key. */
  apiKey?: string;
  /** Default: https://core.noventia.app */
  baseUrl?: string;
  /** Default: the global fetch. */
  fetch?: typeof fetch;
}

/** Ask the Noventia recipient check about an address before you pay it. The check reads mainnet history. */
export async function checkRecipient(p: CheckRecipientParams): Promise<RecipientCheck> {
  const base = (p.baseUrl ?? "https://core.noventia.app").replace(/\/+$/, "");
  const path = p.apiKey ? "/v1/public/recipient" : "/v1/check/recipient";
  const headers: Record<string, string> = { "content-type": "application/json" };
  if (p.apiKey) headers["authorization"] = `Bearer ${p.apiKey}`;
  let res: Response;
  try {
    res = await (p.fetch ?? fetch)(base + path, { method: "POST", headers, body: JSON.stringify(p.from ? { to: p.to, from: p.from } : { to: p.to }) });
  } catch (e) {
    throw new RecipientCheckError(0, "network", `The recipient check could not be reached: ${e instanceof Error ? e.message : String(e)}`);
  }
  const body = (await res.json().catch(() => null)) as { verdict?: { decision?: string; reasons?: { code?: string; text?: string; message?: string }[] }; account?: { kind?: string }; error?: { code?: string; message?: string } } | null;
  const decision = body?.verdict?.decision;
  if (!res.ok || (decision !== "allow" && decision !== "review" && decision !== "block")) {
    throw new RecipientCheckError(res.status, body?.error?.code ?? "unexpected_answer", body?.error?.message ?? `The recipient check answered with status ${res.status} and no result.`);
  }
  return {
    decision,
    reasons: (body?.verdict?.reasons ?? []).map((r) => ({ code: String(r.code ?? ""), text: String(r.text ?? r.message ?? "") })),
    accountKind: body?.account?.kind ?? null,
    raw: body,
  };
}

// ---------------------------------------------------------------- create

export interface CreateVaultParams {
  rpc: VaultSdkRpc;
  /** The paying wallet: a signer, or an address when you only build the instructions. */
  sender: Address | TransactionSigner;
  recipient: Address;
  /** Lamports, or base units of `mint`. */
  amount: bigint;
  /** A classic SPL Token mint on the program's list. Leave out for SOL. */
  mint?: Address;
  /** Seconds until release opens and cancel closes: 30 to 86,400. Default 60. */
  delaySeconds?: bigint;
  /** Any u32 the sender has no live vault for. Default: a random one. */
  nonce?: number;
  /** Default: the devnet programs. */
  programs?: Programs;
  /**
   * Default true: read the pause state and, for a token, the mint list first, and throw the same typed
   * `VaultError` the program would return (`CreatesPaused`, `MintNotListed`, `AmountAboveMaximum`) before
   * anything is sent. The SOL minimum and maximum are checked on every call. The program applies the rules
   * again on chain.
   */
  precheck?: boolean;
}

export interface CreatedVault {
  /** Send these in one transaction, in this order. */
  instructions: Instruction[];
  /** The address to keep: every later call takes it. */
  vault: Address;
  kind: "sol" | "token";
  nonce: number;
}

const randomNonce = (): number => globalThis.crypto.getRandomValues(new Uint32Array(1))[0]!;

/** Lock SOL or a listed token for a recipient. Nothing moves until you sign and send the instructions. */
export async function createVault(p: CreateVaultParams): Promise<CreatedVault> {
  const programs = p.programs ?? DEVNET_PROGRAMS;
  const nonce = p.nonce ?? randomNonce();
  const kind = p.mint === undefined ? "sol" : "token";
  // The SOL limits are fixed in the program, so they are checked on every call.
  if (kind === "sol") {
    if (p.amount < MIN_AMOUNT_LAMPORTS) throw refused("AmountBelowMinimum", "create");
    if (p.amount > MAX_AMOUNT_LAMPORTS) throw refused("AmountAboveMaximum", "create");
  }
  if (p.precheck !== false) {
    if ((await fetchPause(p.rpc, programs[kind])).paused) throw refused("CreatesPaused", "create");
    if (p.mint !== undefined) {
      const listed = (await fetchMintList(p.rpc, programs.token)).find((m) => m.mint === p.mint);
      if (listed === undefined) throw refused("MintNotListed", "create");
      if (p.amount > listed.cap) throw refused("AmountAboveMaximum", "create");
    }
  }
  if (p.mint === undefined) {
    const built = await solVault.create({ rpc: p.rpc, sender: p.sender, recipient: p.recipient, nonce, amount: p.amount, delaySeconds: p.delaySeconds, programId: programs.sol });
    return { instructions: built.instructions, vault: built.vault, kind, nonce };
  }
  const built = await tokenVault.create({ rpc: p.rpc, sender: p.sender, recipient: p.recipient, mint: p.mint, nonce, amount: p.amount, delaySeconds: p.delaySeconds, programId: programs.token });
  return { instructions: built.instructions, vault: built.state, kind, nonce };
}

// ---------------------------------------------------------------- read

export interface GetVaultOptions {
  programs?: Programs;
  /** For a closed vault: how many of its latest transactions to read at most. Default 10. */
  maxTransactions?: number;
}

/**
 * A vault by its address, live or closed. A closed vault has no account, so its end (cancel, release or reclaim,
 * with the transaction) is read from the transactions of its address. Null when no vault is found at the address.
 */
export function getVault(rpc: VaultStatusRpc, vault: Address, o: GetVaultOptions = {}): Promise<VaultStatus | null> {
  return getVaultStatus(rpc, vault, { programs: o.programs ?? DEVNET_PROGRAMS, maxTransactions: o.maxTransactions });
}

async function liveVault(rpc: VaultStatusRpc, vault: Address, programs: Programs | undefined): Promise<VaultStatus & { sender: Address; recipient: Address }> {
  const v = await getVault(rpc, vault, { programs, maxTransactions: 5 });
  if (v === null) throw new VaultStateError("VaultNotFound", `No vault at ${vault}.`);
  if (!v.live || v.sender === null || v.recipient === null) throw new VaultStateError("VaultClosed", `The vault at ${vault} is closed${v.closed ? ` (${v.closed.by}, transaction ${v.closed.signature})` : ""}.`);
  return v as VaultStatus & { sender: Address; recipient: Address };
}

// ---------------------------------------------------------------- close

export interface SenderCallParams {
  rpc: VaultStatusRpc;
  /** The vault's stored sender: a signer, or its address when you only build the instructions. */
  sender: Address | TransactionSigner;
  vault: Address;
  programs?: Programs;
}

async function senderCall(operation: "cancel" | "reclaim", p: SenderCallParams): Promise<{ instructions: Instruction[] }> {
  const programs = p.programs ?? DEVNET_PROGRAMS;
  const v = await liveVault(p.rpc, p.vault, programs);
  const sender = typeof p.sender === "string" ? p.sender : p.sender.address;
  if (v.sender !== sender) throw new VaultStateError("NotTheSender", `The vault at ${p.vault} was created by ${v.sender}. Only that wallet can ${operation}.`);
  if (!v.can[operation]) throw refused("InvalidArgument", operation);
  if (v.kind === "sol") return { instructions: solVault[operation]({ sender: p.sender, vault: p.vault, programId: programs.sol }).instructions };
  const stored = { sender: v.sender, recipient: v.recipient, mint: v.mint!, vaultTokenAccount: await vaultTokenAccount(v) };
  return { instructions: (await tokenVault[operation]({ sender: p.sender, state: p.vault, stored, programId: programs.token })).instructions };
}

const vaultTokenAccount = (v: VaultStatus): Promise<Address> => findAssociatedTokenAddress({ owner: v.vault, mint: v.mint! });

/** The sender takes everything back. Open until the release time. */
export const cancel = (p: SenderCallParams): Promise<{ instructions: Instruction[] }> => senderCall("cancel", p);

/** The sender takes back a vault nobody released. Opens 7 days after the release time. */
export const reclaim = (p: SenderCallParams): Promise<{ instructions: Instruction[] }> => senderCall("reclaim", p);

export interface ReleaseParams {
  rpc: VaultStatusRpc;
  vault: Address;
  /** Token vault: when set, this fee payer also creates the recipient's token account if it is missing. */
  payer?: Address | TransactionSigner;
  programs?: Programs;
}

/** Pay the recipient. Anyone can send it once the release time has come. */
export async function release(p: ReleaseParams): Promise<{ instructions: Instruction[] }> {
  const programs = p.programs ?? DEVNET_PROGRAMS;
  const v = await liveVault(p.rpc, p.vault, programs);
  if (!v.can.release) throw refused("InvalidArgument", "release");
  if (v.kind === "sol") return { instructions: solVault.release({ vault: p.vault, state: { recipient: v.recipient, sender: v.sender }, programId: programs.sol }).instructions };
  const stored = { sender: v.sender, recipient: v.recipient, mint: v.mint!, vaultTokenAccount: await vaultTokenAccount(v) };
  return { instructions: (await tokenVault.release({ state: p.vault, stored, createRecipientTokenAccount: p.payer, programId: programs.token })).instructions };
}

// ---------------------------------------------------------------- send

/** What `send` needs beyond reads. `createSolanaRpc(url)` gives all of it. */
export interface SendRpc {
  getLatestBlockhash(): Sent<{ value: { blockhash: string; lastValidBlockHeight: bigint } }>;
  sendTransaction(tx: never, c: { encoding: "base64" }): Sent<string>;
  getSignatureStatuses(signatures: never): Sent<{ value: readonly ({ err: unknown; confirmationStatus?: string | null } | null)[] }>;
}

/**
 * Sign the instructions with your signer as the fee payer, send them and wait until the cluster confirms.
 * Returns the transaction signature. A refusal by a vault program is thrown as `SendError` with `vaultError` set.
 */
export async function send(p: { rpc: SendRpc; signer: TransactionSigner; instructions: readonly Instruction[]; operation?: VaultOperation; timeoutSeconds?: number }): Promise<string> {
  const { value: blockhash } = await p.rpc.getLatestBlockhash().send();
  const message = pipe(
    createTransactionMessage({ version: 0 }),
    (m) => setTransactionMessageFeePayerSigner(p.signer, m),
    (m) => setTransactionMessageLifetimeUsingBlockhash(blockhash as never, m),
    (m) => appendTransactionMessageInstructions(p.instructions, m),
  );
  const tx = await signTransactionMessageWithSigners(message);
  const signature = getSignatureFromTransaction(tx);
  try {
    await p.rpc.sendTransaction(getBase64EncodedWireTransaction(tx) as never, { encoding: "base64" }).send();
  } catch (e) {
    const vaultError = parseVaultError(e, p.operation ?? null);
    throw new SendError(vaultError?.message ?? `The transaction was refused: ${e instanceof Error ? e.message : String(e)}`, null, vaultError, e);
  }
  const rounds = Math.max(1, (p.timeoutSeconds ?? 60) * 2);
  for (let i = 0; i < rounds; i++) {
    const { value } = await p.rpc.getSignatureStatuses([signature] as never).send();
    const status = value[0];
    if (status?.err) {
      const vaultError = parseVaultError(status.err, p.operation ?? null);
      throw new SendError(vaultError?.message ?? `Transaction ${signature} failed.`, signature, vaultError, status.err);
    }
    if (status?.confirmationStatus === "confirmed" || status?.confirmationStatus === "finalized") return signature;
    await new Promise((r) => setTimeout(r, 500));
  }
  throw new SendError(`Transaction ${signature} was not confirmed within ${p.timeoutSeconds ?? 60} s.`, signature, null);
}
