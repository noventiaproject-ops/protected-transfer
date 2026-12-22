// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
/**
 * One entry point for both vault programs: `solVault` and `tokenVault`, each with create, cancel, release and
 * reclaim. Every call returns the instructions to send and the accounts by name, in the order the program reads
 * them (docs/vault-protocol.md). `parseVaultError` turns a failed transaction into a typed `VaultError`.
 *
 * This layer builds instructions and reads accounts. It sends nothing and holds no key: you pass a
 * `TransactionSigner` (or an address, for a dry run) and send the instructions with your own stack.
 */
import type { Address, Instruction } from "@solana/kit";
import {
  RECLAIM_DELAY_SECONDS, SYSTEM_PROGRAM_ADDRESS, fetchVault, getCancelInstruction, getCreateInstruction, getReclaimInstruction,
  getReleaseInstruction, getVaultRent, type AddressOrSigner, type VaultRpc, type VaultState,
} from "../sol/index.ts";
import {
  TOKEN_PROGRAM_ADDRESS, fetchTokenVault, findAssociatedTokenAddress, getCreateAssociatedTokenAccountIdempotentInstruction,
  getCreateVaultTokenAccountInstruction, getTokenCancelInstruction, getTokenCreateInstruction, getTokenReclaimInstruction,
  getTokenReleaseInstruction, getTokenStateRent, type TokenRpc, type TokenVaultState,
} from "../token/index.ts";

/** The devnet deployment (config/devnet-program-ids.json). Both programs refuse to run at any other address. */
export const DEVNET_PROGRAMS = {
  sol: "98nkVrG2a1agCdsSVQxGjJDZsn5kVrjU7paHbUrkpR5D" as Address,
  token: "8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo" as Address,
} as const;

export type VaultOperation = "create" | "cancel" | "release" | "reclaim";

// ---------------------------------------------------------------- stages

export type VaultStage = "open" | "releasable" | "reclaimable";

/** Where a live vault is in its life, by the cluster clock. A closed vault has no stage: its account is gone. */
export function vaultStage(v: { releaseAt: bigint }, nowUnix: bigint): VaultStage {
  if (nowUnix < v.releaseAt) return "open";
  return nowUnix >= v.releaseAt + RECLAIM_DELAY_SECONDS ? "reclaimable" : "releasable";
}

/** Who can do what at a stage. */
export const ALLOWED: Readonly<Record<VaultStage, readonly VaultOperation[]>> = {
  open: ["cancel"],
  releasable: ["release"],
  reclaimable: ["release", "reclaim"],
};

// ---------------------------------------------------------------- errors

export type VaultErrorCode =
  | "IncorrectProgramId"
  | "InvalidInstructionData"
  | "NotEnoughAccountKeys"
  | "MissingRequiredSignature"
  | "InvalidArgument"
  | "AmountBelowMinimum" // Custom(1), SOL vault create
  | "CreatesPaused" // Custom(2), any create while new creates are paused
  | "AmountAboveMaximum" // Custom(3), any create: above 5 SOL, or above the mint's ceiling on the program's list
  | "MintNotListed" // Custom(100), token vault create: the mint is not on the program's list
  | "InvalidAccountData"
  | "IllegalOwner"
  | "UninitializedAccount"
  | "InsufficientFunds"
  | "ArithmeticOverflow"
  | "UnsupportedSysvar";

const NAMES: readonly Exclude<VaultErrorCode, "AmountBelowMinimum" | "CreatesPaused" | "AmountAboveMaximum" | "MintNotListed">[] = [
  "IncorrectProgramId", "InvalidInstructionData", "NotEnoughAccountKeys", "MissingRequiredSignature", "InvalidArgument",
  "InvalidAccountData", "IllegalOwner", "UninitializedAccount", "InsufficientFunds", "ArithmeticOverflow", "UnsupportedSysvar",
];

const GENERAL: Readonly<Record<VaultErrorCode, string>> = {
  IncorrectProgramId: "The program id, the System Program or the Token Program in the instruction is not the expected one.",
  InvalidInstructionData: "The instruction data is empty, has an unknown tag, or is shorter than create needs.",
  NotEnoughAccountKeys: "The instruction lists fewer accounts than the operation needs.",
  MissingRequiredSignature: "The sender did not sign, or the signing account is not the vault's stored sender.",
  InvalidArgument: "A rule on the arguments or on the time was not met.",
  AmountBelowMinimum: "The SOL amount is below the minimum of 1,000,000 lamports.",
  CreatesPaused: "New vaults are paused. Vaults that exist can be cancelled, released and reclaimed as before.",
  AmountAboveMaximum: "The amount is above the maximum for one vault: 5,000,000,000 lamports for SOL, the mint's ceiling on the program's list for a token.",
  MintNotListed: "The token program does not take this mint: it is not on the program's list.",
  InvalidAccountData: "An account has the wrong shape: listed twice, not writable, wrong size, or a token account with the wrong mint, owner or state.",
  IllegalOwner: "An account is not owned by the program that must own it. For a vault this is also what a closed vault looks like.",
  UninitializedAccount: "The account is not a live vault of this program.",
  InsufficientFunds: "The vault holds less than its stored amount.",
  ArithmeticOverflow: "A sum of two amounts or times does not fit into 64 bits.",
  UnsupportedSysvar: "The cluster clock could not be read.",
};

const BY_OPERATION: Partial<Record<VaultOperation, Partial<Record<VaultErrorCode, string>>>> = {
  create: {
    InvalidArgument: "Create was refused: the recipient equals the sender, the amount is 0, or the delay is outside 1 to 86,400 seconds.",
    MissingRequiredSignature: "Create was refused: the sender account is not marked as a signer.",
  },
  cancel: {
    InvalidArgument: "Cancel was refused: the release time has passed. From now on the vault can be released, and the sender can reclaim 7 days after the release time.",
    MissingRequiredSignature: "Cancel was refused: it needs the signature of the vault's stored sender.",
  },
  release: {
    InvalidArgument: "Release was refused: the release time has not come yet, or the recipient or sender account differs from the one stored in the vault.",
  },
  reclaim: {
    InvalidArgument: "Reclaim was refused: it opens 7 days after the release time.",
    MissingRequiredSignature: "Reclaim was refused: it needs the signature of the vault's stored sender.",
  },
};

export class VaultError extends Error {
  readonly code: VaultErrorCode;
  /** Index of the failed instruction in the transaction, when the source names it. */
  readonly instructionIndex: number | null;
  readonly operation: VaultOperation | null;
  /** What was parsed, as text. */
  readonly raw: string;
  constructor(code: VaultErrorCode, o: { instructionIndex: number | null; operation: VaultOperation | null; raw: string }) {
    super((o.operation && BY_OPERATION[o.operation]?.[code]) ?? GENERAL[code]);
    this.name = "VaultError";
    this.code = code;
    this.instructionIndex = o.instructionIndex;
    this.operation = o.operation;
    this.raw = o.raw;
  }
}

/** The instruction error codes of @solana/kit (`context.__code` of a SolanaError) for the errors the vault programs return. */
const KIT_CODES: Readonly<Record<number, Exclude<VaultErrorCode, "AmountBelowMinimum" | "CreatesPaused" | "AmountAboveMaximum" | "MintNotListed">>> = {
  4615002: "InvalidArgument", 4615003: "InvalidInstructionData", 4615004: "InvalidAccountData", 4615006: "InsufficientFunds",
  4615007: "IncorrectProgramId", 4615008: "MissingRequiredSignature", 4615010: "UninitializedAccount", 4615020: "NotEnoughAccountKeys",
  4615048: "ArithmeticOverflow", 4615049: "UnsupportedSysvar", 4615050: "IllegalOwner",
};
const KIT_CUSTOM = 4615026;
const KIT_INSTRUCTION_ERRORS = [4615000, 4615054] as const;

/**
 * A SolanaError of @solana/kit, alone or as the `cause` of a failed send or simulation, carries the instruction
 * error as a number in `context.__code` with the instruction in `context.index`. This writes it in the usual
 * form, `InstructionError(0, IllegalOwner)` or `InstructionError(0, Custom(1))`, so one reader serves every source.
 */
function kitInstructionError(x: object): string | null {
  const ctx = (x as { context?: { __code?: unknown; index?: unknown; code?: unknown } }).context;
  const n = ctx?.__code;
  if (typeof n !== "number" || n < KIT_INSTRUCTION_ERRORS[0] || n > KIT_INSTRUCTION_ERRORS[1]) return null;
  const index = typeof ctx?.index === "number" ? ctx.index : 0;
  const what = n === KIT_CUSTOM ? `Custom(${Number(ctx?.code)})` : KIT_CODES[n] ?? "Other";
  return `InstructionError(${index}, ${what})`;
}

function text(e: unknown): string {
  if (typeof e === "string") return e;
  const parts: string[] = [];
  const seen = new Set<unknown>();
  for (let x: unknown = e; x && typeof x === "object" && !seen.has(x); x = (x as { cause?: unknown }).cause) {
    seen.add(x);
    const kit = kitInstructionError(x);
    if (kit) parts.unshift(kit);
    if (x instanceof Error) parts.push(x.message);
    try {
      parts.push(JSON.stringify(x, (_k, v) => (typeof v === "bigint" ? v.toString() : v)));
      const ctx = (x as { context?: unknown }).context;
      if (ctx) parts.push(JSON.stringify(ctx, (_k, v) => (typeof v === "bigint" ? v.toString() : v)));
    } catch { /* not serialisable: the message is enough */ }
  }
  return parts.join(" ");
}

/** Everything readable in a thrown value, an RPC `err` value or log text, as one string. */
export const errorText: (e: unknown) => string = text;

/**
 * Read a vault program error out of a failed transaction. Accepts what the usual sources give:
 * the `err` value of an RPC answer (`{ InstructionError: [0, "InvalidArgument"] }`,
 * `{ InstructionError: [0, { Custom: 1 }] }`), a thrown Error that carries such a value or its text,
 * plain text such as `InstructionError(0, InvalidArgument)`, or a SolanaError of @solana/kit, as thrown by
 * `sendTransaction(...).send()` when the preflight simulation fails (the instruction error is its `cause`).
 * Returns null when no instruction error of the vault programs is found, so the caller keeps its own error.
 * Pass the operation you sent to get a message that says what it means for that operation.
 */
export function parseVaultError(e: unknown, operation: VaultOperation | null = null): VaultError | null {
  const raw = text(e);
  if (!/InstructionError/.test(raw)) return null;
  // the index is the number that follows "InstructionError": `(0, …`, `":[0, …`, `{ index: 0, …`
  const idx = /InstructionError\D{0,40}?(\d+)/.exec(raw);
  const instructionIndex = idx ? Number(idx[1]) : null;
  // `{"Custom":1}`, `Custom(1)`, `Custom { code: 1 }`
  const custom = /Custom\D{0,12}?(\d+)/.exec(raw);
  if (custom) {
    const n = Number(custom[1]);
    const code = n === 1 ? "AmountBelowMinimum" : n === 2 ? "CreatesPaused" : n === 3 ? "AmountAboveMaximum" : n === 100 ? "MintNotListed" : null;
    return code === null ? null : new VaultError(code, { instructionIndex, operation, raw });
  }
  for (const n of NAMES) if (new RegExp(`\\b${n}\\b`).test(raw)) return new VaultError(n, { instructionIndex, operation, raw });
  return null;
}

// ---------------------------------------------------------------- SOL vault

export interface Built<A> {
  /** Send these in one transaction, in this order. */
  instructions: Instruction[];
  /** The accounts of the vault instruction by name. */
  accounts: A;
}
export interface SolCreateAccounts { sender: Address; vault: Address; recipient: Address; systemProgram: Address; /** The pause account of the program: read by every create. */ pause: Address }
export interface SolSenderAccounts { sender: Address; vault: Address }
export interface SolReleaseAccounts { vault: Address; recipient: Address; sender: Address }
const addressOf = (a: AddressOrSigner): Address => (typeof a === "string" ? a : a.address);

export const solVault = {
  /** Lock `amount` lamports for `recipient`. `rpc` is read once for the rent of the 96 byte vault account. */
  async create(p: { rpc: Pick<VaultRpc, "getMinimumBalanceForRentExemption">; sender: AddressOrSigner; recipient: Address; nonce: number; amount: bigint; delaySeconds?: bigint; programId?: Address }): Promise<Built<SolCreateAccounts> & { vault: Address; bump: number }> {
    const ix = await getCreateInstruction({ programId: p.programId ?? DEVNET_PROGRAMS.sol, sender: p.sender, recipient: p.recipient, nonce: p.nonce, amount: p.amount, delaySeconds: p.delaySeconds, rentLamports: await getVaultRent(p.rpc) });
    return { instructions: [ix], accounts: { sender: addressOf(p.sender), vault: ix.vault, recipient: p.recipient, systemProgram: SYSTEM_PROGRAM_ADDRESS, pause: ix.accounts![4].address }, vault: ix.vault, bump: ix.bump };
  },
  /** The stored sender takes everything back before the release time. */
  cancel(p: { sender: AddressOrSigner; vault: Address; programId?: Address }): Built<SolSenderAccounts> {
    return { instructions: [getCancelInstruction({ programId: p.programId ?? DEVNET_PROGRAMS.sol, sender: p.sender, vault: p.vault })], accounts: { sender: addressOf(p.sender), vault: p.vault } };
  },
  /** The stored sender takes everything back 7 days after the release time, if nobody released. */
  reclaim(p: { sender: AddressOrSigner; vault: Address; programId?: Address }): Built<SolSenderAccounts> {
    return { instructions: [getReclaimInstruction({ programId: p.programId ?? DEVNET_PROGRAMS.sol, sender: p.sender, vault: p.vault })], accounts: { sender: addressOf(p.sender), vault: p.vault } };
  },
  /** Anyone, after the release time. Pass the vault state (from `fetch`) so the stored recipient and sender are used. */
  release(p: { vault: Address; state: Pick<VaultState, "recipient" | "sender">; programId?: Address }): Built<SolReleaseAccounts> {
    return { instructions: [getReleaseInstruction({ programId: p.programId ?? DEVNET_PROGRAMS.sol, vault: p.vault, recipient: p.state.recipient, sender: p.state.sender })], accounts: { vault: p.vault, recipient: p.state.recipient, sender: p.state.sender } };
  },
  /** The live vault at this address, or null when it is closed or is not a vault of the program. */
  fetch(rpc: Pick<VaultRpc, "getAccountInfo">, vault: Address, programId: Address = DEVNET_PROGRAMS.sol): Promise<VaultState | null> {
    return fetchVault(rpc, programId, vault);
  },
};

// ---------------------------------------------------------------- token vault

export interface TokenCreateAccounts { sender: Address; state: Address; recipient: Address; mint: Address; senderTokenAccount: Address; vaultTokenAccount: Address; systemProgram: Address; tokenProgram: Address; pause: Address; /** The mint list of the token program: read by every create. */ mintList: Address }
export interface TokenSenderAccounts { sender: Address; state: Address; mint: Address; vaultTokenAccount: Address; senderTokenAccount: Address; tokenProgram: Address }
export interface TokenReleaseAccounts { state: Address; mint: Address; vaultTokenAccount: Address; recipientTokenAccount: Address; sender: Address; tokenProgram: Address }
type TokenStored = Pick<TokenVaultState, "sender" | "recipient" | "mint" | "vaultTokenAccount">;

export const tokenVault = {
  /**
   * Lock `amount` base units of a classic SPL Token mint for `recipient` (a wallet address).
   * Two instructions: the vault token account (the associated token account of the state address) and create.
   * `senderTokenAccount` defaults to the sender's associated token account.
   */
  async create(p: { rpc: Pick<TokenRpc, "getMinimumBalanceForRentExemption">; sender: AddressOrSigner; recipient: Address; mint: Address; nonce: number; amount: bigint; delaySeconds?: bigint; senderTokenAccount?: Address; programId?: Address }): Promise<Built<TokenCreateAccounts> & { state: Address; bump: number }> {
    const programId = p.programId ?? DEVNET_PROGRAMS.token;
    const sender = addressOf(p.sender);
    const senderTokenAccount = p.senderTokenAccount ?? (await findAssociatedTokenAddress({ owner: sender, mint: p.mint }));
    const vta = await getCreateVaultTokenAccountInstruction({ programId, payer: p.sender, sender, nonce: p.nonce, mint: p.mint });
    const ix = await getTokenCreateInstruction({ programId, sender: p.sender, recipient: p.recipient, mint: p.mint, senderTokenAccount, nonce: p.nonce, amount: p.amount, delaySeconds: p.delaySeconds, rentLamports: await getTokenStateRent(p.rpc) });
    return {
      instructions: [vta, ix],
      accounts: { sender, state: ix.state, recipient: p.recipient, mint: p.mint, senderTokenAccount, vaultTokenAccount: ix.vaultTokenAccount, systemProgram: SYSTEM_PROGRAM_ADDRESS, tokenProgram: TOKEN_PROGRAM_ADDRESS, pause: ix.accounts![8].address, mintList: ix.accounts![9].address },
      state: ix.state,
      bump: ix.bump,
    };
  },
  async cancel(p: { sender: AddressOrSigner; state: Address; stored: TokenStored; senderTokenAccount?: Address; programId?: Address }): Promise<Built<TokenSenderAccounts>> {
    const a = await senderSide(p);
    return { instructions: [getTokenCancelInstruction({ programId: p.programId ?? DEVNET_PROGRAMS.token, state: p.state, mint: a.mint, vaultTokenAccount: a.vaultTokenAccount, sender: p.sender, senderTokenAccount: a.senderTokenAccount })], accounts: a };
  },
  async reclaim(p: { sender: AddressOrSigner; state: Address; stored: TokenStored; senderTokenAccount?: Address; programId?: Address }): Promise<Built<TokenSenderAccounts>> {
    const a = await senderSide(p);
    return { instructions: [getTokenReclaimInstruction({ programId: p.programId ?? DEVNET_PROGRAMS.token, state: p.state, mint: a.mint, vaultTokenAccount: a.vaultTokenAccount, sender: p.sender, senderTokenAccount: a.senderTokenAccount })], accounts: a };
  },
  /**
   * Anyone, after the release time. The tokens go to the recipient's associated token account.
   * With `createRecipientTokenAccount` (the fee payer), that account is created in the same transaction if it is missing.
   */
  async release(p: { state: Address; stored: TokenStored; createRecipientTokenAccount?: AddressOrSigner; programId?: Address }): Promise<Built<TokenReleaseAccounts>> {
    const recipientTokenAccount = await findAssociatedTokenAddress({ owner: p.stored.recipient, mint: p.stored.mint });
    const ix = getTokenReleaseInstruction({ programId: p.programId ?? DEVNET_PROGRAMS.token, state: p.state, mint: p.stored.mint, vaultTokenAccount: p.stored.vaultTokenAccount, recipientTokenAccount, sender: p.stored.sender });
    const pre = p.createRecipientTokenAccount ? [await getCreateAssociatedTokenAccountIdempotentInstruction({ payer: p.createRecipientTokenAccount, owner: p.stored.recipient, mint: p.stored.mint })] : [];
    return { instructions: [...pre, ix], accounts: { state: p.state, mint: p.stored.mint, vaultTokenAccount: p.stored.vaultTokenAccount, recipientTokenAccount, sender: p.stored.sender, tokenProgram: TOKEN_PROGRAM_ADDRESS } };
  },
  /** The live vault state at this address, or null when it is closed or is not a vault of the program. */
  fetch(rpc: Pick<TokenRpc, "getAccountInfo">, state: Address, programId: Address = DEVNET_PROGRAMS.token): Promise<TokenVaultState | null> {
    return fetchTokenVault(rpc, programId, state);
  },
};

async function senderSide(p: { sender: AddressOrSigner; state: Address; stored: TokenStored; senderTokenAccount?: Address }): Promise<TokenSenderAccounts> {
  const sender = addressOf(p.sender);
  const senderTokenAccount = p.senderTokenAccount ?? (await findAssociatedTokenAddress({ owner: p.stored.sender, mint: p.stored.mint }));
  return { sender, state: p.state, mint: p.stored.mint, vaultTokenAccount: p.stored.vaultTokenAccount, senderTokenAccount, tokenProgram: TOKEN_PROGRAM_ADDRESS };
}

export type { VaultState, TokenVaultState, AddressOrSigner };
export * from "./ui.ts";
