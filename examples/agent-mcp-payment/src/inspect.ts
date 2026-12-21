// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
/**
 * Read an unsigned legacy transaction before signing it. The agent asked a service for a transaction; the bytes
 * that come back are a proposal. These checks compare the proposal with what the agent asked for and refuse
 * anything else: another program, another recipient, another amount, one more signer.
 */
import { getAddressDecoder, type Address } from "@solana/kit";

export const SYSTEM_PROGRAM = "11111111111111111111111111111111" as Address;
export const TOKEN_PROGRAM = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA" as Address;
export const ASSOCIATED_TOKEN_PROGRAM = "ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL" as Address;

export interface ParsedInstruction { program: Address; accounts: Address[]; data: Uint8Array }
export interface ParsedTransaction {
  signaturesNeeded: number;
  signers: Address[];
  feePayer: Address;
  instructions: ParsedInstruction[];
}

/** Parse the wire bytes of a legacy transaction (signature slots, then the message). Versioned messages are refused. */
export function parseLegacyTransaction(wire: Uint8Array): ParsedTransaction {
  let at = 0;
  const need = (n: number) => { if (at + n > wire.length) throw new Error("the transaction bytes end early"); };
  const byte = () => { need(1); return wire[at++]!; };
  const shortVec = () => {
    let value = 0;
    for (let shift = 0; shift <= 14; shift += 7) {
      const b = byte();
      value |= (b & 0x7f) << shift;
      if ((b & 0x80) === 0) return value;
    }
    throw new Error("a length in the transaction is too long");
  };
  const take = (n: number) => { need(n); const out = wire.subarray(at, at + n); at += n; return out; };
  const addressDecoder = getAddressDecoder();

  const signatureSlots = shortVec();
  take(64 * signatureSlots);
  const first = byte();
  if (first & 0x80) throw new Error("a versioned transaction: this example reads legacy transactions only");
  const signaturesNeeded = first;
  byte(); // read-only signed accounts
  byte(); // read-only unsigned accounts
  if (signaturesNeeded !== signatureSlots) throw new Error("the signature slots do not match the message header");
  const keys: Address[] = [];
  for (let n = shortVec(); n > 0; n--) keys.push(addressDecoder.decode(take(32)));
  take(32); // recent blockhash
  const key = (i: number) => { const k = keys[i]; if (k === undefined) throw new Error("an account index points outside the account list"); return k; };
  const instructions: ParsedInstruction[] = [];
  for (let n = shortVec(); n > 0; n--) {
    const program = key(byte());
    const accounts = Array.from(take(shortVec()), key);
    instructions.push({ program, accounts, data: Uint8Array.from(take(shortVec())) });
  }
  if (at !== wire.length) throw new Error("bytes left after the last instruction");
  if (signaturesNeeded < 1 || keys.length < signaturesNeeded) throw new Error("the transaction names no signer");
  return { signaturesNeeded, signers: keys.slice(0, signaturesNeeded), feePayer: keys[0]!, instructions };
}

export interface VaultPrograms { solProgram: Address; tokenProgram: Address }

const u64 = (d: Uint8Array, at: number) => new DataView(d.buffer, d.byteOffset, d.byteLength).getBigUint64(at, true);

/**
 * The create the agent asked for, and nothing else. Returns the list of differences; an empty list means the
 * transaction does what was asked: one signer (the payer), one create of the right vault program with the asked
 * recipient, amount and timer, and for a token the instruction that makes the vault's own token account.
 */
export function checkCreate(tx: ParsedTransaction, want: {
  payer: Address; recipient: Address; amount: bigint; timerSeconds: bigint; mint: Address | null; vault: Address; programs: VaultPrograms;
}): string[] {
  const problems: string[] = [];
  if (tx.signaturesNeeded !== 1 || tx.feePayer !== want.payer) problems.push("the payer must be the one signer and the fee payer");
  const vaultProgram = want.mint === null ? want.programs.solProgram : want.programs.tokenProgram;
  const creates = tx.instructions.filter((ix) => ix.program === vaultProgram);
  const others = tx.instructions.filter((ix) => ix.program !== vaultProgram);
  if (creates.length !== 1) problems.push(`expected one instruction of the vault program ${vaultProgram}, found ${creates.length}`);
  if (want.mint === null) {
    if (others.length > 0) problems.push(`a SOL payment has one instruction; found other programs: ${others.map((o) => o.program).join(", ")}`);
  } else {
    for (const o of others) {
      // CreateIdempotent of the Associated Token Account program: [payer, account, wallet, mint, system, token]
      const ok = o.program === ASSOCIATED_TOKEN_PROGRAM && o.data.length === 1 && o.data[0] === 1 && o.accounts.length === 6
        && o.accounts[0] === want.payer && o.accounts[2] === want.vault && o.accounts[3] === want.mint
        && o.accounts[4] === SYSTEM_PROGRAM && o.accounts[5] === TOKEN_PROGRAM;
      if (!ok) problems.push(`an instruction of ${o.program} that is not the vault's token account`);
    }
  }
  const c = creates[0];
  if (c !== undefined) {
    if (c.data.length !== 32 || c.data[0] !== 0) problems.push("the vault instruction is not a create");
    else {
      if (u64(c.data, 8) !== want.amount) problems.push(`the amount is ${u64(c.data, 8)}, asked ${want.amount}`);
      if (u64(c.data, 16) !== want.timerSeconds) problems.push(`the timer is ${u64(c.data, 16)} s, asked ${want.timerSeconds} s`);
    }
    // The last accounts are the pause account of the vault program and, for a token, its mint list. The program
    // itself refuses any other address there, so a wrong one fails the create and moves nothing.
    const expected = want.mint === null ? 5 : 10;
    if (c.accounts.length !== expected) problems.push(`the create names ${c.accounts.length} accounts, expected ${expected}`);
    if (c.accounts[0] !== want.payer) problems.push("the sender of the vault is not the payer");
    if (c.accounts[1] !== want.vault) problems.push("the vault address differs from the one in the answer");
    if (c.accounts[2] !== want.recipient) problems.push(`the recipient is ${String(c.accounts[2])}, asked ${want.recipient}`);
    if (want.mint === null) {
      if (c.accounts[3] !== SYSTEM_PROGRAM) problems.push("the fourth account is not the System Program");
    } else {
      if (c.accounts[3] !== want.mint) problems.push(`the mint is ${String(c.accounts[3])}, asked ${want.mint}`);
      if (c.accounts[6] !== SYSTEM_PROGRAM || c.accounts[7] !== TOKEN_PROGRAM) problems.push("the program accounts of the create are not the System Program and the SPL Token program");
    }
  }
  return problems;
}

/** A cancel of that vault by its payer, and nothing else. Returns the list of differences. */
export function checkCancel(tx: ParsedTransaction, want: { payer: Address; vault: Address; programs: VaultPrograms }): string[] {
  const problems: string[] = [];
  if (tx.signaturesNeeded !== 1 || tx.feePayer !== want.payer) problems.push("the payer must be the one signer and the fee payer");
  if (tx.instructions.length !== 1) problems.push(`a cancel has one instruction, found ${tx.instructions.length}`);
  const c = tx.instructions[0];
  if (c !== undefined) {
    if (c.program !== want.programs.solProgram && c.program !== want.programs.tokenProgram) problems.push(`the program ${c.program} is not a vault program`);
    if (c.data.length !== 1 || c.data[0] !== 1) problems.push("the instruction is not a cancel");
    if (c.accounts[0] !== want.payer || c.accounts[1] !== want.vault) problems.push("the cancel does not name this payer and this vault");
  }
  return problems;
}
