// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
/**
 * Tests of src/vault: both compiled vault programs in LiteSVM (signature verification off, fixed test
 * addresses, nothing deployed, no key). The programs are loaded at their declared devnet ids.
 */
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { test } from "node:test";
import {
  appendTransactionMessageInstructions, compileTransaction, createTransactionMessage, getAddressDecoder, getAddressEncoder, lamports, pipe,
  setTransactionMessageFeePayer, setTransactionMessageLifetimeUsingBlockhash, type Address, type Instruction,
} from "@solana/kit";
import { Clock, FailedTransactionMetadata, LiteSVM } from "litesvm";
import { MAX_AMOUNT_LAMPORTS, PAUSE_SIZE, RECLAIM_DELAY_SECONDS, SYSTEM_PROGRAM_ADDRESS, UPGRADEABLE_LOADER_ADDRESS, fetchPause, findPauseAddress, findProgramDataAddress, getSetGuardianInstruction, getSetPauseInstruction } from "../src/sol/index.ts";
import { MINT_LIST_SIZE, TOKEN_2022_PROGRAM_ADDRESS, TOKEN_PROGRAM_ADDRESS, fetchMintList, findAssociatedTokenAddress, findMintListAddress, getSetMintCapInstruction } from "../src/token/index.ts";
import { ALLOWED, DEVNET_PROGRAMS, VaultError, parseVaultError, solVault, tokenVault, vaultStage, type VaultOperation } from "../src/vault/index.ts";

import { mintLister } from "./fixtures/mint-list.ts";
const SOL_SO = new URL("../../program/build/protected_transfer.so", import.meta.url);
const TOKEN_SO = new URL("../../program/build/protected_transfer_token.so", import.meta.url);
const IDS = JSON.parse(readFileSync(new URL("../../config/devnet-program-ids.json", import.meta.url), "utf8")) as { solProgram: string; tokenProgram: string };
const testAddr = (b: number) => getAddressDecoder().decode(new Uint8Array(32).fill(b));
const SENDER = testAddr(0x11), RECIPIENT = testAddr(0x22), STRANGER = testAddr(0x33), MINT = testAddr(0x44), MINT22 = testAddr(0x46);
const SOL = 1_000_000_000n, UNIT = 1_000_000n, T0 = 1_800_000_000n, FEE = 5000n;
const enc = getAddressEncoder();
/** Test set-up: puts a mint on the token program's list (fixtures/mint-list.ts). */
const listMint = await mintLister(DEVNET_PROGRAMS.token);

function setAcc(svm: LiteSVM, address: Address, owner: Address, data: Uint8Array) {
  svm.setAccount({ address, lamports: lamports(BigInt(svm.minimumBalanceForRentExemption(BigInt(data.length)))), data, programAddress: owner, executable: false, space: BigInt(data.length) });
}
function mkMint(svm: LiteSVM, mint: Address, owner: Address = TOKEN_PROGRAM_ADDRESS) {
  const d = new Uint8Array(82);
  d[0] = 1; d.set(enc.encode(testAddr(0x99)), 4);
  new DataView(d.buffer).setBigUint64(36, 1_000_000_000_000n, true);
  d[44] = 6; d[45] = 1;
  setAcc(svm, mint, owner, d);
  if (owner === TOKEN_PROGRAM_ADDRESS) listMint(svm, mint);
}
function mkTokenAccount(svm: LiteSVM, at: Address, mint: Address, owner: Address, amount: bigint) {
  const d = new Uint8Array(165);
  d.set(enc.encode(mint), 0); d.set(enc.encode(owner), 32);
  new DataView(d.buffer).setBigUint64(64, amount, true);
  d[108] = 1;
  setAcc(svm, at, TOKEN_PROGRAM_ADDRESS, d);
}
async function env() {
  for (const f of [SOL_SO, TOKEN_SO]) if (!existsSync(f)) throw new Error("program/build/*.so missing: run scripts/build-program.sh first");
  const svm = new LiteSVM().withSigverify(false);
  svm.addProgram(DEVNET_PROGRAMS.sol, readFileSync(SOL_SO));
  svm.addProgram(DEVNET_PROGRAMS.token, readFileSync(TOKEN_SO));
  const c = svm.getClock();
  svm.setClock(new Clock(c.slot, c.epochStartTimestamp, c.epoch, c.leaderScheduleEpoch, T0));
  for (const a of [SENDER, RECIPIENT, STRANGER]) svm.setAccount({ address: a, lamports: lamports(10n * SOL), data: new Uint8Array(), programAddress: SYSTEM_PROGRAM_ADDRESS, executable: false, space: 0n });
  mkMint(svm, MINT);
  mkMint(svm, MINT22, TOKEN_2022_PROGRAM_ADDRESS);
  mkTokenAccount(svm, await findAssociatedTokenAddress({ owner: SENDER, mint: MINT }), MINT, SENDER, 100n * UNIT);
  return svm;
}
const warp = (svm: LiteSVM, secs: bigint) => { const c = svm.getClock(); svm.setClock(new Clock(c.slot, c.epochStartTimestamp, c.epoch, c.leaderScheduleEpoch, c.unixTimestamp + secs)); };
const now = (svm: LiteSVM) => svm.getClock().unixTimestamp;
/** Sends the instructions; a failure is thrown as an Error whose text is what LiteSVM reports. */
function send(svm: LiteSVM, feePayer: Address, ixs: Instruction[]) {
  const msg = pipe(createTransactionMessage({ version: 0 }), (m) => setTransactionMessageFeePayer(feePayer, m),
    (m) => setTransactionMessageLifetimeUsingBlockhash({ blockhash: svm.latestBlockhash(), lastValidBlockHeight: 0n }, m), (m) => appendTransactionMessageInstructions(ixs, m));
  const res = svm.sendTransaction(compileTransaction(msg));
  svm.expireBlockhash();
  if (res instanceof FailedTransactionMetadata) throw new Error(`transaction failed: ${String(res.err())}`);
}
/** Sends and returns the typed error of a refusal. */
function refused(svm: LiteSVM, feePayer: Address, ixs: Instruction[], op: VaultOperation): VaultError {
  try { send(svm, feePayer, ixs); } catch (e) {
    const v = parseVaultError(e, op);
    assert.ok(v, `not a vault error: ${e instanceof Error ? e.message : e}`);
    return v;
  }
  throw new Error("the transaction was accepted");
}
const rpcOf = (svm: LiteSVM) => ({
  getMinimumBalanceForRentExemption: (n: bigint) => ({ send: async () => svm.minimumBalanceForRentExemption(n) }),
  getAccountInfo: (a: Address) => ({ send: async () => { const acc = svm.getAccount(a); return { value: acc.exists ? { data: [Buffer.from(acc.data).toString("base64"), "base64"] as [string, string], owner: acc.programAddress as string } : null }; } }),
});
const bal = (svm: LiteSVM, a: Address) => BigInt(svm.getBalance(a) ?? 0n);
const tbal = (svm: LiteSVM, a: Address) => { const acc = svm.getAccount(a); return acc.exists ? new DataView(acc.data.buffer, acc.data.byteOffset).getBigUint64(64, true) : null; };

test("the default program ids are the declared devnet ids", () => {
  assert.equal(DEVNET_PROGRAMS.sol, IDS.solProgram);
  assert.equal(DEVNET_PROGRAMS.token, IDS.tokenProgram);
});

test("SOL vault: create returns the accounts by name; cancel returns everything to the sender", async () => {
  const svm = await env(), rpc = rpcOf(svm);
  const c = await solVault.create({ rpc, sender: SENDER, recipient: RECIPIENT, nonce: 1, amount: 2n * SOL, delaySeconds: 300n });
  assert.deepEqual(c.accounts, { sender: SENDER, vault: c.vault, recipient: RECIPIENT, systemProgram: SYSTEM_PROGRAM_ADDRESS, pause: (await findPauseAddress({ programId: DEVNET_PROGRAMS.sol }))[0] });
  assert.deepEqual(c.instructions[0].accounts!.map((a) => a.address), Object.values(c.accounts), "the named accounts are in the order the program reads them");
  const before = bal(svm, SENDER);
  send(svm, SENDER, c.instructions);
  const v = await solVault.fetch(rpc, c.vault);
  assert.ok(v);
  assert.deepEqual([v.sender, v.recipient, v.amount, v.releaseAt], [SENDER, RECIPIENT, 2n * SOL, T0 + 300n]);
  assert.equal(vaultStage(v, now(svm)), "open");
  const x = solVault.cancel({ sender: SENDER, vault: c.vault });
  assert.deepEqual(x.accounts, { sender: SENDER, vault: c.vault });
  send(svm, SENDER, x.instructions);
  assert.equal(bal(svm, SENDER), before - 2n * FEE);
  assert.equal(await solVault.fetch(rpc, c.vault), null, "a closed vault reads as null");
});

test("SOL vault: release by a third party after the timer; reclaim by the sender after 7 days", async () => {
  const svm = await env(), rpc = rpcOf(svm);
  const a = await solVault.create({ rpc, sender: SENDER, recipient: RECIPIENT, nonce: 2, amount: SOL, delaySeconds: 60n });
  const b = await solVault.create({ rpc, sender: SENDER, recipient: RECIPIENT, nonce: 3, amount: SOL, delaySeconds: 60n });
  send(svm, SENDER, a.instructions);
  send(svm, SENDER, b.instructions);
  warp(svm, 60n);
  const va = (await solVault.fetch(rpc, a.vault))!;
  assert.equal(vaultStage(va, now(svm)), "releasable");
  const rb = bal(svm, RECIPIENT), sb = bal(svm, STRANGER);
  const r = solVault.release({ vault: a.vault, state: va });
  assert.deepEqual(r.accounts, { vault: a.vault, recipient: RECIPIENT, sender: SENDER });
  send(svm, STRANGER, r.instructions);
  assert.equal(bal(svm, RECIPIENT), rb + SOL);
  assert.equal(bal(svm, STRANGER), sb - FEE, "the third party paid the fee and received nothing");
  warp(svm, RECLAIM_DELAY_SECONDS);
  const vb = (await solVault.fetch(rpc, b.vault))!;
  assert.equal(vaultStage(vb, now(svm)), "reclaimable");
  const before = bal(svm, SENDER);
  send(svm, SENDER, solVault.reclaim({ sender: SENDER, vault: b.vault }).instructions);
  assert.ok(bal(svm, SENDER) > before + SOL - FEE - 1n);
  assert.equal(bal(svm, RECIPIENT), rb + SOL, "a reclaim pays the recipient nothing");
});

test("SOL vault: refusals come back as typed errors with a message for the operation", async () => {
  const svm = await env(), rpc = rpcOf(svm);
  const c = await solVault.create({ rpc, sender: SENDER, recipient: RECIPIENT, nonce: 4, amount: SOL, delaySeconds: 60n });
  send(svm, SENDER, c.instructions);
  const v = (await solVault.fetch(rpc, c.vault))!;

  const early = refused(svm, STRANGER, solVault.release({ vault: c.vault, state: v }).instructions, "release");
  assert.deepEqual([early.code, early.instructionIndex, early.operation], ["InvalidArgument", 0, "release"]);
  assert.match(early.message, /release time has not come yet/);

  const notSender = refused(svm, STRANGER, solVault.cancel({ sender: STRANGER, vault: c.vault }).instructions, "cancel");
  assert.equal(notSender.code, "MissingRequiredSignature");
  assert.match(notSender.message, /stored sender/);

  const tooSoon = refused(svm, SENDER, solVault.reclaim({ sender: SENDER, vault: c.vault }).instructions, "reclaim");
  assert.equal(tooSoon.code, "InvalidArgument");
  assert.match(tooSoon.message, /7 days after the release time/);

  warp(svm, 60n);
  const late = refused(svm, SENDER, solVault.cancel({ sender: SENDER, vault: c.vault }).instructions, "cancel");
  assert.equal(late.code, "InvalidArgument");
  assert.match(late.message, /release time has passed/);

  const wrongRecipient = refused(svm, STRANGER, solVault.release({ vault: c.vault, state: { sender: SENDER, recipient: STRANGER } }).instructions, "release");
  assert.equal(wrongRecipient.code, "InvalidArgument");

  send(svm, STRANGER, solVault.release({ vault: c.vault, state: v }).instructions);
  const closed = refused(svm, STRANGER, solVault.release({ vault: c.vault, state: v }).instructions, "release");
  assert.equal(closed.code, "IllegalOwner", "a second release finds the vault closed");

  // an amount below the minimum is stopped in the client; forced past it, the program answers Custom(1)
  await assert.rejects(solVault.create({ rpc, sender: SENDER, recipient: RECIPIENT, nonce: 5, amount: 999_999n }), /below the minimum/);
  const ok = await solVault.create({ rpc, sender: SENDER, recipient: RECIPIENT, nonce: 5, amount: 1_000_000n, delaySeconds: 60n });
  const data = new Uint8Array(ok.instructions[0].data!);
  new DataView(data.buffer).setBigUint64(8, 999_999n, true);
  const below = refused(svm, SENDER, [{ ...ok.instructions[0], data }], "create");
  assert.equal(below.code, "AmountBelowMinimum");
});

test("token vault: create (two instructions), cancel, and release that creates the recipient's token account", async () => {
  const svm = await env(), rpc = rpcOf(svm);
  const senderTa = await findAssociatedTokenAddress({ owner: SENDER, mint: MINT });
  const c = await tokenVault.create({ rpc, sender: SENDER, recipient: RECIPIENT, mint: MINT, nonce: 1, amount: 3n * UNIT, delaySeconds: 60n });
  assert.equal(c.instructions.length, 2);
  assert.deepEqual(c.instructions[1].accounts!.map((a) => a.address), Object.values(c.accounts));
  assert.deepEqual([c.accounts.sender, c.accounts.senderTokenAccount, c.accounts.tokenProgram], [SENDER, senderTa, TOKEN_PROGRAM_ADDRESS]);
  send(svm, SENDER, c.instructions);
  assert.equal(tbal(svm, senderTa), 97n * UNIT);
  assert.equal(tbal(svm, c.accounts.vaultTokenAccount), 3n * UNIT);
  const st = (await tokenVault.fetch(rpc, c.state))!;
  assert.deepEqual([st.sender, st.recipient, st.mint, st.amount], [SENDER, RECIPIENT, MINT, 3n * UNIT]);

  const x = await tokenVault.cancel({ sender: SENDER, state: c.state, stored: st });
  assert.deepEqual(x.instructions[0].accounts!.map((a) => a.address), Object.values(x.accounts));
  send(svm, SENDER, x.instructions);
  assert.equal(tbal(svm, senderTa), 100n * UNIT);
  assert.equal(await tokenVault.fetch(rpc, c.state), null);

  const d = await tokenVault.create({ rpc, sender: SENDER, recipient: RECIPIENT, mint: MINT, nonce: 2, amount: 4n * UNIT, delaySeconds: 60n });
  send(svm, SENDER, d.instructions);
  const sd = (await tokenVault.fetch(rpc, d.state))!;
  const early = refused(svm, STRANGER, (await tokenVault.release({ state: d.state, stored: sd, createRecipientTokenAccount: STRANGER })).instructions, "release");
  assert.deepEqual([early.code, early.instructionIndex], ["InvalidArgument", 1], "the vault instruction is the second one in that transaction");
  warp(svm, 60n);
  const r = await tokenVault.release({ state: d.state, stored: sd, createRecipientTokenAccount: STRANGER });
  assert.deepEqual(r.instructions[1].accounts!.map((a) => a.address), Object.values(r.accounts));
  send(svm, STRANGER, r.instructions);
  assert.equal(tbal(svm, r.accounts.recipientTokenAccount), 4n * UNIT);
  assert.equal(tbal(svm, senderTa), 96n * UNIT);
});

test("token vault: reclaim after 7 days; a cancel by another signer and a Token-2022 mint are refused", async () => {
  const svm = await env(), rpc = rpcOf(svm);
  const senderTa = await findAssociatedTokenAddress({ owner: SENDER, mint: MINT });
  const c = await tokenVault.create({ rpc, sender: SENDER, recipient: RECIPIENT, mint: MINT, nonce: 3, amount: 5n * UNIT, delaySeconds: 60n });
  send(svm, SENDER, c.instructions);
  const st = (await tokenVault.fetch(rpc, c.state))!;
  const other = refused(svm, STRANGER, (await tokenVault.cancel({ sender: STRANGER, state: c.state, stored: st })).instructions, "cancel");
  assert.ok(["MissingRequiredSignature", "InvalidArgument"].includes(other.code), other.code);
  warp(svm, 60n + RECLAIM_DELAY_SECONDS - 1n);
  assert.equal(refused(svm, SENDER, (await tokenVault.reclaim({ sender: SENDER, state: c.state, stored: st })).instructions, "reclaim").code, "InvalidArgument");
  warp(svm, 1n);
  send(svm, SENDER, (await tokenVault.reclaim({ sender: SENDER, state: c.state, stored: st })).instructions);
  assert.equal(tbal(svm, senderTa), 100n * UNIT);
  mkTokenAccount(svm, await findAssociatedTokenAddress({ owner: SENDER, mint: MINT22 }), MINT22, SENDER, UNIT);
  const t22 = await tokenVault.create({ rpc, sender: SENDER, recipient: RECIPIENT, mint: MINT22, nonce: 4, amount: UNIT });
  assert.throws(() => send(svm, SENDER, t22.instructions), /transaction failed/, "a Token-2022 mint is refused on chain");
  assert.equal(tbal(svm, senderTa), 100n * UNIT);
});

test("parseVaultError reads the RPC shape, text and wrapped errors, and leaves other errors alone", () => {
  const a = parseVaultError({ InstructionError: [2, "MissingRequiredSignature"] }, "cancel");
  assert.deepEqual([a?.code, a?.instructionIndex, a?.operation], ["MissingRequiredSignature", 2, "cancel"]);
  assert.equal(parseVaultError({ InstructionError: [0, { Custom: 1 }] })?.code, "AmountBelowMinimum");
  assert.equal(parseVaultError({ InstructionError: [0, { Custom: 6000 }] }), null, "a custom code of another program");
  assert.equal(parseVaultError("InstructionError(1, UninitializedAccount)")?.code, "UninitializedAccount");
  assert.equal(parseVaultError(new Error("simulation failed", { cause: new Error('{"InstructionError":["0","IllegalOwner"]}') }))?.code, "IllegalOwner");
  assert.equal(parseVaultError(new Error("blockhash not found")), null);
  assert.equal(parseVaultError({ InsufficientFundsForFee: {} }), null);
  const g = parseVaultError({ InstructionError: [0, "InvalidAccountData"] });
  assert.ok(g instanceof VaultError && g instanceof Error && g.name === "VaultError");
  assert.match(g.message, /wrong shape/);
});

test("stages: what can be done at each point of a vault's life", () => {
  const v = { releaseAt: 1000n };
  assert.equal(vaultStage(v, 999n), "open");
  assert.equal(vaultStage(v, 1000n), "releasable");
  assert.equal(vaultStage(v, 1000n + RECLAIM_DELAY_SECONDS - 1n), "releasable");
  assert.equal(vaultStage(v, 1000n + RECLAIM_DELAY_SECONDS), "reclaimable");
  assert.deepEqual(ALLOWED, { open: ["cancel"], releasable: ["release"], reclaimable: ["release", "reclaim"] });
});

test("pause: the compiled addresses, the ceiling, and a pause that stops creates and nothing else", async () => {
  const svm = await env(), rpc = rpcOf(svm);
  const AUTHORITY = STRANGER;
  // the addresses the programs were compiled with
  assert.equal((await findPauseAddress({ programId: DEVNET_PROGRAMS.sol }))[0], "D3hoHQZj1imnXNAZAodXZRuqy4UrdotZQNudebjrvCvw");
  assert.equal((await findPauseAddress({ programId: DEVNET_PROGRAMS.token }))[0], "5SPkXXbKuuz7HqAKZv2j64Taboc8U35N96HawNcdzAD1");
  assert.equal(await findProgramDataAddress({ programId: DEVNET_PROGRAMS.sol }), "7taBup4r4jXByyQDUs1sThsxozHhBitS2Bu6NMKSZrMP");
  // the ceiling: refused by the client before anything is sent
  await assert.rejects(() => solVault.create({ rpc, sender: SENDER, recipient: RECIPIENT, nonce: 9, amount: MAX_AMOUNT_LAMPORTS + 1n, delaySeconds: 300n }), RangeError);
  assert.deepEqual([parseVaultError({ InstructionError: [0, { Custom: 2 }] })?.code, parseVaultError({ InstructionError: [0, { Custom: 3 }] })?.code], ["CreatesPaused", "AmountAboveMaximum"]);
  // not made yet: not paused
  assert.deepEqual(await fetchPause(rpc, DEVNET_PROGRAMS.sol), { paused: false, guardian: null });
  const live = await solVault.create({ rpc, sender: SENDER, recipient: RECIPIENT, nonce: 1, amount: SOL, delaySeconds: 300n });
  send(svm, SENDER, live.instructions);
  // the upgrade authority, as the loader writes it in the program data account
  const pd = new Uint8Array(45);
  new DataView(pd.buffer).setUint32(0, 3, true);
  pd[12] = 1; pd.set(enc.encode(AUTHORITY), 13);
  setAcc(svm, await findProgramDataAddress({ programId: DEVNET_PROGRAMS.sol }), UPGRADEABLE_LOADER_ADDRESS, pd);
  const rent = BigInt(svm.minimumBalanceForRentExemption(BigInt(PAUSE_SIZE)));
  // a stranger cannot pause
  const byStranger = await getSetPauseInstruction({ programId: DEVNET_PROGRAMS.sol, signer: SENDER, paused: true, rentLamports: rent });
  assert.throws(() => send(svm, SENDER, [byStranger]), /MissingRequiredSignature/);
  send(svm, AUTHORITY, [await getSetPauseInstruction({ programId: DEVNET_PROGRAMS.sol, signer: AUTHORITY, paused: true, rentLamports: rent })]);
  assert.deepEqual(await fetchPause(rpc, DEVNET_PROGRAMS.sol), { paused: true, guardian: null });
  const next = await solVault.create({ rpc, sender: SENDER, recipient: RECIPIENT, nonce: 2, amount: SOL, delaySeconds: 300n });
  assert.equal(refused(svm, SENDER, next.instructions, "create").code, "CreatesPaused");
  // the vault that exists is cancelled while paused
  send(svm, SENDER, solVault.cancel({ sender: SENDER, vault: live.vault }).instructions);
  // a guardian is named: it pauses, it does not resume
  send(svm, AUTHORITY, [await getSetPauseInstruction({ programId: DEVNET_PROGRAMS.sol, signer: AUTHORITY, paused: false, rentLamports: rent })]);
  send(svm, AUTHORITY, [await getSetGuardianInstruction({ programId: DEVNET_PROGRAMS.sol, authority: AUTHORITY, guardian: RECIPIENT, rentLamports: rent })]);
  assert.deepEqual(await fetchPause(rpc, DEVNET_PROGRAMS.sol), { paused: false, guardian: RECIPIENT });
  send(svm, RECIPIENT, [await getSetPauseInstruction({ programId: DEVNET_PROGRAMS.sol, signer: RECIPIENT, paused: true, rentLamports: rent })]);
  const resume = await getSetPauseInstruction({ programId: DEVNET_PROGRAMS.sol, signer: RECIPIENT, paused: false, rentLamports: rent });
  assert.throws(() => send(svm, RECIPIENT, [resume]), /MissingRequiredSignature/);
  send(svm, AUTHORITY, [await getSetPauseInstruction({ programId: DEVNET_PROGRAMS.sol, signer: AUTHORITY, paused: false, rentLamports: rent })]);
  send(svm, SENDER, next.instructions);
});

test("mint list: the compiled address, a create needs the mint listed and the amount inside its ceiling, and only the upgrade authority writes the list", async () => {
  const svm = await env(), rpc = rpcOf(svm);
  const AUTHORITY = STRANGER, P = DEVNET_PROGRAMS.token;
  const NEW_MINT = testAddr(0x61);
  // the address the token program was compiled with
  const [list] = await findMintListAddress({ programId: P });
  assert.equal(list, "Ut9suRbfF6wy8NfoQqcR1etifUeXd5K141hKbvg64Us");
  assert.deepEqual([parseVaultError({ InstructionError: [1, { Custom: 100 }] })?.code, parseVaultError({ InstructionError: [1, { Custom: 3 }] })?.code], ["MintNotListed", "AmountAboveMaximum"]);
  // a mint made without the list: the create is refused, nothing moves
  const d = new Uint8Array(82);
  d[0] = 1; d.set(enc.encode(testAddr(0x99)), 4); new DataView(d.buffer).setBigUint64(36, 1_000_000_000_000n, true); d[44] = 6; d[45] = 1;
  setAcc(svm, NEW_MINT, TOKEN_PROGRAM_ADDRESS, d);
  const senderTa = await findAssociatedTokenAddress({ owner: SENDER, mint: NEW_MINT });
  mkTokenAccount(svm, senderTa, NEW_MINT, SENDER, 1000n * UNIT);
  assert.equal((await fetchMintList(rpc, P)).some((m) => m.mint === NEW_MINT), false);
  const first = await tokenVault.create({ rpc, sender: SENDER, recipient: RECIPIENT, mint: NEW_MINT, nonce: 1, amount: 5n * UNIT, delaySeconds: 300n });
  assert.equal(first.accounts.mintList, list);
  assert.equal(refused(svm, SENDER, first.instructions, "create").code, "MintNotListed");
  // the upgrade authority, as the loader writes it in the program data account
  const pd = new Uint8Array(45);
  new DataView(pd.buffer).setUint32(0, 3, true);
  pd[12] = 1; pd.set(enc.encode(AUTHORITY), 13);
  setAcc(svm, await findProgramDataAddress({ programId: P }), UPGRADEABLE_LOADER_ADDRESS, pd);
  const rent = BigInt(svm.minimumBalanceForRentExemption(BigInt(MINT_LIST_SIZE)));
  const cap = 500n * UNIT;
  // a stranger cannot list a mint; the guardian of the pause cannot either
  const byStranger = await getSetMintCapInstruction({ programId: P, authority: SENDER, mint: NEW_MINT, cap, rentLamports: rent });
  assert.throws(() => send(svm, SENDER, [byStranger]), /MissingRequiredSignature/);
  send(svm, AUTHORITY, [await getSetGuardianInstruction({ programId: P, authority: AUTHORITY, guardian: RECIPIENT, rentLamports: BigInt(svm.minimumBalanceForRentExemption(BigInt(PAUSE_SIZE))) })]);
  const byGuardian = await getSetMintCapInstruction({ programId: P, authority: RECIPIENT, mint: NEW_MINT, cap, rentLamports: rent });
  assert.throws(() => send(svm, RECIPIENT, [byGuardian]), /MissingRequiredSignature/);
  send(svm, AUTHORITY, [await getSetMintCapInstruction({ programId: P, authority: AUTHORITY, mint: NEW_MINT, cap, rentLamports: rent })]);
  assert.deepEqual((await fetchMintList(rpc, P)).find((m) => m.mint === NEW_MINT), { mint: NEW_MINT, cap });
  // above the ceiling: refused; at the ceiling: locked
  const above = await tokenVault.create({ rpc, sender: SENDER, recipient: RECIPIENT, mint: NEW_MINT, nonce: 2, amount: cap + 1n, delaySeconds: 300n });
  assert.equal(refused(svm, SENDER, above.instructions, "create").code, "AmountAboveMaximum");
  const at = await tokenVault.create({ rpc, sender: SENDER, recipient: RECIPIENT, mint: NEW_MINT, nonce: 3, amount: cap, delaySeconds: 300n });
  send(svm, SENDER, at.instructions);
  // the mint leaves the list: no new vault, and the one that exists is cancelled as before
  send(svm, AUTHORITY, [await getSetMintCapInstruction({ programId: P, authority: AUTHORITY, mint: NEW_MINT, cap: 0n, rentLamports: rent })]);
  assert.equal((await fetchMintList(rpc, P)).some((m) => m.mint === NEW_MINT), false);
  const after = await tokenVault.create({ rpc, sender: SENDER, recipient: RECIPIENT, mint: NEW_MINT, nonce: 4, amount: UNIT, delaySeconds: 300n });
  assert.equal(refused(svm, SENDER, after.instructions, "create").code, "MintNotListed");
  const stored = await tokenVault.fetch(rpc, at.state);
  assert.ok(stored);
  send(svm, SENDER, (await tokenVault.cancel({ sender: SENDER, state: at.state, stored })).instructions);
  assert.equal(await tokenVault.fetch(rpc, at.state), null);
});
