// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
/**
 * Create by a delegate (op 4): the risks listed in docs/op4-threat-review.md, each as a test against the
 * compiled token program in LiteSVM with LiteSVM's SPL Token program. Local only: signature checks off,
 * fixed test addresses, no keys, no network.
 */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { existsSync, readFileSync } from "node:fs";
import { test } from "node:test";
import {
  AccountRole, appendTransactionMessageInstructions, compileTransaction, createTransactionMessage, getAddressDecoder,
  getAddressEncoder, lamports, pipe, setTransactionMessageFeePayer, setTransactionMessageLifetimeUsingBlockhash,
  type Address, type Instruction,
} from "@solana/kit";
import { Clock, FailedTransactionMetadata, LiteSVM } from "litesvm";
import { RECLAIM_DELAY_SECONDS, SYSTEM_PROGRAM_ADDRESS } from "../src/sol/index.ts";
import {
  TOKEN_2022_PROGRAM_ADDRESS, TOKEN_PROGRAM_ADDRESS, fetchTokenVault, findAssociatedTokenAddress,
  getCreateVaultTokenAccountInstruction, getTokenCancelInstruction, getTokenCreateDelegatedInstruction,
  getTokenCreateInstruction, getTokenReclaimInstruction, getTokenReleaseInstruction, getTokenStateRent,
} from "../src/token/index.ts";

import { mintLister } from "./fixtures/mint-list.ts";
const SO = new URL("../../program/build/protected_transfer_token.so", import.meta.url);
/** Earlier token builds for the tests that compare with them (see token-delegated.test.ts and client/README.md): 5 December 2026 and 12 December 2026. */
const DEPLOYED_SO = process.env.DEPLOYED_TOKEN_SO ?? new URL("../../program/build/deployed/protected_transfer_token.so", import.meta.url);
const PREVIOUS_SO = process.env.PREVIOUS_TOKEN_SO ?? new URL("../../program/build/previous/protected_transfer_token.so", import.meta.url);
const testAddr = (b: number) => getAddressDecoder().decode(new Uint8Array(32).fill(b));
const IDS = JSON.parse(readFileSync(new URL("../../config/devnet-program-ids.json", import.meta.url), "utf8")) as { tokenProgram: string };
const PROGRAM = IDS.tokenProgram as Address;
const OWNER = testAddr(0x11);
const RECIPIENT = testAddr(0x22);
const STRANGER = testAddr(0x33);
const MINT = testAddr(0x44);
const AGENT = testAddr(0x55); // the SPL delegate
const OTHER_AGENT = testAddr(0x56);
const FREEZER = testAddr(0x99); // mint authority and freeze authority of the test mint
const PAYOUT_TA = testAddr(0x61);
const AGENT_TA = testAddr(0x62);
const STRANGER_TA = testAddr(0x63);
const MINT_2022 = testAddr(0x45);
const TA_2022 = testAddr(0x64);
const SOL = 1_000_000_000n;
const T0 = 1_800_000_000n;
const DECIMALS = 6;
const UNIT = 1_000_000n;
const START = 100n * UNIT;
const AMOUNT = 25n * UNIT;
const WINDOW = 300n;
/** The default compute limit of one instruction when the transaction sets none. */
const DEFAULT_COMPUTE_LIMIT = 200_000n;

const enc = getAddressEncoder();
/** Test set-up: puts a mint on the token program's list (fixtures/mint-list.ts). */
const listMint = await mintLister(PROGRAM);
const dec = getAddressDecoder();
function setAcc(svm: LiteSVM, address: Address, owner: Address, data: Uint8Array, extraLamports = 0n) {
  svm.setAccount({ address, lamports: lamports(BigInt(svm.minimumBalanceForRentExemption(BigInt(data.length))) + extraLamports), data, programAddress: owner, executable: false, space: BigInt(data.length) });
}
function mintData(freeze: boolean) {
  const d = new Uint8Array(82);
  d[0] = 1; d.set(enc.encode(FREEZER), 4);
  new DataView(d.buffer).setBigUint64(36, 1_000_000_000_000n, true);
  d[44] = DECIMALS; d[45] = 1;
  if (freeze) { d[46] = 1; d.set(enc.encode(FREEZER), 50); }
  return d;
}
function tokenAccountData(mint: Address, owner: Address, amount: bigint) {
  const d = new Uint8Array(165);
  d.set(enc.encode(mint), 0); d.set(enc.encode(owner), 32);
  new DataView(d.buffer).setBigUint64(64, amount, true);
  d[108] = 1;
  return d;
}
const mkTokenAccount = (svm: LiteSVM, at: Address, mint: Address, owner: Address, amount: bigint) => setAcc(svm, at, TOKEN_PROGRAM_ADDRESS, tokenAccountData(mint, owner, amount));
function fund(svm: LiteSVM, a: Address, l: bigint) {
  svm.setAccount({ address: a, lamports: lamports(l), data: new Uint8Array(), programAddress: SYSTEM_PROGRAM_ADDRESS, executable: false, space: 0n });
}
function warp(svm: LiteSVM, secs: bigint) {
  const c = svm.getClock();
  svm.setClock(new Clock(c.slot, c.epochStartTimestamp, c.epoch, c.leaderScheduleEpoch, c.unixTimestamp + secs));
}
function send(svm: LiteSVM, feePayer: Address, ixs: Instruction[]) {
  const msg = pipe(
    createTransactionMessage({ version: 0 }),
    (m) => setTransactionMessageFeePayer(feePayer, m),
    (m) => setTransactionMessageLifetimeUsingBlockhash({ blockhash: svm.latestBlockhash(), lastValidBlockHeight: 0n }, m),
    (m) => appendTransactionMessageInstructions(ixs, m),
  );
  const res = svm.sendTransaction(compileTransaction(msg));
  svm.expireBlockhash();
  if (res instanceof FailedTransactionMetadata) return { ok: false as const, err: `${res.meta().logs().slice(-1).join("")} [${String(res.err())}]`, units: 0n };
  return { ok: true as const, err: "", units: BigInt(res.computeUnitsConsumed()) };
}
const lam = (svm: LiteSVM, a: Address) => BigInt(svm.getBalance(a) ?? 0n);
const gone = (svm: LiteSVM, a: Address) => lam(svm, a) === 0n;
const taData = (svm: LiteSVM, a: Address) => {
  const acc = svm.getAccount(a);
  assert.ok(acc.exists, `token account ${a} exists`);
  return acc.data;
};
const tbal = (svm: LiteSVM, a: Address) => { const d = taData(svm, a); return new DataView(d.buffer, d.byteOffset).getBigUint64(64, true); };
const delegation = (svm: LiteSVM, a: Address) => {
  const d = taData(svm, a);
  const dv = new DataView(d.buffer, d.byteOffset);
  return { delegate: dv.getUint32(72, true) === 1 ? dec.decode(d.subarray(76, 108)) : null, amount: dv.getBigUint64(121, true) };
};
/** Rewrite the data of an existing token account in place (the test's way to freeze it or to prepare it badly). */
function patchTokenAccount(svm: LiteSVM, a: Address, edit: (d: Uint8Array) => void) {
  const acc = svm.getAccount(a);
  assert.ok(acc.exists);
  const d = new Uint8Array(acc.data);
  edit(d);
  svm.setAccount({ address: a, lamports: lamports(lam(svm, a)), data: d, programAddress: acc.programAddress, executable: false, space: BigInt(d.length) });
}
const rpcOf = (svm: LiteSVM) => ({
  getMinimumBalanceForRentExemption: (n: bigint) => ({ send: async () => svm.minimumBalanceForRentExemption(n) }),
  getAccountInfo: (a: Address, _c: { encoding: "base64" }) => ({
    send: async () => {
      const acc = svm.getAccount(a);
      return { value: acc.exists ? { data: [Buffer.from(acc.data).toString("base64"), "base64"] as [string, string], owner: acc.programAddress as string } : null };
    },
  }),
});

function approve(source: Address, delegate: Address, owner: Address, amount: bigint): Instruction {
  const data = new Uint8Array(9);
  data[0] = 4;
  new DataView(data.buffer).setBigUint64(1, amount, true);
  return { programAddress: TOKEN_PROGRAM_ADDRESS, accounts: [{ address: source, role: AccountRole.WRITABLE }, { address: delegate, role: AccountRole.READONLY }, { address: owner, role: AccountRole.READONLY_SIGNER }], data };
}
function revoke(source: Address, owner: Address): Instruction {
  return { programAddress: TOKEN_PROGRAM_ADDRESS, accounts: [{ address: source, role: AccountRole.WRITABLE }, { address: owner, role: AccountRole.READONLY_SIGNER }], data: new Uint8Array([5]) };
}
/** SPL Token `Transfer` (opcode 3): a plain transfer signed by the owner or by the delegate. */
function plainTransfer(source: Address, destination: Address, authority: Address, amount: bigint): Instruction {
  const data = new Uint8Array(9);
  data[0] = 3;
  new DataView(data.buffer).setBigUint64(1, amount, true);
  return { programAddress: TOKEN_PROGRAM_ADDRESS, accounts: [{ address: source, role: AccountRole.WRITABLE }, { address: destination, role: AccountRole.WRITABLE }, { address: authority, role: AccountRole.READONLY_SIGNER }], data };
}

let recipientTa: Address;
async function env(o: { freeze?: boolean; so?: URL | string } = {}) {
  const so = o.so ?? SO;
  if (!existsSync(so)) throw new Error(`${String(so)} missing: run scripts/build-program.sh before the tests`);
  const svm = new LiteSVM().withSigverify(false);
  svm.addProgram(PROGRAM, readFileSync(so));
  const c = svm.getClock();
  svm.setClock(new Clock(c.slot, c.epochStartTimestamp, c.epoch, c.leaderScheduleEpoch, T0));
  for (const a of [OWNER, RECIPIENT, STRANGER, AGENT, OTHER_AGENT, FREEZER]) fund(svm, a, 10n * SOL);
  setAcc(svm, MINT, TOKEN_PROGRAM_ADDRESS, mintData(o.freeze ?? false));
  listMint(svm, MINT);
  recipientTa = await findAssociatedTokenAddress({ owner: RECIPIENT, mint: MINT });
  mkTokenAccount(svm, PAYOUT_TA, MINT, OWNER, START);
  mkTokenAccount(svm, AGENT_TA, MINT, AGENT, 0n);
  mkTokenAccount(svm, STRANGER_TA, MINT, STRANGER, 5n * UNIT);
  mkTokenAccount(svm, recipientTa, MINT, RECIPIENT, 0n);
  return svm;
}
const allow = (svm: LiteSVM, amount: bigint, delegate: Address = AGENT) => assert.ok(send(svm, OWNER, [approve(PAYOUT_TA, delegate, OWNER, amount)]).ok, "approve");

type Opts = {
  amount?: bigint; delay?: bigint; rent?: bigint; authority?: Address; recipient?: Address; mint?: Address; ownerTokenAccount?: Address;
  /** Instructions placed before and after the create in the same transaction. */
  before?: Instruction[]; after?: Instruction[];
  /** Prepare the vault token account by hand in place of the associated-account instruction. */
  prepareVault?: (svm: LiteSVM, vta: Address, state: Address) => void;
  edit?: (ix: Instruction) => Instruction;
};
/** The same instruction with another rent argument (bytes 24..32 of the data): what a caller outside the SDK can send. The SDK refuses a rent of 0. */
function withRent<T extends Instruction>(ix: T, rent: bigint): T {
  const data = Uint8Array.from(ix.data!);
  new DataView(data.buffer).setBigUint64(24, rent, true);
  return { ...ix, data };
}
/** Vault token account and create (op 4) in one transaction, sent and paid by the delegate. */
async function delegated(svm: LiteSVM, nonce: number, o: Opts = {}) {
  const authority = o.authority ?? AGENT;
  const mint = o.mint ?? MINT;
  const minRent = await getTokenStateRent(rpcOf(svm));
  const rentLamports = o.rent ?? minRent;
  const ix = withRent(await getTokenCreateDelegatedInstruction({
    programId: PROGRAM, authority, owner: OWNER, recipient: o.recipient ?? RECIPIENT, mint, ownerTokenAccount: o.ownerTokenAccount ?? PAYOUT_TA,
    nonce, amount: o.amount ?? AMOUNT, delaySeconds: o.delay ?? WINDOW, rentLamports: minRent,
  }), rentLamports);
  const ixs: Instruction[] = [...(o.before ?? [])];
  if (o.prepareVault) o.prepareVault(svm, ix.vaultTokenAccount, ix.state);
  else ixs.push(await getCreateVaultTokenAccountInstruction({ programId: PROGRAM, payer: authority, sender: OWNER, nonce, mint }));
  ixs.push(o.edit ? o.edit(ix) : ix, ...(o.after ?? []));
  const r = send(svm, authority, ixs);
  return { ...r, state: ix.state, vta: ix.vaultTokenAccount, rentLamports, ix };
}
const settleBase = (v: { state: Address; vta: Address }) => ({ programId: PROGRAM, state: v.state, mint: MINT, vaultTokenAccount: v.vta });
const meta = (ix: Instruction, i: number, m: { address: Address; role: AccountRole }): Instruction => ({ ...ix, accounts: ix.accounts!.map((a, j) => (j === i ? m : a)) });
const cancelIx = (v: { state: Address; vta: Address }) => getTokenCancelInstruction({ ...settleBase(v), sender: OWNER, senderTokenAccount: PAYOUT_TA });
const releaseIx = (v: { state: Address; vta: Address }, to: Address = recipientTa) => getTokenReleaseInstruction({ ...settleBase(v), recipientTokenAccount: to, sender: OWNER });

test("T1. the delegation reaches further than the vault: inside the approved amount the delegate can move tokens with a plain SPL transfer, and can pick a 1 second window to a wallet of its choice", async () => {
  const svm = await env();
  allow(svm, 60n * UNIT);
  // a plain transfer by the delegate, with no vault and no window: the SPL Token program allows it
  const plain = send(svm, AGENT, [plainTransfer(PAYOUT_TA, AGENT_TA, AGENT, 10n * UNIT)]);
  assert.ok(plain.ok, plain.err);
  assert.equal(tbal(svm, AGENT_TA), 10n * UNIT);
  assert.deepEqual(delegation(svm, PAYOUT_TA), { delegate: AGENT, amount: 50n * UNIT }, "the plain transfer used the same approved amount");
  // the delegate cannot name its own signing account as the recipient: the same account in two slots is refused
  const self = await delegated(svm, 9, { recipient: AGENT });
  assert.match(self.err, /InvalidAccountData/);
  assert.ok(gone(svm, self.state));
  // it can name any other wallet, here a second one it controls, with the shortest window the program accepts
  const agentTa2 = await findAssociatedTokenAddress({ owner: OTHER_AGENT, mint: MINT });
  mkTokenAccount(svm, agentTa2, MINT, OTHER_AGENT, 0n);
  // the SDK builder refuses a window under 30 seconds; the program accepts 1, so the test writes it into the data
  const oneSecond = (ix: Instruction): Instruction => { const d = new Uint8Array(ix.data!); new DataView(d.buffer).setBigUint64(16, 1n, true); return { ...ix, data: d }; };
  const v = await delegated(svm, 1, { recipient: OTHER_AGENT, edit: oneSecond });
  assert.ok(v.ok, v.err);
  warp(svm, 1n);
  assert.match(send(svm, STRANGER, [cancelIx(v)]).err, /InvalidArgument/, "one second later the owner's cancel is too late");
  const rel = send(svm, AGENT, [releaseIx(v, agentTa2)]);
  assert.ok(rel.ok, rel.err);
  assert.equal(tbal(svm, agentTa2), AMOUNT);
  // what the chain does enforce: the approved amount, across both ways
  assert.deepEqual(delegation(svm, PAYOUT_TA), { delegate: AGENT, amount: 25n * UNIT });
  const over = await delegated(svm, 2, { amount: 26n * UNIT });
  assert.equal(over.ok, false, "26 is above the 25 left");
  assert.equal(send(svm, AGENT, [plainTransfer(PAYOUT_TA, AGENT_TA, AGENT, 26n * UNIT)]).ok, false);
  assert.equal(tbal(svm, PAYOUT_TA), START - 10n * UNIT - AMOUNT);
});

test("T2. Approve and Revoke around a create: one transaction is all or nothing, a lower Approve and a change of delegate take effect at once", async () => {
  const svm = await env();
  allow(svm, 60n * UNIT);
  // Revoke lands first in the same block: the create after it fails and leaves nothing
  assert.ok(send(svm, OWNER, [revoke(PAYOUT_TA, OWNER)]).ok);
  const late = await delegated(svm, 1);
  assert.equal(late.ok, false);
  assert.ok(gone(svm, late.state) && gone(svm, late.vta));
  // the create lands first: the vault exists, the Revoke after it does not touch it, and the owner cancels
  allow(svm, 60n * UNIT);
  const early = await delegated(svm, 2);
  assert.ok(early.ok, early.err);
  assert.ok(send(svm, OWNER, [revoke(PAYOUT_TA, OWNER)]).ok);
  assert.equal(tbal(svm, early.vta), AMOUNT, "a Revoke does not empty a vault that exists");
  assert.ok(send(svm, OWNER, [cancelIx(early)]).ok);
  assert.equal(tbal(svm, PAYOUT_TA), START);
  // the owner lowers the approved amount below the payment: refused, nothing left behind
  allow(svm, 60n * UNIT);
  allow(svm, 24n * UNIT);
  const lowered = await delegated(svm, 3);
  assert.equal(lowered.ok, false, "25 is above the lowered amount of 24");
  assert.ok(gone(svm, lowered.state) && gone(svm, lowered.vta));
  // the owner approves another delegate: SPL Token keeps one delegate per token account, so the earlier one is out
  allow(svm, 60n * UNIT, OTHER_AGENT);
  const replaced = await delegated(svm, 4);
  assert.equal(replaced.ok, false, "the earlier delegate has no approval left");
  const current = await delegated(svm, 5, { authority: OTHER_AGENT });
  assert.ok(current.ok, current.err);
  // two creates in one transaction that together pass the approved amount: the whole transaction fails
  allow(svm, 40n * UNIT);
  const second = await getTokenCreateDelegatedInstruction({ programId: PROGRAM, authority: AGENT, owner: OWNER, recipient: RECIPIENT, mint: MINT, ownerTokenAccount: PAYOUT_TA, nonce: 7, amount: AMOUNT, delaySeconds: WINDOW, rentLamports: await getTokenStateRent(rpcOf(svm)) });
  const secondVault = await getCreateVaultTokenAccountInstruction({ programId: PROGRAM, payer: AGENT, sender: OWNER, nonce: 7, mint: MINT });
  const both = await delegated(svm, 6, { after: [secondVault, second] });
  assert.equal(both.ok, false, "25 + 25 is above 40");
  assert.ok(gone(svm, both.state) && gone(svm, second.state), "the first create of the failed transaction left nothing");
  assert.deepEqual(delegation(svm, PAYOUT_TA), { delegate: AGENT, amount: 40n * UNIT });
});

test("T3. Token-2022 in any slot of op 4 is refused: the program, a mint, the owner's token account, the vault token account, and a mint with extension bytes", async () => {
  const svm = await env();
  allow(svm, 60n * UNIT);
  const before = tbal(svm, PAYOUT_TA);
  const classicVault = (s: LiteSVM, vta: Address, state: Address) => mkTokenAccount(s, vta, MINT, state, 0n);
  // 1. the Token-2022 program in the token program slot
  const prog = await delegated(svm, 1, { prepareVault: classicVault, edit: (ix) => meta(ix, 8, { address: TOKEN_2022_PROGRAM_ADDRESS, role: AccountRole.READONLY }) });
  assert.equal(prog.ok, false, "Token-2022 as the token program");
  // 2. a mint that Token-2022 owns, with the bytes of a transfer fee or transfer hook mint after the base 82
  const extended = new Uint8Array(82 + 83 + 1 + 108);
  extended.set(mintData(false), 0);
  extended[165] = 1; // account type: mint
  setAcc(svm, MINT_2022, TOKEN_2022_PROGRAM_ADDRESS, extended);
  const mint2022 = await delegated(svm, 2, { prepareVault: classicVault, edit: (ix) => meta(ix, 4, { address: MINT_2022, role: AccountRole.READONLY }) });
  assert.match(mint2022.err, /IllegalOwner|IncorrectProgramId|InvalidAccountOwner|owner/i, "a Token-2022 mint");
  // 3. the same mint bytes, 82 long, owned by Token-2022
  setAcc(svm, MINT_2022, TOKEN_2022_PROGRAM_ADDRESS, mintData(false));
  const plain2022 = await delegated(svm, 3, { prepareVault: classicVault, edit: (ix) => meta(ix, 4, { address: MINT_2022, role: AccountRole.READONLY }) });
  assert.equal(plain2022.ok, false, "a Token-2022 mint without extensions");
  // 4. the owner's token account held by Token-2022
  setAcc(svm, TA_2022, TOKEN_2022_PROGRAM_ADDRESS, tokenAccountData(MINT, OWNER, START));
  const ta2022 = await delegated(svm, 4, { prepareVault: classicVault, edit: (ix) => meta(ix, 5, { address: TA_2022, role: AccountRole.WRITABLE }) });
  assert.equal(ta2022.ok, false, "a Token-2022 token account as the source");
  // 5. the vault token account held by Token-2022
  const vault2022 = await delegated(svm, 5, { prepareVault: (s, vta, state) => setAcc(s, vta, TOKEN_2022_PROGRAM_ADDRESS, tokenAccountData(MINT, state, 0n)) });
  assert.equal(vault2022.ok, false, "a Token-2022 token account as the vault");
  // 6. an account the classic program owns whose data is longer than a mint
  setAcc(svm, MINT_2022, TOKEN_PROGRAM_ADDRESS, extended);
  const long = await delegated(svm, 6, { prepareVault: classicVault, edit: (ix) => meta(ix, 4, { address: MINT_2022, role: AccountRole.READONLY }) });
  assert.match(long.err, /InvalidAccountData/, "a mint that is not 82 bytes");
  for (const v of [prog, mint2022, plain2022, ta2022, long]) assert.ok(gone(svm, v.state), "no state account");
  assert.equal(tbal(svm, PAYOUT_TA), before, "no refused create moved a token");
  assert.deepEqual(delegation(svm, PAYOUT_TA), { delegate: AGENT, amount: 60n * UNIT });
});

test("T4. the vault token account must come clean: a close authority, a delegate, a balance or a wrapped SOL account is refused; tokens sent to the address in advance cost the sender one nonce", async () => {
  const svm = await env();
  allow(svm, 90n * UNIT);
  const prepared = (edit: (d: Uint8Array) => void) => (s: LiteSVM, vta: Address, state: Address) => {
    const d = tokenAccountData(MINT, state, 0n);
    edit(d);
    setAcc(s, vta, TOKEN_PROGRAM_ADDRESS, d);
  };
  // a close authority survives a change of the account's owner in SPL Token, so an account handed to the state address could carry one
  const closeAuth = await delegated(svm, 1, { prepareVault: prepared((d) => { new DataView(d.buffer).setUint32(129, 1, true); d.set(enc.encode(STRANGER), 133); }) });
  assert.match(closeAuth.err, /InvalidAccountData/, "a close authority on the vault token account");
  const withDelegate = await delegated(svm, 2, { prepareVault: prepared((d) => { new DataView(d.buffer).setUint32(72, 1, true); d.set(enc.encode(STRANGER), 76); new DataView(d.buffer).setBigUint64(121, 1n, true); }) });
  assert.match(withDelegate.err, /InvalidAccountData/, "a delegate on the vault token account");
  const native = await delegated(svm, 3, { prepareVault: prepared((d) => { new DataView(d.buffer).setUint32(109, 1, true); }) });
  assert.match(native.err, /InvalidAccountData/, "a wrapped SOL account");
  const frozenVault = await delegated(svm, 4, { prepareVault: prepared((d) => { d[108] = 2; }) });
  assert.match(frozenVault.err, /InvalidAccountData/, "a frozen vault token account");
  const otherOwner = await delegated(svm, 5, { prepareVault: (s, vta) => mkTokenAccount(s, vta, MINT, STRANGER, 0n) });
  assert.match(otherOwner.err, /InvalidAccountData/, "a vault token account that the state address does not hold");
  for (const v of [closeAuth, withDelegate, native, frozenVault, otherOwner]) assert.ok(gone(svm, v.state));
  assert.equal(tbal(svm, PAYOUT_TA), START);

  // a stranger creates the vault token account of nonce 10 in advance and sends one base unit to it
  const first = await getTokenCreateDelegatedInstruction({ programId: PROGRAM, authority: AGENT, owner: OWNER, recipient: RECIPIENT, mint: MINT, ownerTokenAccount: PAYOUT_TA, nonce: 10, amount: AMOUNT, delaySeconds: WINDOW, rentLamports: await getTokenStateRent(rpcOf(svm)) });
  const squat = send(svm, STRANGER, [
    await getCreateVaultTokenAccountInstruction({ programId: PROGRAM, payer: STRANGER, sender: OWNER, nonce: 10, mint: MINT }),
    plainTransfer(STRANGER_TA, first.vaultTokenAccount, STRANGER, 1n),
  ]);
  assert.ok(squat.ok, squat.err);
  const blocked = await delegated(svm, 10);
  assert.match(blocked.err, /InvalidAccountData/, "the create at that nonce is refused: the vault token account is not empty");
  assert.ok(gone(svm, blocked.state));
  const next = await delegated(svm, 11);
  assert.ok(next.ok, `the next nonce works: ${next.err}`);
  assert.equal(tbal(svm, PAYOUT_TA), START - AMOUNT);
});

test("T5. rent: a rent argument from 1 lamport up to the minimum less one is refused and leaves nothing; lamports above the minimum go to the owner when the vault closes", async () => {
  const svm = await env();
  allow(svm, 60n * UNIT);
  const min = await getTokenStateRent(rpcOf(svm));
  const low = await delegated(svm, 1, { rent: min - 1n });
  assert.equal(low.ok, false, "one lamport below the rent-exempt minimum");
  assert.ok(gone(svm, low.state) && gone(svm, low.vta));
  const one = await delegated(svm, 2, { rent: 1n });
  assert.equal(one.ok, false, "one lamport");
  assert.ok(gone(svm, one.state) && gone(svm, one.vta));
  assert.equal(tbal(svm, PAYOUT_TA), START);
  // lamports somebody sent to the state address in advance do not block the create
  const probe = await getTokenCreateDelegatedInstruction({ programId: PROGRAM, authority: AGENT, owner: OWNER, recipient: RECIPIENT, mint: MINT, ownerTokenAccount: PAYOUT_TA, nonce: 3, amount: AMOUNT, delaySeconds: WINDOW, rentLamports: min });
  fund(svm, probe.state, 12_345n);
  const extra = 1_000_000n;
  const agentBefore = lam(svm, AGENT), ownerBefore = lam(svm, OWNER);
  const high = await delegated(svm, 3, { rent: min + extra });
  assert.ok(high.ok, high.err);
  assert.equal(lam(svm, high.state), min + extra + 12_345n);
  const vtaRent = lam(svm, high.vta);
  assert.ok(agentBefore - lam(svm, AGENT) >= min + extra + vtaRent, "the delegate paid what it named");
  assert.ok(send(svm, STRANGER, [cancelIx(high)]).ok);
  assert.equal(lam(svm, OWNER) - ownerBefore, min + extra + 12_345n + vtaRent, "every lamport of both accounts goes to the owner");
  assert.ok(gone(svm, high.state) && gone(svm, high.vta));
  // the vault token account has no close authority and the state address is its holder: nobody closes it around the program
  const v = await delegated(svm, 4);
  assert.ok(v.ok, v.err);
  for (const who of [AGENT, OWNER, STRANGER]) {
    const close: Instruction = { programAddress: TOKEN_PROGRAM_ADDRESS, accounts: [{ address: v.vta, role: AccountRole.WRITABLE }, { address: who, role: AccountRole.WRITABLE }, { address: who, role: AccountRole.READONLY_SIGNER }], data: new Uint8Array([9]) };
    assert.equal(send(svm, who, [close]).ok, false, "CloseAccount on a live vault token account");
    assert.equal(send(svm, who, [plainTransfer(v.vta, AGENT_TA, who, 1n)]).ok, false, "a transfer out of the vault token account");
  }
  assert.equal(tbal(svm, v.vta), AMOUNT);
});

test("T6. a mint with a freeze authority: a frozen source refuses the create; a frozen vault token account holds the funds until it is thawed, then every exit works", async () => {
  const svm = await env({ freeze: true });
  allow(svm, 90n * UNIT);
  const freeze = (account: Address, opcode: 10 | 11): Instruction => ({ programAddress: TOKEN_PROGRAM_ADDRESS, accounts: [{ address: account, role: AccountRole.WRITABLE }, { address: MINT, role: AccountRole.READONLY }, { address: FREEZER, role: AccountRole.READONLY_SIGNER }], data: new Uint8Array([opcode]) });
  // the owner's payout account is frozen: no create
  assert.ok(send(svm, FREEZER, [freeze(PAYOUT_TA, 10)]).ok, "freeze the source");
  const src = await delegated(svm, 1);
  assert.match(src.err, /InvalidAccountData/, "a frozen source is refused by the program's own check");
  assert.ok(gone(svm, src.state) && gone(svm, src.vta));
  assert.ok(send(svm, FREEZER, [freeze(PAYOUT_TA, 11)]).ok, "thaw the source");

  const a = await delegated(svm, 2);
  const b = await delegated(svm, 3);
  const c = await delegated(svm, 4);
  assert.ok(a.ok && b.ok && c.ok, a.err + b.err + c.err);
  for (const v of [a, b, c]) assert.ok(send(svm, FREEZER, [freeze(v.vta, 10)]).ok, "the freeze authority freezes the vault token account");
  // while frozen: cancel, release and reclaim all fail and nothing moves
  assert.equal(send(svm, OWNER, [cancelIx(a)]).ok, false, "cancel of a frozen vault");
  warp(svm, WINDOW);
  assert.equal(send(svm, STRANGER, [releaseIx(b)]).ok, false, "release of a frozen vault");
  warp(svm, RECLAIM_DELAY_SECONDS);
  assert.equal(send(svm, OWNER, [getTokenReclaimInstruction({ ...settleBase(c), sender: OWNER, senderTokenAccount: PAYOUT_TA })]).ok, false, "reclaim of a frozen vault");
  for (const v of [a, b, c]) {
    assert.equal(tbal(svm, v.vta), AMOUNT, "the tokens stay in the vault");
    assert.ok(await fetchTokenVault(rpcOf(svm), PROGRAM, v.state), "the state stays");
  }
  // after a thaw the rules are the ones of the clock: release for one, reclaim for the others
  for (const v of [a, b, c]) assert.ok(send(svm, FREEZER, [freeze(v.vta, 11)]).ok, "thaw");
  assert.ok(send(svm, STRANGER, [releaseIx(b)]).ok);
  assert.equal(tbal(svm, recipientTa), AMOUNT);
  for (const v of [a, c]) assert.ok(send(svm, OWNER, [getTokenReclaimInstruction({ ...settleBase(v), sender: OWNER, senderTokenAccount: PAYOUT_TA })]).ok);
  assert.equal(tbal(svm, PAYOUT_TA), START - AMOUNT);
  for (const v of [a, b, c]) assert.ok(gone(svm, v.state) && gone(svm, v.vta));
});

test("T7. accounts a caller should not pass: extra accounts are ignored, a slot filled with another account is refused, and no slot takes the same account twice", async () => {
  const svm = await env();
  allow(svm, 90n * UNIT);
  // extra accounts after the nine: ignored, the vault is the same as without them
  const extra = await delegated(svm, 1, { edit: (ix) => ({ ...ix, accounts: [...ix.accounts!, { address: STRANGER, role: AccountRole.WRITABLE }, { address: STRANGER_TA, role: AccountRole.WRITABLE }, { address: AGENT_TA, role: AccountRole.WRITABLE }] }) });
  assert.ok(extra.ok, extra.err);
  const st = await fetchTokenVault(rpcOf(svm), PROGRAM, extra.state);
  assert.deepEqual([st?.sender, st?.recipient, st?.amount], [OWNER, RECIPIENT, AMOUNT]);
  assert.equal(tbal(svm, STRANGER_TA), 5n * UNIT);
  assert.equal(tbal(svm, AGENT_TA), 0n);
  // each slot with an account of the wrong kind
  const wrong: [string, number, { address: Address; role: AccountRole }][] = [
    ["another program in the system program slot", 7, { address: TOKEN_PROGRAM_ADDRESS, role: AccountRole.READONLY }],
    ["another program in the token program slot", 8, { address: SYSTEM_PROGRAM_ADDRESS, role: AccountRole.READONLY }],
    ["a state address of another nonce", 2, { address: extra.state, role: AccountRole.WRITABLE }],
    ["a token account in the mint slot", 4, { address: STRANGER_TA, role: AccountRole.READONLY }],
    ["a stranger's token account as the source", 5, { address: STRANGER_TA, role: AccountRole.WRITABLE }],
    ["the delegate's own token account as the vault", 6, { address: AGENT_TA, role: AccountRole.WRITABLE }],
    ["a read-only source", 5, { address: PAYOUT_TA, role: AccountRole.READONLY }],
    ["a read-only state", 2, { address: extra.state, role: AccountRole.READONLY }],
  ];
  let nonce = 10;
  for (const [what, slot, m] of wrong) {
    const r = await delegated(svm, nonce++, { edit: (ix) => meta(ix, slot, m) });
    assert.equal(r.ok, false, what);
  }
  // the same account in two slots
  const dups: [string, number, number][] = [
    ["the recipient in the mint slot too", 4, 3],
    ["source = vault", 6, 5],
    ["state = vault", 6, 2],
    ["token program in the system slot", 7, 8],
  ];
  for (const [what, slot, from] of dups) {
    const r = await delegated(svm, nonce++, { edit: (ix) => meta(ix, slot, ix.accounts![from]!) });
    assert.equal(r.ok, false, what);
  }
  assert.equal(tbal(svm, PAYOUT_TA), START - AMOUNT, "only the first create moved tokens");
  assert.deepEqual(delegation(svm, PAYOUT_TA), { delegate: AGENT, amount: 65n * UNIT });
});

test("T8. compute: create by a delegate, cancel, release and reclaim each stay under half of the default limit of one instruction", async () => {
  const svm = await env();
  allow(svm, 90n * UNIT);
  const a = await delegated(svm, 1);
  assert.ok(a.ok, a.err);
  // the create alone, with the vault token account already there
  const alone = await delegated(svm, 2, { prepareVault: (s, vta, state) => mkTokenAccount(s, vta, MINT, state, 0n) });
  assert.ok(alone.ok, alone.err);
  const c = await delegated(svm, 3);
  assert.ok(c.ok, c.err);
  const cancel = send(svm, OWNER, [cancelIx(a)]);
  assert.ok(cancel.ok, cancel.err);
  warp(svm, WINDOW);
  const release = send(svm, STRANGER, [releaseIx(alone)]);
  assert.ok(release.ok, release.err);
  warp(svm, RECLAIM_DELAY_SECONDS);
  const reclaim = send(svm, OWNER, [getTokenReclaimInstruction({ ...settleBase(c), sender: OWNER, senderTokenAccount: PAYOUT_TA })]);
  assert.ok(reclaim.ok, reclaim.err);
  const units = { "vault token account + create by a delegate": a.units, "create by a delegate alone": alone.units, cancel: cancel.units, release: release.units, reclaim: reclaim.units };
  console.log("compute units:", JSON.stringify(units, (_k, v) => (typeof v === "bigint" ? Number(v) : v)));
  for (const [what, u] of Object.entries(units)) {
    assert.ok(u > 0n, `${what}: units were read`);
    assert.ok(u * 2n < DEFAULT_COMPUTE_LIMIT, `${what}: ${u} units is under half of ${DEFAULT_COMPUTE_LIMIT}`);
  }
});

test("T9. rent argument 0, the finding of 14 December 2026, closed in this build: create by a delegate is refused and nothing moves; lamports already at the state address still count", async () => {
  const svm = await env();
  allow(svm, 90n * UNIT);
  const agentBefore = lam(svm, AGENT);
  const v = await delegated(svm, 1, { rent: 0n });
  assert.match(v.err, /AccountNotRentExempt/, "the program refuses a state address left with 0 lamports");
  assert.ok(gone(svm, v.state) && gone(svm, v.vta), "no state account and no vault token account");
  assert.equal(tbal(svm, PAYOUT_TA), START, "no token left the owner's account");
  assert.deepEqual(delegation(svm, PAYOUT_TA), { delegate: AGENT, amount: 90n * UNIT }, "the approved amount is untouched");
  assert.ok(agentBefore - lam(svm, AGENT) < 100_000n, "the delegate paid the fee of the failed transaction and no rent");
  // the same nonce works at once with the right rent: the failed create left nothing behind
  const again = await delegated(svm, 1);
  assert.ok(again.ok, again.err);
  assert.ok(send(svm, OWNER, [cancelIx(again)]).ok);
  assert.equal(tbal(svm, PAYOUT_TA), START);
  // the check is on what the state address holds after the transfer: a rent argument of 0 passes when the
  // minimum is already there, and those lamports go to the owner when the vault closes
  const min = await getTokenStateRent(rpcOf(svm));
  const probe = await getTokenCreateDelegatedInstruction({ programId: PROGRAM, authority: AGENT, owner: OWNER, recipient: RECIPIENT, mint: MINT, ownerTokenAccount: PAYOUT_TA, nonce: 2, amount: AMOUNT, delaySeconds: WINDOW, rentLamports: min });
  fund(svm, probe.state, min);
  const funded = await delegated(svm, 2, { rent: 0n });
  assert.ok(funded.ok, funded.err);
  assert.equal(lam(svm, funded.state), min);
  const ownerBefore = lam(svm, OWNER), vtaRent = lam(svm, funded.vta);
  assert.ok(send(svm, STRANGER, [cancelIx(funded)]).ok);
  assert.equal(lam(svm, OWNER) - ownerBefore, min + vtaRent);
  // below the minimum at the state address and a rent of 0: the runtime's rent rule refuses it, as in T5
  const probe3 = await getTokenCreateDelegatedInstruction({ programId: PROGRAM, authority: AGENT, owner: OWNER, recipient: RECIPIENT, mint: MINT, ownerTokenAccount: PAYOUT_TA, nonce: 3, amount: AMOUNT, delaySeconds: WINDOW, rentLamports: min });
  fund(svm, probe3.state, min - 1n);
  const short = await delegated(svm, 3, { rent: 0n });
  assert.equal(short.ok, false, "one lamport below the minimum at the state address");
  assert.equal(tbal(svm, PAYOUT_TA), START);
});

/** Earlier token builds, where the files are present: the one devnet ran from 5 December 2026 and the one it ran from 14 December 2026. Not in git. */
const EARLIER_BUILDS = [
  ["the build of 5 December 2026", DEPLOYED_SO, "eb5ad11f166eaf53edcd68101ebaa5497ffa2b626d1466ac798f6a4210705913"],
  ["the build of 12 December 2026", PREVIOUS_SO, "c30d809b62751596af0f6d14da1e62808504821e047de62c33e44007b3c1f57f"],
] as const;

test("T10. the same with a sender-signed create (op 0): refused by this build; the two earlier builds accepted it and left the tokens with no way out", async (t) => {
  const run = async (so: URL | string) => {
    const svm = await env({ so });
    const vix = await getCreateVaultTokenAccountInstruction({ programId: PROGRAM, payer: OWNER, sender: OWNER, nonce: 1, mint: MINT });
    const base = { programId: PROGRAM, sender: OWNER, recipient: RECIPIENT, mint: MINT, senderTokenAccount: PAYOUT_TA, nonce: 1, amount: AMOUNT, delaySeconds: WINDOW };
    await assert.rejects(getTokenCreateInstruction({ ...base, rentLamports: 0n }), /rentLamports is 0/, "the SDK refuses to build it");
    const ix = withRent(await getTokenCreateInstruction({ ...base, rentLamports: await getTokenStateRent(rpcOf(svm)) }), 0n);
    return { svm, ix, r: send(svm, OWNER, [vix, ix]) };
  };
  const now = await run(SO);
  assert.match(now.r.err, /AccountNotRentExempt/, "this build");
  assert.ok(gone(now.svm, now.ix.state) && gone(now.svm, now.ix.vaultTokenAccount));
  assert.equal(tbal(now.svm, PAYOUT_TA), START, "no token moved");
  for (const [name, so, sha] of EARLIER_BUILDS) {
    if (!existsSync(so)) { t.diagnostic(`${name}: file not found, not run`); continue; }
    assert.equal(createHash("sha256").update(readFileSync(so)).digest("hex"), sha, `${name} is the recorded file`);
    const { svm, ix, r } = await run(so);
    assert.ok(r.ok, `${name}: ${r.err}`);
    assert.ok(gone(svm, ix.state), `${name}: no state account after the transaction`);
    assert.equal(tbal(svm, ix.vaultTokenAccount), AMOUNT, `${name}: the tokens are in the vault token account`);
    const cancel = send(svm, OWNER, [getTokenCancelInstruction({ programId: PROGRAM, state: ix.state, mint: MINT, vaultTokenAccount: ix.vaultTokenAccount, sender: OWNER, senderTokenAccount: PAYOUT_TA })]);
    assert.equal(cancel.ok, false, `${name}: cancel`);
    t.diagnostic(`${name}: create with rent 0 accepted, state account gone, ${AMOUNT} base units left in the vault token account`);
  }
});

test("T11. upgrade and rollback rehearsal against the build of 12 December 2026: vaults made by op 0 and by op 4 under either build are cancelled and released under the other", async (t) => {
  const [name, so, sha] = EARLIER_BUILDS[1];
  if (!existsSync(so)) { t.skip(`${name}, c30d809b…, is missing; see client/README.md`); return; }
  const prev = readFileSync(so);
  assert.equal(createHash("sha256").update(prev).digest("hex"), sha, `${name} is the recorded file`);
  const next = readFileSync(SO);
  for (const [from, to, label] of [[prev, next, "upgrade"], [next, prev, "rollback"]] as const) {
    const svm = await env();
    svm.addProgram(PROGRAM, from);
    allow(svm, 90n * UNIT);
    const rent = await getTokenStateRent(rpcOf(svm));
    const made: { state: Address; vta: Address }[] = [];
    for (const nonce of [1, 2]) {
      const vix = await getCreateVaultTokenAccountInstruction({ programId: PROGRAM, payer: OWNER, sender: OWNER, nonce, mint: MINT });
      const ix = await getTokenCreateInstruction({ programId: PROGRAM, sender: OWNER, recipient: RECIPIENT, mint: MINT, senderTokenAccount: PAYOUT_TA, nonce, amount: UNIT, delaySeconds: WINDOW, rentLamports: rent });
      const r = send(svm, OWNER, [vix, ix]);
      assert.ok(r.ok, `${label}: ${r.err}`);
      made.push({ state: ix.state, vta: ix.vaultTokenAccount });
    }
    for (const nonce of [3, 4]) {
      const v = await delegated(svm, nonce, { amount: UNIT });
      assert.ok(v.ok, `${label}: ${v.err}`);
      made.push({ state: v.state, vta: v.vta });
    }
    const before = await Promise.all(made.map((m) => fetchTokenVault(rpcOf(svm), PROGRAM, m.state)));
    svm.addProgram(PROGRAM, to); // the same program address now runs the other file
    const after = await Promise.all(made.map((m) => fetchTokenVault(rpcOf(svm), PROGRAM, m.state)));
    assert.deepEqual(after, before, `${label}: the stored vaults read the same`);
    for (const m of [made[0], made[2]]) assert.ok(send(svm, OWNER, [cancelIx(m)]).ok, `${label}: cancel`);
    assert.equal(tbal(svm, PAYOUT_TA), START - 2n * UNIT);
    warp(svm, WINDOW);
    for (const m of [made[1], made[3]]) assert.ok(send(svm, STRANGER, [releaseIx(m)]).ok, `${label}: release`);
    assert.equal(tbal(svm, recipientTa), 2n * UNIT);
    for (const m of made) assert.ok(gone(svm, m.state) && gone(svm, m.vta), `${label}: every vault closed`);
    // a create under the other file still works, by both instructions
    const fresh = await delegated(svm, 5, { amount: UNIT });
    assert.ok(fresh.ok, `${label}: ${fresh.err}`);
    const zero = await delegated(svm, 6, { amount: UNIT, rent: 0n });
    if (label === "upgrade") assert.match(zero.err, /AccountNotRentExempt/, "after the upgrade a rent of 0 is refused");
    else assert.ok(zero.ok, "after a rollback the earlier build accepts a rent of 0 again: the finding returns with it");
  }
});
