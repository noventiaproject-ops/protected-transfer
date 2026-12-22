// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
/**
 * Tests of the create that an SPL delegate signs (op 4 of the token vault). Local: the compiled
 * protected_transfer_token.so runs in LiteSVM next to the SPL Token and Associated Token Account programs
 * bundled with LiteSVM. Signature verification is off, every address is a fixed test address (repeated bytes,
 * nobody holds a key). Approve and Revoke are the real SPL Token instructions.
 *
 * Test 9 is an upgrade rehearsal: vaults created by the earlier token build of 5 December 2026 (the one devnet
 * ran until 14 December 2026) are closed by this build. Test 10 is the way back: vaults created by this build are
 * closed by that earlier build. Both need that earlier .so at program/build/deployed/protected_transfer_token.so
 * (or at DEPLOYED_TOKEN_SO) and check its SHA-256 against the value recorded in docs/lean-verify.md. The file is
 * not in git. On a clone without it the two tests are skipped with a message; see client/README.md.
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
  TOKEN_PROGRAM_ADDRESS, fetchTokenVault, findAssociatedTokenAddress, getCreateVaultTokenAccountInstruction,
  getTokenCancelInstruction, getTokenCreateDelegatedInstruction, getTokenCreateInstruction, getTokenReclaimInstruction,
  getTokenReleaseInstruction, getTokenStateRent,
} from "../src/token/index.ts";

import { mintLister } from "./fixtures/mint-list.ts";
const SO = new URL("../../program/build/protected_transfer_token.so", import.meta.url);
const DEPLOYED_SO = process.env.DEPLOYED_TOKEN_SO ?? new URL("../../program/build/deployed/protected_transfer_token.so", import.meta.url);
/** docs/lean-verify.md: `sha256sum` of the token program file that devnet runs since 5 December 2026. */
const DEPLOYED_SHA256 = "eb5ad11f166eaf53edcd68101ebaa5497ffa2b626d1466ac798f6a4210705913";
const EARLIER_BUILD_MISSING = "the earlier token build of 5 Dec 2026, eb5ad11f…, is missing; see client/README.md";
const testAddr = (b: number) => getAddressDecoder().decode(new Uint8Array(32).fill(b));
const IDS = JSON.parse(readFileSync(new URL("../../config/devnet-program-ids.json", import.meta.url), "utf8")) as { tokenProgram: string };
const PROGRAM = IDS.tokenProgram as Address;
const OWNER = testAddr(0x11);
const RECIPIENT = testAddr(0x22);
const STRANGER = testAddr(0x33);
const MINT = testAddr(0x44);
const AGENT = testAddr(0x55); // the SPL delegate
/** The owner's separate token account for payouts: a plain token account at its own address, not the associated one. */
const PAYOUT_TA = testAddr(0x61);
const AGENT_TA = testAddr(0x62);
const SOL = 1_000_000_000n;
const T0 = 1_800_000_000n;
const DECIMALS = 6;
const UNIT = 1_000_000n;
const START = 100n * UNIT;
const AMOUNT = 25n * UNIT;
const WINDOW = 300n;

const enc = getAddressEncoder();
/** Test set-up: puts a mint on the token program's list (fixtures/mint-list.ts). */
const listMint = await mintLister(PROGRAM);
const dec = getAddressDecoder();
function setAcc(svm: LiteSVM, address: Address, owner: Address, data: Uint8Array) {
  svm.setAccount({ address, lamports: lamports(BigInt(svm.minimumBalanceForRentExemption(BigInt(data.length)))), data, programAddress: owner, executable: false, space: BigInt(data.length) });
}
function mkMint(svm: LiteSVM, mint: Address) {
  const d = new Uint8Array(82);
  d[0] = 1; d.set(enc.encode(testAddr(0x99)), 4);
  new DataView(d.buffer).setBigUint64(36, 1_000_000_000_000n, true);
  d[44] = DECIMALS; d[45] = 1;
  setAcc(svm, mint, TOKEN_PROGRAM_ADDRESS, d);
  listMint(svm, mint);
}
function mkTokenAccount(svm: LiteSVM, at: Address, mint: Address, owner: Address, amount: bigint) {
  const d = new Uint8Array(165);
  d.set(enc.encode(mint), 0); d.set(enc.encode(owner), 32);
  new DataView(d.buffer).setBigUint64(64, amount, true);
  d[108] = 1;
  setAcc(svm, at, TOKEN_PROGRAM_ADDRESS, d);
}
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
  if (res instanceof FailedTransactionMetadata) return { ok: false as const, err: `${res.meta().logs().slice(-1).join("")} [${String(res.err())}]` };
  return { ok: true as const, err: "" };
}
const lam = (svm: LiteSVM, a: Address) => BigInt(svm.getBalance(a) ?? 0n);
const gone = (svm: LiteSVM, a: Address) => lam(svm, a) === 0n;
const taData = (svm: LiteSVM, a: Address) => {
  const acc = svm.getAccount(a);
  assert.ok(acc.exists, `token account ${a} exists`);
  return acc.data;
};
const tbal = (svm: LiteSVM, a: Address) => { const d = taData(svm, a); return new DataView(d.buffer, d.byteOffset).getBigUint64(64, true); };
/** The delegate and the amount it may still move, as SPL Token stores them (COption at 72, u64 at 121). */
const delegation = (svm: LiteSVM, a: Address) => {
  const d = taData(svm, a);
  const dv = new DataView(d.buffer, d.byteOffset);
  return { delegate: dv.getUint32(72, true) === 1 ? dec.decode(d.subarray(76, 108)) : null, amount: dv.getBigUint64(121, true) };
};
const rpcOf = (svm: LiteSVM) => ({
  getMinimumBalanceForRentExemption: (n: bigint) => ({ send: async () => svm.minimumBalanceForRentExemption(n) }),
  getAccountInfo: (a: Address, _c: { encoding: "base64" }) => ({
    send: async () => {
      const acc = svm.getAccount(a);
      return { value: acc.exists ? { data: [Buffer.from(acc.data).toString("base64"), "base64"] as [string, string], owner: acc.programAddress as string } : null };
    },
  }),
});

/** SPL Token `Approve` (opcode 4): the owner lets `delegate` move up to `amount` from `source`. */
function approve(source: Address, delegate: Address, owner: Address, amount: bigint): Instruction {
  const data = new Uint8Array(9);
  data[0] = 4;
  new DataView(data.buffer).setBigUint64(1, amount, true);
  return { programAddress: TOKEN_PROGRAM_ADDRESS, accounts: [{ address: source, role: AccountRole.WRITABLE }, { address: delegate, role: AccountRole.READONLY }, { address: owner, role: AccountRole.READONLY_SIGNER }], data };
}
/** SPL Token `Revoke` (opcode 5): the owner takes the delegation away. */
function revoke(source: Address, owner: Address): Instruction {
  return { programAddress: TOKEN_PROGRAM_ADDRESS, accounts: [{ address: source, role: AccountRole.WRITABLE }, { address: owner, role: AccountRole.READONLY_SIGNER }], data: new Uint8Array([5]) };
}

let ownerAta: Address, recipientTa: Address;
async function env(so: URL | string = SO) {
  if (!existsSync(so)) throw new Error(`${String(so)} missing: run scripts/build-program.sh before the tests`);
  const svm = new LiteSVM().withSigverify(false);
  svm.addProgram(PROGRAM, readFileSync(so));
  const c = svm.getClock();
  svm.setClock(new Clock(c.slot, c.epochStartTimestamp, c.epoch, c.leaderScheduleEpoch, T0));
  for (const a of [OWNER, RECIPIENT, STRANGER, AGENT]) fund(svm, a, 10n * SOL);
  mkMint(svm, MINT);
  ownerAta = await findAssociatedTokenAddress({ owner: OWNER, mint: MINT });
  recipientTa = await findAssociatedTokenAddress({ owner: RECIPIENT, mint: MINT });
  mkTokenAccount(svm, ownerAta, MINT, OWNER, 7n * UNIT); // the owner's main account: no delegate, left alone
  mkTokenAccount(svm, PAYOUT_TA, MINT, OWNER, START);
  mkTokenAccount(svm, AGENT_TA, MINT, AGENT, 0n);
  mkTokenAccount(svm, recipientTa, MINT, RECIPIENT, 0n);
  return svm;
}
const allow = (svm: LiteSVM, amount: bigint) => assert.ok(send(svm, OWNER, [approve(PAYOUT_TA, AGENT, OWNER, amount)]).ok, "approve");

/** Vault token account and create (op 4) in one transaction, sent and paid by the delegate. */
async function delegated(svm: LiteSVM, nonce: number, o: { amount?: bigint; owner?: Address; ownerTokenAccount?: Address; feePayer?: Address; edit?: (ix: Instruction) => Instruction } = {}) {
  const owner = o.owner ?? OWNER;
  const feePayer = o.feePayer ?? AGENT;
  const vix = await getCreateVaultTokenAccountInstruction({ programId: PROGRAM, payer: feePayer, sender: owner, nonce, mint: MINT });
  const rentLamports = await getTokenStateRent(rpcOf(svm));
  const ix = await getTokenCreateDelegatedInstruction({
    programId: PROGRAM, authority: AGENT, owner, recipient: RECIPIENT, mint: MINT, ownerTokenAccount: o.ownerTokenAccount ?? PAYOUT_TA,
    nonce, amount: o.amount ?? AMOUNT, delaySeconds: WINDOW, rentLamports,
  });
  const r = send(svm, feePayer, [vix, o.edit ? o.edit(ix) : ix]);
  return { ...r, state: ix.state, vta: ix.vaultTokenAccount, rentLamports, ix };
}
const settleBase = (v: { state: Address; vta: Address }) => ({ programId: PROGRAM, state: v.state, mint: MINT, vaultTokenAccount: v.vta });
const meta = (ix: Instruction, i: number, m: { address: Address; role: AccountRole }): Instruction => ({ ...ix, accounts: ix.accounts!.map((a, j) => (j === i ? m : a)) });

test("1. create by a delegate: the tokens leave the owner's payout account, the vault's sender is the owner, the allowance shrinks", async () => {
  const svm = await env();
  allow(svm, 60n * UNIT);
  const agentBefore = lam(svm, AGENT), ownerBefore = lam(svm, OWNER);
  const v = await delegated(svm, 1);
  assert.ok(v.ok, v.err);
  assert.equal(tbal(svm, PAYOUT_TA), START - AMOUNT);
  assert.equal(tbal(svm, v.vta), AMOUNT);
  const st = await fetchTokenVault(rpcOf(svm), PROGRAM, v.state);
  assert.ok(st);
  assert.equal(st.sender, OWNER, "the state records the owner");
  assert.deepEqual([st.recipient, st.mint, st.vaultTokenAccount, st.amount, st.releaseAt, st.nonce], [RECIPIENT, MINT, v.vta, AMOUNT, T0 + WINDOW, 1]);
  const stateAcc = svm.getAccount(v.state);
  assert.ok(stateAcc.exists && !Buffer.from(stateAcc.data).includes(Buffer.from(enc.encode(AGENT))), "the delegate's key is not in the state");
  assert.deepEqual(delegation(svm, PAYOUT_TA), { delegate: AGENT, amount: 35n * UNIT });
  assert.equal(lam(svm, OWNER), ownerBefore, "the owner pays nothing at create");
  assert.ok(agentBefore - lam(svm, AGENT) >= v.rentLamports + lam(svm, v.vta), "the delegate paid the rent of both accounts");
  assert.equal(tbal(svm, ownerAta), 7n * UNIT);
  assert.equal(tbal(svm, AGENT_TA), 0n);
});

test("2. cancel: the owner cancels inside the window and gets the tokens and both rents; the delegate cannot cancel", async () => {
  const svm = await env();
  allow(svm, 60n * UNIT);
  const v = await delegated(svm, 2);
  assert.ok(v.ok, v.err);
  const vtaRent = lam(svm, v.vta);
  // the delegate tries: in the sender slot with the owner's account, and with its own account as the refund target
  const asAgent = send(svm, AGENT, [getTokenCancelInstruction({ ...settleBase(v), sender: AGENT, senderTokenAccount: PAYOUT_TA })]);
  assert.match(asAgent.err, /InvalidArgument/);
  const toAgent = send(svm, AGENT, [getTokenCancelInstruction({ ...settleBase(v), sender: AGENT, senderTokenAccount: AGENT_TA })]);
  assert.match(toAgent.err, /InvalidAccountData/, "a refund lands in a token account of the recorded sender and nowhere else");
  // the owner's key in the sender slot without its signature
  const unsigned = getTokenCancelInstruction({ ...settleBase(v), sender: OWNER, senderTokenAccount: PAYOUT_TA });
  const noSig = send(svm, AGENT, [meta(unsigned, 0, { address: OWNER, role: AccountRole.WRITABLE })]);
  assert.match(noSig.err, /MissingRequiredSignature/);
  assert.equal(tbal(svm, v.vta), AMOUNT, "nothing moved");
  const ownerBefore = lam(svm, OWNER);
  const ok = send(svm, STRANGER, [getTokenCancelInstruction({ ...settleBase(v), sender: OWNER, senderTokenAccount: PAYOUT_TA })]);
  assert.ok(ok.ok, ok.err);
  assert.equal(tbal(svm, PAYOUT_TA), START, "all tokens are back in the owner's account");
  assert.equal(tbal(svm, AGENT_TA), 0n);
  assert.ok(gone(svm, v.state) && gone(svm, v.vta));
  assert.equal(lam(svm, OWNER) - ownerBefore, v.rentLamports + vtaRent, "both rents go to the owner (another account paid the fee)");
  assert.deepEqual(delegation(svm, PAYOUT_TA), { delegate: AGENT, amount: 35n * UNIT }, "the refund does not restore the allowance");
});

test("3. release: after the timer anyone sends it; the tokens go to the recipient and the rents to the owner", async () => {
  const svm = await env();
  allow(svm, 60n * UNIT);
  const v = await delegated(svm, 3);
  assert.ok(v.ok, v.err);
  const vtaRent = lam(svm, v.vta);
  const rel = getTokenReleaseInstruction({ ...settleBase(v), recipientTokenAccount: recipientTa, sender: OWNER });
  assert.match(send(svm, STRANGER, [rel]).err, /InvalidArgument/, "before the timer release is refused");
  warp(svm, WINDOW);
  assert.match(send(svm, STRANGER, [getTokenCancelInstruction({ ...settleBase(v), sender: OWNER, senderTokenAccount: PAYOUT_TA })]).err, /InvalidArgument/, "after the timer cancel is refused");
  const toAgent = getTokenReleaseInstruction({ ...settleBase(v), recipientTokenAccount: recipientTa, sender: AGENT });
  assert.match(send(svm, STRANGER, [toAgent]).err, /InvalidArgument/, "the rent target must be the recorded sender");
  const ownerBefore = lam(svm, OWNER);
  const ok = send(svm, STRANGER, [rel]);
  assert.ok(ok.ok, ok.err);
  assert.equal(tbal(svm, recipientTa), AMOUNT);
  assert.equal(tbal(svm, PAYOUT_TA), START - AMOUNT);
  assert.equal(lam(svm, OWNER) - ownerBefore, v.rentLamports + vtaRent);
  assert.ok(gone(svm, v.state) && gone(svm, v.vta));
});

test("4. reclaim: the owner reclaims after releaseAt + 7 days; the delegate cannot", async () => {
  const svm = await env();
  allow(svm, 60n * UNIT);
  const v = await delegated(svm, 4);
  assert.ok(v.ok, v.err);
  const mine = getTokenReclaimInstruction({ ...settleBase(v), sender: OWNER, senderTokenAccount: PAYOUT_TA });
  warp(svm, WINDOW + RECLAIM_DELAY_SECONDS - 1n);
  assert.match(send(svm, STRANGER, [mine]).err, /InvalidArgument/, "one second early");
  warp(svm, 1n);
  assert.match(send(svm, AGENT, [getTokenReclaimInstruction({ ...settleBase(v), sender: AGENT, senderTokenAccount: PAYOUT_TA })]).err, /InvalidArgument/);
  assert.match(send(svm, AGENT, [getTokenReclaimInstruction({ ...settleBase(v), sender: AGENT, senderTokenAccount: AGENT_TA })]).err, /InvalidAccountData/);
  const ok = send(svm, STRANGER, [mine]);
  assert.ok(ok.ok, ok.err);
  assert.equal(tbal(svm, PAYOUT_TA), START);
  assert.equal(tbal(svm, recipientTa), 0n);
  assert.ok(gone(svm, v.state) && gone(svm, v.vta));
});

test("5. without a delegation, above the allowance, with the allowance used up, and after Revoke: create is refused and leaves nothing", async () => {
  const svm = await env();
  const nothingLeft = (v: { state: Address; vta: Address }, what: string) => {
    assert.ok(gone(svm, v.state) && gone(svm, v.vta), `${what}: no state account and no vault token account`);
    assert.equal(tbal(svm, AGENT_TA), 0n);
  };
  const none = await delegated(svm, 10);
  assert.equal(none.ok, false, "no Approve was given");
  nothingLeft(none, "no delegation");
  assert.equal(tbal(svm, PAYOUT_TA), START);

  allow(svm, 10n * UNIT);
  const over = await delegated(svm, 11);
  assert.equal(over.ok, false, "25 is above an allowance of 10");
  nothingLeft(over, "above the allowance");
  assert.deepEqual(delegation(svm, PAYOUT_TA), { delegate: AGENT, amount: 10n * UNIT });

  allow(svm, 30n * UNIT); // Approve sets the amount, it does not add
  const opened = await delegated(svm, 12);
  assert.ok(opened.ok, opened.err);
  const second = await delegated(svm, 13);
  assert.equal(second.ok, false, "5 is left of 30");
  nothingLeft(second, "allowance used up");
  assert.equal(tbal(svm, PAYOUT_TA), START - AMOUNT);

  allow(svm, 60n * UNIT);
  assert.ok(send(svm, OWNER, [revoke(PAYOUT_TA, OWNER)]).ok, "revoke");
  assert.deepEqual(delegation(svm, PAYOUT_TA), { delegate: null, amount: 0n });
  const after = await delegated(svm, 14);
  assert.equal(after.ok, false, "after Revoke the delegate moves nothing");
  nothingLeft(after, "after Revoke");
  assert.equal(tbal(svm, PAYOUT_TA), START - AMOUNT);
  // the vault made before the Revoke is still the owner's to cancel
  const ok = send(svm, STRANGER, [getTokenCancelInstruction({ ...settleBase(opened), sender: OWNER, senderTokenAccount: PAYOUT_TA })]);
  assert.ok(ok.ok, ok.err);
  assert.equal(tbal(svm, PAYOUT_TA), START);

  allow(svm, 60n * UNIT);
  const again = await delegated(svm, 15);
  assert.ok(again.ok, `a new Approve lets the delegate work again: ${again.err}`);
});

test("6. refusals: no signature, a token account of somebody else, owner = recipient, the same account twice, too few accounts", async () => {
  const svm = await env();
  allow(svm, 60n * UNIT);
  // the delegate in its slot without the signer flag; another account pays the fee, so the runtime adds no flag
  const noSig = await delegated(svm, 20, { feePayer: STRANGER, edit: (ix) => meta(ix, 0, { address: AGENT, role: AccountRole.WRITABLE }) });
  assert.match(noSig.err, /MissingRequiredSignature/);

  // the delegate names a stranger as the owner while the tokens are the real owner's
  const wrongOwner = await delegated(svm, 22, { owner: STRANGER });
  assert.match(wrongOwner.err, /InvalidAccountData/, "the source token account must be held by the named owner");

  // the delegate names the real owner and points at its own token account
  const ownTa = await delegated(svm, 23, { ownerTokenAccount: AGENT_TA });
  assert.match(ownTa.err, /InvalidAccountData/);

  const rent = await getTokenStateRent(rpcOf(svm));
  await assert.rejects(getTokenCreateDelegatedInstruction({ programId: PROGRAM, authority: AGENT, owner: OWNER, recipient: OWNER, mint: MINT, ownerTokenAccount: PAYOUT_TA, nonce: 24, amount: AMOUNT, rentLamports: rent }), /recipient must differ/);
  const sameRecip = await delegated(svm, 24, { edit: (ix) => meta(ix, 3, { address: OWNER, role: AccountRole.READONLY }) });
  assert.equal(sameRecip.ok, false, "owner = recipient is refused on chain");

  await assert.rejects(getTokenCreateDelegatedInstruction({ programId: PROGRAM, authority: OWNER, owner: OWNER, recipient: RECIPIENT, mint: MINT, ownerTokenAccount: PAYOUT_TA, nonce: 25, amount: AMOUNT, rentLamports: rent }), /same account/);
  // a rent of 0, and a rent below the minimum the caller names, are refused before an instruction is built
  const rp = { programId: PROGRAM, authority: AGENT, owner: OWNER, recipient: RECIPIENT, mint: MINT, ownerTokenAccount: PAYOUT_TA, nonce: 26, amount: AMOUNT };
  await assert.rejects(getTokenCreateDelegatedInstruction({ ...rp, rentLamports: 0n }), /rentLamports is 0.*getTokenStateRent/);
  await assert.rejects(getTokenCreateDelegatedInstruction({ ...rp, rentLamports: rent - 1n, rentExemptMinimum: rent }), /below the rent-exempt minimum/);
  assert.ok(await getTokenCreateDelegatedInstruction({ ...rp, rentLamports: rent, rentExemptMinimum: rent }));
  const twice = await delegated(svm, 25, { edit: (ix) => meta(ix, 1, { address: AGENT, role: AccountRole.WRITABLE_SIGNER }) });
  assert.equal(twice.ok, false, "the same account as authority and owner is refused on chain");

  const short = await delegated(svm, 26, { edit: (ix) => ({ ...ix, accounts: ix.accounts!.slice(0, 8) }) });
  assert.match(short.err, /NotEnoughAccountKeys/);
  assert.equal(tbal(svm, PAYOUT_TA), START, "no refused create moved a token");
  assert.deepEqual(delegation(svm, PAYOUT_TA), { delegate: AGENT, amount: 60n * UNIT });
});

test("7. the payout account is a separate token account of the owner; the main account is not touched, and the owner chooses where a refund lands", async () => {
  const svm = await env();
  assert.notEqual(PAYOUT_TA, ownerAta);
  allow(svm, 60n * UNIT);
  assert.deepEqual(delegation(svm, ownerAta), { delegate: null, amount: 0n }, "no delegation on the main account");
  const fromMain = await delegated(svm, 30, { ownerTokenAccount: ownerAta, amount: 1n * UNIT });
  assert.equal(fromMain.ok, false, "the delegate cannot draw from the owner's main account");
  const v = await delegated(svm, 31);
  assert.ok(v.ok, v.err);
  assert.equal(tbal(svm, ownerAta), 7n * UNIT);
  const ok = send(svm, STRANGER, [getTokenCancelInstruction({ ...settleBase(v), sender: OWNER, senderTokenAccount: ownerAta })]);
  assert.ok(ok.ok, ok.err);
  assert.equal(tbal(svm, ownerAta), 7n * UNIT + AMOUNT, "the owner sent the refund to the main account");
  assert.equal(tbal(svm, PAYOUT_TA), START - AMOUNT);
});

test("8. op 0 next to op 4: a sender-signed create still works, and both kinds of vault settle side by side", async () => {
  const svm = await env();
  allow(svm, 60n * UNIT);
  const vix = await getCreateVaultTokenAccountInstruction({ programId: PROGRAM, payer: OWNER, sender: OWNER, nonce: 40, mint: MINT });
  const ix = await getTokenCreateInstruction({ programId: PROGRAM, sender: OWNER, recipient: RECIPIENT, mint: MINT, senderTokenAccount: ownerAta, nonce: 40, amount: 2n * UNIT, delaySeconds: WINDOW, rentLamports: await getTokenStateRent(rpcOf(svm)) });
  const own = send(svm, OWNER, [vix, ix]);
  assert.ok(own.ok, own.err);
  const v = await delegated(svm, 41);
  assert.ok(v.ok, v.err);
  assert.notEqual(ix.state, v.state);
  const sameNonce = await delegated(svm, 40);
  assert.equal(sameNonce.ok, false, "one vault per (owner, nonce), whoever created it");
  warp(svm, WINDOW);
  for (const x of [{ state: ix.state, vta: ix.vaultTokenAccount }, v]) {
    const r = send(svm, STRANGER, [getTokenReleaseInstruction({ ...settleBase(x), recipientTokenAccount: recipientTa, sender: OWNER })]);
    assert.ok(r.ok, r.err);
  }
  assert.equal(tbal(svm, recipientTa), 2n * UNIT + AMOUNT);
});

test("9. upgrade rehearsal: vaults created by the earlier build of 5 December 2026 are cancelled, released and reclaimed by this build", async (t) => {
  if (!existsSync(DEPLOYED_SO)) { t.skip(EARLIER_BUILD_MISSING); return; }
  const oldBytes = readFileSync(DEPLOYED_SO);
  assert.equal(createHash("sha256").update(oldBytes).digest("hex"), DEPLOYED_SHA256, "the earlier build is the one recorded in docs/lean-verify.md");
  assert.notEqual(createHash("sha256").update(readFileSync(SO)).digest("hex"), DEPLOYED_SHA256, "the build under test is a different file");
  const svm = await env(DEPLOYED_SO);
  allow(svm, 60n * UNIT);
  const old4 = await delegated(svm, 50);
  assert.match(old4.err, /InvalidInstructionData/, "the earlier build has no op 4");
  const rent = await getTokenStateRent(rpcOf(svm));
  const made: { state: Address; vta: Address }[] = [];
  for (const nonce of [51, 52, 53]) {
    const vix = await getCreateVaultTokenAccountInstruction({ programId: PROGRAM, payer: OWNER, sender: OWNER, nonce, mint: MINT });
    const ix = await getTokenCreateInstruction({ programId: PROGRAM, sender: OWNER, recipient: RECIPIENT, mint: MINT, senderTokenAccount: PAYOUT_TA, nonce, amount: 10n * UNIT, delaySeconds: WINDOW, rentLamports: rent });
    const r = send(svm, OWNER, [vix, ix]);
    assert.ok(r.ok, r.err);
    made.push({ state: ix.state, vta: ix.vaultTokenAccount });
  }
  const before = await Promise.all(made.map((m) => fetchTokenVault(rpcOf(svm), PROGRAM, m.state)));
  // the upgrade: the same program address now runs the new file
  svm.addProgram(PROGRAM, readFileSync(SO));
  const after = await Promise.all(made.map((m) => fetchTokenVault(rpcOf(svm), PROGRAM, m.state)));
  assert.deepEqual(after, before, "the stored vaults read the same after the upgrade");
  assert.equal(tbal(svm, PAYOUT_TA), START - 30n * UNIT);

  const cancel = send(svm, STRANGER, [getTokenCancelInstruction({ ...settleBase(made[0]), sender: OWNER, senderTokenAccount: PAYOUT_TA })]);
  assert.ok(cancel.ok, `cancel of an earlier vault: ${cancel.err}`);
  assert.equal(tbal(svm, PAYOUT_TA), START - 20n * UNIT);
  warp(svm, WINDOW);
  const release = send(svm, STRANGER, [getTokenReleaseInstruction({ ...settleBase(made[1]), recipientTokenAccount: recipientTa, sender: OWNER })]);
  assert.ok(release.ok, `release of an earlier vault: ${release.err}`);
  assert.equal(tbal(svm, recipientTa), 10n * UNIT);
  warp(svm, RECLAIM_DELAY_SECONDS);
  const reclaim = send(svm, STRANGER, [getTokenReclaimInstruction({ ...settleBase(made[2]), sender: OWNER, senderTokenAccount: PAYOUT_TA })]);
  assert.ok(reclaim.ok, `reclaim of an earlier vault: ${reclaim.err}`);
  assert.equal(tbal(svm, PAYOUT_TA), START - 10n * UNIT);
  for (const m of made) assert.ok(gone(svm, m.state) && gone(svm, m.vta));
  // and the new instruction works at the same address
  const v = await delegated(svm, 54);
  assert.ok(v.ok, v.err);
  assert.equal((await fetchTokenVault(rpcOf(svm), PROGRAM, v.state))?.sender, OWNER);
});

test("10. rollback rehearsal: vaults created by this build, by op 0 and by op 4, are cancelled, released and reclaimed by the earlier build of 5 December 2026", async (t) => {
  if (!existsSync(DEPLOYED_SO)) { t.skip(EARLIER_BUILD_MISSING); return; }
  const oldBytes = readFileSync(DEPLOYED_SO);
  assert.equal(createHash("sha256").update(oldBytes).digest("hex"), DEPLOYED_SHA256, "the earlier build is the one recorded in docs/lean-verify.md");
  const svm = await env();
  allow(svm, 90n * UNIT);
  const rent = await getTokenStateRent(rpcOf(svm));
  // three vaults by the owner's own create (op 0) and three by the delegate (op 4), all under this build
  const own: { state: Address; vta: Address }[] = [];
  for (const nonce of [60, 61, 62]) {
    const vix = await getCreateVaultTokenAccountInstruction({ programId: PROGRAM, payer: OWNER, sender: OWNER, nonce, mint: MINT });
    const ix = await getTokenCreateInstruction({ programId: PROGRAM, sender: OWNER, recipient: RECIPIENT, mint: MINT, senderTokenAccount: ownerAta, nonce, amount: UNIT, delaySeconds: WINDOW, rentLamports: rent });
    const r = send(svm, OWNER, [vix, ix]);
    assert.ok(r.ok, r.err);
    own.push({ state: ix.state, vta: ix.vaultTokenAccount });
  }
  const del: { state: Address; vta: Address }[] = [];
  for (const nonce of [63, 64, 65]) {
    const v = await delegated(svm, nonce);
    assert.ok(v.ok, v.err);
    del.push({ state: v.state, vta: v.vta });
  }
  const all = [...own, ...del];
  const before = await Promise.all(all.map((m) => fetchTokenVault(rpcOf(svm), PROGRAM, m.state)));
  assert.deepEqual(before.map((s) => s?.sender), all.map(() => OWNER));
  assert.equal(tbal(svm, PAYOUT_TA), START - 3n * AMOUNT);
  assert.equal(tbal(svm, ownerAta), 4n * UNIT);
  assert.deepEqual(delegation(svm, PAYOUT_TA), { delegate: AGENT, amount: 90n * UNIT - 3n * AMOUNT });

  // the rollback: the same program address runs the earlier file again
  svm.addProgram(PROGRAM, oldBytes);
  const after = await Promise.all(all.map((m) => fetchTokenVault(rpcOf(svm), PROGRAM, m.state)));
  assert.deepEqual(after, before, "the stored vaults read the same after the rollback");

  // what stops: create by a delegate. Nothing moves and the allowance stays as it was.
  const no4 = await delegated(svm, 66);
  assert.match(no4.err, /InvalidInstructionData/, "the earlier build has no op 4");
  assert.equal(tbal(svm, PAYOUT_TA), START - 3n * AMOUNT);
  assert.deepEqual(delegation(svm, PAYOUT_TA), { delegate: AGENT, amount: 90n * UNIT - 3n * AMOUNT });

  // a vault made by op 4 is still the owner's under the earlier build: the delegate cannot cancel it
  const asAgent = send(svm, AGENT, [getTokenCancelInstruction({ ...settleBase(del[0]), sender: AGENT, senderTokenAccount: PAYOUT_TA })]);
  assert.match(asAgent.err, /InvalidArgument/);
  const toAgent = send(svm, AGENT, [getTokenCancelInstruction({ ...settleBase(del[0]), sender: AGENT, senderTokenAccount: AGENT_TA })]);
  assert.match(toAgent.err, /InvalidAccountData/);

  // cancel inside the window: one vault of each kind. The owner gets the tokens and both rents of each vault.
  let ownerLam = lam(svm, OWNER);
  for (const [v, ta] of [[own[0], ownerAta], [del[0], PAYOUT_TA]] as const) {
    const back = lam(svm, v.state) + lam(svm, v.vta);
    const r = send(svm, STRANGER, [getTokenCancelInstruction({ ...settleBase(v), sender: OWNER, senderTokenAccount: ta })]);
    assert.ok(r.ok, `cancel by the earlier build: ${r.err}`);
    assert.equal(lam(svm, OWNER), ownerLam + back, "state rent and token account rent go to the owner");
    ownerLam = lam(svm, OWNER);
  }
  assert.equal(tbal(svm, ownerAta), 5n * UNIT);
  assert.equal(tbal(svm, PAYOUT_TA), START - 2n * AMOUNT);
  assert.deepEqual(delegation(svm, PAYOUT_TA), { delegate: AGENT, amount: 90n * UNIT - 3n * AMOUNT }, "a cancel does not give allowance back, under either build");

  // release after the window: one vault of each kind
  warp(svm, WINDOW);
  for (const v of [own[1], del[1]]) {
    const back = lam(svm, v.state) + lam(svm, v.vta);
    const r = send(svm, STRANGER, [getTokenReleaseInstruction({ ...settleBase(v), recipientTokenAccount: recipientTa, sender: OWNER })]);
    assert.ok(r.ok, `release by the earlier build: ${r.err}`);
    assert.equal(lam(svm, OWNER), ownerLam + back);
    ownerLam = lam(svm, OWNER);
  }
  assert.equal(tbal(svm, recipientTa), UNIT + AMOUNT);

  // reclaim after releaseAt + 7 days: one vault of each kind
  warp(svm, RECLAIM_DELAY_SECONDS);
  for (const [v, ta] of [[own[2], ownerAta], [del[2], PAYOUT_TA]] as const) {
    const r = send(svm, STRANGER, [getTokenReclaimInstruction({ ...settleBase(v), sender: OWNER, senderTokenAccount: ta })]);
    assert.ok(r.ok, `reclaim by the earlier build: ${r.err}`);
  }
  assert.equal(tbal(svm, ownerAta), 6n * UNIT);
  assert.equal(tbal(svm, PAYOUT_TA), START - AMOUNT);
  for (const m of all) assert.ok(gone(svm, m.state) && gone(svm, m.vta), "every vault of this build is closed by the earlier build");

  // what keeps working after the rollback: the owner's own create (op 0), and the owner's Revoke
  const vix = await getCreateVaultTokenAccountInstruction({ programId: PROGRAM, payer: OWNER, sender: OWNER, nonce: 63, mint: MINT });
  const ix = await getTokenCreateInstruction({ programId: PROGRAM, sender: OWNER, recipient: RECIPIENT, mint: MINT, senderTokenAccount: PAYOUT_TA, nonce: 63, amount: UNIT, delaySeconds: WINDOW, rentLamports: rent });
  const again = send(svm, OWNER, [vix, ix]);
  assert.ok(again.ok, `op 0 with a nonce that an op 4 vault used before: ${again.err}`);
  assert.ok(send(svm, OWNER, [revoke(PAYOUT_TA, OWNER)]).ok, "revoke");
  assert.deepEqual(delegation(svm, PAYOUT_TA), { delegate: null, amount: 0n });
});
