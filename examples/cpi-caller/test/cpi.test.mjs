// The example calling program (VaultCaller) and the SOL vault program, both as compiled .so files, in LiteSVM.
// The vault file is the build that devnet runs, loaded at its declared id. Every address is a test address; nothing is
// deployed or sent anywhere. Signature verification is off, so "signs" below means the account is marked as a
// signer of the transaction. The signature of the escrow PDA is different: the runtime grants it during the
// CPI from the seeds the calling program gives to invoke_signed.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { test } from 'node:test';
import { AccountRole, appendTransactionMessageInstruction, compileTransaction, createTransactionMessage, getAddressDecoder, getAddressEncoder, getProgramDerivedAddress, isOffCurveAddress, lamports, pipe, setTransactionMessageFeePayer, setTransactionMessageLifetimeUsingBlockhash } from '@solana/kit';
import { Clock, FailedTransactionMetadata, LiteSVM } from 'litesvm';

const VAULT_SO = process.env.VAULT_SO ?? 'program/build/protected_transfer.so';
const CALLER_SO = process.env.CALLER_SO ?? 'examples/cpi-caller/build/vault_caller.so';
const VAULT = '98nkVrG2a1agCdsSVQxGjJDZsn5kVrjU7paHbUrkpR5D';
const SYSTEM = '11111111111111111111111111111111';
const addr = (b) => getAddressDecoder().decode(new Uint8Array(32).fill(b));
const enc = (a) => new Uint8Array(getAddressEncoder().encode(a));
const CALLER = addr(0x44); // the id the example calling program is loaded at
const FEE_PAYER = addr(0x55);
const AUTHORITY = addr(0x66);
const OTHER = addr(0x77);
const RECIPIENT = addr(0x22);
const SOL = 1_000_000_000n;
const RENT = 1_559_040n; // rent-exempt minimum for 96 bytes at LiteSVM's rate
const AMOUNT = 5_000_000n;
const T0 = 1_800_000_000n;
const WEEK = 604_800n;
const u32 = (n) => { const b = new Uint8Array(4); new DataView(b.buffer).setUint32(0, n, true); return b; };
const TAG = new TextEncoder().encode('ESCR');
// the vault program's pause account: PDA(["PAUS", program id]); every create names it
const PAUSE = 'D3hoHQZj1imnXNAZAodXZRuqy4UrdotZQNudebjrvCvw';

function env() {
  const svm = new LiteSVM().withSigverify(false);
  svm.addProgram(VAULT, readFileSync(VAULT_SO));
  svm.addProgram(CALLER, readFileSync(CALLER_SO));
  const c = svm.getClock();
  svm.setClock(new Clock(c.slot, c.epochStartTimestamp, c.epoch, c.leaderScheduleEpoch, T0));
  svm.setAccount({ address: FEE_PAYER, lamports: lamports(10n * SOL), data: new Uint8Array(), programAddress: SYSTEM, executable: false, space: 0n });
  return svm;
}
const warp = (svm, s) => { const c = svm.getClock(); svm.setClock(new Clock(c.slot, c.epochStartTimestamp, c.epoch, c.leaderScheduleEpoch, c.unixTimestamp + s)); };
function send(svm, ix) {
  const msg = pipe(createTransactionMessage({ version: 0 }), (m) => setTransactionMessageFeePayer(FEE_PAYER, m),
    (m) => setTransactionMessageLifetimeUsingBlockhash({ blockhash: svm.latestBlockhash(), lastValidBlockHeight: 0n }, m), (m) => appendTransactionMessageInstruction(ix, m));
  const res = svm.sendTransaction(compileTransaction(msg));
  svm.expireBlockhash();
  return res instanceof FailedTransactionMetadata ? { ok: false, err: res.toString() } : { ok: true, units: res.computeUnitsConsumed() };
}
const bal = (svm, a) => svm.getBalance(a) ?? 0n;
const escrowOf = (authority) => getProgramDerivedAddress({ programAddress: CALLER, seeds: [TAG, enc(authority)] });
const vaultOf = (sender, nonce) => getProgramDerivedAddress({ programAddress: VAULT, seeds: [u32(nonce), enc(sender)] });
const fund = (svm, a, l) => svm.setAccount({ address: a, lamports: lamports(l), data: new Uint8Array(), programAddress: SYSTEM, executable: false, space: 0n });

async function createViaCpi(authority, nonce, o = {}) {
  const [escrow, escrowBump] = await escrowOf(authority);
  const [vault, vaultBump] = await vaultOf(escrow, nonce);
  const d = new Uint8Array(40); const dv = new DataView(d.buffer);
  d[0] = 0; d[1] = escrowBump;
  d[8] = 0; d.set(u32(nonce), 9); d[13] = vaultBump;
  dv.setBigUint64(16, AMOUNT, true); dv.setBigUint64(24, o.delay ?? 60n, true); dv.setBigUint64(32, RENT, true);
  return { escrow, vault, ix: { programAddress: CALLER, data: d, accounts: [
    { address: authority, role: o.authoritySigns === false ? AccountRole.READONLY : AccountRole.READONLY_SIGNER },
    { address: escrow, role: AccountRole.WRITABLE }, { address: vault, role: AccountRole.WRITABLE }, { address: RECIPIENT, role: AccountRole.READONLY },
    { address: SYSTEM, role: AccountRole.READONLY }, { address: o.vaultProgram ?? VAULT, role: AccountRole.READONLY },
    { address: PAUSE, role: AccountRole.READONLY }] } };
}
async function settleViaCpi(op, authority, vault, o = {}) {
  const [escrow, escrowBump] = await escrowOf(o.escrowOf ?? authority);
  return { programAddress: CALLER, data: new Uint8Array([op, escrowBump]), accounts: [
    { address: authority, role: o.authoritySigns === false ? AccountRole.READONLY : AccountRole.READONLY_SIGNER },
    { address: escrow, role: AccountRole.WRITABLE }, { address: vault, role: AccountRole.WRITABLE }, { address: VAULT, role: AccountRole.READONLY }] };
}
const directCancel = (sender, vault, signs) => ({ programAddress: VAULT, data: new Uint8Array([1]), accounts: [{ address: sender, role: signs ? AccountRole.WRITABLE_SIGNER : AccountRole.WRITABLE }, { address: vault, role: AccountRole.WRITABLE }] });
const directRelease = (sender, vault) => ({ programAddress: VAULT, data: new Uint8Array([2]), accounts: [{ address: vault, role: AccountRole.WRITABLE }, { address: RECIPIENT, role: AccountRole.WRITABLE }, { address: sender, role: AccountRole.WRITABLE }] });

test('create through CPI: the escrow PDA is the stored sender, then cancel through CPI returns everything', async () => {
  const svm = env();
  const a = await createViaCpi(AUTHORITY, 1);
  assert.equal(isOffCurveAddress(a.escrow), true);
  fund(svm, a.escrow, SOL);
  const c = send(svm, a.ix);
  assert.equal(c.ok, true, c.err);
  assert.equal(bal(svm, a.escrow), SOL - AMOUNT - RENT);
  assert.equal(bal(svm, a.vault), AMOUNT + RENT);
  const v = svm.getAccount(a.vault);
  assert.equal(v.programAddress, VAULT);
  assert.deepEqual(new Uint8Array(v.data.slice(8, 40)), enc(a.escrow));
  assert.deepEqual(new Uint8Array(v.data.slice(40, 72)), enc(RECIPIENT));
  const x = send(svm, await settleViaCpi(1, AUTHORITY, a.vault));
  assert.equal(x.ok, true, x.err);
  assert.equal(bal(svm, a.escrow), SOL);
  assert.equal(bal(svm, a.vault), 0n);
  console.log('compute units, whole transaction: create through CPI', c.units, 'cancel through CPI', x.units);
});

test('after the timer anyone releases directly, with no CPI: the recipient gets the amount, the escrow gets the rent', async () => {
  const svm = env();
  const a = await createViaCpi(AUTHORITY, 2);
  fund(svm, a.escrow, SOL);
  assert.equal(send(svm, a.ix).ok, true);
  const early = send(svm, directRelease(a.escrow, a.vault));
  assert.equal(early.ok, false);
  assert.match(early.err, /InvalidArgument/);
  warp(svm, 61n);
  const late = send(svm, await settleViaCpi(1, AUTHORITY, a.vault));
  assert.equal(late.ok, false);
  assert.match(late.err, /InvalidArgument/);
  const r = send(svm, directRelease(a.escrow, a.vault));
  assert.equal(r.ok, true, r.err);
  assert.equal(bal(svm, RECIPIENT), AMOUNT);
  assert.equal(bal(svm, a.escrow), SOL - AMOUNT);
  console.log('compute units: direct release', r.units);
});

test('reclaim through CPI works from 7 days after the release time, and not one second earlier', async () => {
  const svm = env();
  const a = await createViaCpi(AUTHORITY, 3);
  fund(svm, a.escrow, SOL);
  assert.equal(send(svm, a.ix).ok, true);
  warp(svm, 60n + WEEK - 1n);
  const early = send(svm, await settleViaCpi(3, AUTHORITY, a.vault));
  assert.equal(early.ok, false);
  assert.match(early.err, /InvalidArgument/);
  warp(svm, 1n);
  const r = send(svm, await settleViaCpi(3, AUTHORITY, a.vault));
  assert.equal(r.ok, true, r.err);
  assert.equal(bal(svm, a.escrow), SOL);
  assert.equal(bal(svm, RECIPIENT), 0n);
});

test('who cannot cancel: no authority signature, another authority, and a direct call without the escrow signature', async () => {
  const svm = env();
  const a = await createViaCpi(AUTHORITY, 4);
  fund(svm, a.escrow, SOL);
  assert.equal(send(svm, a.ix).ok, true);
  const noSig = send(svm, await settleViaCpi(1, AUTHORITY, a.vault, { authoritySigns: false }));
  assert.equal(noSig.ok, false);
  assert.match(noSig.err, /MissingRequiredSignature/);
  // another authority signs and names the original authority's escrow: the seeds (tag, other authority, bump)
  // do not give the escrow's address, so the runtime does not grant the escrow's signature. Depending on the
  // bump the seeds give no valid address at all (ProgramFailedToComplete) or a different one (PrivilegeEscalation).
  const other = send(svm, await settleViaCpi(1, OTHER, a.vault, { escrowOf: AUTHORITY }));
  assert.equal(other.ok, false);
  assert.match(other.err, /ProgramFailedToComplete|PrivilegeEscalation|MissingRequiredSignature/);
  assert.equal(bal(svm, a.vault), AMOUNT + RENT);
  const direct = send(svm, directCancel(a.escrow, a.vault, false));
  assert.equal(direct.ok, false);
  assert.match(direct.err, /MissingRequiredSignature/);
  assert.equal(bal(svm, a.vault), AMOUNT + RENT);
});

test('create through CPI is refused without the authority signature, for another callee, and for an unfunded escrow', async () => {
  const svm = env();
  const a = await createViaCpi(AUTHORITY, 5, { authoritySigns: false });
  fund(svm, a.escrow, SOL);
  const noSig = send(svm, a.ix);
  assert.equal(noSig.ok, false);
  assert.match(noSig.err, /MissingRequiredSignature/);
  const wrong = send(svm, (await createViaCpi(AUTHORITY, 5, { vaultProgram: CALLER })).ix);
  assert.equal(wrong.ok, false);
  assert.match(wrong.err, /IncorrectProgramId/);
  const b = await createViaCpi(OTHER, 5);
  const poor = send(svm, b.ix);
  assert.equal(poor.ok, false);
  assert.equal(bal(svm, b.vault), 0n);
});
