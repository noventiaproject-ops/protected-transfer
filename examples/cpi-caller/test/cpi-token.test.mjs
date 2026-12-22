// The example calling program (TokenVaultCaller) and the token vault program, both as compiled .so files, in LiteSVM,
// next to the SPL Token and Associated Token Account programs bundled with LiteSVM. The vault file is the build with
// create by a delegate (op 4), loaded at its declared id. Every address is a test address; nothing is deployed or sent
// anywhere. Signature verification is off, so "signs" below means the account is marked as a signer of the
// transaction. The signature of the delegate PDA is different: the runtime grants it during the CPI from the seeds
// the calling program gives to invoke_signed. Approve and Revoke are the real SPL Token instructions.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { test } from 'node:test';
import { AccountRole, appendTransactionMessageInstructions, compileTransaction, createTransactionMessage, getAddressDecoder, getAddressEncoder, getProgramDerivedAddress, isOffCurveAddress, lamports, pipe, setTransactionMessageFeePayer, setTransactionMessageLifetimeUsingBlockhash } from '@solana/kit';
import { Clock, FailedTransactionMetadata, LiteSVM } from 'litesvm';

const VAULT_SO = process.env.TOKEN_VAULT_SO ?? 'program/build/protected_transfer_token.so';
const CALLER_SO = process.env.TOKEN_CALLER_SO ?? 'examples/cpi-caller/build/token_vault_caller.so';
const VAULT = '8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo';
const SYSTEM = '11111111111111111111111111111111';
const TOKEN = 'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA';
const ATA = 'ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL';
const addr = (b) => getAddressDecoder().decode(new Uint8Array(32).fill(b));
const enc = (a) => new Uint8Array(getAddressEncoder().encode(a));
const CALLER = addr(0x44); // the id the example calling program is loaded at
const FEE_PAYER = addr(0x55);
const OPERATOR = addr(0x66);
const OTHER_OPERATOR = addr(0x77);
const OWNER = addr(0x11);
const RECIPIENT = addr(0x22);
const MINT = addr(0x33);
const PAYOUT_TA = addr(0x61); // the owner's token account that the delegate may draw from
const RECIPIENT_TA = addr(0x62);
const SOL = 1_000_000_000n;
const UNIT = 1_000_000n;
const START = 100n * UNIT;
const AMOUNT = 25n * UNIT;
const WINDOW = 300n;
const T0 = 1_800_000_000n;
const u32 = (n) => { const b = new Uint8Array(4); new DataView(b.buffer).setUint32(0, n, true); return b; };
const TAG = new TextEncoder().encode('DLGT');

const fund = (svm, a, l) => svm.setAccount({ address: a, lamports: lamports(l), data: new Uint8Array(), programAddress: SYSTEM, executable: false, space: 0n });
/** The mint list of the token vault program at its devnet id: PDA(["MINT", program id]). */
const MINT_LIST = 'Ut9suRbfF6wy8NfoQqcR1etifUeXd5K141hKbvg64Us';
const setData = (svm, address, data) => svm.setAccount({ address, lamports: lamports(BigInt(svm.minimumBalanceForRentExemption(BigInt(data.length)))), data, programAddress: TOKEN, executable: false, space: BigInt(data.length) });
function mkTokenAccount(svm, at, owner, amount) {
  const d = new Uint8Array(165);
  d.set(enc(MINT), 0); d.set(enc(owner), 32);
  new DataView(d.buffer).setBigUint64(64, amount, true);
  d[108] = 1;
  setData(svm, at, d);
}
function env() {
  const svm = new LiteSVM().withSigverify(false);
  svm.addProgram(VAULT, readFileSync(VAULT_SO));
  svm.addProgram(CALLER, readFileSync(CALLER_SO));
  const c = svm.getClock();
  svm.setClock(new Clock(c.slot, c.epochStartTimestamp, c.epoch, c.leaderScheduleEpoch, T0));
  for (const a of [FEE_PAYER, OWNER]) fund(svm, a, 10n * SOL);
  const m = new Uint8Array(82);
  m[0] = 1; m.set(enc(addr(0x99)), 4); new DataView(m.buffer).setBigUint64(36, 1_000_000_000_000n, true); m[44] = 6; m[45] = 1;
  setData(svm, MINT, m);
  // the mint is on the token vault program's list (set-up only: the list account is written as the program holds it)
  const list = new Uint8Array(336);
  list.set(new TextEncoder().encode('NOVMINT1'), 0); list.set(enc(MINT), 16); new DataView(list.buffer).setBigUint64(48, 1_000_000_000_000n, true);
  svm.setAccount({ address: MINT_LIST, lamports: lamports(BigInt(svm.minimumBalanceForRentExemption(336n))), data: list, programAddress: VAULT, executable: false, space: 336n });
  mkTokenAccount(svm, PAYOUT_TA, OWNER, START);
  mkTokenAccount(svm, RECIPIENT_TA, RECIPIENT, 0n);
  return svm;
}
const warp = (svm, s) => { const c = svm.getClock(); svm.setClock(new Clock(c.slot, c.epochStartTimestamp, c.epoch, c.leaderScheduleEpoch, c.unixTimestamp + s)); };
function send(svm, ixs) {
  const msg = pipe(createTransactionMessage({ version: 0 }), (m) => setTransactionMessageFeePayer(FEE_PAYER, m),
    (m) => setTransactionMessageLifetimeUsingBlockhash({ blockhash: svm.latestBlockhash(), lastValidBlockHeight: 0n }, m), (m) => appendTransactionMessageInstructions(ixs, m));
  const res = svm.sendTransaction(compileTransaction(msg));
  svm.expireBlockhash();
  return res instanceof FailedTransactionMetadata ? { ok: false, err: `${res.meta().logs().slice(-3).join(' | ')} [${res.toString()}]` } : { ok: true, units: res.computeUnitsConsumed() };
}
const bal = (svm, a) => svm.getBalance(a) ?? 0n;
const tokens = (svm, a) => { const d = svm.getAccount(a).data; return new DataView(d.buffer, d.byteOffset).getBigUint64(64, true); };
const delegation = (svm, a) => {
  const d = svm.getAccount(a).data; const dv = new DataView(d.buffer, d.byteOffset);
  return { delegate: dv.getUint32(72, true) === 1 ? getAddressDecoder().decode(d.subarray(76, 108)) : null, amount: dv.getBigUint64(121, true) };
};
const delegateOf = (operator) => getProgramDerivedAddress({ programAddress: CALLER, seeds: [TAG, enc(operator)] });
const stateOf = (owner, nonce) => getProgramDerivedAddress({ programAddress: VAULT, seeds: [u32(nonce), enc(owner)] });
const ataOf = async (owner) => (await getProgramDerivedAddress({ programAddress: ATA, seeds: [enc(owner), enc(TOKEN), enc(MINT)] }))[0];

/** SPL Token Approve (opcode 4) and Revoke (opcode 5), signed by the owner of the token account. */
const approve = (delegate, amount) => { const d = new Uint8Array(9); d[0] = 4; new DataView(d.buffer).setBigUint64(1, amount, true);
  return { programAddress: TOKEN, data: d, accounts: [{ address: PAYOUT_TA, role: AccountRole.WRITABLE }, { address: delegate, role: AccountRole.READONLY }, { address: OWNER, role: AccountRole.READONLY_SIGNER }] }; };
const revoke = () => ({ programAddress: TOKEN, data: new Uint8Array([5]), accounts: [{ address: PAYOUT_TA, role: AccountRole.WRITABLE }, { address: OWNER, role: AccountRole.READONLY_SIGNER }] });
/** The vault token account: the associated token account of the state PDA, created by the fee payer (idempotent create). */
const createVaultTa = (state, vaultTa) => ({ programAddress: ATA, data: new Uint8Array([1]), accounts: [{ address: FEE_PAYER, role: AccountRole.WRITABLE_SIGNER }, { address: vaultTa, role: AccountRole.WRITABLE },
  { address: state, role: AccountRole.READONLY }, { address: MINT, role: AccountRole.READONLY }, { address: SYSTEM, role: AccountRole.READONLY }, { address: TOKEN, role: AccountRole.READONLY }] });

/** The vault token account, then the example program's instruction, in one transaction. */
async function createViaCpi(svm, operator, nonce, o = {}) {
  const [delegate, delegateBump] = await delegateOf(o.delegateOf ?? operator);
  const [state, stateBump] = await stateOf(OWNER, nonce);
  const vaultTa = await ataOf(state);
  const rent = BigInt(svm.minimumBalanceForRentExemption(168n));
  const d = new Uint8Array(40); const dv = new DataView(d.buffer);
  d[0] = 0; d[1] = delegateBump;
  d[8] = o.innerOp ?? 4; d.set(u32(nonce), 9); d[13] = stateBump;
  dv.setBigUint64(16, o.amount ?? AMOUNT, true); dv.setBigUint64(24, WINDOW, true); dv.setBigUint64(32, rent, true);
  const ix = { programAddress: CALLER, data: d, accounts: [
    { address: operator, role: o.operatorSigns === false ? AccountRole.READONLY : AccountRole.READONLY_SIGNER },
    { address: delegate, role: AccountRole.WRITABLE }, { address: OWNER, role: AccountRole.READONLY }, { address: state, role: AccountRole.WRITABLE },
    { address: RECIPIENT, role: AccountRole.READONLY }, { address: MINT, role: AccountRole.READONLY }, { address: PAYOUT_TA, role: AccountRole.WRITABLE },
    { address: vaultTa, role: AccountRole.WRITABLE }, { address: SYSTEM, role: AccountRole.READONLY }, { address: TOKEN, role: AccountRole.READONLY },
    { address: o.vaultProgram ?? VAULT, role: AccountRole.READONLY },
    // the token vault program's pause account: PDA(["PAUS", program id]); every create names it
    { address: '5SPkXXbKuuz7HqAKZv2j64Taboc8U35N96HawNcdzAD1', role: AccountRole.READONLY },
    // its mint list: PDA(["MINT", program id]); every token create names it after the pause account
    { address: MINT_LIST, role: AccountRole.READONLY }] };
  return { delegate, state, vaultTa, rent, res: send(svm, [createVaultTa(state, vaultTa), ix]) };
}
const directCancel = (who, v, signs = true) => ({ programAddress: VAULT, data: new Uint8Array([1]), accounts: [{ address: who, role: signs ? AccountRole.WRITABLE_SIGNER : AccountRole.WRITABLE },
  { address: v.state, role: AccountRole.WRITABLE }, { address: MINT, role: AccountRole.READONLY }, { address: v.vaultTa, role: AccountRole.WRITABLE }, { address: PAYOUT_TA, role: AccountRole.WRITABLE }, { address: TOKEN, role: AccountRole.READONLY }] });
const directRelease = (v) => ({ programAddress: VAULT, data: new Uint8Array([2]), accounts: [{ address: v.state, role: AccountRole.WRITABLE }, { address: MINT, role: AccountRole.READONLY },
  { address: v.vaultTa, role: AccountRole.WRITABLE }, { address: RECIPIENT_TA, role: AccountRole.WRITABLE }, { address: OWNER, role: AccountRole.WRITABLE }, { address: TOKEN, role: AccountRole.READONLY }] });
/** The owner approves the operator's delegate PDA and the PDA gets lamports for the state rent. */
async function setup(svm, approved = 60n * UNIT) {
  const [delegate] = await delegateOf(OPERATOR);
  fund(svm, delegate, SOL);
  const a = send(svm, [approve(delegate, approved)]);
  assert.equal(a.ok, true, a.err);
  return delegate;
}

test('create through CPI: the tokens leave the owner\'s account under the approved amount, and the vault records the owner as the sender', async () => {
  const svm = env();
  const delegate = await setup(svm);
  assert.equal(isOffCurveAddress(delegate), true);
  const ownerBefore = bal(svm, OWNER);
  const v = await createViaCpi(svm, OPERATOR, 1);
  assert.equal(v.res.ok, true, v.res.err);
  assert.equal(tokens(svm, PAYOUT_TA), START - AMOUNT);
  assert.equal(tokens(svm, v.vaultTa), AMOUNT);
  const st = svm.getAccount(v.state);
  assert.equal(st.programAddress, VAULT);
  assert.deepEqual(new Uint8Array(st.data.slice(8, 40)), enc(OWNER), 'the stored sender is the owner');
  assert.deepEqual(new Uint8Array(st.data.slice(40, 72)), enc(RECIPIENT));
  assert.equal(Buffer.from(st.data).includes(Buffer.from(enc(delegate))), false, 'the delegate PDA is not in the state');
  assert.deepEqual(delegation(svm, PAYOUT_TA), { delegate, amount: 35n * UNIT });
  assert.equal(bal(svm, delegate), SOL - v.rent, 'the delegate PDA paid the state rent');
  assert.equal(bal(svm, OWNER), ownerBefore, 'the owner paid nothing and signed nothing');
  console.log('compute units, whole transaction (vault token account + create through CPI):', v.res.units);
});

test('the vault is the owner\'s: the owner cancels directly with a wallet signature and gets the tokens and both rents; the calling program has no say', async () => {
  const svm = env();
  const delegate = await setup(svm);
  const v = await createViaCpi(svm, OPERATOR, 2);
  assert.equal(v.res.ok, true, v.res.err);
  const asDelegate = send(svm, [directCancel(delegate, v, false)]);
  assert.equal(asDelegate.ok, false);
  assert.match(asDelegate.err, /InvalidArgument|invalid program argument/);
  const noSig = send(svm, [directCancel(OWNER, v, false)]);
  assert.equal(noSig.ok, false);
  assert.match(noSig.err, /MissingRequiredSignature|missing required signature/i);
  assert.equal(tokens(svm, v.vaultTa), AMOUNT);
  const ownerBefore = bal(svm, OWNER);
  const back = bal(svm, v.state) + bal(svm, v.vaultTa);
  const c = send(svm, [directCancel(OWNER, v)]);
  assert.equal(c.ok, true, c.err);
  assert.equal(tokens(svm, PAYOUT_TA), START);
  assert.equal(bal(svm, OWNER), ownerBefore + back, 'state rent and token account rent go to the owner');
  assert.equal(bal(svm, v.state), 0n);
  assert.deepEqual(delegation(svm, PAYOUT_TA), { delegate, amount: 35n * UNIT }, 'a cancel does not give the approved amount back');
  console.log('compute units: direct cancel by the owner', c.units);
});

test('after the window anyone releases directly, with no CPI: the recipient gets the tokens, the owner gets the rents', async () => {
  const svm = env();
  await setup(svm);
  const v = await createViaCpi(svm, OPERATOR, 3);
  assert.equal(v.res.ok, true, v.res.err);
  const early = send(svm, [directRelease(v)]);
  assert.equal(early.ok, false);
  assert.match(early.err, /invalid program argument/);
  warp(svm, WINDOW);
  const late = send(svm, [directCancel(OWNER, v)]);
  assert.equal(late.ok, false, 'the cancel window is over');
  const ownerBefore = bal(svm, OWNER);
  const back = bal(svm, v.state) + bal(svm, v.vaultTa);
  const r = send(svm, [directRelease(v)]);
  assert.equal(r.ok, true, r.err);
  assert.equal(tokens(svm, RECIPIENT_TA), AMOUNT);
  assert.equal(bal(svm, OWNER), ownerBefore + back);
  console.log('compute units: direct release', r.units);
});

test('the approved amount is the limit: above it, with it used up, and after Revoke the create through CPI is refused and nothing moves', async () => {
  const svm = env();
  await setup(svm, 30n * UNIT);
  const above = await createViaCpi(svm, OPERATOR, 10, { amount: 31n * UNIT });
  assert.equal(above.res.ok, false);
  assert.match(above.res.err, /custom program error: 0x1/, 'SPL Token: insufficient funds, the amount is above what the delegate may move');
  assert.equal(tokens(svm, PAYOUT_TA), START);
  assert.equal(bal(svm, above.state), 0n, 'no state account is left behind');
  const first = await createViaCpi(svm, OPERATOR, 11);
  assert.equal(first.res.ok, true, first.res.err);
  const second = await createViaCpi(svm, OPERATOR, 12);
  assert.equal(second.res.ok, false, '25 of 30 are used: 5 are left');
  assert.match(second.res.err, /custom program error: 0x1/);
  const r = send(svm, [revoke()]);
  assert.equal(r.ok, true, r.err);
  assert.deepEqual(delegation(svm, PAYOUT_TA), { delegate: null, amount: 0n });
  const after = await createViaCpi(svm, OPERATOR, 13, { amount: UNIT });
  assert.equal(after.res.ok, false);
  assert.match(after.res.err, /custom program error: 0x4/, 'SPL Token: owner does not match, the PDA is no delegate any more');
  assert.equal(tokens(svm, PAYOUT_TA), START - AMOUNT);
});

test('who cannot start it: no operator signature, another operator, and another operator that names the approved delegate', async () => {
  const svm = env();
  await setup(svm);
  const [otherDelegate] = await delegateOf(OTHER_OPERATOR);
  fund(svm, otherDelegate, SOL);
  const noSig = await createViaCpi(svm, OPERATOR, 20, { operatorSigns: false });
  assert.equal(noSig.res.ok, false);
  assert.match(noSig.res.err, /MissingRequiredSignature|missing required signature/i);
  // another operator with its own delegate PDA: that PDA signs, and the SPL Token program refuses it, since the owner approved a different address
  const other = await createViaCpi(svm, OTHER_OPERATOR, 21);
  assert.equal(other.res.ok, false);
  assert.match(other.res.err, /custom program error: 0x4/, 'SPL Token: owner does not match');
  // another operator names the approved delegate: the seeds (tag, other operator, bump) do not give that address,
  // so the runtime does not grant its signature
  const borrowed = await createViaCpi(svm, OTHER_OPERATOR, 22, { delegateOf: OPERATOR });
  assert.equal(borrowed.res.ok, false);
  assert.match(borrowed.res.err, /signer seeds|PrivilegeEscalation|ProgramFailedToComplete|MissingRequiredSignature/);
  assert.equal(tokens(svm, PAYOUT_TA), START);
  assert.deepEqual(delegation(svm, PAYOUT_TA).amount, 60n * UNIT);
});

test('other refusals: another callee, an inner instruction that is not create by a delegate, a delegate PDA without lamports for the rent', async () => {
  const svm = env();
  const [delegate] = await delegateOf(OPERATOR);
  assert.equal(send(svm, [approve(delegate, 60n * UNIT)]).ok, true);
  const poor = await createViaCpi(svm, OPERATOR, 30);
  assert.equal(poor.res.ok, false, 'the PDA holds no lamports');
  assert.match(poor.res.err, /custom program error: 0x1/, 'System Program: insufficient lamports');
  fund(svm, delegate, SOL);
  const wrong = await createViaCpi(svm, OPERATOR, 30, { vaultProgram: CALLER });
  assert.equal(wrong.res.ok, false);
  assert.match(wrong.res.err, /IncorrectProgramId|incorrect program id/i);
  const op0 = await createViaCpi(svm, OPERATOR, 30, { innerOp: 0 });
  assert.equal(op0.res.ok, false);
  assert.match(op0.res.err, /InvalidInstructionData|invalid instruction data/i);
  assert.equal(tokens(svm, PAYOUT_TA), START);
  assert.equal(bal(svm, delegate), SOL);
  const ok = await createViaCpi(svm, OPERATOR, 30);
  assert.equal(ok.res.ok, true, ok.res.err);
});
