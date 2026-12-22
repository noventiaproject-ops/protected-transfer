// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
/**
 * Local-only tests: the real protected_transfer_token.so runs in LiteSVM (npm litesvm) next to the real
 * SPL Token and Associated Token Account programs bundled with LiteSVM. Signature verification is OFF,
 * every address is a fixed test address (repeated bytes, nobody has a key), no keypair is created. The program
 * itself is loaded at its declared devnet id (config/devnet-program-ids.json); no key for it is used here.
 */
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { test } from "node:test";
import {
  appendTransactionMessageInstruction, compileTransaction, createTransactionMessage, getAddressDecoder,
  getAddressEncoder, lamports, pipe, setTransactionMessageFeePayer, setTransactionMessageLifetimeUsingBlockhash,
  type Address, type Instruction,
} from "@solana/kit";
import { Clock, FailedTransactionMetadata, LiteSVM } from "litesvm";
import { SYSTEM_PROGRAM_ADDRESS, RECLAIM_DELAY_SECONDS } from "../src/sol/index.ts";
import {
  TOKEN_PROGRAM_ADDRESS, TOKEN_2022_PROGRAM_ADDRESS, TOKEN_STATE_SIZE, canCancelToken, canReclaimToken, canReleaseToken,
  checkClassicMint, decodeTokenVault, fetchTokenVault, findAssociatedTokenAddress, findTokenStateAddress,
  getCreateVaultTokenAccountInstruction, getTokenCancelInstruction, getTokenCreateInstruction, getTokenReclaimInstruction,
  getTokenReleaseInstruction, getTokenStateRent, prepareTokenCreate,
} from "../src/token/index.ts";

import { mintLister } from "./fixtures/mint-list.ts";
const SO = new URL("../../program/build/protected_transfer_token.so", import.meta.url);
const testAddr = (b: number) => getAddressDecoder().decode(new Uint8Array(32).fill(b));
/** Declared devnet ids (config/devnet-program-ids.json): the program rejects every instruction elsewhere. */
const IDS = JSON.parse(readFileSync(new URL("../../config/devnet-program-ids.json", import.meta.url), "utf8")) as { solProgram: string; tokenProgram: string };
const PROGRAM = IDS.tokenProgram as Address;
const SENDER = testAddr(0x11);
const RECIPIENT = testAddr(0x22);
const STRANGER = testAddr(0x33);
const MINT = testAddr(0x44);
const OTHER_MINT = testAddr(0x45);
const MINT22 = testAddr(0x46);
const SOL = 1_000_000_000n;
const T0 = 1_800_000_000n;
const FEE = 5000n;
const DECIMALS = 6;
const AMOUNT = 25_000_000n; // 25 tokens at 6 decimals
const START = 100_000_000n;

const enc = getAddressEncoder();
/** Test set-up: puts a mint on the token program's list (fixtures/mint-list.ts). */
const listMint = await mintLister(PROGRAM);
function setAcc(svm: LiteSVM, address: Address, owner: Address, data: Uint8Array) {
  svm.setAccount({ address, lamports: lamports(BigInt(svm.minimumBalanceForRentExemption(BigInt(data.length)))), data, programAddress: owner, executable: false, space: BigInt(data.length) });
}
function mkMint(svm: LiteSVM, mint: Address, owner: Address = TOKEN_PROGRAM_ADDRESS) {
  const d = new Uint8Array(82);
  d[0] = 1; d.set(enc.encode(testAddr(0x99)), 4); // mint authority (test address)
  new DataView(d.buffer).setBigUint64(36, 1_000_000_000_000n, true);
  d[44] = DECIMALS; d[45] = 1;
  setAcc(svm, mint, owner, d);
  if (owner === TOKEN_PROGRAM_ADDRESS) listMint(svm, mint);
}
function mkTokenAccount(svm: LiteSVM, at: Address, mint: Address, owner: Address, amount: bigint, prog: Address = TOKEN_PROGRAM_ADDRESS) {
  const d = new Uint8Array(165);
  d.set(enc.encode(mint), 0); d.set(enc.encode(owner), 32);
  new DataView(d.buffer).setBigUint64(64, amount, true);
  d[108] = 1;
  setAcc(svm, at, prog, d);
}
function fund(svm: LiteSVM, a: Address, l: bigint) {
  svm.setAccount({ address: a, lamports: lamports(l), data: new Uint8Array(), programAddress: SYSTEM_PROGRAM_ADDRESS, executable: false, space: 0n });
}
function warp(svm: LiteSVM, secs: bigint) {
  const c = svm.getClock();
  svm.setClock(new Clock(c.slot, c.epochStartTimestamp, c.epoch, c.leaderScheduleEpoch, c.unixTimestamp + secs));
}
function send(svm: LiteSVM, feePayer: Address, ix: Instruction) {
  const msg = pipe(
    createTransactionMessage({ version: 0 }),
    (m) => setTransactionMessageFeePayer(feePayer, m),
    (m) => setTransactionMessageLifetimeUsingBlockhash({ blockhash: svm.latestBlockhash(), lastValidBlockHeight: 0n }, m),
    (m) => appendTransactionMessageInstruction(ix, m),
  );
  const res = svm.sendTransaction(compileTransaction(msg));
  svm.expireBlockhash();
  if (res instanceof FailedTransactionMetadata) {
    const err = `${res.meta().logs().slice(-1).join("")} [${String(res.err())}]`;
    if (process.env.SHOW_ERRS) console.log("   rejected:", err);
    return { ok: false as const, err };
  }
  return { ok: true as const, err: "" };
}
const lam = (svm: LiteSVM, a: Address) => BigInt(svm.getBalance(a) ?? 0n);
const tbal = (svm: LiteSVM, a: Address) => {
  const acc = svm.getAccount(a);
  assert.ok(acc.exists, "token account exists");
  return new DataView(acc.data.buffer, acc.data.byteOffset).getBigUint64(64, true);
};
const gone = (svm: LiteSVM, a: Address) => lam(svm, a) === 0n;
/** kit-style RPC backed by LiteSVM, for the read helpers. */
const rpcOf = (svm: LiteSVM) => ({
  getMinimumBalanceForRentExemption: (n: bigint) => ({ send: async () => svm.minimumBalanceForRentExemption(n) }),
  getAccountInfo: (a: Address, _c: { encoding: "base64" }) => ({
    send: async () => {
      const acc = svm.getAccount(a);
      return { value: acc.exists ? { data: [Buffer.from(acc.data).toString("base64"), "base64"] as [string, string], owner: acc.programAddress as string } : null };
    },
  }),
});

let senderTa: Address, recipientTa: Address, otherSenderTa: Address;
async function env(at: Address = PROGRAM) {
  if (!existsSync(SO)) throw new Error("program/build/protected_transfer_token.so missing: run scripts/build-program.sh first");
  const svm = new LiteSVM().withSigverify(false);
  svm.addProgram(at, readFileSync(SO));
  const c = svm.getClock();
  svm.setClock(new Clock(c.slot, c.epochStartTimestamp, c.epoch, c.leaderScheduleEpoch, T0));
  for (const a of [SENDER, RECIPIENT, STRANGER]) fund(svm, a, 10n * SOL);
  mkMint(svm, MINT); mkMint(svm, OTHER_MINT); mkMint(svm, MINT22, TOKEN_2022_PROGRAM_ADDRESS);
  senderTa = await findAssociatedTokenAddress({ owner: SENDER, mint: MINT });
  recipientTa = await findAssociatedTokenAddress({ owner: RECIPIENT, mint: MINT });
  otherSenderTa = await findAssociatedTokenAddress({ owner: SENDER, mint: OTHER_MINT });
  mkTokenAccount(svm, senderTa, MINT, SENDER, START);
  mkTokenAccount(svm, recipientTa, MINT, RECIPIENT, 0n);
  mkTokenAccount(svm, otherSenderTa, OTHER_MINT, SENDER, START);
  return svm;
}

/** Vault token account via the real ATA program, then create through prepareTokenCreate (client checks + builder). */
async function created(svm: LiteSVM, nonce: number, delaySeconds = 300n) {
  const vix = await getCreateVaultTokenAccountInstruction({ programId: PROGRAM, payer: SENDER, sender: SENDER, nonce, mint: MINT });
  assert.ok(send(svm, SENDER, vix).ok, "vault token account created by the ATA program");
  const rentLamports = await getTokenStateRent(rpcOf(svm));
  const ix = await prepareTokenCreate(rpcOf(svm), {
    programId: PROGRAM, sender: SENDER, recipient: RECIPIENT, mint: MINT, senderTokenAccount: senderTa,
    nonce, amount: AMOUNT, delaySeconds, rentLamports,
  });
  assert.equal(ix.vaultTokenAccount, vix.tokenAccount);
  assert.equal(ix.decimals, DECIMALS);
  const before = lam(svm, SENDER);
  const r = send(svm, SENDER, ix);
  assert.ok(r.ok, `create failed: ${r.err}`);
  const vtaRent = lam(svm, ix.vaultTokenAccount);
  return { ix, state: ix.state, vta: ix.vaultTokenAccount, rentLamports, vtaRent, afterCreate: lam(svm, SENDER), beforeCreate: before };
}

test("declared id: the token program runs at 8F9a…omVo and rejects create at any other address", async () => {
  assert.equal(PROGRAM, "8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo");
  const other = testAddr(0xb1);
  const svm = await env(other);
  const vix = await getCreateVaultTokenAccountInstruction({ programId: other, payer: SENDER, sender: SENDER, nonce: 1, mint: MINT });
  assert.ok(send(svm, SENDER, vix).ok, "vault token account created by the ATA program");
  const ix = await prepareTokenCreate(rpcOf(svm), {
    programId: other, sender: SENDER, recipient: RECIPIENT, mint: MINT, senderTokenAccount: senderTa,
    nonce: 1, amount: AMOUNT, delaySeconds: 60n, rentLamports: await getTokenStateRent(rpcOf(svm)),
  });
  const r = send(svm, SENDER, ix);
  assert.equal(r.ok, false);
  assert.match(String(r.err), /IncorrectProgramId/);
});

test("token create: PDA, state layout and fetch match Token.lean; tokens move into the vault", async () => {
  const svm = await env();
  const [state, bump] = await findTokenStateAddress({ programId: PROGRAM, sender: SENDER, nonce: 5 });
  const c = await created(svm, 5);
  assert.equal(c.state, state);
  assert.equal(c.ix.bump, bump);
  assert.equal(c.afterCreate, c.beforeCreate - c.rentLamports - FEE);
  assert.equal(tbal(svm, c.vta), AMOUNT);
  assert.equal(tbal(svm, senderTa), START - AMOUNT);
  const acc = svm.getAccount(state);
  assert.ok(acc.exists);
  assert.equal(acc.data.length, TOKEN_STATE_SIZE);
  assert.equal(acc.programAddress, PROGRAM);
  const v = await fetchTokenVault(rpcOf(svm), PROGRAM, state);
  assert.deepEqual(v, { sender: SENDER, recipient: RECIPIENT, mint: MINT, vaultTokenAccount: c.vta, amount: AMOUNT, releaseAt: T0 + 300n, bump, decimals: DECIMALS, nonce: 5 });
  assert.ok(canCancelToken(v!, T0) && !canReleaseToken(v!, T0) && !canReclaimToken(v!, T0 + 300n + RECLAIM_DELAY_SECONDS - 1n));
  assert.equal(decodeTokenVault(new Uint8Array(TOKEN_STATE_SIZE)), null, "zeroed magic decodes as settled");
});

test("token cancel before the timer: tokens and both rents back to the sender, vault token account and state closed", async () => {
  const svm = await env();
  const c = await created(svm, 6);
  const r = send(svm, SENDER, getTokenCancelInstruction({ programId: PROGRAM, sender: SENDER, state: c.state, mint: MINT, vaultTokenAccount: c.vta, senderTokenAccount: senderTa }));
  assert.ok(r.ok, r.err);
  assert.equal(tbal(svm, senderTa), START);
  assert.ok(gone(svm, c.vta), "vault token account closed");
  assert.ok(gone(svm, c.state), "state closed");
  assert.equal(lam(svm, SENDER), c.afterCreate + c.vtaRent + c.rentLamports - FEE);
  assert.equal(await fetchTokenVault(rpcOf(svm), PROGRAM, c.state), null);
});

test("token release after the timer by a third party: tokens to the recipient, both rents to the sender", async () => {
  const svm = await env();
  const c = await created(svm, 7);
  const rel = getTokenReleaseInstruction({ programId: PROGRAM, state: c.state, mint: MINT, vaultTokenAccount: c.vta, recipientTokenAccount: recipientTa, sender: SENDER });
  assert.equal(send(svm, STRANGER, rel).ok, false, "release before the timer rejected");
  warp(svm, 300n);
  const r = send(svm, STRANGER, rel);
  assert.ok(r.ok, r.err);
  assert.equal(tbal(svm, recipientTa), AMOUNT);
  assert.ok(gone(svm, c.vta) && gone(svm, c.state));
  assert.equal(lam(svm, SENDER), c.afterCreate + c.vtaRent + c.rentLamports);
  assert.equal(send(svm, STRANGER, rel).ok, false, "second release rejected");
});

test("token cancel after the timer is rejected; reclaim is rejected before releaseAt + 7 days and works after", async () => {
  const svm = await env();
  const c = await created(svm, 8);
  const base = { programId: PROGRAM, sender: SENDER, state: c.state, mint: MINT, vaultTokenAccount: c.vta, senderTokenAccount: senderTa };
  warp(svm, 300n);
  assert.equal(send(svm, SENDER, getTokenCancelInstruction(base)).ok, false, "cancel at the timer rejected");
  assert.equal(send(svm, SENDER, getTokenReclaimInstruction(base)).ok, false, "reclaim right after the timer rejected");
  warp(svm, RECLAIM_DELAY_SECONDS - 1n);
  const early = send(svm, SENDER, getTokenReclaimInstruction(base));
  assert.equal(early.ok, false, "reclaim 1 s before releaseAt + 7 days rejected");
  assert.match(early.err, /InvalidArgument/);
  warp(svm, 1n);
  const strangerTa = await findAssociatedTokenAddress({ owner: STRANGER, mint: MINT });
  mkTokenAccount(svm, strangerTa, MINT, STRANGER, 0n);
  assert.equal(send(svm, STRANGER, getTokenReclaimInstruction({ ...base, sender: STRANGER, senderTokenAccount: strangerTa })).ok, false, "non-sender reclaim rejected");
  const before = lam(svm, SENDER);
  const r = send(svm, SENDER, getTokenReclaimInstruction(base));
  assert.ok(r.ok, r.err);
  assert.equal(tbal(svm, senderTa), START);
  assert.ok(gone(svm, c.vta) && gone(svm, c.state));
  assert.equal(lam(svm, SENDER), before + c.vtaRent + c.rentLamports - FEE);
});

test("wrong mint is rejected by the client checks and on chain", async () => {
  const svm = await env();
  const p = { programId: PROGRAM, sender: SENDER, recipient: RECIPIENT, mint: MINT, senderTokenAccount: otherSenderTa, nonce: 9, amount: AMOUNT, delaySeconds: 60n, rentLamports: 1n };
  send(svm, SENDER, await getCreateVaultTokenAccountInstruction({ programId: PROGRAM, payer: SENDER, sender: SENDER, nonce: 9, mint: MINT }));
  await assert.rejects(prepareTokenCreate(rpcOf(svm), p), /different mint/);
  const c = await created(svm, 10);
  const vtaOther = (await getCreateVaultTokenAccountInstruction({ programId: PROGRAM, payer: SENDER, sender: SENDER, nonce: 10, mint: OTHER_MINT }));
  assert.ok(send(svm, SENDER, vtaOther).ok);
  const r = send(svm, SENDER, getTokenCancelInstruction({ programId: PROGRAM, sender: SENDER, state: c.state, mint: OTHER_MINT, vaultTokenAccount: c.vta, senderTokenAccount: otherSenderTa }));
  assert.equal(r.ok, false, "cancel with another mint rejected on chain");
  warp(svm, 300n);
  const otherRecipTa = await findAssociatedTokenAddress({ owner: RECIPIENT, mint: OTHER_MINT });
  mkTokenAccount(svm, otherRecipTa, OTHER_MINT, RECIPIENT, 0n);
  assert.equal(send(svm, STRANGER, getTokenReleaseInstruction({ programId: PROGRAM, state: c.state, mint: OTHER_MINT, vaultTokenAccount: c.vta, recipientTokenAccount: otherRecipTa, sender: SENDER })).ok, false, "release with another mint rejected on chain");
  assert.equal(tbal(svm, c.vta), AMOUNT, "vault untouched");
});

test("Token-2022 is rejected by the client (builders and account checks) and on chain", async () => {
  const svm = await env();
  const p = { programId: PROGRAM, sender: SENDER, recipient: RECIPIENT, mint: MINT, senderTokenAccount: senderTa, nonce: 11, amount: AMOUNT, delaySeconds: 60n, rentLamports: 1n };
  await assert.rejects(getTokenCreateInstruction({ ...p, tokenProgram: TOKEN_2022_PROGRAM_ADDRESS }), /Token-2022/);
  assert.throws(() => getTokenCancelInstruction({ programId: PROGRAM, sender: SENDER, state: SENDER, mint: MINT, vaultTokenAccount: senderTa, senderTokenAccount: senderTa, tokenProgram: TOKEN_2022_PROGRAM_ADDRESS }), /Token-2022/);
  await assert.rejects(checkClassicMint(rpcOf(svm), MINT22), /Token-2022/);
  const ta22 = testAddr(0x47);
  mkTokenAccount(svm, ta22, MINT22, SENDER, START, TOKEN_2022_PROGRAM_ADDRESS);
  await assert.rejects(prepareTokenCreate(rpcOf(svm), { ...p, mint: MINT22, senderTokenAccount: ta22 }), /Token-2022/);
  // hand-built create naming the Token-2022 program: the program rejects it
  const rent = await getTokenStateRent(rpcOf(svm));
  send(svm, SENDER, await getCreateVaultTokenAccountInstruction({ programId: PROGRAM, payer: SENDER, sender: SENDER, nonce: 11, mint: MINT }));
  const ok = await getTokenCreateInstruction({ ...p, rentLamports: rent });
  const accounts = [...ok.accounts!]; accounts[7] = { address: TOKEN_2022_PROGRAM_ADDRESS, role: accounts[7].role };
  const r = send(svm, SENDER, { ...ok, accounts });
  assert.equal(r.ok, false);
  assert.match(r.err, /IncorrectProgramId/);
});

test("recipient == sender is rejected by the client and on chain", async () => {
  const svm = await env();
  const rent = await getTokenStateRent(rpcOf(svm));
  const p = { programId: PROGRAM, sender: SENDER, recipient: SENDER, mint: MINT, senderTokenAccount: senderTa, nonce: 12, amount: AMOUNT, delaySeconds: 60n, rentLamports: rent };
  await assert.rejects(getTokenCreateInstruction(p), /recipient must differ/);
  send(svm, SENDER, await getCreateVaultTokenAccountInstruction({ programId: PROGRAM, payer: SENDER, sender: SENDER, nonce: 12, mint: MINT }));
  const ok = await getTokenCreateInstruction({ ...p, recipient: RECIPIENT });
  const accounts = [...ok.accounts!]; accounts[2] = { address: SENDER, role: accounts[2].role };
  const r = send(svm, SENDER, { ...ok, accounts });
  assert.equal(r.ok, false);
  assert.match(r.err, /InvalidAccountData/, "same key twice is a duplicate slot");
  assert.equal(tbal(svm, senderTa), START);
});

test("too few accounts is rejected for create (7), cancel (5), release (5) and reclaim (5)", async () => {
  const svm = await env();
  const rent = await getTokenStateRent(rpcOf(svm));
  send(svm, SENDER, await getCreateVaultTokenAccountInstruction({ programId: PROGRAM, payer: SENDER, sender: SENDER, nonce: 13, mint: MINT }));
  const cr = await getTokenCreateInstruction({ programId: PROGRAM, sender: SENDER, recipient: RECIPIENT, mint: MINT, senderTokenAccount: senderTa, nonce: 13, amount: AMOUNT, delaySeconds: 60n, rentLamports: rent });
  const short = (ix: Instruction) => ({ ...ix, accounts: ix.accounts!.slice(0, -1) });
  assert.match(send(svm, SENDER, short(cr)).err, /NotEnoughAccountKeys/);
  assert.ok(send(svm, SENDER, cr).ok);
  const base = { programId: PROGRAM, sender: SENDER, state: cr.state, mint: MINT, vaultTokenAccount: cr.vaultTokenAccount, senderTokenAccount: senderTa };
  assert.match(send(svm, SENDER, short(getTokenCancelInstruction(base))).err, /NotEnoughAccountKeys/);
  assert.match(send(svm, SENDER, short(getTokenReclaimInstruction(base))).err, /NotEnoughAccountKeys/);
  warp(svm, 60n);
  const rel = getTokenReleaseInstruction({ programId: PROGRAM, state: cr.state, mint: MINT, vaultTokenAccount: cr.vaultTokenAccount, recipientTokenAccount: recipientTa, sender: SENDER });
  assert.match(send(svm, STRANGER, short(rel)).err, /NotEnoughAccountKeys/);
  assert.ok(send(svm, STRANGER, rel).ok, "the full release still works afterwards");
});

test("rent: create refuses 0 and anything below the rent-exempt minimum of the state account", async () => {
  const svm = await env();
  const min = await getTokenStateRent(rpcOf(svm));
  const p = { programId: PROGRAM, sender: SENDER, recipient: RECIPIENT, mint: MINT, senderTokenAccount: senderTa, nonce: 21, amount: AMOUNT, delaySeconds: 60n };
  // the builder alone has no RPC: it refuses 0, and a smaller value when the caller passes the minimum
  await assert.rejects(getTokenCreateInstruction({ ...p, rentLamports: 0n }), /rentLamports is 0.*getTokenStateRent/);
  await assert.rejects(getTokenCreateInstruction({ ...p, rentLamports: min - 1n, rentExemptMinimum: min }), new RegExp(`rentLamports ${min - 1n} is below the rent-exempt minimum ${min}`));
  assert.ok(await getTokenCreateInstruction({ ...p, rentLamports: min, rentExemptMinimum: min }));
  // prepareTokenCreate reads the minimum from the cluster
  assert.ok(send(svm, SENDER, await getCreateVaultTokenAccountInstruction({ programId: PROGRAM, payer: SENDER, sender: SENDER, nonce: 21, mint: MINT })).ok);
  await assert.rejects(prepareTokenCreate(rpcOf(svm), { ...p, rentLamports: 0n }), /rentLamports is 0/);
  await assert.rejects(prepareTokenCreate(rpcOf(svm), { ...p, rentLamports: 1n }), /below the rent-exempt minimum/);
  await assert.rejects(prepareTokenCreate(rpcOf(svm), { ...p, rentLamports: min - 1n }), /below the rent-exempt minimum/);
  const ix = await prepareTokenCreate(rpcOf(svm), { ...p, rentLamports: min });
  assert.ok(send(svm, SENDER, ix).ok, "create with the minimum is accepted on chain");
  assert.equal(tbal(svm, ix.vaultTokenAccount), AMOUNT);
  assert.equal(lam(svm, ix.state), min);
});
