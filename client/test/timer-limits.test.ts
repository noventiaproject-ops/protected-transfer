// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
/**
 * SDK timer limits (default 60 s, min 30 s, max 24 h) on top of the program's own 1..86400 s.
 * Local only: the existing protected_transfer.so runs in LiteSVM with signature verification OFF and
 * fixed test addresses; no keypair is created and nothing is deployed or sent to a cluster.
 */
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { test } from "node:test";
import {
  appendTransactionMessageInstruction, compileTransaction, createTransactionMessage, getAddressDecoder, pipe,
  setTransactionMessageFeePayer, setTransactionMessageLifetimeUsingBlockhash, type Address, type Instruction, lamports,
} from "@solana/kit";
import { Clock, FailedTransactionMetadata, LiteSVM } from "litesvm";
import {
  decodeVault, getCreateInstruction, MAX_DELAY_SECONDS, resolveDelaySeconds, SDK_DEFAULT_DELAY_SECONDS, SDK_MAX_DELAY_SECONDS,
  SDK_MIN_DELAY_SECONDS, SYSTEM_PROGRAM_ADDRESS, VAULT_SIZE,
} from "../src/sol/index.ts";
import { getTokenCreateInstruction } from "../src/token/index.ts";

const SO = new URL("../../program/build/protected_transfer.so", import.meta.url);
const testAddr = (b: number) => getAddressDecoder().decode(new Uint8Array(32).fill(b));
const IDS = JSON.parse(readFileSync(new URL("../../config/devnet-program-ids.json", import.meta.url), "utf8")) as { solProgram: string; tokenProgram: string };
const PROGRAM = IDS.solProgram as Address;
const TOKEN_PROGRAM = IDS.tokenProgram as Address;
const SENDER = testAddr(0x11);
const RECIPIENT = testAddr(0x22);
const MINT = testAddr(0x44);
const SENDER_TA = testAddr(0x55);
const SOL = 1_000_000_000n;
const T0 = 1_800_000_000n;

const delayOf = (data: ArrayLike<number> & { buffer: ArrayBufferLike; byteOffset: number; byteLength: number } | undefined) => new DataView(data!.buffer, data!.byteOffset, data!.byteLength).getBigUint64(16, true);

function env() {
  if (!existsSync(SO)) throw new Error("program/build/protected_transfer.so missing");
  const svm = new LiteSVM().withSigverify(false);
  svm.addProgram(PROGRAM, readFileSync(SO));
  const c = svm.getClock();
  svm.setClock(new Clock(c.slot, c.epochStartTimestamp, c.epoch, c.leaderScheduleEpoch, T0));
  svm.setAccount({ address: SENDER, lamports: lamports(10n * SOL), data: new Uint8Array(), programAddress: SYSTEM_PROGRAM_ADDRESS, executable: false, space: 0n });
  return svm;
}
function send(svm: LiteSVM, ix: Instruction) {
  const msg = pipe(
    createTransactionMessage({ version: 0 }),
    (m) => setTransactionMessageFeePayer(SENDER, m),
    (m) => setTransactionMessageLifetimeUsingBlockhash({ blockhash: svm.latestBlockhash(), lastValidBlockHeight: 0n }, m),
    (m) => appendTransactionMessageInstruction(ix, m),
  );
  const res = svm.sendTransaction(compileTransaction(msg));
  svm.expireBlockhash();
  return res instanceof FailedTransactionMetadata ? { ok: false as const, err: String(res.err()) } : { ok: true as const };
}
function vaultAt(svm: LiteSVM, a: Address) {
  const acc = svm.getAccount(a);
  assert.ok(acc.exists, "vault exists");
  return decodeVault(acc.data);
}
const rent = (svm: LiteSVM) => BigInt(svm.minimumBalanceForRentExemption(BigInt(VAULT_SIZE)));
const base = { programId: PROGRAM, sender: SENDER, recipient: RECIPIENT, nonce: 1, amount: SOL, rentLamports: 1n };
const tokenBase = { programId: TOKEN_PROGRAM, sender: SENDER, recipient: RECIPIENT, mint: MINT, senderTokenAccount: SENDER_TA, nonce: 1, amount: 25_000_000n, rentLamports: 1n };

test("SDK timer constants: default 60 s, min 30 s, max 24 h (= program maximum)", () => {
  assert.equal(SDK_DEFAULT_DELAY_SECONDS, 60n);
  assert.equal(SDK_MIN_DELAY_SECONDS, 30n);
  assert.equal(SDK_MAX_DELAY_SECONDS, 86_400n);
  assert.equal(SDK_MAX_DELAY_SECONDS, MAX_DELAY_SECONDS);
  const lean = readFileSync(new URL("../../program/ProtectedTransfer/Program.lean", import.meta.url), "utf8");
  assert.match(lean, /abbrev maxDelay\s*: UInt64 := 86400/, "program maximum unchanged");
});

test("resolveDelaySeconds: default, boundaries, and rejects", () => {
  assert.equal(resolveDelaySeconds(), 60n);
  assert.equal(resolveDelaySeconds(30n), 30n);
  assert.equal(resolveDelaySeconds(60n), 60n);
  assert.equal(resolveDelaySeconds(86_400n), 86_400n);
  for (const bad of [0n, 1n, 29n, 86_401n, 2n ** 63n, 2n ** 64n - 1n]) assert.throws(() => resolveDelaySeconds(bad), RangeError, `${bad}`);
  assert.throws(() => resolveDelaySeconds(-600n), /u64/);
  assert.throws(() => resolveDelaySeconds(2n ** 64n), /u64/);
  assert.throws(() => resolveDelaySeconds(600 as unknown as bigint), /u64/);
});

test("SOL builder: omitted delay encodes 60; 29 and 86401 rejected; 30, 60 and 86400 encoded as given", async () => {
  assert.equal(delayOf((await getCreateInstruction(base)).data), 60n);
  assert.equal(delayOf((await getCreateInstruction({ ...base, delaySeconds: 30n })).data), 30n);
  assert.equal(delayOf((await getCreateInstruction({ ...base, delaySeconds: 60n })).data), 60n);
  assert.equal(delayOf((await getCreateInstruction({ ...base, delaySeconds: 86_400n })).data), 86_400n);
  await assert.rejects(getCreateInstruction({ ...base, delaySeconds: 29n }), /delaySeconds must be 30\.\.86400/);
  await assert.rejects(getCreateInstruction({ ...base, delaySeconds: 1n }), /delaySeconds/);
  await assert.rejects(getCreateInstruction({ ...base, delaySeconds: 86_401n }), /delaySeconds/);
});

test("token builder: same SDK limits and the same default", async () => {
  assert.equal(delayOf((await getTokenCreateInstruction(tokenBase)).data), 60n);
  assert.equal(delayOf((await getTokenCreateInstruction({ ...tokenBase, delaySeconds: 30n })).data), 30n);
  assert.equal(delayOf((await getTokenCreateInstruction({ ...tokenBase, delaySeconds: 60n })).data), 60n);
  assert.equal(delayOf((await getTokenCreateInstruction({ ...tokenBase, delaySeconds: 86_400n })).data), 86_400n);
  await assert.rejects(getTokenCreateInstruction({ ...tokenBase, delaySeconds: 29n }), /delaySeconds/);
  await assert.rejects(getTokenCreateInstruction({ ...tokenBase, delaySeconds: 86_401n }), /delaySeconds/);
});

test("on chain (LiteSVM, existing .so): SDK default gives releaseAt = cluster time + 60", async () => {
  const svm = env();
  const ix = await getCreateInstruction({ ...base, amount: 2n * SOL, rentLamports: rent(svm) });
  const r = send(svm, ix);
  assert.ok(r.ok, !r.ok ? r.err : "");
  const v = vaultAt(svm, ix.vault);
  assert.equal(v?.releaseAt, T0 + 60n);
});

test("direct caller bypassing the SDK: the program still accepts a 1 s timer and still rejects 86401 s", async () => {
  const svm = env();
  for (const [nonce, delay, ok] of [[2, 1n, true], [3, 86_401n, false]] as const) {
    const ix = await getCreateInstruction({ ...base, nonce, amount: 2n * SOL, rentLamports: rent(svm), delaySeconds: 600n });
    const data = new Uint8Array(ix.data!);
    new DataView(data.buffer).setBigUint64(16, delay, true); // hand-edited, as a non-SDK caller could
    const r = send(svm, { ...ix, data });
    assert.equal(r.ok, ok, `delay ${delay}: ${!r.ok ? r.err : "ok"}`);
    if (ok) assert.equal(vaultAt(svm, ix.vault)?.releaseAt, T0 + 1n);
  }
});
