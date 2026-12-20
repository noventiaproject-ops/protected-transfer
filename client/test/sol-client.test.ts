// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
/**
 * Local-only tests: the real protected_transfer.so (built by scripts/build-program.sh) runs in LiteSVM
 * with signature verification OFF. Every address is a fixed test address made from repeated bytes;
 * nobody holds a private key for them and no keypair is created. Nothing is deployed. The program itself
 * is loaded at its declared devnet id (config/devnet-program-ids.json); no key for it is used here.
 */
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { test } from "node:test";
import {
  appendTransactionMessageInstruction, compileTransaction, createNoopSigner, createTransactionMessage,
  getAddressDecoder, pipe, setTransactionMessageFeePayer, setTransactionMessageLifetimeUsingBlockhash,
  type Address, type Instruction, lamports,
} from "@solana/kit";
import { Clock, FailedTransactionMetadata, LiteSVM } from "litesvm";
import {
  canCancel, canReclaim, canRelease, decodeVault, getReclaimInstruction, RECLAIM_DELAY_SECONDS, fetchVault, findVaultAddress, getCancelInstruction, getCreateInstruction,
  getReleaseInstruction, getVaultRent, SYSTEM_PROGRAM_ADDRESS, VAULT_SIZE, MIN_AMOUNT_LAMPORTS, MAX_AMOUNT_LAMPORTS, getMinimumAmount,
} from "../src/sol/index.ts";

const SO = new URL("../../program/build/protected_transfer.so", import.meta.url);
const testAddr = (b: number) => getAddressDecoder().decode(new Uint8Array(32).fill(b));
/** Declared devnet ids (config/devnet-program-ids.json): the program rejects every instruction elsewhere. */
const IDS = JSON.parse(readFileSync(new URL("../../config/devnet-program-ids.json", import.meta.url), "utf8")) as { solProgram: string; tokenProgram: string };
const PROGRAM = IDS.solProgram as Address;
const SENDER = testAddr(0x11);
const RECIPIENT = testAddr(0x22);
const STRANGER = testAddr(0x33);
const SOL = 1_000_000_000n;
const T0 = 1_800_000_000n;

function env(at: Address = PROGRAM) {
  if (!existsSync(SO)) throw new Error("program/build/protected_transfer.so missing: run scripts/build-program.sh first");
  const svm = new LiteSVM().withSigverify(false);
  svm.addProgram(at, readFileSync(SO));
  const c = svm.getClock();
  svm.setClock(new Clock(c.slot, c.epochStartTimestamp, c.epoch, c.leaderScheduleEpoch, T0));
  for (const a of [SENDER, RECIPIENT, STRANGER]) fund(svm, a, 10n * SOL);
  return svm;
}
function fund(svm: LiteSVM, a: Address, l: bigint) {
  svm.setAccount({ address: a, lamports: lamports(l), data: new Uint8Array(), programAddress: SYSTEM_PROGRAM_ADDRESS, executable: false, space: 0n });
}
function warp(svm: LiteSVM, secs: bigint) {
  const c = svm.getClock();
  svm.setClock(new Clock(c.slot, c.epochStartTimestamp, c.epoch, c.leaderScheduleEpoch, c.unixTimestamp + secs));
}
/** Send with zero-filled signatures (sigverify is off). */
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
  return { ok: true as const };
}
const bal = (svm: LiteSVM, a: Address) => BigInt(svm.getBalance(a) ?? 0n);
const rent = (svm: LiteSVM) => BigInt(svm.minimumBalanceForRentExemption(BigInt(VAULT_SIZE)));
const FEE = 5000n;

async function created(svm: LiteSVM, nonce = 1, amount = 2n * SOL, delaySeconds = 300n) {
  const ix = await getCreateInstruction({ programId: PROGRAM, sender: SENDER, recipient: RECIPIENT, nonce, amount, delaySeconds, rentLamports: rent(svm) });
  const r = send(svm, SENDER, ix);
  assert.ok(r.ok, `create failed: ${!r.ok && r.err}`);
  return ix.vault;
}

test("create: derives the PDA the program accepts and stores the transfer", async () => {
  const svm = env();
  const [vault, bump] = await findVaultAddress({ programId: PROGRAM, sender: SENDER, nonce: 7 });
  const ix = await getCreateInstruction({ programId: PROGRAM, sender: SENDER, recipient: RECIPIENT, nonce: 7, amount: 2n * SOL, delaySeconds: 300n, rentLamports: rent(svm) });
  assert.equal(ix.vault, vault);
  assert.equal(ix.bump, bump);
  assert.ok(send(svm, SENDER, ix).ok);
  const acc = svm.getAccount(vault);
  assert.ok(acc.exists);
  assert.equal(acc.programAddress, PROGRAM);
  assert.equal(BigInt(acc.lamports), 2n * SOL + rent(svm));
  const v = decodeVault(acc.data);
  assert.deepEqual(v, { sender: SENDER, recipient: RECIPIENT, amount: 2n * SOL, releaseAt: T0 + 300n, bump });
  assert.ok(canCancel(v!, T0) && !canRelease(v!, T0));
  assert.ok(!canCancel(v!, T0 + 300n) && canRelease(v!, T0 + 300n));
});

test("declared id: the program runs at 98nk…pR5D and rejects every instruction at any other address", async () => {
  assert.equal(PROGRAM, "98nkVrG2a1agCdsSVQxGjJDZsn5kVrjU7paHbUrkpR5D");
  const other = testAddr(0xa1);
  const svm = env(other);
  const ix = await getCreateInstruction({ programId: other, sender: SENDER, recipient: RECIPIENT, nonce: 1, amount: SOL, delaySeconds: 60n, rentLamports: rent(svm) });
  const r = send(svm, SENDER, ix);
  assert.equal(r.ok, false);
  assert.match(!r.ok ? r.err : "", /IncorrectProgramId/);
  assert.equal(bal(svm, ix.vault), 0n);
  const c = send(svm, SENDER, getCancelInstruction({ programId: other, sender: SENDER, vault: ix.vault }));
  assert.match(!c.ok ? c.err : "", /IncorrectProgramId/);
});

test("create with a vault the client did not derive (wrong nonce) is rejected on chain", async () => {
  const svm = env();
  const ix = await getCreateInstruction({ programId: PROGRAM, sender: SENDER, recipient: RECIPIENT, nonce: 1, amount: SOL, delaySeconds: 60n, rentLamports: rent(svm) });
  const [other] = await findVaultAddress({ programId: PROGRAM, sender: SENDER, nonce: 2 });
  const bad = { ...ix, accounts: [ix.accounts![0], { ...ix.accounts![1], address: other }, ix.accounts![2], ix.accounts![3]] };
  assert.equal(send(svm, SENDER, bad).ok, false);
});

test("cancel by the sender before the timer returns everything to the sender", async () => {
  const svm = env();
  const vault = await created(svm);
  const before = bal(svm, SENDER);
  assert.ok(send(svm, SENDER, getCancelInstruction({ programId: PROGRAM, sender: SENDER, vault })).ok);
  assert.equal(bal(svm, SENDER), before + 2n * SOL + rent(svm) - FEE);
  assert.equal(bal(svm, vault), 0n);
  assert.equal(send(svm, SENDER, getCancelInstruction({ programId: PROGRAM, sender: SENDER, vault })).ok, false, "second cancel fails");
});

test("cancel at or after the timer is rejected (user decision: cancel only before the timer)", async () => {
  const svm = env();
  const vault = await created(svm, 1, SOL, 300n);
  warp(svm, 300n); // now == releaseAt
  assert.equal(send(svm, SENDER, getCancelInstruction({ programId: PROGRAM, sender: SENDER, vault })).ok, false);
});

test("cancel by anyone else, or without the sender signing, is rejected", async () => {
  const svm = env();
  const vault = await created(svm);
  assert.equal(send(svm, STRANGER, getCancelInstruction({ programId: PROGRAM, sender: STRANGER, vault })).ok, false);
  const unsigned = getCancelInstruction({ programId: PROGRAM, sender: SENDER, vault });
  const noSig = { ...unsigned, accounts: [{ address: SENDER, role: 1 /* WRITABLE */ }, unsigned.accounts![1]] };
  assert.equal(send(svm, STRANGER, noSig as Instruction).ok, false);
});

test("release: rejected before the timer; after it, any fee payer releases amount to recipient and rent to sender", async () => {
  const svm = env();
  const vault = await created(svm, 3, 2n * SOL, 120n);
  const rel = getReleaseInstruction({ programId: PROGRAM, vault, recipient: RECIPIENT, sender: SENDER });
  assert.equal(send(svm, STRANGER, rel).ok, false);
  warp(svm, 120n);
  assert.equal(send(svm, STRANGER, getReleaseInstruction({ programId: PROGRAM, vault, recipient: STRANGER, sender: SENDER })).ok, false, "wrong recipient");
  assert.equal(send(svm, STRANGER, getReleaseInstruction({ programId: PROGRAM, vault, recipient: RECIPIENT, sender: STRANGER })).ok, false, "wrong sender");
  const [r0, s0] = [bal(svm, RECIPIENT), bal(svm, SENDER)];
  assert.ok(send(svm, STRANGER, rel).ok);
  assert.equal(bal(svm, RECIPIENT), r0 + 2n * SOL);
  assert.equal(bal(svm, SENDER), s0 + rent(svm));
  assert.equal(bal(svm, vault), 0n);
  assert.equal(send(svm, STRANGER, rel).ok, false, "second release fails");
});

test("client-side validation mirrors the program limits", async () => {
  const base = { programId: PROGRAM, sender: SENDER, recipient: RECIPIENT, nonce: 1, amount: SOL, delaySeconds: 60n, rentLamports: 1n };
  await assert.rejects(getCreateInstruction({ ...base, amount: 0n }), /amount/);
  await assert.rejects(getCreateInstruction({ ...base, delaySeconds: 0n }), /delay/);
  await assert.rejects(getCreateInstruction({ ...base, delaySeconds: 86_401n }), /delay/);
  await assert.rejects(getCreateInstruction({ ...base, recipient: SENDER }), /recipient/);
  await assert.rejects(getCreateInstruction({ ...base, nonce: -1 }), /nonce/);
  await assert.rejects(getCreateInstruction({ ...base, amount: 2n ** 64n - 1n, rentLamports: 2n }), /above the maximum/);
  await assert.rejects(getCreateInstruction({ ...base, amount: MAX_AMOUNT_LAMPORTS + 1n }), /above the maximum/);
  assert.equal((await getCreateInstruction({ ...base, amount: MAX_AMOUNT_LAMPORTS })).accounts!.length, 5);
  await assert.rejects(getCreateInstruction({ ...base, rentLamports: 0n }), /rentLamports is 0.*getVaultRent/);
  await assert.rejects(getCreateInstruction({ ...base, rentLamports: 999n, rentExemptMinimum: 1000n }), /rentLamports 999 is below the rent-exempt minimum 1000/);
  assert.ok(await getCreateInstruction({ ...base, rentLamports: 1000n, rentExemptMinimum: 1000n }));
});

test("no keypair needed: plain addresses work, and a caller-supplied signer is attached to the sender meta", async () => {
  const plain = await getCreateInstruction({ programId: PROGRAM, sender: SENDER, recipient: RECIPIENT, nonce: 1, amount: SOL, delaySeconds: 60n, rentLamports: 1n });
  assert.equal("signer" in plain.accounts![0], false);
  const signer = createNoopSigner(SENDER); // stands in for a wallet adapter; holds no key
  const withSigner = await getCreateInstruction({ programId: PROGRAM, sender: signer, recipient: RECIPIENT, nonce: 1, amount: SOL, delaySeconds: 60n, rentLamports: 1n });
  assert.equal((withSigner.accounts![0] as { signer?: unknown }).signer, signer);
  assert.equal(getCancelInstruction({ programId: PROGRAM, sender: signer, vault: plain.vault }).accounts![0].address, SENDER);
});

test("getVaultRent and fetchVault work against any kit-style RPC", async () => {
  const svm = env();
  const vault = await created(svm, 9);
  const rpc = {
    getMinimumBalanceForRentExemption: (n: bigint) => ({ send: async () => svm.minimumBalanceForRentExemption(n) }),
    getAccountInfo: (a: Address) => ({
      send: async () => {
        const acc = svm.getAccount(a);
        return { value: acc.exists ? { data: [Buffer.from(acc.data).toString("base64"), "base64"] as [string, string], owner: acc.programAddress } : null };
      },
    }),
  };
  assert.equal(await getVaultRent(rpc), rent(svm));
  assert.equal((await fetchVault(rpc, PROGRAM, vault))?.recipient, RECIPIENT);
  assert.equal(await fetchVault(rpc, STRANGER, vault), null, "wrong owner -> null");
  send(svm, SENDER, getCancelInstruction({ programId: PROGRAM, sender: SENDER, vault }));
  assert.equal(await fetchVault(rpc, PROGRAM, vault), null, "settled vault -> null");
});

test("reclaim: only the sender, only from releaseAt + 7 days; release by anyone still works inside the window", async () => {
  const svm = env();
  const a = await created(svm, 30, 2n * SOL, 60n);
  const b = await created(svm, 31, 2n * SOL, 60n);
  const reclaimA = getReclaimInstruction({ programId: PROGRAM, sender: SENDER, vault: a });
  warp(svm, 60n);
  assert.equal(send(svm, SENDER, reclaimA).ok, false, "reclaim at releaseAt");
  warp(svm, RECLAIM_DELAY_SECONDS - 1n);
  assert.equal(send(svm, SENDER, reclaimA).ok, false, "reclaim one second early");
  const r0 = bal(svm, RECIPIENT);
  assert.ok(send(svm, STRANGER, getReleaseInstruction({ programId: PROGRAM, vault: b, recipient: RECIPIENT, sender: SENDER })).ok);
  assert.equal(bal(svm, RECIPIENT), r0 + 2n * SOL);
  warp(svm, 1n);
  const accA = svm.getAccount(a);
  assert.ok(accA.exists);
  const v = decodeVault(accA.data)!;
  assert.ok(canReclaim(v, T0 + 60n + RECLAIM_DELAY_SECONDS) && !canReclaim(v, T0 + 60n + RECLAIM_DELAY_SECONDS - 1n));
  assert.equal(send(svm, STRANGER, getReclaimInstruction({ programId: PROGRAM, sender: STRANGER, vault: a })).ok, false, "non-sender");
  const noSig = { ...reclaimA, accounts: [{ address: SENDER, role: 1 /* WRITABLE */ }, reclaimA.accounts![1]] };
  assert.equal(send(svm, STRANGER, noSig as Instruction).ok, false, "no signature");
  const s0 = bal(svm, SENDER);
  assert.ok(send(svm, SENDER, reclaimA).ok);
  assert.equal(bal(svm, SENDER), s0 + 2n * SOL + rent(svm) - FEE);
  assert.equal(bal(svm, a), 0n);
});

test("minimum amount: the client mirrors the program constant and never allows less", async () => {
  const lean = readFileSync(new URL("../../program/ProtectedTransfer/Program.lean", import.meta.url), "utf8");
  const m = lean.match(/abbrev minAmount\s*:\s*UInt64\s*:=\s*([0-9_]+)/);
  assert.ok(m, "minAmount found in Program.lean");
  assert.equal(BigInt(m![1].replaceAll("_", "")), MIN_AMOUNT_LAMPORTS);
  const base = { programId: PROGRAM, sender: SENDER, recipient: testAddr(0x44), nonce: 40, delaySeconds: 60n, rentLamports: 1n };
  await assert.rejects(getCreateInstruction({ ...base, amount: MIN_AMOUNT_LAMPORTS - 1n }), /minimum/);
  // an override can only raise the floor, never lower it below the program's minimum
  await assert.rejects(getCreateInstruction({ ...base, amount: 1000n, minAmountLamports: 0n }), /minimum/);
  await assert.rejects(getCreateInstruction({ ...base, amount: MIN_AMOUNT_LAMPORTS, minAmountLamports: MIN_AMOUNT_LAMPORTS + 1n }), /minimum/);
  const rpc = (v: bigint) => ({ getMinimumBalanceForRentExemption: (_n: bigint) => ({ send: async () => v }) });
  assert.equal(await getMinimumAmount(rpc(650_240n)), MIN_AMOUNT_LAMPORTS);
  assert.equal(await getMinimumAmount(rpc(2_000_000n)), 2_000_000n);
});

test("minimum amount on chain: exactly the minimum releases to a brand-new recipient; less is Custom(1) even in a hand-built tx", async () => {
  const svm = env();
  const fresh = testAddr(0x55);
  const ok = await getCreateInstruction({ programId: PROGRAM, sender: SENDER, recipient: fresh, nonce: 41, amount: MIN_AMOUNT_LAMPORTS, delaySeconds: 60n, rentLamports: rent(svm) });
  // hand-built: same instruction with amount bytes [8..16] patched to 1,000 lamports, bypassing the client check
  const data = new Uint8Array(ok.data!);
  new DataView(data.buffer).setBigUint64(8, 1000n, true);
  const raw = send(svm, SENDER, { ...ok, data });
  assert.equal(raw.ok, false);
  assert.match(raw.err!, /custom program error: 0x1\b/);
  const below = new Uint8Array(ok.data!);
  new DataView(below.buffer).setBigUint64(8, MIN_AMOUNT_LAMPORTS - 1n, true);
  assert.match(send(svm, SENDER, { ...ok, data: below }).err!, /custom program error: 0x1\b/);
  assert.ok(send(svm, SENDER, ok).ok, "exactly the minimum is accepted");
  warp(svm, 60n);
  assert.ok(send(svm, STRANGER, getReleaseInstruction({ programId: PROGRAM, vault: ok.vault, recipient: fresh, sender: SENDER })).ok);
  assert.equal(bal(svm, fresh), MIN_AMOUNT_LAMPORTS);
});
