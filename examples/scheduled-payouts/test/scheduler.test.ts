// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
/**
 * Scheduled payouts tests. Local only, same setup as examples/demo-agent/test:
 *  - the real protected_transfer_token.so in LiteSVM next to LiteSVM's bundled SPL Token and ATA programs,
 *    signature verification off, fixed test addresses (repeated bytes, nobody holds a key);
 *  - recipient check answers come from a mocked fetch in the documented shape (no HTTP);
 *  - the agent's history for the lookalike check is empty and replayed offline (no RPC).
 */
import assert from "node:assert/strict";
import { existsSync, mkdtempSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import {
  appendTransactionMessageInstructions, compileTransaction, createTransactionMessage, getAddressDecoder, getAddressEncoder,
  lamports, pipe, setTransactionMessageFeePayer, setTransactionMessageLifetimeUsingBlockhash,
  type Address, type Instruction, type TransactionSigner,
} from "@solana/kit";
import { Clock, FailedTransactionMetadata, LiteSVM } from "litesvm";
import { replayReader } from "../../../client/src/lookalike/fixtures.ts";
import { SYSTEM_PROGRAM_ADDRESS } from "../../../client/src/sol/index.ts";
import { mintLister } from "../../../client/test/fixtures/mint-list.ts";
import { TOKEN_PROGRAM_ADDRESS, findAssociatedTokenAddress, getTokenReleaseInstruction, decodeTokenVault } from "../../../client/src/token/index.ts";
import { CHECK_PRICING_NOTE, DemoAgent, memoryVaultStore, type CheckPricing } from "../../demo-agent/src/agent.ts";
import type { Chain } from "../../demo-agent/src/chain.ts";
import { DecisionLog } from "../../demo-agent/src/log.ts";
import { makeLookalikeChecker } from "../../demo-agent/src/lookalike.ts";
import { HttpNoventiaClient } from "../../demo-agent/src/noventia.ts";
import { preflight, UsageError } from "../src/cli.ts";
import { ScheduledPayouts, actionLog, agentState, dueOccurrences, fileLedger, fold, memoryLedger, validatePlan, type Ledger, type Plan } from "../src/scheduler.ts";

globalThis.fetch = (async () => { throw new Error("real network access attempted in a test"); }) as typeof fetch;

const SO = new URL("../../../program/build/protected_transfer_token.so", import.meta.url);
const testAddr = (b: number) => getAddressDecoder().decode(new Uint8Array(32).fill(b));
const IDS = JSON.parse(readFileSync(new URL("../../../config/devnet-program-ids.json", import.meta.url), "utf8")) as { tokenProgram: string };
const PROGRAM = IDS.tokenProgram as Address;
const AGENT = testAddr(0x11);
const STRANGER = testAddr(0x33);
const MINT = testAddr(0x44);
const ALLOW_TO = testAddr(0x51);
const ALLOW_TO_2 = testAddr(0x55);
const REVIEW_TO = testAddr(0x52);
const BLOCK_TO = testAddr(0x53);
const DOWN_TO = testAddr(0x54);
const DECIMALS = 6;
const UNIT = 1_000_000n;
const START = 100n * UNIT;
const SOL = 1_000_000_000n;
const T0 = 1_800_000_000n;
const WINDOW = 300; // cancel window of a vault payout, seconds
const KEY = "nv_test_key_DO_NOT_LOG_scheduled";
const PRICE_DECIMALS = 9; // differs from the paid mint on purpose: the amount for the check is converted

const enc = getAddressEncoder();
function setAcc(svm: LiteSVM, address: Address, owner: Address, data: Uint8Array) {
  svm.setAccount({ address, lamports: lamports(BigInt(svm.minimumBalanceForRentExemption(BigInt(data.length)))), data, programAddress: owner, executable: false, space: BigInt(data.length) });
}
/** Test set-up: puts a mint on the token vault program's list (client/test/fixtures/mint-list.ts). */
const listMint = await mintLister(PROGRAM);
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
let txn = 0;
function rawSend(svm: LiteSVM, payer: Address, ixs: Instruction[]): string {
  const msg = pipe(
    createTransactionMessage({ version: 0 }),
    (m) => setTransactionMessageFeePayer(payer, m),
    (m) => setTransactionMessageLifetimeUsingBlockhash({ blockhash: svm.latestBlockhash(), lastValidBlockHeight: 0n }, m),
    (m) => appendTransactionMessageInstructions(ixs, m),
  );
  const res = svm.sendTransaction(compileTransaction(msg));
  svm.expireBlockhash();
  if (res instanceof FailedTransactionMetadata) throw new Error(`${res.meta().logs().slice(-1).join("")} [${String(res.err())}]`);
  return `litesvm-test-tx-${++txn}`;
}
function svmChain(svm: LiteSVM, o: { failSends?: () => boolean } = {}): Chain {
  return {
    rpc: {
      getMinimumBalanceForRentExemption: (n: bigint) => ({ send: async () => svm.minimumBalanceForRentExemption(n) }),
      getAccountInfo: (a: Address) => ({
        send: async () => {
          const acc = svm.getAccount(a);
          return { value: acc.exists ? { data: [Buffer.from(acc.data).toString("base64"), "base64"] as [string, string], owner: acc.programAddress as string } : null };
        },
      }),
    },
    nowUnix: async () => svm.getClock().unixTimestamp,
    send: async (payer: Address | TransactionSigner, ixs: Instruction[]) => {
      if (o.failSends?.()) throw new Error("test: the RPC refused the transaction");
      return rawSend(svm, typeof payer === "string" ? payer : payer.address, ixs);
    },
  };
}
const tbal = (svm: LiteSVM, a: Address) => {
  const acc = svm.getAccount(a);
  if (!acc.exists) return null;
  return new DataView(acc.data.buffer, acc.data.byteOffset).getBigUint64(64, true);
};
const ata = (owner: Address) => findAssociatedTokenAddress({ owner, mint: MINT });

async function env() {
  if (!existsSync(SO)) throw new Error("program/build/protected_transfer_token.so missing: run scripts/build-program.sh first");
  const svm = new LiteSVM().withSigverify(false);
  svm.addProgram(PROGRAM, readFileSync(SO));
  const c = svm.getClock();
  svm.setClock(new Clock(c.slot, c.epochStartTimestamp, c.epoch, c.leaderScheduleEpoch, T0));
  for (const a of [AGENT, STRANGER]) fund(svm, a, 10n * SOL);
  mkMint(svm, MINT);
  mkTokenAccount(svm, await ata(AGENT), MINT, AGENT, START);
  return svm;
}

// Recipient check answers in the documented shape; which one is chosen by the `to` address.
const reason = (code: string, decision: string) => ({ code, decision, text: `test reason ${code}`, params: {}, factIds: [], proofs: [] });
const VERDICTS: Record<string, unknown> = {
  allow: { verdict: { decision: "allow", complete: true, reasons: [reason("earlier_transfer", "allow")] } },
  review: { verdict: { decision: "review", complete: true, reasons: [reason("first_transfer", "review")] } },
  block: { verdict: { decision: "block", complete: true, reasons: [reason("not_a_wallet", "block")] } },
};
interface Seen { to: string; mint: string; amount: string; traffic: string | null }
type Route = "allow" | "review" | "block" | "503" | "by_usd";
/** Stand-in for the mainnet USDC mint in the pricing test: any address that is not the paid test mint. */
const PRICE_MINT = testAddr(0x77);
function mockFetch(routes: Record<string, Route>, seen: Seen[]): typeof fetch {
  return (async (_input: string | URL | Request, init?: RequestInit) => {
    const body = JSON.parse(String(init?.body)) as Record<string, string>;
    seen.push({ to: body.to, mint: body.mint, amount: body.amount, traffic: new Headers(init?.headers).get("x-test-traffic") });
    let route = routes[body.to] ?? "allow";
    // "by_usd" answers the way a check that values the amount would: a mint it cannot value or 1,000 units and more -> review
    if (route === "by_usd") route = body.mint !== PRICE_MINT || BigInt(body.amount) >= 1000n * 10n ** BigInt(body.mint === PRICE_MINT ? PRICE_DECIMALS : 6) ? "review" : "allow";
    if (route === "503") return new Response(JSON.stringify({ error: { code: "source_unavailable", message: "test: upstream failed" } }), { status: 503, headers: { "content-type": "application/json" } });
    return new Response(JSON.stringify(VERDICTS[route]), { status: 200, headers: { "content-type": "application/json" } });
  }) as typeof fetch;
}
const ROUTES = { [REVIEW_TO]: "review", [BLOCK_TO]: "block", [DOWN_TO]: "503" } as const;
const emptyHistory = makeLookalikeChecker({ reader: replayReader({ source: "empty test history of AGENT (no RPC)", recordedAt: "test", signatures: { [`${AGENT}|200|`]: [] }, transactions: {} }) });

function setup(svm: LiteSVM, plan: Plan, o: { ledger?: Ledger; dryRun?: boolean; routes?: Record<string, Route>; failSends?: () => boolean; checkPricing?: CheckPricing } = {}) {
  const seen: Seen[] = [];
  const lines: string[] = [];
  const log = new DecisionLog({ json: (l) => void lines.push(l), text: (l) => void lines.push(l) }, [KEY]);
  const noventia = new HttpNoventiaClient({ apiKey: KEY, baseUrl: "https://noventia.invalid/v1/public", timeoutMs: 2000, fetchImpl: mockFetch(o.routes ?? ROUTES, seen), headers: { "x-test-traffic": "own" } });
  let nonce = 7 + txn * 1000;
  const agent = new DemoAgent({
    chain: svmChain(svm, { failSends: o.failSends }), payer: AGENT, programId: PROGRAM, mint: MINT, noventia, log, lookalike: emptyHistory,
    reviewTimerSeconds: WINDOW, vaults: memoryVaultStore(), dryRun: o.dryRun, nextNonce: () => nonce++, checkPricing: o.checkPricing,
  });
  const ledger = o.ledger ?? memoryLedger();
  return { sched: new ScheduledPayouts({ agent, plan, ledger }), agent, ledger, seen, lines };
}
const LIMIT = { perPayout: "10", perPeriod: "20", periodSeconds: 3600 };
const t0 = Number(T0);
const outcomes = (r: { items: { key: string; outcome: string }[] }) => Object.fromEntries(r.items.map((i) => [i.key, i.outcome]));

test("allow: a due payout is paid directly once; a second tick pays nothing; the repeat pays at its own time", async () => {
  const svm = await env();
  const { sched, seen } = setup(svm, { limit: LIMIT, payouts: [{ id: "salary", recipient: ALLOW_TO, amount: "2.5", firstAt: t0 - 10, everySeconds: 600, times: 3 }, { id: "later", recipient: ALLOW_TO_2, amount: "1", firstAt: t0 + 5000 }] });
  const r1 = await sched.tick();
  assert.deepEqual(outcomes(r1), { "salary#0": "paid" });
  assert.equal(tbal(svm, await ata(ALLOW_TO)), 2_500_000n);
  assert.equal(r1.spentInWindow, "2.5");
  assert.deepEqual(seen.map((s) => [s.to, s.amount, s.traffic]), [[ALLOW_TO, "2500000", "own"]]);
  const r2 = await sched.tick();
  assert.deepEqual(r2.items, []);
  assert.equal(tbal(svm, await ata(ALLOW_TO)), 2_500_000n);
  warp(svm, 600n);
  assert.deepEqual(outcomes(await sched.tick()), { "salary#1": "paid" });
  warp(svm, 5000n);
  assert.deepEqual(outcomes(await sched.tick()), { "salary#2": "paid", "later#0": "paid" });
  warp(svm, 5000n);
  assert.deepEqual((await sched.tick()).items, [], "times: 3 is the end");
  assert.equal(tbal(svm, await ata(ALLOW_TO)), 7_500_000n);
  assert.equal(tbal(svm, await ata(ALLOW_TO_2)), 1_000_000n);
  assert.equal(tbal(svm, await ata(AGENT)), START - 8_500_000n);
});

test("review: the payout goes into the vault; the owner cancels inside the window; the tokens return and the limit frees up", async () => {
  const svm = await env();
  const { sched } = setup(svm, { limit: { perPayout: "10", perPeriod: "10", periodSeconds: 3600 }, payouts: [{ id: "new-vendor", recipient: REVIEW_TO, amount: "8", firstAt: t0 }, { id: "known", recipient: ALLOW_TO, amount: "5", firstAt: t0 + 60 }] });
  const r1 = await sched.tick();
  assert.deepEqual(outcomes(r1), { "new-vendor#0": "in_vault" });
  assert.equal(tbal(svm, await ata(AGENT)), START - 8n * UNIT);
  assert.equal(tbal(svm, await ata(REVIEW_TO)), null, "nothing at the recipient while the window is open");
  const st = await sched.status();
  assert.equal(st.payouts[0].status, "in_vault");
  assert.equal(st.payouts[0].canCancel, true);
  assert.equal(st.leftInWindow, "2");
  warp(svm, 60n);
  assert.deepEqual(outcomes(await sched.tick()), { "known#0": "waiting_for_limit" }, "8 of 10 is in the vault, so 5 more waits");
  assert.equal(tbal(svm, await ata(ALLOW_TO)), null);
  await sched.cancel("new-vendor#0");
  assert.equal(tbal(svm, await ata(AGENT)), START, "all tokens are back");
  assert.equal((await sched.status()).spentInWindow, "0");
  assert.deepEqual(outcomes(await sched.tick()), { "known#0": "paid" }, "the cancelled amount no longer counts");
  warp(svm, 1000n);
  assert.deepEqual((await sched.tick()).items, [], "a cancelled payout is not sent again");
  await assert.rejects(sched.cancel("new-vendor#0"), /is cancelled/);
  assert.equal(tbal(svm, await ata(REVIEW_TO)), null);
});

test("review: after the window the next tick releases the vault to the recipient; a cancel is then refused", async () => {
  const svm = await env();
  const { sched } = setup(svm, { limit: LIMIT, payouts: [{ id: "new-vendor", recipient: REVIEW_TO, amount: "3", firstAt: t0 }] });
  assert.deepEqual(outcomes(await sched.tick()), { "new-vendor#0": "in_vault" });
  warp(svm, BigInt(WINDOW) - 1n);
  assert.deepEqual((await sched.tick()).items, [], "one second before the window ends nothing moves");
  assert.equal(tbal(svm, await ata(REVIEW_TO)), null);
  warp(svm, 1n);
  await assert.rejects(sched.cancel("new-vendor#0"), /cancel closed/);
  assert.deepEqual(outcomes(await sched.tick()), { "new-vendor#0": "released" });
  assert.equal(tbal(svm, await ata(REVIEW_TO)), 3n * UNIT);
  assert.equal((await sched.status()).payouts[0].status, "released");
  assert.deepEqual((await sched.tick()).items, []);
  assert.equal((await sched.status()).spentInWindow, "3", "a released payout still counts in its window");
});

test("a vault released by somebody else is recorded as settled elsewhere, still counts against the limit, and is not paid again", async () => {
  const svm = await env();
  const { sched, ledger } = setup(svm, { limit: LIMIT, payouts: [{ id: "p", recipient: REVIEW_TO, amount: "3", firstAt: t0 }] });
  await sched.tick();
  const e = fold(ledger.list()).get("p#0")!;
  warp(svm, BigInt(WINDOW));
  const acc = svm.getAccount(e.vaultState as Address);
  assert.equal(acc.exists, true);
  const v = decodeTokenVault(acc.exists ? acc.data : new Uint8Array())!;
  mkTokenAccount(svm, await ata(REVIEW_TO), MINT, REVIEW_TO, 0n);
  rawSend(svm, STRANGER, [getTokenReleaseInstruction({ programId: PROGRAM, state: e.vaultState as Address, mint: MINT, vaultTokenAccount: v.vaultTokenAccount, recipientTokenAccount: await ata(REVIEW_TO), sender: AGENT })]);
  assert.equal(tbal(svm, await ata(REVIEW_TO)), 3n * UNIT);
  const r = await sched.tick();
  assert.deepEqual(outcomes(r), { "p#0": "settled_elsewhere" });
  assert.equal(r.spentInWindow, "3");
  assert.equal(tbal(svm, await ata(AGENT)), START - 3n * UNIT);
  assert.deepEqual((await sched.tick()).items, []);
  assert.equal(tbal(svm, await ata(REVIEW_TO)), 3n * UNIT);
});

test("limit per payout: a larger payout is refused and nothing is sent or checked", async () => {
  const svm = await env();
  const { sched, seen } = setup(svm, { limit: LIMIT, payouts: [{ id: "big", recipient: ALLOW_TO, amount: "10.000001", firstAt: t0 }, { id: "edge", recipient: ALLOW_TO, amount: "10", firstAt: t0 }] });
  assert.deepEqual(outcomes(await sched.tick()), { "big#0": "over_payout_limit", "edge#0": "paid" });
  assert.equal(seen.length, 1, "the refused payout made no recipient check");
  assert.equal(tbal(svm, await ata(ALLOW_TO)), 10n * UNIT);
  warp(svm, 4000n);
  assert.deepEqual((await sched.tick()).items, [], "the refusal is final until the owner changes the plan");
});

test("limit per period: payouts beyond the window total wait and go out when the window has room", async () => {
  const svm = await env();
  const plan: Plan = { limit: { perPayout: "4", perPeriod: "10", periodSeconds: 3600 }, payouts: [1, 2, 3].map((n) => ({ id: `p${n}`, recipient: ALLOW_TO, amount: "4", firstAt: t0 + n })) };
  const { sched } = setup(svm, plan);
  warp(svm, 10n);
  const r = await sched.tick();
  assert.deepEqual(outcomes(r), { "p1#0": "paid", "p2#0": "paid", "p3#0": "waiting_for_limit" });
  assert.equal(r.spentInWindow, "8");
  assert.equal(tbal(svm, await ata(ALLOW_TO)), 8n * UNIT);
  warp(svm, 3599n);
  assert.deepEqual(outcomes(await sched.tick()), { "p3#0": "waiting_for_limit" }, "one second before the window moves on");
  warp(svm, 1n);
  assert.deepEqual(outcomes(await sched.tick()), { "p3#0": "paid" });
  assert.equal(tbal(svm, await ata(ALLOW_TO)), 12n * UNIT);
});

test("block: nothing is sent and the payout is not tried again; a check that cannot be read is tried 3 times, then stops", async () => {
  const svm = await env();
  const { sched, seen } = setup(svm, { limit: LIMIT, payouts: [{ id: "bad", recipient: BLOCK_TO, amount: "1", firstAt: t0 }, { id: "down", recipient: DOWN_TO, amount: "1", firstAt: t0 }] });
  assert.deepEqual(outcomes(await sched.tick()), { "bad#0": "blocked", "down#0": "check_failed" });
  assert.deepEqual(outcomes(await sched.tick()), { "down#0": "check_failed" });
  assert.deepEqual(outcomes(await sched.tick()), { "down#0": "check_failed" });
  assert.deepEqual(outcomes(await sched.tick()), { "down#0": "check_attempts_used" });
  assert.equal(seen.filter((s) => s.to === DOWN_TO).length, 3);
  assert.equal(seen.filter((s) => s.to === BLOCK_TO).length, 1);
  assert.equal(tbal(svm, await ata(AGENT)), START);
  assert.equal((await sched.status()).spentInWindow, "0", "a payout that was not sent does not use the limit");
  await sched.retry("down#0");
  assert.deepEqual(outcomes(await sched.tick()), { "down#0": "check_failed" }, "retry gives it a new set of attempts");
});

test("a failed send stops the payout; the owner's retry sends it", async () => {
  const svm = await env();
  let fail = true;
  const { sched } = setup(svm, { limit: LIMIT, payouts: [{ id: "p", recipient: ALLOW_TO, amount: "2", firstAt: t0 }] }, { failSends: () => fail });
  assert.deepEqual(outcomes(await sched.tick()), { "p#0": "failed" });
  fail = false;
  assert.deepEqual((await sched.tick()).items, [], "a failed payout waits for the owner");
  assert.equal(tbal(svm, await ata(ALLOW_TO)), null);
  await sched.retry("p#0");
  assert.deepEqual(outcomes(await sched.tick()), { "p#0": "paid" });
  assert.equal(tbal(svm, await ata(ALLOW_TO)), 2n * UNIT);
  await assert.rejects(sched.retry("p#0"), /nothing to retry/);
});

test("a send whose result was not recorded is not repeated: it is reported, counts against the limit, and waits for retry", async () => {
  const svm = await env();
  const ledger = memoryLedger();
  // what a crash right after sending leaves behind: the "started" event and nothing else
  ledger.append({ key: "p#0", status: "started", at: T0.toString(), recipient: ALLOW_TO, amountRaw: (9n * UNIT).toString() });
  const { sched } = setup(svm, { limit: { perPayout: "10", perPeriod: "10", periodSeconds: 3600 }, payouts: [{ id: "p", recipient: ALLOW_TO, amount: "9", firstAt: t0 }, { id: "q", recipient: ALLOW_TO_2, amount: "2", firstAt: t0 }] }, { ledger });
  assert.deepEqual(outcomes(await sched.tick()), { "p#0": "unknown_outcome", "q#0": "waiting_for_limit" });
  assert.equal(tbal(svm, await ata(ALLOW_TO)), null);
  assert.equal((await sched.status()).payouts[0].status, "unknown_outcome");
  await sched.retry("p#0");
  assert.deepEqual(outcomes(await sched.tick()), { "p#0": "paid", "q#0": "waiting_for_limit" });
  assert.equal(tbal(svm, await ata(ALLOW_TO)), 9n * UNIT);
});

test("the file ledger survives a restart: a new scheduler on the same file pays nothing twice and can cancel", async () => {
  const svm = await env();
  const file = join(mkdtempSync(join(tmpdir(), "scheduled-payouts-")), "ledger.jsonl");
  const plan: Plan = { limit: LIMIT, payouts: [{ id: "a", recipient: ALLOW_TO, amount: "1", firstAt: t0 }, { id: "v", recipient: REVIEW_TO, amount: "2", firstAt: t0 }] };
  assert.deepEqual(outcomes(await setup(svm, plan, { ledger: fileLedger(file) }).sched.tick()), { "a#0": "paid", "v#0": "in_vault" });
  const second = setup(svm, plan, { ledger: fileLedger(file) });
  assert.deepEqual((await second.sched.tick()).items, []);
  assert.equal(tbal(svm, await ata(ALLOW_TO)), 1n * UNIT);
  await second.sched.cancel("v#0");
  assert.equal(tbal(svm, await ata(AGENT)), START - 1n * UNIT);
  assert.deepEqual(readFileSync(file, "utf8").trim().split("\n").map((l) => JSON.parse(l).status), ["started", "paid", "started", "in_vault", "cancelled"]);
});

test("dry run: the checks run, the plan is reported, nothing is sent and the ledger stays empty", async () => {
  const svm = await env();
  const { sched, ledger, seen } = setup(svm, { limit: LIMIT, payouts: [{ id: "a", recipient: ALLOW_TO, amount: "1", firstAt: t0 }, { id: "v", recipient: REVIEW_TO, amount: "2", firstAt: t0 }, { id: "b", recipient: BLOCK_TO, amount: "2", firstAt: t0 }] }, { dryRun: true });
  const r = await sched.tick();
  assert.deepEqual(r.items.map((i) => [i.key, i.outcome, i.note]), [["a#0", "planned", "allow -> direct"], ["b#0", "planned", "block -> none"], ["v#0", "planned", "review -> vault"]]);
  assert.equal(seen.length, 3);
  assert.deepEqual(ledger.list(), []);
  assert.equal(tbal(svm, await ata(AGENT)), START);
});

test("check pricing: amount priced as USDC for the check, paid in a devnet test token", async () => {
  assert.equal(CHECK_PRICING_NOTE, "amount priced as USDC for the check, paid in a devnet test token");
  const plan: Plan = { limit: { perPayout: "1200", perPeriod: "1500", periodSeconds: 3600 }, payouts: [
    { id: "small", recipient: ALLOW_TO, amount: "5", firstAt: t0 }, { id: "large", recipient: ALLOW_TO, amount: "1000", firstAt: t0 + 1 }, { id: "over", recipient: ALLOW_TO, amount: "2000", firstAt: t0 + 2 },
  ] };
  const routes = { [ALLOW_TO]: "by_usd" } as const;
  // without the option the check is asked about the test mint, which it cannot value: even the small payout is a review
  const plain = await env();
  mkTokenAccount(plain, await ata(AGENT), MINT, AGENT, 1100n * UNIT);
  const a = setup(plain, { ...plan, payouts: [plan.payouts[0]] }, { routes });
  assert.deepEqual(outcomes(await a.sched.tick()), { "small#0": "in_vault" });
  assert.equal(a.seen[0].mint, MINT);
  assert.equal(a.lines.some((l) => l.includes(CHECK_PRICING_NOTE)), false);
  // with the option the request names the pricing mint and the amount in its decimals; the payment stays in the test mint
  const svm = await env();
  mkTokenAccount(svm, await ata(AGENT), MINT, AGENT, 1100n * UNIT);
  const { sched, seen, lines } = setup(svm, plan, { routes, checkPricing: { mint: PRICE_MINT, decimals: PRICE_DECIMALS } });
  warp(svm, 5n);
  assert.deepEqual(outcomes(await sched.tick()), { "small#0": "paid", "large#0": "in_vault", "over#0": "over_payout_limit" });
  assert.deepEqual(seen.map((x) => [x.mint, x.amount]), [[PRICE_MINT, "5000000000"], [PRICE_MINT, "1000000000000"]], "the refused payout made no check");
  assert.equal(tbal(svm, await ata(ALLOW_TO)), 5n * UNIT, "paid in the test mint, with the test mint's decimals");
  assert.equal(tbal(svm, await ata(AGENT)), 1100n * UNIT - 1005n * UNIT);
  const logged = lines.filter((l) => l.startsWith("{")).map((l) => JSON.parse(l) as Record<string, any>).filter((r) => r.event === "payment");
  assert.equal(logged.length, 2);
  for (const r of logged) {
    assert.deepEqual(r.checkPricing, { note: CHECK_PRICING_NOTE, mint: PRICE_MINT, decimals: PRICE_DECIMALS, amountRaw: r.amountUi === "5" ? "5000000000" : "1000000000000" });
    assert.equal(r.mint, MINT);
  }
  assert.equal(lines.filter((l) => !l.startsWith("{") && l.includes(CHECK_PRICING_NOTE)).length, 2, "the readable lines carry the label too");
  await sched.cancel("large#0");
  assert.equal(tbal(svm, await ata(AGENT)), 1100n * UNIT - 5n * UNIT, "the cancel returned the 1,000 tokens");
});

test("pause: a paused agent sends nothing and releases nothing; a cancel still works; resume pays what came due", async () => {
  const svm = await env();
  const { sched, seen } = setup(svm, { limit: LIMIT, payouts: [
    { id: "new-vendor", recipient: REVIEW_TO, amount: "3", firstAt: t0 },
    { id: "held", recipient: REVIEW_TO, amount: "2", firstAt: t0 },
    { id: "salary", recipient: ALLOW_TO, amount: "1", firstAt: t0 + 60 },
  ] });
  assert.deepEqual(outcomes(await sched.tick()), { "new-vendor#0": "in_vault", "held#0": "in_vault" });
  await sched.pause("checking the vendor");
  await sched.pause();
  assert.equal((await sched.status()).state, "paused");
  const checksBefore = seen.length;
  warp(svm, 60n);
  const r = await sched.tick();
  assert.equal(r.state, "paused");
  assert.deepEqual(r.items, []);
  assert.equal(seen.length, checksBefore, "a paused tick asks for no check");
  assert.equal(tbal(svm, await ata(ALLOW_TO)), null);
  await sched.cancel("held#0");
  warp(svm, BigInt(WINDOW));
  assert.deepEqual((await sched.tick()).items, [], "the window has passed and the paused agent still releases nothing");
  assert.equal(tbal(svm, await ata(REVIEW_TO)), null);
  await sched.resume();
  const r2 = await sched.tick();
  assert.equal(r2.state, "active");
  assert.deepEqual(outcomes(r2), { "new-vendor#0": "released", "salary#0": "paid" });
  assert.equal(tbal(svm, await ata(REVIEW_TO)), 3n * UNIT);
  assert.equal(tbal(svm, await ata(AGENT)), START - 4n * UNIT);
  const log = await sched.actions();
  assert.deepEqual(log.filter((l) => l.actor === "owner").map((l) => [l.action, l.key, l.note]), [["pause", null, "checking the vendor"], ["cancel", "held#0", null], ["resume", null, null]], "pausing twice is one action");
});

test("revoke: open vault payouts are cancelled, the balance goes to the owner, and the agent sends nothing from then on", async () => {
  const svm = await env();
  const OWNER = testAddr(0x66);
  const { sched, ledger } = setup(svm, { limit: LIMIT, returnTo: OWNER, payouts: [
    { id: "old-review", recipient: REVIEW_TO, amount: "2", firstAt: t0 },
    { id: "new-review", recipient: REVIEW_TO, amount: "4", firstAt: t0 + 200 },
    { id: "salary", recipient: ALLOW_TO, amount: "1", firstAt: t0, everySeconds: 600 },
  ] });
  assert.deepEqual(outcomes(await sched.tick()), { "old-review#0": "in_vault", "salary#0": "paid" });
  warp(svm, 200n);
  assert.deepEqual(outcomes(await sched.tick()), { "new-review#0": "in_vault" });
  warp(svm, 150n); // old-review is past its cancel window, new-review is inside its own
  const r = await sched.revoke("agent key rotated");
  assert.deepEqual(r.cancelled, ["new-review#0"]);
  assert.deepEqual(r.leftInVault, ["old-review#0"], "past its window a vault payout cannot be cancelled; it is reported");
  assert.equal(r.swept?.amount, "97", "100 at the start, 1 paid, 2 left in the vault");
  assert.equal(tbal(svm, await ata(AGENT)), 0n);
  assert.equal(tbal(svm, await ata(OWNER)), 97n * UNIT);
  assert.equal(agentState(ledger.list()), "revoked");
  warp(svm, 600n);
  const t = await sched.tick();
  assert.equal(t.state, "revoked");
  assert.deepEqual(t.items, [], "salary#1 is due and is not paid; old-review is not released by the agent");
  assert.equal(tbal(svm, await ata(ALLOW_TO)), 1n * UNIT);
  assert.equal(tbal(svm, await ata(REVIEW_TO)), null);
  await assert.rejects(sched.resume(), /revoke is final/);
  await assert.rejects(sched.pause(), /revoke is final/);
  const again = await sched.revoke();
  assert.deepEqual([again.cancelled, again.leftInVault, again.swept], [[], ["old-review#0"], null], "a second revoke changes nothing");
  const owner = actionLog(ledger.list(), DECIMALS).filter((l) => l.actor === "owner");
  assert.deepEqual(owner.map((l) => [l.action, l.key, l.amount, l.recipient, l.note]), [
    ["revoke", null, null, null, "agent key rotated"],
    ["cancel", "new-review#0", "4", REVIEW_TO, null],
    ["sweep", null, "97", OWNER, null],
  ]);
  assert.equal((await sched.status()).payouts.length, 3, "control events are not payouts");
});

test("action log: every step of the agent and of the owner, oldest first, with amounts and signatures", async () => {
  const svm = await env();
  const { sched } = setup(svm, { limit: LIMIT, payouts: [{ id: "salary", recipient: ALLOW_TO, amount: "2.5", firstAt: t0 - 10 }, { id: "bad", recipient: BLOCK_TO, amount: "1", firstAt: t0 }] });
  await sched.tick();
  await sched.retry("bad#0");
  const log = await sched.actions();
  assert.deepEqual(log.map((l) => [l.actor, l.action, l.key]), [
    ["agent", "started", "salary#0"], ["agent", "paid", "salary#0"],
    ["agent", "started", "bad#0"], ["agent", "blocked", "bad#0"],
    ["owner", "retry", "bad#0"],
  ]);
  const paid = log[1];
  assert.equal(paid.amount, "2.5");
  assert.equal(paid.recipient, ALLOW_TO);
  assert.match(paid.signature ?? "", /^litesvm-test-tx-/);
  assert.ok(log.every((l, i) => i === 0 || BigInt(l.at) >= BigInt(log[i - 1].at)));
  assert.ok(!JSON.stringify(log).includes(KEY));
});

test("plan rules: limits, ids, intervals; due occurrences are listed oldest first", () => {
  const ok: Plan = { limit: LIMIT, payouts: [{ id: "a", recipient: ALLOW_TO, amount: "1", firstAt: 100, everySeconds: 60 }, { id: "b", recipient: ALLOW_TO, amount: "1", firstAt: 130 }] };
  assert.deepEqual(validatePlan(ok, 6), { perPayout: 10_000_000n, perPeriod: 20_000_000n });
  assert.deepEqual(dueOccurrences(ok, 99n), []);
  assert.deepEqual(dueOccurrences(ok, 220n).map((o) => o.key), ["a#0", "b#0", "a#1", "a#2"]);
  const bad = (p: Partial<Plan>, re: RegExp) => assert.throws(() => validatePlan({ ...ok, ...p } as Plan, 6), re);
  bad({ limit: { ...LIMIT, perPayout: "30" } }, /larger than/);
  bad({ limit: { ...LIMIT, periodSeconds: 10 } }, /periodSeconds/);
  bad({ limit: { ...LIMIT, perPeriod: "-1" } }, /not a positive decimal/);
  bad({ payouts: [{ id: "a b", recipient: ALLOW_TO, amount: "1", firstAt: 1 }] }, /payout id/);
  bad({ payouts: [{ id: "a", recipient: ALLOW_TO, amount: "1", firstAt: 1 }, { id: "a", recipient: ALLOW_TO, amount: "1", firstAt: 1 }] }, /used twice/);
  bad({ payouts: [{ id: "a", recipient: ALLOW_TO, amount: "1", firstAt: 1, everySeconds: 5 }] }, /everySeconds/);
  assert.throws(() => dueOccurrences({ limit: LIMIT, payouts: [{ id: "a", recipient: ALLOW_TO, amount: "1", firstAt: 1, everySeconds: 60 }] }, 10_000_000n), /more than 1000/);
});

test("CLI refuses to send without a signer module, without the API key, and with a mainnet URL, before any network call", () => {
  const dir = mkdtempSync(join(tmpdir(), "scheduled-payouts-cli-"));
  const cfg = (o: Record<string, unknown> = {}) => {
    const f = join(dir, `c${Math.random().toString(36).slice(2)}.json`);
    writeFileSync(f, JSON.stringify({ rpcUrl: "https://api.devnet.solana.com", mint: MINT, programId: PROGRAM, plan: { limit: LIMIT, payouts: [] }, ...o }));
    return f;
  };
  assert.throws(() => preflight(["tick", "--config", cfg()], { NOVENTIA_API_KEY: KEY }), UsageError);
  assert.throws(() => preflight(["tick", "--config", cfg(), "--signer-module", "./signer.ts"], {}), /NOVENTIA_API_KEY/);
  assert.throws(() => preflight(["tick", "--config", cfg({ rpcUrl: "https://api.mainnet-beta.solana.com" }), "--signer-module", "./signer.ts"], { NOVENTIA_API_KEY: KEY }), /mainnet/);
  assert.throws(() => preflight(["tick", "--config", cfg({ plan: undefined }), "--signer-module", "./signer.ts"], { NOVENTIA_API_KEY: KEY }), /plan/);
  assert.throws(() => preflight(["cancel", "--config", cfg(), "--signer-module", "./signer.ts"], {}), /payout key/);
  const p = preflight(["tick", "--config", cfg(), "--dry-run", "--from", AGENT], { NOVENTIA_API_KEY: KEY });
  assert.equal(p.sends, false);
  assert.equal(preflight(["status", "--config", cfg(), "--from", AGENT], {}).cmd, "status");
  assert.throws(() => preflight(["revoke", "--config", cfg(), "--from", AGENT], {}), /no signer/);
  assert.equal(preflight(["revoke", "--config", cfg(), "--signer-module", "./signer.ts"], {}).sends, true);
  // no key: --mock-check stands in for the recipient check on `tick`, and is refused elsewhere
  const m = preflight(["tick", "--config", cfg(), "--dry-run", "--from", AGENT, "--mock-check"], {});
  assert.deepEqual([m.mockCheck, m.mockDecision], [true, "review"]);
  assert.equal(preflight(["tick", "--config", cfg(), "--dry-run", "--from", AGENT, "--mock-check", "--mock-decision", "block"], {}).mockDecision, "block");
  assert.throws(() => preflight(["tick", "--config", cfg(), "--dry-run", "--from", AGENT], {}), /NOVENTIA_API_KEY is not set.*--mock-check/);
  assert.throws(() => preflight(["tick", "--config", cfg(), "--dry-run", "--from", AGENT, "--mock-decision", "allow"], {}), /needs --mock-check/);
  assert.throws(() => preflight(["status", "--config", cfg(), "--from", AGENT, "--mock-check"], {}), /belongs to `tick`/);
  for (const c of ["pause", "resume", "log"]) assert.equal(preflight([c, "--config", cfg(), "--from", AGENT], {}).sends, false);
});
