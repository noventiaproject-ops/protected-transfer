// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
/**
 * Demo agent tests. Local only:
 *  - the real protected_transfer_token.so in LiteSVM next to LiteSVM's bundled SPL Token and ATA programs,
 *    signature verification OFF, fixed test addresses (repeated bytes, nobody holds a key), no keypair created;
 *    the program itself is loaded at its declared devnet id (config/devnet-program-ids.json), no key for it used;
 *  - Noventia answers come from a mocked fetch (no HTTP). Their shape follows https://noventia.xyz/developers;
 *    the reason codes are documented ones, every signature / slot inside them is test data;
 *  - the agent's payment history for the lookalike check is a small hand-built fixture replayed offline (no RPC).
 */
import assert from "node:assert/strict";
import { existsSync, mkdtempSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import { inspect } from "node:util";
import {
  appendTransactionMessageInstructions, compileTransaction, createTransactionMessage, getAddressDecoder, getAddressEncoder,
  isAddress, lamports, pipe, setTransactionMessageFeePayer, setTransactionMessageLifetimeUsingBlockhash,
  type Address, type Instruction, type TransactionSigner,
} from "@solana/kit";
import { Clock, FailedTransactionMetadata, LiteSVM } from "litesvm";
import { replayReader, type Fixture } from "../../../client/src/lookalike/fixtures.ts";
import type { ParsedTx } from "../../../client/src/lookalike/rpc.ts";
import { SYSTEM_PROGRAM_ADDRESS } from "../../../client/src/sol/index.ts";
import { mintLister } from "../../../client/test/fixtures/mint-list.ts";
import { TOKEN_2022_PROGRAM_ADDRESS, TOKEN_PROGRAM_ADDRESS, decodeTokenVault, findAssociatedTokenAddress } from "../../../client/src/token/index.ts";
import { DemoAgent, memoryVaultStore, resolveReviewTimerSeconds, type PaymentResult } from "../src/agent.ts";
import { clusterOf, DEVNET_GENESIS_HASH, isLocalRpcUrl, MAINNET_GENESIS_HASH, TESTNET_GENESIS_HASH, type Chain } from "../src/chain.ts";
import { main, preflight, UsageError } from "../src/cli.ts";
import { DecisionLog } from "../src/log.ts";
import { makeLookalikeChecker, type LookalikeChecker } from "../src/lookalike.ts";
import { HttpNoventiaClient, MOCK_CHECK_NOTE, MockNoventiaClient } from "../src/noventia.ts";
import { DEFAULT_POLICY, decide, type PolicyConfig } from "../src/policy.ts";
import { findTestMintAddress, getTestMintInstructions } from "../src/test-mint.ts";

// No real network in these tests: any use of the global fetch fails the test run.
globalThis.fetch = (async () => { throw new Error("real network access attempted in a test"); }) as typeof fetch;

const SO = new URL("../../../program/build/protected_transfer_token.so", import.meta.url);
const testAddr = (b: number) => getAddressDecoder().decode(new Uint8Array(32).fill(b));
/** Declared devnet ids (config/devnet-program-ids.json): the program rejects every instruction elsewhere. */
const IDS = JSON.parse(readFileSync(new URL("../../../config/devnet-program-ids.json", import.meta.url), "utf8")) as { solProgram: string; tokenProgram: string };
const PROGRAM = IDS.tokenProgram as Address;
const AGENT = testAddr(0x11);
const STRANGER = testAddr(0x33);
const MINT = testAddr(0x44);
const MINT22 = testAddr(0x46);
const ALLOW_TO = testAddr(0x51);
const REVIEW_TO = testAddr(0x52);
const BLOCK_TO = testAddr(0x53);
const FAIL_TO = testAddr(0x54);
const REAL = testAddr(0x61); // a payee the agent really paid before
const FAKE = lookalikeOf(REAL, 1); // same first 3 / last 3 characters as REAL; sent dust to the agent -> "high"
const FAKE2 = lookalikeOf(REAL, 2); // lookalike, no dust -> "medium"
const DECIMALS = 6;
const START = 100_000_000n; // 100 tokens
const SOL = 1_000_000_000n;
const T0 = 1_800_000_000n;
/** A distinctive fake key. It must never appear in any log line. */
const KEY = "nv_test_key_DO_NOT_LOG_7f3c9a1e5b2d";

function lookalikeOf(a: string, salt: number): Address {
  const alphabet = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
  for (let i = 0; i < alphabet.length; i++) {
    const c = alphabet[(i + salt * 7) % alphabet.length];
    const s = a.slice(0, 20) + c + c + a.slice(22);
    if (s !== a && isAddress(s)) return s as Address;
  }
  throw new Error("no lookalike");
}

// ---------- LiteSVM chain ----------
const enc = getAddressEncoder();
function setAcc(svm: LiteSVM, address: Address, owner: Address, data: Uint8Array) {
  svm.setAccount({ address, lamports: lamports(BigInt(svm.minimumBalanceForRentExemption(BigInt(data.length)))), data, programAddress: owner, executable: false, space: BigInt(data.length) });
}
/** Test set-up: puts a mint on the token vault program's list (client/test/fixtures/mint-list.ts). */
const listMint = await mintLister(PROGRAM);
function mkMint(svm: LiteSVM, mint: Address, owner: Address = TOKEN_PROGRAM_ADDRESS) {
  const d = new Uint8Array(82);
  d[0] = 1; d.set(enc.encode(testAddr(0x99)), 4);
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
let txn = 0;
function svmChain(svm: LiteSVM): Chain {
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
      const msg = pipe(
        createTransactionMessage({ version: 0 }),
        (m) => setTransactionMessageFeePayer(typeof payer === "string" ? payer : payer.address, m),
        (m) => setTransactionMessageLifetimeUsingBlockhash({ blockhash: svm.latestBlockhash(), lastValidBlockHeight: 0n }, m),
        (m) => appendTransactionMessageInstructions(ixs, m),
      );
      const res = svm.sendTransaction(compileTransaction(msg));
      svm.expireBlockhash();
      if (res instanceof FailedTransactionMetadata) throw new Error(`${res.meta().logs().slice(-1).join("")} [${String(res.err())}]`);
      return `litesvm-test-tx-${++txn}`; // sigverify is off: there is no real signature
    },
  };
}
const exists = (svm: LiteSVM, a: Address) => svm.getAccount(a).exists;
const tbal = (svm: LiteSVM, a: Address) => {
  const acc = svm.getAccount(a);
  if (!acc.exists) return null;
  return new DataView(acc.data.buffer, acc.data.byteOffset).getBigUint64(64, true);
};
const ata = (owner: Address, mint: Address = MINT) => findAssociatedTokenAddress({ owner, mint });

async function env() {
  if (!existsSync(SO)) throw new Error("program/build/protected_transfer_token.so missing: run scripts/build-program.sh first");
  const svm = new LiteSVM().withSigverify(false);
  svm.addProgram(PROGRAM, readFileSync(SO));
  const c = svm.getClock();
  svm.setClock(new Clock(c.slot, c.epochStartTimestamp, c.epoch, c.leaderScheduleEpoch, T0));
  for (const a of [AGENT, STRANGER]) fund(svm, a, 10n * SOL);
  mkMint(svm, MINT);
  mkMint(svm, MINT22, TOKEN_2022_PROGRAM_ADDRESS);
  mkTokenAccount(svm, await ata(AGENT), MINT, AGENT, START);
  return svm;
}

// ---------- mocked Noventia ----------
const reason = (code: string, decision: string, extra: Record<string, unknown> = {}) => ({
  code, decision, text: `test reason ${code}`, params: {}, factIds: [], proofs: [], ...extra,
});
// Documented example verdict (https://noventia.xyz/developers, "The verdict"), reused verbatim for review.
const REVIEW_VERDICT = {
  verdict: {
    decision: "review", complete: true,
    reasons: [
      { code: "first_transfer", decision: "review", messageCode: "verdict.recipient.first_transfer", text: "This is the first transfer from the sender to this address.", params: {}, factIds: [], proofs: [] },
      { code: "young_recipient", decision: "review", messageCode: "verdict.recipient.no_history", text: "The recipient has no transactions yet.", params: {}, factIds: [], proofs: [] },
    ],
  },
};
const ALLOW_VERDICT = { verdict: { decision: "allow", complete: true, reasons: [reason("earlier_transfer", "allow", { proofs: [{ kind: "solana-tx", slot: 123, signature: "TEST_PROOF_SIGNATURE_1" }] })] } };
const ALLOW_INCOMPLETE_VERDICT = { verdict: { ...ALLOW_VERDICT.verdict, complete: false } };
const ALLOW_NO_COMPLETE_VERDICT = { verdict: { decision: "allow", reasons: ALLOW_VERDICT.verdict.reasons } };
const BLOCK_VERDICT = { verdict: { decision: "block", complete: true, reasons: [reason("not_a_wallet", "block")] } };

type Route = "allow" | "allow_incomplete" | "allow_nocomplete" | "review" | "block" | "503" | "notjson" | "noverdict" | "baddecision" | "timeout" | "throw";
interface Seen { url: string; auth: string | null; body: Record<string, string> }
function mockFetch(routes: Record<string, Route>, seen: Seen[]): typeof fetch {
  return (async (input: string | URL | Request, init?: RequestInit) => {
    const url = String(input);
    const headers = new Headers(init?.headers);
    const body = JSON.parse(String(init?.body)) as Record<string, string>;
    seen.push({ url, auth: headers.get("authorization"), body });
    const json = (status: number, b: unknown) => new Response(JSON.stringify(b), { status, headers: { "content-type": "application/json" } });
    switch (routes[body.to] ?? "allow") {
      case "allow": return json(200, ALLOW_VERDICT);
      case "allow_incomplete": return json(200, ALLOW_INCOMPLETE_VERDICT);
      case "allow_nocomplete": return json(200, ALLOW_NO_COMPLETE_VERDICT);
      case "review": return json(200, REVIEW_VERDICT);
      case "block": return json(200, BLOCK_VERDICT);
      // A hostile/buggy server echoing the key back: it must still never reach a log.
      case "503": return json(503, { error: { code: "source_unavailable", message: `upstream failed for key ${KEY}`, messageCode: "x", params: {} } });
      case "notjson": return new Response("<html>bad gateway</html>", { status: 200 });
      case "noverdict": return json(200, { meta: { apiVersion: 1 } });
      case "baddecision": return json(200, { verdict: { decision: "maybe", complete: true, reasons: [reason("x", "maybe")] } });
      case "throw": throw new TypeError(`fetch failed (Authorization: Bearer ${KEY})`);
      case "timeout":
        return new Promise<Response>((_r, reject) => init?.signal?.addEventListener("abort", () => reject(new DOMException("aborted", "AbortError"))));
    }
  }) as typeof fetch;
}

// ---------- recorded-style lookalike history of the AGENT ----------
const sysTx = (sig: string, slot: number, from: Address, to: Address, lam: number, signer: Address): ParsedTx => ({
  slot, blockTime: Number(T0) - 1000 + slot,
  transaction: {
    signatures: [sig],
    message: {
      accountKeys: [{ pubkey: signer, signer: true, writable: true }, ...(from === signer ? [] : [{ pubkey: from, signer: false, writable: true }]), { pubkey: to, signer: false, writable: true }],
      instructions: [{ program: "system", programId: SYSTEM_PROGRAM_ADDRESS, parsed: { type: "transfer", info: { source: from, destination: to, lamports: lam } } }],
    },
  },
  meta: { err: null, innerInstructions: [], preTokenBalances: [], postTokenBalances: [] },
});
const HISTORY: Fixture = {
  source: "hand-built test history of AGENT (no RPC): AGENT paid REAL twice; FAKE sent AGENT 1 lamport of dust",
  recordedAt: "test",
  signatures: {
    [`${AGENT}|200|`]: [
      { signature: "TEST_SIG_DUST_FROM_FAKE", slot: 103, blockTime: null, err: null },
      { signature: "TEST_SIG_PAY_REAL_2", slot: 102, blockTime: null, err: null },
      { signature: "TEST_SIG_PAY_REAL_1", slot: 101, blockTime: null, err: null },
    ],
  },
  transactions: {
    TEST_SIG_PAY_REAL_1: sysTx("TEST_SIG_PAY_REAL_1", 101, AGENT, REAL, 500_000_000, AGENT),
    TEST_SIG_PAY_REAL_2: sysTx("TEST_SIG_PAY_REAL_2", 102, AGENT, REAL, 250_000_000, AGENT),
    TEST_SIG_DUST_FROM_FAKE: sysTx("TEST_SIG_DUST_FROM_FAKE", 103, FAKE, AGENT, 1, FAKE),
  },
};
const historyChecker = makeLookalikeChecker({ reader: replayReader(HISTORY) });

// ---------- harness ----------
const ALL_LOG: string[] = [];
function capture() {
  const lines: { json: string[]; text: string[] } = { json: [], text: [] };
  const log = new DecisionLog({ json: (l) => { lines.json.push(l); ALL_LOG.push(l); }, text: (l) => { lines.text.push(l); ALL_LOG.push(l); } }, [KEY]);
  return { log, lines, records: () => lines.json.map((l) => JSON.parse(l) as Record<string, any>) };
}
async function agentFor(svm: LiteSVM, routes: Record<string, Route>, o: { policy?: PolicyConfig; lookalike?: LookalikeChecker; payer?: Address; dryRun?: boolean; timeoutMs?: number; vaultFromAmount?: string } = {}) {
  const seen: Seen[] = [];
  const cap = capture();
  const noventia = new HttpNoventiaClient({ apiKey: KEY, baseUrl: "https://noventia.invalid/v1/public", timeoutMs: o.timeoutMs ?? 2000, fetchImpl: mockFetch(routes, seen) });
  let nonce = 7;
  const agent = new DemoAgent({
    chain: svmChain(svm), payer: o.payer ?? AGENT, programId: PROGRAM, mint: MINT, noventia, log: cap.log,
    lookalike: o.lookalike ?? historyChecker, policy: o.policy, reviewTimerSeconds: 300, vaults: memoryVaultStore(),
    dryRun: o.dryRun, nextNonce: () => nonce++, vaultFromAmount: o.vaultFromAmount,
  });
  return { agent, seen, cap, noventia };
}

// ================= tests =================

test("allow -> direct TransferChecked to the recipient (ATA created); Noventia request matches the documented call", async () => {
  const svm = await env();
  const { agent, seen, cap } = await agentFor(svm, { [ALLOW_TO]: "allow" });
  const r = await agent.pay(ALLOW_TO, "2.5");
  assert.equal(r.policy.action, "direct");
  assert.equal(r.status, "sent", r.error);
  assert.equal(tbal(svm, await ata(ALLOW_TO)), 2_500_000n);
  assert.equal(tbal(svm, await ata(AGENT)), START - 2_500_000n);
  // documented request: POST {base}/recipient, Bearer key, body { from, to, mint, amount (smallest units, string) }
  assert.equal(seen.length, 1);
  assert.equal(seen[0].url, "https://noventia.invalid/v1/public/recipient");
  assert.equal(seen[0].auth, `Bearer ${KEY}`);
  assert.ok(!seen[0].url.includes(KEY));
  assert.deepEqual(seen[0].body, { from: AGENT, to: ALLOW_TO, mint: MINT, amount: "2500000" });
  const [rec] = cap.records();
  assert.equal(rec.noventia.decision, "allow");
  assert.equal(rec.noventia.reasons[0].code, "earlier_transfer");
  assert.equal(rec.noventia.reasons[0].proofs[0].signature, "TEST_PROOF_SIGNATURE_1");
  assert.equal(rec.lookalike.risk, "none");
  assert.equal(rec.action, "direct");
  assert.equal(rec.signature, r.signature);
  assert.match(cap.lines.text[0], /^\[allow -> direct\/sent\] 2\.5 to /);
});

test("review -> vault: tokens in the vault, not at the recipient; release after the timer reaches the recipient", async () => {
  const svm = await env();
  const { agent, cap } = await agentFor(svm, { [REVIEW_TO]: "review" });
  const r = await agent.pay(REVIEW_TO, "10");
  assert.equal(r.policy.final, "review");
  assert.equal(r.status, "sent", r.error);
  const v = r.vault!;
  assert.equal(tbal(svm, v.vaultTokenAccount), 10_000_000n);
  assert.equal(tbal(svm, await ata(REVIEW_TO)), null, "recipient has nothing yet");
  assert.equal(tbal(svm, await ata(AGENT)), START - 10_000_000n);
  const st = decodeTokenVault(svm.getAccount(v.state).exists ? (svm.getAccount(v.state) as { data: Uint8Array }).data : new Uint8Array())!;
  assert.equal(st.recipient, REVIEW_TO);
  assert.equal(st.releaseAt, T0 + 300n, "timer = reviewTimerSeconds (300)");
  const rec = cap.records()[0];
  assert.equal(rec.vault.state, v.state);
  assert.equal(rec.noventia.reasons.map((x: any) => x.code).join(","), "first_transfer,young_recipient");

  // release before the timer: refused (client-side, from the cluster clock)
  await assert.rejects(agent.release(v.state), /release opens at/);
  warp(svm, 300n);
  // anyone may release: a different agent instance paid by STRANGER
  const { agent: other } = await agentFor(svm, {}, { payer: STRANGER });
  await other.release(v.state);
  assert.equal(tbal(svm, await ata(REVIEW_TO)), 10_000_000n);
  assert.ok(!exists(svm, v.state) && !exists(svm, v.vaultTokenAccount), "state and vault token account closed");
  const status = await agent.vaultStatus();
  assert.equal(status.vaults[0].live, false);
});

test("allow with complete=false -> vault (incomplete verdict), logged with the reason", async () => {
  const svm = await env();
  const { agent, cap } = await agentFor(svm, { [ALLOW_TO]: "allow_incomplete" });
  const r = await agent.pay(ALLOW_TO, "2");
  assert.equal(r.policy.base, "review");
  assert.equal(r.policy.final, "review");
  assert.equal(r.policy.action, "vault");
  assert.equal(r.status, "sent", r.error);
  assert.equal(tbal(svm, r.vault!.vaultTokenAccount), 2_000_000n);
  assert.equal(tbal(svm, await ata(ALLOW_TO)), null, "nothing at the recipient yet");
  const rec = cap.records()[0];
  assert.equal(rec.noventia.decision, "allow");
  assert.equal(rec.noventia.complete, false);
  assert.ok(rec.policy.why.includes("incomplete verdict: allow with complete=false -> review"), JSON.stringify(rec.policy.why));
  assert.match(cap.lines.text[0], /^\[review -> vault\/sent\] 2 to .* noventia allow \(earlier_transfer\) incomplete verdict \|/);
  if (process.env.SHOW_LOG) console.log(cap.lines.json[0] + "\n" + cap.lines.text[0]);
});

test("allow with complete missing -> vault (incomplete verdict)", async () => {
  const svm = await env();
  const { agent, cap } = await agentFor(svm, { [ALLOW_TO]: "allow_nocomplete" });
  const r = await agent.pay(ALLOW_TO, "2");
  assert.equal(r.policy.final, "review");
  assert.equal(r.policy.action, "vault");
  assert.equal(tbal(svm, r.vault!.vaultTokenAccount), 2_000_000n);
  assert.equal(tbal(svm, await ata(ALLOW_TO)), null);
  const rec = cap.records()[0];
  assert.equal(rec.noventia.complete, null);
  assert.ok(rec.policy.why.includes("incomplete verdict: allow with complete=missing -> review"));
  // block and review are not lowered or changed by completeness
  const ok = (d: "review" | "block", complete: boolean | null) => ({ ok: true as const, decision: d, complete, reasons: [], raw: {} });
  for (const c of [false, null, true]) {
    assert.equal(decide(ok("block", c), "none").final, "block");
    assert.equal(decide(ok("review", c), "none").final, "review");
  }
});

test("allow with complete=true -> direct transfer", async () => {
  const svm = await env();
  const { agent, cap } = await agentFor(svm, { [ALLOW_TO]: "allow" });
  const r = await agent.pay(ALLOW_TO, "2");
  assert.equal(r.policy.final, "allow");
  assert.equal(r.policy.action, "direct");
  assert.equal(r.vault, undefined);
  assert.equal(tbal(svm, await ata(ALLOW_TO)), 2_000_000n);
  const rec = cap.records()[0];
  assert.equal(rec.noventia.complete, true);
  assert.ok(!rec.policy.why.some((w: string) => w.startsWith("incomplete verdict")));
});

test("block -> nothing sent, no balance changes, reason logged", async () => {
  const svm = await env();
  const { agent, cap } = await agentFor(svm, { [BLOCK_TO]: "block" });
  const before = svm.getBalance(AGENT);
  const r = await agent.pay(BLOCK_TO, "3");
  assert.equal(r.policy.final, "block");
  assert.equal(r.status, "not_sent");
  assert.equal(tbal(svm, await ata(AGENT)), START);
  assert.equal(svm.getBalance(AGENT), before, "not even a fee");
  assert.equal(exists(svm, await ata(BLOCK_TO)), false);
  const rec = cap.records()[0];
  assert.equal(rec.noventia.reasons[0].code, "not_a_wallet");
  assert.equal(rec.action, "none");
  assert.equal(rec.signature, undefined);
});

test("API down / 5xx / not JSON / no verdict / unknown decision / timeout / network error -> fail safe, no payment", async () => {
  const svm = await env();
  const cases: [Route, string][] = [
    ["503", "http"], ["notjson", "malformed"], ["noverdict", "malformed"], ["baddecision", "malformed"], ["timeout", "timeout"], ["throw", "network"],
  ];
  for (const [route, failure] of cases) {
    const { agent, cap } = await agentFor(svm, { [FAIL_TO]: route }, { timeoutMs: 50 });
    const r = await agent.pay(FAIL_TO, "1");
    assert.equal(r.policy.final, "skip", route);
    assert.equal(r.status, "not_sent", route);
    const rec = cap.records()[0];
    assert.equal(rec.noventia.ok, false);
    assert.equal(rec.noventia.failure, failure, route);
    if (route === "503") {
      assert.equal(rec.noventia.status, 503);
      assert.equal(rec.noventia.code, "source_unavailable");
      assert.match(rec.noventia.message, /\[REDACTED\]/, "the echoed key was redacted");
    }
  }
  assert.equal(tbal(svm, await ata(AGENT)), START);
  assert.equal(exists(svm, await ata(FAIL_TO)), false);
});

test("onCheckFailure = review: a failed check pays only through the vault", async () => {
  const svm = await env();
  const { agent } = await agentFor(svm, { [FAIL_TO]: "503" }, { policy: { ...DEFAULT_POLICY, onCheckFailure: "review" } });
  const r = await agent.pay(FAIL_TO, "1");
  assert.equal(r.policy.final, "review");
  assert.equal(tbal(svm, r.vault!.vaultTokenAccount), 1_000_000n);
  assert.equal(tbal(svm, await ata(FAIL_TO)), null);
});

test("the owner's own rule: an allow of vaultFromAmount or more goes through the vault, a smaller one is paid directly, a block stays a block", async () => {
  const svm = await env();
  const { agent, cap } = await agentFor(svm, { [ALLOW_TO]: "allow", [BLOCK_TO]: "block" }, { vaultFromAmount: "5" });
  const small = await agent.pay(ALLOW_TO, "4.999999");
  assert.equal(small.policy.action, "direct");
  assert.equal(small.status, "sent", small.error);
  const large = await agent.pay(ALLOW_TO, "5");
  assert.equal(large.policy.base, "allow");
  assert.equal(large.policy.final, "review");
  assert.equal(large.policy.action, "vault");
  assert.equal(large.status, "sent", large.error);
  assert.equal(tbal(svm, large.vault!.vaultTokenAccount), 5_000_000n);
  assert.equal(tbal(svm, await ata(ALLOW_TO)), 4_999_999n, "only the small payment reached the recipient");
  assert.ok(cap.records()[1].policy.why.includes("own rule: 5 or more goes through the vault -> review"), JSON.stringify(cap.records()[1].policy.why));
  const blocked = await agent.pay(BLOCK_TO, "6");
  assert.equal(blocked.policy.final, "block");
  assert.equal(blocked.policy.action, "none");
});

test("lookalike escalation on the agent's own history: high allow->review, high review->block, medium allow->review, check failure allow->review", async () => {
  const svm = await env();
  const { agent, cap } = await agentFor(svm, { [FAKE]: "allow", [FAKE2]: "allow", [REAL]: "allow" });
  // FAKE imitates REAL (paid twice) and dusted the agent -> high; Noventia says allow -> review -> vault
  const a = await agent.pay(FAKE, "4");
  assert.equal(a.policy.base, "allow");
  assert.equal(a.policy.escalation, "oneStep");
  assert.equal(a.policy.final, "review");
  assert.equal(tbal(svm, a.vault!.vaultTokenAccount), 4_000_000n);
  assert.equal(tbal(svm, await ata(FAKE)), null);
  const rec = cap.records()[0];
  assert.equal(rec.lookalike.risk, "high");
  assert.deepEqual(rec.lookalike.matches[0].paymentsToIt.map((e: any) => e.signature), ["TEST_SIG_PAY_REAL_1", "TEST_SIG_PAY_REAL_2"]);
  assert.equal(rec.lookalike.matches[0].address, REAL);
  assert.equal(rec.lookalike.dustFromRecipient[0].signature, "TEST_SIG_DUST_FROM_FAKE");
  // FAKE2 imitates REAL without dust -> medium -> allow becomes review
  const b = await agent.pay(FAKE2, "1");
  assert.equal(cap.records()[1].lookalike.risk, "medium");
  assert.equal(b.policy.final, "review");
  // the real payee stays allow (direct)
  const c = await agent.pay(REAL, "1");
  assert.equal(c.policy.final, "allow");
  assert.equal(tbal(svm, await ata(REAL)), 1_000_000n);

  // Noventia review + lookalike high -> block: nothing sent
  const { agent: ag2 } = await agentFor(svm, { [FAKE]: "review" });
  const before = tbal(svm, await ata(AGENT));
  const d = await ag2.pay(FAKE, "1");
  assert.equal(d.policy.final, "block");
  assert.equal(d.status, "not_sent");
  assert.equal(tbal(svm, await ata(AGENT)), before);

  // lookalike check itself fails (e.g. RPC down) -> onFailure "toReview"
  const { agent: ag3, cap: cap3 } = await agentFor(svm, { [ALLOW_TO]: "allow" }, { lookalike: async () => { throw new Error("rpc down"); } });
  const e = await ag3.pay(ALLOW_TO, "1");
  assert.equal(e.policy.final, "review");
  assert.equal(cap3.records()[0].lookalike.error, "rpc down");

  // a scan that found nothing and stopped at its limit -> "toReview": older history was not read
  const full = { signatures: 200, transactions: 200, newest: null, oldest: null, complete: false };
  const nothing = { sender: AGENT, recipient: ALLOW_TO, rule: { prefix: 3, suffix: 3 }, scanned: full, lookalike: false, matches: [], dustFromRecipient: [], spoofedPaymentsToRecipient: [], recipientPaidBefore: [], otherLookalikeSenders: [], risk: "none" as const, reasons: [] };
  const { agent: ag4 } = await agentFor(svm, { [ALLOW_TO]: "allow" }, { lookalike: async () => nothing as any });
  const f = await ag4.pay(ALLOW_TO, "1");
  assert.equal(f.policy.base, "allow");
  assert.equal(f.policy.final, "review");
  assert.ok(f.policy.why.some((w) => w.includes("lookalike incomplete")));
  const { agent: ag5 } = await agentFor(svm, { [ALLOW_TO]: "allow" }, { lookalike: async () => ({ ...nothing, scanned: { ...full, complete: true } }) as any });
  assert.equal((await ag5.pay(ALLOW_TO, "1")).policy.final, "allow");

  // pure policy table: never lowers, "skip" stays "skip"
  const ok = (d: "allow" | "review" | "block") => ({ ok: true as const, decision: d, complete: true, reasons: [], raw: {} });
  assert.equal(decide(ok("block"), "none").final, "block");
  assert.equal(decide(ok("allow"), "high", { ...DEFAULT_POLICY, lookalike: { high: "none", medium: "none", onFailure: "none" } }).final, "allow");
  assert.equal(decide({ ok: false, failure: "http", message: "" }, "high").final, "skip");
  assert.equal(decide(ok("review"), "medium").final, "review");
});

test("cancel (sender, before the timer) and reclaim (sender, after releaseAt + 7 days); a non-sender cannot", async () => {
  const svm = await env();
  const { agent } = await agentFor(svm, { [REVIEW_TO]: "review" });
  const r1 = await agent.pay(REVIEW_TO, "5");
  const { agent: stranger } = await agentFor(svm, {}, { payer: STRANGER });
  await assert.rejects(stranger.cancel(r1.vault!.state), /only the stored sender/);
  await agent.cancel(r1.vault!.state);
  assert.equal(tbal(svm, await ata(AGENT)), START);
  assert.equal(exists(svm, r1.vault!.state), false);

  const r2 = await agent.pay(REVIEW_TO, "5");
  warp(svm, 300n);
  await assert.rejects(agent.cancel(r2.vault!.state), /cancel closed/);
  await assert.rejects(agent.reclaim(r2.vault!.state), /reclaim opens at/);
  const st = await agent.vaultStatus();
  const live = st.vaults.find((v: any) => v.state === r2.vault!.state) as any;
  assert.deepEqual([live.canCancel, live.canRelease, live.canReclaim], [false, true, false]);
  warp(svm, 7n * 86_400n);
  await agent.reclaim(r2.vault!.state);
  assert.equal(tbal(svm, await ata(AGENT)), START);
  assert.equal(tbal(svm, await ata(REVIEW_TO)), null);
});

test("dry run plans but sends nothing; Token-2022 mint and invalid input are refused", async () => {
  const svm = await env();
  const { agent } = await agentFor(svm, { [ALLOW_TO]: "allow" }, { dryRun: true });
  const r = await agent.pay(ALLOW_TO, "1");
  assert.equal(r.status, "planned");
  assert.equal(exists(svm, await ata(ALLOW_TO)), false);
  assert.equal((await agent.pay("not-an-address", "1")).status, "invalid");
  assert.equal((await agent.pay(ALLOW_TO, "1.0000001")).status, "invalid", "more decimals than the mint");
  assert.equal((await agent.pay(AGENT, "1")).status, "invalid", "paying itself");

  const cap = capture();
  const a22 = new DemoAgent({
    chain: svmChain(svm), payer: AGENT, programId: PROGRAM, mint: MINT22, log: cap.log, lookalike: historyChecker,
    noventia: { checkRecipient: async () => ({ ok: true, decision: "allow", complete: true, reasons: [], raw: {} }) },
  });
  await assert.rejects(a22.init(), /Token-2022/);
});

test("CLI refuses to run without a user-supplied signer, without NOVENTIA_API_KEY, and with a mainnet URL (before any network call)", async () => {
  const dir = mkdtempSync(join(tmpdir(), "demo-agent-"));
  const cfgPath = join(dir, "agent.config.json");
  const cfg = { rpcUrl: "https://api.devnet.solana.com", mint: MINT, programId: PROGRAM, recipients: [] };
  writeFileSync(cfgPath, JSON.stringify(cfg));
  const env0 = { NOVENTIA_API_KEY: KEY } as NodeJS.ProcessEnv;
  assert.throws(() => preflight(["pay", "--config", cfgPath], env0), (e: Error) => e instanceof UsageError && /no signer/.test(e.message));
  assert.throws(() => preflight(["release", PROGRAM, "--config", cfgPath], env0), /no signer/);
  assert.throws(() => preflight(["pay", "--config", cfgPath, "--dry-run", "--from", AGENT], {}), /NOVENTIA_API_KEY is not set/);
  writeFileSync(cfgPath, JSON.stringify({ ...cfg, rpcUrl: "https://api.mainnet-beta.solana.com" }));
  assert.throws(() => preflight(["pay", "--config", cfgPath, "--dry-run", "--from", AGENT], env0), /mainnet/);
  writeFileSync(cfgPath, JSON.stringify({ ...cfg, programId: "REPLACE_WITH_YOUR_DEPLOYED_protected_transfer_token_PROGRAM_ID" }));
  assert.throws(() => preflight(["pay", "--config", cfgPath, "--dry-run", "--from", AGENT], env0), /programId/);
  // the shipped example config names the devnet deployment and passes these checks as it is
  assert.equal(preflight(["pay", "--config", fileURLToPath(new URL("../config.example.json", import.meta.url)), "--dry-run", "--from", AGENT], env0).cfg.programId, PROGRAM);
  // main() returns the usage exit code and prints nothing secret
  const writes: string[] = [];
  const orig = process.stderr.write.bind(process.stderr);
  (process.stderr as any).write = (s: string) => (writes.push(String(s)), true);
  try {
    assert.equal(await main(["pay", "--config", cfgPath], env0), 2);
  } finally {
    (process.stderr as any).write = orig;
  }
  assert.match(writes.join(""), /no signer/);
  assert.ok(!writes.join("").includes(KEY));
});

test("mock check (no key): review -> vault, allow -> direct, block -> nothing; every log line is labelled as a mock", async () => {
  const svm = await env();
  const run = async (decision: "allow" | "review" | "block" | undefined, to: Address) => {
    const cap = capture();
    let nonce = 40;
    const agent = new DemoAgent({
      chain: svmChain(svm), payer: AGENT, programId: PROGRAM, mint: MINT, noventia: new MockNoventiaClient(decision), log: cap.log,
      lookalike: historyChecker, reviewTimerSeconds: 300, vaults: memoryVaultStore(), nextNonce: () => nonce++,
    });
    return { r: await agent.pay(to, "1"), rec: cap.records()[0], text: cap.lines.text[0] };
  };
  const review = await run(undefined, REVIEW_TO);
  assert.equal(review.r.policy.action, "vault", "the default mock decision is review");
  assert.equal(review.r.status, "sent", review.r.error);
  assert.equal(tbal(svm, review.r.vault!.vaultTokenAccount), 1_000_000n);
  const allow = await run("allow", ALLOW_TO);
  assert.equal(allow.r.policy.action, "direct");
  assert.equal(tbal(svm, await ata(ALLOW_TO)), 1_000_000n);
  const block = await run("block", BLOCK_TO);
  assert.equal(block.r.status, "not_sent");
  for (const x of [review, allow, block]) {
    assert.equal(x.rec.noventia.reasons[0].code, "mock_check");
    assert.equal(x.rec.noventia.reasons[0].text, MOCK_CHECK_NOTE);
    assert.equal(x.rec.noventia.answer.mock, true);
    assert.match(x.text, /noventia (allow|review|block) \(mock_check\)/);
  }
  assert.throws(() => new MockNoventiaClient("maybe" as never), /allow, review or block/);
  // a dry run by a wallet that holds none of the mint still makes the plan; a run that pays is refused with what to do
  const empty = (dryRun: boolean) => {
    const cap = capture();
    return { cap, agent: new DemoAgent({ chain: svmChain(svm), payer: STRANGER, programId: PROGRAM, mint: MINT, noventia: new MockNoventiaClient("review"), log: cap.log, lookalike: historyChecker, reviewTimerSeconds: 300, vaults: memoryVaultStore(), dryRun }) };
  };
  const dry = empty(true);
  const planned = await dry.agent.pay(REVIEW_TO, "1");
  assert.deepEqual([planned.status, planned.policy.action], ["planned", "vault"]);
  assert.match(dry.cap.lines.text[0]!, /^note: the agent .* holds no tokens of the mint/);
  await assert.rejects(empty(false).agent.init(), /agent token account not found: .*make-test-mint/);
  // the CLI: no key is needed with --mock-check, and the flag is refused where it has no meaning
  const dir = mkdtempSync(join(tmpdir(), "demo-agent-mock-"));
  const cfgPath = join(dir, "agent.config.json");
  writeFileSync(cfgPath, JSON.stringify({ rpcUrl: "https://api.devnet.solana.com", mint: MINT, programId: PROGRAM, recipients: [] }));
  const p = preflight(["pay", "--config", cfgPath, "--dry-run", "--from", AGENT, "--mock-check"], {});
  assert.deepEqual([p.mockCheck, p.mockDecision], [true, "review"]);
  assert.equal(preflight(["pay", "--config", cfgPath, "--dry-run", "--from", AGENT, "--mock-check", "--mock-decision", "allow"], {}).mockDecision, "allow");
  assert.throws(() => preflight(["pay", "--config", cfgPath, "--dry-run", "--from", AGENT], {}), /NOVENTIA_API_KEY is not set.*--mock-check/);
  assert.throws(() => preflight(["pay", "--config", cfgPath, "--dry-run", "--from", AGENT, "--mock-decision", "allow"], {}), /needs --mock-check/);
  assert.throws(() => preflight(["pay", "--config", cfgPath, "--dry-run", "--from", AGENT, "--mock-check", "--mock-decision", "maybe"], {}), /allow, review or block/);
  assert.throws(() => preflight(["vaults", "--config", cfgPath, "--from", AGENT, "--mock-check"], {}), /belongs to `pay`/);
});

test("a test mint of your own: created from the wallet and a seed, 6 decimals, the wallet mints, and the agent pays with it", async () => {
  const svm = await env();
  const chain = svmChain(svm);
  const mintRent = BigInt(svm.minimumBalanceForRentExemption(82n));
  const first = await getTestMintInstructions({ wallet: AGENT, amount: 5_000_000_000n, mintRent });
  assert.equal(first.mint, await findTestMintAddress(AGENT));
  assert.notEqual(first.mint, await findTestMintAddress(STRANGER), "another wallet gets another mint");
  assert.equal(first.instructions.length, 4);
  await chain.send(AGENT, first.instructions);
  const m = svm.getAccount(first.mint) as { exists: true; data: Uint8Array; programAddress: Address };
  assert.equal(m.programAddress, TOKEN_PROGRAM_ADDRESS);
  assert.equal(m.data.length, 82);
  assert.equal(m.data[44], 6, "decimals");
  assert.equal(getAddressDecoder().decode(m.data.subarray(4, 36)), AGENT, "the wallet is the mint authority");
  assert.equal(new DataView(m.data.buffer, m.data.byteOffset).getUint32(46, true), 0, "no freeze authority");
  assert.equal(tbal(svm, first.tokenAccount), 5_000_000_000n);
  // the vault takes listed mints only: here the test puts this mint on the list, as the upgrade authority would
  listMint(svm, first.mint);
  // a second run mints more into the same mint and account
  const again = await getTestMintInstructions({ wallet: AGENT, amount: 1_000_000n, mintRent, mintExists: true });
  assert.deepEqual([again.mint, again.tokenAccount, again.instructions.length], [first.mint, first.tokenAccount, 2]);
  await chain.send(AGENT, again.instructions);
  assert.equal(tbal(svm, first.tokenAccount), 5_001_000_000n);
  // somebody else cannot mint it
  const foreign = await getTestMintInstructions({ wallet: AGENT, amount: 1n, mintRent, mintExists: true });
  await assert.rejects(chain.send(STRANGER, [foreign.instructions[1]].map((ix) => ({ ...ix, accounts: [ix.accounts![0], ix.accounts![1], { ...ix.accounts![2], address: STRANGER }] }))));
  // the agent pays with it through the vault
  const cap = capture();
  const agent = new DemoAgent({ chain, payer: AGENT, programId: PROGRAM, mint: first.mint, noventia: new MockNoventiaClient("review"), log: cap.log, lookalike: historyChecker, reviewTimerSeconds: 300, vaults: memoryVaultStore(), nextNonce: () => 90 });
  const r = await agent.pay(REVIEW_TO, "1000");
  assert.equal(r.status, "sent", r.error);
  assert.equal(tbal(svm, r.vault!.vaultTokenAccount), 1_000_000_000n);
});

test("cluster check: devnet from any URL, a test validator on this machine only, mainnet and testnet refused", () => {
  const LOCAL_GENESIS = testAddr(0x77); // a test validator makes its own genesis hash
  assert.equal(clusterOf("https://api.devnet.solana.com", DEVNET_GENESIS_HASH), "devnet");
  assert.equal(clusterOf("http://127.0.0.1:8899", LOCAL_GENESIS), "local");
  assert.equal(clusterOf("http://localhost:8899", LOCAL_GENESIS), "local");
  assert.equal(clusterOf("http://[::1]:8899", LOCAL_GENESIS), "local");
  assert.throws(() => clusterOf("https://rpc.example.org", LOCAL_GENESIS), /not devnet/);
  assert.throws(() => clusterOf("http://127.0.0.1:8899", MAINNET_GENESIS_HASH), /not devnet or a local/);
  assert.throws(() => clusterOf("http://127.0.0.1:8899", TESTNET_GENESIS_HASH), /not devnet or a local/);
  assert.throws(() => clusterOf("https://rpc.example.org", MAINNET_GENESIS_HASH), /not devnet/);
  assert.equal(isLocalRpcUrl("http://127.0.0.1.example.org:8899"), false);
  assert.equal(isLocalRpcUrl("not a url"), false);
});

test("the API key never appears in any log line, error, or printed client (runs last, over everything logged above)", () => {
  assert.ok(ALL_LOG.length > 20, `expected many log lines, got ${ALL_LOG.length}`);
  for (const l of ALL_LOG) assert.ok(!l.includes(KEY), `key leaked in: ${l.slice(0, 200)}`);
  assert.ok(ALL_LOG.some((l) => l.includes("[REDACTED]")), "the echoed key was replaced, not dropped silently");
  const c = new HttpNoventiaClient({ apiKey: KEY });
  assert.ok(!inspect(c).includes(KEY));
  assert.ok(!JSON.stringify(c).includes(KEY));
  assert.ok(!String(c).includes(KEY));
});

test("resolveReviewTimerSeconds: default 60, bounds, minutes still accepted", () => {
  assert.equal(resolveReviewTimerSeconds({}), 60);
  assert.equal(resolveReviewTimerSeconds({ reviewTimerSeconds: 30 }), 30);
  assert.equal(resolveReviewTimerSeconds({ reviewTimerSeconds: 86_400 }), 86_400);
  assert.equal(resolveReviewTimerSeconds({ reviewTimerMinutes: 5 }), 300);
  assert.throws(() => resolveReviewTimerSeconds({ reviewTimerSeconds: 29 }), /30..86400/);
  assert.throws(() => resolveReviewTimerSeconds({ reviewTimerSeconds: 86_401 }), /30..86400/);
  assert.throws(() => resolveReviewTimerSeconds({ reviewTimerSeconds: 60, reviewTimerMinutes: 1 }), /only one/);
});
