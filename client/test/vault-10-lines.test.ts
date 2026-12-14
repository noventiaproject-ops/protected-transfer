// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
/**
 * Runs examples/vault-10-lines.ts as a script, in its own process, the way the README says to run it. Its RPC URL
 * points at a small JSON-RPC server in this test that answers from LiteSVM with the compiled SOL vault program
 * (signature verification off). The signer module is test/fixtures/no-key-signer.ts: no key is created or read.
 * A second test keeps the README and the script the same text.
 */
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { existsSync, readFileSync } from "node:fs";
import { createServer } from "node:http";
import type { AddressInfo } from "node:net";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import { getAddressDecoder, getBase58Decoder, getTransactionDecoder, lamports, type Address } from "@solana/kit";
import { Clock, FailedTransactionMetadata, LiteSVM } from "litesvm";
import { SYSTEM_PROGRAM_ADDRESS } from "../src/sol/index.ts";
import { DEVNET_PROGRAMS, solVault } from "../src/vault/index.ts";
import { TEST_SIGNER_ADDRESS } from "./fixtures/no-key-signer.ts";

const SOL_SO = new URL("../../program/build/protected_transfer.so", import.meta.url);
const SCRIPT = fileURLToPath(new URL("../examples/vault-10-lines.ts", import.meta.url));
const SIGNER = fileURLToPath(new URL("./fixtures/no-key-signer.ts", import.meta.url));
const RECIPIENT = getAddressDecoder().decode(new Uint8Array(32).fill(0x22));
const SOL = 1_000_000_000n, T0 = 1_800_000_000n, FEE = 5000n;

/** The JSON-RPC methods the script calls, answered from LiteSVM. */
function serve(svm: LiteSVM) {
  /** Outcome of the latest transaction per signature. The test signer gives every transaction the same fixed bytes. */
  const outcome = new Map<string, string | null>();
  const failed: string[] = [];
  const handle = (method: string, params: any[]): unknown => {
    const ctx = { slot: 1 };
    switch (method) {
      case "getMinimumBalanceForRentExemption": return Number(svm.minimumBalanceForRentExemption(BigInt(params[0])));
      case "getLatestBlockhash": return { context: ctx, value: { blockhash: svm.latestBlockhash(), lastValidBlockHeight: 1000 } };
      case "getAccountInfo": {
        const acc = svm.getAccount(params[0] as Address);
        return { context: ctx, value: acc.exists ? { data: [Buffer.from(acc.data).toString("base64"), "base64"], owner: acc.programAddress, lamports: Number(acc.lamports), executable: acc.executable, rentEpoch: 0, space: acc.data.length } : null };
      }
      case "sendTransaction": {
        const tx = getTransactionDecoder().decode(Buffer.from(params[0] as string, "base64"));
        const signature = getBase58Decoder().decode(Object.values(tx.signatures)[0] as Uint8Array);
        const res = svm.sendTransaction(tx);
        svm.expireBlockhash();
        const err = res instanceof FailedTransactionMetadata ? String(res.err()) : null;
        if (err) failed.push(err);
        outcome.set(signature, err);
        return signature;
      }
      case "getSignatureStatuses": return { context: ctx, value: (params[0] as string[]).map((sig) => (outcome.has(sig) ? { slot: 1, confirmations: null, err: outcome.get(sig) ?? null, confirmationStatus: "finalized" } : null)) };
      default: throw new Error(`the test server has no method ${method}`);
    }
  };
  const calls: string[] = [];
  const server = createServer((req, res) => {
    let body = "";
    req.on("data", (c) => (body += c));
    req.on("end", () => {
      const { id, method, params } = JSON.parse(body) as { id: unknown; method: string; params?: any[] };
      calls.push(method);
      let out: Record<string, unknown>;
      try { out = { jsonrpc: "2.0", id, result: handle(method, params ?? []) }; } catch (e) { out = { jsonrpc: "2.0", id, error: { code: -32601, message: e instanceof Error ? e.message : String(e) } }; }
      res.writeHead(200, { "content-type": "application/json" }).end(JSON.stringify(out));
    });
  });
  return { server, calls, failed };
}

function runScript(env: Record<string, string>): Promise<{ code: number | null; stdout: string; stderr: string }> {
  return new Promise((done, fail) => {
    const child = spawn(process.execPath, [SCRIPT], { env: { ...process.env, ...env }, stdio: ["ignore", "pipe", "pipe"] });
    let stdout = "", stderr = "";
    child.stdout.on("data", (c) => (stdout += c));
    child.stderr.on("data", (c) => (stderr += c));
    child.on("error", fail);
    child.on("close", (code) => done({ code, stdout, stderr }));
  });
}

test("examples/vault-10-lines.ts runs as written: create, read, cancel, and the vault is closed", async () => {
  if (!existsSync(SOL_SO)) throw new Error("program/build/protected_transfer.so missing: run scripts/build-program.sh first");
  const svm = new LiteSVM().withSigverify(false);
  svm.addProgram(DEVNET_PROGRAMS.sol, readFileSync(SOL_SO));
  const c = svm.getClock();
  svm.setClock(new Clock(c.slot, c.epochStartTimestamp, c.epoch, c.leaderScheduleEpoch, T0));
  svm.setAccount({ address: TEST_SIGNER_ADDRESS, lamports: lamports(10n * SOL), data: new Uint8Array(), programAddress: SYSTEM_PROGRAM_ADDRESS, executable: false, space: 0n });
  const { server, calls, failed } = serve(svm);
  await new Promise<void>((r) => server.listen(0, "127.0.0.1", r));
  try {
    const url = `http://127.0.0.1:${(server.address() as AddressInfo).port}`;
    const r = await runScript({ RPC_URL: url, SIGNER_MODULE: SIGNER, RECIPIENT });
    assert.equal(r.code, 0, `the script failed:\n${r.stdout}\n${r.stderr}`);
    assert.deepEqual(failed, []);
    assert.equal(calls.filter((m) => m === "sendTransaction").length, 2, "one create and one cancel were sent");
    const lines = r.stdout.trim().split("\n");
    assert.match(lines[0], /^create: \S+$/);
    assert.match(lines.join("\n"), /amount: 10000000n/);
    assert.match(lines.join("\n"), new RegExp(`releaseAt: ${T0 + 300n}n`));
    assert.match(lines.join("\n"), /stage: 'open'/);
    assert.match(lines.join("\n"), /^cancel: \S+$/m);
    assert.equal(lines.at(-1), "after cancel: null");
    // on chain: the vault is closed and the sender has everything back, less the two fees
    const { vault } = await solVault.create({ rpc: { getMinimumBalanceForRentExemption: (n: bigint) => ({ send: async () => svm.minimumBalanceForRentExemption(n) }) }, sender: TEST_SIGNER_ADDRESS, recipient: RECIPIENT, nonce: 1, amount: 10_000_000n, delaySeconds: 300n });
    assert.equal(BigInt(svm.getBalance(vault) ?? 0n), 0n, "the vault account is closed");
    assert.equal(BigInt(svm.getBalance(TEST_SIGNER_ADDRESS) ?? 0n), 10n * SOL - 2n * FEE);
    assert.equal(BigInt(svm.getBalance(RECIPIENT) ?? 0n), 0n);
  } finally {
    server.close();
  }
});

test("the README shows the script's own lines: the definitions and the 10 lines", () => {
  const norm = (s: string) => s.replace(/\r\n/g, "\n");
  const script = norm(readFileSync(SCRIPT, "utf8"));
  const readme = norm(readFileSync(new URL("../README.md", import.meta.url), "utf8"));
  const between = (from: string, to: string | null) => {
    const a = script.indexOf(from);
    assert.ok(a >= 0, `marker missing in the script: ${from}`);
    const start = script.indexOf("\n", a) + 1;
    return script.slice(start, to === null ? undefined : script.indexOf(to, start)).trimEnd();
  };
  const definitions = between("// ---- rpc, signer and sendTx are yours", "// ---- the 10 lines");
  const tenLines = between("// ---- the 10 lines", null);
  assert.ok(readme.includes(definitions), "README: the block that defines rpc, signer and sendTx differs from the script");
  assert.ok(readme.includes(tenLines), "README: the 10 lines differ from the script");
  assert.equal(tenLines.split("\n").length, 10, "the usage block is 10 lines");
});
