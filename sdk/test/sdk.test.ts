// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
/**
 * The built package (dist/) against the real compiled vault programs in LiteSVM. Signature verification is off,
 * every address is a fixed test address nobody has a key for, and no keypair is created. Build first: npm run build.
 * The programs are read from ../program/build, or from VAULT_SO and TOKEN_VAULT_SO.
 */
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import { getAddressDecoder, getAddressEncoder, getBase58Decoder, getTransactionDecoder, lamports, type Address, type SignatureBytes, type TransactionSigner } from "@solana/kit";
import { Clock, FailedTransactionMetadata, LiteSVM } from "litesvm";
import { mintLister } from "../../client/test/fixtures/mint-list.ts";
import {
  DEVNET_PROGRAMS, RecipientCheckError, SendError, VaultError, VaultStateError, cancel, checkRecipient, createVault, getVault, reclaim, release, send,
} from "../dist/index.js";

const SOL_SO = process.env.VAULT_SO ?? fileURLToPath(new URL("../../program/build/protected_transfer.so", import.meta.url));
const TOKEN_SO = process.env.TOKEN_VAULT_SO ?? fileURLToPath(new URL("../../program/build/protected_transfer_token.so", import.meta.url));
const SYSTEM = "11111111111111111111111111111111" as Address;
const TOKEN_PROGRAM = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA" as Address;
const testAddr = (b: number) => getAddressDecoder().decode(new Uint8Array(32).fill(b));
const SENDER = testAddr(0x11), RECIPIENT = testAddr(0x22), STRANGER = testAddr(0x33), MINT = testAddr(0x44), UNLISTED = testAddr(0x45);
const SOL = 1_000_000_000n, T0 = 1_800_000_000n;
const enc = getAddressEncoder();
const signerOf = (address: Address): TransactionSigner => ({ address, signTransactions: async (txs) => txs.map(() => ({ [address]: new Uint8Array(64).fill(7) as SignatureBytes })) });
const listMint = await mintLister(DEVNET_PROGRAMS.token);

function chain() {
  const svm = new LiteSVM().withSigverify(false);
  svm.addProgram(DEVNET_PROGRAMS.sol, readFileSync(SOL_SO));
  svm.addProgram(DEVNET_PROGRAMS.token, readFileSync(TOKEN_SO));
  const c = svm.getClock();
  svm.setClock(new Clock(c.slot, c.epochStartTimestamp, c.epoch, c.leaderScheduleEpoch, T0));
  const set = (address: Address, owner: Address, data: Uint8Array, l?: bigint) =>
    svm.setAccount({ address, lamports: lamports(l ?? BigInt(svm.minimumBalanceForRentExemption(BigInt(data.length)))), data, programAddress: owner, executable: false, space: BigInt(data.length) });
  for (const a of [SENDER, STRANGER]) set(a, SYSTEM, new Uint8Array(), 20n * SOL);
  const outcome = new Map<string, string | null>();
  const rpc = {
    getMinimumBalanceForRentExemption: (n: bigint) => ({ send: async () => svm.minimumBalanceForRentExemption(n) }),
    getAccountInfo: (a: Address, _c: { encoding: "base64" }) => ({
      send: async () => {
        const acc = svm.getAccount(a);
        return { value: acc.exists && (acc.lamports > 0n || acc.data.length > 0) ? { data: [Buffer.from(acc.data).toString("base64"), "base64"] as [string, string], owner: acc.programAddress as string } : null };
      },
    }),
    getSignaturesForAddress: (_a: Address, _c: { limit: number }) => ({ send: async () => [] }),
    getTransaction: (_s: never, _c: unknown) => ({ send: async () => null }),
    getLatestBlockhash: () => ({ send: async () => ({ value: { blockhash: svm.latestBlockhash(), lastValidBlockHeight: 1000n } }) }),
    sendTransaction: (wire: never, _c: { encoding: "base64" }) => ({
      send: async () => {
        const tx = getTransactionDecoder().decode(Buffer.from(wire as string, "base64"));
        // every test signature has the same bytes, so the fee payer and a counter name the transaction
        const signature = getBase58Decoder().decode(Object.values(tx.signatures)[0] as Uint8Array);
        const res = svm.sendTransaction(tx);
        svm.expireBlockhash();
        outcome.set(signature, res instanceof FailedTransactionMetadata ? String(res.err()) : null);
        return signature;
      },
    }),
    getSignatureStatuses: (sigs: never) => ({ send: async () => ({ value: (sigs as string[]).map((s) => (outcome.has(s) ? { err: outcome.get(s) ?? null, confirmationStatus: "finalized" } : null)) }) }),
  };
  const warp = (secs: bigint) => { const k = svm.getClock(); svm.setClock(new Clock(k.slot, k.epochStartTimestamp, k.epoch, k.leaderScheduleEpoch, k.unixTimestamp + secs)); };
  const balance = (a: Address) => BigInt(svm.getBalance(a) ?? 0n);
  const mkMint = (mint: Address, listed: boolean, cap?: bigint) => {
    const d = new Uint8Array(82);
    d[0] = 1; d.set(enc.encode(testAddr(0x99)), 4);
    new DataView(d.buffer).setBigUint64(36, 1_000_000_000_000n, true);
    d[44] = 6; d[45] = 1;
    set(mint, TOKEN_PROGRAM, d);
    if (listed) listMint(svm, mint, cap);
  };
  const mkTokenAccount = (at: Address, mint: Address, owner: Address, amount: bigint) => {
    const d = new Uint8Array(165);
    d.set(enc.encode(mint), 0); d.set(enc.encode(owner), 32);
    new DataView(d.buffer).setBigUint64(64, amount, true);
    d[108] = 1;
    set(at, TOKEN_PROGRAM, d);
  };
  const tokens = (at: Address) => { const acc = svm.getAccount(at); return acc.exists && acc.data.length === 165 ? new DataView(acc.data.buffer, acc.data.byteOffset).getBigUint64(64, true) : null; };
  return { svm, rpc, warp, balance, set, mkMint, mkTokenAccount, tokens };
}

const isVaultError = (code: string) => (e: unknown) => e instanceof VaultError && e.code === code;

test("SOL: create, read, cancel returns everything to the sender", async () => {
  const c = chain();
  const signer = signerOf(SENDER);
  const before = c.balance(SENDER);
  const created = await createVault({ rpc: c.rpc, sender: signer, recipient: RECIPIENT, amount: 10_000_000n, delaySeconds: 300n });
  assert.equal(created.kind, "sol");
  await send({ rpc: c.rpc, signer, instructions: created.instructions, operation: "create" });
  const v = await getVault(c.rpc, created.vault);
  assert.ok(v && v.live);
  assert.deepEqual([v.kind, v.state, v.sender, v.recipient, v.amount, v.can.cancel, v.can.release], ["sol", "held", SENDER, RECIPIENT, 10_000_000n, true, false]);
  assert.ok(c.balance(SENDER) < before - 10_000_000n);
  await send({ rpc: c.rpc, signer, instructions: (await cancel({ rpc: c.rpc, sender: signer, vault: created.vault })).instructions, operation: "cancel" });
  assert.equal(await getVault(c.rpc, created.vault), null);
  assert.equal(c.balance(SENDER), before - 10_000n); // two fees of 5,000 lamports
  assert.equal(c.balance(RECIPIENT), 0n);
});

test("SOL: release after the release time pays the recipient, by anyone", async () => {
  const c = chain();
  const signer = signerOf(SENDER);
  const created = await createVault({ rpc: c.rpc, sender: signer, recipient: RECIPIENT, amount: 2n * SOL, delaySeconds: 60n });
  await send({ rpc: c.rpc, signer, instructions: created.instructions });
  await assert.rejects(release({ rpc: c.rpc, vault: created.vault }), isVaultError("InvalidArgument"));
  await assert.rejects(reclaim({ rpc: c.rpc, sender: signer, vault: created.vault }), isVaultError("InvalidArgument"));
  c.warp(61n);
  await assert.rejects(cancel({ rpc: c.rpc, sender: signer, vault: created.vault }), isVaultError("InvalidArgument"));
  await send({ rpc: c.rpc, signer: signerOf(STRANGER), instructions: (await release({ rpc: c.rpc, vault: created.vault })).instructions, operation: "release" });
  assert.equal(c.balance(RECIPIENT), 2n * SOL);
});

test("SOL: reclaim opens 7 days after the release time", async () => {
  const c = chain();
  const signer = signerOf(SENDER);
  const before = c.balance(SENDER);
  const created = await createVault({ rpc: c.rpc, sender: signer, recipient: RECIPIENT, amount: SOL, delaySeconds: 60n });
  await send({ rpc: c.rpc, signer, instructions: created.instructions });
  c.warp(60n + 7n * 86_400n);
  await send({ rpc: c.rpc, signer, instructions: (await reclaim({ rpc: c.rpc, sender: signer, vault: created.vault })).instructions, operation: "reclaim" });
  assert.equal(c.balance(SENDER), before - 10_000n);
});

test("typed errors before sending: ceiling, minimum, pause, mint list, sender, missing vault", async () => {
  const c = chain();
  const signer = signerOf(SENDER);
  await assert.rejects(createVault({ rpc: c.rpc, sender: signer, recipient: RECIPIENT, amount: 5n * SOL + 1n }), isVaultError("AmountAboveMaximum"));
  await assert.rejects(createVault({ rpc: c.rpc, sender: signer, recipient: RECIPIENT, amount: 999_999n }), isVaultError("AmountBelowMinimum"));
  c.mkMint(MINT, true, 500_000_000n); c.mkMint(UNLISTED, false);
  await assert.rejects(createVault({ rpc: c.rpc, sender: signer, recipient: RECIPIENT, mint: UNLISTED, amount: 1_000_000n }), isVaultError("MintNotListed"));
  await assert.rejects(createVault({ rpc: c.rpc, sender: signer, recipient: RECIPIENT, mint: MINT, amount: 500_000_001n }), isVaultError("AmountAboveMaximum"));
  await assert.rejects(cancel({ rpc: c.rpc, sender: signer, vault: testAddr(0x77) }), (e) => e instanceof VaultStateError && e.code === "VaultNotFound");
  const created = await createVault({ rpc: c.rpc, sender: signer, recipient: RECIPIENT, amount: SOL });
  await send({ rpc: c.rpc, signer, instructions: created.instructions });
  await assert.rejects(cancel({ rpc: c.rpc, sender: STRANGER, vault: created.vault }), (e) => e instanceof VaultStateError && e.code === "NotTheSender");
  // pause: the pause account of the SOL program is the fifth account of create
  const pause = created.instructions[0]!.accounts![4]!.address;
  const d = new Uint8Array(48); d.set(new TextEncoder().encode("NOVPAUS1"), 0); d[8] = 1;
  c.set(pause, DEVNET_PROGRAMS.sol, d);
  await assert.rejects(createVault({ rpc: c.rpc, sender: signer, recipient: RECIPIENT, amount: SOL }), (e) => isVaultError("CreatesPaused")(e) && /paused/.test((e as Error).message));
});

test("typed errors from the programs: ceiling, pause, mint list", async () => {
  const c = chain();
  const signer = signerOf(SENDER);
  const refusedWith = (code: string) => (e: unknown) => e instanceof SendError && e.vaultError?.code === code && e.vaultError.operation === "create";
  await assert.rejects(createVault({ rpc: c.rpc, sender: signer, recipient: RECIPIENT, amount: 5n * SOL + 1n, precheck: false }), isVaultError("AmountAboveMaximum"));
  const atCeiling = await createVault({ rpc: c.rpc, sender: signer, recipient: RECIPIENT, amount: 5n * SOL });
  await send({ rpc: c.rpc, signer, instructions: atCeiling.instructions });
  c.mkMint(MINT, true, 500_000_000n); c.mkMint(UNLISTED, false);
  for (const m of [MINT, UNLISTED]) {
    const probe = await createVault({ rpc: c.rpc, sender: SENDER, recipient: RECIPIENT, mint: m, amount: 1n, precheck: false, nonce: 9 });
    const senderTa = probe.instructions[1]!.accounts![4]!.address;
    c.mkTokenAccount(senderTa, m, SENDER, 2_000_000_000n);
  }
  const unlisted = await createVault({ rpc: c.rpc, sender: signer, recipient: RECIPIENT, mint: UNLISTED, amount: 1_000_000n, precheck: false });
  await assert.rejects(send({ rpc: c.rpc, signer, instructions: unlisted.instructions, operation: "create" }), refusedWith("MintNotListed"));
  const aboveCap = await createVault({ rpc: c.rpc, sender: signer, recipient: RECIPIENT, mint: MINT, amount: 500_000_001n, precheck: false });
  await assert.rejects(send({ rpc: c.rpc, signer, instructions: aboveCap.instructions, operation: "create" }), refusedWith("AmountAboveMaximum"));
  const pause = atCeiling.instructions[0]!.accounts![4]!.address;
  const d = new Uint8Array(48); d.set(new TextEncoder().encode("NOVPAUS1"), 0); d[8] = 1;
  c.set(pause, DEVNET_PROGRAMS.sol, d);
  const paused = await createVault({ rpc: c.rpc, sender: signer, recipient: RECIPIENT, amount: SOL, precheck: false });
  await assert.rejects(send({ rpc: c.rpc, signer, instructions: paused.instructions, operation: "create" }), refusedWith("CreatesPaused"));
  // a vault made before the pause can still be cancelled
  await send({ rpc: c.rpc, signer, instructions: (await cancel({ rpc: c.rpc, sender: signer, vault: atCeiling.vault })).instructions, operation: "cancel" });
});

test("token: create for a listed mint, read, cancel returns the tokens", async () => {
  const c = chain();
  const signer = signerOf(SENDER);
  c.mkMint(MINT, true, 500_000_000n);
  const probe = await createVault({ rpc: c.rpc, sender: SENDER, recipient: RECIPIENT, mint: MINT, amount: 1n, nonce: 1 });
  const senderTa = probe.instructions[1]!.accounts![4]!.address;
  c.mkTokenAccount(senderTa, MINT, SENDER, 100_000_000n);
  const created = await createVault({ rpc: c.rpc, sender: signer, recipient: RECIPIENT, mint: MINT, amount: 25_000_000n, delaySeconds: 300n });
  assert.equal(created.kind, "token");
  await send({ rpc: c.rpc, signer, instructions: created.instructions, operation: "create" });
  assert.equal(c.tokens(senderTa), 75_000_000n);
  const v = await getVault(c.rpc, created.vault);
  assert.ok(v && v.live);
  assert.deepEqual([v.kind, v.state, v.mint, v.amount, v.decimals], ["token", "held", MINT, 25_000_000n, 6]);
  await send({ rpc: c.rpc, signer, instructions: (await cancel({ rpc: c.rpc, sender: signer, vault: created.vault })).instructions, operation: "cancel" });
  assert.equal(c.tokens(senderTa), 100_000_000n);
  assert.equal(await getVault(c.rpc, created.vault), null);
});

test("checkRecipient: a result, a refusal with its code, no answer", async () => {
  const calls: { url: string; headers: Record<string, string>; body: string }[] = [];
  const answer = (status: number, body: unknown) => (async (url: string, init: { headers: Record<string, string>; body: string }) => { calls.push({ url, headers: init.headers, body: init.body }); return new Response(JSON.stringify(body), { status }); }) as unknown as typeof fetch;
  const ok = await checkRecipient({ to: RECIPIENT, from: SENDER, apiKey: "test-key", baseUrl: "https://core.example/", fetch: answer(200, { verdict: { decision: "review", reasons: [{ code: "first_transfer", text: "No earlier transfer from the sender to this address." }] }, account: { kind: "wallet" } }) });
  assert.deepEqual([ok.decision, ok.reasons[0]?.code, ok.accountKind], ["review", "first_transfer", "wallet"]);
  assert.equal(calls[0]?.url, "https://core.example/v1/public/recipient");
  assert.equal(calls[0]?.headers["authorization"], "Bearer test-key");
  assert.deepEqual(JSON.parse(calls[0]?.body ?? "{}"), { to: RECIPIENT, from: SENDER });
  await checkRecipient({ to: RECIPIENT, baseUrl: "https://core.example", fetch: answer(200, { verdict: { decision: "allow", reasons: [] } }) });
  assert.equal(calls[1]?.url, "https://core.example/v1/check/recipient");
  assert.equal(calls[1]?.headers["authorization"], undefined);
  await assert.rejects(checkRecipient({ to: RECIPIENT, apiKey: "bad", fetch: answer(401, { error: { code: "unauthorized", message: "This call needs a key." } }) }), (e) => e instanceof RecipientCheckError && e.status === 401 && e.code === "unauthorized");
  await assert.rejects(checkRecipient({ to: RECIPIENT, fetch: answer(429, { error: { code: "rate_limited", message: "Too many calls." } }) }), (e) => e instanceof RecipientCheckError && e.code === "rate_limited");
  await assert.rejects(checkRecipient({ to: RECIPIENT, fetch: (async () => { throw new Error("offline"); }) as unknown as typeof fetch }), (e) => e instanceof RecipientCheckError && e.status === 0 && e.code === "network");
});
