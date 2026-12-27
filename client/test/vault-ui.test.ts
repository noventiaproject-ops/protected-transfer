// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
/**
 * Tests of src/vault/ui.ts: both compiled vault programs in LiteSVM (signature verification off, fixed test
 * addresses, nothing deployed, no key). LiteSVM keeps no transaction history and has no getProgramAccounts, so
 * the RPC in these tests answers those two from what the test itself sent: every accepted transaction is recorded
 * in the shape `getTransaction` returns with encoding "json". The same functions were also read against devnet
 * (read-only); see the README.
 */
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { test } from "node:test";
import {
  AccountRole, appendTransactionMessageInstructions, compileTransaction, createTransactionMessage, getAddressDecoder, getAddressEncoder, getBase58Decoder, getSolanaErrorFromJsonRpcError, getSolanaErrorFromTransactionError, lamports, pipe,
  setTransactionMessageFeePayer, setTransactionMessageLifetimeUsingBlockhash, type Address, type Instruction, type Rpc, type SolanaRpcApi,
} from "@solana/kit";
import { Clock, FailedTransactionMetadata, LiteSVM } from "litesvm";
import { RECLAIM_DELAY_SECONDS, SYSTEM_PROGRAM_ADDRESS } from "../src/sol/index.ts";
import { TOKEN_2022_PROGRAM_ADDRESS, TOKEN_PROGRAM_ADDRESS, findAssociatedTokenAddress, getCreateVaultTokenAccountInstruction, getTokenCreateDelegatedInstruction, getTokenStateRent } from "../src/token/index.ts";
import {
  DEVNET_PROGRAMS, VAULT_ERROR_TEXT, VAULT_ERROR_TEXT_BY_OPERATION, VAULT_UI_STATES, allVaultErrorTexts, explainVaultError, getClusterTime, getVaultStatus,
  listVaultsByRecipient, listVaultsBySender, liveVaultState, parseVaultError, previewCreateCost, solVault, tokenVault, type RpcTransaction, type VaultListRpc, type VaultStatusRpc,
} from "../src/vault/index.ts";

import { mintLister } from "./fixtures/mint-list.ts";
const SOL_SO = new URL("../../program/build/protected_transfer.so", import.meta.url);
const TOKEN_SO = new URL("../../program/build/protected_transfer_token.so", import.meta.url);
const IDS = JSON.parse(readFileSync(new URL("../../config/devnet-program-ids.json", import.meta.url), "utf8")) as { solProgram: string; tokenProgram: string };
const testAddr = (b: number) => getAddressDecoder().decode(new Uint8Array(32).fill(b));
const SENDER = testAddr(0x11), RECIPIENT = testAddr(0x22), STRANGER = testAddr(0x33), MINT = testAddr(0x44), MINT22 = testAddr(0x46);
const SOL = 1_000_000_000n, UNIT = 1_000_000n, T0 = 1_800_000_000n, FEE = 5000n;
const enc = getAddressEncoder();
/** Test set-up: puts a mint on the token program's list (fixtures/mint-list.ts). */
const listMint = await mintLister(DEVNET_PROGRAMS.token);

function setAcc(svm: LiteSVM, address: Address, owner: Address, data: Uint8Array) {
  svm.setAccount({ address, lamports: lamports(BigInt(svm.minimumBalanceForRentExemption(BigInt(data.length)))), data, programAddress: owner, executable: false, space: BigInt(data.length) });
}
function mkMint(svm: LiteSVM, mint: Address, owner: Address = TOKEN_PROGRAM_ADDRESS) {
  const d = new Uint8Array(82);
  d[0] = 1; d.set(enc.encode(testAddr(0x99)), 4);
  new DataView(d.buffer).setBigUint64(36, 1_000_000_000_000n, true);
  d[44] = 6; d[45] = 1;
  setAcc(svm, mint, owner, d);
  if (owner === TOKEN_PROGRAM_ADDRESS) listMint(svm, mint);
}
function mkTokenAccount(svm: LiteSVM, at: Address, mint: Address, owner: Address, amount: bigint) {
  const d = new Uint8Array(165);
  d.set(enc.encode(mint), 0); d.set(enc.encode(owner), 32);
  new DataView(d.buffer).setBigUint64(64, amount, true);
  d[108] = 1;
  setAcc(svm, at, TOKEN_PROGRAM_ADDRESS, d);
}
async function env() {
  for (const f of [SOL_SO, TOKEN_SO]) if (!existsSync(f)) throw new Error("program/build/*.so missing: run scripts/build-program.sh first");
  const svm = new LiteSVM().withSigverify(false);
  svm.addProgram(DEVNET_PROGRAMS.sol, readFileSync(SOL_SO));
  svm.addProgram(DEVNET_PROGRAMS.token, readFileSync(TOKEN_SO));
  const c = svm.getClock();
  svm.setClock(new Clock(c.slot, c.epochStartTimestamp, c.epoch, c.leaderScheduleEpoch, T0));
  for (const a of [SENDER, RECIPIENT, STRANGER]) svm.setAccount({ address: a, lamports: lamports(10n * SOL), data: new Uint8Array(), programAddress: SYSTEM_PROGRAM_ADDRESS, executable: false, space: 0n });
  mkMint(svm, MINT);
  mkMint(svm, MINT22, TOKEN_2022_PROGRAM_ADDRESS);
  mkTokenAccount(svm, await findAssociatedTokenAddress({ owner: SENDER, mint: MINT }), MINT, SENDER, 100n * UNIT);
  return svm;
}
const warp = (svm: LiteSVM, secs: bigint) => { const c = svm.getClock(); svm.setClock(new Clock(c.slot, c.epochStartTimestamp, c.epoch, c.leaderScheduleEpoch, c.unixTimestamp + secs)); };
const now = (svm: LiteSVM) => svm.getClock().unixTimestamp;

const OTHER = testAddr(0x55);
interface World { svm: LiteSVM; history: Map<string, RpcTransaction>; byAddress: Map<string, string[]>; seen: Set<Address>; n: number }
async function world(): Promise<World> { return { svm: await env(), history: new Map(), byAddress: new Map(), seen: new Set(), n: 0 }; }
/** Sends the instructions. An accepted transaction is recorded the way an RPC node would return it. */
function send(w: World, feePayer: Address, ixs: Instruction[]) {
  const msg = pipe(createTransactionMessage({ version: 0 }), (m) => setTransactionMessageFeePayer(feePayer, m),
    (m) => setTransactionMessageLifetimeUsingBlockhash({ blockhash: w.svm.latestBlockhash(), lastValidBlockHeight: 0n }, m), (m) => appendTransactionMessageInstructions(ixs, m));
  const res = w.svm.sendTransaction(compileTransaction(msg));
  w.svm.expireBlockhash();
  if (res instanceof FailedTransactionMetadata) throw new Error(`transaction failed: ${res.meta().logs().join(" | ")} [${String(res.err())}]`);
  const keys: string[] = [feePayer];
  const idx = (a: string) => { let i = keys.indexOf(a); if (i < 0) { keys.push(a); i = keys.length - 1; } return i; };
  const instructions = ixs.map((ix) => ({ accounts: (ix.accounts ?? []).map((a) => idx(a.address)), programIdIndex: idx(ix.programAddress), data: getBase58Decoder().decode(ix.data ?? new Uint8Array()) }));
  const signature = `sig${++w.n}`;
  w.history.set(signature, { blockTime: w.svm.getClock().unixTimestamp, meta: { err: null, innerInstructions: [] }, transaction: { message: { accountKeys: keys, instructions } } });
  for (const k of keys) { w.byAddress.set(k, [signature, ...(w.byAddress.get(k) ?? [])]); w.seen.add(k as Address); }
}
function rpcOf(w: World) {
  const info = (a: Address) => { const acc = w.svm.getAccount(a); return acc.exists ? { data: [Buffer.from(acc.data).toString("base64"), "base64"] as [string, string], owner: acc.programAddress as string } : null; };
  let transactionsRead = 0;
  const rpc = {
    getMinimumBalanceForRentExemption: (n: bigint) => ({ send: async () => w.svm.minimumBalanceForRentExemption(n) }),
    getAccountInfo: (a: Address) => ({ send: async () => ({ value: info(a) }) }),
    getSignaturesForAddress: (a: Address, c: { limit: number }) => ({ send: async () => (w.byAddress.get(a) ?? []).slice(0, c.limit).map((signature) => ({ signature, blockTime: w.history.get(signature)!.blockTime, err: null })) }),
    getTransaction: (signature: string) => ({ send: async () => { transactionsRead++; return w.history.get(signature) ?? null; } }),
    getProgramAccounts: (program: Address, c: { filters: readonly ({ dataSize: bigint } | { memcmp: { offset: bigint; bytes: string } })[] }) => ({ send: async () => {
      const out: { pubkey: Address; account: { data: [string, string]; owner: string } }[] = [];
      for (const a of w.seen) {
        const acc = w.svm.getAccount(a);
        if (!acc.exists || acc.programAddress !== program) continue;
        const ok = c.filters.every((f) => "dataSize" in f ? BigInt(acc.data.length) === f.dataSize
          : Buffer.from(acc.data.subarray(Number(f.memcmp.offset), Number(f.memcmp.offset) + 32)).equals(Buffer.from(enc.encode(f.memcmp.bytes as Address))));
        if (ok) out.push({ pubkey: a, account: info(a)! });
      }
      return out;
    } }),
    transactionsRead: () => transactionsRead,
  };
  return rpc as typeof rpc & VaultStatusRpc & VaultListRpc;
}
const bal = (w: World, a: Address) => BigInt(w.svm.getBalance(a) ?? 0n);

test("the seven states: two belong to the interface, five are read from the chain", () => {
  assert.deepEqual(VAULT_UI_STATES, ["check", "choose", "held", "cancelled", "ready_to_release", "released", "reclaimable"]);
  assert.equal(liveVaultState(100n, 99n), "held");
  assert.equal(liveVaultState(100n, 100n), "ready_to_release");
  assert.equal(liveVaultState(100n, 100n + RECLAIM_DELAY_SECONDS - 1n), "ready_to_release");
  assert.equal(liveVaultState(100n, 100n + RECLAIM_DELAY_SECONDS), "reclaimable");
});

test("the RPC of @solana/kit has what the status and list functions ask for (types)", () => {
  const check = (rpc: Rpc<SolanaRpcApi>) => { const a: VaultStatusRpc = rpc; const b: VaultListRpc = rpc; return [a, b]; };
  assert.equal(typeof check, "function");
});

test("SOL vault status: held with the time left, then cancelled with the close and the create it belongs to", async () => {
  const w = await world(), rpc = rpcOf(w);
  assert.equal(await getClusterTime(rpc), T0);
  const c = await solVault.create({ rpc, sender: SENDER, recipient: RECIPIENT, nonce: 1, amount: 2n * SOL, delaySeconds: 300n });
  assert.equal(await getVaultStatus(rpc, c.vault), null, "nothing at the address yet");
  send(w, SENDER, c.instructions);
  warp(w.svm, 100n);
  const held = await getVaultStatus(rpc, c.vault);
  assert.deepEqual(held, {
    kind: "sol", vault: c.vault, state: "held", live: true, now: T0 + 100n, sender: SENDER, recipient: RECIPIENT, amount: 2n * SOL, mint: null, decimals: null,
    releaseAt: T0 + 300n, reclaimAt: T0 + 300n + RECLAIM_DELAY_SECONDS, secondsUntilRelease: 200n, secondsUntilReclaim: 200n + RECLAIM_DELAY_SECONDS,
    can: { cancel: true, release: false, reclaim: false }, closed: null, created: null,
  });
  assert.equal(rpc.transactionsRead(), 0, "a live vault is read without its transactions");
  send(w, SENDER, solVault.cancel({ sender: SENDER, vault: c.vault }).instructions);
  const done = await getVaultStatus(rpc, c.vault);
  assert.deepEqual(done, {
    kind: "sol", vault: c.vault, state: "cancelled", live: false, now: T0 + 100n, sender: SENDER, recipient: RECIPIENT, amount: 2n * SOL, mint: null, decimals: null,
    releaseAt: null, reclaimAt: null, secondsUntilRelease: null, secondsUntilReclaim: null,
    can: { cancel: false, release: false, reclaim: false }, closed: { by: "cancel", at: T0 + 100n, signature: "sig2" }, created: { at: T0, signature: "sig1" },
  });
});

test("SOL vault status: ready_to_release, released by a third party, reclaimable, and a reclaim reads as cancelled by reclaim", async () => {
  const w = await world(), rpc = rpcOf(w);
  const a = await solVault.create({ rpc, sender: SENDER, recipient: RECIPIENT, nonce: 2, amount: SOL, delaySeconds: 60n });
  const b = await solVault.create({ rpc, sender: SENDER, recipient: RECIPIENT, nonce: 3, amount: SOL, delaySeconds: 60n });
  send(w, SENDER, a.instructions);
  send(w, SENDER, b.instructions);
  warp(w.svm, 60n);
  const ready = (await getVaultStatus(rpc, a.vault))!;
  assert.deepEqual([ready.state, ready.secondsUntilRelease, ready.secondsUntilReclaim, ready.can], ["ready_to_release", 0n, RECLAIM_DELAY_SECONDS, { cancel: false, release: true, reclaim: false }]);
  send(w, STRANGER, solVault.release({ vault: a.vault, state: ready as { recipient: Address; sender: Address } }).instructions);
  const released = (await getVaultStatus(rpc, a.vault))!;
  assert.deepEqual([released.state, released.closed?.by, released.sender, released.recipient, released.amount], ["released", "release", SENDER, RECIPIENT, SOL]);
  warp(w.svm, RECLAIM_DELAY_SECONDS);
  const open = (await getVaultStatus(rpc, b.vault))!;
  assert.deepEqual([open.state, open.secondsUntilReclaim, open.can], ["reclaimable", 0n, { cancel: false, release: true, reclaim: true }]);
  send(w, SENDER, solVault.reclaim({ sender: SENDER, vault: b.vault }).instructions);
  const back = (await getVaultStatus(rpc, b.vault))!;
  assert.deepEqual([back.state, back.closed?.by, back.live], ["cancelled", "reclaim", false]);
});

test("token vault status: held with mint and decimals, then released; the closed status keeps mint, amount and both wallets", async () => {
  const w = await world(), rpc = rpcOf(w);
  const c = await tokenVault.create({ rpc, sender: SENDER, recipient: RECIPIENT, mint: MINT, nonce: 7, amount: 25n * UNIT, delaySeconds: 120n });
  send(w, SENDER, c.instructions);
  const held = (await getVaultStatus(rpc, c.state))!;
  assert.deepEqual([held.kind, held.state, held.mint, held.decimals, held.amount, held.sender, held.recipient, held.secondsUntilRelease], ["token", "held", MINT, 6, 25n * UNIT, SENDER, RECIPIENT, 120n]);
  warp(w.svm, 120n);
  const stored = (await tokenVault.fetch(rpc, c.state))!;
  send(w, STRANGER, (await tokenVault.release({ state: c.state, stored, createRecipientTokenAccount: STRANGER })).instructions);
  const done = (await getVaultStatus(rpc, c.state))!;
  assert.deepEqual([done.kind, done.state, done.closed?.by, done.mint, done.amount, done.sender, done.recipient, done.created?.signature], ["token", "released", "release", MINT, 25n * UNIT, SENDER, RECIPIENT, "sig1"]);
});

test("a vault created by a delegate (op 4): the status and the sender's list show the owner as the sender, live and after the close", async () => {
  const w = await world(), rpc = rpcOf(w);
  const AGENT = testAddr(0x66);
  w.svm.setAccount({ address: AGENT, lamports: lamports(10n * SOL), data: new Uint8Array(), programAddress: SYSTEM_PROGRAM_ADDRESS, executable: false, space: 0n });
  const ownerTa = await findAssociatedTokenAddress({ owner: SENDER, mint: MINT });
  const approve = new Uint8Array(9); approve[0] = 4; new DataView(approve.buffer).setBigUint64(1, 50n * UNIT, true);
  send(w, SENDER, [{ programAddress: TOKEN_PROGRAM_ADDRESS, data: approve, accounts: [{ address: ownerTa, role: AccountRole.WRITABLE }, { address: AGENT, role: AccountRole.READONLY }, { address: SENDER, role: AccountRole.READONLY_SIGNER }] }]);
  const vta = await getCreateVaultTokenAccountInstruction({ programId: DEVNET_PROGRAMS.token, payer: AGENT, sender: SENDER, nonce: 5, mint: MINT });
  const ix = await getTokenCreateDelegatedInstruction({ programId: DEVNET_PROGRAMS.token, authority: AGENT, owner: SENDER, recipient: RECIPIENT, mint: MINT, ownerTokenAccount: ownerTa, nonce: 5, amount: 20n * UNIT, delaySeconds: 120n, rentLamports: await getTokenStateRent(rpc) });
  send(w, AGENT, [vta, ix]);
  const held = (await getVaultStatus(rpc, ix.state))!;
  assert.deepEqual([held.state, held.sender, held.recipient, held.amount, held.mint], ["held", SENDER, RECIPIENT, 20n * UNIT, MINT]);
  assert.deepEqual((await listVaultsBySender(rpc, SENDER)).map((v) => v.vault), [ix.state]);
  assert.deepEqual(await listVaultsBySender(rpc, AGENT), [], "the delegate is not the sender");
  const stored = (await tokenVault.fetch(rpc, ix.state))!;
  send(w, SENDER, (await tokenVault.cancel({ sender: SENDER, state: ix.state, stored })).instructions);
  const done = (await getVaultStatus(rpc, ix.state))!;
  assert.deepEqual([done.state, done.closed?.by, done.sender, done.recipient, done.amount, done.mint, done.created?.signature], ["cancelled", "cancel", SENDER, RECIPIENT, 20n * UNIT, MINT, "sig2"]);
});

test("an address used again: the status is that of the latest vault; a short read still finds the close", async () => {
  const w = await world(), rpc = rpcOf(w);
  const first = await solVault.create({ rpc, sender: SENDER, recipient: RECIPIENT, nonce: 9, amount: SOL, delaySeconds: 60n });
  send(w, SENDER, first.instructions);
  send(w, SENDER, solVault.cancel({ sender: SENDER, vault: first.vault }).instructions);
  const second = await solVault.create({ rpc, sender: SENDER, recipient: OTHER, nonce: 9, amount: 3n * SOL, delaySeconds: 60n });
  assert.equal(second.vault, first.vault);
  send(w, SENDER, second.instructions);
  const live = (await getVaultStatus(rpc, first.vault))!;
  assert.deepEqual([live.state, live.amount, live.recipient], ["held", 3n * SOL, OTHER]);
  warp(w.svm, 60n);
  send(w, STRANGER, solVault.release({ vault: first.vault, state: { recipient: OTHER, sender: SENDER } }).instructions);
  const done = (await getVaultStatus(rpc, first.vault))!;
  assert.deepEqual([done.state, done.amount, done.recipient, done.created?.signature, done.closed?.signature], ["released", 3n * SOL, OTHER, "sig3", "sig4"]);
  const short = (await getVaultStatus(rpc, first.vault, { maxTransactions: 1 }))!;
  assert.deepEqual([short.state, short.amount, short.created, short.sender, short.recipient], ["released", null, null, SENDER, OTHER], "the create is outside the read: amount unknown, the close still names both wallets");
  assert.equal(await getVaultStatus(rpc, STRANGER), null, "a wallet address is not a vault");
});

test("lists: the live vaults of a sender and of a recipient, both programs, earliest release first; closed vaults and other wallets are left out", async () => {
  const w = await world(), rpc = rpcOf(w);
  const s1 = await solVault.create({ rpc, sender: SENDER, recipient: RECIPIENT, nonce: 1, amount: SOL, delaySeconds: 300n });
  const s2 = await solVault.create({ rpc, sender: SENDER, recipient: OTHER, nonce: 2, amount: SOL, delaySeconds: 60n });
  const s3 = await solVault.create({ rpc, sender: STRANGER, recipient: RECIPIENT, nonce: 1, amount: SOL, delaySeconds: 30n });
  const s4 = await solVault.create({ rpc, sender: SENDER, recipient: RECIPIENT, nonce: 4, amount: SOL, delaySeconds: 60n });
  const t1 = await tokenVault.create({ rpc, sender: SENDER, recipient: RECIPIENT, mint: MINT, nonce: 1, amount: 5n * UNIT, delaySeconds: 120n });
  for (const [who, x] of [[SENDER, s1], [SENDER, s2], [STRANGER, s3], [SENDER, s4], [SENDER, t1]] as const) send(w, who, x.instructions);
  send(w, SENDER, solVault.cancel({ sender: SENDER, vault: s4.vault }).instructions);
  warp(w.svm, 90n);
  const mine = await listVaultsBySender(rpc, SENDER);
  assert.deepEqual(mine.map((v) => [v.vault, v.kind, v.state]), [[s2.vault, "sol", "ready_to_release"], [t1.state, "token", "held"], [s1.vault, "sol", "held"]]);
  assert.deepEqual(mine[1], await getVaultStatus(rpc, t1.state), "a list row has the same shape as a single status");
  const toMe = await listVaultsByRecipient(rpc, RECIPIENT);
  assert.deepEqual(toMe.map((v) => [v.vault, v.sender]), [[s3.vault, STRANGER], [t1.state, SENDER], [s1.vault, SENDER]]);
  assert.deepEqual((await listVaultsByRecipient(rpc, RECIPIENT, { kinds: ["token"] })).map((v) => v.vault), [t1.state]);
  assert.deepEqual(await listVaultsBySender(rpc, RECIPIENT), []);
  await assert.rejects(() => listVaultsBySender(rpc, "not-an-address" as Address));
});

test("cost preview: what leaves the wallet at create and what comes back at close equal the real balance changes", async () => {
  const w = await world(), rpc = rpcOf(w);
  const p = await previewCreateCost(rpc, { kind: "sol", amount: 2n * SOL });
  assert.deepEqual([p.protocolFee, p.networkFee, p.tokensOut, p.amountAccepted, p.rent.vaultTokenAccount], [0n, FEE, 0n, true, 0n]);
  assert.equal(p.lamportsOut, 2n * SOL + p.rent.total + FEE);
  const before = bal(w, SENDER);
  const c = await solVault.create({ rpc, sender: SENDER, recipient: RECIPIENT, nonce: 1, amount: 2n * SOL, delaySeconds: 60n });
  send(w, SENDER, c.instructions);
  assert.equal(before - bal(w, SENDER), p.lamportsOut);
  warp(w.svm, 60n);
  const mid = bal(w, SENDER);
  send(w, STRANGER, solVault.release({ vault: c.vault, state: { recipient: RECIPIENT, sender: SENDER } }).instructions);
  assert.equal(bal(w, SENDER) - mid, p.lamportsBackOnClose);
  assert.equal(before - bal(w, SENDER), 2n * SOL + p.netCostLamports);

  const t = await previewCreateCost(rpc, { kind: "token", amount: 5n * UNIT });
  assert.deepEqual([t.tokensOut, t.rent.total, t.lamportsOut], [5n * UNIT, t.rent.vaultAccount + t.rent.vaultTokenAccount, t.rent.vaultAccount + t.rent.vaultTokenAccount + FEE]);
  const tb = bal(w, SENDER);
  const tc = await tokenVault.create({ rpc, sender: SENDER, recipient: RECIPIENT, mint: MINT, nonce: 1, amount: 5n * UNIT, delaySeconds: 60n });
  send(w, SENDER, tc.instructions);
  assert.equal(tb - bal(w, SENDER), t.lamportsOut);
  const stored = (await tokenVault.fetch(rpc, tc.state))!;
  const tm = bal(w, SENDER);
  send(w, STRANGER, (await tokenVault.cancel({ sender: SENDER, state: tc.state, stored })).instructions);
  assert.equal(bal(w, SENDER) - tm, t.lamportsBackOnClose);
  assert.equal((await previewCreateCost(rpc, { kind: "sol", amount: 999_999n })).amountAccepted, false);
  assert.equal((await previewCreateCost(rpc, { kind: "sol", amount: 5n * SOL })).amountAccepted, true);
  assert.equal((await previewCreateCost(rpc, { kind: "sol", amount: 5n * SOL + 1n })).amountAccepted, false);
  assert.equal((await previewCreateCost(rpc, { kind: "sol", amount: SOL, signatures: 2 })).networkFee, 2n * FEE);
});

test("error texts: real refusals of both programs get the text for their operation", async () => {
  const w = await world(), rpc = rpcOf(w);
  const fail = (feePayer: Address, ixs: Instruction[]) => { try { send(w, feePayer, ixs); } catch (e) { return e; } throw new Error("the transaction was accepted"); };
  const c = await solVault.create({ rpc, sender: SENDER, recipient: RECIPIENT, nonce: 1, amount: SOL, delaySeconds: 60n });
  send(w, SENDER, c.instructions);
  const early = explainVaultError(fail(STRANGER, solVault.release({ vault: c.vault, state: { recipient: RECIPIENT, sender: SENDER } }).instructions), { operation: "release", kind: "sol" });
  assert.deepEqual([early?.code, early?.title, early?.retryLater], ["InvalidArgument", "Not ready yet", true]);
  const dup = explainVaultError(fail(SENDER, c.instructions), { operation: "create", kind: "sol" });
  assert.equal(dup?.code, "VaultAlreadyExists");
  const notSender = explainVaultError(fail(STRANGER, solVault.cancel({ sender: STRANGER, vault: c.vault }).instructions), { operation: "cancel", kind: "sol" });
  assert.equal(notSender?.title, "Sender's signature needed");
  warp(w.svm, 60n);
  const late = explainVaultError(fail(SENDER, solVault.cancel({ sender: SENDER, vault: c.vault }).instructions), { operation: "cancel", kind: "sol" });
  assert.deepEqual([late?.code, late?.title], ["InvalidArgument", "Cancel window is over"]);
  const tooEarly = explainVaultError(fail(SENDER, solVault.reclaim({ sender: SENDER, vault: c.vault }).instructions), { operation: "reclaim", kind: "sol" });
  assert.equal(tooEarly?.title, "Reclaim not open yet");
  const small = await solVault.create({ rpc, sender: SENDER, recipient: RECIPIENT, nonce: 2, amount: SOL, delaySeconds: 60n });
  new DataView(small.instructions[0].data!.buffer as ArrayBuffer, small.instructions[0].data!.byteOffset).setBigUint64(8, 999_999n, true);
  assert.equal(explainVaultError(fail(SENDER, small.instructions), { operation: "create", kind: "sol" })?.code, "AmountBelowMinimum");
  w.svm.setAccount({ address: OTHER, lamports: lamports(SOL / 2n), data: new Uint8Array(), programAddress: SYSTEM_PROGRAM_ADDRESS, executable: false, space: 0n });
  const poor = await solVault.create({ rpc, sender: OTHER, recipient: RECIPIENT, nonce: 1, amount: SOL, delaySeconds: 60n });
  assert.equal(explainVaultError(fail(STRANGER, poor.instructions), { operation: "create", kind: "sol" })?.code, "InsufficientLamports");
  const much = await tokenVault.create({ rpc, sender: SENDER, recipient: RECIPIENT, mint: MINT, nonce: 3, amount: 101n * UNIT, delaySeconds: 60n });
  const noTokens = explainVaultError(fail(SENDER, much.instructions), { operation: "create", kind: "token" });
  assert.deepEqual([noTokens?.code, noTokens?.title], ["TokenInsufficientFunds", "Not enough tokens"]);
  const closed = explainVaultError(fail(SENDER, solVault.cancel({ sender: SENDER, vault: testAddr(0x77) }).instructions), { operation: "cancel", kind: "sol" });
  assert.equal(closed?.title, "Vault not found");
});

test("error texts: the RPC shapes are read, other failures give null, and every code has a text that follows the copy rules", () => {
  assert.equal(explainVaultError({ InstructionError: [0, "InvalidArgument"] }, { operation: "cancel" })?.title, "Cancel window is over");
  assert.equal(explainVaultError({ InstructionError: [1, { Custom: 1 }] }, { kind: "token" })?.code, "TokenInsufficientFunds");
  assert.equal(explainVaultError({ InstructionError: [0, { Custom: 1 }] }, { kind: "sol" })?.code, "AmountBelowMinimum");
  assert.equal(explainVaultError({ InstructionError: [1, { Custom: 17 }] }, { kind: "token" })?.code, "TokenAccountFrozen");
  assert.equal(explainVaultError({ InstructionError: [1, { Custom: 4 }] }, { kind: "token" })?.code, "TokenOwnerMismatch");
  assert.equal(explainVaultError(new Error("Blockhash not found")), null);
  assert.equal(explainVaultError(new Error("User rejected the request")), null);
  assert.equal(explainVaultError({ InstructionError: [0, { Custom: 6001 }] }), null, "a code of some other program");
  const all = [...allVaultErrorTexts(), ...Object.values(VAULT_ERROR_TEXT_BY_OPERATION).flatMap((m) => Object.entries(m!).map(([code, e]) => ({ code, ...e! })))];
  assert.equal(allVaultErrorTexts().length, Object.keys(VAULT_ERROR_TEXT).length);
  assert.equal(Object.keys(VAULT_ERROR_TEXT).length, 21);
  for (const t of all) {
    for (const s of [t.title, t.message, t.nextStep]) {
      assert.ok(s.length > 0 && !/[!—–]|\b(never|safe|scam|secure)\b/i.test(s), `${t.code}: "${s}"`);
    }
    assert.ok(t.title.length <= 40, `${t.code}: title fits a heading`);
  }
});

test("error texts: a SolanaError of @solana/kit is read, alone and as the cause of a failed preflight simulation", () => {
  const preflight = (err: unknown, logs: string[] = []) => getSolanaErrorFromJsonRpcError({ code: -32002, message: "Transaction simulation failed", data: { err, logs } } as never);
  const owner = preflight({ InstructionError: [0, "IllegalOwner"] }, ["Program log: x"]);
  assert.equal(/InstructionError/.test(owner.message), false, "the thrown message does not name the instruction error");
  assert.deepEqual([parseVaultError(owner, "cancel")?.code, parseVaultError(owner)?.instructionIndex], ["IllegalOwner", 0]);
  assert.equal(explainVaultError(owner, { operation: "cancel", kind: "sol" })?.code, "IllegalOwner");
  assert.equal(explainVaultError(getSolanaErrorFromTransactionError({ InstructionError: [2, "InvalidArgument"] }), { operation: "release" })?.code, "InvalidArgument");
  assert.equal(parseVaultError(getSolanaErrorFromTransactionError({ InstructionError: [2, "InvalidArgument"] }))?.instructionIndex, 2);
  assert.equal(explainVaultError(preflight({ InstructionError: [0, "MissingRequiredSignature"] }), { operation: "cancel" })?.code, "MissingRequiredSignature");
  assert.equal(explainVaultError(preflight({ InstructionError: [1, { Custom: 1 }] }), { operation: "create", kind: "sol" })?.code, "AmountBelowMinimum");
  assert.equal(explainVaultError(preflight({ InstructionError: [1, { Custom: 1 }] }), { operation: "create", kind: "token" })?.code, "TokenInsufficientFunds");
  assert.equal(explainVaultError(preflight({ InstructionError: [0, { Custom: 1 }] }, ["Transfer: insufficient lamports 5, need 9"]), { operation: "create", kind: "sol" })?.code, "InsufficientLamports");
  assert.equal(explainVaultError(preflight({ InstructionError: [0, { Custom: 0 }] }), { operation: "create" })?.code, "VaultAlreadyExists");
  assert.equal(explainVaultError(preflight({ InstructionError: [0, { Custom: 17 }] }), { kind: "token" })?.code, "TokenAccountFrozen");
  // an instruction error the vault programs do not return, and a failure that is no instruction error
  assert.equal(explainVaultError(preflight({ InstructionError: [0, "ComputationalBudgetExceeded"] })), null);
  assert.equal(parseVaultError(preflight({ InstructionError: [0, { Custom: 6 }] })), null);
  assert.equal(explainVaultError(preflight("BlockhashNotFound")), null);
});
