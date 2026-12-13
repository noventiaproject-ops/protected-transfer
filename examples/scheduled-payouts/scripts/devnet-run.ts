/**
 * One devnet run of the scheduled payouts template with the live recipient check (devnet only).
 *
 * It shows three payouts from one plan:
 *   small  5 tokens      under the limit                      expected: allow  -> paid directly
 *   large  1,000 tokens  young recipient, 1,000 USD or more   expected: review -> into the vault -> the owner cancels
 *   over   2,000 tokens  above the limit per payout           expected: refused by the agent, no check made
 *
 * Amount priced as USDC for the check, paid in a devnet test token: the check request names the mainnet USDC
 * mint with the same amount in token units, and the payment uses the devnet test mint.
 *
 *   dry run (default), no key file and no API key are read:
 *     AGENT=<agent address> node scripts/devnet-run.ts
 *   live:
 *     NOVENTIA_API_KEY=... DEMO_KEYPAIR_PATH=<agent wallet file> node scripts/devnet-run.ts --send
 *
 * The dry run reads devnet, runs the lookalike check on the agent's devnet history, probes the check endpoint
 * with no key (HTTP 401 is the expected answer), uses ASSUMED verdicts in place of the live check, and simulates
 * the transactions that can be simulated before anything exists on chain. It sends nothing.
 */
import { mkdirSync, readFileSync, statSync } from "node:fs";
import { join, resolve } from "node:path";
import {
  AccountRole, appendTransactionMessageInstructions, compileTransaction, createKeyPairSignerFromBytes, createSolanaRpc, createTransactionMessage,
  getBase64EncodedWireTransaction, isAddress, pipe, setTransactionMessageFeePayer, setTransactionMessageLifetimeUsingBlockhash,
  type Address, type Instruction, type TransactionSigner,
} from "@solana/kit";
import {
  TOKEN_PROGRAM_ADDRESS, findAssociatedTokenAddress, findTokenStateAddress, getCreateAssociatedTokenAccountIdempotentInstruction,
  getCreateVaultTokenAccountInstruction, getTokenCreateInstruction, getTokenStateRent,
} from "../../../client/src/token/index.ts";
import { CHECK_PRICING_NOTE, DemoAgent, fileVaultStore, memoryVaultStore } from "../../demo-agent/src/agent.ts";
import { KitDevnetChain } from "../../demo-agent/src/chain.ts";
import { consoleSink, DecisionLog } from "../../demo-agent/src/log.ts";
import { makeLookalikeChecker } from "../../demo-agent/src/lookalike.ts";
import { DOCUMENTED_BASE, HttpNoventiaClient, type CheckOutcome, type NoventiaCheckClient } from "../../demo-agent/src/noventia.ts";
import { getTransferCheckedInstruction } from "../../demo-agent/src/spl.ts";
import { fileLedger, memoryLedger, ScheduledPayouts, type Plan } from "../src/scheduler.ts";

const RPC = process.env.DEVNET_RPC ?? "https://api.devnet.solana.com";
const CHECK_BASE = process.env.NOVENTIA_API_BASE ?? DOCUMENTED_BASE; // override with NOVENTIA_API_BASE
const PROGRAM = "8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo" as Address; // token vault, devnet
const MINT = "4bQz3hvP87hCc7KakcsFQWihuAGuciBJnaQTPRTEG8E4" as Address; // devnet test mint of 7 December 2026, 6 decimals
const USDC_MAINNET = "EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v" as Address; // named in the check request for pricing
const RECIPIENT = (process.env.RUN_RECIPIENT ?? "8515XnFqwJfJ2K3Hid36HCp7coYd8VzAUtnXJkgJZmDD") as Address;
/** Extra request headers for the check, as JSON in NOVENTIA_API_HEADERS (optional). */
const EXTRA: Record<string, string> = process.env.NOVENTIA_API_HEADERS ? JSON.parse(process.env.NOVENTIA_API_HEADERS) : {};
const DEC = 6;
const UNIT = 10n ** BigInt(DEC);
const SMALL = "5", LARGE = "1000", OVER = "2000";
const NEED = (5n + 1000n) * UNIT;
const LIMIT = { perPayout: "1200", perPeriod: "1500", periodSeconds: 3600 };
const CANCEL_WINDOW = 300;
const send = process.argv.includes("--send");
const out = (s: string) => console.log(s);
const link = (sig: string) => `https://explorer.solana.com/tx/${sig}?cluster=devnet`;

async function fileSigner(): Promise<TransactionSigner> {
  const p = process.env.DEMO_KEYPAIR_PATH;
  if (!p) throw new Error("set DEMO_KEYPAIR_PATH to the agent's devnet wallet file");
  if (!statSync(p).isFile()) throw new Error("DEMO_KEYPAIR_PATH does not name a file");
  const raw: unknown = JSON.parse(readFileSync(p, "utf8"));
  if (!Array.isArray(raw) || raw.length !== 64) throw new Error("DEMO_KEYPAIR_PATH is not a Solana CLI keypair file");
  const bytes = new Uint8Array(raw as number[]);
  try { return await createKeyPairSignerFromBytes(bytes); } finally { bytes.fill(0); }
}
/** SPL Token MintTo (instruction 7): mint (writable), destination (writable), mint authority (signer). */
function mintTo(authority: Address | TransactionSigner, destination: Address, amount: bigint): Instruction {
  const data = new Uint8Array(9);
  data[0] = 7;
  new DataView(data.buffer).setBigUint64(1, amount, true);
  const auth = typeof authority === "string" ? { address: authority, role: AccountRole.READONLY_SIGNER } : { address: authority.address, role: AccountRole.READONLY_SIGNER, signer: authority };
  return { programAddress: TOKEN_PROGRAM_ADDRESS, data, accounts: [{ address: MINT, role: AccountRole.WRITABLE }, { address: destination, role: AccountRole.WRITABLE }, auth] } as Instruction;
}

if (/mainnet/i.test(RPC)) throw new Error("refusing a mainnet RPC URL: devnet only");
const apiKey = send ? process.env.NOVENTIA_API_KEY ?? "" : "";
if (send && !apiKey) throw new Error("NOVENTIA_API_KEY is not set: the live run is skipped. Nothing was sent.");
const payer: Address | TransactionSigner = send ? await fileSigner() : ((process.env.AGENT ?? "") as Address);
const agentAddr = typeof payer === "string" ? payer : payer.address;
if (!isAddress(agentAddr)) throw new Error("dry run: set AGENT to the agent's public address");

const chain = new KitDevnetChain(RPC);
await chain.assertDevnet();
const rpc = createSolanaRpc(RPC);
const pause = () => new Promise((r) => setTimeout(r, 600));
out(`mode        : ${send ? "LIVE, transactions are sent on devnet" : "DRY RUN, nothing is sent, no key file and no API key are read"}`);
out("cluster     : devnet (genesis hash matches)");
out(`agent       : ${agentAddr}`);
out(`recipient   : ${RECIPIENT}`);
out(`paid token  : devnet test mint ${MINT}`);
out(`check       : ${CHECK_BASE}/recipient`);
out(`pricing     : ${CHECK_PRICING_NOTE} (check request names ${USDC_MAINNET})`);
out(`limit       : ${LIMIT.perPayout} per payout, ${LIMIT.perPeriod} per ${LIMIT.periodSeconds} s; cancel window ${CANCEL_WINDOW} s`);

// ---- the agent's token balance; the agent is the mint authority of the test mint and mints what is missing
const agentAta = await findAssociatedTokenAddress({ owner: agentAddr, mint: MINT });
const bal = async (ta: Address): Promise<bigint> => {
  await pause();
  const r = await rpc.getTokenAccountBalance(ta, { commitment: "confirmed" }).send().catch(() => null);
  return r ? BigInt(r.value.amount) : 0n;
};
const have = await bal(agentAta);
const missing = have >= NEED ? 0n : NEED - have;
out(`agent holds : ${have} base units; the run needs ${NEED}; to mint first: ${missing}`);
const mintIx = missing > 0n ? [mintTo(payer, agentAta, missing)] : [];

async function simulate(name: string, ixs: Instruction[]): Promise<boolean> {
  await pause();
  const { value: bh } = await rpc.getLatestBlockhash({ commitment: "confirmed" }).send();
  const msg = pipe(createTransactionMessage({ version: 0 }), (m) => setTransactionMessageFeePayer(agentAddr, m), (m) => setTransactionMessageLifetimeUsingBlockhash(bh, m), (m) => appendTransactionMessageInstructions(ixs, m));
  const wire = getBase64EncodedWireTransaction(compileTransaction(msg) as never);
  const sim = await rpc.simulateTransaction(wire, { encoding: "base64", commitment: "confirmed", sigVerify: false }).send();
  const err = sim.value.err ? JSON.stringify(sim.value.err, (_k, v) => (typeof v === "bigint" ? v.toString() : v)) : null;
  out(`simulate    : ${name}: ${err ? "FAILED " + err : "OK"} (${sim.value.unitsConsumed ?? "?"} units)`);
  if (err) for (const l of (sim.value.logs ?? []).slice(-4)) out(`              ${l}`);
  return !err;
}

// ---- the plan: three payouts, all due now
const now = Number(await chain.nowUnix());
const plan: Plan = {
  limit: LIMIT,
  maxCheckAttempts: 1,
  payouts: [
    { id: "small", recipient: RECIPIENT, amount: SMALL, firstAt: now - 3 },
    { id: "large", recipient: RECIPIENT, amount: LARGE, firstAt: now - 2 },
    { id: "over", recipient: RECIPIENT, amount: OVER, firstAt: now - 1 },
  ],
};

/** Dry run only: verdicts ASSUMED from the documented rule, so the paths can be planned with no API key. */
let checks = 0;
const assumed: NoventiaCheckClient = {
  checkRecipient: async (req): Promise<CheckOutcome> => {
    checks++;
    const large = req.mint === USDC_MAINNET && BigInt(req.amount ?? "0") >= 1000n * UNIT;
    const d = large ? "review" : "allow";
    return { ok: true, decision: d, complete: true, reasons: [{ code: large ? "ASSUMED_large_amount_young_recipient" : "ASSUMED_no_warnings", decision: d, text: "dry run: assumed, the live check was not called" }], raw: { assumed: true } };
  },
};
const countingFetch: typeof fetch = async (input, init) => {
  checks++;
  return fetch(input, init);
};

const runDir = resolve(process.env.RUN_DIR ?? join("..", "..", "..", "template-run"));
if (send) mkdirSync(runDir, { recursive: true });
const stamp = new Date().toISOString().replace(/[:.]/g, "-");
const log = new DecisionLog(consoleSink(send ? join(runDir, `decisions-${stamp}.jsonl`) : undefined), [apiKey]);
const agent = new DemoAgent({
  chain, payer, programId: PROGRAM, mint: MINT, log,
  noventia: send ? new HttpNoventiaClient({ apiKey, baseUrl: CHECK_BASE, timeoutMs: 20_000, headers: EXTRA, fetchImpl: countingFetch }) : assumed,
  lookalike: makeLookalikeChecker({ rpcUrl: RPC, maxSignatures: 25 }),
  reviewTimerSeconds: CANCEL_WINDOW, vaults: send ? fileVaultStore(join(runDir, `vaults-${stamp}.jsonl`)) : memoryVaultStore(),
  dryRun: !send, checkPricing: { mint: USDC_MAINNET, decimals: DEC },
});
const sched = new ScheduledPayouts({ agent, plan, ledger: send ? fileLedger(join(runDir, `ledger-${stamp}.jsonl`)) : memoryLedger() });

if (!send) {
  // 1. the check endpoint answers; with no key the expected answer is 401
  const probe = await fetch(`${CHECK_BASE}/recipient`, { method: "POST", headers: { "content-type": "application/json", ...EXTRA }, body: "{}" }).then((r) => r.status).catch((e) => `unreachable: ${e instanceof Error ? e.message : e}`);
  out(`check probe : HTTP ${probe} with no key (401 is expected)`);
  // 2. the plan through the agent: live lookalike check, ASSUMED verdicts, limit logic
  const r = await sched.tick();
  for (const i of r.items) out(`plan        : ${i.key} ${i.amount} -> ${i.outcome}${i.note ? ` (${i.note})` : ""}`);
  const got = Object.fromEntries(r.items.map((i) => [i.key, `${i.outcome} ${i.note ?? ""}`]));
  const planOk = /planned allow -> direct/.test(got["small#0"] ?? "") && /planned review -> vault/.test(got["large#0"] ?? "") && /^over_payout_limit/.test(got["over#0"] ?? "");
  out(`plan check  : ${planOk ? "ok, as expected with the assumed verdicts" : "DIFFERS from the expected plan, read the lines above"}; recipient checks that the live run will make: ${checks}`);
  // 3. the transactions that can be simulated today
  const recipientAta = await getCreateAssociatedTokenAccountIdempotentInstruction({ payer: agentAddr, owner: RECIPIENT, mint: MINT });
  const simA = missing > 0n ? await simulate(`mint ${missing} base units of the test token to the agent`, mintIx) : true;
  const simB = await simulate("small: direct transfer of 5 tokens", [...mintIx, recipientAta, getTransferCheckedInstruction({ source: agentAta, mint: MINT, destination: recipientAta.tokenAccount, authority: agentAddr, amount: 5n * UNIT, decimals: DEC })]);
  const nonce = now % 4_000_000_000;
  const [state] = await findTokenStateAddress({ programId: PROGRAM, sender: agentAddr, nonce });
  const vix = await getCreateVaultTokenAccountInstruction({ programId: PROGRAM, payer: agentAddr, sender: agentAddr, nonce, mint: MINT });
  const cix = await getTokenCreateInstruction({ programId: PROGRAM, sender: agentAddr, recipient: RECIPIENT, mint: MINT, senderTokenAccount: agentAta, nonce, amount: 1000n * UNIT, delaySeconds: BigInt(CANCEL_WINDOW), rentLamports: await getTokenStateRent(chain.rpc) });
  const simC = await simulate(`large: vault create of 1,000 tokens (state ${state})`, [...mintIx, vix, cix]);
  out("not simulated: the cancel of the large payout. It needs the vault that the live run creates.");
  const ok = planOk && simA && simB && simC && probe === 401;
  out(ok ? "DRY RUN RESULT: ready. Nothing was sent." : "DRY RUN RESULT: NOT ready, see above. Nothing was sent.");
  process.exit(ok ? 0 : 1);
}

// ---- live
const sigs: Record<string, string> = {};
if (missing > 0n) {
  sigs.mint = await chain.send(payer, mintIx);
  out(`mint        : ${sigs.mint}   ${link(sigs.mint)}`);
}
const recipientAta = await findAssociatedTokenAddress({ owner: RECIPIENT, mint: MINT });
const before = { agent: await bal(agentAta), recipient: await bal(recipientAta) };
const r = await sched.tick();
for (const i of r.items) {
  out(`payout      : ${i.key} ${i.amount} -> ${i.outcome}${i.signature ? `   ${i.signature}   ${link(i.signature)}` : ""}${i.vaultState ? `   vault ${i.vaultState}` : ""}${i.note ? `   (${i.note})` : ""}`);
  if (i.signature) sigs[i.key] = i.signature;
}
const by = Object.fromEntries(r.items.map((i) => [i.key, i]));
const afterTick = { agent: await bal(agentAta), recipient: await bal(recipientAta) };
// whatever the verdicts were, every payout that sits in a vault is cancelled, so the run leaves no tokens locked
for (const i of r.items) {
  if (i.outcome !== "in_vault") continue;
  const sig = await sched.cancel(i.key);
  sigs[`${i.key} cancel`] = sig;
  out(`cancel      : ${i.key}   ${sig}   ${link(sig)}`);
}
const end = { agent: await bal(agentAta), recipient: await bal(recipientAta) };
const checksOut: [string, boolean][] = [
  ["small: under the limit, the check said allow, paid directly", by["small#0"]?.outcome === "paid"],
  ["small: the recipient received 5 tokens", afterTick.recipient - before.recipient === 5n * UNIT],
  ["large: the check said review, the payout went into the vault", by["large#0"]?.outcome === "in_vault"],
  ["large: 1,000 tokens left the agent and did not reach the recipient", before.agent - afterTick.agent === 1005n * UNIT && afterTick.recipient - before.recipient === 5n * UNIT],
  ["large: the cancel returned the 1,000 tokens to the agent", end.agent - afterTick.agent === 1000n * UNIT && end.recipient === afterTick.recipient],
  ["over: refused by the agent's limit, nothing sent", by["over#0"]?.outcome === "over_payout_limit"],
  ["recipient checks made: 2 (the refused payout made none)", checks === 2],
];
for (const [name, ok] of checksOut) out(`${ok ? "ok    " : "FAILED"} ${name}`);
out(`status      : ${JSON.stringify(await sched.status())}`);
out(`signatures  : ${JSON.stringify(sigs)}`);
out(`files       : ${runDir} (decisions, ledger, vaults for ${stamp})`);
out(`label       : ${CHECK_PRICING_NOTE}`);
out(checksOut.every(([, ok]) => ok) ? "RESULT: all checks passed" : "RESULT: FAILED, read the lines above; the verdicts of the live check are in the decisions file");
process.exit(checksOut.every(([, ok]) => ok) ? 0 : 1);
