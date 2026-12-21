/**
 * One scripted run of the scheduled payouts template: on devnet with the live recipient check, or on devnet or a
 * test validator on your machine with a mock check and no API key.
 *
 * It shows three payouts from one plan:
 *   small  1 USDC   under the owner's rule                expected: allow  -> paid directly
 *   large  5 USDC   the owner's rule: 5 or more by vault  expected: allow, raised to review -> into the vault -> the owner cancels
 *   over   20 USDC  above the limit per payout            expected: refused by the agent, no check made
 *
 * The paid token is devnet USDC. The token vault program on devnet takes listed mints only, and devnet USDC is on
 * its list. The check reads mainnet, so the check request names the mainnet USDC mint with the same amount in
 * token units, and the payment uses the devnet USDC mint.
 *
 *   dry run (default), no key file and no API key are read:
 *     AGENT=<agent address> node scripts/devnet-run.ts
 *   live:
 *     NOVENTIA_API_KEY=... DEMO_KEYPAIR_PATH=<agent wallet file> node scripts/devnet-run.ts --send
 *   live with no API key (MOCK CHECK: every verdict is a made-up allow, no request to Noventia):
 *     DEMO_KEYPAIR_PATH=<agent wallet file> node scripts/devnet-run.ts --send --mock-check
 *
 * Env: DEVNET_RPC (default the public devnet RPC; a test validator on your machine is accepted, for example
 * http://127.0.0.1:8899), RUN_MINT (a classic SPL Token mint with 6 decimals; default devnet USDC; on a test
 * validator, a test mint of your own that the program there lists), RUN_RECIPIENT, NOVENTIA_API_BASE, RUN_DIR (where a
 * live run writes its decisions, ledger and vaults files; default runs/ inside this example, kept out of git).
 * The agent needs 6 tokens of the mint. Devnet USDC comes from Circle's faucet, https://faucet.circle.com
 * (choose Solana Devnet and paste the agent's address). On a test validator the script mints what is missing when
 * the agent is the mint authority: ../demo-agent/scripts/make-test-mint.ts makes such a mint and lists it.
 *
 * The dry run reads devnet, runs the lookalike check on the agent's devnet history, probes the check endpoint
 * with no key (HTTP 401 is the expected answer), uses ASSUMED verdicts in place of the live check, and simulates
 * the transactions that can be simulated before anything exists on chain. It sends nothing.
 */
import { mkdirSync, readFileSync, statSync } from "node:fs";
import { join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import {
  appendTransactionMessageInstructions, compileTransaction, createKeyPairSignerFromBytes, createSolanaRpc, createTransactionMessage,
  getAddressDecoder, getBase64EncodedWireTransaction, isAddress, pipe, setTransactionMessageFeePayer, setTransactionMessageLifetimeUsingBlockhash,
  type Address, type Instruction, type TransactionSigner,
} from "@solana/kit";
import {
  TOKEN_PROGRAM_ADDRESS, findAssociatedTokenAddress, findTokenStateAddress, getCreateAssociatedTokenAccountIdempotentInstruction,
  fetchMintList, getCreateVaultTokenAccountInstruction, getTokenCreateInstruction, getTokenStateRent,
} from "../../../client/src/token/index.ts";
import { CHECK_PRICING_NOTE, DemoAgent, fileVaultStore, memoryVaultStore } from "../../demo-agent/src/agent.ts";
import { KitDevnetChain } from "../../demo-agent/src/chain.ts";
import { consoleSink, DecisionLog } from "../../demo-agent/src/log.ts";
import { makeLookalikeChecker } from "../../demo-agent/src/lookalike.ts";
import { DOCUMENTED_BASE, HttpNoventiaClient, type CheckOutcome, type NoventiaCheckClient } from "../../demo-agent/src/noventia.ts";
import { getMintToInstruction, getTransferCheckedInstruction } from "../../demo-agent/src/spl.ts";
import { fileLedger, memoryLedger, ScheduledPayouts, type Plan } from "../src/scheduler.ts";

const RPC = process.env.DEVNET_RPC ?? "https://api.devnet.solana.com";
const CHECK_BASE = process.env.NOVENTIA_API_BASE ?? DOCUMENTED_BASE; // override with NOVENTIA_API_BASE
const PROGRAM = "8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo" as Address; // token vault, devnet
const DEVNET_USDC = "4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU"; // Circle's USDC on Solana devnet, 6 decimals
const FAUCET = "https://faucet.circle.com";
const MINT = (process.env.RUN_MINT ?? DEVNET_USDC) as Address;
const USDC_MAINNET = "EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v" as Address; // named in the check request for pricing
const RECIPIENT = (process.env.RUN_RECIPIENT ?? "8515XnFqwJfJ2K3Hid36HCp7coYd8VzAUtnXJkgJZmDD") as Address;
/** Extra request headers for the check, as JSON in NOVENTIA_API_HEADERS (optional). */
const EXTRA: Record<string, string> = process.env.NOVENTIA_API_HEADERS ? JSON.parse(process.env.NOVENTIA_API_HEADERS) : {};
const DEC = 6;
const UNIT = 10n ** BigInt(DEC);
const SMALL = "1", LARGE = "5", OVER = "20";
const VAULT_FROM = "5"; // the owner's rule: a payout of 5 or more goes through the vault
const NEED = (1n + 5n) * UNIT;
const LIMIT = { perPayout: "10", perPeriod: "15", periodSeconds: 3600 };
const CANCEL_WINDOW = 300;
const send = process.argv.includes("--send");
const mock = process.argv.includes("--mock-check");
const out = (s: string) => console.log(s);
let cluster: "devnet" | "local" = "devnet";
const link = (sig: string) => `https://explorer.solana.com/tx/${sig}?cluster=${cluster === "devnet" ? "devnet" : `custom&customUrl=${encodeURIComponent(RPC)}`}`;
/** Ends the run with an explanation and no stack trace. */
function stop(lines: string[]): never {
  for (const l of lines) out(l);
  process.exit(1);
}

async function fileSigner(): Promise<TransactionSigner> {
  const p = process.env.DEMO_KEYPAIR_PATH;
  if (!p) throw new Error("set DEMO_KEYPAIR_PATH to the agent's devnet wallet file");
  if (!statSync(p).isFile()) throw new Error("DEMO_KEYPAIR_PATH does not name a file");
  const raw: unknown = JSON.parse(readFileSync(p, "utf8"));
  if (!Array.isArray(raw) || raw.length !== 64) throw new Error("DEMO_KEYPAIR_PATH is not a Solana CLI keypair file");
  const bytes = new Uint8Array(raw as number[]);
  try { return await createKeyPairSignerFromBytes(bytes); } finally { bytes.fill(0); }
}
if (/mainnet/i.test(RPC)) throw new Error("refusing a mainnet RPC URL: devnet only");
if (!isAddress(MINT)) stop(["RUN_MINT is not an address."]);
const apiKey = send && !mock ? process.env.NOVENTIA_API_KEY ?? "" : "";
if (send && !mock && !apiKey) stop(["NOVENTIA_API_KEY is not set, so the live check cannot be asked. Nothing was sent.", "To run with no key add --mock-check: the verdicts are then made up on this machine and every line says so."]);
const payer: Address | TransactionSigner = send ? await fileSigner() : ((process.env.AGENT ?? "") as Address);
const agentAddr = typeof payer === "string" ? payer : payer.address;
if (!isAddress(agentAddr)) stop(["Dry run: set AGENT to the agent's public address, for example AGENT=<address> node scripts/devnet-run.ts"]);

const chain = new KitDevnetChain(RPC);
await chain.assertDevnet();
cluster = chain.cluster ?? "devnet";
const rpc = createSolanaRpc(RPC);
const pause = () => new Promise((r) => setTimeout(r, 600));
out(`mode        : ${send ? "LIVE, transactions are sent to the cluster named below" : "DRY RUN, nothing is sent, no key file and no API key are read"}`);
out(`cluster     : ${cluster === "devnet" ? "devnet (genesis hash matches)" : `test validator on this machine (${RPC})`}`);
out(`agent       : ${agentAddr}`);
out(`recipient   : ${RECIPIENT}`);
out(`paid token  : ${MINT === DEVNET_USDC ? "devnet USDC" : "mint"} ${MINT}`);
out(`check       : ${mock ? "MOCK CHECK, no request to Noventia: every verdict is an allow made up on this machine" : `${CHECK_BASE}/recipient`}`);
out(`pricing     : ${CHECK_PRICING_NOTE} (check request names ${USDC_MAINNET})`);
out(`own rule    : a payout of ${VAULT_FROM} or more goes through the vault`);
out(`limit       : ${LIMIT.perPayout} per payout, ${LIMIT.perPeriod} per ${LIMIT.periodSeconds} s; cancel window ${CANCEL_WINDOW} s`);

// ---- the mint, the agent's token account and balance. The agent mints what is missing when it is the mint authority.
const mintInfo = (await chain.rpc.getAccountInfo(MINT, { encoding: "base64" }).send()).value;
const ownMint = cluster === "local"
  ? "On a test validator make a test mint of your own and pass it as RUN_MINT:  KEYPAIR_PATH=<agent wallet file> node ../demo-agent/scripts/make-test-mint.ts   (add RPC_URL=<this RPC> when it is not http://127.0.0.1:8899)"
  : `On devnet use devnet USDC (leave RUN_MINT out) and get test USDC for the agent at ${FAUCET} (Solana Devnet).`;
if (!mintInfo) stop([`NOT ready: the mint ${MINT} does not exist on this cluster.${MINT === DEVNET_USDC && cluster === "local" ? " It is devnet USDC; a test validator starts without it." : ""}`, ownMint, "Nothing was sent."]);
const mintData = Uint8Array.from(Buffer.from(mintInfo.data[0], "base64"));
if (mintInfo.owner !== TOKEN_PROGRAM_ADDRESS || mintData.length !== 82) stop([`NOT ready: ${MINT} is not a classic SPL Token mint.`, "Nothing was sent."]);
if (mintData[44] !== DEC) stop([`NOT ready: the mint ${MINT} has ${mintData[44]} decimals; this run needs a mint with ${DEC}.`, ownMint, "Nothing was sent."]);
const listed = await fetchMintList(chain.rpc, PROGRAM);
const entry = listed.find((m) => m.mint === MINT);
out(`mint list   : ${listed.length === 0 ? "the program lists no mint on this cluster" : listed.map((m) => `${m.mint} up to ${m.cap} base units`).join("; ")}`);
if (!entry) stop([`NOT ready: the token vault program on this cluster does not take the mint ${MINT}. A create with it is refused.`, ownMint, "Nothing was sent."]);
if (entry.cap < 5n * UNIT) stop([`NOT ready: one vault of ${MINT} holds ${entry.cap} base units or less here, and the run locks ${5n * UNIT}.`, "Nothing was sent."]);
const mintAuthority = new DataView(mintData.buffer).getUint32(0, true) === 1 ? getAddressDecoder().decode(mintData.subarray(4, 36)) : null;
const agentAta = await findAssociatedTokenAddress({ owner: agentAddr, mint: MINT });
const ataExists = (await chain.rpc.getAccountInfo(agentAta, { encoding: "base64" }).send()).value !== null;
const bal = async (ta: Address): Promise<bigint> => {
  await pause();
  const r = await rpc.getTokenAccountBalance(ta, { commitment: "confirmed" }).send().catch(() => null);
  return r ? BigInt(r.value.amount) : 0n;
};
const have = await bal(agentAta);
const missing = have >= NEED ? 0n : NEED - have;
out(`agent holds : ${have} base units${ataExists ? "" : " (the agent has no token account for this mint yet)"}; the run needs ${NEED}; to mint first: ${missing}`);
if (missing > 0n && mintAuthority !== agentAddr) {
  stop([
    `NOT ready: the agent needs ${missing} more base units of ${MINT === DEVNET_USDC ? "devnet USDC" : "the mint"}.`,
    MINT === DEVNET_USDC
      ? `Get test USDC at ${FAUCET}: choose Solana Devnet and paste the agent's address, ${agentAddr}. Then run this again.`
      : `Only the mint authority can mint, and the mint authority of ${MINT} is ${mintAuthority ?? "nobody (minting is closed)"}. This agent is another address.`,
    ...(MINT === DEVNET_USDC ? [] : [ownMint]),
    "Nothing was sent.",
  ]);
}
// what has to happen before the payouts: the agent's token account (when missing) and the mint of the missing tokens
const mintIx: Instruction[] = [];
if (!ataExists) mintIx.push(await getCreateAssociatedTokenAccountIdempotentInstruction({ payer, owner: agentAddr, mint: MINT }));
if (missing > 0n) mintIx.push(getMintToInstruction({ mint: MINT, destination: agentAta, authority: payer, amount: missing }));
if (mintIx.length > 0) out(`before pay  : ${ataExists ? "" : "create the agent's token account; "}${missing > 0n ? `mint ${missing} base units` : ""}`);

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

/** Dry run and --mock-check: verdicts ASSUMED from the documented rule, so the paths can be run with no API key. */
let checks = 0;
const assumed: NoventiaCheckClient = {
  checkRecipient: async (req): Promise<CheckOutcome> => {
    checks++;
    const d = "allow";
    return { ok: true, decision: d, complete: true, reasons: [{ code: "ASSUMED_no_warnings", decision: d, text: mock ? "MOCK CHECK: made up on this machine, no request was made to Noventia" : "dry run: assumed, the live check was not called" }], raw: { assumed: true, mock } };
  },
};
const countingFetch: typeof fetch = async (input, init) => {
  checks++;
  return fetch(input, init);
};

// The files of a live run stay inside this example, in runs/ (kept out of git), whatever folder the script is started from.
const runDir = process.env.RUN_DIR ? resolve(process.env.RUN_DIR) : fileURLToPath(new URL("../runs", import.meta.url));
if (send) mkdirSync(runDir, { recursive: true });
const stamp = new Date().toISOString().replace(/[:.]/g, "-");
const log = new DecisionLog(consoleSink(send ? join(runDir, `decisions-${stamp}.jsonl`) : undefined), [apiKey]);
const agent = new DemoAgent({
  chain, payer, programId: PROGRAM, mint: MINT, log,
  noventia: send && !mock ? new HttpNoventiaClient({ apiKey, baseUrl: CHECK_BASE, timeoutMs: 20_000, headers: EXTRA, fetchImpl: countingFetch }) : assumed,
  lookalike: makeLookalikeChecker({ rpcUrl: RPC, maxSignatures: 25 }),
  reviewTimerSeconds: CANCEL_WINDOW, vaults: send ? fileVaultStore(join(runDir, `vaults-${stamp}.jsonl`)) : memoryVaultStore(),
  dryRun: !send, checkPricing: { mint: USDC_MAINNET, decimals: DEC }, vaultFromAmount: VAULT_FROM,
});
const sched = new ScheduledPayouts({ agent, plan, ledger: send ? fileLedger(join(runDir, `ledger-${stamp}.jsonl`)) : memoryLedger() });

if (!send) {
  // 1. the check endpoint answers; with no key the expected answer is 401
  const probe = await fetch(`${CHECK_BASE}/recipient`, { method: "POST", headers: { "content-type": "application/json", ...EXTRA }, body: "{}" }).then((r) => r.status).catch((e) => `unreachable: ${e instanceof Error ? e.message : e}`);
  out(`check probe : HTTP ${probe} with no key (401 is expected)`);
  // 2. the plan through the agent: live lookalike check, ASSUMED verdicts, limit logic
  let planOk = true;
  if (!ataExists) out("plan        : not run. The agent has no token account for this mint yet, and the plan reads it. The live run creates the account first.");
  else {
    const r = await sched.tick();
    for (const i of r.items) out(`plan        : ${i.key} ${i.amount} -> ${i.outcome}${i.note ? ` (${i.note})` : ""}`);
    const got = Object.fromEntries(r.items.map((i) => [i.key, `${i.outcome} ${i.note ?? ""}`]));
    planOk = /planned allow -> direct/.test(got["small#0"] ?? "") && /planned review -> vault/.test(got["large#0"] ?? "") && /^over_payout_limit/.test(got["over#0"] ?? "");
    out(`plan check  : ${planOk ? "ok, as expected with the assumed verdicts" : "DIFFERS from the expected plan, read the lines above"}; recipient checks that the live run will make: ${checks}`);
  }
  // 3. the transactions that can be simulated today
  const recipientAta = await getCreateAssociatedTokenAccountIdempotentInstruction({ payer: agentAddr, owner: RECIPIENT, mint: MINT });
  const simA = mintIx.length > 0 ? await simulate("what the live run sends before the payouts (see the line 'before pay')", mintIx) : true;
  const simB = await simulate("small: direct transfer of 1 token", [...mintIx, recipientAta, getTransferCheckedInstruction({ source: agentAta, mint: MINT, destination: recipientAta.tokenAccount, authority: agentAddr, amount: 1n * UNIT, decimals: DEC })]);
  const nonce = now % 4_000_000_000;
  const [state] = await findTokenStateAddress({ programId: PROGRAM, sender: agentAddr, nonce });
  const vix = await getCreateVaultTokenAccountInstruction({ programId: PROGRAM, payer: agentAddr, sender: agentAddr, nonce, mint: MINT });
  const cix = await getTokenCreateInstruction({ programId: PROGRAM, sender: agentAddr, recipient: RECIPIENT, mint: MINT, senderTokenAccount: agentAta, nonce, amount: 5n * UNIT, delaySeconds: BigInt(CANCEL_WINDOW), rentLamports: await getTokenStateRent(chain.rpc) });
  const simC = await simulate(`large: vault create of 5 tokens (state ${state})`, [...mintIx, vix, cix]);
  out("not simulated: the cancel of the large payout. It needs the vault that the live run creates.");
  const ok = planOk && simA && simB && simC && probe === 401;
  out(ok ? "DRY RUN RESULT: ready. Nothing was sent." : "DRY RUN RESULT: NOT ready, see above. Nothing was sent.");
  process.exit(ok ? 0 : 1);
}

// ---- live
const sigs: Record<string, string> = {};
if (mintIx.length > 0) {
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
  [`small: under the limit, the ${mock ? "MOCK check" : "check"} said allow, paid directly`, by["small#0"]?.outcome === "paid"],
  ["small: the recipient received 1 token", afterTick.recipient - before.recipient === 1n * UNIT],
  [`large: the ${mock ? "MOCK check" : "check"} said allow, the owner's rule raised it to review, the payout went into the vault`, by["large#0"]?.outcome === "in_vault"],
  ["large: 5 tokens left the agent and did not reach the recipient", before.agent - afterTick.agent === 6n * UNIT && afterTick.recipient - before.recipient === 1n * UNIT],
  ["large: the cancel returned the 5 tokens to the agent", end.agent - afterTick.agent === 5n * UNIT && end.recipient === afterTick.recipient],
  ["over: refused by the agent's limit, nothing sent", by["over#0"]?.outcome === "over_payout_limit"],
  ["recipient checks made: 2 (the refused payout made none)", checks === 2],
];
for (const [name, ok] of checksOut) out(`${ok ? "ok    " : "FAILED"} ${name}`);
out(`status      : ${JSON.stringify(await sched.status())}`);
out(`signatures  : ${JSON.stringify(sigs)}`);
out(`files       : ${runDir} (decisions, ledger, vaults for ${stamp})`);
out(`label       : ${CHECK_PRICING_NOTE}`);
if (mock) out("note        : MOCK CHECK run. The verdicts were made up on this machine; no recipient was checked.");
out(checksOut.every(([, ok]) => ok) ? "RESULT: all checks passed" : "RESULT: FAILED, read the lines above; the verdicts of the check are in the decisions file");
process.exit(checksOut.every(([, ok]) => ok) ? 0 : 1);
