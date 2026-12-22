/**
 * CLI for scheduled payouts (devnet only). Run `tick` from a timer or a cron job.
 *
 *   node src/cli.ts tick   --config payouts.config.json --signer-module ./signer.ts
 *   node src/cli.ts tick   --config payouts.config.json --dry-run --from <agent address>   (checks + plan, sends nothing)
 *   node src/cli.ts status --config payouts.config.json --from <agent address>             (read-only)
 *   node src/cli.ts cancel <payout key> --config payouts.config.json --signer-module ./signer.ts
 *   node src/cli.ts retry  <payout key> --config payouts.config.json --from <agent address>
 *   node src/cli.ts pause | resume | log --config payouts.config.json --from <agent address>
 *   node src/cli.ts revoke --config payouts.config.json --signer-module ./signer.ts
 *   no key: add --mock-check [--mock-decision allow|review|block] to `tick`. The recipient check is then a mock:
 *   no request is made, every recipient gets the one decision (default review), and every log line says so.
 *
 * Env: NOVENTIA_API_KEY (required for `tick` without --mock-check), NOVENTIA_API_BASE (optional, default the documented base).
 * The signer module is your code: it exports `getSigner(): Promise<TransactionSigner>` (@solana/kit), as in
 * examples/demo-agent/signer.example.ts. This CLI creates, reads and stores no key.
 */
import { readFileSync } from "node:fs";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { parseArgs } from "node:util";
import { isAddress, type Address, type TransactionSigner } from "@solana/kit";
import { DemoAgent, fileVaultStore } from "../../demo-agent/src/agent.ts";
import { KitDevnetChain } from "../../demo-agent/src/chain.ts";
import { consoleSink, DecisionLog } from "../../demo-agent/src/log.ts";
import { makeLookalikeChecker } from "../../demo-agent/src/lookalike.ts";
import { HttpNoventiaClient, MOCK_CHECK_NOTE, MockNoventiaClient, redactString, type Decision } from "../../demo-agent/src/noventia.ts";
import { DEFAULT_POLICY, type PolicyConfig } from "../../demo-agent/src/policy.ts";
import { fileLedger, ScheduledPayouts, type Plan } from "./scheduler.ts";

export interface PayoutsConfig {
  rpcUrl: string;
  mint: string;
  /** The deployed protected_transfer_token program. */
  programId: string;
  /** How long a "review" payout stays cancellable in the vault, seconds (30..86400; default 300). */
  cancelWindowSeconds?: number;
  noventia?: {
    baseUrl?: string;
    timeoutMs?: number;
    headers?: Record<string, string>;
    /**
     * Devnet test runs: amount priced as USDC for the check, paid in a devnet test token. The check request names
     * this mint (e.g. the mainnet USDC mint) with the same amount in token units; the payment uses `mint`.
     */
    priceAs?: { mint: string; decimals: number };
  };
  policy?: Partial<Omit<PolicyConfig, "lookalike">> & { lookalike?: Partial<PolicyConfig["lookalike"]> };
  /** A rule of the owner, in token units: a payment of this amount or more goes through the vault when the checks say allow. */
  vaultFromAmount?: string;
  lookalikeMaxSignatures?: number;
  createRecipientAta?: boolean;
  logFile?: string;
  vaultsFile?: string;
  ledgerFile?: string;
  plan: Plan;
}

export class UsageError extends Error {}

const COMMANDS = ["tick", "status", "cancel", "retry", "pause", "resume", "revoke", "log"];

/** Everything that can be refused without touching the network. Exported for tests. */
export function preflight(argv: string[], env: NodeJS.ProcessEnv) {
  const { values, positionals } = parseArgs({
    args: argv,
    allowPositionals: true,
    options: { config: { type: "string" }, "signer-module": { type: "string" }, "dry-run": { type: "boolean", default: false }, from: { type: "string" }, "mock-check": { type: "boolean", default: false }, "mock-decision": { type: "string" } },
  });
  const [cmd, key] = positionals;
  if (!cmd || !COMMANDS.includes(cmd)) throw new UsageError("usage: tick | status | cancel <payout key> | retry <payout key> | pause | resume | revoke | log  (see README)");
  const dryRun = values["dry-run"] === true;
  const mockCheck = values["mock-check"] === true;
  const mockDecision = values["mock-decision"];
  if (mockDecision !== undefined && !mockCheck) throw new UsageError("--mock-decision needs --mock-check");
  if (mockDecision !== undefined && !["allow", "review", "block"].includes(mockDecision)) throw new UsageError("--mock-decision is allow, review or block");
  if (mockCheck && cmd !== "tick") throw new UsageError("--mock-check belongs to `tick`");
  const sends = cmd === "cancel" || cmd === "revoke" || (cmd === "tick" && !dryRun);
  if ((cmd === "cancel" || cmd === "retry") && !key) throw new UsageError(`${cmd} needs a payout key, e.g. contractor-anna#0`);
  if (sends && !values["signer-module"])
    throw new UsageError("refusing to run: no signer. Pass --signer-module <your module exporting getSigner()>, or use `tick --dry-run --from <address>`");
  if (!sends && !values.from) throw new UsageError("--from <agent address> is required without a signer");
  if (values.from && !isAddress(values.from)) throw new UsageError("--from is not a valid address");
  if (cmd === "tick" && !mockCheck && !env.NOVENTIA_API_KEY)
    throw new UsageError("NOVENTIA_API_KEY is not set (the key is read from the environment only). To try this with no key, add --mock-check: the answer is then made up on this machine and labelled as a mock");
  if (!values.config) throw new UsageError("--config <file> is required (copy config.example.json)");
  const cfg = JSON.parse(readFileSync(values.config, "utf8")) as PayoutsConfig;
  if (!isAddress(cfg.programId)) throw new UsageError("config.programId is not an address");
  if (!isAddress(cfg.mint)) throw new UsageError("config.mint is not an address");
  if (/mainnet/i.test(cfg.rpcUrl ?? "")) throw new UsageError("refusing a mainnet RPC URL: devnet only");
  const pa = cfg.noventia?.priceAs;
  if (pa !== undefined && (!isAddress(pa.mint) || !Number.isInteger(pa.decimals) || pa.decimals < 0 || pa.decimals > 18)) throw new UsageError("config.noventia.priceAs needs a mint address and decimals 0..18");
  if (!cfg.plan || !cfg.plan.limit || !Array.isArray(cfg.plan.payouts)) throw new UsageError("config.plan needs a limit and a payouts list");
  return { cmd, key, dryRun, mockCheck, mockDecision: (mockDecision ?? "review") as Decision, sends, signerModule: values["signer-module"], from: values.from as Address | undefined, cfg };
}

async function loadSigner(path: string): Promise<TransactionSigner> {
  const mod = (await import(pathToFileURL(resolve(path)).href)) as { getSigner?: () => Promise<TransactionSigner> };
  if (typeof mod.getSigner !== "function") throw new UsageError(`${path} does not export getSigner()`);
  const s = await mod.getSigner();
  if (!s || !isAddress(s.address)) throw new UsageError("getSigner() did not return a TransactionSigner");
  return s;
}

export async function main(argv: string[], env: NodeJS.ProcessEnv): Promise<number> {
  const apiKey = env.NOVENTIA_API_KEY ?? "";
  const early = new DecisionLog(consoleSink(), [apiKey]);
  try {
    const p = preflight(argv, env);
    const log = new DecisionLog(consoleSink(p.cfg.logFile), [apiKey]);
    const payer = p.sends ? await loadSigner(p.signerModule!) : p.from!;
    const chain = new KitDevnetChain(p.cfg.rpcUrl);
    await chain.assertDevnet();
    const policy: PolicyConfig = {
      onCheckFailure: p.cfg.policy?.onCheckFailure ?? DEFAULT_POLICY.onCheckFailure,
      lookalike: { ...DEFAULT_POLICY.lookalike, ...(p.cfg.policy?.lookalike ?? {}) },
    };
    const agent = new DemoAgent({
      chain, payer, programId: p.cfg.programId as Address, mint: p.cfg.mint as Address, log, policy, vaultFromAmount: p.cfg.vaultFromAmount,
      noventia: p.mockCheck
        ? new MockNoventiaClient(p.mockDecision)
        : p.cmd === "tick"
        ? new HttpNoventiaClient({ apiKey, baseUrl: p.cfg.noventia?.baseUrl ?? env.NOVENTIA_API_BASE, timeoutMs: p.cfg.noventia?.timeoutMs, headers: p.cfg.noventia?.headers })
        : { checkRecipient: async () => ({ ok: false, failure: "network", message: "not used" }) },
      lookalike: makeLookalikeChecker({ rpcUrl: p.cfg.rpcUrl, maxSignatures: p.cfg.lookalikeMaxSignatures }),
      reviewTimerSeconds: p.cfg.cancelWindowSeconds ?? 300, vaults: fileVaultStore(p.cfg.vaultsFile ?? "vaults.jsonl"),
      createRecipientAta: p.cfg.createRecipientAta, dryRun: p.dryRun,
      checkPricing: p.cfg.noventia?.priceAs ? { mint: p.cfg.noventia.priceAs.mint as Address, decimals: p.cfg.noventia.priceAs.decimals } : undefined,
    });
    const sched = new ScheduledPayouts({ agent, plan: p.cfg.plan, ledger: fileLedger(p.cfg.ledgerFile ?? "ledger.jsonl") });
    if (p.mockCheck) log.text(`${MOCK_CHECK_NOTE} Every recipient gets "${p.mockDecision}".`);
    if (p.cmd === "tick") {
      const r = await sched.tick();
      log.text(JSON.stringify(r, null, 2));
      return r.items.some((i) => i.outcome === "failed" || i.outcome === "unknown_outcome") ? 1 : 0;
    }
    if (p.cmd === "status") log.text(JSON.stringify(await sched.status(), null, 2));
    else if (p.cmd === "cancel") log.text(`cancelled ${p.key}: tx ${await sched.cancel(p.key!)}`);
    else if (p.cmd === "pause") {
      await sched.pause();
      log.text("the agent is paused: ticks do nothing until `resume`");
    } else if (p.cmd === "resume") {
      await sched.resume();
      log.text("the agent works again from the next tick");
    } else if (p.cmd === "revoke") log.text(JSON.stringify(await sched.revoke(), null, 2));
    else if (p.cmd === "log") log.text(JSON.stringify(await sched.actions(), null, 2));
    else {
      await sched.retry(p.key!);
      log.text(`${p.key} will be tried again on the next tick`);
    }
    return 0;
  } catch (e) {
    early.text(`error: ${redactString(e instanceof Error ? e.message : String(e), [apiKey])}`);
    return e instanceof UsageError ? 2 : 1;
  }
}

if (import.meta.url === pathToFileURL(process.argv[1] ?? "").href) {
  process.exitCode = await main(process.argv.slice(2), process.env);
}
