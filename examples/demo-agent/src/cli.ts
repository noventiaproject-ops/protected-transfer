/**
 * CLI for the demo agent (devnet only).
 *
 *   node src/cli.ts pay     --config agent.config.json --signer-module ./signer.ts
 *   node src/cli.ts pay     --config agent.config.json --dry-run --from <agent address>     (checks + log, sends nothing)
 *   node src/cli.ts vaults  --config agent.config.json --from <agent address>               (read-only)
 *   node src/cli.ts cancel  <state> --config agent.config.json --signer-module ./signer.ts
 *   node src/cli.ts release <state> --config agent.config.json --signer-module ./signer.ts
 *   node src/cli.ts reclaim <state> --config agent.config.json --signer-module ./signer.ts
 *   extra recipients: --to <address>:<amount> (repeatable)
 *   no key: add --mock-check [--mock-decision allow|review|block] to `pay`. The recipient check is then a mock:
 *   no request is made, every recipient gets the one decision (default review), and every log line says so.
 *
 * Env: NOVENTIA_API_KEY (required for `pay` without --mock-check), NOVENTIA_API_BASE (optional, default the documented base).
 * The signer module is YOUR code: it must export `getSigner(): Promise<TransactionSigner>` (@solana/kit).
 * This CLI never creates, reads or stores a key itself, and refuses to send anything without that module.
 */
import { readFileSync } from "node:fs";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { parseArgs } from "node:util";
import { isAddress, type Address, type TransactionSigner } from "@solana/kit";
import { DemoAgent, fileVaultStore } from "./agent.ts";
import { KitDevnetChain } from "./chain.ts";
import { consoleSink, DecisionLog } from "./log.ts";
import { makeLookalikeChecker } from "./lookalike.ts";
import { HttpNoventiaClient, MOCK_CHECK_NOTE, MockNoventiaClient, redactString, type Decision } from "./noventia.ts";
import { DEFAULT_POLICY, type PolicyConfig } from "./policy.ts";

export interface AgentConfig {
  rpcUrl: string;
  mint: string;
  programId: string;
  reviewTimerSeconds?: number;
  reviewTimerMinutes?: number;
  noventia?: { baseUrl?: string; timeoutMs?: number };
  policy?: Partial<Omit<PolicyConfig, "lookalike">> & { lookalike?: Partial<PolicyConfig["lookalike"]> };
  /** A rule of the owner, in token units: a payment of this amount or more goes through the vault when the checks say allow. */
  vaultFromAmount?: string;
  lookalikeMaxSignatures?: number;
  createRecipientAta?: boolean;
  logFile?: string;
  vaultsFile?: string;
  recipients?: { address: string; amount: string }[];
}

export class UsageError extends Error {}

const SEND_COMMANDS = new Set(["pay", "cancel", "release", "reclaim"]);

/** Everything that can be refused without touching the network. Exported for tests. */
export function preflight(argv: string[], env: NodeJS.ProcessEnv) {
  const { values, positionals } = parseArgs({
    args: argv,
    allowPositionals: true,
    options: {
      config: { type: "string" },
      "signer-module": { type: "string" },
      "dry-run": { type: "boolean", default: false },
      from: { type: "string" },
      to: { type: "string", multiple: true },
      "mock-check": { type: "boolean", default: false },
      "mock-decision": { type: "string" },
    },
  });
  const [cmd, state] = positionals;
  if (!cmd || !["pay", "vaults", "cancel", "release", "reclaim"].includes(cmd)) throw new UsageError("usage: pay | vaults | cancel <state> | release <state> | reclaim <state>  (see README)");
  const dryRun = values["dry-run"] === true;
  const mockCheck = values["mock-check"] === true;
  const mockDecision = values["mock-decision"];
  if (mockDecision !== undefined && !mockCheck) throw new UsageError("--mock-decision needs --mock-check");
  if (mockDecision !== undefined && !["allow", "review", "block"].includes(mockDecision)) throw new UsageError("--mock-decision is allow, review or block");
  if (mockCheck && cmd !== "pay") throw new UsageError("--mock-check belongs to `pay`");
  const sends = SEND_COMMANDS.has(cmd) && !(cmd === "pay" && dryRun);
  if (sends && !values["signer-module"])
    throw new UsageError("refusing to run: no signer. Pass --signer-module <your module exporting getSigner()>; this demo never creates or loads a key itself (or use `pay --dry-run --from <address>`)");
  if (!sends && !values.from) throw new UsageError("--from <agent address> is required without a signer");
  if (values.from && !isAddress(values.from)) throw new UsageError("--from is not a valid address");
  if (cmd === "pay" && !mockCheck && !env.NOVENTIA_API_KEY)
    throw new UsageError("NOVENTIA_API_KEY is not set (the key is read from the environment only). To try this with no key, add --mock-check: the answer is then made up on this machine and labelled as a mock");
  if (["cancel", "release", "reclaim"].includes(cmd) && (!state || !isAddress(state))) throw new UsageError(`${cmd} needs a vault state address`);
  if (!values.config) throw new UsageError("--config <file> is required (copy config.example.json)");
  const cfg = JSON.parse(readFileSync(values.config, "utf8")) as AgentConfig;
  if (!isAddress(cfg.programId)) throw new UsageError("config.programId is not an address: set it to YOUR deployed protected_transfer_token program id");
  if (!isAddress(cfg.mint)) throw new UsageError("config.mint is not an address");
  if (/mainnet/i.test(cfg.rpcUrl ?? "")) throw new UsageError("refusing a mainnet RPC URL: devnet only");
  const extra = (values.to ?? []).map((s) => {
    const i = s.lastIndexOf(":");
    if (i <= 0) throw new UsageError(`--to ${s}: expected <address>:<amount>`);
    return { address: s.slice(0, i), amount: s.slice(i + 1) };
  });
  return { cmd, state: state as Address | undefined, dryRun, mockCheck, mockDecision: (mockDecision ?? "review") as Decision, sends, signerModule: values["signer-module"], from: values.from as Address | undefined, cfg, recipients: [...(cfg.recipients ?? []), ...extra] };
}

async function loadSigner(path: string): Promise<TransactionSigner> {
  const mod = (await import(pathToFileURL(resolve(path)).href)) as { getSigner?: () => Promise<TransactionSigner> };
  if (typeof mod.getSigner !== "function") throw new UsageError(`${path} does not export getSigner()`);
  const s = await mod.getSigner();
  if (!s || !isAddress(s.address)) throw new UsageError("getSigner() did not return a TransactionSigner");
  return s;
}

export async function main(argv: string[], env: NodeJS.ProcessEnv): Promise<number> {
  const key = env.NOVENTIA_API_KEY ?? "";
  const log = new DecisionLog(consoleSink(), [key]);
  try {
    const p = preflight(argv, env);
    const log2 = new DecisionLog(consoleSink(p.cfg.logFile), [key]);
    const payer = p.sends ? await loadSigner(p.signerModule!) : p.from!;
    const chain = new KitDevnetChain(p.cfg.rpcUrl);
    await chain.assertDevnet();
    const policy: PolicyConfig = {
      onCheckFailure: p.cfg.policy?.onCheckFailure ?? DEFAULT_POLICY.onCheckFailure,
      lookalike: { ...DEFAULT_POLICY.lookalike, ...(p.cfg.policy?.lookalike ?? {}) },
    };
    const agent = new DemoAgent({
      chain, payer, programId: p.cfg.programId as Address, mint: p.cfg.mint as Address, log: log2, policy, vaultFromAmount: p.cfg.vaultFromAmount,
      noventia: p.mockCheck
        ? new MockNoventiaClient(p.mockDecision)
        : p.cmd === "pay"
        ? new HttpNoventiaClient({ apiKey: key, baseUrl: p.cfg.noventia?.baseUrl ?? env.NOVENTIA_API_BASE, timeoutMs: p.cfg.noventia?.timeoutMs })
        : { checkRecipient: async () => ({ ok: false, failure: "network", message: "not used" }) },
      lookalike: makeLookalikeChecker({ rpcUrl: p.cfg.rpcUrl, maxSignatures: p.cfg.lookalikeMaxSignatures }),
      reviewTimerSeconds: p.cfg.reviewTimerSeconds, reviewTimerMinutes: p.cfg.reviewTimerMinutes, vaults: fileVaultStore(p.cfg.vaultsFile ?? "vaults.jsonl"),
      createRecipientAta: p.cfg.createRecipientAta, dryRun: p.dryRun,
    });
    if (p.mockCheck) log2.text(`${MOCK_CHECK_NOTE} Every recipient gets "${p.mockDecision}".`);
    if (p.cmd === "pay") {
      if (p.recipients.length === 0) throw new UsageError("no recipients (config.recipients or --to)");
      await agent.init();
      const rs = await agent.payAll(p.recipients);
      return rs.some((r) => r.status === "failed") ? 1 : 0;
    }
    if (p.cmd === "vaults") {
      log2.text(JSON.stringify(await agent.vaultStatus(), null, 2));
      return 0;
    }
    const op = p.cmd as "cancel" | "release" | "reclaim";
    await agent[op](p.state!);
    return 0;
  } catch (e) {
    log.text(`error: ${redactString(e instanceof Error ? e.message : String(e), [key])}`);
    return e instanceof UsageError ? 2 : 1;
  }
}

if (import.meta.url === pathToFileURL(process.argv[1] ?? "").href) {
  process.exitCode = await main(process.argv.slice(2), process.env);
}
