#!/usr/bin/env node
// Usage: node src/lookalike/cli.ts <sender> <recipient> [--prefix 3] [--suffix 3] [--max 200] [--before SIG] [--rpc URL] [--cluster devnet]
import { checkLookalike } from "./check.ts";

const args = process.argv.slice(2);
const pos = args.filter((a, i) => !a.startsWith("--") && !(args[i - 1] ?? "").startsWith("--"));
const flag = (n: string) => { const i = args.indexOf(`--${n}`); return i >= 0 ? args[i + 1] : undefined; };
if (pos.length !== 2) {
  console.error("usage: cli.ts <sender> <recipient> [--prefix N] [--suffix N] [--max N] [--before SIG] [--rpc URL] [--cluster mainnet-beta|devnet|testnet]");
  process.exit(2);
}
const res = await checkLookalike(pos[0], pos[1], {
  rule: { prefix: Number(flag("prefix") ?? 3), suffix: Number(flag("suffix") ?? 3) },
  maxSignatures: Number(flag("max") ?? 200),
  before: flag("before"),
  cluster: (flag("cluster") as any) ?? "mainnet-beta",
  rpc: { url: flag("rpc") },
});
console.log(JSON.stringify(res, null, 2));
process.exit(res.risk === "high" ? 3 : res.risk === "medium" ? 1 : 0);
