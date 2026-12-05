/** The local lookalike check (client/src/lookalike) run on the AGENT's own history: sender = the agent. */
import { checkLookalike, type CheckResult } from "../../../client/src/lookalike/check.ts";
import { SolanaReader } from "../../../client/src/lookalike/rpc.ts";

export type LookalikeChecker = (sender: string, recipient: string) => Promise<CheckResult>;

/** Reads the agent's recent signatures over a (devnet) RPC. Tests pass a recorded `reader` instead. */
export function makeLookalikeChecker(o: {
  rpcUrl?: string;
  maxSignatures?: number;
  reader?: Pick<SolanaReader, "signatures" | "transactions">;
}): LookalikeChecker {
  const reader = o.reader ?? new SolanaReader({ url: o.rpcUrl });
  return (sender, recipient) =>
    checkLookalike(sender, recipient, { reader, maxSignatures: o.maxSignatures ?? 200, cluster: "devnet" });
}

/** The parts of a CheckResult that go into the decision log (evidence txs included). */
export function lookalikeEvidence(r: CheckResult) {
  return {
    risk: r.risk,
    reasons: r.reasons,
    rule: r.rule,
    scanned: r.scanned,
    matches: r.matches,
    dustFromRecipient: r.dustFromRecipient,
    spoofedPaymentsToRecipient: r.spoofedPaymentsToRecipient,
    recipientPaidBefore: r.recipientPaidBefore.length,
  };
}
