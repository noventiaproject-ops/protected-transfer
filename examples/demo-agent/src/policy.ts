/**
 * How the Noventia verdict and the local lookalike check combine into one action.
 *
 *   1. Start from the Noventia decision as returned (allow / review / block).
 *      An `allow` whose `verdict.complete` is not exactly `true` (false, missing or not a boolean) is treated
 *      as `review`. https://noventia.xyz/developers ("The verdict") says that with `complete: false` the
 *      decision is `review` or `block`. This branch covers an `allow` that still arrives that way, or with
 *      `complete` missing. block / review stay.
 *      If the check failed (timeout, network, HTTP error, malformed answer), use `onCheckFailure`:
 *      "skip" (default: no payment) or "review" (pay only through the vault).
 *   2. Apply the lookalike finding on the agent's own history. Each risk level maps to a rule:
 *        "none"     nothing changes
 *        "toReview" allow -> review (review and block stay)
 *        "oneStep"  allow -> review, review -> block
 *        "block"    anything -> block
 *      Defaults: high = "oneStep", medium = "toReview", lookalike check failed = "toReview",
 *      nothing found in a scan that stopped at its limit = "toReview".
 *   3. Never lower a decision: escalation only goes up (block > review > allow), and a failed check that
 *      resolves to "skip" stays "skip" whatever the lookalike says.
 *   4. Path from `chooseTransferPath`: allow with a complete read -> direct TransferChecked; review or an allow without a complete read -> token vault; block / skip -> nothing.
 */
import { chooseTransferPath } from "../../../client/src/routing.ts";
import type { CheckOutcome, Decision } from "./noventia.ts";

export type Escalation = "none" | "toReview" | "oneStep" | "block";
/** "incomplete": the scan found nothing, and it stopped at its limit, so older history was not read. */
export type LookalikeRisk = "high" | "medium" | "none" | "incomplete" | "error";
export type FinalDecision = Decision | "skip";
export type Action = "direct" | "vault" | "none";

export interface PolicyConfig {
  onCheckFailure: "skip" | "review";
  lookalike: { high: Escalation; medium: Escalation; onFailure: Escalation; incomplete?: Escalation };
}

export const DEFAULT_POLICY: PolicyConfig = {
  onCheckFailure: "skip",
  lookalike: { high: "oneStep", medium: "toReview", onFailure: "toReview", incomplete: "toReview" },
};

const RANK: Record<Decision, number> = { allow: 0, review: 1, block: 2 };

export function escalate(d: Decision, e: Escalation): Decision {
  switch (e) {
    case "none": return d;
    case "toReview": return d === "allow" ? "review" : d;
    case "oneStep": return d === "allow" ? "review" : "block";
    case "block": return "block";
  }
}

export interface PolicyResult {
  /** Decision before the lookalike step (Noventia's, or the failure fallback). */
  base: FinalDecision;
  /** Which lookalike rule applied ("none" if it changed nothing). */
  escalation: Escalation;
  final: FinalDecision;
  action: Action;
  why: string[];
}

export function decide(noventia: CheckOutcome, lookalikeRisk: LookalikeRisk, cfg: PolicyConfig = DEFAULT_POLICY): PolicyResult {
  const why: string[] = [];
  let base: FinalDecision;
  if (noventia.ok) {
    const path = chooseTransferPath(noventia.decision, noventia.complete);
    base = path === "direct" ? "allow" : path === "vault" ? "review" : "block";
    why.push(`noventia: ${noventia.decision} (${noventia.reasons.map((r) => r.code).join(", ")})`);
    if (noventia.decision === "allow" && path === "vault") {
      why.push(`incomplete verdict: allow with complete=${noventia.complete === null ? "missing" : String(noventia.complete)} -> review`);
    }
  } else {
    base = cfg.onCheckFailure === "review" ? "review" : "skip";
    why.push(`noventia check failed (${noventia.failure}); onCheckFailure=${cfg.onCheckFailure} -> ${base}`);
  }
  const rule: Escalation =
    lookalikeRisk === "high" ? cfg.lookalike.high
    : lookalikeRisk === "medium" ? cfg.lookalike.medium
    : lookalikeRisk === "error" ? cfg.lookalike.onFailure
    : lookalikeRisk === "incomplete" ? cfg.lookalike.incomplete ?? "toReview"
    : "none";
  let final: FinalDecision = base;
  if (base !== "skip") {
    const up = escalate(base, rule);
    if (RANK[up] < RANK[base]) throw new Error("policy must never lower a decision");
    final = up;
  }
  if (final !== base) why.push(`lookalike ${lookalikeRisk}: rule ${rule} -> ${final}`);
  const path = final === "skip" ? "block" as const : chooseTransferPath(final, true);
  const action: Action = path === "direct" ? "direct" : path === "vault" ? "vault" : "none";
  return { base, escalation: final === base ? "none" : rule, final, action, why };
}
