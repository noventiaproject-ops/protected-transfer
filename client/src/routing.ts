/**
 * Off-chain routing: a Noventia recipient-check verdict to a transfer path.
 * The program does not see the verdict or this helper.
 */
export type CheckVerdict = "allow" | "review" | "block";
export type TransferPath = "direct" | "vault" | "block";

/**
 * Where a payment goes, from the Noventia recipient-check verdict and its completeness flag.
 *
 * - `allow` with `completeness === true` (a complete read): a direct transfer.
 * - `review` (a new or lookalike recipient): a vault, using the SDK timer.
 * - `allow` when completeness is not exactly `true` (false, missing, or another value): a vault, same as `review`.
 * - `block`: no payment. A wallet may still offer a Send anyway control.
 *
 * Unknown `verdict` values throw `RangeError`.
 */
export function chooseTransferPath(verdict: CheckVerdict, completeness: unknown): TransferPath {
  if (verdict === "block") return "block";
  if (verdict === "review") return "vault";
  if (verdict === "allow") return completeness === true ? "direct" : "vault";
  throw new RangeError(`verdict must be allow, review or block, got ${JSON.stringify(verdict)}`);
}
