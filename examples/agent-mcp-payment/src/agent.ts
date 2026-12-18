// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
/**
 * The agent's two decisions, with no key and no network of its own: ask for a payment through a vault and
 * decide whether the answer may be signed; ask for the cancel of a vault and decide the same.
 */
import { getBase64Encoder, type Address } from "@solana/kit";
import { checkCancel, checkCreate, parseLegacyTransaction, type VaultPrograms } from "./inspect.ts";
import type { McpClient } from "./mcp.ts";

export interface PaymentRequest {
  payer: Address; recipient: Address; amount: bigint; timerSeconds: number; mint: Address | null;
  /** Pay through the vault on allow as well. Left out, an allowed recipient is paid directly. */
  alwaysVault?: boolean;
}

export type Plan =
  /** The recipient check said block: the service built no transaction and the agent pays nothing. */
  | { status: "blocked"; verdict: string; text: string }
  /** The recipient check said allow: the agent pays the recipient directly, with a transfer of its own. No vault. */
  | { status: "direct"; verdict: string; text: string }
  /** A transaction came back and it is not the one that was asked for. Nothing is signed. */
  | { status: "refused"; verdict: string; text: string; problems: string[] }
  /** The transaction is the asked one. `wire` is unsigned: the signer's step comes next. */
  | { status: "ready"; verdict: string; text: string; vault: Address; wire: Uint8Array; lastValidBlockHeight: number | null };

type Obj = Record<string, unknown>;
const obj = (v: unknown): Obj => (v !== null && typeof v === "object" ? (v as Obj) : {});
const verdictOf = (v: unknown): string => {
  const o = obj(v);
  return typeof v === "string" ? v : String(o["verdict"] ?? o["decision"] ?? o["value"] ?? "unknown");
};

export async function planPayment(mcp: McpClient, req: PaymentRequest, programs: VaultPrograms): Promise<Plan> {
  const args: Record<string, unknown> = { payer: req.payer, recipient: req.recipient, amount: req.amount.toString(), timer_seconds: req.timerSeconds };
  if (req.mint !== null) args["mint"] = req.mint;
  const answer = await mcp.call("prepare_protected_payment", args);
  const data = obj(answer.data);
  const verdict = verdictOf(data["verdict"]);
  const transaction = obj(data["transaction"]);
  const vault = obj(data["vault"]);
  if (data["prepared"] !== true || typeof transaction["base64"] !== "string" || typeof vault["address"] !== "string") {
    return { status: "blocked", verdict, text: answer.text };
  }
  // Allow: the vault transaction in the answer is left unused unless the caller asked for the vault on every payment.
  if (verdict === "allow" && req.alwaysVault !== true) return { status: "direct", verdict, text: answer.text };
  const wire = Uint8Array.from(getBase64Encoder().encode(transaction["base64"]));
  let problems: string[];
  try {
    problems = checkCreate(parseLegacyTransaction(wire), {
      payer: req.payer, recipient: req.recipient, amount: req.amount, timerSeconds: BigInt(req.timerSeconds), mint: req.mint,
      vault: vault["address"] as Address, programs,
    });
  } catch (e) {
    problems = [(e as Error).message];
  }
  if (problems.length > 0) return { status: "refused", verdict, text: answer.text, problems };
  const height = transaction["lastValidBlockHeight"];
  return { status: "ready", verdict, text: answer.text, vault: vault["address"] as Address, wire, lastValidBlockHeight: typeof height === "number" ? height : null };
}

export type CancelPlan =
  | { status: "refused"; text: string; problems: string[] }
  | { status: "ready"; text: string; wire: Uint8Array };

export async function planCancel(mcp: McpClient, payer: Address, vault: Address, programs: VaultPrograms): Promise<CancelPlan> {
  const answer = await mcp.call("prepare_vault_cancel", { address: vault });
  const transaction = obj(obj(answer.data)["transaction"]);
  if (typeof transaction["base64"] !== "string") return { status: "refused", text: answer.text, problems: ["the answer holds no transaction"] };
  const wire = Uint8Array.from(getBase64Encoder().encode(transaction["base64"]));
  let problems: string[];
  try { problems = checkCancel(parseLegacyTransaction(wire), { payer, vault, programs }); } catch (e) { problems = [(e as Error).message]; }
  return problems.length > 0 ? { status: "refused", text: answer.text, problems } : { status: "ready", text: answer.text, wire };
}
