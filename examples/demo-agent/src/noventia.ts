/**
 * Noventia recipient check, before a transfer.
 *
 * The request and the `verdict` field below follow the PUBLIC documentation of the Noventia check API:
 *   https://noventia.xyz/developers  ("A recipient, before a transfer", "The verdict", "Error codes")
 *   POST https://core.noventia.app/v1/public/recipient, header `Authorization: Bearer <key>`,
 *   body { from, to, mint?, amount? (whole number in the smallest units, as a string) },
 *   answer.verdict = { decision: "allow" | "review" | "block", complete, reasons: [{ code, decision,
 *   messageCode, text, params, factIds, proofs }] }, refusals as { error: { code, message, messageCode, params } }.
 * The same base URL and env names (NOVENTIA_API_KEY, NOVENTIA_API_BASE) are used by Noventia's public examples:
 *   https://github.com/noventiaproject-ops/noventia-api-examples (typescript/noventia.ts)
 *
 * Only `verdict` is interpreted here. Every other field of the answer is kept as returned (`raw`) for the log;
 * this code does not depend on any field the documentation does not name. The documentation shows a recipient
 * verdict but no full recipient answer, so `raw` may hold more than is listed above.
 *
 * Security: the key is read from the environment by the caller and passed in. It goes into the Authorization
 * header and nowhere else: not into the URL, errors, results or logs. Everything this module returns passes
 * through `redact`, so even a server that echoed the key back could not leak it into a log.
 */

export type Decision = "allow" | "review" | "block";

export interface RecipientCheckRequest {
  /** The agent's own wallet (the sender). */
  from: string;
  /** The wallet to be paid. */
  to: string;
  mint?: string;
  /** Smallest units, as a decimal string (the docs: "whole number in the smallest units"). */
  amount?: string;
}

export interface VerdictReason {
  code: string;
  decision: Decision;
  messageCode?: string;
  text?: string;
  params?: Record<string, unknown>;
  factIds?: string[];
  proofs?: unknown[];
}

export type CheckOutcome =
  | { ok: true; decision: Decision; complete: boolean | null; reasons: VerdictReason[]; raw: unknown }
  | { ok: false; failure: "timeout" | "network" | "http" | "malformed"; status?: number; code?: string; message: string };

/** Anything that can answer a recipient check. Swap in your own (e.g. the MCP tool `check_recipient`). */
export interface NoventiaCheckClient {
  checkRecipient(req: RecipientCheckRequest): Promise<CheckOutcome>;
}

/** The reason code of every answer the mock check gives. */
export const MOCK_REASON_CODE = "mock_check";
/** The label every answer of the mock check carries, in the reason text and in the logged answer. */
export const MOCK_CHECK_NOTE = "MOCK CHECK: no request was made to Noventia. This answer is made up on this machine and says nothing about the recipient.";

/**
 * A stand-in for the recipient check, for trying the agent with no key (`--mock-check`). It makes no request.
 * Every recipient gets the one decision it was built with (default `review`, the path through the vault), with
 * the reason code `mock_check` and the label above. Use it to see the three paths; it is not a check.
 */
export class MockNoventiaClient implements NoventiaCheckClient {
  readonly decision: Decision;
  constructor(decision: Decision = "review") {
    if (!DECISIONS.has(decision)) throw new Error("mock decision must be allow, review or block");
    this.decision = decision;
  }
  async checkRecipient(req: RecipientCheckRequest): Promise<CheckOutcome> {
    const d = this.decision;
    return { ok: true, decision: d, complete: true, reasons: [{ code: MOCK_REASON_CODE, decision: d, text: MOCK_CHECK_NOTE }], raw: { mock: true, note: MOCK_CHECK_NOTE, request: req } };
  }
}

/** Documented base address (https://noventia.xyz/developers). Override with NOVENTIA_API_BASE. */
export const DOCUMENTED_BASE = "https://core.noventia.app/v1/public";

const DECISIONS = new Set<Decision>(["allow", "review", "block"]);

/** Replace every occurrence of each secret (and its Bearer form) in a string. */
export function redactString(s: string, secrets: readonly string[]): string {
  let out = s;
  for (const k of secrets) if (k && k.length > 0) out = out.split(k).join("[REDACTED]");
  return out;
}

/** Deep-redact any JSON-able value. */
export function redact<T>(v: T, secrets: readonly string[]): T {
  if (secrets.every((k) => !k)) return v;
  return JSON.parse(redactString(JSON.stringify(v, (_k, x) => (typeof x === "bigint" ? x.toString() : x)), secrets)) as T;
}

/** Parse a documented recipient answer. Anything else is "malformed" (and fails safe upstream). */
export function parseVerdict(body: unknown): CheckOutcome {
  const v = (body as { verdict?: unknown } | null)?.verdict as
    | { decision?: unknown; complete?: unknown; reasons?: unknown }
    | undefined;
  if (!v || typeof v !== "object") return { ok: false, failure: "malformed", message: "answer has no verdict object" };
  if (typeof v.decision !== "string" || !DECISIONS.has(v.decision as Decision))
    return { ok: false, failure: "malformed", message: `verdict.decision is not allow/review/block` };
  if (!Array.isArray(v.reasons) || v.reasons.length === 0)
    return { ok: false, failure: "malformed", message: "verdict.reasons is missing or empty (the docs say at least one reason)" };
  for (const r of v.reasons) {
    if (!r || typeof r !== "object" || typeof (r as VerdictReason).code !== "string")
      return { ok: false, failure: "malformed", message: "a verdict reason has no code" };
  }
  return {
    ok: true,
    decision: v.decision as Decision,
    complete: typeof v.complete === "boolean" ? v.complete : null,
    reasons: v.reasons as VerdictReason[],
    raw: body,
  };
}

export interface HttpClientOptions {
  /** The key, from NOVENTIA_API_KEY. Required; never logged. */
  apiKey: string;
  baseUrl?: string;
  timeoutMs?: number;
  /** Injected in tests; defaults to global fetch. */
  fetchImpl?: typeof fetch;
  /** Extra request headers, e.g. a traffic label your own tooling agreed on. `authorization` and `content-type` cannot be replaced. */
  headers?: Record<string, string>;
}

/** HTTP client for the documented POST /v1/public/recipient. */
export class HttpNoventiaClient implements NoventiaCheckClient {
  readonly baseUrl: string;
  readonly #key: string;
  readonly #timeoutMs: number;
  readonly #fetch: typeof fetch;
  readonly #headers: Record<string, string>;

  constructor(o: HttpClientOptions) {
    if (!o.apiKey) throw new Error("NOVENTIA_API_KEY is not set");
    this.#key = o.apiKey;
    this.baseUrl = (o.baseUrl ?? DOCUMENTED_BASE).replace(/\/+$/, "");
    this.#timeoutMs = o.timeoutMs ?? 10_000;
    this.#fetch = o.fetchImpl ?? fetch;
    this.#headers = { ...(o.headers ?? {}) };
  }

  /** Never prints the key, even through util.inspect / console.log of the object. */
  toJSON() {
    return { baseUrl: this.baseUrl, apiKey: "[REDACTED]" };
  }
  [Symbol.for("nodejs.util.inspect.custom")]() {
    return `HttpNoventiaClient(${this.baseUrl}, apiKey=[REDACTED])`;
  }

  async checkRecipient(req: RecipientCheckRequest): Promise<CheckOutcome> {
    return redact(await this.#call(req), [this.#key]);
  }

  async #call(req: RecipientCheckRequest): Promise<CheckOutcome> {
    const ctl = new AbortController();
    const timer = setTimeout(() => ctl.abort(), this.#timeoutMs);
    let res: Response;
    try {
      res = await this.#fetch(`${this.baseUrl}/recipient`, {
        method: "POST",
        headers: { ...this.#headers, authorization: `Bearer ${this.#key}`, "content-type": "application/json" },
        body: JSON.stringify(req),
        signal: ctl.signal,
      });
    } catch (e) {
      clearTimeout(timer);
      if (ctl.signal.aborted) return { ok: false, failure: "timeout", message: `no answer within ${this.#timeoutMs} ms` };
      return { ok: false, failure: "network", message: e instanceof Error ? e.message : String(e) };
    }
    try {
      const text = await res.text();
      let body: unknown = null;
      try {
        body = JSON.parse(text);
      } catch {
        body = null;
      }
      if (!res.ok) {
        const err = (body as { error?: { code?: unknown; message?: unknown } } | null)?.error;
        return {
          ok: false,
          failure: "http",
          status: res.status,
          code: typeof err?.code === "string" ? err.code : undefined,
          message: typeof err?.message === "string" ? err.message : `HTTP ${res.status}`,
        };
      }
      if (body === null) return { ok: false, failure: "malformed", status: res.status, message: "answer is not JSON" };
      return parseVerdict(body);
    } catch (e) {
      if (ctl.signal.aborted) return { ok: false, failure: "timeout", message: `no answer within ${this.#timeoutMs} ms` };
      return { ok: false, failure: "network", message: e instanceof Error ? e.message : String(e) };
    } finally {
      clearTimeout(timer);
    }
  }
}
