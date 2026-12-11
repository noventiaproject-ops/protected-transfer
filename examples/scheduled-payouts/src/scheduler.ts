/**
 * Scheduled payouts: a template agent on top of the demo agent (examples/demo-agent).
 *
 *   - The owner writes a plan: who is paid, how much, when, how often, and a spending limit.
 *   - `tick()` pays what is due. Every payout goes through the recipient check and the lookalike check
 *     (DemoAgent.pay): allow -> direct transfer, review -> token vault with a cancel window, block -> nothing.
 *   - The owner can cancel a payout that sits in the vault while the window is open.
 *   - After the window `tick()` sends the release, so the payout completes with no further action.
 *
 * The ledger is an append-only list of events. The state of each payout is the last event for its key.
 * A "started" event is written before anything is sent, so a crash between sending and recording cannot
 * lead to a second payment: an occurrence left in "started" is reported as unknown and is not paid again
 * until the owner calls `retry(key)`.
 *
 * The spending limit is enforced by this code, off chain. It is no on-chain guarantee: whoever holds the
 * agent's key can sign anything. Fund the agent wallet with what it may spend and no more.
 */
import { appendFileSync, existsSync, readFileSync } from "node:fs";
import { isAddress, type Address } from "@solana/kit";
import { fetchTokenVault, getCreateAssociatedTokenAccountIdempotentInstruction } from "../../../client/src/token/index.ts";
import type { DemoAgent } from "../../demo-agent/src/agent.ts";
import { formatUiAmount, getTransferCheckedInstruction, parseUiAmount } from "../../demo-agent/src/spl.ts";

export interface SpendingLimit {
  /** Largest single payout, in token units as a decimal string, e.g. "50". */
  perPayout: string;
  /** Largest total over any window of `periodSeconds`, in token units. */
  perPeriod: string;
  /** Length of the sliding window in seconds, e.g. 86400 for a day. */
  periodSeconds: number;
}

export interface ScheduledPayout {
  /** The owner's name for this payout. Unique within the plan; letters, digits, "-", "_" and ".". */
  id: string;
  recipient: string;
  /** Token units as a decimal string, e.g. "2.5". */
  amount: string;
  /** Unix seconds of the first occurrence (cluster time). */
  firstAt: number;
  /** Repeat interval in seconds (60 or more). Omit for a single payout. */
  everySeconds?: number;
  /** Number of occurrences. Default: 1 without `everySeconds`, no end with it. */
  times?: number;
}

export interface Plan {
  limit: SpendingLimit;
  payouts: ScheduledPayout[];
  /** How many times an occurrence is tried when the recipient check cannot be read. Default 3. */
  maxCheckAttempts?: number;
  /**
   * The owner's own wallet address. When the owner revokes the agent, the tokens left in the agent wallet are
   * sent to this wallet's associated token account. Without it a revoke stops the agent and moves no balance.
   */
  returnTo?: string;
}

export type Status =
  | "started" // written before sending; if it stays, the outcome is unknown
  | "paid" // direct transfer sent
  | "in_vault" // in the token vault, cancel window open or release pending
  | "released" // the vault paid the recipient
  | "settled_elsewhere" // the vault was closed outside this ledger: a release by another sender, or a cancel that was not recorded
  | "cancelled" // the owner cancelled inside the window; the tokens are back
  | "blocked" // the checks said block; nothing sent
  | "over_payout_limit" // larger than limit.perPayout; nothing sent
  | "check_failed" // the recipient check could not be read; nothing sent
  | "failed" // sending failed; nothing recorded on chain as far as the agent saw
  | "invalid" // bad address or amount in the plan
  | "retry" // the owner asked to try again
  // owner controls, recorded under the key "@control"
  | "paused" // the owner paused the agent: it sends nothing until resumed
  | "resumed"
  | "revoked" // the owner revoked the agent: it sends nothing from now on, and this cannot be undone in this ledger
  | "swept"; // on revoke, the tokens left in the agent wallet were sent to the owner's wallet

/** Ledger key of the owner's control events. No payout id can have this form. */
export const CONTROL_KEY = "@control";
export type AgentState = "active" | "paused" | "revoked";

export interface LedgerEvent {
  /** `<payout id>#<occurrence number>`, e.g. "rent#0". */
  key: string;
  status: Status;
  /** Cluster time of the event, unix seconds. */
  at: string;
  recipient: string;
  amountRaw: string;
  signature?: string;
  vaultState?: string;
  releaseAt?: string;
  note?: string;
  /** Who caused the event. Left out for the agent's own steps. */
  by?: "owner";
}

export interface Ledger {
  append(e: LedgerEvent): void;
  list(): LedgerEvent[];
}

export const memoryLedger = (): Ledger => {
  const es: LedgerEvent[] = [];
  return { append: (e) => void es.push(e), list: () => [...es] };
};

export const fileLedger = (path: string): Ledger => ({
  append: (e) => appendFileSync(path, JSON.stringify(e) + "\n"),
  list: () => (existsSync(path) ? readFileSync(path, "utf8").split("\n").filter(Boolean).map((l) => JSON.parse(l) as LedgerEvent) : []),
});

/** What the ledger says about one occurrence. */
export interface Entry {
  key: string;
  status: Status;
  recipient: string;
  amountRaw: bigint;
  /** When the amount started to count against the limit (the "started" event of the attempt that went out). */
  committedAt: bigint | null;
  checkAttempts: number;
  vaultState?: string;
  releaseAt?: bigint;
  signature?: string;
  note?: string;
}

/** Statuses whose amount counts against the limit. "started" counts: its outcome is unknown. */
const COUNTS = new Set<Status>(["started", "paid", "in_vault", "released", "settled_elsewhere"]);
/** Statuses after which `tick()` does nothing more for the occurrence. */
const DONE = new Set<Status>(["paid", "released", "settled_elsewhere", "cancelled", "blocked", "over_payout_limit", "failed", "invalid"]);

export function fold(events: LedgerEvent[]): Map<string, Entry> {
  const m = new Map<string, Entry>();
  for (const e of events) {
    if (e.key === CONTROL_KEY) continue;
    const prev = m.get(e.key);
    const cur: Entry = {
      key: e.key,
      status: e.status,
      recipient: e.recipient,
      amountRaw: BigInt(e.amountRaw),
      committedAt: prev?.committedAt ?? null,
      checkAttempts: prev?.checkAttempts ?? 0,
      vaultState: e.vaultState ?? prev?.vaultState,
      releaseAt: e.releaseAt !== undefined ? BigInt(e.releaseAt) : prev?.releaseAt,
      signature: e.signature ?? prev?.signature,
      note: e.note,
    };
    if (e.status === "started") cur.committedAt = BigInt(e.at);
    if (e.status === "check_failed") cur.checkAttempts += 1;
    if (e.status === "retry") {
      cur.checkAttempts = 0;
      cur.committedAt = null;
      cur.vaultState = undefined;
      cur.releaseAt = undefined;
      cur.signature = undefined;
    }
    m.set(e.key, cur);
  }
  return m;
}

/** Whether the owner has paused or revoked the agent. A revoke is final. */
export function agentState(events: LedgerEvent[]): AgentState {
  let st: AgentState = "active";
  for (const e of events) {
    if (e.key !== CONTROL_KEY || st === "revoked") continue;
    if (e.status === "revoked") st = "revoked";
    else if (e.status === "paused") st = "paused";
    else if (e.status === "resumed") st = "active";
  }
  return st;
}

/** One line of the action log. */
export interface ActionLogLine {
  /** Cluster time of the action, unix seconds. */
  at: string;
  actor: "owner" | "agent";
  /** What happened: a payout status, or pause / resume / revoke / sweep / cancel / retry for the owner. */
  action: string;
  /** The payout key, or null for an action on the agent itself. */
  key: string | null;
  recipient: string | null;
  /** Token units as a decimal string; null when no amount is involved. */
  amount: string | null;
  signature: string | null;
  note: string | null;
}

const OWNER_WORDS: Partial<Record<Status, string>> = { paused: "pause", resumed: "resume", revoked: "revoke", swept: "sweep", cancelled: "cancel", retry: "retry" };

/** The ledger as an action log, oldest action first: every step of the agent and every action of the owner. */
export function actionLog(events: LedgerEvent[], decimals: number): ActionLogLine[] {
  return events.map((e) => {
    const control = e.key === CONTROL_KEY;
    const owner = control || e.by === "owner";
    const raw = BigInt(e.amountRaw);
    return {
      at: e.at,
      actor: owner ? "owner" : "agent",
      action: owner ? OWNER_WORDS[e.status] ?? e.status : e.status,
      key: control ? null : e.key,
      recipient: e.recipient === "" ? null : e.recipient,
      amount: control && raw === 0n ? null : formatUiAmount(raw, decimals),
      signature: e.signature ?? null,
      note: e.note ?? null,
    };
  });
}

const ID = /^[A-Za-z0-9._-]{1,64}$/;
/** An occurrence list longer than this per payout is a plan mistake (a tiny interval or a start far in the past). */
const MAX_DUE_PER_PAYOUT = 1000;

export function validatePlan(plan: Plan, decimals: number): { perPayout: bigint; perPeriod: bigint } {
  const perPayout = parseUiAmount(plan.limit.perPayout, decimals);
  const perPeriod = parseUiAmount(plan.limit.perPeriod, decimals);
  if (!Number.isInteger(plan.limit.periodSeconds) || plan.limit.periodSeconds < 60) throw new RangeError("limit.periodSeconds must be a whole number, 60 or more");
  if (perPayout > perPeriod) throw new RangeError("limit.perPayout is larger than limit.perPeriod");
  const seen = new Set<string>();
  for (const p of plan.payouts) {
    if (!ID.test(p.id)) throw new RangeError(`payout id "${p.id}" must be 1 to 64 characters of letters, digits, ".", "_" or "-"`);
    if (seen.has(p.id)) throw new RangeError(`payout id "${p.id}" is used twice`);
    seen.add(p.id);
    if (!Number.isInteger(p.firstAt) || p.firstAt <= 0) throw new RangeError(`payout "${p.id}": firstAt must be unix seconds`);
    if (p.everySeconds !== undefined && (!Number.isInteger(p.everySeconds) || p.everySeconds < 60)) throw new RangeError(`payout "${p.id}": everySeconds must be a whole number, 60 or more`);
    if (p.times !== undefined && (!Number.isInteger(p.times) || p.times < 1)) throw new RangeError(`payout "${p.id}": times must be a whole number, 1 or more`);
  }
  if (plan.returnTo !== undefined && !isAddress(plan.returnTo)) throw new RangeError("returnTo is not a valid address");
  if (plan.maxCheckAttempts !== undefined && (!Number.isInteger(plan.maxCheckAttempts) || plan.maxCheckAttempts < 1)) throw new RangeError("maxCheckAttempts must be a whole number, 1 or more");
  return { perPayout, perPeriod };
}

/** Every occurrence whose time has come, oldest first. */
export function dueOccurrences(plan: Plan, now: bigint): { key: string; payout: ScheduledPayout; dueAt: bigint }[] {
  const out: { key: string; payout: ScheduledPayout; dueAt: bigint }[] = [];
  for (const p of plan.payouts) {
    const times = p.times ?? (p.everySeconds === undefined ? 1 : Number.MAX_SAFE_INTEGER);
    for (let n = 0; n < times; n++) {
      const dueAt = BigInt(p.firstAt) + BigInt(n) * BigInt(p.everySeconds ?? 0);
      if (dueAt > now) break;
      if (n >= MAX_DUE_PER_PAYOUT) throw new RangeError(`payout "${p.id}": more than ${MAX_DUE_PER_PAYOUT} occurrences are due; check firstAt and everySeconds`);
      out.push({ key: `${p.id}#${n}`, payout: p, dueAt });
      if (p.everySeconds === undefined) break;
    }
  }
  return out.sort((a, b) => (a.dueAt < b.dueAt ? -1 : a.dueAt > b.dueAt ? 1 : a.key < b.key ? -1 : a.key > b.key ? 1 : 0));
}

export interface TickItem {
  key: string;
  recipient: string;
  amount: string;
  /** The ledger status after this tick, or what held the payout back without a ledger event. */
  outcome: Exclude<Status, "paused" | "resumed" | "revoked" | "swept"> | "waiting_for_limit" | "unknown_outcome" | "planned" | "check_attempts_used";
  signature?: string;
  vaultState?: string;
  note?: string;
}

export interface TickResult {
  /** "paused" or "revoked": the owner stopped the agent and this tick did nothing. */
  state: AgentState;
  now: string;
  items: TickItem[];
  /** Amount counted against the limit in the current window after this tick, in token units. */
  spentInWindow: string;
  limitPerPeriod: string;
}

export interface SchedulerOptions {
  agent: DemoAgent;
  plan: Plan;
  ledger?: Ledger;
}

export class ScheduledPayouts {
  readonly agent: DemoAgent;
  readonly plan: Plan;
  readonly ledger: Ledger;
  #limits: { perPayout: bigint; perPeriod: bigint } | null = null;

  constructor(o: SchedulerOptions) {
    this.agent = o.agent;
    this.plan = o.plan;
    this.ledger = o.ledger ?? memoryLedger();
  }

  async #init(): Promise<{ perPayout: bigint; perPeriod: bigint }> {
    if (this.agent.decimals < 0) await this.agent.init();
    this.#limits ??= validatePlan(this.plan, this.agent.decimals);
    return this.#limits;
  }

  #spent(entries: Map<string, Entry>, now: bigint): bigint {
    const from = now - BigInt(this.plan.limit.periodSeconds);
    let sum = 0n;
    for (const e of entries.values()) if (COUNTS.has(e.status) && e.committedAt !== null && e.committedAt > from) sum += e.amountRaw;
    return sum;
  }

  #record(e: LedgerEvent): void {
    this.ledger.append(e);
    this.agent.o.log.event({ event: "scheduled_payout", ...e });
  }

  /** Pay what is due and settle what sits in the vault. Call it from a timer or a cron job. */
  async tick(): Promise<TickResult> {
    const limits = await this.#init();
    const { chain, programId, dryRun, log } = this.agent.o;
    const d = this.agent.decimals;
    const now = await chain.nowUnix();
    const items: TickItem[] = [];
    const ui = (raw: bigint) => formatUiAmount(raw, d);
    // the owner's stop comes before everything: a paused or revoked agent sends nothing, a release included
    const state = agentState(this.ledger.list());
    if (state !== "active") {
      log.text(`[scheduled] the agent is ${state} by its owner; nothing was done`);
      return { state, now: now.toString(), items, spentInWindow: ui(this.#spent(fold(this.ledger.list()), now)), limitPerPeriod: this.plan.limit.perPeriod };
    }

    // 1. Vault payouts whose window has closed: release them. A vault that is gone was closed outside this ledger:
    //    released by someone else, or cancelled by this agent in a run that stopped before recording it. The amount
    //    keeps counting against the limit, since the ledger cannot tell which.
    if (!dryRun) {
      for (const e of fold(this.ledger.list()).values()) {
        if (e.status !== "in_vault" || !e.vaultState) continue;
        const base = { key: e.key, recipient: e.recipient, amountRaw: e.amountRaw.toString(), vaultState: e.vaultState };
        const v = await fetchTokenVault(chain.rpc, programId, e.vaultState as Address);
        if (!v) {
          const note = "the vault is closed: released by another sender, or cancelled in a run that did not record it";
          this.#record({ ...base, status: "settled_elsewhere", at: now.toString(), note });
          items.push({ key: e.key, recipient: e.recipient, amount: ui(e.amountRaw), outcome: "settled_elsewhere", vaultState: e.vaultState, note });
        } else if (now >= v.releaseAt) {
          try {
            const sig = await this.agent.release(e.vaultState as Address);
            this.#record({ ...base, status: "released", at: now.toString(), signature: sig });
            items.push({ key: e.key, recipient: e.recipient, amount: ui(e.amountRaw), outcome: "released", signature: sig, vaultState: e.vaultState });
          } catch (err) {
            // stays in_vault; the next tick tries again, and the sender can reclaim 7 days after the release time
            log.text(`[scheduled] ${e.key}: release failed, will try again: ${err instanceof Error ? err.message : String(err)}`);
            items.push({ key: e.key, recipient: e.recipient, amount: ui(e.amountRaw), outcome: "in_vault", vaultState: e.vaultState, note: "release failed, will try again" });
          }
        }
      }
    }

    // 2. Occurrences that are due.
    const maxAttempts = this.plan.maxCheckAttempts ?? 3;
    for (const occ of dueOccurrences(this.plan, now)) {
      const entries = fold(this.ledger.list());
      const cur = entries.get(occ.key);
      const { recipient, amount } = occ.payout;
      if (cur && (DONE.has(cur.status) || cur.status === "in_vault")) continue;
      if (cur?.status === "started") {
        items.push({ key: occ.key, recipient, amount, outcome: "unknown_outcome", note: "a send was started and its result was not recorded; check the wallet history, then call retry or leave it" });
        continue;
      }
      if (cur?.status === "check_failed" && cur.checkAttempts >= maxAttempts) {
        items.push({ key: occ.key, recipient, amount, outcome: "check_attempts_used", note: `the recipient check could not be read ${cur.checkAttempts} times; call retry to try again` });
        continue;
      }
      let raw: bigint;
      try {
        raw = parseUiAmount(amount, d);
      } catch (err) {
        const note = err instanceof Error ? err.message : String(err);
        if (!dryRun) this.#record({ key: occ.key, status: "invalid", at: now.toString(), recipient, amountRaw: "0", note });
        items.push({ key: occ.key, recipient, amount, outcome: "invalid", note });
        continue;
      }
      const base = { key: occ.key, recipient, amountRaw: raw.toString() };
      if (raw > limits.perPayout) {
        const note = `amount ${amount} is above the limit per payout ${this.plan.limit.perPayout}`;
        if (!dryRun) this.#record({ ...base, status: "over_payout_limit", at: now.toString(), note });
        items.push({ key: occ.key, recipient, amount, outcome: "over_payout_limit", note });
        continue;
      }
      const spent = this.#spent(entries, now);
      if (spent + raw > limits.perPeriod) {
        const note = `${ui(spent)} of ${this.plan.limit.perPeriod} is used in the current window; this payout waits`;
        log.text(`[scheduled] ${occ.key}: ${note}`);
        items.push({ key: occ.key, recipient, amount, outcome: "waiting_for_limit", note });
        continue;
      }
      if (dryRun) {
        const res = await this.agent.pay(recipient, amount);
        items.push({ key: occ.key, recipient, amount, outcome: "planned", note: `${res.policy.final} -> ${res.policy.action}` });
        continue;
      }
      this.#record({ ...base, status: "started", at: now.toString() });
      const res = await this.agent.pay(recipient, amount);
      const at = now.toString();
      if (res.status === "sent" && res.vault) {
        this.#record({ ...base, status: "in_vault", at, signature: res.signature, vaultState: res.vault.state, releaseAt: res.vault.releaseAt });
        items.push({ key: occ.key, recipient, amount, outcome: "in_vault", signature: res.signature, vaultState: res.vault.state });
      } else if (res.status === "sent") {
        this.#record({ ...base, status: "paid", at, signature: res.signature });
        items.push({ key: occ.key, recipient, amount, outcome: "paid", signature: res.signature });
      } else if (res.status === "invalid") {
        this.#record({ ...base, status: "invalid", at, note: res.error });
        items.push({ key: occ.key, recipient, amount, outcome: "invalid", note: res.error });
      } else if (res.status === "failed") {
        this.#record({ ...base, status: "failed", at, note: res.error });
        items.push({ key: occ.key, recipient, amount, outcome: "failed", note: res.error });
      } else if (res.policy.final === "skip") {
        this.#record({ ...base, status: "check_failed", at, note: res.policy.why.join("; ") });
        items.push({ key: occ.key, recipient, amount, outcome: "check_failed", note: res.policy.why.join("; ") });
      } else {
        this.#record({ ...base, status: "blocked", at, note: res.policy.why.join("; ") });
        items.push({ key: occ.key, recipient, amount, outcome: "blocked", note: res.policy.why.join("; ") });
      }
    }
    return { state, now: now.toString(), items, spentInWindow: ui(this.#spent(fold(this.ledger.list()), now)), limitPerPeriod: this.plan.limit.perPeriod };
  }

  #control(status: "paused" | "resumed" | "revoked" | "swept", now: bigint, more: Partial<LedgerEvent> = {}): void {
    this.#record({ key: CONTROL_KEY, status, at: now.toString(), recipient: "", amountRaw: "0", by: "owner", ...more });
  }

  /** The owner pauses the agent. Until `resume()` every tick does nothing: no payout, no release. A cancel still works. */
  async pause(note?: string): Promise<void> {
    await this.#init();
    const st = agentState(this.ledger.list());
    if (st === "revoked") throw new Error("the agent is revoked; a revoke is final");
    if (st === "paused") return;
    this.#control("paused", await this.agent.o.chain.nowUnix(), note ? { note } : {});
  }

  /** The owner lets a paused agent work again. Payouts that came due in the meantime go out on the next tick, inside the limit. */
  async resume(): Promise<void> {
    await this.#init();
    const st = agentState(this.ledger.list());
    if (st === "revoked") throw new Error("the agent is revoked; a revoke is final");
    if (st === "active") return;
    this.#control("resumed", await this.agent.o.chain.nowUnix());
  }

  /**
   * The owner takes the agent's access away, for good in this ledger:
   *   1. the agent is marked revoked before anything else, so every later tick does nothing;
   *   2. every payout that sits in the vault with its cancel window open is cancelled and its tokens return;
   *   3. with `plan.returnTo`, the tokens left in the agent wallet are sent to the owner's wallet.
   * A vault payout whose window has passed is listed in `leftInVault`: anyone can release it to its recipient.
   * The agent's key still exists after this. The revoke is complete when that key is deleted or the wallet is empty.
   */
  async revoke(note?: string): Promise<{ cancelled: string[]; leftInVault: string[]; swept: { amount: string; signature: string } | null }> {
    await this.#init();
    const { chain, mint, payer } = this.agent.o;
    const now = await chain.nowUnix();
    if (agentState(this.ledger.list()) !== "revoked") this.#control("revoked", now, note ? { note } : {});
    const cancelled: string[] = [];
    const leftInVault: string[] = [];
    for (const e of fold(this.ledger.list()).values()) {
      if (e.status !== "in_vault" || !e.vaultState) continue;
      try {
        await this.cancel(e.key);
        cancelled.push(e.key);
      } catch {
        leftInVault.push(e.key);
      }
    }
    let swept: { amount: string; signature: string } | null = null;
    if (this.plan.returnTo && !this.agent.o.dryRun) {
      const { value } = await chain.rpc.getAccountInfo(this.agent.senderTokenAccount, { encoding: "base64" }).send();
      const data = value ? Buffer.from(value.data[0], "base64") : null;
      const balance = data && data.length >= 72 ? data.readBigUInt64LE(64) : 0n;
      if (balance > 0n) {
        const ata = await getCreateAssociatedTokenAccountIdempotentInstruction({ payer, owner: this.plan.returnTo as Address, mint });
        const sig = await chain.send(payer, [ata, getTransferCheckedInstruction({ source: this.agent.senderTokenAccount, mint, destination: ata.tokenAccount, authority: payer, amount: balance, decimals: this.agent.decimals })]);
        this.#control("swept", now, { recipient: this.plan.returnTo, amountRaw: balance.toString(), signature: sig });
        swept = { amount: formatUiAmount(balance, this.agent.decimals), signature: sig };
      }
    }
    return { cancelled, leftInVault, swept };
  }

  /** Every step of the agent and every action of the owner, oldest first. It changes nothing. */
  async actions(): Promise<ActionLogLine[]> {
    await this.#init();
    return actionLog(this.ledger.list(), this.agent.decimals);
  }

  /** The owner cancels a payout that sits in the vault. Works while the cancel window is open. */
  async cancel(key: string): Promise<string> {
    await this.#init();
    const e = fold(this.ledger.list()).get(key);
    if (!e) throw new Error(`no payout "${key}" in the ledger`);
    if (e.status !== "in_vault" || !e.vaultState) throw new Error(`payout "${key}" is ${e.status}; a cancel needs a payout that is in the vault`);
    const sig = await this.agent.cancel(e.vaultState as Address);
    const now = await this.agent.o.chain.nowUnix();
    this.#record({ key, status: "cancelled", at: now.toString(), recipient: e.recipient, amountRaw: e.amountRaw.toString(), vaultState: e.vaultState, signature: sig, by: "owner" });
    return sig;
  }

  /**
   * The owner allows another attempt for an occurrence that stopped: unknown outcome, failed send, a check that
   * could not be read, or a block the owner has looked into. Look at the wallet history first when the outcome
   * is unknown: a retry after a payment that did go out pays twice.
   */
  async retry(key: string): Promise<void> {
    await this.#init();
    const e = fold(this.ledger.list()).get(key);
    if (!e) throw new Error(`no payout "${key}" in the ledger`);
    if (!["started", "failed", "check_failed", "blocked"].includes(e.status)) throw new Error(`payout "${key}" is ${e.status}; nothing to retry`);
    if (agentState(this.ledger.list()) === "revoked") throw new Error("the agent is revoked; a revoke is final");
    const now = await this.agent.o.chain.nowUnix();
    this.#record({ key, status: "retry", at: now.toString(), recipient: e.recipient, amountRaw: e.amountRaw.toString(), by: "owner" });
  }

  /** The ledger as a table, plus the limit use right now. Read-only. */
  async status() {
    const limits = await this.#init();
    const now = await this.agent.o.chain.nowUnix();
    const entries = fold(this.ledger.list());
    const d = this.agent.decimals;
    return {
      state: agentState(this.ledger.list()),
      now: now.toString(),
      spentInWindow: formatUiAmount(this.#spent(entries, now), d),
      limit: { ...this.plan.limit },
      leftInWindow: formatUiAmount(limits.perPeriod - this.#spent(entries, now) > 0n ? limits.perPeriod - this.#spent(entries, now) : 0n, d),
      payouts: [...entries.values()].map((e) => ({
        key: e.key,
        status: e.status === "started" ? "unknown_outcome" : e.status,
        recipient: e.recipient,
        amount: formatUiAmount(e.amountRaw, d),
        ...(e.vaultState ? { vaultState: e.vaultState } : {}),
        ...(e.releaseAt !== undefined ? { releaseAt: e.releaseAt.toString(), canCancel: e.status === "in_vault" && now < e.releaseAt } : {}),
        ...(e.signature ? { signature: e.signature } : {}),
        ...(e.note ? { note: e.note } : {}),
      })),
    };
  }
}
