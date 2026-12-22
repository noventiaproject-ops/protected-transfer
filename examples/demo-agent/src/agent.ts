/**
 * The demo payment agent. For each (recipient, amount):
 *   1. Noventia recipient check (REST, key from env)   2. local lookalike check on the agent's own history
 *   3. policy.ts combines them                          4. allow -> TransferChecked, review -> token vault, else nothing
 *   5. one JSON line with all evidence + one readable line
 * It never holds a key: `payer` is an address (dry run / tests) or a TransactionSigner the user supplies.
 */
import { appendFileSync, existsSync, readFileSync } from "node:fs";
import { isAddress, type Address, type TransactionSigner } from "@solana/kit";
import {
  checkClassicMint, checkClassicTokenAccount, fetchTokenVault, findAssociatedTokenAddress, findTokenStateAddress,
  getCreateAssociatedTokenAccountIdempotentInstruction, getCreateVaultTokenAccountInstruction, getTokenCancelInstruction,
  getTokenCreateInstruction, getTokenReclaimInstruction, getTokenReleaseInstruction, getTokenStateRent,
  canCancelToken, canReclaimToken, canReleaseToken, type TokenVaultState,
} from "../../../client/src/token/index.ts";
import { RECLAIM_DELAY_SECONDS } from "../../../client/src/sol/index.ts";
import type { Chain } from "./chain.ts";
import type { DecisionLog } from "./log.ts";
import { lookalikeEvidence, type LookalikeChecker } from "./lookalike.ts";
import type { CheckOutcome, NoventiaCheckClient } from "./noventia.ts";
import { decide, DEFAULT_POLICY, type LookalikeRisk, type PolicyConfig, type PolicyResult } from "./policy.ts";
import { formatUiAmount, getTransferCheckedInstruction, parseUiAmount } from "./spl.ts";

export interface VaultRecord {
  state: Address;
  nonce: number;
  vaultTokenAccount: Address;
  recipient: Address;
  mint: Address;
  amount: string;
  releaseAt: string;
  createdSignature: string;
}

export interface VaultStore {
  append(r: VaultRecord): void;
  list(): VaultRecord[];
}

export const fileVaultStore = (path: string): VaultStore => ({
  append: (r) => appendFileSync(path, JSON.stringify(r) + "\n"),
  list: () => (existsSync(path) ? readFileSync(path, "utf8").split("\n").filter(Boolean).map((l) => JSON.parse(l) as VaultRecord) : []),
});

export const memoryVaultStore = (): VaultStore => {
  const rs: VaultRecord[] = [];
  return { append: (r) => void rs.push(r), list: () => [...rs] };
};

export interface AgentOptions {
  chain: Chain;
  /** The agent's wallet: an address (dry run, tests) or the user's TransactionSigner (real sends). */
  payer: Address | TransactionSigner;
  /** The deployed protected_transfer_token program (an argument: nothing is deployed by this repo). */
  programId: Address;
  /** Classic SPL Token mint, e.g. devnet USDC. Token-2022 is refused. */
  mint: Address;
  noventia: NoventiaCheckClient;
  lookalike: LookalikeChecker;
  log: DecisionLog;
  policy?: PolicyConfig;
  /** Vault timer for `review` payments, seconds (30..86400; default 60). */
  reviewTimerSeconds?: number;
  /** Still accepted: minutes, converted as minutes × 60. Do not set both fields. */
  reviewTimerMinutes?: number;
  /**
   * A rule of the owner, in token units: a payment of this amount or more goes through the vault when the checks
   * say allow. It only raises a decision. Left out: no such rule.
   */
  vaultFromAmount?: string;
  vaults?: VaultStore;
  /** Create the recipient's ATA (idempotent, the agent pays rent) when paying directly or releasing. Default true. */
  createRecipientAta?: boolean;
  /** Plan only: run the checks and log, send nothing. */
  dryRun?: boolean;
  /** Nonce source for new vaults (default: random u32). Not a key; any unused u32 works. */
  nextNonce?: () => number;
  /**
   * Devnet test runs: the recipient check is asked about this mint and the same amount in token units, while the
   * payment itself uses `mint`. Use it when the paid token is a devnet test token the check cannot value, e.g.
   * with the mainnet USDC mint: "amount priced as USDC for the check, paid in a devnet test token".
   * Every decision log line of such a payment carries `checkPricing` with that note.
   */
  checkPricing?: CheckPricing;
}

export interface CheckPricing {
  /** The mint named in the check request. */
  mint: Address;
  /** Decimals of that mint; the amount in token units is converted with it. */
  decimals: number;
}

/** The label every log line and report of such a run carries. */
export const CHECK_PRICING_NOTE = "amount priced as USDC for the check, paid in a devnet test token";

export interface PaymentResult {
  recipient: string;
  amount: string;
  policy: PolicyResult;
  status: "sent" | "not_sent" | "planned" | "failed" | "invalid";
  signature?: string;
  vault?: VaultRecord;
  error?: string;
}

const addrOf = (p: Address | TransactionSigner): Address => (typeof p === "string" ? p : p.address);

/** Default 60 s; 30..86400. `reviewTimerMinutes` is still accepted as minutes × 60 when seconds are omitted. */
export function resolveReviewTimerSeconds(o: Pick<AgentOptions, "reviewTimerSeconds" | "reviewTimerMinutes">): number {
  const hasS = o.reviewTimerSeconds !== undefined;
  const hasM = o.reviewTimerMinutes !== undefined;
  if (hasS && hasM) throw new RangeError("give only one of reviewTimerSeconds and reviewTimerMinutes");
  const seconds = hasS ? o.reviewTimerSeconds! : hasM ? o.reviewTimerMinutes! * 60 : 60;
  if (!Number.isInteger(seconds) || seconds < 30 || seconds > 86_400) throw new RangeError("reviewTimerSeconds must be 30..86400");
  return seconds;
}

const short = (a: string) => (a.length > 12 ? `${a.slice(0, 4)}…${a.slice(-4)}` : a);

export class DemoAgent {
  readonly o: Required<Omit<AgentOptions, "nextNonce" | "reviewTimerMinutes" | "reviewTimerSeconds" | "checkPricing" | "vaultFromAmount">> & { nextNonce: () => number; reviewTimerSeconds: number; checkPricing?: CheckPricing; vaultFromAmount?: string };
  decimals = -1;
  senderTokenAccount!: Address;

  constructor(o: AgentOptions) {
    const seconds = resolveReviewTimerSeconds(o);
    const { reviewTimerMinutes: _minutes, reviewTimerSeconds: _seconds, ...rest } = o;
    this.o = {
      policy: DEFAULT_POLICY,
      vaults: memoryVaultStore(),
      createRecipientAta: true,
      dryRun: false,
      nextNonce: () => crypto.getRandomValues(new Uint32Array(1))[0],
      ...rest,
      reviewTimerSeconds: seconds,
    };
  }

  get sender(): Address {
    return addrOf(this.o.payer);
  }

  /** Refuses a Token-2022 / non-classic mint and a missing or wrong sender token account. */
  async init(): Promise<void> {
    try {
      this.decimals = await checkClassicMint(this.o.chain.rpc, this.o.mint);
    } catch (e) {
      if (msg(e) === "mint not found") throw new Error(`mint not found: ${this.o.mint} does not exist on this cluster. A test validator starts without the devnet mints; scripts/make-test-mint.ts makes a test mint of your own`);
      throw e;
    }
    this.senderTokenAccount = await findAssociatedTokenAddress({ owner: this.sender, mint: this.o.mint });
    try {
      await checkClassicTokenAccount(this.o.chain.rpc, { tokenAccount: this.senderTokenAccount, mint: this.o.mint, owner: this.sender, what: "agent token account" });
    } catch (e) {
      if (msg(e) === "agent token account not found") {
        if (this.o.dryRun) {
          // A dry run sends nothing, so it needs no balance: say what is missing and go on to the plan.
          this.o.log.text(`note: the agent ${this.sender} holds no tokens of the mint ${this.o.mint} yet. A dry run sends nothing, so the plan below is still made. Before a run that pays, send the agent some of that token: devnet USDC comes from https://faucet.circle.com (Solana Devnet); on a test validator scripts/make-test-mint.ts makes a test token of your own`);
          return;
        }
        throw new Error(`agent token account not found: the agent ${this.sender} holds no tokens of the mint ${this.o.mint} yet (its token account would be ${this.senderTokenAccount}). Send the agent some of that token before it pays: devnet USDC comes from https://faucet.circle.com (Solana Devnet); on a test validator scripts/make-test-mint.ts makes a test token of your own`);
      }
      throw e;
    }
  }

  async payAll(list: { address: string; amount: string }[]): Promise<PaymentResult[]> {
    const out: PaymentResult[] = [];
    for (const r of list) out.push(await this.pay(r.address, r.amount));
    return out;
  }

  /** One payment. `amount` is in token units as a decimal string, e.g. "2.5" USDC. Never throws. */
  async pay(recipient: string, amount: string): Promise<PaymentResult> {
    if (this.decimals < 0) await this.init();
    const { mint } = this.o;
    let raw: bigint;
    // what the recipient check is asked about: the paid mint, or the pricing mint of a devnet test run
    const priced = this.o.checkPricing;
    let checkMint: Address = mint;
    let checkAmount: bigint;
    let vaultFrom: bigint | null = null;
    try {
      if (!isAddress(recipient)) throw new Error("recipient is not a valid address");
      if (recipient === this.sender) throw new Error("recipient is the agent itself");
      raw = parseUiAmount(amount, this.decimals);
      if (this.o.vaultFromAmount !== undefined) vaultFrom = parseUiAmount(this.o.vaultFromAmount, this.decimals);
      checkAmount = raw;
      if (priced) {
        checkMint = priced.mint;
        checkAmount = parseUiAmount(amount, priced.decimals);
      }
    } catch (e) {
      const res: PaymentResult = {
        recipient, amount, status: "invalid", error: msg(e),
        policy: { base: "skip", escalation: "none", final: "skip", action: "none", why: ["invalid input"] },
      };
      this.o.log.event({ event: "payment", sender: this.sender, recipient, amountUi: amount, mint, status: res.status, error: res.error });
      this.o.log.text(`[invalid] ${amount} to ${recipient}: ${res.error}`);
      return res;
    }

    // 1. Noventia (documented POST /v1/public/recipient). A thrown error counts as a network failure.
    let nov: CheckOutcome;
    try {
      nov = await this.o.noventia.checkRecipient({ from: this.sender, to: recipient, mint: checkMint, amount: checkAmount.toString() });
    } catch (e) {
      nov = { ok: false, failure: "network", message: msg(e) };
    }

    // 2. Lookalike check on the agent's own history.
    let risk: LookalikeRisk;
    let lookalike: unknown;
    try {
      const r = await this.o.lookalike(this.sender, recipient);
      // Nothing found in a window that was full says nothing about the history behind it.
      risk = r.risk === "none" && !r.scanned.complete ? "incomplete" : r.risk;
      lookalike = lookalikeEvidence(r);
    } catch (e) {
      risk = "error";
      lookalike = { risk: "error", error: msg(e) };
    }

    // 3. Policy.
    let policy = decide(nov, risk, this.o.policy);
    // The owner's own rule raises an allow to a review. It changes no other decision.
    if (vaultFrom !== null && raw >= vaultFrom && policy.final === "allow") {
      policy = { ...policy, final: "review", action: "vault", why: [...policy.why, `own rule: ${this.o.vaultFromAmount} or more goes through the vault -> review`] };
    }
    const res: PaymentResult = { recipient, amount, policy, status: "not_sent" };

    // 4. Act.
    if (policy.action !== "none") {
      if (this.o.dryRun) res.status = "planned";
      else {
        try {
          if (policy.action === "direct") res.signature = await this.#direct(recipient as Address, raw);
          else {
            const v = await this.#vault(recipient as Address, raw);
            res.signature = v.createdSignature;
            res.vault = v;
          }
          res.status = "sent";
        } catch (e) {
          res.status = "failed";
          res.error = msg(e);
        }
      }
    }

    // 5. Log (redacted by DecisionLog).
    this.o.log.event({
      event: "payment",
      sender: this.sender,
      recipient,
      mint,
      amountUi: amount,
      amountRaw: raw.toString(),
      decimals: this.decimals,
      ...(priced ? { checkPricing: { note: CHECK_PRICING_NOTE, mint: checkMint, decimals: priced.decimals, amountRaw: checkAmount.toString() } } : {}),
      noventia: nov.ok
        ? { ok: true, decision: nov.decision, complete: nov.complete, reasons: nov.reasons, answer: nov.raw }
        : { ok: false, failure: nov.failure, status: nov.status, code: nov.code, message: nov.message },
      lookalike,
      policy,
      action: policy.action,
      status: res.status,
      ...(res.signature ? { signature: res.signature } : {}),
      ...(res.vault ? { vault: res.vault } : {}),
      ...(res.error ? { error: res.error } : {}),
    });
    const nv = nov.ok
      ? `${nov.decision} (${nov.reasons.map((r) => r.code).join(", ")})${nov.decision === "allow" && nov.complete !== true ? " incomplete verdict" : ""}`
      : `check failed: ${nov.failure}`;
    const what = res.vault
      ? `vault ${res.vault.state}, release from ${new Date(Number(res.vault.releaseAt) * 1000).toISOString()}`
      : res.signature ? `tx ${res.signature}` : res.error ? `error: ${res.error}` : "nothing sent";
    this.o.log.text(`[${policy.final} -> ${policy.action}/${res.status}] ${formatUiAmount(raw, this.decimals)} to ${short(recipient)} | noventia ${nv} | lookalike ${risk} | ${what}${priced ? ` | ${CHECK_PRICING_NOTE}` : ""}`);
    return res;
  }

  async #direct(recipient: Address, raw: bigint): Promise<string> {
    const { mint, payer } = this.o;
    const ixs = [];
    let dest = await findAssociatedTokenAddress({ owner: recipient, mint });
    if (this.o.createRecipientAta) {
      const ata = await getCreateAssociatedTokenAccountIdempotentInstruction({ payer, owner: recipient, mint });
      dest = ata.tokenAccount;
      ixs.push(ata);
    } else {
      await checkClassicTokenAccount(this.o.chain.rpc, { tokenAccount: dest, mint, owner: recipient, what: "recipient token account" });
    }
    ixs.push(getTransferCheckedInstruction({ source: this.senderTokenAccount, mint, destination: dest, authority: payer, amount: raw, decimals: this.decimals }));
    return this.o.chain.send(payer, ixs);
  }

  /**
   * Vault ATA + create in ONE transaction, so a failed create cannot leave an orphan vault token account.
   * The vault token account is created by the ATA program in the same transaction, so it is fresh and empty;
   * the sender side is checked first the way prepareTokenCreate does.
   */
  async #vault(recipient: Address, raw: bigint): Promise<VaultRecord> {
    const { chain, programId, mint, payer } = this.o;
    const s = await checkClassicTokenAccount(chain.rpc, { tokenAccount: this.senderTokenAccount, mint, owner: this.sender, what: "agent token account" });
    if (s.amount < raw) throw new Error(`agent token account holds ${s.amount}, less than ${raw}`);
    let nonce = -1;
    for (let i = 0; i < 8 && nonce < 0; i++) {
      const n = this.o.nextNonce() >>> 0;
      const [state] = await findTokenStateAddress({ programId, sender: this.sender, nonce: n });
      const { value } = await chain.rpc.getAccountInfo(state, { encoding: "base64" }).send();
      if (!value) nonce = n;
    }
    if (nonce < 0) throw new Error("no unused vault nonce found");
    const vix = await getCreateVaultTokenAccountInstruction({ programId, payer, sender: this.sender, nonce, mint });
    const cix = await getTokenCreateInstruction({
      programId, sender: payer, recipient, mint, senderTokenAccount: this.senderTokenAccount, nonce, amount: raw,
      delaySeconds: BigInt(this.o.reviewTimerSeconds), rentLamports: await getTokenStateRent(chain.rpc),
    });
    const sig = await chain.send(payer, [vix, cix]);
    const v = await fetchTokenVault(chain.rpc, programId, cix.state);
    if (!v) throw new Error(`create sent (${sig}) but the vault state ${cix.state} is not readable`);
    const rec: VaultRecord = {
      state: cix.state, nonce, vaultTokenAccount: cix.vaultTokenAccount, recipient, mint, amount: v.amount.toString(),
      releaseAt: v.releaseAt.toString(), createdSignature: sig,
    };
    this.o.vaults.append(rec);
    return rec;
  }

  // ---- Later: settle a vault the agent created ---------------------------------------------------

  async readVault(state: Address): Promise<TokenVaultState> {
    const v = await fetchTokenVault(this.o.chain.rpc, this.o.programId, state);
    if (!v) throw new Error(`no live vault at ${state} (already settled, or not this program)`);
    return v;
  }

  /** What can be done with each recorded vault right now (cluster time). */
  async vaultStatus() {
    const now = await this.o.chain.nowUnix();
    const out = [];
    for (const r of this.o.vaults.list()) {
      const v = await fetchTokenVault(this.o.chain.rpc, this.o.programId, r.state);
      out.push(v
        ? { ...r, live: true, canCancel: canCancelToken(v, now), canRelease: canReleaseToken(v, now), canReclaim: canReclaimToken(v, now), reclaimFrom: (v.releaseAt + RECLAIM_DELAY_SECONDS).toString() }
        : { ...r, live: false });
    }
    return { now: now.toString(), vaults: out };
  }

  /** Cancel: the stored sender (this agent), before releaseAt. Everything back to the agent. */
  async cancel(state: Address): Promise<string> {
    return this.#settle("cancel", state);
  }

  /** Reclaim: the stored sender (this agent), once now >= releaseAt + 7 days. Everything back to the agent. */
  async reclaim(state: Address): Promise<string> {
    return this.#settle("reclaim", state);
  }

  /** Release: anyone (here the agent pays the fee), once now >= releaseAt. Tokens to the recipient's ATA. */
  async release(state: Address): Promise<string> {
    return this.#settle("release", state);
  }

  async #settle(op: "cancel" | "release" | "reclaim", state: Address): Promise<string> {
    const { chain, programId, payer } = this.o;
    const v = await this.readVault(state);
    const now = await chain.nowUnix();
    const base = { programId, state, mint: v.mint, vaultTokenAccount: v.vaultTokenAccount };
    let sig: string;
    if (op === "release") {
      if (!canReleaseToken(v, now)) throw new Error(`release opens at ${v.releaseAt} (cluster time now ${now})`);
      const ata = await getCreateAssociatedTokenAccountIdempotentInstruction({ payer, owner: v.recipient, mint: v.mint });
      const ix = getTokenReleaseInstruction({ ...base, recipientTokenAccount: ata.tokenAccount, sender: v.sender });
      sig = await chain.send(payer, this.o.createRecipientAta ? [ata, ix] : [ix]);
    } else {
      if (v.sender !== this.sender) throw new Error(`only the stored sender ${v.sender} can ${op}`);
      if (op === "cancel" && !canCancelToken(v, now)) throw new Error(`cancel closed at ${v.releaseAt} (cluster time now ${now}); release or wait for reclaim`);
      if (op === "reclaim" && !canReclaimToken(v, now)) throw new Error(`reclaim opens at ${v.releaseAt + RECLAIM_DELAY_SECONDS} (cluster time now ${now})`);
      const senderTokenAccount = await findAssociatedTokenAddress({ owner: v.sender, mint: v.mint });
      const p = { ...base, sender: payer, senderTokenAccount };
      sig = await chain.send(payer, [op === "cancel" ? getTokenCancelInstruction(p) : getTokenReclaimInstruction(p)]);
    }
    this.o.log.event({ event: op, state, sender: v.sender, recipient: v.recipient, mint: v.mint, amountRaw: v.amount.toString(), releaseAt: v.releaseAt.toString(), clusterTime: now.toString(), signature: sig });
    this.o.log.text(`[${op}] vault ${state}: tx ${sig}`);
    return sig;
  }
}

function msg(e: unknown): string {
  return e instanceof Error ? e.message : String(e);
}
