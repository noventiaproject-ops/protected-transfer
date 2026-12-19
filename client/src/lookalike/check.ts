import { DEFAULT_RULE, looksAlike, sharedPrefix, sharedSuffix, type MatchRule } from "./match.ts";
import { SolanaReader, type ParsedTx, type RpcOptions } from "./rpc.ts";
import { extractTransfers, type Transfer } from "./transfers.ts";

export const KNOWN_MINTS: Record<string, string> = {
  EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v: "USDC",
  Es9vMFrzaCERmJfrF4H2FYD4KCoNkY11McCe8BenwNYB: "USDT",
};

export interface CheckOptions {
  rule?: MatchRule;
  /** How many of the sender's most recent signatures to scan (default 200). */
  maxSignatures?: number;
  /** Only look at history strictly older than this signature (replay "what the wallet looked like then"). */
  before?: string;
  /** SOL transfers at or below this many lamports count as dust (default 1_000_000 = 0.001 SOL). */
  dustLamports?: bigint;
  /** Known-mint token transfers at or below this UI amount count as dust (default 0.01). Unknown mints always count. */
  dustTokenUi?: number;
  /** "mainnet-beta" (default) or "devnet"/"testnet"; only affects explorer links. */
  cluster?: "mainnet-beta" | "devnet" | "testnet";
  rpc?: RpcOptions;
  /** Inject a reader (tests use a fixture-backed one). */
  reader?: Pick<SolanaReader, "signatures" | "transactions">;
}

export interface Evidence {
  signature: string;
  explorer: string;
  timestamp: string | null;
  slot: number;
  direction: "out" | "in";
  from: string;
  to: string;
  kind: "SOL" | "TOKEN";
  mint?: string;
  token?: string;
  amount: string;
  uiAmount: string;
  dust?: boolean;
  /** true when the sender did not sign this "outgoing" transfer. */
  spoofed?: boolean;
}

export interface LookalikeMatch {
  /** The address the sender paid before that the recipient imitates. */
  address: string;
  sharedPrefix: number;
  sharedSuffix: number;
  paymentsToIt: Evidence[];
}

export interface CheckResult {
  sender: string;
  recipient: string;
  rule: MatchRule;
  /**
   * What was read. `complete` is false when the read stopped at `maxSignatures`: older history of the sender was not
   * read, so `risk: "none"` says only that the newest transactions show nothing.
   */
  scanned: { signatures: number; transactions: number; newest: string | null; oldest: string | null; before?: string; complete: boolean };
  /** (a) recipient looks like one or more addresses the sender paid before. */
  lookalike: boolean;
  matches: LookalikeMatch[];
  /** (b) value (dust or fake tokens) that the recipient itself sent to the sender. */
  dustFromRecipient: Evidence[];
  /**
   * Transfers that show the SENDER paying the recipient although the sender did not sign them
   * (e.g. a Token-2022 fake token moved out of an account the attacker created for the victim
   * with a delegate they control). They plant the fake in the wallet's "sent" history.
   */
  spoofedPaymentsToRecipient: Evidence[];
  /** Exact earlier payments to the recipient (note: a $10 "test" to a fake still counts here). */
  recipientPaidBefore: Evidence[];
  /** Other senders in history that imitate a past payee (poisoning attempts not about this recipient). */
  otherLookalikeSenders: { address: string; imitates: string; evidence: Evidence[] }[];
  risk: "high" | "medium" | "none";
  reasons: string[];
}

export async function checkLookalike(sender: string, recipient: string, opts: CheckOptions = {}): Promise<CheckResult> {
  const rule = opts.rule ?? DEFAULT_RULE;
  const maxSignatures = opts.maxSignatures ?? 200;
  const dustLamports = opts.dustLamports ?? 1_000_000n;
  const dustTokenUi = opts.dustTokenUi ?? 0.01;
  const cluster = opts.cluster ?? "mainnet-beta";
  const reader = opts.reader ?? new SolanaReader(opts.rpc);

  const listed = await reader.signatures(sender, maxSignatures, opts.before);
  const sigs = listed.filter((s) => !s.err);
  const txs = (await reader.transactions(sigs.map((s) => s.signature))).filter((t): t is ParsedTx => t !== null);
  const transfers = txs.flatMap(extractTransfers);
  return analyse(sender, recipient, transfers, {
    rule, dustLamports, dustTokenUi, cluster,
    scanned: {
      signatures: sigs.length,
      transactions: txs.length,
      newest: sigs[0]?.signature ?? null,
      oldest: sigs[sigs.length - 1]?.signature ?? null,
      ...(opts.before ? { before: opts.before } : {}),
      // A full window can hide the payments that would show a lookalike: many small transfers to the sender fill it.
      complete: listed.length < maxSignatures,
    },
  });
}

/** Pure part: decide from already-extracted transfers. */
export function analyse(
  sender: string,
  recipient: string,
  transfers: Transfer[],
  o: { rule: MatchRule; dustLamports: bigint; dustTokenUi: number; cluster: string; scanned: CheckResult["scanned"] },
): CheckResult {
  const isDust = (t: Transfer) =>
    t.kind === "SOL"
      ? BigInt(t.amount) <= o.dustLamports
      : !(t.mint && KNOWN_MINTS[t.mint]) || Number(t.uiAmount) <= o.dustTokenUi;
  const ev = (t: Transfer, direction: "out" | "in"): Evidence => ({
    signature: t.signature,
    explorer: `https://explorer.solana.com/tx/${t.signature}${o.cluster === "mainnet-beta" ? "" : `?cluster=${o.cluster}`}`,
    timestamp: t.blockTime === null ? null : new Date(t.blockTime * 1000).toISOString(),
    slot: t.slot,
    direction,
    from: t.from,
    to: t.to,
    kind: t.kind,
    ...(t.mint ? { mint: t.mint, token: KNOWN_MINTS[t.mint] ?? "unknown mint" } : {}),
    amount: t.amount,
    uiAmount: t.uiAmount,
    ...(direction === "in" ? { dust: isDust(t) } : {}),
  });
  const oldestFirst = (a: Evidence, b: Evidence) => a.slot - b.slot;

  // A payment only counts as "the sender paid X" if the sender signed that transaction.
  const outgoing = transfers.filter((t) => t.from === sender && t.to !== sender && t.signers.includes(sender));
  const spoofed = transfers.filter((t) => t.from === sender && t.to !== sender && !t.signers.includes(sender));
  const incoming = transfers.filter((t) => t.to === sender && t.from !== sender);

  // Every address the sender paid: the wallet (owner) and, for tokens, the raw token account too.
  const paidTo = new Map<string, Transfer[]>();
  for (const t of outgoing) {
    for (const a of new Set([t.to, t.toTokenAccount].filter((x): x is string => !!x))) {
      paidTo.set(a, [...(paidTo.get(a) ?? []), t]);
    }
  }

  const matches: LookalikeMatch[] = [];
  for (const [addr, ts] of paidTo) {
    if (looksAlike(recipient, addr, o.rule)) {
      matches.push({
        address: addr,
        sharedPrefix: sharedPrefix(recipient, addr),
        sharedSuffix: sharedSuffix(recipient, addr),
        paymentsToIt: dedupe(ts.map((t) => ev(t, "out"))).sort(oldestFirst),
      });
    }
  }
  const fromRecipient = dedupe(incoming.filter((t) => t.from === recipient || t.fromTokenAccount === recipient || t.signers.includes(recipient)).map((t) => ev(t, "in"))).sort(oldestFirst);
  const dustFromRecipient = fromRecipient.filter((e) => e.dust);
  const spoofedPaymentsToRecipient = dedupe(
    spoofed.filter((t) => t.to === recipient || t.toTokenAccount === recipient).map((t) => ({ ...ev(t, "out"), spoofed: true })),
  ).sort(oldestFirst);
  const recipientPaidBefore = dedupe((paidTo.get(recipient) ?? []).map((t) => ev(t, "out"))).sort(oldestFirst);

  const others = new Map<string, { address: string; imitates: string; evidence: Evidence[] }>();
  for (const t of incoming) {
    if (t.from === recipient) continue;
    for (const addr of paidTo.keys()) {
      if (looksAlike(t.from, addr, o.rule)) {
        const k = t.from + "|" + addr;
        const cur = others.get(k) ?? { address: t.from, imitates: addr, evidence: [] };
        cur.evidence.push(ev(t, "in"));
        others.set(k, cur);
      }
    }
  }

  const reasons: string[] = [];
  for (const m of matches) {
    reasons.push(`recipient shares first ${m.sharedPrefix} / last ${m.sharedSuffix} characters with ${m.address}, which the sender paid ${m.paymentsToIt.length} time(s)`);
  }
  if (dustFromRecipient.length) reasons.push(`recipient sent the sender ${dustFromRecipient.length} dust/fake-token transfer(s)`);
  if (spoofedPaymentsToRecipient.length) reasons.push(`${spoofedPaymentsToRecipient.length} transfer(s) in the sender's history show the sender paying the recipient although the sender did not sign them (planted history)`);
  if (matches.length && recipientPaidBefore.length) reasons.push(`sender already paid the recipient ${recipientPaidBefore.length} time(s); a test payment to a lookalike does not make it safe`);
  if (!o.scanned.complete) reasons.push(`only the sender's newest ${o.scanned.signatures} transaction(s) were read; older history was not read`);
  const poisoned = dustFromRecipient.length > 0 || spoofedPaymentsToRecipient.length > 0;
  const risk = matches.length && poisoned ? "high" : matches.length || poisoned ? "medium" : "none";

  return {
    sender,
    recipient,
    rule: o.rule,
    scanned: o.scanned,
    lookalike: matches.length > 0,
    matches,
    dustFromRecipient,
    spoofedPaymentsToRecipient,
    recipientPaidBefore,
    otherLookalikeSenders: [...others.values()].map((x) => ({ ...x, evidence: dedupe(x.evidence).sort(oldestFirst) })),
    risk,
    reasons,
  };
}

function dedupe(es: Evidence[]): Evidence[] {
  const seen = new Set<string>();
  return es.filter((e) => {
    const k = `${e.signature}|${e.from}|${e.to}|${e.mint ?? ""}|${e.amount}`;
    if (seen.has(k)) return false;
    seen.add(k);
    return true;
  });
}
