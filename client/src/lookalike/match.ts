/**
 * Lookalike match rule.
 *
 * Two base58 addresses A and B "look alike" when ALL of these hold:
 *   1. A !== B (exact string compare; base58 is case-sensitive),
 *   2. the first `prefix` characters are identical,
 *   3. the last `suffix` characters are identical.
 * Everything in between may differ ("different middle").
 *
 * Default: prefix 3, suffix 3. This is the rule Bitquery used to count poisoned
 * Solana wallets, and it is a superset of what wallet apps show (usually 4…4),
 * so any fake ground to fool a 4…4 display also matches. With 58 symbols, the
 * chance that two unrelated addresses share 3+3 characters is 58^-6 ≈ 2.6e-11
 * per pair, so false alarms from honest history are negligible.
 */
export interface MatchRule {
  prefix: number;
  suffix: number;
}

export const DEFAULT_RULE: MatchRule = { prefix: 3, suffix: 3 };

export function sharedPrefix(a: string, b: string): number {
  let n = 0;
  while (n < a.length && n < b.length && a[n] === b[n]) n++;
  return n;
}

export function sharedSuffix(a: string, b: string): number {
  let n = 0;
  while (n < a.length && n < b.length && a[a.length - 1 - n] === b[b.length - 1 - n]) n++;
  return n;
}

export function looksAlike(a: string, b: string, rule: MatchRule = DEFAULT_RULE): boolean {
  if (!Number.isInteger(rule.prefix) || !Number.isInteger(rule.suffix) || rule.prefix < 1 || rule.suffix < 1) {
    throw new RangeError("prefix and suffix must be positive integers");
  }
  if (a === b) return false;
  if (a.length < rule.prefix + rule.suffix || b.length < rule.prefix + rule.suffix) return false;
  return a.slice(0, rule.prefix) === b.slice(0, rule.prefix) && a.slice(-rule.suffix) === b.slice(-rule.suffix);
}
