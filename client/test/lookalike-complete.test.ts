// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
/**
 * The lookalike scan says when it stopped at its limit: `scanned.complete` is false and a reason names it,
 * so "none" from a full window is not read as "the whole history shows nothing".
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import { checkLookalike } from "../src/lookalike/check.ts";

const SENDER = "4Nd1mBQtrMJVYVfKf2PJy9NZUZdTAsp7D4xWLs4gDB4T";
const RECIPIENT = "9WzDXwBbmkg8ZTbNMqUxvQRAyrZzDsGYdLVL9zYtAWWM";

function readerOf(count: number) {
  const asked: number[] = [];
  return {
    asked,
    reader: {
      async signatures(_address: string, max: number) {
        asked.push(max);
        return Array.from({ length: count }, (_, i) => ({ signature: `TEST_SIG_${i}`, slot: 1000 - i, err: null, blockTime: 1_800_000_000 - i }));
      },
      async transactions(sigs: string[]) {
        return sigs.map(() => null);
      },
    },
  };
}

test("a scan that ends before its limit is complete", async () => {
  const { reader } = readerOf(3);
  const r = await checkLookalike(SENDER, RECIPIENT, { reader: reader as any, maxSignatures: 5 });
  assert.equal(r.scanned.complete, true);
  assert.equal(r.risk, "none");
  assert.deepEqual(r.reasons, []);
});

test("a scan that fills its limit is not complete, and says so", async () => {
  const { reader, asked } = readerOf(5);
  const r = await checkLookalike(SENDER, RECIPIENT, { reader: reader as any, maxSignatures: 5 });
  assert.deepEqual(asked, [5]);
  assert.equal(r.scanned.complete, false);
  assert.equal(r.risk, "none");
  assert.equal(r.reasons.length, 1);
  assert.match(r.reasons[0], /older history was not read/);
});
