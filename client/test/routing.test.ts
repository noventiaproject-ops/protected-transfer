// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
/**
 * chooseTransferPath: allow + complete -> direct; review / incomplete allow -> vault; block -> block.
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import { chooseTransferPath, type CheckVerdict } from "../src/routing.ts";

test("allow with a complete read goes direct", () => {
  assert.equal(chooseTransferPath("allow", true), "direct");
});

test("allow without a complete read goes to the vault", () => {
  for (const c of [false, undefined, null, "true", 1, 0, {}, []]) {
    assert.equal(chooseTransferPath("allow", c), "vault", `completeness=${JSON.stringify(c)}`);
  }
});

test("review goes to the vault, completeness ignored", () => {
  assert.equal(chooseTransferPath("review", true), "vault");
  assert.equal(chooseTransferPath("review", false), "vault");
  assert.equal(chooseTransferPath("review", undefined), "vault");
});

test("block stays block, completeness ignored", () => {
  assert.equal(chooseTransferPath("block", true), "block");
  assert.equal(chooseTransferPath("block", false), "block");
  assert.equal(chooseTransferPath("block", undefined), "block");
});

test("unknown verdict throws RangeError", () => {
  assert.throws(() => chooseTransferPath("maybe" as CheckVerdict, true), RangeError);
  assert.throws(() => chooseTransferPath("" as CheckVerdict, true), RangeError);
  assert.throws(() => chooseTransferPath(undefined as unknown as CheckVerdict, true), RangeError);
});
