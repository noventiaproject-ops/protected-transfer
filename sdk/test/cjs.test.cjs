// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
// The CommonJS build loads with require and has the same exports as the ES module build.
const assert = require("node:assert/strict");
const { test } = require("node:test");

test("require() gives the six calls, send and the error classes", async () => {
  const cjs = require("../dist/index.cjs");
  const esm = await import("../dist/index.js");
  for (const name of ["checkRecipient", "createVault", "cancel", "release", "reclaim", "getVault", "send", "parseVaultError"]) assert.equal(typeof cjs[name], "function", name);
  for (const name of ["VaultError", "VaultStateError", "RecipientCheckError", "SendError"]) assert.equal(typeof cjs[name], "function", name);
  assert.deepEqual(Object.keys(cjs).sort(), Object.keys(esm).sort());
  assert.equal(cjs.DEVNET_PROGRAMS.sol, "98nkVrG2a1agCdsSVQxGjJDZsn5kVrjU7paHbUrkpR5D");
});
