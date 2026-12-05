#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Noventia
# Differential test of payoutStep: the Lean definition (lean-svm SolanaM semantics) vs the unchanged
# product .so files in LiteSVM (REVIEW.md §4.5). Local only: signature checks off, test addresses only,
# no keys, nothing deployed. Optional args: [seed] [random SOL cases] [random token cases]
# (defaults 20261201 200000 100000).
set -euo pipefail
cd "$(dirname "$0")/../program"
# The product binaries must be exactly the current devnet-id build (REVIEW.md §0, "Current devnet build", read
# from between the current-devnet-build markers); this script never rebuilds them. Each program is loaded at
# its declared id (config/devnet-program-ids.json).
check_so() {
  local sums
  sums=$(awk '/<!-- current-devnet-build:begin -->/{on=1; next} /<!-- current-devnet-build:end -->/{on=0} on' ../REVIEW.md \
    | grep -Eo '^[0-9a-f]{64}  protected_transfer(_token)?\.so')
  [ "$(printf '%s\n' "$sums" | wc -l)" = 2 ] || { echo "REVIEW.md: expected two current-devnet-build lines" >&2; return 1; }
  (cd build && sha256sum -c --quiet - <<<"$sums") && echo "product .so sha256 OK (REVIEW.md current devnet build)"
}
check_so
lake build ProtectedTransfer
(cd tests && cargo run --release --quiet --bin payout_diff -- "$@")
# The edge file is independent of the seed; the committed copy must equal what this run generated.
cmp tests/target/payout-diff/PayoutDiffEdges.lean tests/lean/PayoutDiffEdges.lean
echo "kernel-checking $(grep -c '^example' tests/lean/PayoutDiffEdges.lean) edge cases (lake env lean tests/lean/PayoutDiffEdges.lean)"
lake env lean tests/lean/PayoutDiffEdges.lean
echo "edge cases kernel-checked OK"
check_so
