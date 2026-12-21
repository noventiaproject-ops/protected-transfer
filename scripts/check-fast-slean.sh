#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Noventia
# A quick local check of the proofs and the Lean tests with slean (https://github.com/vjeux/slean), a drop-in
# Lean 4 toolchain, pinned to one exact release. For checks alone.
#
# The builds that are deployed and the verified builds use stock Lean, the version in program/lean-toolchain,
# through ./scripts/build-program.sh. This script changes neither that file nor any deploy script, and it removes
# what it built when it ends, so no file made by slean stays where a deploy would read it.
#
# It runs: lake build (the kernel checks every theorem), the axioms report, both programs and both example
# callers built with lean-svm, their sha256 against the build recorded in REVIEW.md, the LiteSVM tests, the
# differential test with its kernel-checked edge cases, and the security.txt test.
#
#   ./scripts/check-fast-slean.sh
set -euo pipefail
SLEAN="vjeux/slean:v4.36.0-slean.1.8.0"   # one exact release; change it by hand, with a new run of the comparison below
STOCK="leanprover/lean4:v4.36.0"
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
[ "$(cat program/lean-toolchain)" = "$STOCK" ] || { echo "program/lean-toolchain is not $STOCK: this slean release matches that version alone"; exit 1; }
command -v elan >/dev/null || { echo "elan is not on PATH"; exit 1; }
elan toolchain list | grep -q "^${SLEAN}\b" || elan toolchain install "$SLEAN"
clean() {
  rm -rf "$ROOT/program/build" "$ROOT/program/.lake/build" "$ROOT/program/.lake/config" "$ROOT"/program/.lake/packages/*/.lake/build \
    "$ROOT/examples/cpi-caller/build" "$ROOT/examples/cpi-caller/.lake/build" "$ROOT/examples/cpi-caller/.lake/config" "$ROOT"/examples/cpi-caller/.lake/packages/*/.lake/build
}
trap clean EXIT
clean
export ELAN_TOOLCHAIN="$SLEAN"
export SLEAN_CDN=0   # no prebuilt packs from slean's CDN: everything is built here from the pinned sources
(cd program && lean --slean-version >/dev/null 2>&1) || { echo "the toolchain in use is not slean"; exit 1; }
echo "toolchain: $SLEAN ($(cd program && lean --version))"
./scripts/build-program.sh
if grep -q "sorryAx" program/build/axioms.log; then echo "a theorem depends on sorryAx"; exit 1; fi
./scripts/test-program.sh
./scripts/test-payout-diff.sh
./scripts/test-security-txt.sh
(
  cd examples/cpi-caller
  lake build && mkdir -p build
  lake exe lean-svm build VaultCaller VaultCaller.entrypoint -o build/vault_caller.so
  lake exe lean-svm build TokenVaultCaller TokenVaultCaller.entrypoint -o build/token_vault_caller.so
  [ -d node_modules ] || npm install --no-audit --no-fund
  VAULT_SO=../../program/build/protected_transfer.so CALLER_SO=build/vault_caller.so npm test
  TOKEN_VAULT_SO=../../program/build/protected_transfer_token.so TOKEN_CALLER_SO=build/token_vault_caller.so npm run test:token
)
echo "check-fast-slean: all checks passed with $SLEAN. The files it built are removed; build what you deploy with ./scripts/build-program.sh and stock Lean."
