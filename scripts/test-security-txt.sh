#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Noventia
# security.txt checks on the built programs (REVIEW.md §0.2). Local only: reads files, sends nothing, no keys.
#   1. both implementations (program/SecurityTxt.lean and scripts/security_txt.py add) write the same bytes;
#   2. scripts/security_txt.py check: the security.txt parses (solana-security-txt 1.1.3 rules), the
#      .security.txt section covers it, it is outside the loaded segments, and every loaded byte equals the
#      lean-svm output in program/build/base/;
#   3. the reference parser itself (scripts/security-txt-parse, crate solana-security-txt 1.1.3) parses both,
#      and finds nothing in the lean-svm output; query-security-txt too, if it is on PATH;
#   4. the hashes recorded in REVIEW.md, README.md and docs/lean-verify.md equal the build.
# Set ALLOW_PLACEHOLDERS=1 to accept a FOUNDER-BLANK build (it is still never accepted for deploy).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
B="$ROOT/program/build"
T="$(mktemp -d)"; trap 'rm -rf "$T"' EXIT
PH=(); [ "${ALLOW_PLACEHOLDERS:-}" = 1 ] && PH=(--allow-placeholders)
fail=0
for row in "protected_transfer.so:sol" "protected_transfer_token.so:token"; do
  f=${row%%:*}; w=${row##*:}
  python3 "$ROOT/scripts/security_txt.py" add "$B/base/$f" "$T/$f" "$w" >/dev/null
  if cmp -s "$T/$f" "$B/$f"; then echo "ok   $f: Lean and Python implementations write the same bytes"; else echo "FAIL $f: implementations differ"; fail=1; fi
  python3 "$ROOT/scripts/security_txt.py" check "$B/$f" --base "$B/base/$f" "${PH[@]}" || fail=1
done
if command -v cargo >/dev/null; then
  if (cd "$ROOT/scripts/security-txt-parse" && cargo run --quiet --release -- "$B/protected_transfer.so" "$B/protected_transfer_token.so"); then
    echo "ok   solana-security-txt 1.1.3 find_and_parse reads both"
  else echo "FAIL reference parser"; fail=1; fi
  if (cd "$ROOT/scripts/security-txt-parse" && cargo run --quiet --release -- "$B/base/protected_transfer.so" >/dev/null); then
    echo "FAIL the lean-svm output should carry no security.txt"; fail=1
  else echo "ok   the lean-svm output alone has no security.txt (as expected)"; fi
else
  echo "SKIP reference parser (no cargo)"
fi
if command -v query-security-txt >/dev/null; then
  for f in protected_transfer.so protected_transfer_token.so; do
    if query-security-txt "$B/$f" >/dev/null 2>&1; then echo "ok   query-security-txt reads $f"; else echo "FAIL query-security-txt $f"; fail=1; fi
  done
else
  echo "SKIP query-security-txt (not on PATH; cargo install query-security-txt)"
fi
python3 "$ROOT/scripts/record-security-txt-build.py" --check "${PH[@]}" || fail=1
[ "$fail" = 0 ] && echo "security.txt: all checks passed" || { echo "security.txt: FAILED"; exit 1; }
