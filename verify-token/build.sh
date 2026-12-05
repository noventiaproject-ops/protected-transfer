# Builds the program from the repository root, into "$OUT" (Lean Verify, ghcr.io/midtermdev/lean-verify).
# Same two stages as scripts/build-program.sh: lean-svm, then the security.txt section with the values
# committed in program/security-txt.conf (no environment overrides here, so the rebuild is reproducible).
set -e
unset NOVENTIA_PROJECT_URL NOVENTIA_POLICY_URL NOVENTIA_SOURCE_URL
cd program && lake build && lake build security-txt \
  && lake exe lean-svm build ProtectedTransfer.Token ProtectedTransfer.Token.entrypoint -o "$OUT.lean-svm" \
  && lake exe security-txt "$OUT.lean-svm" "$OUT" token && rm -f "$OUT.lean-svm"
