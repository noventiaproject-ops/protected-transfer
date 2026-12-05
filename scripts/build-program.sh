#!/usr/bin/env bash
# Build both sBPF programs with lean-svm and check the Lean proofs. Local only, nothing is deployed.
#
# Two stages per program:
#   1. lean-svm writes the program (build/base/*.so): this is the code, unchanged by stage 2.
#   2. SecurityTxt.lean adds the security.txt section (build/*.so, the files to deploy), with the values in
#      program/security-txt.conf; NOVENTIA_PROJECT_URL, NOVENTIA_POLICY_URL and NOVENTIA_SOURCE_URL override
#      them for one build. The values are baked into the binaries: set the final URLs before an upgrade.
set -euo pipefail
cd "$(dirname "$0")/../program"
lake build
lake build security-txt
mkdir -p build/base
lake exe lean-svm build ProtectedTransfer.Program ProtectedTransfer.entrypoint -o build/base/protected_transfer.so
lake exe lean-svm build ProtectedTransfer.Token ProtectedTransfer.Token.entrypoint -o build/base/protected_transfer_token.so
lake exe security-txt build/base/protected_transfer.so build/protected_transfer.so sol
lake exe security-txt build/base/protected_transfer_token.so build/protected_transfer_token.so token
lake env lean Axioms.lean | tee build/axioms.log
(cd build/base && echo "lean-svm output (code only):" && sha256sum *.so)
(cd build && echo "with security.txt (to deploy):" && sha256sum *.so)
