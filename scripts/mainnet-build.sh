#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Noventia
# Build both programs for YOUR program ids (mainnet), in a throwaway copy of this commit. Nothing is deployed.
#
#   scripts/mainnet-build.sh --sol-program-id <MAINNET_SOL_PROGRAM_ID> --token-program-id <MAINNET_TOKEN_PROGRAM_ID> \
#       --out <DIR> [--docker] [--skip-tests] [--lake-cache <program/.lake of an earlier build>]
#
# Takes two PUBLIC addresses (print them with `solana address -k <your program keypair file>`); it never reads a
# keypair. Steps, all in a temporary copy (your working tree is not modified):
#   1. git archive HEAD into a temp folder (refuses if program/, config/ or scripts/ have uncommitted changes);
#   2. scripts/gen-declared-id.py writes program/ProtectedTransfer/DeclaredId.lean with your ids;
#      config/devnet-program-ids.json in the COPY gets your ids too, because the Rust tests read that path;
#   3. builds: `lake build` (checks every proof) + `lake exe lean-svm build` for both programs,
#      natively (elan with Lean v4.36.0) or with --docker in the Lean Verify image used by scripts/lean-verify-devnet.sh;
#   4. runs the LiteSVM tests (cargo) against the new .so files loaded at your ids (skip with --skip-tests);
#   5. checks that the eight id words are compiled into the .so files;
#   6. writes to --out: both .so, hashes.txt (REVIEW.md lines), DeclaredId.lean, <cluster>-program-ids.json.
# Then: scripts/record-program-hashes.py --hashes <DIR>/hashes.txt records the lines in REVIEW.md, which is what
# scripts/mainnet-deploy-check.py checks the chain against. Commit DeclaredId.lean and the json on a branch of your own and
# make it public, so Lean Verify can rebuild the same bytes from that commit.
#
# --cluster devnet builds the same code for devnet ids (the Friday rehearsal: new devnet program ids you create;
# or the published devnet ids, which reproduces the REVIEW.md devnet hashes of the earlier build).
# --allow-known-ids-for-test lets the published devnet ids stand in for mainnet ids in an offline test.
# --deployer <PUBKEY> (optional) only checks that it is not the devnet deployer (mainnet needs a new one).
set -euo pipefail
ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
IMAGE=ghcr.io/midtermdev/lean-verify@sha256:5f780b7f969f4e2ec99d20d63da875690b370b39af2e24df62fb6e4dcf6ae381  # the 4.36.0 tag on 2026-12-02, as in lean-verify-devnet.sh
DEVNET_SOL=98nkVrG2a1agCdsSVQxGjJDZsn5kVrjU7paHbUrkpR5D
DEVNET_TOK=8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo
DEVNET_DEPLOYER=6FswgyFaF2CisNk97caToQZeRyqzHj9qqufSkZL2yu3H
die() { printf 'REFUSED: %s\n' "$*" >&2; exit 2; }
say() { printf '%s\n' "$*"; }

cluster=mainnet; sol=""; tok=""; out=""; docker=0; tests=1; cache=""; allow_known=0; deployer=""
while [ $# -gt 0 ]; do
  case $1 in
    --sol-program-id)   [ $# -ge 2 ] || die "--sol-program-id needs a value"; sol=$2; shift 2 ;;
    --token-program-id) [ $# -ge 2 ] || die "--token-program-id needs a value"; tok=$2; shift 2 ;;
    --out)              [ $# -ge 2 ] || die "--out needs a value"; out=$2; shift 2 ;;
    --deployer)         [ $# -ge 2 ] || die "--deployer needs a value"; deployer=$2; shift 2 ;;
    --cluster)          [ $# -ge 2 ] || die "--cluster needs a value"; cluster=$2; shift 2 ;;
    --lake-cache)       [ $# -ge 2 ] || die "--lake-cache needs a value"; cache=$2; shift 2 ;;
    --docker)           docker=1; shift ;;
    --skip-tests)       tests=0; shift ;;
    --allow-known-ids-for-test) allow_known=1; shift ;;
    -h|--help)          sed -n '4,25p' "$0" | sed 's/^# \{0,1\}//'; exit 0 ;;
    *)                  die "unknown option: $1" ;;
  esac
done
case $cluster in devnet|mainnet) ;; *) die "--cluster must be devnet or mainnet" ;; esac
[ -n "$sol" ] && [ -n "$tok" ] && [ -n "$out" ] || die "--sol-program-id, --token-program-id and --out are required"
case "$sol$tok" in *'['*|*'<'*|*'>'*) die "replace the placeholders with your public program ids" ;; esac
if [ "$cluster" = mainnet ] && [ "$allow_known" = 0 ]; then
  for x in "$sol" "$tok"; do
    [ "$x" != "$DEVNET_SOL" ] && [ "$x" != "$DEVNET_TOK" ] || die "$x is a devnet program id; mainnet needs your own mainnet ids"
  done
fi
for x in "$sol" "$tok"; do
  [ "$x" != "$DEVNET_DEPLOYER" ] || die "$x is the devnet deployer wallet, not a program id"
done
if [ "$cluster" = mainnet ] && [ "$deployer" = "$DEVNET_DEPLOYER" ]; then
  die "the devnet deployer $DEVNET_DEPLOYER must not deploy or own the mainnet programs; create a new deployer keypair"
fi
cd "$ROOT"
[ -z "$(git status --porcelain -- program config scripts)" ] || die "program/, config/ or scripts/ have uncommitted changes; commit or stash them first"
mkdir -p "$out"; out=$(cd "$out" && pwd)

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
say "[1/6] copy of $(git rev-parse --short HEAD) in a temporary folder"
git archive HEAD | tar -x -C "$work"

say "[2/6] declared ids for $cluster"
python3 "$ROOT/scripts/gen-declared-id.py" --cluster "$cluster" --sol-program "$sol" --token-program "$tok" \
  --out "$work/program/ProtectedTransfer/DeclaredId.lean"
# the pause account and the program data account are derived from the ids, so they are written with them
python3 "$ROOT/scripts/gen-pause-ids.py" --cluster "$cluster" --sol-program "$sol" --token-program "$tok" \
  --out "$work/program/ProtectedTransfer/PauseIds.lean"
python3 - "$work/config/devnet-program-ids.json" "$out/$cluster-program-ids.json" "$cluster" "$sol" "$tok" <<'PY'
import json, sys
harness, outp, cluster, sol, tok = sys.argv[1:]
j = {"_comment": "Public addresses only. Program ids for the %s build made by scripts/mainnet-build.sh." % cluster,
     "cluster": cluster, "solProgram": sol, "tokenProgram": tok}
open(outp, "w").write(json.dumps(j, indent=2) + "\n")
published = (sol, tok) == ("98nkVrG2a1agCdsSVQxGjJDZsn5kVrjU7paHbUrkpR5D", "8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo")
h = json.load(open(harness))  # "devnet" here makes the tests also compare with the published devnet ids
h.update({"cluster": "devnet" if published else cluster + "-build", "solProgram": sol, "tokenProgram": tok})
open(harness, "w").write(json.dumps(h, indent=2) + "\n")   # the tests in the copy read this path
PY
cp "$work/program/ProtectedTransfer/DeclaredId.lean" "$out/DeclaredId.lean"

if [ -n "$cache" ]; then
  [ -d "$cache/packages/lean-svm" ] || die "--lake-cache must be an earlier program/.lake folder"
  say "      reusing lake packages from $cache (copied; the original is not modified)"
  cp -a "$cache" "$work/program/.lake"
fi

say "[3/6] build (lake build checks every proof first)"
build_cmd='cd program && lake build && mkdir -p build && lake exe lean-svm build ProtectedTransfer.Program ProtectedTransfer.entrypoint -o build/protected_transfer.so && lake exe lean-svm build ProtectedTransfer.Token ProtectedTransfer.Token.entrypoint -o build/protected_transfer_token.so && lake env lean Axioms.lean > build/axioms.log'
if [ "$docker" = 1 ]; then
  command -v docker >/dev/null || die "docker not found"
  docker run --rm -u "$(id -u):$(id -g)" -v "$work:/build" "$IMAGE" sh -c "cd /build && $build_cmd"
else
  command -v lake >/dev/null || die "lake not found: install elan (Lean v4.36.0), or use --docker"
  (cd "$work" && sh -c "$build_cmd")
fi
[ -s "$work/program/build/protected_transfer.so" ] && [ -s "$work/program/build/protected_transfer_token.so" ] || die "the build wrote no .so"

if [ "$tests" = 1 ]; then
  say "[4/6] LiteSVM tests at the new ids"
  command -v cargo >/dev/null || die "cargo not found (install Rust), or pass --skip-tests and run the tests later"
  (cd "$work/program/tests" && CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$work/target} cargo run --quiet --bin pt-tests | tee "$out/test-sol.txt" | tail -1)
  (cd "$work/program/tests" && CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$work/target} cargo run --quiet --bin token | tee "$out/test-token.txt" | tail -1)
  if ! grep -q ' 0 failed' "$out/test-sol.txt" || ! grep -q ' 0 failed' "$out/test-token.txt"; then
    die "tests failed; see $out/test-*.txt"
  fi
else
  say "[4/6] tests skipped (--skip-tests)"
fi

say "[5/6] ids compiled into the .so files, and hashes"
cp "$work/program/build/protected_transfer.so" "$work/program/build/protected_transfer_token.so" "$out/"
cp "$work/program/build/axioms.log" "$out/" 2>/dev/null || true
max_delay=$(sed -n 's/^abbrev maxDelay *: UInt64 := \([0-9]*\).*/\1/p' "$work/program/ProtectedTransfer/Program.lean")
[ -n "$max_delay" ] || die "could not read maxDelay from Program.lean"
say "      maxDelay in this build: $max_delay s"
python3 - "$out" "$cluster" "$sol" "$tok" "$ROOT/scripts/gen-declared-id.py" "$max_delay" "$(git rev-parse HEAD)" <<'PY'
import hashlib, importlib.util, sys
out, cluster, sol, tok, gen, max_delay, commit = sys.argv[1:]
spec = importlib.util.spec_from_file_location("g", gen); g = importlib.util.module_from_spec(spec); spec.loader.exec_module(g)
lines = []
for name, pid, label in (("protected_transfer.so", sol, "SOL vault"), ("protected_transfer_token.so", tok, "token vault")):
    b = open("%s/%s" % (out, name), "rb").read()
    for w in g.words(pid):  # lddw keeps a 64-bit immediate as two 32-bit halves
        v = int(w, 16)
        for half in (v & 0xFFFFFFFF, v >> 32):
            if half.to_bytes(4, "little") not in b:
                sys.exit("id word %s of %s not found in %s" % (w, pid, name))
    full = hashlib.sha256(b).hexdigest(); trim = hashlib.sha256(b.rstrip(b"\0")).hexdigest()
    print("  %-28s %6d bytes  sha256 %s" % (name, len(b), full))
    print("  %-28s %6s        Lean Verify %s" % ("", "", trim))
    lines.append("%s %s lean_verify_sha256=%s size=%d sha256=%s max_delay=%s source=%s (%s, %s)" % (cluster, pid, trim, len(b), full, max_delay, commit[:12], name, label))
open("%s/hashes.txt" % out, "w").write("\n".join(lines) + "\n")
PY

say "[6/6] written to $out:"
(cd "$out" && ls -1)
say ""
say "Next: scripts/record-program-hashes.py --hashes $out/hashes.txt   (records them in REVIEW.md)"
say "Nothing was deployed or sent."
