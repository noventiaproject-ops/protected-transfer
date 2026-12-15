#!/usr/bin/env bash
# Lean Verify commands for the two Noventia protected-transfer programs on devnet.
#
# Devnet only. Nothing here creates, derives or prints a key. The only step that sends a transaction is
# "publish", and it does so only when you set CONFIRM_PUBLISH=yes and point UPGRADE_KEYPAIR at your own
# existing keypair file. Every other step reads.
#
# Run it from the root of a clone of this repository (WSL2 Ubuntu on Windows; Linux; macOS).
# Needs: bash, git, curl, sha256sum, od, awk, and for steps build/check/publish: Docker.
# For "fallback": the Solana CLI (Agave 4.3.2 or newer). "status" needs only curl.
# For "publish": solana-verify built from the commit named in SOLANA_VERIFY_REV below. The remote job is sent
# with curl, because the devnet verifier refuses a request that has no User-Agent header.
#
# Usage: scripts/lean-verify-devnet.sh <step>
#   selftest   offline: the repo, the verify folders and (if present) the two .so files match what is expected
#   status     read-only: are the two programs on devnet yet, and what does OtterSec's devnet verifier say
#   build      Docker: build both programs in the Lean Verify image and compare with the expected hashes.
#              Works before the programs are deployed.
#   check      Docker + devnet: build in the image and compare with the bytes on chain (after the deploy)
#   fallback   Solana CLI: dump both programs from devnet and hash them by hand (after the deploy)
#   publish    writes the build record on devnet and asks the devnet verifier to repeat it (see the guard below)
#              PUBLISH_ONLY=sol or PUBLISH_ONLY=token does one program; PUBLISH_COMMIT names the commit the
#              deployed programs were built from when HEAD has moved on (default: HEAD).
set -euo pipefail

# ---- fixed facts ---------------------------------------------------------------------------------------
# git object ids of the program sources the two builds recorded in REVIEW.md were made from (git rev-parse HEAD:<path>)
SOURCES="0b7ca154a9c3df233f020e3eb977283c6ead28da:program/ProtectedTransfer
3b0cdc0516b031557aec5106fa79f915ba19ae2a:program/ProtectedTransfer.lean
3f5a8c293dddf3d216f7af4370a75fcad739257d:program/Axioms.lean
00f848359b1cdaf7c12cd6b7acc5b4364752e154:program/lean-toolchain
8eba2bbbb01de950890db73060b4254dd27f4e3e:program/lake-manifest.json
70fdc11899b88d5b99689c47112a622bd7739e6c:config"
SOL_ID=98nkVrG2a1agCdsSVQxGjJDZsn5kVrjU7paHbUrkpR5D       # SOL vault
TOK_ID=8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo       # token vault
DEPLOYER=6FswgyFaF2CisNk97caToQZeRyqzHj9qqufSkZL2yu3H     # public address; upgrade authority per config/devnet-program-ids.json
SOL_NAME=protected_transfer;       SOL_DIR=verify-sol
TOK_NAME=protected_transfer_token; TOK_DIR=verify-token
# The expected hashes and sizes are read from REVIEW.md once the script is in the repo root (see review_* below):
# sha256 of the whole .so file and its size from the current-devnet-build block, and the hash Lean Verify and
# solana-verify use (sha256 of the bytes up to the last byte that is not zero) from the program-hashes
# block. Both files end in zero bytes, so the two numbers differ. Both are correct.
TOOLCHAIN_TAG=4.36.0                                       # program/lean-toolchain
IMAGE=ghcr.io/midtermdev/lean-verify
IMAGE_DIGEST=sha256:5f780b7f969f4e2ec99d20d63da875690b370b39af2e24df62fb6e4dcf6ae381   # what the 4.36.0 tag pointed to on 2026-12-02
RPC=${RPC:-https://api.devnet.solana.com}
SO_DIR=${SO_DIR:-program/build}                           # where your copies of the two .so files are (they are not in git)
OSEC_DEVNET=https://verify-devnet.osec.io
USER_AGENT="protected-transfer-verify (+https://github.com/noventiaproject-ops/protected-transfer)"  # the devnet verifier refuses a request with no User-Agent
SOLANA_VERIFY_REV=64a7fd490b4ea8f8c203d3268c24760529b17208 # Ellipsis-Labs/solana-verifiable-build master, 2026-11-20 (crates.io 0.5.2 refuses devnet)

say()  { printf '%s\n' "$*"; }
fail() { printf 'FAIL: %s\n' "$*" >&2; exit 1; }
need() { command -v "$1" >/dev/null 2>&1 || fail "missing tool: $1"; }

trimmed_hash() { # $1 = file
  local n; n=$(od -An -v -tu1 -w1 "$1" | awk '$1 != 0 { n = NR } END { print n + 0 }')
  head -c "$n" "$1" | sha256sum | cut -c1-64
}
full_hash() { sha256sum "$1" | cut -c1-64; }
size_of()   { wc -c < "$1" | tr -d ' '; }

ROOT=$(git rev-parse --show-toplevel 2>/dev/null) || fail "run this inside the clone"
cd "$ROOT"

review_build() { # $1 = file name; prints "sha256 size" from the current-devnet-build block of REVIEW.md
  awk '/<!-- current-devnet-build:begin -->/{on=1; next} /<!-- current-devnet-build:end -->/{on=0} on' REVIEW.md \
    | awk -v f="$1" '$2 == f { s = $3; gsub(/[(),]/, "", s); print $1, s }'
}
review_trim() { # $1 = program id; prints the lean_verify_sha256 recorded for it on devnet
  awk '/<!-- program-hashes:begin -->/{on=1; next} /<!-- program-hashes:end -->/{on=0} on' REVIEW.md \
    | awk -v id="$1" '$1 == "devnet" && $2 == id { for (i = 3; i <= NF; i++) if ($i ~ /^lean_verify_sha256=/) { sub(/^lean_verify_sha256=/, "", $i); print $i } }'
}
read -r SOL_SHA SOL_SIZE <<<"$(review_build $SOL_NAME.so)"
read -r TOK_SHA TOK_SIZE <<<"$(review_build $TOK_NAME.so)"
SOL_TRIM=$(review_trim "$SOL_ID"); TOK_TRIM=$(review_trim "$TOK_ID")
for v in "$SOL_SHA" "$TOK_SHA" "$SOL_TRIM" "$TOK_TRIM"; do [[ "$v" =~ ^[0-9a-f]{64}$ ]] || fail "could not read the expected hashes from REVIEW.md"; done
[[ "$SOL_SIZE" =~ ^[0-9]+$ && "$TOK_SIZE" =~ ^[0-9]+$ ]] || fail "could not read the expected sizes from REVIEW.md"

expect() { # label got want
  if [ "$2" = "$3" ]; then say "  ok   $1"; else say "  DIFF $1"; say "       got  $2"; say "       want $3"; return 1; fi
}

step_selftest() {
  need git; need sha256sum; need od; need awk; need head
  local bad=0
  say "[selftest] repo and verify folders"
  for d in "$SOL_DIR:$SOL_NAME" "$TOK_DIR:$TOK_NAME"; do
    dir=${d%%:*}; name=${d##*:}
    [ -f "$dir/build.sh" ] && [ -f "$dir/Cargo.toml" ] && [ -f "$dir/Cargo.lock" ] || fail "$dir is incomplete"
    grep -q "^name = \"$name\"\$" "$dir/Cargo.toml" || fail "$dir/Cargo.toml does not name $name"
    say "  ok   $dir builds $name"
  done
  [ "$(cat program/lean-toolchain)" = "leanprover/lean4:v$TOOLCHAIN_TAG" ] || fail "program/lean-toolchain is not v$TOOLCHAIN_TAG"
  say "  ok   program/lean-toolchain is v$TOOLCHAIN_TAG"
  for e in $SOURCES; do
    [ "$(git rev-parse "HEAD:${e#*:}" 2>/dev/null)" = "${e%%:*}" ] || fail "${e#*:} differs from the sources of the recorded builds"
  done
  say "  ok   the program sources (Lean modules, toolchain, lean-svm pin) and config/ are the ones the recorded builds were made from"
  say "  info the .so files also carry a security.txt section (program/SecurityTxt.lean, values in program/security-txt.conf):"
  grep -E '^(project_url|policy|source_code)=' program/security-txt.conf | sed 's/^/         /'
  if grep -q '=FOUNDER-BLANK' program/security-txt.conf; then say "  WARN security-txt.conf still holds FOUNDER-BLANK placeholders: not the build to deploy"; fi
  if [ -f "$SO_DIR"/$SOL_NAME.so ] && [ -f "$SO_DIR"/$TOK_NAME.so ]; then
    say "[selftest] the two .so files in $SO_DIR"
    expect "$SOL_NAME.so size"        "$(size_of "$SO_DIR"/$SOL_NAME.so)"   "$SOL_SIZE" || bad=1
    expect "$SOL_NAME.so sha256"      "$(full_hash "$SO_DIR"/$SOL_NAME.so)" "$SOL_SHA"  || bad=1
    expect "$SOL_NAME.so trimmed"     "$(trimmed_hash "$SO_DIR"/$SOL_NAME.so)" "$SOL_TRIM" || bad=1
    expect "$TOK_NAME.so size"        "$(size_of "$SO_DIR"/$TOK_NAME.so)"   "$TOK_SIZE" || bad=1
    expect "$TOK_NAME.so sha256"      "$(full_hash "$SO_DIR"/$TOK_NAME.so)" "$TOK_SHA"  || bad=1
    expect "$TOK_NAME.so trimmed"     "$(trimmed_hash "$SO_DIR"/$TOK_NAME.so)" "$TOK_TRIM" || bad=1
  else
    say "[selftest] $SO_DIR/*.so not present here; skipped (they are not in git)"
  fi
  [ "$bad" = 0 ] || fail "selftest found a difference"
  say "selftest: OK (nothing sent, no key read)"
}

rpc_account_null() { # $1 = address; prints "yes" if the account does not exist
  local r
  r=$(curl -fsS "$RPC" -H 'content-type: application/json' \
    -d "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"getAccountInfo\",\"params\":[\"$1\",{\"encoding\":\"base64\"}]}")
  case $r in *'"value":null'*) echo yes ;; *) echo no ;; esac
}

step_status() {
  need curl
  say "[status] devnet $RPC (read-only)"
  for id in "$SOL_ID" "$TOK_ID"; do
    if [ "$(rpc_account_null "$id")" = yes ]; then say "  $id: no account on devnet yet"; else say "  $id: account exists"; fi
    say "  OtterSec devnet verifier: $(curl -fsS -A "$USER_AGENT" "$OSEC_DEVNET/status/$id" | tr -d '\n')"
  done
}

step_build() { # builds in the image and compares with the expected hashes; before or after the deploy
  need docker; need git
  for d in "$SOL_DIR:$SOL_NAME:$SOL_TRIM" "$TOK_DIR:$TOK_NAME:$TOK_TRIM"; do
    IFS=: read -r dir name want <<<"$d"
    out=$dir/target/deploy/$name.so
    mkdir -p "$dir/target/deploy"; rm -f "$out"
    say "[build] $name in $IMAGE:$TOOLCHAIN_TAG (this runs lake build, so every proof is checked first)"
    docker run --rm -u "$(id -u):$(id -g)" -v "$PWD:/build" "$IMAGE:$TOOLCHAIN_TAG" \
      sh -c "cd /build && OUT=/build/$out sh $dir/build.sh"
    [ -s "$out" ] || fail "$dir/build.sh wrote no file"
    say "  size    $(size_of "$out")"
    say "  sha256  $(full_hash "$out")"
    expect "$name trimmed hash" "$(trimmed_hash "$out")" "$want" || fail "the image built different bytes for $name"
  done
  say "build: OK (both programs rebuilt in the image match the expected hashes)"
}

step_check() { # the official lean-verify check, once per program, against the chain
  need docker; need git
  [ ! -e verify ] || fail "a file or folder named 'verify' exists in the repo root; remove it first (the tool reads that name)"
  trap 'rm -f verify' EXIT
  for d in "$SOL_DIR:$SOL_ID" "$TOK_DIR:$TOK_ID"; do
    dir=${d%%:*}; id=${d##*:}
    ln -s "$dir" verify    # lean-verify check reads ./verify; this points it at the right folder
    say "[check] $id with $dir against $RPC"
    docker run --rm -u "$(id -u):$(id -g)" -v "$PWD:/build" "$IMAGE:$TOOLCHAIN_TAG" check "$id" "$RPC"
    rm -f verify
    # The tool ends by printing publish commands for a folder named 'verify'. Ignore those; use step "publish".
  done
  say "check: OK (both programs on devnet are the bytes this repository builds)"
}

step_fallback() { # no Docker, no Lean: hash what is on chain by hand
  need solana
  say "[fallback] by hand, from the Solana CLI"
  local d; d=$(mktemp -d)
  for e in "$SOL_ID:$SOL_SIZE:$SOL_SHA:$SOL_TRIM" "$TOK_ID:$TOK_SIZE:$TOK_SHA:$TOK_TRIM"; do
    IFS=: read -r id size sha trim <<<"$e"
    solana program show "$id" --url "$RPC"
    solana program dump "$id" "$d/$id.dump" --url "$RPC"
    say "  dump size: $(size_of "$d/$id.dump") bytes (the .so is $size)"
    expect "$id first $size bytes, sha256" "$(head -c "$size" "$d/$id.dump" | sha256sum | cut -c1-64)" "$sha"
    expect "$id trimmed hash (what Lean Verify compares)" "$(trimmed_hash "$d/$id.dump")" "$trim"
  done
  rm -rf "$d"
}

# One remote job on OtterSec's devnet verifier: it rebuilds the program from the record on chain. It needs no key,
# only the program id and the uploader's public address. The request carries a User-Agent header because that
# server answers 403 to a request with none (solana-verify's own "remote submit-job" sends none). A job that fails
# or a server that does not answer is reported and the script goes on: send the same request again later.
remote_job() { # program id, uploader address
  local r job s i
  r=$(curl -sS -m 60 -A "$USER_AGENT" -X POST "$OSEC_DEVNET/verify-with-signer" -H 'content-type: application/json' \
        -d "{\"program_id\":\"$1\",\"signer\":\"$2\",\"repository\":\"\",\"commit_hash\":\"\"}" 2>&1) \
    || { say "  remote job: the verifier could not be reached: $(printf '%s' "$r" | tr -d '\n' | cut -c1-160)"; return 1; }
  job=$(printf '%s' "$r" | sed -n 's/.*"request_id":"\([^"]*\)".*/\1/p')
  [ -n "$job" ] || { say "  remote job: not started: $(printf '%s' "$r" | tr -d '\n' | cut -c1-160)"; return 1; }
  say "  remote job $job started; it takes a few minutes"
  for i in $(seq 1 60); do
    sleep 15
    s=$(curl -sS -m 30 -A "$USER_AGENT" "$OSEC_DEVNET/job/$job" 2>/dev/null | tr -d '\n' || true)
    case "$s" in
      *'"status":"completed"'*) say "  remote job completed: $(printf '%s' "$s" | cut -c1-260)"; return 0 ;;
      *'"status":"in_progress"'*|*503*|'') ;;
      *) say "  remote job ended without a result: $(printf '%s' "$s" | cut -c1-200)"; return 1 ;;
    esac
  done
  say "  remote job $job is still running; read it later at $OSEC_DEVNET/job/$job"; return 1
}

step_publish() {
  [ "${CONFIRM_PUBLISH:-}" = yes ] || fail "this step writes a record to devnet. Set CONFIRM_PUBLISH=yes to run it."
  [ -n "${UPGRADE_KEYPAIR:-}" ] && [ -r "$UPGRADE_KEYPAIR" ] || fail "set UPGRADE_KEYPAIR to the path of your own existing keypair file (the deployer; this script does not create one)"
  case "$UPGRADE_KEYPAIR" in /*) ;; *) fail "give UPGRADE_KEYPAIR as an absolute path" ;; esac
  case "$UPGRADE_KEYPAIR" in *"'"*) fail "the keypair path holds a quote" ;; esac
  need git; need docker; need curl; need solana-verify
  [ -n "${REPO_URL:-}" ] || fail "set REPO_URL to the public https URL of the repository that holds this commit"
  local commit; commit=${PUBLISH_COMMIT:-$(git rev-parse HEAD)}
  [ -z "$(git status --porcelain --untracked-files=no)" ] || fail "the working tree has uncommitted changes"
  git cat-file -e "$commit^{commit}" 2>/dev/null || fail "commit $commit is not in this clone"
  git ls-remote "$REPO_URL" 2>/dev/null | grep -q "^$commit" || git merge-base --is-ancestor "$commit" HEAD 2>/dev/null \
    || fail "commit $commit is not visible at $REPO_URL; push this exact commit first"
  # solana-verify reads a Solana CLI configuration file before it signs the upload, even when --keypair is given,
  # and stops with "No such file or directory (os error 2)" when there is none. One is written for this run only:
  # the devnet URL and the PATH of your keypair, nothing of the key itself. It is removed when the script ends.
  PUBLISH_WORK=$(mktemp -d); chmod 700 "$PUBLISH_WORK"
  trap 'rm -rf "$PUBLISH_WORK"' EXIT
  printf "json_rpc_url: '%s'\nwebsocket_url: ''\nkeypair_path: '%s'\naddress_labels: {}\ncommitment: confirmed\n" "$RPC" "$UPGRADE_KEYPAIR" > "$PUBLISH_WORK/config.yml"
  local bad=0
  for e in "sol:$SOL_ID:$SOL_NAME:$SOL_DIR" "token:$TOK_ID:$TOK_NAME:$TOK_DIR"; do
    IFS=: read -r which id name dir <<<"$e"
    case "${PUBLISH_ONLY:-both}" in both|"$which") ;; *) say "[publish] $name: skipped (PUBLISH_ONLY=${PUBLISH_ONLY})"; continue ;; esac
    say "[publish] $name ($id) from $REPO_URL @ $commit"
    # the tool asks before it writes the record on chain; answer y only if the two hashes it printed are equal
    if solana-verify --config "$PUBLISH_WORK/config.yml" verify-from-repo -u "$RPC" --program-id "$id" "$REPO_URL" \
         --commit-hash "$commit" --library-name "$name" --workspace-path "$dir" \
         --base-image "$IMAGE@$IMAGE_DIGEST" --keypair "$UPGRADE_KEYPAIR"; then
      remote_job "$id" "${UPLOADER:-$DEPLOYER}" || say "  the record is on chain; only the remote job is left for $name"
    else
      say "  the record of $name was not written (see the lines above)"; bad=1
    fi
  done
  step_status
  return "$bad"
}

case "${1:-}" in
  selftest) step_selftest ;;
  status)   step_status ;;
  build)    step_build ;;
  check)    step_check ;;
  fallback) step_fallback ;;
  publish)  step_publish ;;
  *) sed -n '2,20p' "$0" | sed 's/^# \{0,1\}//'; exit 2 ;;
esac
