#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Noventia
# Deploy both Noventia protected-transfer programs to Solana DEVNET, then check the deployed bytes.
#
# Usage:
#   ./scripts/deploy-devnet.sh --fee-payer <keypair.json> --sol-program <keypair.json> \
#       --token-program <keypair.json> [--url devnet] [--build] [--check-only]
#   ./scripts/deploy-devnet.sh --selftest-ids     (no keys, no network: checks the id lock and --final refusal)
#
#   --fee-payer       keypair that pays and becomes the upgrade authority. Its address must be the
#                     deployer 6FswgyFaF2CisNk97caToQZeRyqzHj9qqufSkZL2yu3H.
#   --sol-program     program keypair for protected_transfer.so. Its address must be
#                     98nkVrG2a1agCdsSVQxGjJDZsn5kVrjU7paHbUrkpR5D.
#   --token-program   program keypair for protected_transfer_token.so. Its address must be
#                     8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo.
#   --url             devnet (default) or an RPC URL. Mainnet is always refused.
#   --build           rebuild both .so files first (scripts/build-program.sh). Without it, the
#                     prebuilt program/build/*.so must exist.
#   --check-only      run every preflight check (ids, CLI version, URL, keypair addresses, genesis hash,
#                     build, sha256 vs REVIEW.md) and stop. Sends no transaction.
#
# Id lock:
#   * The three addresses are locked below (LOCK_*) and in config/devnet-program-ids.json and
#     program/ProtectedTransfer/DeclaredId.lean; scripts/check-program-ids.py checks that all agree.
#   * Any keypair whose `solana address -k` differs from its locked address is refused before anything
#     is sent. Both programs also reject every instruction at any other program id (IncorrectProgramId).
#
# Safety:
#   * This script never generates, derives or prints a private key. It only passes your keypair
#     paths to the solana CLI and prints public addresses (`solana address -k`).
#   * It refuses any URL containing "mainnet" and any cluster whose genesis hash is not devnet's:
#       EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG
#     Source: ClusterType::Devnet in the Solana SDK
#     https://github.com/solana-labs/solana/blob/master/sdk/src/genesis_config.rs
#     and confirmed with getGenesisHash on https://api.devnet.solana.com on 2026-12-01.
#   * It refuses to deploy a .so whose sha256 differs from the "Current devnet build" lines in
#     REVIEW.md (between the current-devnet-build markers; older recorded hashes are not accepted).
#   * It does not pass --final and refuses to run if --final (or set-upgrade-authority) is passed to it.
#     The programs stay upgradeable by the deployer. See the reminder printed at the end.
#
# Deployed-bytes check (agave cli/src/program.rs, process_dump): `solana program dump` writes the ProgramData account's bytes after its
# metadata header, i.e. the ELF followed by zero padding up to the account's allocated length.
# So the script compares the first N bytes of the dump, N = size of the local .so, with the local
# .so (sha256 of that prefix must equal the REVIEW.md value), and also checks that every byte after
# N is zero. It does not "trim trailing zeros", because a valid ELF may itself end in zero bytes.
#
# Requires: solana CLI (Agave 4.3.2 or newer; checked before any network call), curl, python3, sha256sum, and lake + lean-svm when --build is used.
set -euo pipefail

DEVNET_GENESIS="EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG"
# Oldest solana CLI verified to load both SBPF v3 .so files (REVIEW.md §6.1). Older CLIs, and every
# Solana Labs 1.x CLI, reject them locally ("ELF error: Offset or value is out of bounds" on 1.18.26).
MIN_AGAVE_CLI="4.3.2"
# Locked public addresses (no secrets). Must equal config/devnet-program-ids.json.
LOCK_DEPLOYER="6FswgyFaF2CisNk97caToQZeRyqzHj9qqufSkZL2yu3H"
LOCK_SOL_PROGRAM="98nkVrG2a1agCdsSVQxGjJDZsn5kVrjU7paHbUrkpR5D"
LOCK_TOKEN_PROGRAM="8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo"

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
BUILD="$ROOT/program/build"
SOL_SO="$BUILD/protected_transfer.so"
TOK_SO="$BUILD/protected_transfer_token.so"

FEE_PAYER="" SOL_KP="" TOK_KP="" URL="devnet" DO_BUILD=0 CHECK_ONLY=0
die() { echo "ERROR: $*" >&2; exit 1; }
usage() { sed -n '4,22p' "$0" | sed 's/^# \{0,1\}//'; }

# lock_check <what> <got> <locked>: refuse any address other than the locked one
lock_check() {
  [[ "$2" == "$3" ]] || die "$1 address is $2, but this script only accepts $3; refusing"
  echo "      $1: $2 (locked, ok)"
}

# cli_check "<output of solana --version>": refuse a non-Agave client or a version below MIN_AGAVE_CLI
cli_check() {
  python3 - "$1" "$MIN_AGAVE_CLI" <<'PY' || die "solana CLI is '$1'; this script needs the Agave CLI $MIN_AGAVE_CLI or newer (see REVIEW.md §6.1); refusing"
import re, sys
out, need = sys.argv[1], tuple(int(x) for x in sys.argv[2].split("."))
m = re.match(r"solana-cli (\d+)\.(\d+)\.(\d+)\S* \(.*client:Agave\)", out.strip())
sys.exit(0 if m and tuple(int(x) for x in m.groups()) >= need else 1)
PY
}

# expected <file.so>: sha256 from REVIEW.md, read ONLY between the current-devnet-build markers
expected() {
  awk '/<!-- current-devnet-build:begin -->/{on=1; next} /<!-- current-devnet-build:end -->/{on=0} on' "$ROOT/REVIEW.md" \
    | grep -Eo "^[0-9a-f]{64}  $1( |\$)" | cut -c1-64 | sort -u
}

# compare_dump <local.so> <dump.bin> <expected_sha256> -> prints a line, returns 0 on MATCH
compare_dump() {
  python3 - "$1" "$2" "$3" <<'PY'
import hashlib, sys
so, dump, exp = open(sys.argv[1], "rb").read(), open(sys.argv[2], "rb").read(), sys.argv[3]
n = len(so)
prefix = dump[:n]
ph, fh = hashlib.sha256(prefix).hexdigest(), hashlib.sha256(dump).hexdigest()
tail_zero = all(b == 0 for b in dump[n:])
ok = len(dump) >= n and ph == exp and prefix == so and tail_zero
print(f"  dump size        {len(dump)} bytes (local .so {n} bytes, padding {max(0, len(dump) - n)} bytes, all zero: {tail_zero})")
print(f"  sha256(dump)     {fh}")
print(f"  sha256(dump[:{n}]) {ph}")
print(f"  expected         {exp}  (REVIEW.md)")
print(f"  result           {'MATCH' if ok else 'DIFFER'}")
sys.exit(0 if ok else 1)
PY
}

# Refuse --final / set-upgrade-authority anywhere on the command line, before anything else runs.
for a in "$@"; do
  case "$a" in
    -*final*|*set-upgrade-authority*)
      die "refusing '$a': this script does not make the programs immutable and does not pass --final. That is a separate, irreversible step outside this script." ;;
  esac
done

# --selftest-compare <so> <dump> <sha>: exercise the comparison only (no network, no keys)
if [[ "${1:-}" == "--selftest-compare" ]]; then shift; compare_dump "$@"; exit $?; fi

# --selftest-ids: id lock, REVIEW.md hash section and --final refusal (no network, no keys, no keypair files)
if [[ "${1:-}" == "--selftest-ids" ]]; then
  python3 "$ROOT/scripts/check-program-ids.py"
  ( lock_check "fee payer" "$LOCK_DEPLOYER" "$LOCK_DEPLOYER" ) >/dev/null || die "selftest: locked deployer refused"
  ( lock_check "SOL program" "$LOCK_SOL_PROGRAM" "$LOCK_SOL_PROGRAM" ) >/dev/null || die "selftest: locked SOL id refused"
  ( lock_check "token program" "$LOCK_TOKEN_PROGRAM" "$LOCK_TOKEN_PROGRAM" ) >/dev/null || die "selftest: locked token id refused"
  for bad in "$LOCK_TOKEN_PROGRAM" "$LOCK_DEPLOYER" "11111111111111111111111111111111" "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"; do
    if ( lock_check "SOL program" "$bad" "$LOCK_SOL_PROGRAM" ) 2>/dev/null >/dev/null; then die "selftest: other SOL id $bad accepted"; fi
  done
  for bad in "$LOCK_SOL_PROGRAM" "$LOCK_DEPLOYER"; do
    if ( lock_check "token program" "$bad" "$LOCK_TOKEN_PROGRAM" ) 2>/dev/null >/dev/null; then die "selftest: other token id $bad accepted"; fi
  done
  for bad in "$LOCK_SOL_PROGRAM" "$LOCK_TOKEN_PROGRAM"; do
    if ( lock_check "fee payer" "$bad" "$LOCK_DEPLOYER" ) 2>/dev/null >/dev/null; then die "selftest: other fee payer $bad accepted"; fi
  done
  echo "selftest: other ids refused"
  for ok in "solana-cli 4.3.2 (src:a2033000; feat:1, client:Agave)" "solana-cli 4.4.2 (src:1def29ed; feat:9fd5a0b5, client:Agave)" "solana-cli 4.5.0-rc.1 (src:00000000; feat:1, client:Agave)" "solana-cli 10.0.0 (src:00000000; feat:1, client:Agave)"; do
    ( cli_check "$ok" ) 2>/dev/null || die "selftest: CLI '$ok' refused"
  done
  for bad in "solana-cli 1.18.26 (src:d9f20e95; feat:3241752014, client:SolanaLabs)" "solana-cli 4.3.1 (src:00000000; feat:1, client:Agave)" "solana-cli 3.1.14 (src:00000000; feat:1, client:Agave)" "solana-cli 4.4.2 (src:00000000; feat:1, client:SolanaLabs)" "garbage"; do
    if ( cli_check "$bad" ) 2>/dev/null; then die "selftest: CLI '$bad' accepted"; fi
  done
  echo "selftest: solana CLI below Agave $MIN_AGAVE_CLI (and Solana Labs 1.18.26) refused"
  for f in --final "--final=true" set-upgrade-authority; do
    if "$0" "$f" >/dev/null 2>&1; then die "selftest: '$f' was not refused"; fi
  done
  echo "selftest: --final and set-upgrade-authority refused"
  SOL_EXP="$(expected protected_transfer.so)"; TOK_EXP="$(expected protected_transfer_token.so)"
  [[ "$SOL_EXP" =~ ^[0-9a-f]{64}$ && "$TOK_EXP" =~ ^[0-9a-f]{64}$ ]] || die "selftest: REVIEW.md current-devnet-build section must hold exactly one hash per .so"
  echo "selftest: REVIEW.md current devnet build: protected_transfer.so $SOL_EXP"
  echo "                                         protected_transfer_token.so $TOK_EXP"
  ! grep -nE '^[[:space:]]*solana program set-upgrade-authority' "$0" >/dev/null || die "selftest: the script runs set-upgrade-authority"
  ! grep -nE -A1 '^[[:space:]]*solana program deploy' "$0" | grep -q -- '--final' || die "selftest: the deploy command passes --final"
  echo "selftest: the deploy command does not pass --final; no set-upgrade-authority command"
  echo "selftest-ids: OK (no keys read, nothing sent)"
  exit 0
fi

while [[ $# -gt 0 ]]; do
  case "$1" in
    --fee-payer) FEE_PAYER="${2:-}"; shift 2 ;;
    --sol-program) SOL_KP="${2:-}"; shift 2 ;;
    --token-program) TOK_KP="${2:-}"; shift 2 ;;
    --url) URL="${2:-}"; shift 2 ;;
    --build) DO_BUILD=1; shift ;;
    --check-only) CHECK_ONLY=1; shift ;;
    -h|--help) usage; exit 0 ;;
    *) die "unknown argument: $1 (see --help)" ;;
  esac
done
[[ -n "$FEE_PAYER" && -n "$SOL_KP" && -n "$TOK_KP" ]] || { usage; die "--fee-payer, --sol-program and --token-program are required"; }

# 1. The three locked ids agree everywhere (config, DeclaredId.lean, this script)
python3 "$ROOT/scripts/check-program-ids.py" >/dev/null || die "program ids disagree (run python3 scripts/check-program-ids.py)"
python3 "$ROOT/scripts/gen-pause-ids.py" --cluster devnet --check "$ROOT/program/ProtectedTransfer/PauseIds.lean" >/dev/null || die "PauseIds.lean does not match the program ids (run python3 scripts/gen-pause-ids.py)"
echo "[1/8] program ids agree (config/devnet-program-ids.json, DeclaredId.lean, this script)"

# 2. solana CLI: Agave, at least MIN_AGAVE_CLI (local only, before any network call)
command -v solana >/dev/null || die "solana CLI not found (install the Agave CLI $MIN_AGAVE_CLI or newer: https://docs.anza.xyz/cli/install)"
CLI_VERSION="$(solana --version 2>/dev/null || true)"
cli_check "$CLI_VERSION"
echo "[2/8] solana CLI ok: $CLI_VERSION (minimum Agave $MIN_AGAVE_CLI)"

# 3. URL: refuse mainnet by name, map the devnet moniker
lc_url="$(printf '%s' "$URL" | tr '[:upper:]' '[:lower:]')"
case "$lc_url" in
  *mainnet*|m|mainnet-beta) die "refusing mainnet URL: $URL" ;;
  devnet|d) RPC="https://api.devnet.solana.com" ;;
  http://*|https://*) RPC="$URL" ;;
  *) die "--url must be 'devnet' or an http(s) RPC URL, got: $URL" ;;
esac
echo "[3/8] URL ok: $RPC"

# 4. Keypair files exist (contents are never printed); their public addresses must be the locked ones
for f in "$FEE_PAYER" "$SOL_KP" "$TOK_KP"; do [[ -r "$f" ]] || die "keypair file not readable: $f"; done
[[ "$FEE_PAYER" != "$SOL_KP" && "$FEE_PAYER" != "$TOK_KP" && "$SOL_KP" != "$TOK_KP" ]] || die "the three keypair paths must be different files"
PAYER_ADDR="$(solana address -k "$FEE_PAYER")"; SOL_ID="$(solana address -k "$SOL_KP")"; TOK_ID="$(solana address -k "$TOK_KP")"
echo "[4/8] keypair addresses (public only):"
lock_check "fee payer / upgrade authority" "$PAYER_ADDR" "$LOCK_DEPLOYER"
lock_check "SOL program ID" "$SOL_ID" "$LOCK_SOL_PROGRAM"
lock_check "token program ID" "$TOK_ID" "$LOCK_TOKEN_PROGRAM"

# 5. Genesis hash must be devnet's (catches mainnet behind a neutral-looking URL)
command -v curl >/dev/null || die "curl is required"
GEN="$(curl -sS -m 20 "$RPC" -H 'content-type: application/json' \
  -d '{"jsonrpc":"2.0","id":1,"method":"getGenesisHash"}' | python3 -c 'import json,sys; print(json.load(sys.stdin).get("result",""))' 2>/dev/null || true)"
[[ "$GEN" == "$DEVNET_GENESIS" ]] || die "cluster at $RPC is not devnet (genesis hash '${GEN:-unreadable}', expected $DEVNET_GENESIS)"
echo "[5/8] genesis hash ok: $GEN (devnet)"

# 6. Build or require prebuilt .so
if [[ $DO_BUILD -eq 1 ]]; then
  echo "[6/8] building (scripts/build-program.sh)..."
  "$ROOT/scripts/build-program.sh" >/dev/null
else
  [[ -f "$SOL_SO" && -f "$TOK_SO" ]] || die "no prebuilt .so in $BUILD; pass --build"
  echo "[6/8] using prebuilt .so files in $BUILD"
fi

# 7. sha256 of each .so must equal the current devnet build in REVIEW.md
SOL_EXP="$(expected protected_transfer.so)"; TOK_EXP="$(expected protected_transfer_token.so)"
[[ "$SOL_EXP" =~ ^[0-9a-f]{64}$ && "$TOK_EXP" =~ ^[0-9a-f]{64}$ ]] \
  || die "could not read exactly one expected sha256 per .so from the current-devnet-build section of REVIEW.md"
SOL_GOT="$(sha256sum "$SOL_SO" | cut -c1-64)"; TOK_GOT="$(sha256sum "$TOK_SO" | cut -c1-64)"
hash_ok=1
for row in "protected_transfer.so|$SOL_GOT|$SOL_EXP|$SOL_SO" "protected_transfer_token.so|$TOK_GOT|$TOK_EXP|$TOK_SO"; do
  IFS='|' read -r name got exp path <<<"$row"
  if [[ "$got" == "$exp" ]]; then s=MATCH; else s=DIFFER; hash_ok=0; fi
  echo "      $name  $(stat -c %s "$path") bytes"
  echo "        local    $got"
  echo "        REVIEW   $exp  -> $s"
done
[[ $hash_ok -eq 1 ]] || die "local .so does not match REVIEW.md; refusing"
# security.txt placeholders (REVIEW.md §0.2): such a build carries no real URLs and must not go on chain
for so in "$SOL_SO" "$TOK_SO"; do
  if grep -aq "FOUNDER-BLANK" "$so"; then die "$(basename "$so") holds FOUNDER-BLANK security.txt placeholders; set the URLs, rebuild and record the hashes first"; fi
done
echo "[7/8] sha256 ok"

# 8. Read-only: do the program accounts exist yet? (getAccountInfo; nothing is sent)
for id in "$LOCK_SOL_PROGRAM" "$LOCK_TOKEN_PROGRAM"; do
  info="$(curl -sS -m 20 "$RPC" -H 'content-type: application/json' \
    -d "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"getAccountInfo\",\"params\":[\"$id\",{\"encoding\":\"base64\",\"commitment\":\"finalized\"}]}" \
    | python3 -c 'import json,sys; v=json.load(sys.stdin).get("result",{}).get("value"); print("no account yet" if v is None else "exists, owner %s, executable %s" % (v["owner"], v["executable"]))' 2>/dev/null || echo unreadable)"
  echo "      $id: $info"
done
echo "[8/8] program accounts read (read-only)"

if [[ $CHECK_ONLY -eq 1 ]]; then echo "check-only: all preflight checks passed; nothing was sent."; exit 0; fi

# Deploy (no --final: the programs stay upgradeable by the fee payer above)
for row in "$SOL_SO|$SOL_KP" "$TOK_SO|$TOK_KP"; do
  IFS='|' read -r so kp <<<"$row"
  echo "deploying $(basename "$so") ..."
  solana program deploy "$so" --url "$RPC" --keypair "$FEE_PAYER" --fee-payer "$FEE_PAYER" \
    --upgrade-authority "$FEE_PAYER" --program-id "$kp" --commitment finalized
done

# Dump and compare
TMP="$(mktemp -d)"; trap 'rm -rf "$TMP"' EXIT
rc=0
for row in "protected_transfer.so|$LOCK_SOL_PROGRAM|$SOL_SO|$SOL_EXP" "protected_transfer_token.so|$LOCK_TOKEN_PROGRAM|$TOK_SO|$TOK_EXP"; do
  IFS='|' read -r name id so exp <<<"$row"
  echo; echo "$name  program ID $id"
  solana program dump "$id" "$TMP/$name.dump" --url "$RPC" --commitment finalized >/dev/null
  compare_dump "$so" "$TMP/$name.dump" "$exp" || rc=1
  auth="$(solana program show "$id" --url "$RPC" --output json | python3 -c 'import json,sys; print(json.load(sys.stdin).get("authority"))')"
  if [[ "$auth" == "$LOCK_DEPLOYER" ]]; then echo "  upgrade authority: $auth (deployer, ok)"; else echo "  upgrade authority: $auth (NOT the deployer)"; rc=1; fi
done

cat <<'TXT'

REMINDER: both programs are still UPGRADEABLE by the deployer above. This script did not pass --final
and has no code path that does. "Noventia has no role" is only true once the upgrade authority is removed. That is a
separate, irreversible step outside this script (solana program set-upgrade-authority with the
final flag). Review first.
TXT
exit $rc
