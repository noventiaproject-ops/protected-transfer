#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Noventia
# Set the final security.txt URLs, rebuild both programs, check them and record the new hashes (REVIEW.md §0.2).
# Local only: nothing is deployed or sent.
#   NOVENTIA_PROJECT_URL=https://... NOVENTIA_POLICY_URL=https://... NOVENTIA_SOURCE_URL=https://... \
#     scripts/security-txt-finalize.sh
# It writes the three URLs into program/security-txt.conf (so Lean Verify rebuilds the same bytes), then runs
# build-program.sh, record-security-txt-build.py and test-security-txt.sh. Commit the result before the upgrade.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
: "${NOVENTIA_PROJECT_URL:?set NOVENTIA_PROJECT_URL}" "${NOVENTIA_POLICY_URL:?set NOVENTIA_POLICY_URL}" "${NOVENTIA_SOURCE_URL:?set NOVENTIA_SOURCE_URL}"
python3 - "$ROOT/program/security-txt.conf" <<'PY'
import os, re, sys
p = sys.argv[1]; s = open(p).read()
for k, env in (("project_url", "NOVENTIA_PROJECT_URL"), ("policy", "NOVENTIA_POLICY_URL"), ("source_code", "NOVENTIA_SOURCE_URL")):
    v = os.environ[env].strip()
    if not v.startswith("https://") or any(c in v for c in " ,\t") or "FOUNDER-BLANK" in v:
        sys.exit("%s: need a final https:// URL without spaces or commas" % env)
    s, n = re.subn(r"^%s=.*$" % k, "%s=%s" % (k, v), s, count=1, flags=re.M)
    if n != 1:
        sys.exit("no %s= line in %s" % (k, p))
open(p, "w").write(s)
PY
unset NOVENTIA_PROJECT_URL NOVENTIA_POLICY_URL NOVENTIA_SOURCE_URL   # build from the conf file, like Lean Verify
"$ROOT/scripts/build-program.sh"
python3 "$ROOT/scripts/record-security-txt-build.py"
"$ROOT/scripts/test-security-txt.sh"
echo "Final security.txt build recorded. Next: run the tests (REVIEW.md §0), commit, then the upgrade steps."
