#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Noventia
"""Record the hashes written by scripts/mainnet-build.sh in REVIEW.md (program-hashes block).

  scripts/record-program-hashes.py --hashes <DIR>/hashes.txt [--review REVIEW.md]

Adds or replaces the lines for the two program ids (mainnet, or devnet for a rehearsal with new devnet ids).
The published devnet ids already in the block (the earlier 1-day build) cannot be replaced with this script.
No network, no key.
"""
import argparse, re, sys
from pathlib import Path

ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument("--hashes", required=True)
ap.add_argument("--review", default=str(Path(__file__).resolve().parent.parent / "REVIEW.md"))
a = ap.parse_args()

new = [l.strip() for l in Path(a.hashes).read_text().splitlines() if l.strip()]
if len(new) != 2:
    sys.exit("expected 2 lines in %s" % a.hashes)
for l in new:
    if not re.fullmatch(r"(mainnet|devnet) [1-9A-HJ-NP-Za-km-z]{32,44} lean_verify_sha256=[0-9a-f]{64} size=\d+ sha256=[0-9a-f]{64} max_delay=\d+ source=[0-9a-f]{12} \(.*\)", l):
        sys.exit("not a hash line from mainnet-build.sh: %r" % l)
ids = {l.split()[1] for l in new}
text = Path(a.review).read_text()
m = re.search(r"(<!-- program-hashes:begin -->\n```\n)(.*?)(```\n<!-- program-hashes:end -->)", text, re.S)
if not m:
    sys.exit("no program-hashes block in %s" % a.review)
old = [l for l in m.group(2).splitlines() if l.strip()]
for l in old:
    if l.split()[1] in ids and "source=" not in l:
        sys.exit("refusing: %s is already recorded by hand (the published devnet build); use new ids" % l.split()[1])
kept = [l for l in old if l.split()[1] not in ids]
body = "\n".join(kept + new) + "\n"
Path(a.review).write_text(text[:m.start(2)] + body + text[m.end(2):])
print("recorded in %s:" % a.review)
for l in new:
    print("  " + l)
