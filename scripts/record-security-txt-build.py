#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Noventia
"""Record the security.txt build of both programs (program/build/*.so) wherever the repository pins its hashes.

  scripts/record-security-txt-build.py [--check] [--allow-placeholders]

It first checks both files with scripts/security_txt.py (security.txt parses, sits outside the loaded segments,
and the loaded bytes equal the lean-svm output in program/build/base/). Then it writes, from the files:
  REVIEW.md  current-devnet-build block (sha256 + size), program-hashes devnet lines (Lean Verify hash
             + size), security-txt-values block (the values baked in);
  README.md  the two expected sha256 lines;
  docs/lean-verify.md  the hash table rows.
--check writes nothing and exits 1 if any of those differ from the files. Standard library only, no network.
A build with FOUNDER-BLANK placeholders is refused unless --allow-placeholders (the recorded lines then say so).
"""
import argparse, hashlib, re, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import security_txt as st  # noqa: E402

PROGS = [  # file, program id, label
    ("protected_transfer.so", "98nkVrG2a1agCdsSVQxGjJDZsn5kVrjU7paHbUrkpR5D", "SOL vault"),
    ("protected_transfer_token.so", "8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo", "token vault"),
]


def block(text, name, body):
    pat = re.compile(r"(<!-- %s:begin -->\n)(.*?)(<!-- %s:end -->)" % (name, name), re.S)
    if not pat.search(text):
        raise SystemExit("missing %s block" % name)
    return pat.sub(lambda m: m.group(1) + body + m.group(3), text, count=1)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--allow-placeholders", action="store_true")
    a = ap.parse_args()
    build, base = ROOT / "program" / "build", ROOT / "program" / "build" / "base"
    rows, values = [], None
    for f, pid, label in PROGS:
        cmd = [sys.executable, str(ROOT / "scripts" / "security_txt.py"), "check", str(build / f), "--base", str(base / f)]
        if a.allow_placeholders:
            cmd.append("--allow-placeholders")
        r = subprocess.run(cmd, capture_output=True, text=True)
        if r.returncode != 0:
            sys.stdout.write(r.stdout)
            raise SystemExit("%s: security.txt check failed; nothing recorded" % f)
        b = (build / f).read_bytes()
        _, attrs = st.find_and_parse(b)
        v = {k: x for k, x in attrs.items() if k != "name"}
        if values is None:
            values = v
        elif v != values:
            raise SystemExit("the two programs carry different security.txt values")
        rows.append(dict(file=f, pid=pid, label=label, name=attrs["name"], size=len(b),
                         sha=hashlib.sha256(b).hexdigest(), trim=st.trimmed_sha(b)))
    ph = [k for k, x in values.items() if x.startswith(st.PLACEHOLDER)]
    note = " PLACEHOLDER BUILD, not for upgrade" if ph else ""
    cur = "```\n" + "".join("%s  %-28s (%s bytes)%s\n" % (r["sha"], r["file"], format(r["size"], ","), note) for r in rows) + "```\n"
    bnt = "```\n" + "".join("devnet %s lean_verify_sha256=%s size=%d (%s, %s, with security.txt)\n"
                            % (r["pid"], r["trim"], r["size"], r["file"], r["label"]) for r in rows) + "```\n"
    vals = "```\n" + "".join("%s: %s\n" % (r["file"], r["name"]) for r in rows) + \
        "".join("%s: %s\n" % (k, x) for k, x in values.items()) + "```\n"
    readme_lines = "".join("%s  %-28s (%s bytes)\n" % (r["sha"], r["file"], format(r["size"], ",")) for r in rows)
    changes = {}
    review = (ROOT / "REVIEW.md").read_text()
    review2 = block(block(block(review, "current-devnet-build", cur), "program-hashes", bnt), "security-txt-values", vals)
    changes["REVIEW.md"] = (review, review2)
    readme = (ROOT / "README.md").read_text()
    readme2 = re.sub(r"(<!-- readme-build-hashes:begin -->\n```\n)(.*?)(```\n<!-- readme-build-hashes:end -->)",
                     lambda m: m.group(1) + readme_lines + m.group(3), readme, count=1, flags=re.S)
    changes["README.md"] = (readme, readme2)
    lv = (ROOT / "docs" / "lean-verify.md").read_text()
    lv2 = lv
    for r in rows:
        lv2 = re.sub(r"^\| `%s` \|.*$" % re.escape(r["file"]),
                     "| `%s` | %d | `%s` | `%s` |" % (r["file"], r["size"], r["sha"], r["trim"]), lv2, count=1, flags=re.M)
    changes["docs/lean-verify.md"] = (lv, lv2)
    stale = [k for k, (o, n) in changes.items() if o != n]
    for r in rows:
        print("%-28s %6d bytes  sha256 %s  lean_verify %s" % (r["file"], r["size"], r["sha"], r["trim"]))
    if ph:
        print("WARNING placeholders in: " + ", ".join(ph))
    if a.check:
        if stale:
            print("STALE (differ from the build): " + ", ".join(stale))
            return 1
        print("recorded hashes match the build")
        return 0
    for k, (o, n) in changes.items():
        if o != n:
            (ROOT / k).write_text(n)
    print("updated: " + (", ".join(stale) if stale else "nothing (already recorded)"))
    return 0


if __name__ == "__main__":
    sys.exit(main())
