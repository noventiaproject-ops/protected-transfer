#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Noventia
"""Write program/ProtectedTransfer/PauseIds.lean for a pair of program ids (public addresses only).

  scripts/gen-pause-ids.py --cluster devnet --out program/ProtectedTransfer/PauseIds.lean
  scripts/gen-pause-ids.py --cluster devnet --check program/ProtectedTransfer/PauseIds.lean
  scripts/gen-pause-ids.py --cluster devnet --print

For each program it derives two addresses and writes them as 4 little-endian UInt64 words, and for the
token program a third one:

  pause account   = program address of seeds ["PAUS" (4 bytes), program id (32 bytes), bump] under the program
  program data    = program address of seeds [program id] under the upgradeable loader
                    (the account that holds the program's upgrade authority)
  mint list       = program address of seeds ["MINT" (4 bytes), program id (32 bytes), bump] under the token program

The bump is the first of 255, 254, ... that gives an address off the ed25519 curve, as
`find_program_address` does. Takes public addresses and no keypair. No network.
"""
import argparse, hashlib, json, sys
from pathlib import Path

B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
LOADER = "BPFLoaderUpgradeab1e11111111111111111111111"
PAUSE_TAG = b"PAUS"
MINTS_TAG = b"MINT"
P = 2**255 - 19
D = (-121665 * pow(121666, P - 2, P)) % P


def b58decode(s):
    n = 0
    for c in s:
        if c not in B58:
            raise ValueError("not base58: %r" % s)
        n = n * 58 + B58.index(c)
    body = n.to_bytes((n.bit_length() + 7) // 8, "big") if n else b""
    return b"\0" * (len(s) - len(s.lstrip("1"))) + body


def b58encode(b):
    n = int.from_bytes(b, "big")
    out = ""
    while n:
        n, r = divmod(n, 58)
        out = B58[r] + out
    return "1" * (len(b) - len(b.lstrip(b"\0"))) + out


def on_curve(b):
    """True when the 32 bytes are a valid compressed ed25519 point."""
    y = int.from_bytes(b, "little") & ((1 << 255) - 1)
    if y >= P:
        return False
    u = (y * y - 1) % P
    v = (D * y * y + 1) % P
    x2 = u * pow(v, P - 2, P) % P
    if x2 == 0:
        return (b[31] >> 7) == 0
    x = pow(x2, (P + 3) // 8, P)
    if (x * x - x2) % P != 0:
        x = x * pow(2, (P - 1) // 4, P) % P
    return (x * x - x2) % P == 0


def find_program_address(seeds, program):
    for bump in range(255, -1, -1):
        h = hashlib.sha256(b"".join(seeds) + bytes([bump]) + program + b"ProgramDerivedAddress").digest()
        if not on_curve(h):
            return h, bump
    raise ValueError("no program address")


def words(b):
    return ["0x%016x" % int.from_bytes(b[i:i + 8], "little") for i in range(0, 32, 8)]


def derive(program_b58):
    pid = b58decode(program_b58)
    if len(pid) != 32:
        raise ValueError("%s is not a 32-byte address" % program_b58)
    pause, bump = find_program_address([PAUSE_TAG, pid], pid)
    data, _ = find_program_address([pid], b58decode(LOADER))
    mints, mbump = find_program_address([MINTS_TAG, pid], pid)
    return {"pause": pause, "bump": bump, "data": data, "mints": mints, "mintsBump": mbump}


def block(prefix, what, program, d, mints=False):
    pw, dw = words(d["pause"]), words(d["data"])
    lines = ["/-- Pause account of `%s` (%s): `%s`, bump %d. -/" % (program, what, b58encode(d["pause"]), d["bump"])]
    lines += ["abbrev %s_PAUSE_W%d : UInt64 := %s" % (prefix, i, w) for i, w in enumerate(pw)]
    lines += ["abbrev %s_PAUSE_BUMP : UInt8 := %d" % (prefix, d["bump"]), ""]
    lines += ["/-- Program data account of `%s`: `%s`. -/" % (program, b58encode(d["data"]))]
    lines += ["abbrev %s_DATA_W%d : UInt64 := %s" % (prefix, i, w) for i, w in enumerate(dw)]
    if mints:
        lines += ["", "/-- Mint list account of `%s`: `%s`, bump %d. -/" % (program, b58encode(d["mints"]), d["mintsBump"])]
        lines += ["abbrev %s_MINTS_W%d : UInt64 := %s" % (prefix, i, w) for i, w in enumerate(words(d["mints"]))]
        lines += ["abbrev %s_MINTS_BUMP : UInt8 := %d" % (prefix, d["mintsBump"])]
    return "\n".join(lines)


HEAD = """-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Noventia
/-
  ProtectedTransfer.PauseIds: two addresses per program and the mint list of the token program, derived from the {cluster} program ids in
  config/{cluster}-program-ids.json and written by scripts/gen-pause-ids.py (do not edit by hand;
  `scripts/gen-pause-ids.py --cluster {cluster} --check` compares this file with the ids).

    pause account = program address of seeds ["PAUS", program id, bump] under the program itself
    program data  = program address of seeds [program id] under the upgradeable loader
    mint list     = program address of seeds ["MINT", program id, bump] under the token program

  Each address is 4 little-endian UInt64 words, as in DeclaredId.lean.
-/
import LeanSVM

open LeanSVM

namespace ProtectedTransfer.PauseIds

/-- `BPFLoaderUpgradeab1e11111111111111111111111`: the owner of every program data account. -/
"""


def render(cluster, sol, token):
    lw = words(b58decode(LOADER))
    out = HEAD.format(cluster=cluster)
    out += "\n".join("abbrev LOADER_W%d : UInt64 := %s" % (i, w) for i, w in enumerate(lw)) + "\n\n"
    out += block("SOL", "protected_transfer.so, %s" % cluster, sol, derive(sol)) + "\n\n"
    out += block("TOKEN", "protected_transfer_token.so, %s" % cluster, token, derive(token), True) + "\n\n"
    out += "end ProtectedTransfer.PauseIds\n"
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cluster", default="devnet")
    ap.add_argument("--sol-program")
    ap.add_argument("--token-program")
    ap.add_argument("--out")
    ap.add_argument("--check")
    ap.add_argument("--print", action="store_true")
    a = ap.parse_args()
    root = Path(__file__).resolve().parent.parent
    ids = json.loads((root / "config" / ("%s-program-ids.json" % a.cluster)).read_text()) if not (a.sol_program and a.token_program) else {}
    sol = a.sol_program or ids["solProgram"]
    token = a.token_program or ids["tokenProgram"]
    text = render(a.cluster, sol, token)
    if a.print:
        for name, p in (("sol", sol), ("token", token)):
            d = derive(p)
            print(json.dumps({"program": name, "id": p, "pause": b58encode(d["pause"]), "bump": d["bump"], "programData": b58encode(d["data"]), **({"mintList": b58encode(d["mints"]), "mintListBump": d["mintsBump"]} if name == "token" else {})}))
    if a.out:
        Path(a.out).write_text(text, newline="\n")
    if a.check:
        have = Path(a.check).read_text().replace("\r\n", "\n")
        if have != text:
            print("FAIL: %s does not match the %s program ids" % (a.check, a.cluster))
            sys.exit(1)
        print("ok: %s matches the %s program ids" % (a.check, a.cluster))


if __name__ == "__main__":
    main()
