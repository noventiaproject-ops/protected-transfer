#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Noventia
"""Write program/ProtectedTransfer/DeclaredId.lean for a given pair of program ids (public addresses only).

  scripts/gen-declared-id.py --cluster mainnet --sol-program <SOL_ID> --token-program <TOKEN_ID> --out FILE

Takes two base58 public addresses, never a keypair. With the devnet ids and --cluster devnet the output is
byte-identical to the committed DeclaredId.lean (scripts/test-mainnet-build.sh checks this). Only the eight
UInt64 words and the comments change between clusters; the check functions are the same.
"""
import argparse, sys
from pathlib import Path

B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


def b58decode(s):
    n = 0
    for c in s:
        if c not in B58:
            raise ValueError("not base58: %r" % s)
        n = n * 58 + B58.index(c)
    body = n.to_bytes((n.bit_length() + 7) // 8, "big") if n else b""
    return b"\0" * (len(s) - len(s.lstrip("1"))) + body


def words(addr):
    b = b58decode(addr)
    if len(b) != 32:
        raise ValueError("%s is not a 32-byte address" % addr)
    return ["0x%016x" % int.from_bytes(b[i:i + 8], "little") for i in range(0, 32, 8)]


TEMPLATE = """-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Noventia
/-
  ProtectedTransfer.DeclaredId: the {cluster} program ids each program accepts, like Anchor's `declare_id!`.

  lean-svm (pinned bc9c7a14de2da65a05b34ea42e732fc3f94157cb) has no build-time program-id setting:
  `lake exe lean-svm build` takes only a module, a declaration and `-o`, and programs read their id
  from the instruction input. So each entrypoint compares that runtime id with the declared one
  below and fails with `IncorrectProgramId` if they differ, before it reads any account.
  PDAs, account layouts and payouts are unchanged: when the check passes, the runtime id equals
  the declared id, and every PDA is still derived from that same id.

  Source of truth: config/{cluster}-program-ids.json. Each id is written as 4 little-endian UInt64
  words (bytes 0..8, 8..16, 16..24, 24..32 of the 32-byte address), the same encoding lean-svm
  uses for `TOKEN_PROG_W0..W3`. scripts/check-program-ids.py checks these words against the JSON.
-/
import LeanSVM

open LeanSVM

namespace ProtectedTransfer.DeclaredId

/-- `{sol}` (protected_transfer.so, {cluster}). -/
abbrev SOL_ID_W0 : UInt64 := {s0}
abbrev SOL_ID_W1 : UInt64 := {s1}
abbrev SOL_ID_W2 : UInt64 := {s2}
abbrev SOL_ID_W3 : UInt64 := {s3}

/-- `{tok}` (protected_transfer_token.so, {cluster}). -/
abbrev TOKEN_ID_W0 : UInt64 := {t0}
abbrev TOKEN_ID_W1 : UInt64 := {t1}
abbrev TOKEN_ID_W2 : UInt64 := {t2}
abbrev TOKEN_ID_W3 : UInt64 := {t3}

/-- The SOL program runs only at its declared id. -/
@[noinline] def checkSolProgramId (progId : Ptr) : SolanaM Unit := do
  let w0 ← loadU64 progId 0
  let w1 ← loadU64 progId 8
  let w2 ← loadU64 progId 16
  let w3 ← loadU64 progId 24
  SolanaM.require (w0 == SOL_ID_W0 && w1 == SOL_ID_W1 && w2 == SOL_ID_W2 && w3 == SOL_ID_W3)
    Err.incorrectProgramId

/-- The token program runs only at its declared id. -/
@[noinline] def checkTokenProgramId (progId : Ptr) : SolanaM Unit := do
  let w0 ← loadU64 progId 0
  let w1 ← loadU64 progId 8
  let w2 ← loadU64 progId 16
  let w3 ← loadU64 progId 24
  SolanaM.require (w0 == TOKEN_ID_W0 && w1 == TOKEN_ID_W1 && w2 == TOKEN_ID_W2 && w3 == TOKEN_ID_W3)
    Err.incorrectProgramId

end ProtectedTransfer.DeclaredId
"""


def render(cluster, sol, tok):
    s, t = words(sol), words(tok)
    return TEMPLATE.format(cluster=cluster, sol=sol, tok=tok, s0=s[0], s1=s[1], s2=s[2], s3=s[3], t0=t[0], t1=t[1], t2=t[2], t3=t[3])


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--cluster", required=True, choices=["devnet", "mainnet"])
    ap.add_argument("--sol-program", required=True)
    ap.add_argument("--token-program", required=True)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    if a.sol_program == a.token_program:
        sys.exit("the two program ids must differ")
    try:
        text = render(a.cluster, a.sol_program, a.token_program)
    except ValueError as e:
        sys.exit(str(e))
    Path(a.out).write_text(text)
    print("wrote %s for %s: SOL %s, token %s" % (a.out, a.cluster, a.sol_program, a.token_program))


if __name__ == "__main__":
    main()
