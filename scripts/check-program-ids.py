#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Noventia
"""Check that every place holding the devnet program ids agrees. Public addresses only; no keys.

Reads config/devnet-program-ids.json (source of truth) and checks:
  * each of deployer / solProgram / tokenProgram is a valid base58 32-byte Solana address, all distinct;
  * program/ProtectedTransfer/DeclaredId.lean has the same ids as 4 little-endian UInt64 words;
  * scripts/deploy-devnet.sh locks exactly the same three addresses and the devnet genesis hash.
Exit 0 and print the three addresses if all agree, exit 1 otherwise.
"""
import json, re, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
DEVNET_GENESIS = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG"


def b58decode(s: str) -> bytes:
    n = 0
    for c in s:
        if c not in B58:
            raise ValueError(f"not base58: {s!r}")
        n = n * 58 + B58.index(c)
    body = n.to_bytes((n.bit_length() + 7) // 8, "big") if n else b""
    return b"\0" * (len(s) - len(s.lstrip("1"))) + body


def words(addr: str) -> list[int]:
    raw = b58decode(addr)
    if len(raw) != 32:
        raise ValueError(f"{addr} decodes to {len(raw)} bytes, expected 32")
    return [int.from_bytes(raw[i:i + 8], "little") for i in range(0, 32, 8)]


def main() -> int:
    errors = []
    cfg = json.loads((ROOT / "config/devnet-program-ids.json").read_text())
    ids = {k: cfg.get(k, "") for k in ("deployer", "solProgram", "tokenProgram")}
    if cfg.get("cluster") != "devnet":
        errors.append(f"config cluster is {cfg.get('cluster')!r}, expected 'devnet'")
    if cfg.get("genesisHash") != DEVNET_GENESIS:
        errors.append("config genesisHash is not devnet's")
    w = {}
    for k, v in ids.items():
        try:
            w[k] = words(v)
        except ValueError as e:
            errors.append(f"config {k}: {e}")
    if len(set(ids.values())) != 3:
        errors.append("config: the three addresses must be distinct")

    lean = (ROOT / "program/ProtectedTransfer/DeclaredId.lean").read_text()
    for key, prefix in (("solProgram", "SOL_ID_W"), ("tokenProgram", "TOKEN_ID_W")):
        for i in range(4):
            m = re.search(rf"abbrev {prefix}{i} : UInt64 := 0x([0-9a-f]{{16}})", lean)
            if not m:
                errors.append(f"DeclaredId.lean: {prefix}{i} not found")
            elif key in w and int(m.group(1), 16) != w[key][i]:
                errors.append(f"DeclaredId.lean: {prefix}{i} = 0x{m.group(1)} does not match config {key} {ids[key]}")
        if f"`{ids[key]}`" not in lean:
            errors.append(f"DeclaredId.lean: doc comment does not name {ids[key]}")

    sh = (ROOT / "scripts/deploy-devnet.sh").read_text()
    for var, key in (("LOCK_DEPLOYER", "deployer"), ("LOCK_SOL_PROGRAM", "solProgram"), ("LOCK_TOKEN_PROGRAM", "tokenProgram")):
        m = re.search(rf'^{var}="([1-9A-HJ-NP-Za-km-z]+)"$', sh, re.M)
        if not m:
            errors.append(f"deploy-devnet.sh: {var} not found")
        elif m.group(1) != ids[key]:
            errors.append(f"deploy-devnet.sh: {var}={m.group(1)} does not match config {key} {ids[key]}")
    if f'DEVNET_GENESIS="{DEVNET_GENESIS}"' not in sh:
        errors.append("deploy-devnet.sh: DEVNET_GENESIS is not devnet's genesis hash")

    if errors:
        for e in errors:
            print("ERROR:", e, file=sys.stderr)
        return 1
    for k, v in ids.items():
        print(f"{k:13s} {v}")
    print("program ids agree: config/devnet-program-ids.json, DeclaredId.lean, deploy-devnet.sh")
    return 0


if __name__ == "__main__":
    sys.exit(main())
