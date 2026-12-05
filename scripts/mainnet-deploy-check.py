#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Noventia
"""Read-only guard around the mainnet deploy that YOU run with the Solana CLI. It sends nothing and reads no key.

  scripts/mainnet-deploy-check.py before --deployer <NEW_DEPLOYER_PUBKEY> --hashes <BUILD_DIR>/hashes.txt [--rpc URL]
  scripts/mainnet-deploy-check.py after  --deployer <NEW_DEPLOYER_PUBKEY> --hashes <BUILD_DIR>/hashes.txt [--rpc URL]

Both refuse at once if the deployer is the devnet deployer 6FswgyFaF2CisNk97caToQZeRyqzHj9qqufSkZL2yu3H:
mainnet uses a NEW deployer keypair, and the devnet one must never deploy or own a mainnet program.

before: the RPC is mainnet (genesis hash); both program ids from hashes.txt are still unused; the deployer can pay
        roughly the program rent (2 x size + headroom); then it prints the deploy commands to run yourself.
after : for both programs, the upgrade authority is the deployer you named, and the deployed bytes (ProgramData,
        trailing zeros stripped) hash to the value in hashes.txt (the value recorded in REVIEW.md).
Exit 0 when every check passed, 2 bad arguments, 4 a check failed, 5 RPC problem.
"""
import argparse, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from chain_checks import (DEVNET_DEPLOYER, GENESIS, DEFAULT_RPC, Refuse, addr_bytes, get_account, program_hash,  # noqa: E402
                                 rpc_call)


def lines(path):
    out = []
    for l in Path(path).read_text().splitlines():
        t = l.split()
        if len(t) >= 4 and t[0] == "mainnet":
            kv = dict(x.split("=", 1) for x in t[2:] if "=" in x)
            out.append({"id": t[1], "hash": kv["lean_verify_sha256"], "size": int(kv["size"]), "name": l.split("(", 1)[-1].split(",")[0]})
    if len(out) != 2:
        raise Refuse(2, "expected 2 mainnet lines in %s (from scripts/mainnet-build.sh)" % path)
    return out


def run(a):
    addr_bytes(a.deployer, "--deployer")
    if a.deployer == DEVNET_DEPLOYER:
        raise Refuse(4, "REFUSED: %s is the devnet deployer. Create a new deployer keypair for mainnet "
                        "(solana-keygen new -o <NEW_DEPLOYER_KEYPAIR_FILE>) and pass its address." % DEVNET_DEPLOYER)
    progs = lines(a.hashes)
    for p in progs:
        addr_bytes(p["id"], "program id")
        if p["id"] == a.deployer:
            raise Refuse(2, "the deployer cannot also be a program id")
    url = a.rpc or DEFAULT_RPC["mainnet"]
    if rpc_call(url, "getGenesisHash", []) != GENESIS["mainnet"]:
        raise Refuse(5, "REFUSED: %s is not a mainnet RPC (genesis hash differs)" % url)
    print("ok   deployer %s is not the devnet deployer" % a.deployer)
    print("ok   RPC is mainnet")
    if a.step == "before":
        for p in progs:
            if get_account(url, p["id"]) is not None:
                raise Refuse(4, "REFUSED: %s (%s) already has an account on mainnet." % (p["id"], p["name"]))
            print("ok   %s (%s) is unused on mainnet" % (p["id"], p["name"]))
        need = sum(int(rpc_call(url, "getMinimumBalanceForRentExemption", [p["size"] * 2 + 45])) for p in progs) + 50_000_000
        bal = int(rpc_call(url, "getBalance", [a.deployer, {"commitment": "finalized"}])["value"])
        if bal < need:
            raise Refuse(4, "REFUSED: the deployer holds %.6f SOL; plan on at least %.6f SOL for both deploys (rent of 2x the size, plus fees)." % (bal / 1e9, need / 1e9))
        print("ok   deployer balance %.6f SOL covers about %.6f SOL" % (bal / 1e9, need / 1e9))
        print("\nRun these yourself (Solana CLI); this script runs none of them:")
        print("  solana config set --url mainnet-beta --keypair <NEW_DEPLOYER_KEYPAIR_FILE>")
        print("  solana address        # must print %s" % a.deployer)
        for p, kp in zip(progs, ("<MAINNET_SOL_PROGRAM_KEYPAIR_FILE>", "<MAINNET_TOKEN_PROGRAM_KEYPAIR_FILE>")):
            print("  solana program deploy <BUILD_DIR>/%s --program-id %s --with-compute-unit-price 10000 --max-sign-attempts 10" % (p["name"], kp))
        print("Then: scripts/mainnet-deploy-check.py after --deployer %s --hashes %s" % (a.deployer, a.hashes))
        return
    for p in progs:
        got, auth, _ = program_hash(url, p["id"])
        if auth == DEVNET_DEPLOYER:
            raise Refuse(4, "REFUSED: %s is owned by the devnet deployer; move the authority to the new deployer now." % p["id"])
        if auth != a.deployer:
            raise Refuse(4, "REFUSED: the upgrade authority of %s is %s, not %s." % (p["id"], auth or "none (final)", a.deployer))
        if got != p["hash"]:
            raise Refuse(4, "REFUSED: the bytes at %s hash to %s, not %s from hashes.txt." % (p["id"], got, p["hash"]))
        print("ok   %s (%s): authority %s, bytes match %s" % (p["id"], p["name"], auth, got))
    print("all checks passed")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("step", choices=["before", "after"])
    ap.add_argument("--deployer", required=True)
    ap.add_argument("--hashes", required=True)
    ap.add_argument("--rpc")
    a = ap.parse_args()
    try:
        run(a)
    except Refuse as r:
        print(r.msg, file=sys.stderr)
        sys.exit(r.code)


if __name__ == "__main__":
    main()
