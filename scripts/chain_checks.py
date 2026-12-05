#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Noventia
"""Read-only chain checks shared by the deployment scripts. Python standard library only.

They send no transaction, read no keypair and need no secret: only JSON-RPC read methods
(getGenesisHash, getAccountInfo).
"""
import base64, hashlib, json, urllib.request


B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


DEVNET_DEPLOYER = "6FswgyFaF2CisNk97caToQZeRyqzHj9qqufSkZL2yu3H"  # must never own or deploy the mainnet programs


LOADER = "BPFLoaderUpgradeab1e11111111111111111111111"


GENESIS = {
    "devnet": "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG",
    "mainnet": "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d",
}


DEFAULT_RPC = {"devnet": "https://api.devnet.solana.com", "mainnet": "https://api.mainnet-beta.solana.com"}


class Refuse(Exception):
    def __init__(self, code, msg):
        super().__init__(msg)
        self.code, self.msg = code, msg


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


def addr_bytes(s, what):
    try:
        b = b58decode(s)
    except ValueError:
        raise Refuse(2, "%s is not a base58 address: %r" % (what, s))
    if len(b) != 32:
        raise Refuse(2, "%s must decode to 32 bytes, got %d" % (what, len(b)))
    return b


def rpc_call(url, method, params):
    req = urllib.request.Request(url, data=json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode(),
                                 headers={"content-type": "application/json"})
    try:
        with urllib.request.urlopen(req, timeout=30) as r:
            out = json.load(r)
    except Exception as e:  # network or HTTP error
        raise Refuse(5, "RPC %s failed: %s" % (method, e))
    if "error" in out:
        raise Refuse(5, "RPC %s returned an error: %s" % (method, out["error"]))
    return out["result"]


def get_account(url, address):
    r = rpc_call(url, "getAccountInfo", [address, {"encoding": "base64", "commitment": "finalized"}])["value"]
    if r is None:
        return None
    return {"owner": r["owner"], "executable": r["executable"], "lamports": r["lamports"],
            "data": base64.b64decode(r["data"][0])}


def program_hash(url, program_id):
    """Returns (trimmed sha256 hex, upgrade authority or None, programdata size) for an upgradeable program."""
    acc = get_account(url, program_id)
    if acc is None:
        raise Refuse(4, "REFUSED: no account at program id %s on this cluster (not deployed yet)." % program_id)
    if not acc["executable"] or acc["owner"] != LOADER or len(acc["data"]) != 36 or acc["data"][:4] != b"\x02\0\0\0":
        raise Refuse(4, "REFUSED: %s is not an upgradeable-loader program account." % program_id)
    pd_addr = b58encode(acc["data"][4:36])
    pd = get_account(url, pd_addr)
    if pd is None or pd["owner"] != LOADER or len(pd["data"]) < 45 or pd["data"][:4] != b"\x03\0\0\0":
        raise Refuse(4, "REFUSED: ProgramData account %s of %s is missing or malformed." % (pd_addr, program_id))
    authority = b58encode(pd["data"][13:45]) if pd["data"][12] == 1 else None
    elf = pd["data"][45:]
    trimmed = elf.rstrip(b"\0")
    return hashlib.sha256(trimmed).hexdigest(), authority, len(elf)
