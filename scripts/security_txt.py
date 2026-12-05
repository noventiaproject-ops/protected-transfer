#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Noventia
"""security.txt for the two protected-transfer .so files. Python standard library only; reads and writes local files.

  security_txt.py check <file.so> [--base <lean-svm .so>] [--allow-placeholders] [--json]
      Parse the security.txt the way solana-security-txt 1.1.3 does (parser.rs: begin marker, key/value pairs,
      required name, project_url, contacts, policy; unknown or duplicate fields rejected), check that the
      `.security.txt` section header points at it, and, with --base, that every byte the sBPF loader maps
      (ELF header except e_shoff/e_shnum/e_shstrndx, program headers, .rodata, .text) equals the lean-svm build.
      Exit 1 on any problem, including FOUNDER-BLANK placeholders unless --allow-placeholders.

  security_txt.py add <base.so> <out.so> <sol|token> [--conf program/security-txt.conf]
      Independent second implementation of program/SecurityTxt.lean (same env overrides
      NOVENTIA_PROJECT_URL, NOVENTIA_POLICY_URL, NOVENTIA_SOURCE_URL). scripts/test-security-txt.sh checks that
      both produce the same bytes.
"""
import argparse, hashlib, json, os, struct, sys
from pathlib import Path

BEGIN = b"=======BEGIN SECURITY.TXT V1=======\0"
END = b"=======END SECURITY.TXT V1=======\0"
PLACEHOLDER = "FOUNDER-BLANK"
NAMES = {"sol": "Noventia protected transfer (SOL)", "token": "Noventia protected transfer (token)"}
ORDER = ["name", "project_url", "contacts", "policy", "preferred_languages", "source_code"]
KNOWN = {"name", "project_url", "contacts", "policy", "preferred_languages", "source_code", "source_release",
         "source_revision", "encryption", "auditors", "acknowledgements", "expiry"}
CONTACT_TYPES = {"email", "discord", "telegram", "twitter", "link", "other"}
ENV = {"project_url": "NOVENTIA_PROJECT_URL", "policy": "NOVENTIA_POLICY_URL", "source_code": "NOVENTIA_SOURCE_URL"}
ROOT = Path(__file__).resolve().parent.parent


class Bad(Exception):
    pass


def align(n, a):
    return (n + a - 1) // a * a


def elf_info(b):
    if b[:4] != b"\x7fELF":
        raise Bad("not an ELF file")
    machine, = struct.unpack_from("<H", b, 18)
    flags, = struct.unpack_from("<I", b, 48)
    phoff, shoff = struct.unpack_from("<QQ", b, 32)
    phnum, shentsize, shnum, shstrndx = struct.unpack_from("<HHHH", b, 56)
    if machine != 247 or flags != 3 or phoff != 64:
        raise Bad("not an sBPF v3 ELF")
    load_end = 64 + 56 * phnum
    for i in range(phnum):
        ptype, _, off, _, _, filesz, _, _ = struct.unpack_from("<IIQQQQQQ", b, 64 + 56 * i)
        if ptype != 1:
            raise Bad("program header %d is not PT_LOAD" % i)
        load_end = max(load_end, off + filesz)
    secs = []
    for i in range(shnum):
        name, typ, fl, addr, off, size, link, info, al, ent = struct.unpack_from("<IIQQQQIIQQ", b, shoff + 64 * i)
        secs.append(dict(name=name, type=typ, flags=fl, addr=addr, offset=off, size=size, align=al))
    st = secs[shstrndx]
    tab = b[st["offset"]:st["offset"] + st["size"]]
    for s in secs:
        s["name"] = tab[s["name"]:tab.index(b"\0", s["name"])].decode()
    return dict(phnum=phnum, shoff=shoff, shnum=shnum, shstrndx=shstrndx, load_end=load_end, sections=secs, shstrtab=tab)


def parse(data):
    """solana-security-txt 1.1.3 parser.rs `parse`, field by field."""
    if not data.startswith(BEGIN):
        raise Bad("security.txt doesn't start with the right string")
    end = data.find(END)
    if end < 0:
        raise Bad("Couldn't find end string")
    attrs, field = {}, None
    for part in data[len(BEGIN):end].split(b"\0"):
        if field is not None:
            attrs[field] = part.decode("utf-8")
            field = None
        else:
            field = part.decode("utf-8")
            if field in attrs:
                raise Bad("Duplicate field: %s" % field)
    for k in ("name", "project_url", "contacts", "policy"):
        if k not in attrs:
            raise Bad("Missing field: %s" % k)
    unknown = [k for k in attrs if k not in KNOWN]
    if unknown:
        raise Bad("Unknown field: %s" % unknown[0])
    for c in attrs["contacts"].split(","):
        if ":" not in c or c.split(":", 1)[0].strip().lower() not in CONTACT_TYPES:
            raise Bad("Invalid contact: %s" % c)
    return attrs


def find_and_parse(b):
    """solana-security-txt `find_and_parse`: what explorers and query-security-txt do with the program bytes."""
    start = b.find(BEGIN)
    if start < 0:
        raise Bad("Couldn't find start string")
    return start, parse(b[start:])


def trimmed_sha(b):
    return hashlib.sha256(b.rstrip(b"\0")).hexdigest()


def cmd_check(a):
    b = Path(a.so).read_bytes()
    out = dict(file=os.path.basename(a.so), size=len(b), sha256=hashlib.sha256(b).hexdigest(),
               lean_verify_sha256=trimmed_sha(b), problems=[])
    try:
        info = elf_info(b)
        start, attrs = find_and_parse(b)
        if b.find(BEGIN, start + 1) >= 0:
            out["problems"].append("more than one security.txt begin marker")
        end = b.find(END, start) + len(END)
        sec = [s for s in info["sections"] if s["name"] == ".security.txt"]
        if len(sec) != 1:
            out["problems"].append("no single .security.txt section header")
        else:
            s = sec[0]
            if (s["offset"], s["size"]) != (start, end - start):
                out["problems"].append(".security.txt section does not cover exactly the security.txt bytes")
            if s["flags"] & 2:
                out["problems"].append(".security.txt is marked SHF_ALLOC")
            if start < info["load_end"]:
                out["problems"].append("security.txt lies inside the loaded segments")
        out["security_txt"] = attrs
        out["security_txt_offset"] = start
        out["security_txt_size"] = end - start
        ph = [k for k, v in attrs.items() if v.startswith(PLACEHOLDER)]
        out["placeholders"] = ph
        if ph and not a.allow_placeholders:
            out["problems"].append("placeholder values (not for deploy or upgrade): " + ", ".join(ph))
        if a.base:
            base = Path(a.base).read_bytes()
            bi = elf_info(base)
            le = bi["load_end"]
            same = (le == info["load_end"] and b[64:le] == base[64:le]
                    and b[:40] == base[:40] and b[48:60] == base[48:60])
            out["base"] = dict(file=os.path.basename(a.base), size=len(base), sha256=hashlib.sha256(base).hexdigest(),
                               loaded_bytes=le, loaded_sha256=hashlib.sha256(base[64:le]).hexdigest(),
                               loaded_bytes_identical=same)
            if not same:
                out["problems"].append("loaded bytes (program headers, .rodata, .text) differ from the base build")
    except (Bad, UnicodeDecodeError, struct.error, ValueError, IndexError) as e:
        out["problems"].append(str(e))
    if a.json:
        print(json.dumps(out, indent=1))
    else:
        print("%s  %d bytes  sha256 %s" % (out["file"], out["size"], out["sha256"]))
        print("  lean verify sha256 (trailing zeros stripped) %s" % out["lean_verify_sha256"])
        for k, v in out.get("security_txt", {}).items():
            print("  %-20s %s" % (k, v))
        if "base" in out:
            print("  loaded bytes identical to %s (%s bytes after the ELF header): %s"
                  % (out["base"]["file"], out["base"]["loaded_bytes"] - 64, out["base"]["loaded_bytes_identical"]))
        for p in out["problems"]:
            print("  PROBLEM " + p)
        print("  " + ("OK" if not out["problems"] else "FAIL"))
    return 0 if not out["problems"] else 1


def values(conf_path, which):
    conf = {}
    for line in Path(conf_path).read_text().splitlines():
        line = line.strip()
        if line and not line.startswith("#") and "=" in line:
            k, v = line.split("=", 1)
            conf[k.strip()] = v.strip()
    v = {"name": NAMES[which], "contacts": conf.get("contacts", ""),
         "preferred_languages": conf.get("preferred_languages", "")}
    for k, env in ENV.items():
        e = os.environ.get(env, "").strip()
        v[k] = e if e else conf.get(k, "")
    for k in ORDER:
        x = v[k]
        if not x or any(ord(c) < 0x20 or ord(c) == 0x7f for c in x) or "=======" in x:
            raise Bad("%s: bad value %r" % (k, x))
        if k in ENV and not (x.startswith(PLACEHOLDER) or x.startswith("https://")):
            raise Bad("%s: must be an https:// URL or a %s placeholder" % (k, PLACEHOLDER))
        if k in ENV and ("," in x or " " in x):
            raise Bad("%s: no commas or spaces in a URL" % k)
    if v["contacts"] != "email:support@noventia.xyz":
        raise Bad("contacts must be email:support@noventia.xyz")
    return v


def cmd_add(a):
    v = values(a.conf, a.which)
    payload = BEGIN + b"".join(k.encode() + b"\0" + v[k].encode() + b"\0" for k in ORDER) + END
    b = Path(a.base).read_bytes()
    info = elf_info(b)
    if info["shnum"] != info["phnum"] + 2 or info["shstrndx"] != info["shnum"] - 1 \
            or info["shoff"] + 64 * info["shnum"] != len(b):
        raise Bad("not a lean-svm layout")
    st = info["sections"][-1]
    if st["name"] != ".shstrtab" or st["offset"] != align(info["load_end"], 8):
        raise Bad("unexpected .shstrtab")
    if any(s["name"] == ".security.txt" for s in info["sections"]):
        raise Bad("already has .security.txt")
    sec_off = st["offset"]
    tab = info["shstrtab"]
    new_tab = tab + b".security.txt\0"
    str_off = align(sec_off + len(payload), 8)
    shoff = align(str_off + len(new_tab), 8)
    out = bytearray(b[:sec_off])
    struct.pack_into("<Q", out, 40, shoff)
    struct.pack_into("<HH", out, 60, info["shnum"] + 1, info["shstrndx"] + 1)
    out += payload
    out += b"\0" * (str_off - len(out))
    out += new_tab
    out += b"\0" * (shoff - len(out))
    out += b[info["shoff"]:info["shoff"] + 64 * info["shstrndx"]]
    out += struct.pack("<IIQQQQIIQQ", len(tab), 1, 0, 0, sec_off, len(payload), 0, 0, 1, 0)
    shstr_name, = struct.unpack_from("<I", b, info["shoff"] + 64 * info["shstrndx"])
    out += struct.pack("<IIQQQQIIQQ", shstr_name, 3, 0, 0, str_off, len(new_tab), 0, 0, 1, 0)
    Path(a.out).write_bytes(bytes(out))
    print("%s %d bytes sha256 %s" % (a.out, len(out), hashlib.sha256(out).hexdigest()))
    return 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("check")
    c.add_argument("so")
    c.add_argument("--base")
    c.add_argument("--allow-placeholders", action="store_true")
    c.add_argument("--json", action="store_true")
    d = sub.add_parser("add")
    d.add_argument("base")
    d.add_argument("out")
    d.add_argument("which", choices=["sol", "token"])
    d.add_argument("--conf", default=str(ROOT / "program" / "security-txt.conf"))
    a = ap.parse_args()
    try:
        return cmd_check(a) if a.cmd == "check" else cmd_add(a)
    except Bad as e:
        print("security_txt.py: %s" % e, file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
