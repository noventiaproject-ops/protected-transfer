-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Noventia
/-
  SecurityTxt: post-link step that adds a Solana security.txt to a lean-svm `.so`.

    lake exe security-txt <in.so> <out.so> <sol|token> [security-txt.conf]

  The security.txt (format of https://github.com/neodyme-labs/solana-security-txt) is

    "=======BEGIN SECURITY.TXT V1=======\0" (key "\0" value "\0")* "=======END SECURITY.TXT V1=======\0"

  It goes into a new non-loaded ELF section `.security.txt` between the code and the section
  headers. Explorers and `query-security-txt` find it by scanning the program bytes for the two
  markers. What changes in the file, and nothing else:
    * three ELF header fields the sBPF v3 loader does not read (e_shoff, e_shnum, e_shstrndx);
    * the bytes after the end of the last PT_LOAD segment: the `.security.txt` blob, a new
      `.shstrtab` that also names `.security.txt`, and the section header table with one more entry.
  The program headers, `.rodata` (if any) and `.text` keep their offsets and bytes, so the code
  the loader maps and runs is byte-identical to the input. The step refuses any input that is not
  laid out the way lean-svm (bc9c7a14) writes it.

  Values: `security-txt.conf` (key=value lines), each field overridable by an environment variable:
    project_url  NOVENTIA_PROJECT_URL
    policy       NOVENTIA_POLICY_URL
    source_code  NOVENTIA_SOURCE_URL
  The values are baked into the binary: changing one later needs another program upgrade.
  A value starting with `FOUNDER-BLANK` is a placeholder; the step warns, and the deploy and
  upgrade checks refuse such a binary.
-/

namespace SecurityTxt

def beginMarker : String := "=======BEGIN SECURITY.TXT V1=======\x00"
def endMarker : String := "=======END SECURITY.TXT V1=======\x00"
def placeholderPrefix : String := "FOUNDER-BLANK"

def rdU16 (b : ByteArray) (o : Nat) : Nat := b[o]!.toNat + (b[o+1]!.toNat <<< 8)
def rdU32 (b : ByteArray) (o : Nat) : Nat := rdU16 b o + (rdU16 b (o+2) <<< 16)
def rdU64 (b : ByteArray) (o : Nat) : Nat := rdU32 b o + (rdU32 b (o+4) <<< 32)

def leBytes (n width : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for i in [0:width] do
    out := out.push ((n >>> (8 * i)) % 256).toUInt8
  return out

/-- Overwrite `width` bytes at `o` with `n` little-endian. -/
def wrLE (b : ByteArray) (o n width : Nat) : ByteArray := Id.run do
  let mut out := b
  for i in [0:width] do
    out := out.set! (o + i) ((n >>> (8 * i)) % 256).toUInt8
  return out

def alignUp (n a : Nat) : Nat := ((n + a - 1) / a) * a

def zeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)

def padTo (b : ByteArray) (n : Nat) : ByteArray :=
  if b.size < n then b ++ zeros (n - b.size) else b

def slice (b : ByteArray) (o n : Nat) : ByteArray := b.extract o (o + n)

/-- The name stored at offset `off` of a string table. -/
def strAt (tab : ByteArray) (off : Nat) : String := Id.run do
  let mut out := ByteArray.empty
  let mut i := off
  while i < tab.size && tab[i]! != 0 do
    out := out.push tab[i]!
    i := i + 1
  return String.fromUTF8! out

def shdr (name type_ flags addr off size link info align entsize : Nat) : ByteArray :=
  leBytes name 4 ++ leBytes type_ 4 ++ leBytes flags 8 ++ leBytes addr 8 ++ leBytes off 8 ++
  leBytes size 8 ++ leBytes link 4 ++ leBytes info 4 ++ leBytes align 8 ++ leBytes entsize 8

structure Fields where
  name : String
  projectUrl : String
  contacts : String
  policy : String
  preferredLanguages : String
  sourceCode : String

def Fields.pairs (f : Fields) : List (String × String) :=
  [("name", f.name), ("project_url", f.projectUrl), ("contacts", f.contacts),
   ("policy", f.policy), ("preferred_languages", f.preferredLanguages),
   ("source_code", f.sourceCode)]

def blob (f : Fields) : ByteArray := Id.run do
  let mut b := beginMarker.toUTF8
  for (k, v) in f.pairs do
    b := b ++ k.toUTF8 ++ ByteArray.mk #[0] ++ v.toUTF8 ++ ByteArray.mk #[0]
  return b ++ endMarker.toUTF8

/-- Strip ASCII spaces, tabs and CR from both ends. -/
def strip (s : String) : String :=
  let ws (c : Char) := c == ' ' || c == '\t' || c == '\r'
  String.ofList ((s.toList.dropWhile ws).reverse.dropWhile ws).reverse

def isPlaceholder (v : String) : Bool := v.startsWith placeholderPrefix

def checkValue (k v : String) : Except String Unit := do
  if v.isEmpty then throw s!"{k}: empty value"
  if v.any (fun c => c.toNat < 0x20 || c.toNat == 0x7f) then throw s!"{k}: control character in value"
  if (v.splitOn "=======").length > 1 then throw s!"{k}: value contains a security.txt marker"
  if k == "project_url" || k == "policy" || k == "source_code" then
    if !(isPlaceholder v || v.startsWith "https://") then
      throw s!"{k}: must be an https:// URL or a {placeholderPrefix} placeholder, got '{v}'"
    if v.any (· == ',') || v.any (· == ' ') then throw s!"{k}: no commas or spaces in a URL"

/-- Add the `.security.txt` section to a lean-svm ELF. -/
def addSection (elf payload : ByteArray) : Except String ByteArray := do
  if elf.size < 64 || slice elf 0 4 != ByteArray.mk #[0x7f, 0x45, 0x4c, 0x46] then
    throw "not an ELF file"
  if rdU16 elf 18 != 247 || rdU32 elf 48 != 3 then throw "not an sBPF v3 ELF (e_machine 247, e_flags 3)"
  let phnum := rdU16 elf 56
  let shoff := rdU64 elf 40
  let shnum := rdU16 elf 60
  let shstrndx := rdU16 elf 62
  if rdU64 elf 32 != 64 || rdU16 elf 54 != 56 || rdU16 elf 58 != 64 then throw "unexpected header sizes"
  if !(phnum == 1 || phnum == 2) || shnum != phnum + 2 || shstrndx != shnum - 1 then
    throw "unexpected program/section header counts (not a lean-svm layout)"
  if shoff + 64 * shnum != elf.size then throw "section header table is not at the end of the file"
  -- end of the last loaded byte
  let mut loadEnd := 64 + 56 * phnum
  for i in [0:phnum] do
    let p := 64 + 56 * i
    if rdU32 elf p != 1 then throw "program header is not PT_LOAD"
    let e := rdU64 elf (p + 8) + rdU64 elf (p + 32)
    if e > loadEnd then loadEnd := e
  -- .shstrtab: last section
  let sp := shoff + 64 * shstrndx
  if rdU32 elf (sp + 4) != 3 then throw "last section is not a string table"
  let strOff := rdU64 elf (sp + 24)
  let strSize := rdU64 elf (sp + 32)
  if strOff != alignUp loadEnd 8 || strOff + strSize > shoff then throw "unexpected .shstrtab placement"
  let tab := slice elf strOff strSize
  if strAt tab (rdU32 elf sp) != ".shstrtab" then throw "last section is not .shstrtab"
  for i in [0:shnum] do
    if strAt tab (rdU32 elf (shoff + 64 * i)) == ".security.txt" then throw "input already has .security.txt"
  -- everything between the end of the loaded bytes and the section headers is padding + .shstrtab
  for i in [loadEnd:shoff] do
    if !(strOff ≤ i && i < strOff + strSize) && elf[i]! != 0 then throw "unexpected bytes after the code"
  -- new layout
  let secOff := strOff
  let newTab := tab ++ ".security.txt".toUTF8 ++ ByteArray.mk #[0]
  let secName := tab.size
  let newStrOff := alignUp (secOff + payload.size) 8
  let newShoff := alignUp (newStrOff + newTab.size) 8
  let mut out := slice elf 0 secOff
  out := wrLE out 40 newShoff 8
  out := wrLE out 60 (shnum + 1) 2
  out := wrLE out 62 (shstrndx + 1) 2
  out := out ++ payload
  out := padTo out newStrOff
  out := out ++ newTab
  out := padTo out newShoff
  -- section headers: the old ones except .shstrtab, then .security.txt, then the moved .shstrtab
  out := out ++ slice elf shoff (64 * shstrndx)
  out := out ++ shdr secName 1 0 0 secOff payload.size 0 0 1 0
  out := out ++ shdr (rdU32 elf sp) 3 0 0 newStrOff newTab.size 0 0 1 0
  -- the loaded bytes must be untouched
  if slice out 64 (loadEnd - 64) != slice elf 64 (loadEnd - 64) then throw "internal: loaded bytes changed"
  return out

def parseConf (s : String) : List (String × String) :=
  (s.splitOn "\n").filterMap fun line =>
    let l := strip line
    if l.isEmpty || l.startsWith "#" then none
    else match l.splitOn "=" with
      | k :: rest => some (strip k, strip ("=".intercalate rest))
      | [] => none

end SecurityTxt

open SecurityTxt in
def main (args : List String) : IO UInt32 := do
  let (inPath, outPath, which, confPath) ← match args with
    | [i, o, w] => pure (i, o, w, "security-txt.conf")
    | [i, o, w, c] => pure (i, o, w, c)
    | _ => do
      IO.eprintln "usage: security-txt <in.so> <out.so> <sol|token> [security-txt.conf]"
      return 2
  let name ← match which with
    | "sol" => pure "Noventia protected transfer (SOL)"
    | "token" => pure "Noventia protected transfer (token)"
    | _ => do IO.eprintln "third argument must be sol or token"; return 2
  let conf := parseConf (← IO.FS.readFile confPath)
  let get (k env : String) : IO String := do
    match (← IO.getEnv env) with
    | some v => if (strip v).isEmpty then pure ((conf.lookup k).getD "") else pure (strip v)
    | none => pure ((conf.lookup k).getD "")
  let f : Fields := {
    name, contacts := (conf.lookup "contacts").getD "",
    preferredLanguages := (conf.lookup "preferred_languages").getD "",
    projectUrl := ← get "project_url" "NOVENTIA_PROJECT_URL",
    policy := ← get "policy" "NOVENTIA_POLICY_URL",
    sourceCode := ← get "source_code" "NOVENTIA_SOURCE_URL" }
  for (k, v) in f.pairs do
    match checkValue k v with
    | .ok () => pure ()
    | .error e => do IO.eprintln s!"security-txt: {e}"; return 1
  if f.contacts != "email:support@noventia.xyz" then
    IO.eprintln "security-txt: contacts must be email:support@noventia.xyz"; return 1
  let elf ← IO.FS.readBinFile inPath
  match addSection elf (blob f) with
  | .error e => do IO.eprintln s!"security-txt: {inPath}: {e}"; return 1
  | .ok out => do
    IO.FS.writeBinFile outPath out
    IO.println s!"security-txt: {outPath} ({out.size} bytes, input {elf.size} bytes)"
    for (k, v) in f.pairs do
      IO.println s!"  {k}: {v}"
    if f.pairs.any (fun (_, v) => isPlaceholder v) then
      IO.eprintln s!"WARNING: {outPath} holds {placeholderPrefix} placeholders. Not for deploy or upgrade: set the URLs and rebuild."
    return 0
