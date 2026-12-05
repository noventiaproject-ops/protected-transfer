/-
  Differential test driver, Lean side: evaluates the Lean definition `ProtectedTransfer.payoutStep`
  (program/ProtectedTransfer/Program.lean) in lean-svm's `SolanaM` semantics, starting from
  `SvmState.empty`, for every case read from stdin.

  Input,  one case per line:  `<id> <op> <senderOk 0|1> <now> <releaseAt> <amount> <vaultLamports>`
  Output, one line per case:  `<id> ok <toRecipient> <toSender>`  or  `<id> err <code>`
  `<code>` is the raw lean-svm error value (`LeanSVM.Err.*`, e.g. 0x600000000 = InsufficientFunds),
  the same r0 value the compiled program returns, so the Rust side compares like with like.
  All numbers are decimal. Run from `program/`:  lake env lean --run tests/lean/PayoutDiff.lean
-/
import ProtectedTransfer.Program

open LeanSVM

namespace PayoutDiff

def runCase (op : UInt8) (ok : Bool) (now rel amt bal : UInt64) : String :=
  match ProtectedTransfer.payoutStep op ok now rel amt bal SvmState.empty with
  | .ok (r, s) _ => s!"ok {r} {s}"
  | .err c _ => s!"err {c}"

def parseLine (line : String) : Except String String := do
  let ws := (line.splitOn " ").filter (· ≠ "")
  match ws with
  | [id, op, ok, now, rel, amt, bal] =>
    let n (x : String) : Except String Nat :=
      match x.toNat? with | some v => .ok v | none => .error s!"bad number {x}"
    let opN ← n op
    let okN ← n ok
    let vals ← [now, rel, amt, bal].mapM n
    if opN ≥ 256 then throw s!"op out of range: {op}"
    if okN > 1 then throw s!"senderOk must be 0 or 1: {ok}"
    for v in vals do
      if v ≥ 2 ^ 64 then throw s!"value out of u64 range: {v}"
    match vals with
    | [a, b, c, d] =>
      return s!"{id} " ++ runCase opN.toUInt8 (okN == 1) a.toUInt64 b.toUInt64 c.toUInt64 d.toUInt64
    | _ => throw "unreachable"
  | _ => throw s!"bad line: {line}"

end PayoutDiff

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut count := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let t := String.ofList (line.toList.filter (fun c => c != '\n' && c != '\r'))
    if t.isEmpty then continue
    match PayoutDiff.parseLine t with
    | .ok out => stdout.putStrLn out; count := count + 1
    | .error e => IO.eprintln s!"PayoutDiff.lean: {e}"; return 2
  stdout.flush
  IO.eprintln s!"PayoutDiff.lean: evaluated {count} cases"
  return 0
