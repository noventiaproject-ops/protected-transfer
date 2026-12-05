/- Written by program/tests/src/bin/payout_diff.rs (do not edit): every edge case of the payoutStep
   differential test, each checked by the Lean kernel (`decide`) against the Lean definition `payoutStep`.
   `-- sol binary` / `-- token binary`: the case was run through the product .so in LiteSVM and matched.
   For an error the right-hand side IS the code the .so returned. For a success it is the Lean pair; the harness
   checked that the money the .so moved equals it (SOL release: both amounts; SOL cancel/reclaim: their sum,
   both go to the sender; token: the ordered list of non-zero TransferChecked amounts).
   `-- ... lean-only`: op 0 / op >= 4 (never reach payoutStep in the .so) or a SOL vault with 0 lamports
   (cannot exist); the right-hand side is the Lean interpreter's answer, so these check interpreter = kernel. -/
import ProtectedTransfer.Program
open LeanSVM

namespace PayoutDiffEdges
inductive Out where | ok (r s : UInt64) | err (c : UInt64) deriving DecidableEq
def run (op : UInt8) (ok : Bool) (now rel amt bal : UInt64) : Out :=
  match ProtectedTransfer.payoutStep op ok now rel amt bal SvmState.empty with
  | .ok (r, s) _ => .ok r s
  | .err c _ => .err c

example : run 0 false 0 0 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 18446744073709551615 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 0 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073709551615 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 1 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1 0 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800000000 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1799999999 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800000001 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800604799 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800604800 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800604801 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946815 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551614 18446744073708946815 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073708946815 18446744073708946815 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946816 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 18446744073708946816 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073708946816 18446744073708946816 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946814 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 604799 0 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 0 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 18446744073709551615 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 0 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073709551615 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 1 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1 0 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800000000 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1799999999 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800000001 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800604799 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800604800 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800604801 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946815 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551614 18446744073708946815 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073708946815 18446744073708946815 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946816 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 18446744073708946816 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073708946816 18446744073708946816 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946814 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 604799 0 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 0 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 0 18446744073709551615 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 0 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073709551615 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 0 1 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 1 0 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 1800000000 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 1799999999 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 1800000001 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 1800604799 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 1800604800 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 1800604801 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 18446744073709551614 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 18446744073708946815 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 0 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 18446744073708946816 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946814 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 604799 0 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 0 0 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 18446744073709551615 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 0 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073709551615 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 1 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1 0 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800000000 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1799999999 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800000001 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800604799 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800604800 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800604801 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946815 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551614 18446744073708946815 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073708946815 18446744073708946815 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946816 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 18446744073708946816 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073708946816 18446744073708946816 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946814 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 604799 0 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 0 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 18446744073709551615 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 0 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073709551615 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 1 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1 0 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800000000 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1799999999 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800000001 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800604799 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800604800 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800604801 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551614 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073708946815 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073708946816 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946814 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 604799 0 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 18446744073709551615 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 1 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800000000 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1799999999 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800000001 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800604799 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800604800 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800604801 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 604799 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 18446744073709551615 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073709551615 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 1 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800000000 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1799999999 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800000001 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800604799 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800604800 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800604801 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551614 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073708946815 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073708946816 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946814 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 604799 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 0 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 0 1 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 1 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 1800000000 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 1799999999 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 1800000001 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 1800604799 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 1800604800 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 1800604801 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 0 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 604799 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 0 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 0 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 0 1 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 1 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 1800000000 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 1799999999 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 1800000001 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 1800604799 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 1800604800 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 1800604801 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 18446744073709551614 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 18446744073708946815 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 0 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 18446744073708946816 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946814 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 604799 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 0 0 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 18446744073709551615 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 0 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073709551615 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 1 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1 0 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800000000 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1799999999 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800000001 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800604799 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800604800 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800604801 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551614 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073708946815 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073708946816 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946814 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 604799 0 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 0 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 18446744073709551615 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 0 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073709551615 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 1 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1 0 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800000000 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1799999999 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800000001 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800604799 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800604800 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800604801 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551614 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073708946815 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073708946816 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946814 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 604799 0 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 0 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 18446744073709551615 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 0 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073709551615 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 1 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1 0 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800000000 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1799999999 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800000001 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800604799 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800604800 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 1800604801 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551614 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073708946815 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073708946816 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946814 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 604799 0 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 false 0 0 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 0 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 0 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 0 1 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 1 0 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 1800000000 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 1799999999 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 1800000001 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 1800604799 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 1800604800 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 1800604801 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 18446744073709551614 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 18446744073708946815 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 0 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 18446744073708946816 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 18446744073709551615 18446744073708946814 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 604799 0 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 0 0 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 18446744073709551615 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 0 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073709551615 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 1 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1 0 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800000000 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1799999999 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800000001 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800604799 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800604800 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800604801 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946815 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551614 18446744073708946815 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073708946815 18446744073708946815 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946816 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 18446744073708946816 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073708946816 18446744073708946816 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946814 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 604799 0 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 0 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 18446744073709551615 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 0 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073709551615 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 1 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1 0 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800000000 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1799999999 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800000001 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800604799 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800604800 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800604801 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946815 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551614 18446744073708946815 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073708946815 18446744073708946815 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946816 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 18446744073708946816 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073708946816 18446744073708946816 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946814 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 604799 0 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 0 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 0 18446744073709551615 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 0 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073709551615 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 0 1 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 1 0 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 1800000000 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 1799999999 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 1800000001 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 1800604799 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 1800604800 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 1800604801 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 18446744073709551614 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 18446744073708946815 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 0 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 18446744073708946816 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946814 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 604799 0 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 0 0 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 18446744073709551615 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 0 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073709551615 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 1 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1 0 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800000000 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1799999999 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800000001 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800604799 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800604800 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800604801 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946815 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551614 18446744073708946815 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073708946815 18446744073708946815 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946816 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 18446744073708946816 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073708946816 18446744073708946816 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946814 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 604799 0 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 0 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 18446744073709551615 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 0 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073709551615 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 1 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1 0 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800000000 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1799999999 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800000001 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800604799 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800604800 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800604801 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551614 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073708946815 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073708946816 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946814 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 604799 0 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 18446744073709551615 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 1 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800000000 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1799999999 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800000001 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800604799 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800604800 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800604801 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 604799 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 18446744073709551615 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073709551615 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 1 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800000000 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1799999999 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800000001 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800604799 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800604800 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800604801 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551614 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073708946815 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073708946816 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946814 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 604799 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 0 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 0 1 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 1 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 1800000000 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 1799999999 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 1800000001 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 1800604799 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 1800604800 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 1800604801 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 0 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 604799 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 0 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 0 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 0 1 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 1 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 1800000000 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 1799999999 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 1800000001 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 1800604799 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 1800604800 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 1800604801 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 18446744073709551614 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 18446744073708946815 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 0 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 18446744073708946816 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946814 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 604799 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 0 0 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 18446744073709551615 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 0 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073709551615 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 1 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1 0 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800000000 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1799999999 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800000001 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800604799 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800604800 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800604801 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551614 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073708946815 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073708946816 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946814 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 604799 0 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 0 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 18446744073709551615 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 0 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073709551615 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 1 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1 0 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800000000 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1799999999 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800000001 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800604799 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800604800 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800604801 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551614 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073708946815 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073708946816 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946814 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 604799 0 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 0 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 18446744073709551615 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 0 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073709551615 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 1 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1 0 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800000000 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1799999999 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800000001 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800604799 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800604800 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 1800604801 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551614 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073708946815 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073708946816 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946814 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 604799 0 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 0 true 0 0 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 0 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 0 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 0 1 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 1 0 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 1800000000 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 1799999999 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 1800000001 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 1800604799 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 1800604800 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 1800604801 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 18446744073709551614 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 18446744073708946815 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 0 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 18446744073708946816 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 18446744073709551615 18446744073708946814 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 true 604799 0 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 1 false 0 0 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 0 18446744073709551615 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 18446744073709551615 0 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 18446744073709551615 18446744073709551615 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 0 1 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 1 0 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 1800000000 1800000000 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 1799999999 1800000000 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 1800000001 1800000000 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 1800604799 1800000000 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 1800604800 1800000000 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 1800604801 1800000000 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 18446744073709551615 18446744073708946815 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 18446744073709551614 18446744073708946815 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 18446744073708946815 18446744073708946815 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 18446744073709551615 18446744073708946816 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 0 18446744073708946816 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 18446744073708946816 18446744073708946816 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 18446744073709551615 18446744073708946814 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 604799 0 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 0 0 0 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 0 18446744073709551615 0 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 0 0 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073709551615 0 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 0 1 0 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1 0 0 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800000000 1800000000 0 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1799999999 1800000000 0 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800000001 1800000000 0 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800604799 1800000000 0 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800604800 1800000000 0 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800604801 1800000000 0 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073708946815 0 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551614 18446744073708946815 0 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073708946815 18446744073708946815 0 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073708946816 0 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 0 18446744073708946816 0 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073708946816 18446744073708946816 0 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073708946814 0 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 604799 0 0 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 0 0 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 0 18446744073709551615 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 18446744073709551615 0 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 18446744073709551615 18446744073709551615 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 0 1 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 1 0 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 1800000000 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 1799999999 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 1800000001 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 1800604799 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 1800604800 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 1800604801 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 18446744073709551615 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 18446744073709551614 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 18446744073708946815 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 18446744073709551615 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 0 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 18446744073708946816 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 18446744073709551615 18446744073708946814 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 604799 0 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 0 0 1 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 0 18446744073709551615 1 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 0 1 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073709551615 1 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 0 1 1 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1 0 1 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800000000 1800000000 1 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1799999999 1800000000 1 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800000001 1800000000 1 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800604799 1800000000 1 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800604800 1800000000 1 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800604801 1800000000 1 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073708946815 1 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551614 18446744073708946815 1 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073708946815 18446744073708946815 1 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073708946816 1 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 0 18446744073708946816 1 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073708946816 18446744073708946816 1 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073708946814 1 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 604799 0 1 1 = .err 34359738368 := by decide -- sol binary
example : run 1 false 0 0 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 0 18446744073709551615 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 0 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073709551615 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 0 1 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1 0 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800000000 1800000000 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1799999999 1800000000 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800000001 1800000000 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800604799 1800000000 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800604800 1800000000 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800604801 1800000000 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073708946815 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551614 18446744073708946815 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073708946815 18446744073708946815 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073708946816 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 0 18446744073708946816 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073708946816 18446744073708946816 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073708946814 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 604799 0 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 0 0 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 0 18446744073709551615 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 0 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 0 1 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1 0 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800000000 1800000000 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1799999999 1800000000 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800000001 1800000000 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800604799 1800000000 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800604800 1800000000 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800604801 1800000000 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 0 18446744073708946816 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 604799 0 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 0 0 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 0 18446744073709551615 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 0 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073709551615 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 0 1 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1 0 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800000000 1800000000 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1799999999 1800000000 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800000001 1800000000 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800604799 1800000000 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800604800 1800000000 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800604801 1800000000 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073708946815 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551614 18446744073708946815 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073708946815 18446744073708946815 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073708946816 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 0 18446744073708946816 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073708946816 18446744073708946816 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073708946814 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 604799 0 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 0 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 false 0 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 false 18446744073709551615 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 false 0 1 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 false 1 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 false 1800000000 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 false 1799999999 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 false 1800000001 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 false 1800604799 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 false 1800604800 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 false 1800604801 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 false 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 false 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 false 0 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 false 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 false 604799 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 false 0 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 0 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 18446744073709551615 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 18446744073709551615 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 0 1 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 1 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 1800000000 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 1799999999 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 1800000001 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 1800604799 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 1800604800 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 1800604801 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 18446744073709551615 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 18446744073709551614 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 18446744073708946815 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 18446744073709551615 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 0 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 18446744073708946816 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 18446744073709551615 18446744073708946814 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 604799 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 false 0 0 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 0 18446744073709551615 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 0 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073709551615 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 0 1 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1 0 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800000000 1800000000 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1799999999 1800000000 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800000001 1800000000 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800604799 1800000000 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800604800 1800000000 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800604801 1800000000 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073708946815 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551614 18446744073708946815 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073708946815 18446744073708946815 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073708946816 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 0 18446744073708946816 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073708946816 18446744073708946816 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073708946814 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 604799 0 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 1 false 0 0 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 0 18446744073709551615 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 0 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073709551615 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 0 1 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1 0 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800000000 1800000000 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1799999999 1800000000 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800000001 1800000000 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800604799 1800000000 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800604800 1800000000 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800604801 1800000000 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073708946815 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551614 18446744073708946815 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073708946815 18446744073708946815 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073708946816 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 0 18446744073708946816 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073708946816 18446744073708946816 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073708946814 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 604799 0 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 0 0 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 0 18446744073709551615 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 0 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073709551615 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 0 1 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1 0 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800000000 1800000000 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1799999999 1800000000 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800000001 1800000000 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800604799 1800000000 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800604800 1800000000 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 1800604801 1800000000 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073708946815 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551614 18446744073708946815 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073708946815 18446744073708946815 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073708946816 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 0 18446744073708946816 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073708946816 18446744073708946816 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073708946814 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 604799 0 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 1 false 0 0 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 false 0 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 false 18446744073709551615 0 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 false 0 1 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 false 1 0 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 false 1800000000 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 false 1799999999 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 false 1800000001 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 false 1800604799 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 false 1800604800 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 false 1800604801 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 false 18446744073709551614 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 false 18446744073708946815 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 false 0 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 false 18446744073708946816 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 false 18446744073709551615 18446744073708946814 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 false 604799 0 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 true 0 0 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 0 18446744073709551615 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 18446744073709551615 0 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 18446744073709551615 18446744073709551615 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 0 1 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 1 0 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 1800000000 1800000000 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 1799999999 1800000000 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 1800000001 1800000000 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 1800604799 1800000000 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 1800604800 1800000000 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 1800604801 1800000000 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 18446744073709551615 18446744073708946815 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 18446744073709551614 18446744073708946815 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 18446744073708946815 18446744073708946815 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 18446744073709551615 18446744073708946816 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 0 18446744073708946816 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 18446744073708946816 18446744073708946816 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 18446744073709551615 18446744073708946814 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 604799 0 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 0 0 0 1 = .err 8589934592 := by decide -- sol binary
example : run 1 true 0 18446744073709551615 0 1 = .ok 0 1 := by decide -- sol binary
example : run 1 true 18446744073709551615 0 0 1 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073709551615 0 1 = .err 8589934592 := by decide -- sol binary
example : run 1 true 0 1 0 1 = .ok 0 1 := by decide -- sol binary
example : run 1 true 1 0 0 1 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1800000000 1800000000 0 1 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1799999999 1800000000 0 1 = .ok 0 1 := by decide -- sol binary
example : run 1 true 1800000001 1800000000 0 1 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1800604799 1800000000 0 1 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1800604800 1800000000 0 1 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1800604801 1800000000 0 1 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073708946815 0 1 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551614 18446744073708946815 0 1 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073708946815 18446744073708946815 0 1 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073708946816 0 1 = .err 8589934592 := by decide -- sol binary
example : run 1 true 0 18446744073708946816 0 1 = .ok 0 1 := by decide -- sol binary
example : run 1 true 18446744073708946816 18446744073708946816 0 1 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073708946814 0 1 = .err 8589934592 := by decide -- sol binary
example : run 1 true 604799 0 0 1 = .err 8589934592 := by decide -- sol binary
example : run 1 true 0 0 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 0 18446744073709551615 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 18446744073709551615 0 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 18446744073709551615 18446744073709551615 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 0 1 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 1 0 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 1800000000 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 1799999999 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 1800000001 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 1800604799 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 1800604800 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 1800604801 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 18446744073709551615 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 18446744073709551614 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 18446744073708946815 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 18446744073709551615 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 0 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 18446744073708946816 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 18446744073709551615 18446744073708946814 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 604799 0 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 0 0 1 1 = .err 8589934592 := by decide -- sol binary
example : run 1 true 0 18446744073709551615 1 1 = .ok 0 1 := by decide -- sol binary
example : run 1 true 18446744073709551615 0 1 1 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073709551615 1 1 = .err 8589934592 := by decide -- sol binary
example : run 1 true 0 1 1 1 = .ok 0 1 := by decide -- sol binary
example : run 1 true 1 0 1 1 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1800000000 1800000000 1 1 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1799999999 1800000000 1 1 = .ok 0 1 := by decide -- sol binary
example : run 1 true 1800000001 1800000000 1 1 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1800604799 1800000000 1 1 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1800604800 1800000000 1 1 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1800604801 1800000000 1 1 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073708946815 1 1 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551614 18446744073708946815 1 1 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073708946815 18446744073708946815 1 1 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073708946816 1 1 = .err 8589934592 := by decide -- sol binary
example : run 1 true 0 18446744073708946816 1 1 = .ok 0 1 := by decide -- sol binary
example : run 1 true 18446744073708946816 18446744073708946816 1 1 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073708946814 1 1 = .err 8589934592 := by decide -- sol binary
example : run 1 true 604799 0 1 1 = .err 8589934592 := by decide -- sol binary
example : run 1 true 0 0 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 0 18446744073709551615 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 1 true 18446744073709551615 0 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073709551615 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 0 1 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 1 true 1 0 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1800000000 1800000000 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1799999999 1800000000 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 1 true 1800000001 1800000000 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1800604799 1800000000 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1800604800 1800000000 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1800604801 1800000000 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073708946815 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551614 18446744073708946815 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073708946815 18446744073708946815 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073708946816 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 0 18446744073708946816 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 1 true 18446744073708946816 18446744073708946816 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073708946814 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 604799 0 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 0 0 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 0 18446744073709551615 18446744073709551615 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 1 true 18446744073709551615 0 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 0 1 18446744073709551615 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 1 true 1 0 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1800000000 1800000000 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1799999999 1800000000 18446744073709551615 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 1 true 1800000001 1800000000 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1800604799 1800000000 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1800604800 1800000000 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1800604801 1800000000 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 0 18446744073708946816 18446744073709551615 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 1 true 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 604799 0 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 0 0 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 0 18446744073709551615 18446744073709551614 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 1 true 18446744073709551615 0 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073709551615 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 0 1 18446744073709551614 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 1 true 1 0 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1800000000 1800000000 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1799999999 1800000000 18446744073709551614 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 1 true 1800000001 1800000000 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1800604799 1800000000 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1800604800 1800000000 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1800604801 1800000000 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073708946815 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551614 18446744073708946815 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073708946815 18446744073708946815 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073708946816 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 0 18446744073708946816 18446744073709551614 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 1 true 18446744073708946816 18446744073708946816 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073708946814 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 604799 0 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 0 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 true 0 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 true 18446744073709551615 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 true 0 1 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 true 1 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 true 1800000000 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 true 1799999999 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 true 1800000001 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 true 1800604799 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 true 1800604800 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 true 1800604801 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 true 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 true 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 true 0 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 true 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 true 604799 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 1 true 0 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 0 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 18446744073709551615 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 18446744073709551615 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 0 1 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 1 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 1800000000 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 1799999999 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 1800000001 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 1800604799 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 1800604800 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 1800604801 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 18446744073709551615 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 18446744073709551614 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 18446744073708946815 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 18446744073709551615 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 0 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 18446744073708946816 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 18446744073709551615 18446744073708946814 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 604799 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 1 true 0 0 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 0 18446744073709551615 1 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 1 true 18446744073709551615 0 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073709551615 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 0 1 1 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 1 true 1 0 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1800000000 1800000000 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1799999999 1800000000 1 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 1 true 1800000001 1800000000 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1800604799 1800000000 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1800604800 1800000000 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1800604801 1800000000 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073708946815 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551614 18446744073708946815 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073708946815 18446744073708946815 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073708946816 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 0 18446744073708946816 1 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 1 true 18446744073708946816 18446744073708946816 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073708946814 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 604799 0 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 1 true 0 0 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 1 true 0 18446744073709551615 5000000 5000000 = .ok 0 5000000 := by decide -- sol binary
example : run 1 true 18446744073709551615 0 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073709551615 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 1 true 0 1 5000000 5000000 = .ok 0 5000000 := by decide -- sol binary
example : run 1 true 1 0 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1800000000 1800000000 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1799999999 1800000000 5000000 5000000 = .ok 0 5000000 := by decide -- sol binary
example : run 1 true 1800000001 1800000000 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1800604799 1800000000 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1800604800 1800000000 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1800604801 1800000000 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073708946815 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551614 18446744073708946815 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073708946815 18446744073708946815 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073708946816 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 1 true 0 18446744073708946816 5000000 5000000 = .ok 0 5000000 := by decide -- sol binary
example : run 1 true 18446744073708946816 18446744073708946816 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073708946814 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 1 true 604799 0 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 1 true 0 0 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 1 true 0 18446744073709551615 2000000 3000000 = .ok 0 3000000 := by decide -- sol binary
example : run 1 true 18446744073709551615 0 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073709551615 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 1 true 0 1 2000000 3000000 = .ok 0 3000000 := by decide -- sol binary
example : run 1 true 1 0 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1800000000 1800000000 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1799999999 1800000000 2000000 3000000 = .ok 0 3000000 := by decide -- sol binary
example : run 1 true 1800000001 1800000000 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1800604799 1800000000 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1800604800 1800000000 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 1 true 1800604801 1800000000 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073708946815 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551614 18446744073708946815 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073708946815 18446744073708946815 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073708946816 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 1 true 0 18446744073708946816 2000000 3000000 = .ok 0 3000000 := by decide -- sol binary
example : run 1 true 18446744073708946816 18446744073708946816 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073708946814 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 1 true 604799 0 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 1 true 0 0 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 true 0 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 true 18446744073709551615 0 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 true 0 1 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 true 1 0 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 true 1800000000 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 true 1799999999 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 true 1800000001 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 true 1800604799 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 true 1800604800 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 true 1800604801 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 true 18446744073709551614 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 true 18446744073708946815 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 true 0 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 true 18446744073708946816 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 true 18446744073709551615 18446744073708946814 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 1 true 604799 0 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 false 0 0 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 0 18446744073709551615 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 18446744073709551615 0 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 18446744073709551615 18446744073709551615 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 0 1 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 1 0 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 1800000000 1800000000 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 1799999999 1800000000 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 1800000001 1800000000 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 1800604799 1800000000 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 1800604800 1800000000 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 1800604801 1800000000 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 18446744073709551615 18446744073708946815 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 18446744073709551614 18446744073708946815 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 18446744073708946815 18446744073708946815 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 18446744073709551615 18446744073708946816 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 0 18446744073708946816 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 18446744073708946816 18446744073708946816 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 18446744073709551615 18446744073708946814 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 604799 0 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 0 0 0 1 = .ok 0 1 := by decide -- sol binary
example : run 2 false 0 18446744073709551615 0 1 = .err 8589934592 := by decide -- sol binary
example : run 2 false 18446744073709551615 0 0 1 = .ok 0 1 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073709551615 0 1 = .ok 0 1 := by decide -- sol binary
example : run 2 false 0 1 0 1 = .err 8589934592 := by decide -- sol binary
example : run 2 false 1 0 0 1 = .ok 0 1 := by decide -- sol binary
example : run 2 false 1800000000 1800000000 0 1 = .ok 0 1 := by decide -- sol binary
example : run 2 false 1799999999 1800000000 0 1 = .err 8589934592 := by decide -- sol binary
example : run 2 false 1800000001 1800000000 0 1 = .ok 0 1 := by decide -- sol binary
example : run 2 false 1800604799 1800000000 0 1 = .ok 0 1 := by decide -- sol binary
example : run 2 false 1800604800 1800000000 0 1 = .ok 0 1 := by decide -- sol binary
example : run 2 false 1800604801 1800000000 0 1 = .ok 0 1 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073708946815 0 1 = .ok 0 1 := by decide -- sol binary
example : run 2 false 18446744073709551614 18446744073708946815 0 1 = .ok 0 1 := by decide -- sol binary
example : run 2 false 18446744073708946815 18446744073708946815 0 1 = .ok 0 1 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073708946816 0 1 = .ok 0 1 := by decide -- sol binary
example : run 2 false 0 18446744073708946816 0 1 = .err 8589934592 := by decide -- sol binary
example : run 2 false 18446744073708946816 18446744073708946816 0 1 = .ok 0 1 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073708946814 0 1 = .ok 0 1 := by decide -- sol binary
example : run 2 false 604799 0 0 1 = .ok 0 1 := by decide -- sol binary
example : run 2 false 0 0 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 0 18446744073709551615 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 18446744073709551615 0 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 18446744073709551615 18446744073709551615 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 0 1 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 1 0 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 1800000000 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 1799999999 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 1800000001 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 1800604799 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 1800604800 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 1800604801 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 18446744073709551615 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 18446744073709551614 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 18446744073708946815 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 18446744073709551615 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 0 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 18446744073708946816 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 18446744073709551615 18446744073708946814 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 604799 0 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 0 0 1 1 = .ok 1 0 := by decide -- sol binary
example : run 2 false 0 18446744073709551615 1 1 = .err 8589934592 := by decide -- sol binary
example : run 2 false 18446744073709551615 0 1 1 = .ok 1 0 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073709551615 1 1 = .ok 1 0 := by decide -- sol binary
example : run 2 false 0 1 1 1 = .err 8589934592 := by decide -- sol binary
example : run 2 false 1 0 1 1 = .ok 1 0 := by decide -- sol binary
example : run 2 false 1800000000 1800000000 1 1 = .ok 1 0 := by decide -- sol binary
example : run 2 false 1799999999 1800000000 1 1 = .err 8589934592 := by decide -- sol binary
example : run 2 false 1800000001 1800000000 1 1 = .ok 1 0 := by decide -- sol binary
example : run 2 false 1800604799 1800000000 1 1 = .ok 1 0 := by decide -- sol binary
example : run 2 false 1800604800 1800000000 1 1 = .ok 1 0 := by decide -- sol binary
example : run 2 false 1800604801 1800000000 1 1 = .ok 1 0 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073708946815 1 1 = .ok 1 0 := by decide -- sol binary
example : run 2 false 18446744073709551614 18446744073708946815 1 1 = .ok 1 0 := by decide -- sol binary
example : run 2 false 18446744073708946815 18446744073708946815 1 1 = .ok 1 0 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073708946816 1 1 = .ok 1 0 := by decide -- sol binary
example : run 2 false 0 18446744073708946816 1 1 = .err 8589934592 := by decide -- sol binary
example : run 2 false 18446744073708946816 18446744073708946816 1 1 = .ok 1 0 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073708946814 1 1 = .ok 1 0 := by decide -- sol binary
example : run 2 false 604799 0 1 1 = .ok 1 0 := by decide -- sol binary
example : run 2 false 0 0 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 2 false 0 18446744073709551615 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 2 false 18446744073709551615 0 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073709551615 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 2 false 0 1 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 2 false 1 0 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 2 false 1800000000 1800000000 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 2 false 1799999999 1800000000 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 2 false 1800000001 1800000000 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 2 false 1800604799 1800000000 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 2 false 1800604800 1800000000 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 2 false 1800604801 1800000000 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073708946815 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 2 false 18446744073709551614 18446744073708946815 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 2 false 18446744073708946815 18446744073708946815 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073708946816 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 2 false 0 18446744073708946816 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 2 false 18446744073708946816 18446744073708946816 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073708946814 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 2 false 604799 0 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 2 false 0 0 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- sol binary
example : run 2 false 0 18446744073709551615 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 2 false 18446744073709551615 0 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- sol binary
example : run 2 false 0 1 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 2 false 1 0 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- sol binary
example : run 2 false 1800000000 1800000000 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- sol binary
example : run 2 false 1799999999 1800000000 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 2 false 1800000001 1800000000 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- sol binary
example : run 2 false 1800604799 1800000000 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- sol binary
example : run 2 false 1800604800 1800000000 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- sol binary
example : run 2 false 1800604801 1800000000 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- sol binary
example : run 2 false 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- sol binary
example : run 2 false 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- sol binary
example : run 2 false 0 18446744073708946816 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 2 false 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- sol binary
example : run 2 false 604799 0 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- sol binary
example : run 2 false 0 0 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- sol binary
example : run 2 false 0 18446744073709551615 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 2 false 18446744073709551615 0 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073709551615 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- sol binary
example : run 2 false 0 1 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 2 false 1 0 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- sol binary
example : run 2 false 1800000000 1800000000 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- sol binary
example : run 2 false 1799999999 1800000000 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 2 false 1800000001 1800000000 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- sol binary
example : run 2 false 1800604799 1800000000 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- sol binary
example : run 2 false 1800604800 1800000000 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- sol binary
example : run 2 false 1800604801 1800000000 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073708946815 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- sol binary
example : run 2 false 18446744073709551614 18446744073708946815 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- sol binary
example : run 2 false 18446744073708946815 18446744073708946815 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073708946816 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- sol binary
example : run 2 false 0 18446744073708946816 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 2 false 18446744073708946816 18446744073708946816 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073708946814 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- sol binary
example : run 2 false 604799 0 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- sol binary
example : run 2 false 0 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 false 0 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 false 18446744073709551615 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 false 0 1 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 false 1 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 false 1800000000 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 false 1799999999 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 false 1800000001 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 false 1800604799 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 false 1800604800 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 false 1800604801 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 false 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 false 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 false 0 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 false 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 false 604799 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 false 0 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 0 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 18446744073709551615 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 18446744073709551615 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 0 1 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 1 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 1800000000 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 1799999999 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 1800000001 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 1800604799 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 1800604800 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 1800604801 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 18446744073709551615 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 18446744073709551614 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 18446744073708946815 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 18446744073709551615 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 0 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 18446744073708946816 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 18446744073709551615 18446744073708946814 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 604799 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 false 0 0 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- sol binary
example : run 2 false 0 18446744073709551615 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 2 false 18446744073709551615 0 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073709551615 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- sol binary
example : run 2 false 0 1 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 2 false 1 0 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- sol binary
example : run 2 false 1800000000 1800000000 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- sol binary
example : run 2 false 1799999999 1800000000 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 2 false 1800000001 1800000000 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- sol binary
example : run 2 false 1800604799 1800000000 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- sol binary
example : run 2 false 1800604800 1800000000 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- sol binary
example : run 2 false 1800604801 1800000000 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073708946815 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- sol binary
example : run 2 false 18446744073709551614 18446744073708946815 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- sol binary
example : run 2 false 18446744073708946815 18446744073708946815 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073708946816 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- sol binary
example : run 2 false 0 18446744073708946816 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 2 false 18446744073708946816 18446744073708946816 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073708946814 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- sol binary
example : run 2 false 604799 0 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- sol binary
example : run 2 false 0 0 5000000 5000000 = .ok 5000000 0 := by decide -- sol binary
example : run 2 false 0 18446744073709551615 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 2 false 18446744073709551615 0 5000000 5000000 = .ok 5000000 0 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073709551615 5000000 5000000 = .ok 5000000 0 := by decide -- sol binary
example : run 2 false 0 1 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 2 false 1 0 5000000 5000000 = .ok 5000000 0 := by decide -- sol binary
example : run 2 false 1800000000 1800000000 5000000 5000000 = .ok 5000000 0 := by decide -- sol binary
example : run 2 false 1799999999 1800000000 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 2 false 1800000001 1800000000 5000000 5000000 = .ok 5000000 0 := by decide -- sol binary
example : run 2 false 1800604799 1800000000 5000000 5000000 = .ok 5000000 0 := by decide -- sol binary
example : run 2 false 1800604800 1800000000 5000000 5000000 = .ok 5000000 0 := by decide -- sol binary
example : run 2 false 1800604801 1800000000 5000000 5000000 = .ok 5000000 0 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073708946815 5000000 5000000 = .ok 5000000 0 := by decide -- sol binary
example : run 2 false 18446744073709551614 18446744073708946815 5000000 5000000 = .ok 5000000 0 := by decide -- sol binary
example : run 2 false 18446744073708946815 18446744073708946815 5000000 5000000 = .ok 5000000 0 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073708946816 5000000 5000000 = .ok 5000000 0 := by decide -- sol binary
example : run 2 false 0 18446744073708946816 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 2 false 18446744073708946816 18446744073708946816 5000000 5000000 = .ok 5000000 0 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073708946814 5000000 5000000 = .ok 5000000 0 := by decide -- sol binary
example : run 2 false 604799 0 5000000 5000000 = .ok 5000000 0 := by decide -- sol binary
example : run 2 false 0 0 2000000 3000000 = .ok 2000000 1000000 := by decide -- sol binary
example : run 2 false 0 18446744073709551615 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 2 false 18446744073709551615 0 2000000 3000000 = .ok 2000000 1000000 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073709551615 2000000 3000000 = .ok 2000000 1000000 := by decide -- sol binary
example : run 2 false 0 1 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 2 false 1 0 2000000 3000000 = .ok 2000000 1000000 := by decide -- sol binary
example : run 2 false 1800000000 1800000000 2000000 3000000 = .ok 2000000 1000000 := by decide -- sol binary
example : run 2 false 1799999999 1800000000 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 2 false 1800000001 1800000000 2000000 3000000 = .ok 2000000 1000000 := by decide -- sol binary
example : run 2 false 1800604799 1800000000 2000000 3000000 = .ok 2000000 1000000 := by decide -- sol binary
example : run 2 false 1800604800 1800000000 2000000 3000000 = .ok 2000000 1000000 := by decide -- sol binary
example : run 2 false 1800604801 1800000000 2000000 3000000 = .ok 2000000 1000000 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073708946815 2000000 3000000 = .ok 2000000 1000000 := by decide -- sol binary
example : run 2 false 18446744073709551614 18446744073708946815 2000000 3000000 = .ok 2000000 1000000 := by decide -- sol binary
example : run 2 false 18446744073708946815 18446744073708946815 2000000 3000000 = .ok 2000000 1000000 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073708946816 2000000 3000000 = .ok 2000000 1000000 := by decide -- sol binary
example : run 2 false 0 18446744073708946816 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 2 false 18446744073708946816 18446744073708946816 2000000 3000000 = .ok 2000000 1000000 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073708946814 2000000 3000000 = .ok 2000000 1000000 := by decide -- sol binary
example : run 2 false 604799 0 2000000 3000000 = .ok 2000000 1000000 := by decide -- sol binary
example : run 2 false 0 0 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 false 0 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 false 18446744073709551615 0 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 false 0 1 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 false 1 0 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 false 1800000000 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 false 1799999999 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 false 1800000001 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 false 1800604799 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 false 1800604800 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 false 1800604801 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 false 18446744073709551614 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 false 18446744073708946815 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 false 0 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 false 18446744073708946816 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 false 18446744073709551615 18446744073708946814 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 false 604799 0 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 true 0 0 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 0 18446744073709551615 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 18446744073709551615 0 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 18446744073709551615 18446744073709551615 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 0 1 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 1 0 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 1800000000 1800000000 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 1799999999 1800000000 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 1800000001 1800000000 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 1800604799 1800000000 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 1800604800 1800000000 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 1800604801 1800000000 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 18446744073709551615 18446744073708946815 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 18446744073709551614 18446744073708946815 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 18446744073708946815 18446744073708946815 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 18446744073709551615 18446744073708946816 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 0 18446744073708946816 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 18446744073708946816 18446744073708946816 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 18446744073709551615 18446744073708946814 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 604799 0 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 0 0 0 1 = .ok 0 1 := by decide -- sol binary
example : run 2 true 0 18446744073709551615 0 1 = .err 8589934592 := by decide -- sol binary
example : run 2 true 18446744073709551615 0 0 1 = .ok 0 1 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073709551615 0 1 = .ok 0 1 := by decide -- sol binary
example : run 2 true 0 1 0 1 = .err 8589934592 := by decide -- sol binary
example : run 2 true 1 0 0 1 = .ok 0 1 := by decide -- sol binary
example : run 2 true 1800000000 1800000000 0 1 = .ok 0 1 := by decide -- sol binary
example : run 2 true 1799999999 1800000000 0 1 = .err 8589934592 := by decide -- sol binary
example : run 2 true 1800000001 1800000000 0 1 = .ok 0 1 := by decide -- sol binary
example : run 2 true 1800604799 1800000000 0 1 = .ok 0 1 := by decide -- sol binary
example : run 2 true 1800604800 1800000000 0 1 = .ok 0 1 := by decide -- sol binary
example : run 2 true 1800604801 1800000000 0 1 = .ok 0 1 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073708946815 0 1 = .ok 0 1 := by decide -- sol binary
example : run 2 true 18446744073709551614 18446744073708946815 0 1 = .ok 0 1 := by decide -- sol binary
example : run 2 true 18446744073708946815 18446744073708946815 0 1 = .ok 0 1 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073708946816 0 1 = .ok 0 1 := by decide -- sol binary
example : run 2 true 0 18446744073708946816 0 1 = .err 8589934592 := by decide -- sol binary
example : run 2 true 18446744073708946816 18446744073708946816 0 1 = .ok 0 1 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073708946814 0 1 = .ok 0 1 := by decide -- sol binary
example : run 2 true 604799 0 0 1 = .ok 0 1 := by decide -- sol binary
example : run 2 true 0 0 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 0 18446744073709551615 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 18446744073709551615 0 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 18446744073709551615 18446744073709551615 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 0 1 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 1 0 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 1800000000 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 1799999999 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 1800000001 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 1800604799 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 1800604800 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 1800604801 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 18446744073709551615 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 18446744073709551614 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 18446744073708946815 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 18446744073709551615 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 0 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 18446744073708946816 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 18446744073709551615 18446744073708946814 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 604799 0 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 0 0 1 1 = .ok 1 0 := by decide -- sol binary
example : run 2 true 0 18446744073709551615 1 1 = .err 8589934592 := by decide -- sol binary
example : run 2 true 18446744073709551615 0 1 1 = .ok 1 0 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073709551615 1 1 = .ok 1 0 := by decide -- sol binary
example : run 2 true 0 1 1 1 = .err 8589934592 := by decide -- sol binary
example : run 2 true 1 0 1 1 = .ok 1 0 := by decide -- sol binary
example : run 2 true 1800000000 1800000000 1 1 = .ok 1 0 := by decide -- sol binary
example : run 2 true 1799999999 1800000000 1 1 = .err 8589934592 := by decide -- sol binary
example : run 2 true 1800000001 1800000000 1 1 = .ok 1 0 := by decide -- sol binary
example : run 2 true 1800604799 1800000000 1 1 = .ok 1 0 := by decide -- sol binary
example : run 2 true 1800604800 1800000000 1 1 = .ok 1 0 := by decide -- sol binary
example : run 2 true 1800604801 1800000000 1 1 = .ok 1 0 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073708946815 1 1 = .ok 1 0 := by decide -- sol binary
example : run 2 true 18446744073709551614 18446744073708946815 1 1 = .ok 1 0 := by decide -- sol binary
example : run 2 true 18446744073708946815 18446744073708946815 1 1 = .ok 1 0 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073708946816 1 1 = .ok 1 0 := by decide -- sol binary
example : run 2 true 0 18446744073708946816 1 1 = .err 8589934592 := by decide -- sol binary
example : run 2 true 18446744073708946816 18446744073708946816 1 1 = .ok 1 0 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073708946814 1 1 = .ok 1 0 := by decide -- sol binary
example : run 2 true 604799 0 1 1 = .ok 1 0 := by decide -- sol binary
example : run 2 true 0 0 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 2 true 0 18446744073709551615 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 2 true 18446744073709551615 0 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073709551615 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 2 true 0 1 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 2 true 1 0 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 2 true 1800000000 1800000000 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 2 true 1799999999 1800000000 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 2 true 1800000001 1800000000 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 2 true 1800604799 1800000000 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 2 true 1800604800 1800000000 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 2 true 1800604801 1800000000 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073708946815 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 2 true 18446744073709551614 18446744073708946815 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 2 true 18446744073708946815 18446744073708946815 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073708946816 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 2 true 0 18446744073708946816 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 2 true 18446744073708946816 18446744073708946816 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073708946814 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 2 true 604799 0 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 2 true 0 0 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- sol binary
example : run 2 true 0 18446744073709551615 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 2 true 18446744073709551615 0 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- sol binary
example : run 2 true 0 1 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 2 true 1 0 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- sol binary
example : run 2 true 1800000000 1800000000 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- sol binary
example : run 2 true 1799999999 1800000000 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 2 true 1800000001 1800000000 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- sol binary
example : run 2 true 1800604799 1800000000 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- sol binary
example : run 2 true 1800604800 1800000000 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- sol binary
example : run 2 true 1800604801 1800000000 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- sol binary
example : run 2 true 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- sol binary
example : run 2 true 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- sol binary
example : run 2 true 0 18446744073708946816 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 2 true 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- sol binary
example : run 2 true 604799 0 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- sol binary
example : run 2 true 0 0 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- sol binary
example : run 2 true 0 18446744073709551615 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 2 true 18446744073709551615 0 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073709551615 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- sol binary
example : run 2 true 0 1 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 2 true 1 0 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- sol binary
example : run 2 true 1800000000 1800000000 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- sol binary
example : run 2 true 1799999999 1800000000 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 2 true 1800000001 1800000000 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- sol binary
example : run 2 true 1800604799 1800000000 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- sol binary
example : run 2 true 1800604800 1800000000 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- sol binary
example : run 2 true 1800604801 1800000000 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073708946815 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- sol binary
example : run 2 true 18446744073709551614 18446744073708946815 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- sol binary
example : run 2 true 18446744073708946815 18446744073708946815 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073708946816 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- sol binary
example : run 2 true 0 18446744073708946816 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 2 true 18446744073708946816 18446744073708946816 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073708946814 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- sol binary
example : run 2 true 604799 0 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- sol binary
example : run 2 true 0 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 true 0 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 true 18446744073709551615 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 true 0 1 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 true 1 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 true 1800000000 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 true 1799999999 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 true 1800000001 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 true 1800604799 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 true 1800604800 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 true 1800604801 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 true 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 true 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 true 0 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 true 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 true 604799 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 2 true 0 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 0 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 18446744073709551615 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 18446744073709551615 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 0 1 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 1 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 1800000000 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 1799999999 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 1800000001 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 1800604799 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 1800604800 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 1800604801 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 18446744073709551615 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 18446744073709551614 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 18446744073708946815 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 18446744073709551615 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 0 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 18446744073708946816 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 18446744073709551615 18446744073708946814 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 604799 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 2 true 0 0 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- sol binary
example : run 2 true 0 18446744073709551615 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 2 true 18446744073709551615 0 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073709551615 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- sol binary
example : run 2 true 0 1 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 2 true 1 0 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- sol binary
example : run 2 true 1800000000 1800000000 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- sol binary
example : run 2 true 1799999999 1800000000 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 2 true 1800000001 1800000000 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- sol binary
example : run 2 true 1800604799 1800000000 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- sol binary
example : run 2 true 1800604800 1800000000 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- sol binary
example : run 2 true 1800604801 1800000000 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073708946815 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- sol binary
example : run 2 true 18446744073709551614 18446744073708946815 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- sol binary
example : run 2 true 18446744073708946815 18446744073708946815 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073708946816 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- sol binary
example : run 2 true 0 18446744073708946816 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 2 true 18446744073708946816 18446744073708946816 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073708946814 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- sol binary
example : run 2 true 604799 0 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- sol binary
example : run 2 true 0 0 5000000 5000000 = .ok 5000000 0 := by decide -- sol binary
example : run 2 true 0 18446744073709551615 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 2 true 18446744073709551615 0 5000000 5000000 = .ok 5000000 0 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073709551615 5000000 5000000 = .ok 5000000 0 := by decide -- sol binary
example : run 2 true 0 1 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 2 true 1 0 5000000 5000000 = .ok 5000000 0 := by decide -- sol binary
example : run 2 true 1800000000 1800000000 5000000 5000000 = .ok 5000000 0 := by decide -- sol binary
example : run 2 true 1799999999 1800000000 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 2 true 1800000001 1800000000 5000000 5000000 = .ok 5000000 0 := by decide -- sol binary
example : run 2 true 1800604799 1800000000 5000000 5000000 = .ok 5000000 0 := by decide -- sol binary
example : run 2 true 1800604800 1800000000 5000000 5000000 = .ok 5000000 0 := by decide -- sol binary
example : run 2 true 1800604801 1800000000 5000000 5000000 = .ok 5000000 0 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073708946815 5000000 5000000 = .ok 5000000 0 := by decide -- sol binary
example : run 2 true 18446744073709551614 18446744073708946815 5000000 5000000 = .ok 5000000 0 := by decide -- sol binary
example : run 2 true 18446744073708946815 18446744073708946815 5000000 5000000 = .ok 5000000 0 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073708946816 5000000 5000000 = .ok 5000000 0 := by decide -- sol binary
example : run 2 true 0 18446744073708946816 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 2 true 18446744073708946816 18446744073708946816 5000000 5000000 = .ok 5000000 0 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073708946814 5000000 5000000 = .ok 5000000 0 := by decide -- sol binary
example : run 2 true 604799 0 5000000 5000000 = .ok 5000000 0 := by decide -- sol binary
example : run 2 true 0 0 2000000 3000000 = .ok 2000000 1000000 := by decide -- sol binary
example : run 2 true 0 18446744073709551615 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 2 true 18446744073709551615 0 2000000 3000000 = .ok 2000000 1000000 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073709551615 2000000 3000000 = .ok 2000000 1000000 := by decide -- sol binary
example : run 2 true 0 1 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 2 true 1 0 2000000 3000000 = .ok 2000000 1000000 := by decide -- sol binary
example : run 2 true 1800000000 1800000000 2000000 3000000 = .ok 2000000 1000000 := by decide -- sol binary
example : run 2 true 1799999999 1800000000 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 2 true 1800000001 1800000000 2000000 3000000 = .ok 2000000 1000000 := by decide -- sol binary
example : run 2 true 1800604799 1800000000 2000000 3000000 = .ok 2000000 1000000 := by decide -- sol binary
example : run 2 true 1800604800 1800000000 2000000 3000000 = .ok 2000000 1000000 := by decide -- sol binary
example : run 2 true 1800604801 1800000000 2000000 3000000 = .ok 2000000 1000000 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073708946815 2000000 3000000 = .ok 2000000 1000000 := by decide -- sol binary
example : run 2 true 18446744073709551614 18446744073708946815 2000000 3000000 = .ok 2000000 1000000 := by decide -- sol binary
example : run 2 true 18446744073708946815 18446744073708946815 2000000 3000000 = .ok 2000000 1000000 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073708946816 2000000 3000000 = .ok 2000000 1000000 := by decide -- sol binary
example : run 2 true 0 18446744073708946816 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 2 true 18446744073708946816 18446744073708946816 2000000 3000000 = .ok 2000000 1000000 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073708946814 2000000 3000000 = .ok 2000000 1000000 := by decide -- sol binary
example : run 2 true 604799 0 2000000 3000000 = .ok 2000000 1000000 := by decide -- sol binary
example : run 2 true 0 0 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 true 0 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 true 18446744073709551615 0 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 true 0 1 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 true 1 0 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 true 1800000000 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 true 1799999999 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 true 1800000001 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 true 1800604799 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 true 1800604800 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 true 1800604801 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 true 18446744073709551614 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 true 18446744073708946815 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 true 0 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 true 18446744073708946816 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 true 18446744073709551615 18446744073708946814 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 2 true 604799 0 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 false 0 0 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 0 18446744073709551615 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 18446744073709551615 0 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 18446744073709551615 18446744073709551615 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 0 1 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 1 0 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 1800000000 1800000000 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 1799999999 1800000000 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 1800000001 1800000000 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 1800604799 1800000000 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 1800604800 1800000000 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 1800604801 1800000000 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 18446744073709551615 18446744073708946815 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 18446744073709551614 18446744073708946815 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 18446744073708946815 18446744073708946815 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 18446744073709551615 18446744073708946816 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 0 18446744073708946816 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 18446744073708946816 18446744073708946816 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 18446744073709551615 18446744073708946814 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 604799 0 0 0 = .err 34359738368 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 0 0 0 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 0 18446744073709551615 0 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 0 0 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073709551615 0 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 0 1 0 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1 0 0 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800000000 1800000000 0 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1799999999 1800000000 0 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800000001 1800000000 0 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800604799 1800000000 0 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800604800 1800000000 0 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800604801 1800000000 0 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073708946815 0 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551614 18446744073708946815 0 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073708946815 18446744073708946815 0 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073708946816 0 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 0 18446744073708946816 0 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073708946816 18446744073708946816 0 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073708946814 0 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 604799 0 0 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 0 0 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 0 18446744073709551615 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 18446744073709551615 0 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 18446744073709551615 18446744073709551615 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 0 1 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 1 0 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 1800000000 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 1799999999 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 1800000001 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 1800604799 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 1800604800 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 1800604801 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 18446744073709551615 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 18446744073709551614 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 18446744073708946815 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 18446744073709551615 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 0 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 18446744073708946816 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 18446744073709551615 18446744073708946814 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 604799 0 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 0 0 1 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 0 18446744073709551615 1 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 0 1 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073709551615 1 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 0 1 1 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1 0 1 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800000000 1800000000 1 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1799999999 1800000000 1 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800000001 1800000000 1 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800604799 1800000000 1 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800604800 1800000000 1 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800604801 1800000000 1 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073708946815 1 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551614 18446744073708946815 1 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073708946815 18446744073708946815 1 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073708946816 1 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 0 18446744073708946816 1 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073708946816 18446744073708946816 1 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073708946814 1 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 604799 0 1 1 = .err 34359738368 := by decide -- sol binary
example : run 3 false 0 0 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 0 18446744073709551615 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 0 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073709551615 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 0 1 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1 0 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800000000 1800000000 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1799999999 1800000000 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800000001 1800000000 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800604799 1800000000 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800604800 1800000000 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800604801 1800000000 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073708946815 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551614 18446744073708946815 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073708946815 18446744073708946815 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073708946816 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 0 18446744073708946816 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073708946816 18446744073708946816 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073708946814 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 604799 0 0 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 0 0 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 0 18446744073709551615 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 0 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 0 1 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1 0 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800000000 1800000000 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1799999999 1800000000 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800000001 1800000000 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800604799 1800000000 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800604800 1800000000 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800604801 1800000000 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 0 18446744073708946816 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 604799 0 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 0 0 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 0 18446744073709551615 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 0 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073709551615 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 0 1 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1 0 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800000000 1800000000 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1799999999 1800000000 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800000001 1800000000 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800604799 1800000000 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800604800 1800000000 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800604801 1800000000 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073708946815 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551614 18446744073708946815 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073708946815 18446744073708946815 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073708946816 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 0 18446744073708946816 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073708946816 18446744073708946816 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073708946814 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 604799 0 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 0 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 false 0 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 false 18446744073709551615 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 false 0 1 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 false 1 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 false 1800000000 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 false 1799999999 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 false 1800000001 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 false 1800604799 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 false 1800604800 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 false 1800604801 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 false 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 false 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 false 0 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 false 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 false 604799 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 false 0 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 0 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 18446744073709551615 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 18446744073709551615 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 0 1 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 1 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 1800000000 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 1799999999 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 1800000001 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 1800604799 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 1800604800 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 1800604801 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 18446744073709551615 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 18446744073709551614 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 18446744073708946815 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 18446744073709551615 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 0 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 18446744073708946816 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 18446744073709551615 18446744073708946814 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 604799 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 false 0 0 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 0 18446744073709551615 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 0 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073709551615 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 0 1 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1 0 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800000000 1800000000 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1799999999 1800000000 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800000001 1800000000 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800604799 1800000000 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800604800 1800000000 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800604801 1800000000 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073708946815 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551614 18446744073708946815 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073708946815 18446744073708946815 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073708946816 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 0 18446744073708946816 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073708946816 18446744073708946816 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073708946814 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 604799 0 1 18446744073709551615 = .err 34359738368 := by decide -- sol binary
example : run 3 false 0 0 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 0 18446744073709551615 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 0 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073709551615 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 0 1 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1 0 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800000000 1800000000 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1799999999 1800000000 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800000001 1800000000 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800604799 1800000000 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800604800 1800000000 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800604801 1800000000 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073708946815 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551614 18446744073708946815 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073708946815 18446744073708946815 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073708946816 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 0 18446744073708946816 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073708946816 18446744073708946816 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073708946814 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 604799 0 5000000 5000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 0 0 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 0 18446744073709551615 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 0 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073709551615 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 0 1 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1 0 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800000000 1800000000 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1799999999 1800000000 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800000001 1800000000 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800604799 1800000000 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800604800 1800000000 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 1800604801 1800000000 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073708946815 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551614 18446744073708946815 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073708946815 18446744073708946815 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073708946816 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 0 18446744073708946816 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073708946816 18446744073708946816 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073708946814 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 604799 0 2000000 3000000 = .err 34359738368 := by decide -- sol binary
example : run 3 false 0 0 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 false 0 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 false 18446744073709551615 0 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 false 0 1 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 false 1 0 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 false 1800000000 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 false 1799999999 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 false 1800000001 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 false 1800604799 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 false 1800604800 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 false 1800604801 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 false 18446744073709551614 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 false 18446744073708946815 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 false 0 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 false 18446744073708946816 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 false 18446744073709551615 18446744073708946814 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 false 604799 0 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 true 0 0 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 0 18446744073709551615 0 0 = .err 103079215104 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 18446744073709551615 0 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 18446744073709551615 18446744073709551615 0 0 = .err 103079215104 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 0 1 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 1 0 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 1800000000 1800000000 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 1799999999 1800000000 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 1800000001 1800000000 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 1800604799 1800000000 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 1800604800 1800000000 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 1800604801 1800000000 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 18446744073709551615 18446744073708946815 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 18446744073709551614 18446744073708946815 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 18446744073708946815 18446744073708946815 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 18446744073709551615 18446744073708946816 0 0 = .err 103079215104 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 0 18446744073708946816 0 0 = .err 103079215104 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 18446744073708946816 18446744073708946816 0 0 = .err 103079215104 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 18446744073709551615 18446744073708946814 0 0 = .ok 0 0 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 604799 0 0 0 = .err 8589934592 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 0 0 0 1 = .err 8589934592 := by decide -- sol binary
example : run 3 true 0 18446744073709551615 0 1 = .err 103079215104 := by decide -- sol binary
example : run 3 true 18446744073709551615 0 0 1 = .ok 0 1 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073709551615 0 1 = .err 103079215104 := by decide -- sol binary
example : run 3 true 0 1 0 1 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1 0 0 1 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1800000000 1800000000 0 1 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1799999999 1800000000 0 1 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1800000001 1800000000 0 1 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1800604799 1800000000 0 1 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1800604800 1800000000 0 1 = .ok 0 1 := by decide -- sol binary
example : run 3 true 1800604801 1800000000 0 1 = .ok 0 1 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073708946815 0 1 = .ok 0 1 := by decide -- sol binary
example : run 3 true 18446744073709551614 18446744073708946815 0 1 = .err 8589934592 := by decide -- sol binary
example : run 3 true 18446744073708946815 18446744073708946815 0 1 = .err 8589934592 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073708946816 0 1 = .err 103079215104 := by decide -- sol binary
example : run 3 true 0 18446744073708946816 0 1 = .err 103079215104 := by decide -- sol binary
example : run 3 true 18446744073708946816 18446744073708946816 0 1 = .err 103079215104 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073708946814 0 1 = .ok 0 1 := by decide -- sol binary
example : run 3 true 604799 0 0 1 = .err 8589934592 := by decide -- sol binary
example : run 3 true 0 0 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 0 18446744073709551615 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 18446744073709551615 0 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 18446744073709551615 18446744073709551615 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 0 1 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 1 0 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 1800000000 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 1799999999 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 1800000001 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 1800604799 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 1800604800 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 1800604801 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 18446744073709551615 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 18446744073709551614 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 18446744073708946815 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 18446744073709551615 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 0 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 18446744073708946816 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 18446744073709551615 18446744073708946814 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 604799 0 1 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 0 0 1 1 = .err 8589934592 := by decide -- sol binary
example : run 3 true 0 18446744073709551615 1 1 = .err 103079215104 := by decide -- sol binary
example : run 3 true 18446744073709551615 0 1 1 = .ok 0 1 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073709551615 1 1 = .err 103079215104 := by decide -- sol binary
example : run 3 true 0 1 1 1 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1 0 1 1 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1800000000 1800000000 1 1 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1799999999 1800000000 1 1 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1800000001 1800000000 1 1 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1800604799 1800000000 1 1 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1800604800 1800000000 1 1 = .ok 0 1 := by decide -- sol binary
example : run 3 true 1800604801 1800000000 1 1 = .ok 0 1 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073708946815 1 1 = .ok 0 1 := by decide -- sol binary
example : run 3 true 18446744073709551614 18446744073708946815 1 1 = .err 8589934592 := by decide -- sol binary
example : run 3 true 18446744073708946815 18446744073708946815 1 1 = .err 8589934592 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073708946816 1 1 = .err 103079215104 := by decide -- sol binary
example : run 3 true 0 18446744073708946816 1 1 = .err 103079215104 := by decide -- sol binary
example : run 3 true 18446744073708946816 18446744073708946816 1 1 = .err 103079215104 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073708946814 1 1 = .ok 0 1 := by decide -- sol binary
example : run 3 true 604799 0 1 1 = .err 8589934592 := by decide -- sol binary
example : run 3 true 0 0 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 0 18446744073709551615 0 18446744073709551615 = .err 103079215104 := by decide -- sol binary
example : run 3 true 18446744073709551615 0 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073709551615 0 18446744073709551615 = .err 103079215104 := by decide -- sol binary
example : run 3 true 0 1 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1 0 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1800000000 1800000000 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1799999999 1800000000 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1800000001 1800000000 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1800604799 1800000000 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1800604800 1800000000 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 3 true 1800604801 1800000000 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073708946815 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 3 true 18446744073709551614 18446744073708946815 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 18446744073708946815 18446744073708946815 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073708946816 0 18446744073709551615 = .err 103079215104 := by decide -- sol binary
example : run 3 true 0 18446744073708946816 0 18446744073709551615 = .err 103079215104 := by decide -- sol binary
example : run 3 true 18446744073708946816 18446744073708946816 0 18446744073709551615 = .err 103079215104 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073708946814 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 3 true 604799 0 0 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 0 0 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 0 18446744073709551615 18446744073709551615 18446744073709551615 = .err 103079215104 := by decide -- sol binary
example : run 3 true 18446744073709551615 0 18446744073709551615 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 = .err 103079215104 := by decide -- sol binary
example : run 3 true 0 1 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1 0 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1800000000 1800000000 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1799999999 1800000000 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1800000001 1800000000 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1800604799 1800000000 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1800604800 1800000000 18446744073709551615 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 3 true 1800604801 1800000000 18446744073709551615 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 3 true 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551615 = .err 103079215104 := by decide -- sol binary
example : run 3 true 0 18446744073708946816 18446744073709551615 18446744073709551615 = .err 103079215104 := by decide -- sol binary
example : run 3 true 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551615 = .err 103079215104 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 3 true 604799 0 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 0 0 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 0 18446744073709551615 18446744073709551614 18446744073709551615 = .err 103079215104 := by decide -- sol binary
example : run 3 true 18446744073709551615 0 18446744073709551614 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073709551615 18446744073709551614 18446744073709551615 = .err 103079215104 := by decide -- sol binary
example : run 3 true 0 1 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1 0 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1800000000 1800000000 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1799999999 1800000000 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1800000001 1800000000 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1800604799 1800000000 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1800604800 1800000000 18446744073709551614 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 3 true 1800604801 1800000000 18446744073709551614 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073708946815 18446744073709551614 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 3 true 18446744073709551614 18446744073708946815 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 18446744073708946815 18446744073708946815 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073708946816 18446744073709551614 18446744073709551615 = .err 103079215104 := by decide -- sol binary
example : run 3 true 0 18446744073708946816 18446744073709551614 18446744073709551615 = .err 103079215104 := by decide -- sol binary
example : run 3 true 18446744073708946816 18446744073708946816 18446744073709551614 18446744073709551615 = .err 103079215104 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073708946814 18446744073709551614 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 3 true 604799 0 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 0 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 true 0 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 true 18446744073709551615 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 true 0 1 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 true 1 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 true 1800000000 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 true 1799999999 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 true 1800000001 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 true 1800604799 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 true 1800604800 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 true 1800604801 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 true 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 true 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 true 0 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 true 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 true 604799 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol binary
example : run 3 true 0 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 0 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 18446744073709551615 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 18446744073709551615 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 0 1 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 1 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 1800000000 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 1799999999 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 1800000001 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 1800604799 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 1800604800 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 1800604801 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 18446744073709551615 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 18446744073709551614 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 18446744073708946815 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 18446744073709551615 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 0 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 18446744073708946816 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 18446744073709551615 18446744073708946814 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 604799 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only (SOL vault with 0 lamports cannot exist)
example : run 3 true 0 0 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 0 18446744073709551615 1 18446744073709551615 = .err 103079215104 := by decide -- sol binary
example : run 3 true 18446744073709551615 0 1 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073709551615 1 18446744073709551615 = .err 103079215104 := by decide -- sol binary
example : run 3 true 0 1 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1 0 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1800000000 1800000000 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1799999999 1800000000 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1800000001 1800000000 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1800604799 1800000000 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1800604800 1800000000 1 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 3 true 1800604801 1800000000 1 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073708946815 1 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 3 true 18446744073709551614 18446744073708946815 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 18446744073708946815 18446744073708946815 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073708946816 1 18446744073709551615 = .err 103079215104 := by decide -- sol binary
example : run 3 true 0 18446744073708946816 1 18446744073709551615 = .err 103079215104 := by decide -- sol binary
example : run 3 true 18446744073708946816 18446744073708946816 1 18446744073709551615 = .err 103079215104 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073708946814 1 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- sol binary
example : run 3 true 604799 0 1 18446744073709551615 = .err 8589934592 := by decide -- sol binary
example : run 3 true 0 0 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 3 true 0 18446744073709551615 5000000 5000000 = .err 103079215104 := by decide -- sol binary
example : run 3 true 18446744073709551615 0 5000000 5000000 = .ok 0 5000000 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073709551615 5000000 5000000 = .err 103079215104 := by decide -- sol binary
example : run 3 true 0 1 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1 0 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1800000000 1800000000 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1799999999 1800000000 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1800000001 1800000000 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1800604799 1800000000 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1800604800 1800000000 5000000 5000000 = .ok 0 5000000 := by decide -- sol binary
example : run 3 true 1800604801 1800000000 5000000 5000000 = .ok 0 5000000 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073708946815 5000000 5000000 = .ok 0 5000000 := by decide -- sol binary
example : run 3 true 18446744073709551614 18446744073708946815 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 3 true 18446744073708946815 18446744073708946815 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073708946816 5000000 5000000 = .err 103079215104 := by decide -- sol binary
example : run 3 true 0 18446744073708946816 5000000 5000000 = .err 103079215104 := by decide -- sol binary
example : run 3 true 18446744073708946816 18446744073708946816 5000000 5000000 = .err 103079215104 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073708946814 5000000 5000000 = .ok 0 5000000 := by decide -- sol binary
example : run 3 true 604799 0 5000000 5000000 = .err 8589934592 := by decide -- sol binary
example : run 3 true 0 0 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 3 true 0 18446744073709551615 2000000 3000000 = .err 103079215104 := by decide -- sol binary
example : run 3 true 18446744073709551615 0 2000000 3000000 = .ok 0 3000000 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073709551615 2000000 3000000 = .err 103079215104 := by decide -- sol binary
example : run 3 true 0 1 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1 0 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1800000000 1800000000 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1799999999 1800000000 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1800000001 1800000000 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1800604799 1800000000 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 3 true 1800604800 1800000000 2000000 3000000 = .ok 0 3000000 := by decide -- sol binary
example : run 3 true 1800604801 1800000000 2000000 3000000 = .ok 0 3000000 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073708946815 2000000 3000000 = .ok 0 3000000 := by decide -- sol binary
example : run 3 true 18446744073709551614 18446744073708946815 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 3 true 18446744073708946815 18446744073708946815 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073708946816 2000000 3000000 = .err 103079215104 := by decide -- sol binary
example : run 3 true 0 18446744073708946816 2000000 3000000 = .err 103079215104 := by decide -- sol binary
example : run 3 true 18446744073708946816 18446744073708946816 2000000 3000000 = .err 103079215104 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073708946814 2000000 3000000 = .ok 0 3000000 := by decide -- sol binary
example : run 3 true 604799 0 2000000 3000000 = .err 8589934592 := by decide -- sol binary
example : run 3 true 0 0 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 true 0 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 true 18446744073709551615 0 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 true 0 1 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 true 1 0 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 true 1800000000 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 true 1799999999 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 true 1800000001 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 true 1800604799 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 true 1800604800 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 true 1800604801 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 true 18446744073709551614 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 true 18446744073708946815 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 true 0 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 true 18446744073708946816 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 true 18446744073709551615 18446744073708946814 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 3 true 604799 0 3000001 3000000 = .err 25769803776 := by decide -- sol binary
example : run 4 false 0 0 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 18446744073709551615 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 0 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073709551615 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 1 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1 0 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800000000 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1799999999 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800000001 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800604799 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800604800 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800604801 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946815 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551614 18446744073708946815 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073708946815 18446744073708946815 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946816 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 18446744073708946816 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073708946816 18446744073708946816 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946814 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 604799 0 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 0 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 18446744073709551615 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 0 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073709551615 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 1 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1 0 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800000000 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1799999999 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800000001 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800604799 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800604800 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800604801 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946815 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551614 18446744073708946815 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073708946815 18446744073708946815 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946816 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 18446744073708946816 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073708946816 18446744073708946816 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946814 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 604799 0 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 0 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 0 18446744073709551615 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 0 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073709551615 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 0 1 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 1 0 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 1800000000 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 1799999999 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 1800000001 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 1800604799 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 1800604800 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 1800604801 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 18446744073709551614 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 18446744073708946815 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 0 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 18446744073708946816 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946814 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 604799 0 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 0 0 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 18446744073709551615 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 0 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073709551615 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 1 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1 0 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800000000 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1799999999 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800000001 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800604799 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800604800 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800604801 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946815 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551614 18446744073708946815 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073708946815 18446744073708946815 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946816 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 18446744073708946816 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073708946816 18446744073708946816 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946814 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 604799 0 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 0 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 18446744073709551615 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 0 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073709551615 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 1 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1 0 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800000000 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1799999999 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800000001 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800604799 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800604800 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800604801 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551614 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073708946815 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073708946816 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946814 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 604799 0 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 18446744073709551615 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 1 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800000000 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1799999999 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800000001 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800604799 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800604800 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800604801 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 604799 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 18446744073709551615 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073709551615 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 1 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800000000 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1799999999 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800000001 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800604799 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800604800 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800604801 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551614 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073708946815 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073708946816 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946814 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 604799 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 0 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 0 1 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 1 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 1800000000 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 1799999999 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 1800000001 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 1800604799 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 1800604800 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 1800604801 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 0 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 604799 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 0 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 0 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 0 1 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 1 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 1800000000 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 1799999999 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 1800000001 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 1800604799 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 1800604800 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 1800604801 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 18446744073709551614 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 18446744073708946815 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 0 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 18446744073708946816 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946814 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 604799 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 0 0 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 18446744073709551615 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 0 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073709551615 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 1 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1 0 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800000000 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1799999999 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800000001 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800604799 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800604800 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800604801 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551614 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073708946815 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073708946816 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946814 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 604799 0 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 0 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 18446744073709551615 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 0 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073709551615 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 1 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1 0 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800000000 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1799999999 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800000001 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800604799 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800604800 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800604801 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551614 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073708946815 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073708946816 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946814 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 604799 0 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 0 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 18446744073709551615 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 0 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073709551615 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 1 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1 0 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800000000 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1799999999 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800000001 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800604799 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800604800 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 1800604801 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551614 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073708946815 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073708946816 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946814 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 604799 0 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 false 0 0 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 0 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 0 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 0 1 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 1 0 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 1800000000 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 1799999999 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 1800000001 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 1800604799 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 1800604800 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 1800604801 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 18446744073709551614 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 18446744073708946815 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 0 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 18446744073708946816 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 18446744073709551615 18446744073708946814 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 false 604799 0 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 0 0 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 18446744073709551615 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 0 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073709551615 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 1 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1 0 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800000000 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1799999999 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800000001 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800604799 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800604800 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800604801 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946815 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551614 18446744073708946815 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073708946815 18446744073708946815 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946816 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 18446744073708946816 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073708946816 18446744073708946816 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946814 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 604799 0 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 0 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 18446744073709551615 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 0 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073709551615 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 1 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1 0 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800000000 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1799999999 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800000001 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800604799 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800604800 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800604801 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946815 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551614 18446744073708946815 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073708946815 18446744073708946815 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946816 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 18446744073708946816 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073708946816 18446744073708946816 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946814 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 604799 0 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 0 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 0 18446744073709551615 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 0 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073709551615 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 0 1 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 1 0 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 1800000000 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 1799999999 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 1800000001 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 1800604799 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 1800604800 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 1800604801 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 18446744073709551614 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 18446744073708946815 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 0 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 18446744073708946816 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946814 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 604799 0 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 0 0 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 18446744073709551615 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 0 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073709551615 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 1 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1 0 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800000000 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1799999999 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800000001 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800604799 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800604800 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800604801 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946815 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551614 18446744073708946815 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073708946815 18446744073708946815 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946816 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 18446744073708946816 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073708946816 18446744073708946816 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946814 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 604799 0 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 0 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 18446744073709551615 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 0 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073709551615 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 1 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1 0 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800000000 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1799999999 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800000001 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800604799 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800604800 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800604801 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551614 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073708946815 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073708946816 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946814 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 604799 0 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 18446744073709551615 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 1 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800000000 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1799999999 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800000001 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800604799 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800604800 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800604801 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 604799 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 18446744073709551615 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073709551615 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 1 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800000000 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1799999999 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800000001 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800604799 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800604800 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800604801 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551614 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073708946815 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073708946816 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946814 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 604799 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 0 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 0 1 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 1 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 1800000000 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 1799999999 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 1800000001 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 1800604799 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 1800604800 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 1800604801 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 0 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 604799 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 0 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 0 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 0 1 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 1 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 1800000000 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 1799999999 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 1800000001 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 1800604799 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 1800604800 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 1800604801 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 18446744073709551614 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 18446744073708946815 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 0 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 18446744073708946816 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946814 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 604799 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 0 0 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 18446744073709551615 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 0 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073709551615 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 1 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1 0 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800000000 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1799999999 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800000001 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800604799 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800604800 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800604801 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551614 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073708946815 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073708946816 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946814 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 604799 0 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 0 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 18446744073709551615 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 0 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073709551615 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 1 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1 0 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800000000 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1799999999 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800000001 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800604799 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800604800 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800604801 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551614 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073708946815 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073708946816 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946814 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 604799 0 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 0 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 18446744073709551615 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 0 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073709551615 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 1 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1 0 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800000000 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1799999999 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800000001 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800604799 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800604800 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 1800604801 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551614 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073708946815 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073708946816 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946814 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 604799 0 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 4 true 0 0 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 0 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 0 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 0 1 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 1 0 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 1800000000 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 1799999999 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 1800000001 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 1800604799 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 1800604800 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 1800604801 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 18446744073709551614 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 18446744073708946815 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 0 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 18446744073708946816 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 18446744073709551615 18446744073708946814 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 4 true 604799 0 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 0 0 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 18446744073709551615 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 0 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073709551615 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 1 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1 0 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800000000 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1799999999 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800000001 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800604799 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800604800 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800604801 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946815 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551614 18446744073708946815 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073708946815 18446744073708946815 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946816 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 18446744073708946816 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073708946816 18446744073708946816 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946814 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 604799 0 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 0 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 18446744073709551615 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 0 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073709551615 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 1 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1 0 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800000000 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1799999999 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800000001 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800604799 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800604800 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800604801 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946815 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551614 18446744073708946815 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073708946815 18446744073708946815 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946816 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 18446744073708946816 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073708946816 18446744073708946816 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946814 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 604799 0 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 0 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 0 18446744073709551615 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 0 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073709551615 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 0 1 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 1 0 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 1800000000 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 1799999999 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 1800000001 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 1800604799 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 1800604800 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 1800604801 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 18446744073709551614 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 18446744073708946815 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 0 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 18446744073708946816 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946814 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 604799 0 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 0 0 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 18446744073709551615 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 0 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073709551615 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 1 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1 0 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800000000 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1799999999 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800000001 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800604799 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800604800 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800604801 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946815 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551614 18446744073708946815 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073708946815 18446744073708946815 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946816 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 18446744073708946816 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073708946816 18446744073708946816 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946814 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 604799 0 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 0 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 18446744073709551615 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 0 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073709551615 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 1 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1 0 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800000000 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1799999999 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800000001 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800604799 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800604800 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800604801 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551614 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073708946815 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073708946816 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946814 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 604799 0 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 18446744073709551615 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 1 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800000000 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1799999999 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800000001 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800604799 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800604800 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800604801 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 604799 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 18446744073709551615 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073709551615 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 1 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800000000 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1799999999 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800000001 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800604799 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800604800 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800604801 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551614 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073708946815 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073708946816 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946814 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 604799 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 0 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 0 1 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 1 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 1800000000 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 1799999999 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 1800000001 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 1800604799 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 1800604800 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 1800604801 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 0 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 604799 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 0 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 0 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 0 1 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 1 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 1800000000 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 1799999999 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 1800000001 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 1800604799 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 1800604800 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 1800604801 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 18446744073709551614 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 18446744073708946815 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 0 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 18446744073708946816 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946814 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 604799 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 0 0 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 18446744073709551615 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 0 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073709551615 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 1 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1 0 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800000000 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1799999999 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800000001 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800604799 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800604800 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800604801 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551614 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073708946815 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073708946816 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946814 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 604799 0 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 0 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 18446744073709551615 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 0 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073709551615 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 1 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1 0 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800000000 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1799999999 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800000001 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800604799 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800604800 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800604801 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551614 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073708946815 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073708946816 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946814 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 604799 0 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 0 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 18446744073709551615 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 0 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073709551615 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 1 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1 0 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800000000 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1799999999 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800000001 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800604799 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800604800 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 1800604801 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551614 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073708946815 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073708946816 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946814 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 604799 0 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 false 0 0 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 0 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 0 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 0 1 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 1 0 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 1800000000 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 1799999999 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 1800000001 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 1800604799 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 1800604800 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 1800604801 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 18446744073709551614 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 18446744073708946815 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 0 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 18446744073708946816 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 18446744073709551615 18446744073708946814 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 false 604799 0 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 0 0 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 18446744073709551615 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 0 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073709551615 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 1 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1 0 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800000000 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1799999999 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800000001 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800604799 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800604800 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800604801 1800000000 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946815 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551614 18446744073708946815 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073708946815 18446744073708946815 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946816 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 18446744073708946816 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073708946816 18446744073708946816 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946814 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 604799 0 0 0 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 0 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 18446744073709551615 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 0 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073709551615 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 1 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1 0 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800000000 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1799999999 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800000001 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800604799 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800604800 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800604801 1800000000 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946815 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551614 18446744073708946815 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073708946815 18446744073708946815 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946816 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 18446744073708946816 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073708946816 18446744073708946816 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946814 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 604799 0 0 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 0 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 0 18446744073709551615 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 0 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073709551615 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 0 1 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 1 0 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 1800000000 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 1799999999 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 1800000001 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 1800604799 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 1800604800 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 1800604801 1800000000 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 18446744073709551614 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 18446744073708946815 18446744073708946815 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 0 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 18446744073708946816 18446744073708946816 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946814 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 604799 0 1 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 0 0 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 18446744073709551615 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 0 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073709551615 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 1 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1 0 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800000000 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1799999999 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800000001 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800604799 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800604800 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800604801 1800000000 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946815 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551614 18446744073708946815 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073708946815 18446744073708946815 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946816 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 18446744073708946816 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073708946816 18446744073708946816 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946814 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 604799 0 1 1 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 0 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 18446744073709551615 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 0 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073709551615 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 1 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1 0 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800000000 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1799999999 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800000001 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800604799 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800604800 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800604801 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551614 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073708946815 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073708946816 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946814 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 604799 0 0 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 18446744073709551615 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 1 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800000000 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1799999999 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800000001 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800604799 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800604800 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800604801 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 604799 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 18446744073709551615 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073709551615 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 1 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800000000 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1799999999 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800000001 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800604799 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800604800 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800604801 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551614 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073708946815 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073708946816 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946814 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 604799 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 0 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 0 1 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 1 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 1800000000 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 1799999999 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 1800000001 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 1800604799 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 1800604800 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 1800604801 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 0 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 604799 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 0 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 0 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 0 1 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 1 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 1800000000 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 1799999999 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 1800000001 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 1800604799 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 1800604800 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 1800604801 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 18446744073709551614 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 18446744073708946815 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 0 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 18446744073708946816 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946814 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 604799 0 18446744073709551615 0 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 0 0 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 18446744073709551615 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 0 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073709551615 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 1 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1 0 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800000000 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1799999999 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800000001 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800604799 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800604800 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800604801 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551614 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073708946815 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073708946816 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946814 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 604799 0 1 18446744073709551615 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 0 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 18446744073709551615 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 0 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073709551615 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 1 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1 0 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800000000 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1799999999 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800000001 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800604799 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800604800 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800604801 1800000000 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551614 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073708946815 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073708946816 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946814 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 604799 0 5000000 5000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 0 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 18446744073709551615 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 0 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073709551615 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 1 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1 0 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800000000 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1799999999 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800000001 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800604799 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800604800 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 1800604801 1800000000 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551614 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073708946815 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073708946816 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946814 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 604799 0 2000000 3000000 = .err 12884901888 := by decide -- sol lean-only
example : run 255 true 0 0 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 0 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 0 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 0 1 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 1 0 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 1800000000 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 1799999999 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 1800000001 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 1800604799 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 1800604800 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 1800604801 1800000000 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 18446744073709551614 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 18446744073708946815 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 0 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 18446744073708946816 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 18446744073709551615 18446744073708946814 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 255 true 604799 0 3000001 3000000 = .err 25769803776 := by decide -- sol lean-only
example : run 0 false 0 0 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 18446744073709551615 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 0 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073709551615 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 1 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1 0 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800000000 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1799999999 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800000001 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800604799 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800604800 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800604801 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946815 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551614 18446744073708946815 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073708946815 18446744073708946815 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946816 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 18446744073708946816 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073708946816 18446744073708946816 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946814 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 604799 0 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 0 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 18446744073709551615 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 0 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073709551615 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 1 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1 0 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800000000 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1799999999 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800000001 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800604799 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800604800 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800604801 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946815 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551614 18446744073708946815 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073708946815 18446744073708946815 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946816 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 18446744073708946816 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073708946816 18446744073708946816 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946814 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 604799 0 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 0 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 0 18446744073709551615 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 18446744073709551615 0 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073709551615 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 0 1 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 1 0 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 1800000000 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 1799999999 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 1800000001 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 1800604799 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 1800604800 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 1800604801 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946815 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 18446744073709551614 18446744073708946815 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 18446744073708946815 18446744073708946815 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946816 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 0 18446744073708946816 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 18446744073708946816 18446744073708946816 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946814 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 604799 0 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 0 0 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 18446744073709551615 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 0 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073709551615 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 1 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1 0 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800000000 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1799999999 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800000001 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800604799 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800604800 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800604801 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946815 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551614 18446744073708946815 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073708946815 18446744073708946815 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946816 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 18446744073708946816 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073708946816 18446744073708946816 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946814 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 604799 0 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 0 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 18446744073709551615 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 0 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073709551615 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 1 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1 0 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800000000 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1799999999 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800000001 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800604799 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800604800 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800604801 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551614 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073708946815 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073708946816 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946814 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 604799 0 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 18446744073709551615 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 1 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800000000 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1799999999 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800000001 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800604799 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800604800 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800604801 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 604799 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 18446744073709551615 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073709551615 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 1 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800000000 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1799999999 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800000001 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800604799 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800604800 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800604801 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551614 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073708946815 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073708946816 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946814 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 604799 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 0 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 18446744073709551615 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 0 1 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 1 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 1800000000 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 1799999999 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 1800000001 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 1800604799 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 1800604800 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 1800604801 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 0 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 604799 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 0 0 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 0 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 18446744073709551615 0 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 0 1 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 1 0 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 1800000000 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 1799999999 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 1800000001 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 1800604799 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 1800604800 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 1800604801 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 18446744073709551614 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 18446744073708946815 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 0 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 18446744073708946816 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946814 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 604799 0 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 0 0 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 18446744073709551615 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 0 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073709551615 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 1 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1 0 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800000000 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1799999999 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800000001 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800604799 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800604800 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800604801 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551614 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073708946815 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073708946816 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946814 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 604799 0 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 0 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 18446744073709551615 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 0 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073709551615 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 1 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1 0 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800000000 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1799999999 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800000001 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800604799 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800604800 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800604801 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551614 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073708946815 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073708946816 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946814 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 604799 0 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 0 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 18446744073709551615 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 0 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073709551615 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 1 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1 0 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800000000 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1799999999 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800000001 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800604799 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800604800 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 1800604801 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551614 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073708946815 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073708946816 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946814 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 604799 0 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 false 0 0 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 0 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 18446744073709551615 0 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 0 1 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 1 0 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 1800000000 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 1799999999 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 1800000001 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 1800604799 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 1800604800 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 1800604801 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 18446744073709551614 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 18446744073708946815 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 0 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 18446744073708946816 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 18446744073709551615 18446744073708946814 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 false 604799 0 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 0 0 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 18446744073709551615 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 0 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073709551615 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 1 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1 0 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800000000 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1799999999 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800000001 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800604799 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800604800 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800604801 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946815 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551614 18446744073708946815 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073708946815 18446744073708946815 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946816 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 18446744073708946816 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073708946816 18446744073708946816 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946814 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 604799 0 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 0 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 18446744073709551615 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 0 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073709551615 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 1 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1 0 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800000000 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1799999999 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800000001 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800604799 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800604800 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800604801 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946815 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551614 18446744073708946815 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073708946815 18446744073708946815 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946816 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 18446744073708946816 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073708946816 18446744073708946816 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946814 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 604799 0 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 0 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 0 18446744073709551615 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 18446744073709551615 0 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073709551615 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 0 1 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 1 0 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 1800000000 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 1799999999 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 1800000001 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 1800604799 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 1800604800 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 1800604801 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946815 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 18446744073709551614 18446744073708946815 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 18446744073708946815 18446744073708946815 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946816 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 0 18446744073708946816 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 18446744073708946816 18446744073708946816 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946814 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 604799 0 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 0 0 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 18446744073709551615 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 0 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073709551615 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 1 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1 0 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800000000 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1799999999 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800000001 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800604799 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800604800 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800604801 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946815 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551614 18446744073708946815 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073708946815 18446744073708946815 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946816 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 18446744073708946816 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073708946816 18446744073708946816 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946814 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 604799 0 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 0 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 18446744073709551615 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 0 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073709551615 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 1 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1 0 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800000000 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1799999999 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800000001 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800604799 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800604800 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800604801 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551614 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073708946815 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073708946816 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946814 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 604799 0 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 18446744073709551615 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 1 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800000000 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1799999999 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800000001 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800604799 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800604800 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800604801 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 604799 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 18446744073709551615 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073709551615 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 1 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800000000 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1799999999 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800000001 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800604799 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800604800 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800604801 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551614 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073708946815 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073708946816 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946814 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 604799 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 0 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 18446744073709551615 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 0 1 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 1 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 1800000000 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 1799999999 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 1800000001 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 1800604799 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 1800604800 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 1800604801 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 0 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 604799 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 0 0 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 0 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 18446744073709551615 0 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 0 1 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 1 0 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 1800000000 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 1799999999 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 1800000001 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 1800604799 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 1800604800 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 1800604801 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 18446744073709551614 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 18446744073708946815 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 0 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 18446744073708946816 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946814 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 604799 0 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 0 0 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 18446744073709551615 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 0 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073709551615 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 1 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1 0 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800000000 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1799999999 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800000001 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800604799 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800604800 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800604801 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551614 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073708946815 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073708946816 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946814 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 604799 0 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 0 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 18446744073709551615 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 0 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073709551615 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 1 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1 0 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800000000 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1799999999 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800000001 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800604799 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800604800 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800604801 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551614 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073708946815 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073708946816 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946814 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 604799 0 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 0 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 18446744073709551615 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 0 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073709551615 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 1 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1 0 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800000000 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1799999999 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800000001 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800604799 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800604800 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 1800604801 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551614 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073708946815 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073708946816 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946814 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 604799 0 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 0 true 0 0 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 0 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 18446744073709551615 0 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 0 1 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 1 0 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 1800000000 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 1799999999 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 1800000001 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 1800604799 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 1800604800 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 1800604801 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 18446744073709551614 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 18446744073708946815 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 0 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 18446744073708946816 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 18446744073709551615 18446744073708946814 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 0 true 604799 0 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 1 false 0 0 0 0 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 18446744073709551615 0 0 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 0 0 0 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073709551615 0 0 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 1 0 0 = .err 34359738368 := by decide -- token binary
example : run 1 false 1 0 0 0 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800000000 1800000000 0 0 = .err 34359738368 := by decide -- token binary
example : run 1 false 1799999999 1800000000 0 0 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800000001 1800000000 0 0 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800604799 1800000000 0 0 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800604800 1800000000 0 0 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800604801 1800000000 0 0 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946815 0 0 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551614 18446744073708946815 0 0 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073708946815 18446744073708946815 0 0 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946816 0 0 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 18446744073708946816 0 0 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073708946816 18446744073708946816 0 0 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946814 0 0 = .err 34359738368 := by decide -- token binary
example : run 1 false 604799 0 0 0 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 0 0 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 18446744073709551615 0 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 0 0 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073709551615 0 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 1 0 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 1 0 0 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800000000 1800000000 0 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 1799999999 1800000000 0 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800000001 1800000000 0 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800604799 1800000000 0 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800604800 1800000000 0 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800604801 1800000000 0 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946815 0 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551614 18446744073708946815 0 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073708946815 18446744073708946815 0 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946816 0 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 18446744073708946816 0 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073708946816 18446744073708946816 0 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946814 0 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 604799 0 0 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 0 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 0 18446744073709551615 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 18446744073709551615 0 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073709551615 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 0 1 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 1 0 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 1800000000 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 1799999999 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 1800000001 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 1800604799 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 1800604800 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 1800604801 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946815 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 18446744073709551614 18446744073708946815 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 18446744073708946815 18446744073708946815 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946816 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 0 18446744073708946816 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 18446744073708946816 18446744073708946816 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946814 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 604799 0 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 0 0 1 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 18446744073709551615 1 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 0 1 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073709551615 1 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 1 1 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 1 0 1 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800000000 1800000000 1 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 1799999999 1800000000 1 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800000001 1800000000 1 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800604799 1800000000 1 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800604800 1800000000 1 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800604801 1800000000 1 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946815 1 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551614 18446744073708946815 1 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073708946815 18446744073708946815 1 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946816 1 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 18446744073708946816 1 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073708946816 18446744073708946816 1 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946814 1 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 604799 0 1 1 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 0 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 18446744073709551615 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 0 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073709551615 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 1 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 1 0 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800000000 1800000000 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 1799999999 1800000000 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800000001 1800000000 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800604799 1800000000 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800604800 1800000000 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800604801 1800000000 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946815 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551614 18446744073708946815 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073708946815 18446744073708946815 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946816 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 18446744073708946816 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073708946816 18446744073708946816 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946814 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 604799 0 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 0 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 18446744073709551615 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 0 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 1 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 1 0 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800000000 1800000000 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 1799999999 1800000000 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800000001 1800000000 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800604799 1800000000 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800604800 1800000000 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800604801 1800000000 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 18446744073708946816 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 604799 0 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 0 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 18446744073709551615 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 0 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073709551615 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 1 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 1 0 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800000000 1800000000 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 1799999999 1800000000 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800000001 1800000000 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800604799 1800000000 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800604800 1800000000 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800604801 1800000000 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946815 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551614 18446744073708946815 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073708946815 18446744073708946815 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946816 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 18446744073708946816 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073708946816 18446744073708946816 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946814 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 604799 0 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 false 0 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 false 18446744073709551615 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 false 0 1 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 false 1 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 false 1800000000 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 false 1799999999 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 false 1800000001 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 false 1800604799 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 false 1800604800 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 false 1800604801 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 false 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 false 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 false 0 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 false 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 false 604799 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 false 0 0 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 0 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 18446744073709551615 0 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 0 1 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 1 0 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 1800000000 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 1799999999 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 1800000001 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 1800604799 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 1800604800 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 1800604801 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 18446744073709551614 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 18446744073708946815 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 0 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 18446744073708946816 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946814 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 604799 0 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 false 0 0 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 18446744073709551615 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 0 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073709551615 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 1 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 1 0 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800000000 1800000000 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 1799999999 1800000000 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800000001 1800000000 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800604799 1800000000 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800604800 1800000000 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800604801 1800000000 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946815 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551614 18446744073708946815 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073708946815 18446744073708946815 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946816 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 18446744073708946816 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073708946816 18446744073708946816 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946814 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 604799 0 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 0 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 18446744073709551615 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 0 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073709551615 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 1 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 1 0 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800000000 1800000000 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 1799999999 1800000000 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800000001 1800000000 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800604799 1800000000 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800604800 1800000000 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800604801 1800000000 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946815 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551614 18446744073708946815 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073708946815 18446744073708946815 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946816 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 18446744073708946816 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073708946816 18446744073708946816 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946814 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 604799 0 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 0 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 18446744073709551615 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 0 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073709551615 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 1 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 1 0 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800000000 1800000000 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 1799999999 1800000000 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800000001 1800000000 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800604799 1800000000 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800604800 1800000000 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 1800604801 1800000000 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946815 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551614 18446744073708946815 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073708946815 18446744073708946815 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946816 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 18446744073708946816 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073708946816 18446744073708946816 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946814 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 604799 0 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 1 false 0 0 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 false 0 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 false 18446744073709551615 0 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 false 0 1 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 false 1 0 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 false 1800000000 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 false 1799999999 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 false 1800000001 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 false 1800604799 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 false 1800604800 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 false 1800604801 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 false 18446744073709551614 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 false 18446744073708946815 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 false 0 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 false 18446744073708946816 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 false 18446744073709551615 18446744073708946814 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 false 604799 0 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 true 0 0 0 0 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 18446744073709551615 0 0 = .ok 0 0 := by decide -- token binary
example : run 1 true 18446744073709551615 0 0 0 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073709551615 0 0 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 1 0 0 = .ok 0 0 := by decide -- token binary
example : run 1 true 1 0 0 0 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800000000 1800000000 0 0 = .err 8589934592 := by decide -- token binary
example : run 1 true 1799999999 1800000000 0 0 = .ok 0 0 := by decide -- token binary
example : run 1 true 1800000001 1800000000 0 0 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800604799 1800000000 0 0 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800604800 1800000000 0 0 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800604801 1800000000 0 0 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946815 0 0 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551614 18446744073708946815 0 0 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073708946815 18446744073708946815 0 0 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946816 0 0 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 18446744073708946816 0 0 = .ok 0 0 := by decide -- token binary
example : run 1 true 18446744073708946816 18446744073708946816 0 0 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946814 0 0 = .err 8589934592 := by decide -- token binary
example : run 1 true 604799 0 0 0 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 0 0 1 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 18446744073709551615 0 1 = .ok 0 1 := by decide -- token binary
example : run 1 true 18446744073709551615 0 0 1 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073709551615 0 1 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 1 0 1 = .ok 0 1 := by decide -- token binary
example : run 1 true 1 0 0 1 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800000000 1800000000 0 1 = .err 8589934592 := by decide -- token binary
example : run 1 true 1799999999 1800000000 0 1 = .ok 0 1 := by decide -- token binary
example : run 1 true 1800000001 1800000000 0 1 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800604799 1800000000 0 1 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800604800 1800000000 0 1 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800604801 1800000000 0 1 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946815 0 1 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551614 18446744073708946815 0 1 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073708946815 18446744073708946815 0 1 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946816 0 1 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 18446744073708946816 0 1 = .ok 0 1 := by decide -- token binary
example : run 1 true 18446744073708946816 18446744073708946816 0 1 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946814 0 1 = .err 8589934592 := by decide -- token binary
example : run 1 true 604799 0 0 1 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 0 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 0 18446744073709551615 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 18446744073709551615 0 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073709551615 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 0 1 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 1 0 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 1800000000 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 1799999999 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 1800000001 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 1800604799 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 1800604800 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 1800604801 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946815 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 18446744073709551614 18446744073708946815 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 18446744073708946815 18446744073708946815 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946816 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 0 18446744073708946816 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 18446744073708946816 18446744073708946816 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946814 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 604799 0 1 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 0 0 1 1 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 18446744073709551615 1 1 = .ok 0 1 := by decide -- token binary
example : run 1 true 18446744073709551615 0 1 1 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073709551615 1 1 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 1 1 1 = .ok 0 1 := by decide -- token binary
example : run 1 true 1 0 1 1 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800000000 1800000000 1 1 = .err 8589934592 := by decide -- token binary
example : run 1 true 1799999999 1800000000 1 1 = .ok 0 1 := by decide -- token binary
example : run 1 true 1800000001 1800000000 1 1 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800604799 1800000000 1 1 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800604800 1800000000 1 1 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800604801 1800000000 1 1 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946815 1 1 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551614 18446744073708946815 1 1 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073708946815 18446744073708946815 1 1 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946816 1 1 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 18446744073708946816 1 1 = .ok 0 1 := by decide -- token binary
example : run 1 true 18446744073708946816 18446744073708946816 1 1 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946814 1 1 = .err 8589934592 := by decide -- token binary
example : run 1 true 604799 0 1 1 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 0 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 18446744073709551615 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 1 true 18446744073709551615 0 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073709551615 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 1 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 1 true 1 0 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800000000 1800000000 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 1799999999 1800000000 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 1 true 1800000001 1800000000 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800604799 1800000000 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800604800 1800000000 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800604801 1800000000 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946815 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551614 18446744073708946815 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073708946815 18446744073708946815 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946816 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 18446744073708946816 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 1 true 18446744073708946816 18446744073708946816 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946814 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 604799 0 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 0 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 18446744073709551615 18446744073709551615 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 1 true 18446744073709551615 0 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 1 18446744073709551615 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 1 true 1 0 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800000000 1800000000 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 1799999999 1800000000 18446744073709551615 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 1 true 1800000001 1800000000 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800604799 1800000000 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800604800 1800000000 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800604801 1800000000 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 18446744073708946816 18446744073709551615 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 1 true 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 604799 0 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 0 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 18446744073709551615 18446744073709551614 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 1 true 18446744073709551615 0 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073709551615 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 1 18446744073709551614 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 1 true 1 0 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800000000 1800000000 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 1799999999 1800000000 18446744073709551614 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 1 true 1800000001 1800000000 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800604799 1800000000 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800604800 1800000000 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800604801 1800000000 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946815 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551614 18446744073708946815 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073708946815 18446744073708946815 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946816 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 18446744073708946816 18446744073709551614 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 1 true 18446744073708946816 18446744073708946816 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946814 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 604799 0 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 true 0 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 true 18446744073709551615 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 true 0 1 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 true 1 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 true 1800000000 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 true 1799999999 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 true 1800000001 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 true 1800604799 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 true 1800604800 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 true 1800604801 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 true 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 true 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 true 0 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 true 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 true 604799 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 1 true 0 0 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 0 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 18446744073709551615 0 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 0 1 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 1 0 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 1800000000 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 1799999999 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 1800000001 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 1800604799 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 1800604800 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 1800604801 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 18446744073709551614 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 18446744073708946815 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 0 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 18446744073708946816 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946814 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 604799 0 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 1 true 0 0 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 18446744073709551615 1 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 1 true 18446744073709551615 0 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073709551615 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 1 1 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 1 true 1 0 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800000000 1800000000 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 1799999999 1800000000 1 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 1 true 1800000001 1800000000 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800604799 1800000000 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800604800 1800000000 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800604801 1800000000 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946815 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551614 18446744073708946815 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073708946815 18446744073708946815 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946816 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 18446744073708946816 1 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 1 true 18446744073708946816 18446744073708946816 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946814 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 604799 0 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 0 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 18446744073709551615 5000000 5000000 = .ok 0 5000000 := by decide -- token binary
example : run 1 true 18446744073709551615 0 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073709551615 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 1 5000000 5000000 = .ok 0 5000000 := by decide -- token binary
example : run 1 true 1 0 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800000000 1800000000 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 1 true 1799999999 1800000000 5000000 5000000 = .ok 0 5000000 := by decide -- token binary
example : run 1 true 1800000001 1800000000 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800604799 1800000000 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800604800 1800000000 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800604801 1800000000 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946815 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551614 18446744073708946815 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073708946815 18446744073708946815 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946816 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 18446744073708946816 5000000 5000000 = .ok 0 5000000 := by decide -- token binary
example : run 1 true 18446744073708946816 18446744073708946816 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946814 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 1 true 604799 0 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 0 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 18446744073709551615 2000000 3000000 = .ok 0 3000000 := by decide -- token binary
example : run 1 true 18446744073709551615 0 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073709551615 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 1 2000000 3000000 = .ok 0 3000000 := by decide -- token binary
example : run 1 true 1 0 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800000000 1800000000 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 1 true 1799999999 1800000000 2000000 3000000 = .ok 0 3000000 := by decide -- token binary
example : run 1 true 1800000001 1800000000 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800604799 1800000000 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800604800 1800000000 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 1 true 1800604801 1800000000 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946815 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551614 18446744073708946815 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073708946815 18446744073708946815 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946816 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 18446744073708946816 2000000 3000000 = .ok 0 3000000 := by decide -- token binary
example : run 1 true 18446744073708946816 18446744073708946816 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946814 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 1 true 604799 0 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 1 true 0 0 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 true 0 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 true 18446744073709551615 0 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 true 0 1 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 true 1 0 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 true 1800000000 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 true 1799999999 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 true 1800000001 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 true 1800604799 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 true 1800604800 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 true 1800604801 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 true 18446744073709551614 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 true 18446744073708946815 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 true 0 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 true 18446744073708946816 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 true 18446744073709551615 18446744073708946814 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 1 true 604799 0 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 false 0 0 0 0 = .ok 0 0 := by decide -- token binary
example : run 2 false 0 18446744073709551615 0 0 = .err 8589934592 := by decide -- token binary
example : run 2 false 18446744073709551615 0 0 0 = .ok 0 0 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073709551615 0 0 = .ok 0 0 := by decide -- token binary
example : run 2 false 0 1 0 0 = .err 8589934592 := by decide -- token binary
example : run 2 false 1 0 0 0 = .ok 0 0 := by decide -- token binary
example : run 2 false 1800000000 1800000000 0 0 = .ok 0 0 := by decide -- token binary
example : run 2 false 1799999999 1800000000 0 0 = .err 8589934592 := by decide -- token binary
example : run 2 false 1800000001 1800000000 0 0 = .ok 0 0 := by decide -- token binary
example : run 2 false 1800604799 1800000000 0 0 = .ok 0 0 := by decide -- token binary
example : run 2 false 1800604800 1800000000 0 0 = .ok 0 0 := by decide -- token binary
example : run 2 false 1800604801 1800000000 0 0 = .ok 0 0 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946815 0 0 = .ok 0 0 := by decide -- token binary
example : run 2 false 18446744073709551614 18446744073708946815 0 0 = .ok 0 0 := by decide -- token binary
example : run 2 false 18446744073708946815 18446744073708946815 0 0 = .ok 0 0 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946816 0 0 = .ok 0 0 := by decide -- token binary
example : run 2 false 0 18446744073708946816 0 0 = .err 8589934592 := by decide -- token binary
example : run 2 false 18446744073708946816 18446744073708946816 0 0 = .ok 0 0 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946814 0 0 = .ok 0 0 := by decide -- token binary
example : run 2 false 604799 0 0 0 = .ok 0 0 := by decide -- token binary
example : run 2 false 0 0 0 1 = .ok 0 1 := by decide -- token binary
example : run 2 false 0 18446744073709551615 0 1 = .err 8589934592 := by decide -- token binary
example : run 2 false 18446744073709551615 0 0 1 = .ok 0 1 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073709551615 0 1 = .ok 0 1 := by decide -- token binary
example : run 2 false 0 1 0 1 = .err 8589934592 := by decide -- token binary
example : run 2 false 1 0 0 1 = .ok 0 1 := by decide -- token binary
example : run 2 false 1800000000 1800000000 0 1 = .ok 0 1 := by decide -- token binary
example : run 2 false 1799999999 1800000000 0 1 = .err 8589934592 := by decide -- token binary
example : run 2 false 1800000001 1800000000 0 1 = .ok 0 1 := by decide -- token binary
example : run 2 false 1800604799 1800000000 0 1 = .ok 0 1 := by decide -- token binary
example : run 2 false 1800604800 1800000000 0 1 = .ok 0 1 := by decide -- token binary
example : run 2 false 1800604801 1800000000 0 1 = .ok 0 1 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946815 0 1 = .ok 0 1 := by decide -- token binary
example : run 2 false 18446744073709551614 18446744073708946815 0 1 = .ok 0 1 := by decide -- token binary
example : run 2 false 18446744073708946815 18446744073708946815 0 1 = .ok 0 1 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946816 0 1 = .ok 0 1 := by decide -- token binary
example : run 2 false 0 18446744073708946816 0 1 = .err 8589934592 := by decide -- token binary
example : run 2 false 18446744073708946816 18446744073708946816 0 1 = .ok 0 1 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946814 0 1 = .ok 0 1 := by decide -- token binary
example : run 2 false 604799 0 0 1 = .ok 0 1 := by decide -- token binary
example : run 2 false 0 0 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 0 18446744073709551615 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 18446744073709551615 0 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073709551615 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 0 1 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 1 0 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 1800000000 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 1799999999 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 1800000001 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 1800604799 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 1800604800 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 1800604801 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946815 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 18446744073709551614 18446744073708946815 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 18446744073708946815 18446744073708946815 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946816 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 0 18446744073708946816 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 18446744073708946816 18446744073708946816 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946814 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 604799 0 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 0 0 1 1 = .ok 1 0 := by decide -- token binary
example : run 2 false 0 18446744073709551615 1 1 = .err 8589934592 := by decide -- token binary
example : run 2 false 18446744073709551615 0 1 1 = .ok 1 0 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073709551615 1 1 = .ok 1 0 := by decide -- token binary
example : run 2 false 0 1 1 1 = .err 8589934592 := by decide -- token binary
example : run 2 false 1 0 1 1 = .ok 1 0 := by decide -- token binary
example : run 2 false 1800000000 1800000000 1 1 = .ok 1 0 := by decide -- token binary
example : run 2 false 1799999999 1800000000 1 1 = .err 8589934592 := by decide -- token binary
example : run 2 false 1800000001 1800000000 1 1 = .ok 1 0 := by decide -- token binary
example : run 2 false 1800604799 1800000000 1 1 = .ok 1 0 := by decide -- token binary
example : run 2 false 1800604800 1800000000 1 1 = .ok 1 0 := by decide -- token binary
example : run 2 false 1800604801 1800000000 1 1 = .ok 1 0 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946815 1 1 = .ok 1 0 := by decide -- token binary
example : run 2 false 18446744073709551614 18446744073708946815 1 1 = .ok 1 0 := by decide -- token binary
example : run 2 false 18446744073708946815 18446744073708946815 1 1 = .ok 1 0 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946816 1 1 = .ok 1 0 := by decide -- token binary
example : run 2 false 0 18446744073708946816 1 1 = .err 8589934592 := by decide -- token binary
example : run 2 false 18446744073708946816 18446744073708946816 1 1 = .ok 1 0 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946814 1 1 = .ok 1 0 := by decide -- token binary
example : run 2 false 604799 0 1 1 = .ok 1 0 := by decide -- token binary
example : run 2 false 0 0 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 2 false 0 18446744073709551615 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 2 false 18446744073709551615 0 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073709551615 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 2 false 0 1 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 2 false 1 0 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 2 false 1800000000 1800000000 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 2 false 1799999999 1800000000 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 2 false 1800000001 1800000000 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 2 false 1800604799 1800000000 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 2 false 1800604800 1800000000 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 2 false 1800604801 1800000000 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946815 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 2 false 18446744073709551614 18446744073708946815 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 2 false 18446744073708946815 18446744073708946815 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946816 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 2 false 0 18446744073708946816 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 2 false 18446744073708946816 18446744073708946816 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946814 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 2 false 604799 0 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 2 false 0 0 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- token binary
example : run 2 false 0 18446744073709551615 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 2 false 18446744073709551615 0 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- token binary
example : run 2 false 0 1 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 2 false 1 0 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- token binary
example : run 2 false 1800000000 1800000000 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- token binary
example : run 2 false 1799999999 1800000000 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 2 false 1800000001 1800000000 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- token binary
example : run 2 false 1800604799 1800000000 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- token binary
example : run 2 false 1800604800 1800000000 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- token binary
example : run 2 false 1800604801 1800000000 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- token binary
example : run 2 false 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- token binary
example : run 2 false 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- token binary
example : run 2 false 0 18446744073708946816 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 2 false 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- token binary
example : run 2 false 604799 0 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- token binary
example : run 2 false 0 0 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- token binary
example : run 2 false 0 18446744073709551615 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 2 false 18446744073709551615 0 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073709551615 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- token binary
example : run 2 false 0 1 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 2 false 1 0 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- token binary
example : run 2 false 1800000000 1800000000 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- token binary
example : run 2 false 1799999999 1800000000 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 2 false 1800000001 1800000000 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- token binary
example : run 2 false 1800604799 1800000000 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- token binary
example : run 2 false 1800604800 1800000000 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- token binary
example : run 2 false 1800604801 1800000000 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946815 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- token binary
example : run 2 false 18446744073709551614 18446744073708946815 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- token binary
example : run 2 false 18446744073708946815 18446744073708946815 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946816 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- token binary
example : run 2 false 0 18446744073708946816 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 2 false 18446744073708946816 18446744073708946816 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946814 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- token binary
example : run 2 false 604799 0 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- token binary
example : run 2 false 0 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 false 0 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 false 18446744073709551615 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 false 0 1 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 false 1 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 false 1800000000 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 false 1799999999 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 false 1800000001 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 false 1800604799 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 false 1800604800 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 false 1800604801 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 false 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 false 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 false 0 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 false 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 false 604799 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 false 0 0 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 0 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 18446744073709551615 0 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 0 1 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 1 0 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 1800000000 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 1799999999 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 1800000001 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 1800604799 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 1800604800 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 1800604801 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 18446744073709551614 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 18446744073708946815 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 0 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 18446744073708946816 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946814 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 604799 0 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 false 0 0 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- token binary
example : run 2 false 0 18446744073709551615 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 2 false 18446744073709551615 0 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073709551615 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- token binary
example : run 2 false 0 1 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 2 false 1 0 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- token binary
example : run 2 false 1800000000 1800000000 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- token binary
example : run 2 false 1799999999 1800000000 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 2 false 1800000001 1800000000 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- token binary
example : run 2 false 1800604799 1800000000 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- token binary
example : run 2 false 1800604800 1800000000 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- token binary
example : run 2 false 1800604801 1800000000 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946815 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- token binary
example : run 2 false 18446744073709551614 18446744073708946815 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- token binary
example : run 2 false 18446744073708946815 18446744073708946815 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946816 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- token binary
example : run 2 false 0 18446744073708946816 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 2 false 18446744073708946816 18446744073708946816 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946814 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- token binary
example : run 2 false 604799 0 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- token binary
example : run 2 false 0 0 5000000 5000000 = .ok 5000000 0 := by decide -- token binary
example : run 2 false 0 18446744073709551615 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 2 false 18446744073709551615 0 5000000 5000000 = .ok 5000000 0 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073709551615 5000000 5000000 = .ok 5000000 0 := by decide -- token binary
example : run 2 false 0 1 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 2 false 1 0 5000000 5000000 = .ok 5000000 0 := by decide -- token binary
example : run 2 false 1800000000 1800000000 5000000 5000000 = .ok 5000000 0 := by decide -- token binary
example : run 2 false 1799999999 1800000000 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 2 false 1800000001 1800000000 5000000 5000000 = .ok 5000000 0 := by decide -- token binary
example : run 2 false 1800604799 1800000000 5000000 5000000 = .ok 5000000 0 := by decide -- token binary
example : run 2 false 1800604800 1800000000 5000000 5000000 = .ok 5000000 0 := by decide -- token binary
example : run 2 false 1800604801 1800000000 5000000 5000000 = .ok 5000000 0 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946815 5000000 5000000 = .ok 5000000 0 := by decide -- token binary
example : run 2 false 18446744073709551614 18446744073708946815 5000000 5000000 = .ok 5000000 0 := by decide -- token binary
example : run 2 false 18446744073708946815 18446744073708946815 5000000 5000000 = .ok 5000000 0 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946816 5000000 5000000 = .ok 5000000 0 := by decide -- token binary
example : run 2 false 0 18446744073708946816 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 2 false 18446744073708946816 18446744073708946816 5000000 5000000 = .ok 5000000 0 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946814 5000000 5000000 = .ok 5000000 0 := by decide -- token binary
example : run 2 false 604799 0 5000000 5000000 = .ok 5000000 0 := by decide -- token binary
example : run 2 false 0 0 2000000 3000000 = .ok 2000000 1000000 := by decide -- token binary
example : run 2 false 0 18446744073709551615 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 2 false 18446744073709551615 0 2000000 3000000 = .ok 2000000 1000000 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073709551615 2000000 3000000 = .ok 2000000 1000000 := by decide -- token binary
example : run 2 false 0 1 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 2 false 1 0 2000000 3000000 = .ok 2000000 1000000 := by decide -- token binary
example : run 2 false 1800000000 1800000000 2000000 3000000 = .ok 2000000 1000000 := by decide -- token binary
example : run 2 false 1799999999 1800000000 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 2 false 1800000001 1800000000 2000000 3000000 = .ok 2000000 1000000 := by decide -- token binary
example : run 2 false 1800604799 1800000000 2000000 3000000 = .ok 2000000 1000000 := by decide -- token binary
example : run 2 false 1800604800 1800000000 2000000 3000000 = .ok 2000000 1000000 := by decide -- token binary
example : run 2 false 1800604801 1800000000 2000000 3000000 = .ok 2000000 1000000 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946815 2000000 3000000 = .ok 2000000 1000000 := by decide -- token binary
example : run 2 false 18446744073709551614 18446744073708946815 2000000 3000000 = .ok 2000000 1000000 := by decide -- token binary
example : run 2 false 18446744073708946815 18446744073708946815 2000000 3000000 = .ok 2000000 1000000 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946816 2000000 3000000 = .ok 2000000 1000000 := by decide -- token binary
example : run 2 false 0 18446744073708946816 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 2 false 18446744073708946816 18446744073708946816 2000000 3000000 = .ok 2000000 1000000 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946814 2000000 3000000 = .ok 2000000 1000000 := by decide -- token binary
example : run 2 false 604799 0 2000000 3000000 = .ok 2000000 1000000 := by decide -- token binary
example : run 2 false 0 0 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 false 0 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 false 18446744073709551615 0 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 false 0 1 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 false 1 0 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 false 1800000000 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 false 1799999999 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 false 1800000001 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 false 1800604799 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 false 1800604800 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 false 1800604801 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 false 18446744073709551614 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 false 18446744073708946815 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 false 0 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 false 18446744073708946816 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 false 18446744073709551615 18446744073708946814 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 false 604799 0 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 true 0 0 0 0 = .ok 0 0 := by decide -- token binary
example : run 2 true 0 18446744073709551615 0 0 = .err 8589934592 := by decide -- token binary
example : run 2 true 18446744073709551615 0 0 0 = .ok 0 0 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073709551615 0 0 = .ok 0 0 := by decide -- token binary
example : run 2 true 0 1 0 0 = .err 8589934592 := by decide -- token binary
example : run 2 true 1 0 0 0 = .ok 0 0 := by decide -- token binary
example : run 2 true 1800000000 1800000000 0 0 = .ok 0 0 := by decide -- token binary
example : run 2 true 1799999999 1800000000 0 0 = .err 8589934592 := by decide -- token binary
example : run 2 true 1800000001 1800000000 0 0 = .ok 0 0 := by decide -- token binary
example : run 2 true 1800604799 1800000000 0 0 = .ok 0 0 := by decide -- token binary
example : run 2 true 1800604800 1800000000 0 0 = .ok 0 0 := by decide -- token binary
example : run 2 true 1800604801 1800000000 0 0 = .ok 0 0 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946815 0 0 = .ok 0 0 := by decide -- token binary
example : run 2 true 18446744073709551614 18446744073708946815 0 0 = .ok 0 0 := by decide -- token binary
example : run 2 true 18446744073708946815 18446744073708946815 0 0 = .ok 0 0 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946816 0 0 = .ok 0 0 := by decide -- token binary
example : run 2 true 0 18446744073708946816 0 0 = .err 8589934592 := by decide -- token binary
example : run 2 true 18446744073708946816 18446744073708946816 0 0 = .ok 0 0 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946814 0 0 = .ok 0 0 := by decide -- token binary
example : run 2 true 604799 0 0 0 = .ok 0 0 := by decide -- token binary
example : run 2 true 0 0 0 1 = .ok 0 1 := by decide -- token binary
example : run 2 true 0 18446744073709551615 0 1 = .err 8589934592 := by decide -- token binary
example : run 2 true 18446744073709551615 0 0 1 = .ok 0 1 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073709551615 0 1 = .ok 0 1 := by decide -- token binary
example : run 2 true 0 1 0 1 = .err 8589934592 := by decide -- token binary
example : run 2 true 1 0 0 1 = .ok 0 1 := by decide -- token binary
example : run 2 true 1800000000 1800000000 0 1 = .ok 0 1 := by decide -- token binary
example : run 2 true 1799999999 1800000000 0 1 = .err 8589934592 := by decide -- token binary
example : run 2 true 1800000001 1800000000 0 1 = .ok 0 1 := by decide -- token binary
example : run 2 true 1800604799 1800000000 0 1 = .ok 0 1 := by decide -- token binary
example : run 2 true 1800604800 1800000000 0 1 = .ok 0 1 := by decide -- token binary
example : run 2 true 1800604801 1800000000 0 1 = .ok 0 1 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946815 0 1 = .ok 0 1 := by decide -- token binary
example : run 2 true 18446744073709551614 18446744073708946815 0 1 = .ok 0 1 := by decide -- token binary
example : run 2 true 18446744073708946815 18446744073708946815 0 1 = .ok 0 1 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946816 0 1 = .ok 0 1 := by decide -- token binary
example : run 2 true 0 18446744073708946816 0 1 = .err 8589934592 := by decide -- token binary
example : run 2 true 18446744073708946816 18446744073708946816 0 1 = .ok 0 1 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946814 0 1 = .ok 0 1 := by decide -- token binary
example : run 2 true 604799 0 0 1 = .ok 0 1 := by decide -- token binary
example : run 2 true 0 0 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 0 18446744073709551615 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 18446744073709551615 0 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073709551615 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 0 1 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 1 0 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 1800000000 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 1799999999 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 1800000001 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 1800604799 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 1800604800 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 1800604801 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946815 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 18446744073709551614 18446744073708946815 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 18446744073708946815 18446744073708946815 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946816 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 0 18446744073708946816 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 18446744073708946816 18446744073708946816 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946814 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 604799 0 1 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 0 0 1 1 = .ok 1 0 := by decide -- token binary
example : run 2 true 0 18446744073709551615 1 1 = .err 8589934592 := by decide -- token binary
example : run 2 true 18446744073709551615 0 1 1 = .ok 1 0 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073709551615 1 1 = .ok 1 0 := by decide -- token binary
example : run 2 true 0 1 1 1 = .err 8589934592 := by decide -- token binary
example : run 2 true 1 0 1 1 = .ok 1 0 := by decide -- token binary
example : run 2 true 1800000000 1800000000 1 1 = .ok 1 0 := by decide -- token binary
example : run 2 true 1799999999 1800000000 1 1 = .err 8589934592 := by decide -- token binary
example : run 2 true 1800000001 1800000000 1 1 = .ok 1 0 := by decide -- token binary
example : run 2 true 1800604799 1800000000 1 1 = .ok 1 0 := by decide -- token binary
example : run 2 true 1800604800 1800000000 1 1 = .ok 1 0 := by decide -- token binary
example : run 2 true 1800604801 1800000000 1 1 = .ok 1 0 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946815 1 1 = .ok 1 0 := by decide -- token binary
example : run 2 true 18446744073709551614 18446744073708946815 1 1 = .ok 1 0 := by decide -- token binary
example : run 2 true 18446744073708946815 18446744073708946815 1 1 = .ok 1 0 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946816 1 1 = .ok 1 0 := by decide -- token binary
example : run 2 true 0 18446744073708946816 1 1 = .err 8589934592 := by decide -- token binary
example : run 2 true 18446744073708946816 18446744073708946816 1 1 = .ok 1 0 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946814 1 1 = .ok 1 0 := by decide -- token binary
example : run 2 true 604799 0 1 1 = .ok 1 0 := by decide -- token binary
example : run 2 true 0 0 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 2 true 0 18446744073709551615 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 2 true 18446744073709551615 0 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073709551615 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 2 true 0 1 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 2 true 1 0 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 2 true 1800000000 1800000000 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 2 true 1799999999 1800000000 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 2 true 1800000001 1800000000 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 2 true 1800604799 1800000000 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 2 true 1800604800 1800000000 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 2 true 1800604801 1800000000 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946815 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 2 true 18446744073709551614 18446744073708946815 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 2 true 18446744073708946815 18446744073708946815 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946816 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 2 true 0 18446744073708946816 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 2 true 18446744073708946816 18446744073708946816 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946814 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 2 true 604799 0 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 2 true 0 0 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- token binary
example : run 2 true 0 18446744073709551615 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 2 true 18446744073709551615 0 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- token binary
example : run 2 true 0 1 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 2 true 1 0 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- token binary
example : run 2 true 1800000000 1800000000 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- token binary
example : run 2 true 1799999999 1800000000 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 2 true 1800000001 1800000000 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- token binary
example : run 2 true 1800604799 1800000000 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- token binary
example : run 2 true 1800604800 1800000000 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- token binary
example : run 2 true 1800604801 1800000000 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- token binary
example : run 2 true 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- token binary
example : run 2 true 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- token binary
example : run 2 true 0 18446744073708946816 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 2 true 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- token binary
example : run 2 true 604799 0 18446744073709551615 18446744073709551615 = .ok 18446744073709551615 0 := by decide -- token binary
example : run 2 true 0 0 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- token binary
example : run 2 true 0 18446744073709551615 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 2 true 18446744073709551615 0 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073709551615 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- token binary
example : run 2 true 0 1 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 2 true 1 0 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- token binary
example : run 2 true 1800000000 1800000000 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- token binary
example : run 2 true 1799999999 1800000000 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 2 true 1800000001 1800000000 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- token binary
example : run 2 true 1800604799 1800000000 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- token binary
example : run 2 true 1800604800 1800000000 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- token binary
example : run 2 true 1800604801 1800000000 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946815 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- token binary
example : run 2 true 18446744073709551614 18446744073708946815 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- token binary
example : run 2 true 18446744073708946815 18446744073708946815 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946816 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- token binary
example : run 2 true 0 18446744073708946816 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 2 true 18446744073708946816 18446744073708946816 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946814 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- token binary
example : run 2 true 604799 0 18446744073709551614 18446744073709551615 = .ok 18446744073709551614 1 := by decide -- token binary
example : run 2 true 0 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 true 0 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 true 18446744073709551615 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 true 0 1 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 true 1 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 true 1800000000 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 true 1799999999 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 true 1800000001 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 true 1800604799 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 true 1800604800 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 true 1800604801 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 true 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 true 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 true 0 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 true 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 true 604799 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 2 true 0 0 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 0 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 18446744073709551615 0 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 0 1 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 1 0 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 1800000000 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 1799999999 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 1800000001 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 1800604799 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 1800604800 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 1800604801 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 18446744073709551614 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 18446744073708946815 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 0 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 18446744073708946816 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946814 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 604799 0 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 2 true 0 0 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- token binary
example : run 2 true 0 18446744073709551615 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 2 true 18446744073709551615 0 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073709551615 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- token binary
example : run 2 true 0 1 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 2 true 1 0 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- token binary
example : run 2 true 1800000000 1800000000 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- token binary
example : run 2 true 1799999999 1800000000 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 2 true 1800000001 1800000000 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- token binary
example : run 2 true 1800604799 1800000000 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- token binary
example : run 2 true 1800604800 1800000000 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- token binary
example : run 2 true 1800604801 1800000000 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946815 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- token binary
example : run 2 true 18446744073709551614 18446744073708946815 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- token binary
example : run 2 true 18446744073708946815 18446744073708946815 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946816 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- token binary
example : run 2 true 0 18446744073708946816 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 2 true 18446744073708946816 18446744073708946816 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946814 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- token binary
example : run 2 true 604799 0 1 18446744073709551615 = .ok 1 18446744073709551614 := by decide -- token binary
example : run 2 true 0 0 5000000 5000000 = .ok 5000000 0 := by decide -- token binary
example : run 2 true 0 18446744073709551615 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 2 true 18446744073709551615 0 5000000 5000000 = .ok 5000000 0 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073709551615 5000000 5000000 = .ok 5000000 0 := by decide -- token binary
example : run 2 true 0 1 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 2 true 1 0 5000000 5000000 = .ok 5000000 0 := by decide -- token binary
example : run 2 true 1800000000 1800000000 5000000 5000000 = .ok 5000000 0 := by decide -- token binary
example : run 2 true 1799999999 1800000000 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 2 true 1800000001 1800000000 5000000 5000000 = .ok 5000000 0 := by decide -- token binary
example : run 2 true 1800604799 1800000000 5000000 5000000 = .ok 5000000 0 := by decide -- token binary
example : run 2 true 1800604800 1800000000 5000000 5000000 = .ok 5000000 0 := by decide -- token binary
example : run 2 true 1800604801 1800000000 5000000 5000000 = .ok 5000000 0 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946815 5000000 5000000 = .ok 5000000 0 := by decide -- token binary
example : run 2 true 18446744073709551614 18446744073708946815 5000000 5000000 = .ok 5000000 0 := by decide -- token binary
example : run 2 true 18446744073708946815 18446744073708946815 5000000 5000000 = .ok 5000000 0 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946816 5000000 5000000 = .ok 5000000 0 := by decide -- token binary
example : run 2 true 0 18446744073708946816 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 2 true 18446744073708946816 18446744073708946816 5000000 5000000 = .ok 5000000 0 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946814 5000000 5000000 = .ok 5000000 0 := by decide -- token binary
example : run 2 true 604799 0 5000000 5000000 = .ok 5000000 0 := by decide -- token binary
example : run 2 true 0 0 2000000 3000000 = .ok 2000000 1000000 := by decide -- token binary
example : run 2 true 0 18446744073709551615 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 2 true 18446744073709551615 0 2000000 3000000 = .ok 2000000 1000000 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073709551615 2000000 3000000 = .ok 2000000 1000000 := by decide -- token binary
example : run 2 true 0 1 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 2 true 1 0 2000000 3000000 = .ok 2000000 1000000 := by decide -- token binary
example : run 2 true 1800000000 1800000000 2000000 3000000 = .ok 2000000 1000000 := by decide -- token binary
example : run 2 true 1799999999 1800000000 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 2 true 1800000001 1800000000 2000000 3000000 = .ok 2000000 1000000 := by decide -- token binary
example : run 2 true 1800604799 1800000000 2000000 3000000 = .ok 2000000 1000000 := by decide -- token binary
example : run 2 true 1800604800 1800000000 2000000 3000000 = .ok 2000000 1000000 := by decide -- token binary
example : run 2 true 1800604801 1800000000 2000000 3000000 = .ok 2000000 1000000 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946815 2000000 3000000 = .ok 2000000 1000000 := by decide -- token binary
example : run 2 true 18446744073709551614 18446744073708946815 2000000 3000000 = .ok 2000000 1000000 := by decide -- token binary
example : run 2 true 18446744073708946815 18446744073708946815 2000000 3000000 = .ok 2000000 1000000 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946816 2000000 3000000 = .ok 2000000 1000000 := by decide -- token binary
example : run 2 true 0 18446744073708946816 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 2 true 18446744073708946816 18446744073708946816 2000000 3000000 = .ok 2000000 1000000 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946814 2000000 3000000 = .ok 2000000 1000000 := by decide -- token binary
example : run 2 true 604799 0 2000000 3000000 = .ok 2000000 1000000 := by decide -- token binary
example : run 2 true 0 0 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 true 0 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 true 18446744073709551615 0 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 true 0 1 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 true 1 0 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 true 1800000000 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 true 1799999999 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 true 1800000001 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 true 1800604799 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 true 1800604800 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 true 1800604801 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 true 18446744073709551614 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 true 18446744073708946815 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 true 0 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 true 18446744073708946816 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 true 18446744073709551615 18446744073708946814 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 2 true 604799 0 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 false 0 0 0 0 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 18446744073709551615 0 0 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 0 0 0 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073709551615 0 0 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 1 0 0 = .err 34359738368 := by decide -- token binary
example : run 3 false 1 0 0 0 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800000000 1800000000 0 0 = .err 34359738368 := by decide -- token binary
example : run 3 false 1799999999 1800000000 0 0 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800000001 1800000000 0 0 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800604799 1800000000 0 0 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800604800 1800000000 0 0 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800604801 1800000000 0 0 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946815 0 0 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551614 18446744073708946815 0 0 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073708946815 18446744073708946815 0 0 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946816 0 0 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 18446744073708946816 0 0 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073708946816 18446744073708946816 0 0 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946814 0 0 = .err 34359738368 := by decide -- token binary
example : run 3 false 604799 0 0 0 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 0 0 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 18446744073709551615 0 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 0 0 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073709551615 0 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 1 0 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 1 0 0 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800000000 1800000000 0 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 1799999999 1800000000 0 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800000001 1800000000 0 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800604799 1800000000 0 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800604800 1800000000 0 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800604801 1800000000 0 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946815 0 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551614 18446744073708946815 0 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073708946815 18446744073708946815 0 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946816 0 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 18446744073708946816 0 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073708946816 18446744073708946816 0 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946814 0 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 604799 0 0 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 0 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 0 18446744073709551615 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 18446744073709551615 0 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073709551615 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 0 1 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 1 0 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 1800000000 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 1799999999 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 1800000001 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 1800604799 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 1800604800 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 1800604801 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946815 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 18446744073709551614 18446744073708946815 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 18446744073708946815 18446744073708946815 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946816 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 0 18446744073708946816 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 18446744073708946816 18446744073708946816 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946814 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 604799 0 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 0 0 1 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 18446744073709551615 1 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 0 1 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073709551615 1 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 1 1 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 1 0 1 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800000000 1800000000 1 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 1799999999 1800000000 1 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800000001 1800000000 1 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800604799 1800000000 1 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800604800 1800000000 1 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800604801 1800000000 1 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946815 1 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551614 18446744073708946815 1 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073708946815 18446744073708946815 1 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946816 1 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 18446744073708946816 1 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073708946816 18446744073708946816 1 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946814 1 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 604799 0 1 1 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 0 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 18446744073709551615 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 0 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073709551615 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 1 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 1 0 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800000000 1800000000 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 1799999999 1800000000 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800000001 1800000000 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800604799 1800000000 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800604800 1800000000 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800604801 1800000000 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946815 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551614 18446744073708946815 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073708946815 18446744073708946815 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946816 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 18446744073708946816 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073708946816 18446744073708946816 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946814 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 604799 0 0 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 0 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 18446744073709551615 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 0 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 1 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 1 0 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800000000 1800000000 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 1799999999 1800000000 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800000001 1800000000 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800604799 1800000000 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800604800 1800000000 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800604801 1800000000 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 18446744073708946816 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 604799 0 18446744073709551615 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 0 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 18446744073709551615 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 0 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073709551615 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 1 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 1 0 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800000000 1800000000 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 1799999999 1800000000 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800000001 1800000000 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800604799 1800000000 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800604800 1800000000 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800604801 1800000000 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946815 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551614 18446744073708946815 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073708946815 18446744073708946815 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946816 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 18446744073708946816 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073708946816 18446744073708946816 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946814 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 604799 0 18446744073709551614 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 false 0 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 false 18446744073709551615 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 false 0 1 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 false 1 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 false 1800000000 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 false 1799999999 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 false 1800000001 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 false 1800604799 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 false 1800604800 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 false 1800604801 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 false 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 false 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 false 0 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 false 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 false 604799 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 false 0 0 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 0 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 18446744073709551615 0 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 0 1 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 1 0 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 1800000000 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 1799999999 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 1800000001 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 1800604799 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 1800604800 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 1800604801 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 18446744073709551614 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 18446744073708946815 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 0 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 18446744073708946816 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946814 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 604799 0 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 false 0 0 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 18446744073709551615 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 0 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073709551615 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 1 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 1 0 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800000000 1800000000 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 1799999999 1800000000 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800000001 1800000000 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800604799 1800000000 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800604800 1800000000 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800604801 1800000000 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946815 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551614 18446744073708946815 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073708946815 18446744073708946815 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946816 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 18446744073708946816 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073708946816 18446744073708946816 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946814 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 604799 0 1 18446744073709551615 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 0 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 18446744073709551615 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 0 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073709551615 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 1 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 1 0 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800000000 1800000000 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 1799999999 1800000000 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800000001 1800000000 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800604799 1800000000 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800604800 1800000000 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800604801 1800000000 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946815 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551614 18446744073708946815 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073708946815 18446744073708946815 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946816 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 18446744073708946816 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073708946816 18446744073708946816 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946814 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 604799 0 5000000 5000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 0 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 18446744073709551615 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 0 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073709551615 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 1 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 1 0 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800000000 1800000000 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 1799999999 1800000000 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800000001 1800000000 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800604799 1800000000 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800604800 1800000000 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 1800604801 1800000000 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946815 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551614 18446744073708946815 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073708946815 18446744073708946815 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946816 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 18446744073708946816 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073708946816 18446744073708946816 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946814 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 604799 0 2000000 3000000 = .err 34359738368 := by decide -- token binary
example : run 3 false 0 0 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 false 0 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 false 18446744073709551615 0 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 false 0 1 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 false 1 0 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 false 1800000000 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 false 1799999999 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 false 1800000001 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 false 1800604799 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 false 1800604800 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 false 1800604801 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 false 18446744073709551614 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 false 18446744073708946815 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 false 0 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 false 18446744073708946816 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 false 18446744073709551615 18446744073708946814 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 false 604799 0 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 true 0 0 0 0 = .err 8589934592 := by decide -- token binary
example : run 3 true 0 18446744073709551615 0 0 = .err 103079215104 := by decide -- token binary
example : run 3 true 18446744073709551615 0 0 0 = .ok 0 0 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073709551615 0 0 = .err 103079215104 := by decide -- token binary
example : run 3 true 0 1 0 0 = .err 8589934592 := by decide -- token binary
example : run 3 true 1 0 0 0 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800000000 1800000000 0 0 = .err 8589934592 := by decide -- token binary
example : run 3 true 1799999999 1800000000 0 0 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800000001 1800000000 0 0 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800604799 1800000000 0 0 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800604800 1800000000 0 0 = .ok 0 0 := by decide -- token binary
example : run 3 true 1800604801 1800000000 0 0 = .ok 0 0 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946815 0 0 = .ok 0 0 := by decide -- token binary
example : run 3 true 18446744073709551614 18446744073708946815 0 0 = .err 8589934592 := by decide -- token binary
example : run 3 true 18446744073708946815 18446744073708946815 0 0 = .err 8589934592 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946816 0 0 = .err 103079215104 := by decide -- token binary
example : run 3 true 0 18446744073708946816 0 0 = .err 103079215104 := by decide -- token binary
example : run 3 true 18446744073708946816 18446744073708946816 0 0 = .err 103079215104 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946814 0 0 = .ok 0 0 := by decide -- token binary
example : run 3 true 604799 0 0 0 = .err 8589934592 := by decide -- token binary
example : run 3 true 0 0 0 1 = .err 8589934592 := by decide -- token binary
example : run 3 true 0 18446744073709551615 0 1 = .err 103079215104 := by decide -- token binary
example : run 3 true 18446744073709551615 0 0 1 = .ok 0 1 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073709551615 0 1 = .err 103079215104 := by decide -- token binary
example : run 3 true 0 1 0 1 = .err 8589934592 := by decide -- token binary
example : run 3 true 1 0 0 1 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800000000 1800000000 0 1 = .err 8589934592 := by decide -- token binary
example : run 3 true 1799999999 1800000000 0 1 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800000001 1800000000 0 1 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800604799 1800000000 0 1 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800604800 1800000000 0 1 = .ok 0 1 := by decide -- token binary
example : run 3 true 1800604801 1800000000 0 1 = .ok 0 1 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946815 0 1 = .ok 0 1 := by decide -- token binary
example : run 3 true 18446744073709551614 18446744073708946815 0 1 = .err 8589934592 := by decide -- token binary
example : run 3 true 18446744073708946815 18446744073708946815 0 1 = .err 8589934592 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946816 0 1 = .err 103079215104 := by decide -- token binary
example : run 3 true 0 18446744073708946816 0 1 = .err 103079215104 := by decide -- token binary
example : run 3 true 18446744073708946816 18446744073708946816 0 1 = .err 103079215104 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946814 0 1 = .ok 0 1 := by decide -- token binary
example : run 3 true 604799 0 0 1 = .err 8589934592 := by decide -- token binary
example : run 3 true 0 0 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 0 18446744073709551615 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 18446744073709551615 0 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073709551615 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 0 1 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 1 0 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 1800000000 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 1799999999 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 1800000001 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 1800604799 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 1800604800 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 1800604801 1800000000 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946815 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 18446744073709551614 18446744073708946815 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 18446744073708946815 18446744073708946815 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946816 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 0 18446744073708946816 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 18446744073708946816 18446744073708946816 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946814 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 604799 0 1 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 0 0 1 1 = .err 8589934592 := by decide -- token binary
example : run 3 true 0 18446744073709551615 1 1 = .err 103079215104 := by decide -- token binary
example : run 3 true 18446744073709551615 0 1 1 = .ok 0 1 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073709551615 1 1 = .err 103079215104 := by decide -- token binary
example : run 3 true 0 1 1 1 = .err 8589934592 := by decide -- token binary
example : run 3 true 1 0 1 1 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800000000 1800000000 1 1 = .err 8589934592 := by decide -- token binary
example : run 3 true 1799999999 1800000000 1 1 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800000001 1800000000 1 1 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800604799 1800000000 1 1 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800604800 1800000000 1 1 = .ok 0 1 := by decide -- token binary
example : run 3 true 1800604801 1800000000 1 1 = .ok 0 1 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946815 1 1 = .ok 0 1 := by decide -- token binary
example : run 3 true 18446744073709551614 18446744073708946815 1 1 = .err 8589934592 := by decide -- token binary
example : run 3 true 18446744073708946815 18446744073708946815 1 1 = .err 8589934592 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946816 1 1 = .err 103079215104 := by decide -- token binary
example : run 3 true 0 18446744073708946816 1 1 = .err 103079215104 := by decide -- token binary
example : run 3 true 18446744073708946816 18446744073708946816 1 1 = .err 103079215104 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946814 1 1 = .ok 0 1 := by decide -- token binary
example : run 3 true 604799 0 1 1 = .err 8589934592 := by decide -- token binary
example : run 3 true 0 0 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 0 18446744073709551615 0 18446744073709551615 = .err 103079215104 := by decide -- token binary
example : run 3 true 18446744073709551615 0 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073709551615 0 18446744073709551615 = .err 103079215104 := by decide -- token binary
example : run 3 true 0 1 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 1 0 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800000000 1800000000 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 1799999999 1800000000 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800000001 1800000000 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800604799 1800000000 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800604800 1800000000 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 3 true 1800604801 1800000000 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946815 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 3 true 18446744073709551614 18446744073708946815 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 18446744073708946815 18446744073708946815 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946816 0 18446744073709551615 = .err 103079215104 := by decide -- token binary
example : run 3 true 0 18446744073708946816 0 18446744073709551615 = .err 103079215104 := by decide -- token binary
example : run 3 true 18446744073708946816 18446744073708946816 0 18446744073709551615 = .err 103079215104 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946814 0 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 3 true 604799 0 0 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 0 0 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 0 18446744073709551615 18446744073709551615 18446744073709551615 = .err 103079215104 := by decide -- token binary
example : run 3 true 18446744073709551615 0 18446744073709551615 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 = .err 103079215104 := by decide -- token binary
example : run 3 true 0 1 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 1 0 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800000000 1800000000 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 1799999999 1800000000 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800000001 1800000000 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800604799 1800000000 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800604800 1800000000 18446744073709551615 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 3 true 1800604801 1800000000 18446744073709551615 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 3 true 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551615 = .err 103079215104 := by decide -- token binary
example : run 3 true 0 18446744073708946816 18446744073709551615 18446744073709551615 = .err 103079215104 := by decide -- token binary
example : run 3 true 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551615 = .err 103079215104 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 3 true 604799 0 18446744073709551615 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 0 0 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 0 18446744073709551615 18446744073709551614 18446744073709551615 = .err 103079215104 := by decide -- token binary
example : run 3 true 18446744073709551615 0 18446744073709551614 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073709551615 18446744073709551614 18446744073709551615 = .err 103079215104 := by decide -- token binary
example : run 3 true 0 1 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 1 0 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800000000 1800000000 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 1799999999 1800000000 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800000001 1800000000 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800604799 1800000000 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800604800 1800000000 18446744073709551614 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 3 true 1800604801 1800000000 18446744073709551614 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946815 18446744073709551614 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 3 true 18446744073709551614 18446744073708946815 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 18446744073708946815 18446744073708946815 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946816 18446744073709551614 18446744073709551615 = .err 103079215104 := by decide -- token binary
example : run 3 true 0 18446744073708946816 18446744073709551614 18446744073709551615 = .err 103079215104 := by decide -- token binary
example : run 3 true 18446744073708946816 18446744073708946816 18446744073709551614 18446744073709551615 = .err 103079215104 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946814 18446744073709551614 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 3 true 604799 0 18446744073709551614 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 0 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 true 0 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 true 18446744073709551615 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 true 0 1 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 true 1 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 true 1800000000 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 true 1799999999 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 true 1800000001 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 true 1800604799 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 true 1800604800 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 true 1800604801 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 true 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 true 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 true 0 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 true 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 true 604799 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token binary
example : run 3 true 0 0 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 0 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 18446744073709551615 0 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 0 1 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 1 0 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 1800000000 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 1799999999 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 1800000001 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 1800604799 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 1800604800 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 1800604801 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 18446744073709551614 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 18446744073708946815 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 0 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 18446744073708946816 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946814 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 604799 0 18446744073709551615 0 = .err 25769803776 := by decide -- token binary
example : run 3 true 0 0 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 0 18446744073709551615 1 18446744073709551615 = .err 103079215104 := by decide -- token binary
example : run 3 true 18446744073709551615 0 1 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073709551615 1 18446744073709551615 = .err 103079215104 := by decide -- token binary
example : run 3 true 0 1 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 1 0 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800000000 1800000000 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 1799999999 1800000000 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800000001 1800000000 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800604799 1800000000 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800604800 1800000000 1 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 3 true 1800604801 1800000000 1 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946815 1 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 3 true 18446744073709551614 18446744073708946815 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 18446744073708946815 18446744073708946815 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946816 1 18446744073709551615 = .err 103079215104 := by decide -- token binary
example : run 3 true 0 18446744073708946816 1 18446744073709551615 = .err 103079215104 := by decide -- token binary
example : run 3 true 18446744073708946816 18446744073708946816 1 18446744073709551615 = .err 103079215104 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946814 1 18446744073709551615 = .ok 0 18446744073709551615 := by decide -- token binary
example : run 3 true 604799 0 1 18446744073709551615 = .err 8589934592 := by decide -- token binary
example : run 3 true 0 0 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 3 true 0 18446744073709551615 5000000 5000000 = .err 103079215104 := by decide -- token binary
example : run 3 true 18446744073709551615 0 5000000 5000000 = .ok 0 5000000 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073709551615 5000000 5000000 = .err 103079215104 := by decide -- token binary
example : run 3 true 0 1 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 3 true 1 0 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800000000 1800000000 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 3 true 1799999999 1800000000 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800000001 1800000000 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800604799 1800000000 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800604800 1800000000 5000000 5000000 = .ok 0 5000000 := by decide -- token binary
example : run 3 true 1800604801 1800000000 5000000 5000000 = .ok 0 5000000 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946815 5000000 5000000 = .ok 0 5000000 := by decide -- token binary
example : run 3 true 18446744073709551614 18446744073708946815 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 3 true 18446744073708946815 18446744073708946815 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946816 5000000 5000000 = .err 103079215104 := by decide -- token binary
example : run 3 true 0 18446744073708946816 5000000 5000000 = .err 103079215104 := by decide -- token binary
example : run 3 true 18446744073708946816 18446744073708946816 5000000 5000000 = .err 103079215104 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946814 5000000 5000000 = .ok 0 5000000 := by decide -- token binary
example : run 3 true 604799 0 5000000 5000000 = .err 8589934592 := by decide -- token binary
example : run 3 true 0 0 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 3 true 0 18446744073709551615 2000000 3000000 = .err 103079215104 := by decide -- token binary
example : run 3 true 18446744073709551615 0 2000000 3000000 = .ok 0 3000000 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073709551615 2000000 3000000 = .err 103079215104 := by decide -- token binary
example : run 3 true 0 1 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 3 true 1 0 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800000000 1800000000 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 3 true 1799999999 1800000000 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800000001 1800000000 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800604799 1800000000 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 3 true 1800604800 1800000000 2000000 3000000 = .ok 0 3000000 := by decide -- token binary
example : run 3 true 1800604801 1800000000 2000000 3000000 = .ok 0 3000000 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946815 2000000 3000000 = .ok 0 3000000 := by decide -- token binary
example : run 3 true 18446744073709551614 18446744073708946815 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 3 true 18446744073708946815 18446744073708946815 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946816 2000000 3000000 = .err 103079215104 := by decide -- token binary
example : run 3 true 0 18446744073708946816 2000000 3000000 = .err 103079215104 := by decide -- token binary
example : run 3 true 18446744073708946816 18446744073708946816 2000000 3000000 = .err 103079215104 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946814 2000000 3000000 = .ok 0 3000000 := by decide -- token binary
example : run 3 true 604799 0 2000000 3000000 = .err 8589934592 := by decide -- token binary
example : run 3 true 0 0 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 true 0 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 true 18446744073709551615 0 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 true 0 1 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 true 1 0 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 true 1800000000 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 true 1799999999 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 true 1800000001 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 true 1800604799 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 true 1800604800 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 true 1800604801 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 true 18446744073709551614 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 true 18446744073708946815 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 true 0 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 true 18446744073708946816 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 true 18446744073709551615 18446744073708946814 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 3 true 604799 0 3000001 3000000 = .err 25769803776 := by decide -- token binary
example : run 4 false 0 0 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 18446744073709551615 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 0 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073709551615 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 1 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1 0 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800000000 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1799999999 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800000001 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800604799 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800604800 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800604801 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946815 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551614 18446744073708946815 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073708946815 18446744073708946815 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946816 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 18446744073708946816 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073708946816 18446744073708946816 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946814 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 604799 0 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 0 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 18446744073709551615 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 0 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073709551615 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 1 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1 0 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800000000 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1799999999 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800000001 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800604799 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800604800 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800604801 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946815 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551614 18446744073708946815 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073708946815 18446744073708946815 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946816 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 18446744073708946816 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073708946816 18446744073708946816 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946814 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 604799 0 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 0 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 0 18446744073709551615 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 18446744073709551615 0 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073709551615 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 0 1 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 1 0 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 1800000000 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 1799999999 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 1800000001 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 1800604799 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 1800604800 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 1800604801 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946815 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 18446744073709551614 18446744073708946815 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 18446744073708946815 18446744073708946815 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946816 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 0 18446744073708946816 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 18446744073708946816 18446744073708946816 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946814 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 604799 0 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 0 0 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 18446744073709551615 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 0 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073709551615 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 1 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1 0 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800000000 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1799999999 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800000001 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800604799 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800604800 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800604801 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946815 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551614 18446744073708946815 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073708946815 18446744073708946815 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946816 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 18446744073708946816 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073708946816 18446744073708946816 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946814 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 604799 0 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 0 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 18446744073709551615 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 0 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073709551615 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 1 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1 0 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800000000 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1799999999 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800000001 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800604799 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800604800 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800604801 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551614 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073708946815 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073708946816 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946814 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 604799 0 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 18446744073709551615 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 1 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800000000 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1799999999 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800000001 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800604799 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800604800 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800604801 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 604799 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 18446744073709551615 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073709551615 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 1 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800000000 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1799999999 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800000001 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800604799 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800604800 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800604801 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551614 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073708946815 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073708946816 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946814 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 604799 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 0 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 18446744073709551615 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 0 1 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 1 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 1800000000 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 1799999999 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 1800000001 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 1800604799 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 1800604800 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 1800604801 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 0 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 604799 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 0 0 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 0 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 18446744073709551615 0 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 0 1 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 1 0 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 1800000000 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 1799999999 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 1800000001 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 1800604799 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 1800604800 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 1800604801 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 18446744073709551614 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 18446744073708946815 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 0 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 18446744073708946816 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946814 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 604799 0 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 0 0 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 18446744073709551615 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 0 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073709551615 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 1 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1 0 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800000000 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1799999999 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800000001 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800604799 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800604800 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800604801 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551614 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073708946815 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073708946816 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946814 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 604799 0 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 0 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 18446744073709551615 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 0 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073709551615 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 1 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1 0 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800000000 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1799999999 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800000001 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800604799 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800604800 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800604801 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551614 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073708946815 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073708946816 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946814 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 604799 0 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 0 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 18446744073709551615 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 0 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073709551615 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 1 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1 0 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800000000 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1799999999 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800000001 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800604799 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800604800 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 1800604801 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551614 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073708946815 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073708946816 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946814 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 604799 0 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 false 0 0 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 0 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 18446744073709551615 0 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 0 1 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 1 0 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 1800000000 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 1799999999 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 1800000001 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 1800604799 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 1800604800 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 1800604801 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 18446744073709551614 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 18446744073708946815 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 0 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 18446744073708946816 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 18446744073709551615 18446744073708946814 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 false 604799 0 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 0 0 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 18446744073709551615 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 0 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073709551615 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 1 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1 0 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800000000 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1799999999 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800000001 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800604799 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800604800 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800604801 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946815 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551614 18446744073708946815 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073708946815 18446744073708946815 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946816 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 18446744073708946816 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073708946816 18446744073708946816 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946814 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 604799 0 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 0 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 18446744073709551615 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 0 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073709551615 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 1 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1 0 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800000000 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1799999999 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800000001 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800604799 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800604800 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800604801 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946815 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551614 18446744073708946815 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073708946815 18446744073708946815 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946816 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 18446744073708946816 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073708946816 18446744073708946816 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946814 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 604799 0 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 0 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 0 18446744073709551615 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 18446744073709551615 0 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073709551615 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 0 1 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 1 0 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 1800000000 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 1799999999 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 1800000001 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 1800604799 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 1800604800 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 1800604801 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946815 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 18446744073709551614 18446744073708946815 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 18446744073708946815 18446744073708946815 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946816 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 0 18446744073708946816 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 18446744073708946816 18446744073708946816 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946814 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 604799 0 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 0 0 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 18446744073709551615 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 0 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073709551615 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 1 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1 0 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800000000 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1799999999 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800000001 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800604799 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800604800 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800604801 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946815 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551614 18446744073708946815 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073708946815 18446744073708946815 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946816 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 18446744073708946816 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073708946816 18446744073708946816 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946814 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 604799 0 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 0 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 18446744073709551615 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 0 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073709551615 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 1 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1 0 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800000000 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1799999999 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800000001 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800604799 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800604800 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800604801 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551614 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073708946815 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073708946816 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946814 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 604799 0 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 18446744073709551615 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 1 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800000000 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1799999999 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800000001 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800604799 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800604800 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800604801 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 604799 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 18446744073709551615 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073709551615 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 1 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800000000 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1799999999 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800000001 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800604799 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800604800 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800604801 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551614 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073708946815 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073708946816 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946814 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 604799 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 0 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 18446744073709551615 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 0 1 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 1 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 1800000000 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 1799999999 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 1800000001 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 1800604799 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 1800604800 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 1800604801 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 0 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 604799 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 0 0 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 0 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 18446744073709551615 0 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 0 1 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 1 0 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 1800000000 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 1799999999 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 1800000001 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 1800604799 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 1800604800 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 1800604801 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 18446744073709551614 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 18446744073708946815 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 0 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 18446744073708946816 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946814 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 604799 0 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 0 0 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 18446744073709551615 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 0 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073709551615 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 1 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1 0 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800000000 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1799999999 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800000001 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800604799 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800604800 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800604801 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551614 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073708946815 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073708946816 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946814 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 604799 0 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 0 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 18446744073709551615 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 0 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073709551615 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 1 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1 0 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800000000 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1799999999 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800000001 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800604799 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800604800 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800604801 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551614 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073708946815 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073708946816 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946814 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 604799 0 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 0 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 18446744073709551615 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 0 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073709551615 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 1 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1 0 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800000000 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1799999999 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800000001 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800604799 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800604800 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 1800604801 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551614 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073708946815 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073708946816 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946814 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 604799 0 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 4 true 0 0 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 0 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 18446744073709551615 0 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 0 1 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 1 0 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 1800000000 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 1799999999 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 1800000001 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 1800604799 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 1800604800 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 1800604801 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 18446744073709551614 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 18446744073708946815 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 0 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 18446744073708946816 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 18446744073709551615 18446744073708946814 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 4 true 604799 0 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 0 0 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 18446744073709551615 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 0 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073709551615 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 1 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1 0 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800000000 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1799999999 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800000001 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800604799 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800604800 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800604801 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946815 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551614 18446744073708946815 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073708946815 18446744073708946815 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946816 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 18446744073708946816 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073708946816 18446744073708946816 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946814 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 604799 0 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 0 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 18446744073709551615 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 0 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073709551615 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 1 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1 0 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800000000 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1799999999 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800000001 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800604799 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800604800 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800604801 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946815 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551614 18446744073708946815 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073708946815 18446744073708946815 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946816 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 18446744073708946816 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073708946816 18446744073708946816 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946814 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 604799 0 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 0 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 0 18446744073709551615 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 18446744073709551615 0 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073709551615 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 0 1 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 1 0 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 1800000000 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 1799999999 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 1800000001 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 1800604799 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 1800604800 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 1800604801 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946815 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 18446744073709551614 18446744073708946815 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 18446744073708946815 18446744073708946815 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946816 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 0 18446744073708946816 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 18446744073708946816 18446744073708946816 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946814 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 604799 0 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 0 0 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 18446744073709551615 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 0 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073709551615 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 1 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1 0 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800000000 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1799999999 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800000001 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800604799 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800604800 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800604801 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946815 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551614 18446744073708946815 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073708946815 18446744073708946815 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946816 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 18446744073708946816 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073708946816 18446744073708946816 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946814 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 604799 0 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 0 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 18446744073709551615 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 0 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073709551615 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 1 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1 0 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800000000 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1799999999 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800000001 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800604799 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800604800 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800604801 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551614 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073708946815 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073708946816 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946814 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 604799 0 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 18446744073709551615 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 1 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800000000 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1799999999 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800000001 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800604799 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800604800 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800604801 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 604799 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 18446744073709551615 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073709551615 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 1 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800000000 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1799999999 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800000001 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800604799 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800604800 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800604801 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551614 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073708946815 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073708946816 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946814 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 604799 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 0 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 18446744073709551615 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 0 1 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 1 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 1800000000 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 1799999999 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 1800000001 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 1800604799 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 1800604800 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 1800604801 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 0 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 604799 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 0 0 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 0 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 18446744073709551615 0 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 0 1 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 1 0 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 1800000000 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 1799999999 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 1800000001 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 1800604799 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 1800604800 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 1800604801 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 18446744073709551614 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 18446744073708946815 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 0 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 18446744073708946816 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946814 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 604799 0 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 0 0 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 18446744073709551615 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 0 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073709551615 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 1 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1 0 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800000000 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1799999999 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800000001 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800604799 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800604800 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800604801 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551614 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073708946815 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073708946816 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946814 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 604799 0 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 0 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 18446744073709551615 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 0 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073709551615 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 1 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1 0 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800000000 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1799999999 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800000001 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800604799 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800604800 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800604801 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551614 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073708946815 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073708946816 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946814 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 604799 0 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 0 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 18446744073709551615 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 0 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073709551615 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 1 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1 0 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800000000 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1799999999 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800000001 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800604799 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800604800 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 1800604801 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551614 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073708946815 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073708946816 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946814 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 604799 0 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 false 0 0 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 0 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 18446744073709551615 0 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 0 1 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 1 0 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 1800000000 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 1799999999 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 1800000001 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 1800604799 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 1800604800 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 1800604801 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 18446744073709551614 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 18446744073708946815 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 0 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 18446744073708946816 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 18446744073709551615 18446744073708946814 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 false 604799 0 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 0 0 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 18446744073709551615 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 0 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073709551615 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 1 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1 0 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800000000 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1799999999 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800000001 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800604799 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800604800 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800604801 1800000000 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946815 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551614 18446744073708946815 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073708946815 18446744073708946815 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946816 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 18446744073708946816 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073708946816 18446744073708946816 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946814 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 604799 0 0 0 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 0 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 18446744073709551615 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 0 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073709551615 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 1 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1 0 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800000000 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1799999999 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800000001 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800604799 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800604800 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800604801 1800000000 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946815 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551614 18446744073708946815 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073708946815 18446744073708946815 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946816 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 18446744073708946816 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073708946816 18446744073708946816 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946814 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 604799 0 0 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 0 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 0 18446744073709551615 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 18446744073709551615 0 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073709551615 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 0 1 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 1 0 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 1800000000 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 1799999999 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 1800000001 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 1800604799 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 1800604800 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 1800604801 1800000000 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946815 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 18446744073709551614 18446744073708946815 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 18446744073708946815 18446744073708946815 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946816 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 0 18446744073708946816 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 18446744073708946816 18446744073708946816 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946814 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 604799 0 1 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 0 0 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 18446744073709551615 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 0 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073709551615 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 1 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1 0 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800000000 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1799999999 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800000001 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800604799 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800604800 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800604801 1800000000 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946815 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551614 18446744073708946815 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073708946815 18446744073708946815 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946816 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 18446744073708946816 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073708946816 18446744073708946816 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946814 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 604799 0 1 1 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 0 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 18446744073709551615 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 0 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073709551615 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 1 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1 0 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800000000 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1799999999 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800000001 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800604799 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800604800 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800604801 1800000000 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551614 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073708946815 18446744073708946815 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073708946816 18446744073708946816 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946814 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 604799 0 0 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 18446744073709551615 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 1 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800000000 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1799999999 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800000001 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800604799 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800604800 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800604801 1800000000 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 604799 0 18446744073709551615 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 18446744073709551615 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073709551615 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 1 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800000000 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1799999999 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800000001 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800604799 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800604800 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800604801 1800000000 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551614 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073708946815 18446744073708946815 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073708946816 18446744073708946816 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946814 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 604799 0 18446744073709551614 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 0 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 18446744073709551615 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073709551615 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 0 1 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 1 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 1800000000 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 1799999999 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 1800000001 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 1800604799 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 1800604800 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 1800604801 1800000000 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 18446744073709551614 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 18446744073708946815 18446744073708946815 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 0 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 18446744073708946816 18446744073708946816 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946814 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 604799 0 18446744073709551615 18446744073709551614 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 0 0 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 0 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 18446744073709551615 0 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073709551615 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 0 1 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 1 0 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 1800000000 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 1799999999 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 1800000001 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 1800604799 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 1800604800 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 1800604801 1800000000 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 18446744073709551614 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 18446744073708946815 18446744073708946815 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 0 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 18446744073708946816 18446744073708946816 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946814 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 604799 0 18446744073709551615 0 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 0 0 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 18446744073709551615 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 0 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073709551615 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 1 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1 0 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800000000 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1799999999 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800000001 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800604799 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800604800 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800604801 1800000000 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551614 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073708946815 18446744073708946815 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073708946816 18446744073708946816 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946814 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 604799 0 1 18446744073709551615 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 0 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 18446744073709551615 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 0 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073709551615 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 1 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1 0 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800000000 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1799999999 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800000001 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800604799 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800604800 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800604801 1800000000 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551614 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073708946815 18446744073708946815 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073708946816 18446744073708946816 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946814 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 604799 0 5000000 5000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 0 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 18446744073709551615 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 0 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073709551615 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 1 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1 0 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800000000 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1799999999 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800000001 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800604799 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800604800 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 1800604801 1800000000 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551614 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073708946815 18446744073708946815 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073708946816 18446744073708946816 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946814 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 604799 0 2000000 3000000 = .err 12884901888 := by decide -- token lean-only
example : run 255 true 0 0 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 0 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 18446744073709551615 0 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073709551615 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 0 1 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 1 0 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 1800000000 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 1799999999 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 1800000001 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 1800604799 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 1800604800 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 1800604801 1800000000 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 18446744073709551614 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 18446744073708946815 18446744073708946815 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 0 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 18446744073708946816 18446744073708946816 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 18446744073709551615 18446744073708946814 3000001 3000000 = .err 25769803776 := by decide -- token lean-only
example : run 255 true 604799 0 3000001 3000000 = .err 25769803776 := by decide -- token lean-only

end PayoutDiffEdges
