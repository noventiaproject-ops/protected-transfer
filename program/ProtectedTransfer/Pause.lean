-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Noventia
/-
  ProtectedTransfer.Pause: a pause for new creates only. Not audited. Local builds only until a devnet go.

  One pause account per program, at a fixed program address (ProtectedTransfer/PauseIds.lean):
    seeds ["PAUS" (4 bytes), program id (32 bytes), bump], under the program itself.

  Who may change it:
    the upgrade authority of the program (read from the program data account in the same call)
      may pause, resume and name a guardian;
    the guardian (one key the upgrade authority names, or none) may pause and nothing else.
  So a pause is one signature from either key, and a resume always needs the upgrade authority.
  A stolen guardian key can stop new creates until the upgrade authority resumes. It moves no funds.

  What reads it: `create` (op 0) and, in the token program, `create-delegated` (op 4), through
  `requireNotPaused`. Cancel, release and reclaim do not take the pause account and have no input that
  depends on it: a paused program pays out exactly as before.

    op 5 SetPause    {flag:u8 at 1 (1 pause, 0 resume), rent:u64 at 8}
         accounts: signer (S,W), pause account (W), program data, system program
    op 6 SetGuardian {rent:u64 at 8, guardian:32 bytes at 16 (all zero: no guardian)}
         accounts: upgrade authority (S,W), pause account (W), program data, system program
         `rent` is paid by the signer into the pause account only when the account is made, on first use.

  Pause account layout (pSize = 48):
    [0..8] magic "NOVPAUS1"   [8] paused (0 or 1)   [9..16] padding   [16..48] guardian
  An account that was not made yet reads as not paused.
-/
import LeanSVM
import ProtectedTransfer.PauseIds

open LeanSVM
open LeanSVM.CPI

namespace ProtectedTransfer.Pause

open ProtectedTransfer.PauseIds

abbrev pMagic      : UInt64 := 0x3153554150564f4e -- "NOVPAUS1" little-endian
abbrev pSize       : UInt64 := 48
abbrev offPMagic   : UInt64 := 0
abbrev offPaused   : UInt64 := 8
abbrev offGuardian : UInt64 := 16
/-- The first seed of the pause account: "PAUS" as a little-endian u32. -/
abbrev pauseTag    : UInt32 := 0x53554150
/-- `ProgramError::Custom(2)`: new creates are paused. -/
abbrev errCreatesPaused : UInt64 := 2

abbrev opSetPause    : UInt8 := 5
abbrev opSetGuardian : UInt8 := 6

/-! ## Pure rules (what the proofs are about) -/

/-- May a create go on? `made`: the pause account exists. A flag of 0 is the only value that lets it. -/
def createAllowed (made : Bool) (paused : UInt8) : Bool :=
  !made || paused == 0

/-- May this signer write `flag`? The upgrade authority writes 0 or 1; the guardian writes 1 only. -/
def setPauseAllowed (flag : UInt8) (isAuthority isGuardian : Bool) : Bool :=
  if flag == 1 then isAuthority || isGuardian
  else if flag == 0 then isAuthority
  else false

/-! ## Helpers -/

@[inline] private def keyIs (k : Ptr) (w0 w1 w2 w3 : UInt64) : SolanaM Bool := do
  let a ← loadU64 k 0
  let b ← loadU64 k 8
  let c ← loadU64 k 16
  let d ← loadU64 k 24
  return a == w0 && b == w1 && c == w2 && d == w3

/-- `k` is the pause account of this program (`tok`: the token program). -/
@[noinline] private def pauseKeyOk (k : Ptr) (tok : Bool) : SolanaM Bool :=
  if tok then keyIs k TOKEN_PAUSE_W0 TOKEN_PAUSE_W1 TOKEN_PAUSE_W2 TOKEN_PAUSE_W3
  else keyIs k SOL_PAUSE_W0 SOL_PAUSE_W1 SOL_PAUSE_W2 SOL_PAUSE_W3

/-- `k` is the program data account of this program. -/
@[noinline] private def dataKeyOk (k : Ptr) (tok : Bool) : SolanaM Bool :=
  if tok then keyIs k TOKEN_DATA_W0 TOKEN_DATA_W1 TOKEN_DATA_W2 TOKEN_DATA_W3
  else keyIs k SOL_DATA_W0 SOL_DATA_W1 SOL_DATA_W2 SOL_DATA_W3

@[inline] private def bumpOf (tok : Bool) : UInt8 :=
  if tok then TOKEN_PAUSE_BUMP else SOL_PAUSE_BUMP

/-- The pause account as this program wrote it. -/
@[noinline] private def checkMade (pause : AccountView) : SolanaM Unit := do
  SolanaM.require ((← AccountView.dataLen pause) == pSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 pause offPMagic) == pMagic) Err.invalidAccountData

/-- Every create calls this with the account that follows its own: the pause account of this program,
    and no pause set. An account at that address that was not made yet is owned by the system program
    and reads as not paused; nothing but this program can ever own that address. -/
@[noinline] def requireNotPaused (pause : AccountView) (progId : Ptr) (tok : Bool) : SolanaM Unit := do
  AccountView.requireNonDup pause
  SolanaM.require (← pauseKeyOk (AccountView.keyPtr pause) tok) Err.invalidArgument
  let made ← pubkeyEq (AccountView.ownerPtr pause) progId
  if made then
    checkMade pause
    let paused ← AccountView.readDataU8 pause offPaused
    SolanaM.require (createAllowed true paused) errCreatesPaused
  else
    return ()

/-- `who` is the upgrade authority of this program, read from its program data account:
    `UpgradeableLoaderState::ProgramData` is [3u32][slot u64][option tag u8][authority 32 bytes].
    A program with no upgrade authority has nobody here. -/
@[noinline] private def isUpgradeAuthority (who progData : AccountView) (tok : Bool) : SolanaM Bool := do
  AccountView.requireNonDup progData
  SolanaM.require (← dataKeyOk (AccountView.keyPtr progData) tok) Err.invalidArgument
  SolanaM.require (← keyIs (AccountView.ownerPtr progData) LOADER_W0 LOADER_W1 LOADER_W2 LOADER_W3) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen progData) >= 45) Err.invalidAccountData
  let d := AccountView.dataPtr progData
  SolanaM.require ((← loadU32 d 0) == 3) Err.invalidAccountData
  let some ← loadU8 d 12
  if some == 1 then pubkeyEq (d + 13) (AccountView.keyPtr who)
  else return false

/-- `who` is the guardian written in a made pause account; all zero bytes name nobody. -/
@[noinline] private def isGuardian (who pause : AccountView) : SolanaM Bool := do
  let g := AccountView.dataPtr pause + offGuardian
  let none ← keyIs g 0 0 0 0
  if none then return false
  else pubkeyEq g (AccountView.keyPtr who)

/-- Make the pause account on first use: fund it, then allocate and assign signed by its seeds, so the
    runtime itself proves the address. Only the upgrade authority reaches this branch. -/
@[noinline] private def make (payer pause sysProg : AccountView) (progId : Ptr) (tok : Bool) (rent : UInt64) :
    SolanaM Unit := do
  AccountView.requireNonDup sysProg
  checkSystemProg sysProg
  SolanaM.require (← AccountView.isWritable payer) Err.invalidAccountData
  systemTransfer sysProg payer pause rent
  SolanaM.require ((← AccountView.lamports pause) > 0) Err.accountNotRentExempt
  systemAllocateSigned sysProg pause pSize pauseTag progId (bumpOf tok)
  systemAssignSigned sysProg pause progId pauseTag progId (bumpOf tok)
  storeU64 (AccountView.dataPtr pause) offPMagic pMagic

/-- The accounts every pause instruction starts with, checked: returns (pause, program data, system program, made). -/
@[noinline] private def openPause (who : AccountView) (progId : Ptr) (tok : Bool) :
    SolanaM (AccountView × AccountView × AccountView × Bool) := do
  let pause ← AccountView.nextCursor who
  let progData ← AccountView.nextCursor pause
  let sysProg ← AccountView.nextCursor progData
  AccountView.requireNonDup who
  AccountView.requireNonDup pause
  SolanaM.require (← AccountView.isSigner who) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable pause) Err.invalidAccountData
  SolanaM.require (← pauseKeyOk (AccountView.keyPtr pause) tok) Err.invalidArgument
  let made ← pubkeyEq (AccountView.ownerPtr pause) progId
  if made then checkMade pause
  return (pause, progData, sysProg, made)

/-! ## Instructions -/

/-- SetPause (op 5). -/
@[noinline] def setPause (who : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) (tok : Bool) : SolanaM Unit := do
  SolanaM.require (ixLen >= 16) Err.invalidInstructionData
  let flag ← loadU8 ixPtr 1
  let rent ← loadU64 ixPtr 8
  let (pause, progData, sysProg, made) ← openPause who progId tok
  let isAuth ← isUpgradeAuthority who progData tok
  let isGuard ← if made then isGuardian who pause else pure false
  SolanaM.require (setPauseAllowed flag isAuth isGuard) Err.missingRequiredSignature
  if !made then make who pause sysProg progId tok rent
  AccountView.writeDataU8 pause offPaused flag

/-- SetGuardian (op 6): the upgrade authority names the one key that may also pause, or none. -/
@[noinline] def setGuardian (who : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) (tok : Bool) : SolanaM Unit := do
  SolanaM.require (ixLen >= 48) Err.invalidInstructionData
  let rent ← loadU64 ixPtr 8
  let (pause, progData, sysProg, made) ← openPause who progId tok
  let isAuth ← isUpgradeAuthority who progData tok
  SolanaM.require isAuth Err.missingRequiredSignature
  if !made then make who pause sysProg progId tok rent
  pubkeyCopy (AccountView.dataPtr pause + offGuardian) (ixPtr + 16)

end ProtectedTransfer.Pause
