-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Noventia
/-
  ProtectedTransfer.Mints: the list of mints the token program accepts in a create, each with a ceiling
  for one create in the mint's base units. Not audited. Local builds only until a devnet go.

  One mint list account, at a fixed program address (ProtectedTransfer/PauseIds.lean):
    seeds ["MINT" (4 bytes), token program id (32 bytes), bump], under the token program itself.

  Who may change it: the upgrade authority of the program (read from the program data account in the same
  call), and nobody else. The guardian of the pause has no instruction that takes this account.

  What reads it: `create` (op 0) and `create-delegated` (op 4), through `requireListed`. A mint that is
  not on the list fails with Custom(100); an amount above the mint's ceiling fails with Custom(3). A list
  account that was not made yet lists no mint, so every create fails until the authority writes it.
  Cancel, release and reclaim do not take the list account and have no input that depends on it: a vault
  of a mint that left the list pays out exactly as before.

    op 7 SetMintCap {rent:u64 at 8, cap:u64 at 16, mint:32 bytes at 24}
         accounts: upgrade authority (S,W), mint list (W), program data, system program
         cap > 0: the mint's entry gets this ceiling (an entry is added when the mint has none);
         cap = 0: the mint's entry is removed.
         `rent` is paid by the signer into the list account only when the account is made, on first use.

  Mint list layout (mSize = 336):
    [0..8] magic "NOVMINT1"   [8..16] padding   then 8 entries of 40 bytes: mint (32) | cap (u64)
  An entry is in use exactly when its cap is not 0.
-/
import LeanSVM
import ProtectedTransfer.Pause

open LeanSVM
open LeanSVM.CPI

namespace ProtectedTransfer.Mints

open ProtectedTransfer.PauseIds

abbrev mMagic     : UInt64 := 0x31544e494d564f4e -- "NOVMINT1" little-endian
abbrev mSlots     : UInt64 := 8
abbrev entrySize  : UInt64 := 40
abbrev offEntries : UInt64 := 16
abbrev offCap     : UInt64 := 32
abbrev mSize      : UInt64 := 336
/-- The first seed of the mint list account: "MINT" as a little-endian u32. -/
abbrev mintsTag   : UInt32 := 0x544e494d
/-- `ProgramError::Custom(3)`: the amount is above the ceiling (the same code as the SOL ceiling). -/
abbrev errAmountAboveMaximum : UInt64 := 3
/-- `ProgramError::Custom(100)`: the mint is not on the list. Far from the codes of the System and SPL Token
    programs, whose own Custom(4) a create by a delegate can meet. -/
abbrev errMintNotListed : UInt64 := 100

abbrev opSetMintCap : UInt8 := 7

/-! ## Pure rules (what the proofs are about) -/

/-- Is the mint on the list? `made`: the list account exists. `slot`: where the scan found the mint,
    `mSlots` when it found none. -/
def mintListed (made : Bool) (slot : UInt64) : Bool :=
  made && slot < mSlots

/-- Is the amount inside the mint's ceiling? -/
def withinCap (cap amount : UInt64) : Bool :=
  amount <= cap

/-- The entry a write goes to: the mint's own entry when it has one (`hit`), else the first free one. -/
def targetSlot (hit free : UInt64) : UInt64 :=
  if hit < mSlots then hit else free

/-- May this write go on? A removal (cap 0) needs the mint's own entry; any other write needs an entry
    inside the list. -/
def setCapAllowed (cap hit free : UInt64) : Bool :=
  if cap == 0 then hit < mSlots else targetSlot hit free < mSlots

/-! ## Helpers -/

@[inline] private def entryPtr (d : Ptr) (i : UInt64) : Ptr :=
  d + offEntries + i * entrySize

/-- Entry `i` is in use and holds the 32-byte key at `mint`. -/
@[noinline] private def slotHolds (d : Ptr) (i : UInt64) (mint : Ptr) : SolanaM Bool := do
  let e := entryPtr d i
  let cap ← loadU64 e offCap
  if cap == 0 then return false
  else pubkeyEq e mint

/-- Entry `i` is free. -/
@[noinline] private def slotFree (d : Ptr) (i : UInt64) : SolanaM Bool := do
  let cap ← loadU64 (entryPtr d i) offCap
  return cap == 0

/-- The entry that holds `mint`, or `mSlots` when no entry does. -/
@[noinline] private def findSlot (d mint : Ptr) : SolanaM UInt64 := do
  if (← slotHolds d 0 mint) then return 0
  if (← slotHolds d 1 mint) then return 1
  if (← slotHolds d 2 mint) then return 2
  if (← slotHolds d 3 mint) then return 3
  if (← slotHolds d 4 mint) then return 4
  if (← slotHolds d 5 mint) then return 5
  if (← slotHolds d 6 mint) then return 6
  if (← slotHolds d 7 mint) then return 7
  return mSlots

/-- The first free entry, or `mSlots` when the list is full. -/
@[noinline] private def findFree (d : Ptr) : SolanaM UInt64 := do
  if (← slotFree d 0) then return 0
  if (← slotFree d 1) then return 1
  if (← slotFree d 2) then return 2
  if (← slotFree d 3) then return 3
  if (← slotFree d 4) then return 4
  if (← slotFree d 5) then return 5
  if (← slotFree d 6) then return 6
  if (← slotFree d 7) then return 7
  return mSlots

/-- `k` is the mint list account of the token program. -/
@[noinline] private def listKeyOk (k : Ptr) : SolanaM Bool :=
  ProtectedTransfer.Pause.keyIs k TOKEN_MINTS_W0 TOKEN_MINTS_W1 TOKEN_MINTS_W2 TOKEN_MINTS_W3

/-- The list account as this program wrote it. -/
@[noinline] private def checkMade (list : AccountView) : SolanaM Unit := do
  SolanaM.require ((← AccountView.dataLen list) == mSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 list 0) == mMagic) Err.invalidAccountData

/-- Every token create calls this with the account that follows the pause account: the mint list of this
    program, the mint on it, and the amount inside the mint's ceiling. An account at that address that was
    not made yet is owned by the system program and lists nothing; nothing but this program can ever own
    that address. -/
@[noinline] def requireListed (list mint : AccountView) (progId : Ptr) (amount : UInt64) : SolanaM Unit := do
  AccountView.requireNonDup list
  SolanaM.require (← listKeyOk (AccountView.keyPtr list)) Err.invalidArgument
  let made ← pubkeyEq (AccountView.ownerPtr list) progId
  if made then
    checkMade list
    let d := AccountView.dataPtr list
    let slot ← findSlot d (AccountView.keyPtr mint)
    SolanaM.require (mintListed true slot) errMintNotListed
    let cap ← loadU64 (entryPtr d slot) offCap
    SolanaM.require (withinCap cap amount) errAmountAboveMaximum
  else
    SolanaM.fail errMintNotListed

/-- Make the list account on first use: fund it, then allocate and assign signed by its seeds, so the
    runtime itself proves the address. Only the upgrade authority reaches this. -/
@[noinline] private def make (payer list sysProg : AccountView) (progId : Ptr) (rent : UInt64) : SolanaM Unit := do
  AccountView.requireNonDup sysProg
  checkSystemProg sysProg
  SolanaM.require (← AccountView.isWritable payer) Err.invalidAccountData
  systemTransfer sysProg payer list rent
  SolanaM.require ((← AccountView.lamports list) > 0) Err.accountNotRentExempt
  systemAllocateSigned sysProg list mSize mintsTag progId TOKEN_MINTS_BUMP
  systemAssignSigned sysProg list progId mintsTag progId TOKEN_MINTS_BUMP
  storeU64 (AccountView.dataPtr list) 0 mMagic

/-! ## Instruction -/

/-- SetMintCap (op 7): the upgrade authority gives a mint a ceiling, or removes the mint with cap 0. -/
@[noinline] def setMintCap (who : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 56) Err.invalidInstructionData
  let rent ← loadU64 ixPtr 8
  let cap ← loadU64 ixPtr 16
  let mintKey := ixPtr + 24
  let list ← AccountView.nextCursor who
  let progData ← AccountView.nextCursor list
  let sysProg ← AccountView.nextCursor progData
  AccountView.requireNonDup who
  AccountView.requireNonDup list
  SolanaM.require (← AccountView.isSigner who) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable list) Err.invalidAccountData
  SolanaM.require (← listKeyOk (AccountView.keyPtr list)) Err.invalidArgument
  let made ← pubkeyEq (AccountView.ownerPtr list) progId
  if made then checkMade list
  let isAuth ← ProtectedTransfer.Pause.isUpgradeAuthority who progData true
  SolanaM.require isAuth Err.missingRequiredSignature
  -- all zero bytes name no mint
  SolanaM.require (!(← ProtectedTransfer.Pause.keyIs mintKey 0 0 0 0)) Err.invalidArgument
  if !made then make who list sysProg progId rent
  let d := AccountView.dataPtr list
  let hit ← findSlot d mintKey
  let free ← findFree d
  SolanaM.require (setCapAllowed cap hit free) Err.invalidArgument
  let e := entryPtr d (targetSlot hit free)
  if cap == 0 then
    storeU64 e 0 0
    storeU64 e 8 0
    storeU64 e 16 0
    storeU64 e 24 0
    storeU64 e offCap 0
  else
    pubkeyCopy e mintKey
    storeU64 e offCap cap

end ProtectedTransfer.Mints
