-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Noventia
/-
  ProtectedTransfer.Program — feasibility sketch for Noventia (devnet only, NOT audited, NOT deployed).

  A sender locks SOL in a per-transfer PDA vault for a short timer.
    op 0 Create  {nonce:u32, bump:u8, amount:u64, delay:u64, rent:u64}
         accounts: sender (S,W), vault (W), recipient, system program, pause account
         amount >= minAmount (1,000,000 lamports), else Custom(1)
         amount <= maxAmount (5,000,000,000 lamports), else Custom(3)
         new creates paused (ProtectedTransfer/Pause.lean), else Custom(2)
         vault = PDA([nonce_le4, sender, bump]) of this program. The PDA is *proven* by the
         runtime because Allocate/Assign are invoked with those signer seeds.
    op 1 Cancel  (only the sender, only before the timer ends) -> all lamports back to sender
         accounts: sender (S,W), vault (W)
    op 2 Release (anyone, only after the timer ends) -> amount to recipient, rent back to sender
         accounts: vault (W), recipient (W), sender (W)
    op 3 Reclaim (only the sender, only once releaseAt + 7 days has passed and nobody released)
         -> all lamports back to sender; accounts: sender (S,W), vault (W)
    op 5 SetPause, op 6 SetGuardian: the pause for new creates (ProtectedTransfer/Pause.lean).
         Cancel, release and reclaim do not read it.
  Declared id: the entrypoint first requires the runtime program id to equal the devnet id in
  ProtectedTransfer/DeclaredId.lean (`checkSolProgramId`), else IncorrectProgramId.
  Every account slot must be a non-duplicate entry (no aliasing is legitimate in any instruction).
  No key can move or hold a vault's funds: there is no fee and no admin over a vault. The one switch is
  the pause for new creates, held by the program's upgrade authority and a guardian it may name.

  Vault layout (vSize = 96 bytes):
    [0..8]   magic "NOVPTV01"   [8..40] sender   [40..72] recipient
    [72..80] amount (lamports)  [80..88] releaseAt (unix seconds)
    [88]     bump               [89..96] padding
-/
import LeanSVM
import ProtectedTransfer.DeclaredId
import ProtectedTransfer.Pause

open LeanSVM
open LeanSVM.CPI

namespace ProtectedTransfer

abbrev magic     : UInt64 := 0x3130565450564f4e -- "NOVPTV01" little-endian
abbrev vSize     : UInt64 := 96
abbrev offMagic  : UInt64 := 0
abbrev offSender : UInt64 := 8
abbrev offRecip  : UInt64 := 40
abbrev offAmount : UInt64 := 72
abbrev offRelAt  : UInt64 := 80
abbrev offBump   : UInt64 := 88
/-- Longest timer accepted: 1 day (the product wants minutes). -/
abbrev maxDelay  : UInt64 := 86400
/-- Grace period after `releaseAt` before the sender may reclaim an unreleased vault: 7 days. -/
abbrev reclaimDelay : UInt64 := 7 * 86400
/-- Smallest SOL `amount` `create` accepts: 1,000,000 lamports (0.001 SOL). It is above the rent-exempt
    minimum of a 0-byte account at every rate we know of: 890,880 at the legacy 6,960 lamports/byte rate
    (128 × 6,960), and 650,240 (mainnet-beta, and LiteSVM) and 329,600 (devnet) read via public RPC on
    2026-12-01. So a release to a brand-new recipient does not fail the runtime's rent check, as long as
    the rate is not raised above 7,812 lamports/byte. -/
abbrev minAmount : UInt64 := 1000000
/-- `ProgramError::Custom(1)`: `amount` is below `minAmount`. -/
abbrev errAmountBelowMinimum : UInt64 := 1
/-- Largest SOL `amount` `create` accepts: 5,000,000,000 lamports (5 SOL). A ceiling for the capped beta
    that also binds a transaction built by hand; the service's own limit per vault is lower and in US
    dollars. It is lifted by a later build. -/
abbrev maxAmount : UInt64 := 5000000000
/-- `ProgramError::Custom(3)`: `amount` is above `maxAmount`. -/
abbrev errAmountAboveMaximum : UInt64 := 3

abbrev opCreate  : UInt8 := 0
abbrev opCancel  : UInt8 := 1
abbrev opRelease : UInt8 := 2
abbrev opReclaim : UInt8 := 3

/-! ## Pure core (what the proofs are about). Every lamport the program moves comes from here. -/

/-- Decide a payout from a vault holding `vaultLamports`, of which `amount` is the transfer.
    Returns `(toRecipient, toSender)`. `senderOk` is "the sender's key matches the vault AND it signed". -/
def payoutStep (op : UInt8) (senderOk : Bool) (now releaseAt amount vaultLamports : UInt64) :
    SolanaM (UInt64 × UInt64) := do
  SolanaM.require (amount <= vaultLamports) Err.insufficientFunds
  if op == opCancel then
    SolanaM.require senderOk Err.missingRequiredSignature
    SolanaM.require (now < releaseAt) Err.invalidArgument
    return (0, vaultLamports)
  else if op == opRelease then
    SolanaM.require (now >= releaseAt) Err.invalidArgument
    return (amount, vaultLamports - amount)
  else if op == opReclaim then
    SolanaM.require senderOk Err.missingRequiredSignature
    let reclaimAt ← checkedAdd64 releaseAt reclaimDelay
    SolanaM.require (now >= reclaimAt) Err.invalidArgument
    return (0, vaultLamports)
  else
    SolanaM.fail Err.invalidInstructionData

/-! ## Helpers -/

@[inline] private def readUnixTime : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← getClock buf
  SolanaM.require (rc == 0) Err.unsupportedSysvar
  loadU64 buf 32 -- Clock.unix_timestamp (i64; positive on every real cluster)

/-- Add `amt` lamports to `acc` (re-reads the balance, so aliasing two credits is safe). -/
@[noinline] private def credit (acc : AccountView) (amt : UInt64) : SolanaM Unit := do
  let bal ← AccountView.lamports acc
  let nb ← checkedAdd64 bal amt
  AccountView.setLamports acc nb

/-- A live vault of this program. -/
@[noinline] private def checkVault (vault : AccountView) (progId : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup vault
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vault) == vSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 vault offMagic) == magic) Err.uninitializedAccount

/-- Empty the vault: pay out, zero the balance, wipe the magic so it can never be reused. -/
@[noinline] private def settle (vault toRecip toSender : AccountView) (op : UInt8) (senderOk : Bool) :
    SolanaM Unit := do
  let now ← readUnixTime
  let releaseAt ← AccountView.readDataU64 vault offRelAt
  let amount ← AccountView.readDataU64 vault offAmount
  let lam ← AccountView.lamports vault
  let (r, s) ← payoutStep op senderOk now releaseAt amount lam
  AccountView.writeDataU64 vault offMagic 0
  AccountView.setLamports vault 0
  credit toRecip r
  credit toSender s

/-! ## Instructions -/

@[noinline] def create (sender : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 32) Err.invalidInstructionData
  let vault ← AccountView.nextCursor sender
  let recip ← AccountView.nextCursor vault
  let sysProg ← AccountView.nextCursor recip
  let pause ← AccountView.nextCursor sysProg
  AccountView.requireNonDup sender
  AccountView.requireNonDup vault
  AccountView.requireNonDup recip
  AccountView.requireNonDup sysProg
  -- new creates only: no other instruction takes the pause account
  Pause.requireNotPaused pause progId false
  SolanaM.require (← AccountView.isSigner sender) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable sender) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr sender) (AccountView.keyPtr recip))) Err.invalidArgument
  -- the pause account's own seeds are ["PAUS", program id, bump]: no vault may be seeded by the program id
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr sender) progId)) Err.invalidArgument
  checkSystemProg sysProg
  let nonce ← loadU32 ixPtr 1
  let bump ← loadU8 ixPtr 5
  let amount ← loadU64 ixPtr 8
  let delay ← loadU64 ixPtr 16
  let rent ← loadU64 ixPtr 24
  SolanaM.require (amount > 0) Err.invalidArgument
  SolanaM.require (amount >= minAmount) errAmountBelowMinimum
  SolanaM.require (amount <= maxAmount) errAmountAboveMaximum
  SolanaM.require (delay > 0 && delay <= maxDelay) Err.invalidArgument
  let now ← readUnixTime
  let releaseAt ← checkedAdd64 now delay
  let total ← checkedAdd64 amount rent
  -- fund, then allocate + assign *signed by the PDA seeds*: the runtime rejects the CPI unless
  -- vault == PDA([nonce, sender, bump], this program), and Allocate fails on an existing account.
  systemTransfer sysProg sender vault total
  systemAllocateSigned sysProg vault vSize nonce (AccountView.keyPtr sender) bump
  systemAssignSigned sysProg vault progId nonce (AccountView.keyPtr sender) bump
  let d := AccountView.dataPtr vault
  storeU64 d offMagic magic
  pubkeyCopy (d + offSender) (AccountView.keyPtr sender)
  pubkeyCopy (d + offRecip) (AccountView.keyPtr recip)
  storeU64 d offAmount amount
  storeU64 d offRelAt releaseAt
  storeU8 d offBump bump

/-- Cancel (op 1, before the timer) and reclaim (op 3, after releaseAt + 7 days) share one handler:
    both pay everything to the stored sender and need the sender's signature; `payoutStep` decides. -/
@[noinline] def cancel (sender : AccountView) (progId : Ptr) (op : UInt8) : SolanaM Unit := do
  let vault ← AccountView.nextCursor sender
  AccountView.requireNonDup sender
  checkVault vault progId
  SolanaM.require (← AccountView.isWritable sender) Err.invalidAccountData
  let isSender ← pubkeyEq (AccountView.dataPtr vault + offSender) (AccountView.keyPtr sender)
  let signed ← AccountView.isSigner sender
  -- funds can only go to the account whose key is the stored sender (both outputs = sender)
  settle vault sender sender op (isSender && signed)

@[noinline] def release (vault : AccountView) (progId : Ptr) : SolanaM Unit := do
  let recip ← AccountView.nextCursor vault
  let sender ← AccountView.nextCursor recip
  checkVault vault progId
  AccountView.requireNonDup recip
  AccountView.requireNonDup sender
  SolanaM.require (← AccountView.isWritable recip) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable sender) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vault + offRecip) (AccountView.keyPtr recip)) Err.invalidArgument
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vault + offSender) (AccountView.keyPtr sender)) Err.invalidArgument
  settle vault recip sender opRelease false

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  -- declared id (ProtectedTransfer/DeclaredId.lean): any other runtime id fails with IncorrectProgramId
  DeclaredId.checkSolProgramId progId
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == opCreate then
    SolanaM.require (n >= 5) Err.notEnoughAccountKeys
    create a0 progId ix.ptr ix.len
  else if op == opCancel then
    SolanaM.require (n >= 2) Err.notEnoughAccountKeys
    cancel a0 progId opCancel
  else if op == opRelease then
    SolanaM.require (n >= 3) Err.notEnoughAccountKeys
    release a0 progId
  else if op == opReclaim then
    SolanaM.require (n >= 2) Err.notEnoughAccountKeys
    cancel a0 progId opReclaim
  else if op == Pause.opSetPause then
    SolanaM.require (n >= 4) Err.notEnoughAccountKeys
    Pause.setPause a0 progId ix.ptr ix.len false
  else if op == Pause.opSetGuardian then
    SolanaM.require (n >= 4) Err.notEnoughAccountKeys
    Pause.setGuardian a0 progId ix.ptr ix.len false
  else
    SolanaM.fail Err.invalidInstructionData

end ProtectedTransfer
