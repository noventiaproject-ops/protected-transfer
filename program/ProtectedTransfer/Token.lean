-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Noventia
/-
  ProtectedTransfer.Token — the same protected transfer for an SPL token (e.g. devnet USDC),
  using lean-svm's `tokenTransferChecked` / `tokenTransferCheckedSigned` CPIs (LeanSVM/CPI.lean).
  Classic SPL Token only (`TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`); Token-2022 is rejected by
  `checkTokenProg` and by the token-account owner checks. Not audited. Runs on devnet.

  Cancel and release both end with: pay tokens out (cancel: all to the sender's token account;
  release: all to the recipient's token account), then `CloseAccount` on the vault token account
  signed by the state PDA with the stored sender as destination (its rent goes back to the sender),
  then the state account is emptied into the sender as well.
  Tokens someone pushes into the vault on top of `amount` follow the vault balance: on cancel they
  go to the sender, on release to the recipient (so a donation can never block the close).

    op 0 Create  {nonce:u32, bump:u8, amount:u64, delay:u64, rent:u64}
         accounts: sender (S,W), state (W), recipient, mint, senderToken (W), vaultToken (W),
                   system program, token program, pause account, mint list
         new creates paused (ProtectedTransfer/Pause.lean): Custom(2)
         mint not on the list (ProtectedTransfer/Mints.lean): Custom(100); amount above the mint's
         ceiling: Custom(3)
         state = PDA([nonce_le4, sender, bump]); vaultToken must be an initialized token account of
         `mint`, owned by `state`, empty, no delegate, no close authority (client creates it first,
         e.g. as the ATA of `state`).
    op 4 CreateDelegated  same data as op 0
         accounts: authority (S,W), owner, state (W), recipient, mint, ownerToken (W), vaultToken (W),
                   system program, token program, pause account, mint list
         The authority is an SPL delegate on `ownerToken` (a token account of `mint` held by `owner`).
         It signs, pays the state rent and authorises the token transfer; the token program checks
         the delegation and its remaining amount. The state records `owner` as the sender and
         state = PDA([nonce_le4, owner, bump]), so cancel and reclaim belong to the owner, the refund
         goes to a token account held by the owner, and the rent of both accounts goes to the owner
         when the vault closes. The authority has no right over the vault after create.
    op 1 Cancel  accounts: sender (S,W), state (W), mint, vaultToken (W), senderToken (W), token program
    op 2 Release accounts: state (W), mint, vaultToken (W), recipientToken (W), sender (W), token program
    op 3 Reclaim same accounts as Cancel; only the sender, only once releaseAt + 7 days has passed
         (e.g. the recipient's token account is frozen so release keeps failing)
    op 5 SetPause, op 6 SetGuardian: the pause for new creates (ProtectedTransfer/Pause.lean).
         Cancel, release and reclaim do not read it.
    op 7 SetMintCap: the upgrade authority lists a mint with a ceiling for one create, in the mint's
         base units, or removes it (ProtectedTransfer/Mints.lean). Cancel, release and reclaim do
         not read the list.
  Declared id: the entrypoint first requires the runtime program id to equal the devnet id in
  ProtectedTransfer/DeclaredId.lean (`checkTokenProgramId`), else IncorrectProgramId.
  Every account slot must be a non-duplicate entry: no instruction has a legitimate alias.

  State layout (tSize = 168): magic | sender | recipient | mint | vaultToken | amount | releaseAt | bump | decimals | nonce
-/
import LeanSVM
import ProtectedTransfer.Program
import ProtectedTransfer.Mints

open LeanSVM
open LeanSVM.CPI

namespace ProtectedTransfer.Token

abbrev magic     : UInt64 := 0x3130544b54504f4e -- "NOPTKT01"
abbrev tSize     : UInt64 := 168
abbrev offMagic  : UInt64 := 0
abbrev offSender : UInt64 := 8
abbrev offRecip  : UInt64 := 40
abbrev offMint   : UInt64 := 72
abbrev offVault  : UInt64 := 104
abbrev offAmount : UInt64 := 136
abbrev offRelAt  : UInt64 := 144
abbrev offBump   : UInt64 := 152
abbrev offDec    : UInt64 := 153
abbrev offNonce  : UInt64 := 156

abbrev opCreateDelegated : UInt8 := 4

-- SPL token account layout
abbrev taMint : UInt64 := 0
abbrev taOwner : UInt64 := 32
abbrev taAmount : UInt64 := 64
abbrev taDelegateTag : UInt64 := 72
abbrev taState : UInt64 := 108
abbrev taNativeTag : UInt64 := 109
abbrev taCloseTag : UInt64 := 129

@[inline] private def readUnixTime : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← getClock buf
  SolanaM.require (rc == 0) Err.unsupportedSysvar
  loadU64 buf 32

/-- An initialized SPL token account of `mint` held by `owner` (key pointer), of the pinned token program. -/
@[noinline] private def checkTokenAccount (ta mint : AccountView) (ownerKey : Ptr) (tokProg : AccountView) :
    SolanaM Unit := do
  AccountView.requireNonDup ta
  SolanaM.require (← AccountView.isWritable ta) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr ta) (AccountView.keyPtr tokProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen ta) == 165) Err.invalidAccountData
  let d := AccountView.dataPtr ta
  SolanaM.require (← pubkeyEq (d + taMint) (AccountView.keyPtr mint)) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (d + taOwner) ownerKey) Err.invalidAccountData
  SolanaM.require ((← loadU8 d taState) == 1) Err.invalidAccountData

@[noinline] private def checkState (st : AccountView) (progId : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup st
  SolanaM.require (← AccountView.isWritable st) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr st) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen st) == tSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 st offMagic) == magic) Err.uninitializedAccount

/-- The step of every create that records the vault's sender: the 32-byte key at `ownerKey` is copied into
    the sender field of the state data at `d`. It runs last, so no later write of create touches the field.
    `Verify.recordSender_records_owner` states what it leaves in memory. -/
@[noinline] def recordSender (d ownerKey : Ptr) : SolanaM Unit :=
  pubkeyCopy (d + offSender) ownerKey

/-- Shared create. `authority` signs, pays the state rent and authorises the token transfer.
    `owner` holds the source token account, seeds the state PDA and is recorded as the sender.
    Op 0 passes the same account for both; op 4 passes the delegate and the owner. -/
@[noinline] private def createCore (authority owner st : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  SolanaM.require (ixLen >= 32) Err.invalidInstructionData
  let recip ← AccountView.nextCursor st
  let mint ← AccountView.nextCursor recip
  let senderTa ← AccountView.nextCursor mint
  let vaultTa ← AccountView.nextCursor senderTa
  let sysProg ← AccountView.nextCursor vaultTa
  let tokProg ← AccountView.nextCursor sysProg
  let pause ← AccountView.nextCursor tokProg
  let mints ← AccountView.nextCursor pause
  AccountView.requireNonDup authority
  AccountView.requireNonDup owner
  AccountView.requireNonDup st
  AccountView.requireNonDup recip
  AccountView.requireNonDup mint
  AccountView.requireNonDup senderTa
  AccountView.requireNonDup vaultTa
  AccountView.requireNonDup sysProg
  AccountView.requireNonDup tokProg
  -- new creates only: no other instruction takes the pause account
  ProtectedTransfer.Pause.requireNotPaused pause progId true
  -- the pause account's own seeds are ["PAUS", program id, bump]: no vault may be seeded by the program id
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr owner) progId)) Err.invalidArgument
  SolanaM.require (← AccountView.isSigner authority) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable authority) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable st) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr owner) (AccountView.keyPtr recip))) Err.invalidArgument
  checkSystemProg sysProg
  checkTokenProg tokProg
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mint) (AccountView.keyPtr tokProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mint) == 82) Err.invalidAccountData
  let dec ← AccountView.readDataU8 mint 44
  -- the source token account is held by `owner`, whoever signs
  checkTokenAccount senderTa mint (AccountView.keyPtr owner) tokProg
  checkTokenAccount vaultTa mint (AccountView.keyPtr st) tokProg
  let vd := AccountView.dataPtr vaultTa
  SolanaM.require ((← loadU64 vd taAmount) == 0) Err.invalidAccountData
  SolanaM.require ((← loadU32 vd taDelegateTag) == 0) Err.invalidAccountData
  SolanaM.require ((← loadU32 vd taCloseTag) == 0) Err.invalidAccountData
  SolanaM.require ((← loadU32 vd taNativeTag) == 0) Err.invalidAccountData -- no wrapped-SOL vaults
  let nonce ← loadU32 ixPtr 1
  let bump ← loadU8 ixPtr 5
  let amount ← loadU64 ixPtr 8
  let delay ← loadU64 ixPtr 16
  let rent ← loadU64 ixPtr 24
  SolanaM.require (amount > 0) Err.invalidArgument
  SolanaM.require (delay > 0 && delay <= maxDelay) Err.invalidArgument
  -- new creates only: the mint is on the list and the amount is inside its ceiling
  ProtectedTransfer.Mints.requireListed mints mint progId amount
  let now ← readUnixTime
  let releaseAt ← checkedAdd64 now delay
  systemTransfer sysProg authority st rent
  SolanaM.require ((← AccountView.lamports st) > 0) Err.accountNotRentExempt -- 0 lamports: the runtime would drop the state and strand the tokens
  systemAllocateSigned sysProg st tSize nonce (AccountView.keyPtr owner) bump
  systemAssignSigned sysProg st progId nonce (AccountView.keyPtr owner) bump
  -- authorised by the signer flag of `authority`: the owner of `senderTa` (op 0) or its SPL delegate (op 4)
  tokenTransferChecked tokProg senderTa mint vaultTa authority amount dec
  let d := AccountView.dataPtr st
  storeU64 d offMagic magic
  pubkeyCopy (d + offRecip) (AccountView.keyPtr recip)
  pubkeyCopy (d + offMint) (AccountView.keyPtr mint)
  pubkeyCopy (d + offVault) (AccountView.keyPtr vaultTa)
  storeU64 d offAmount amount
  storeU64 d offRelAt releaseAt
  storeU8 d offBump bump
  storeU8 d offDec dec
  storeU32 d offNonce nonce
  recordSender d (AccountView.keyPtr owner)

/-- Create (op 0): the sender signs and is the owner of the source token account. -/
@[noinline] def create (sender : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  let st ← AccountView.nextCursor sender
  createCore sender sender st progId ixPtr ixLen

/-- CreateDelegated (op 4): `authority` signs as an SPL delegate; the account after it is the owner,
    which does not sign and is recorded as the sender. -/
@[noinline] def createDelegated (authority : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  let owner ← AccountView.nextCursor authority
  let st ← AccountView.nextCursor owner
  createCore authority owner st progId ixPtr ixLen

/-- Pay out `amt` from the vault token account to `dest`, signed by the state PDA
    (seeds `[nonce, stored sender, bump]` read back from the state account). -/
@[noinline] private def payTokens (st mint vaultTa dest tokProg : AccountView) (amt : UInt64) : SolanaM Unit := do
  if amt == 0 then return ()
  let d := AccountView.dataPtr st
  let bump ← loadU8 d offBump
  let dec ← loadU8 d offDec
  let nonce ← loadU32 d offNonce
  tokenTransferCheckedSigned tokProg vaultTa mint dest st amt dec nonce (d + offSender) bump

/-- SPL Token `CloseAccount` (opcode 9): accounts `[account (W), destination (W), owner (S)]`,
    signed by the state PDA with seeds `[nonce u32 LE, stored sender, bump]` read from the state.
    The token program itself requires the balance to be zero and `owner` to be the account's owner. -/
@[noinline] private def closeVaultToken (st vaultTa dest tokProg : AccountView) : SolanaM Unit := do
  let d := AccountView.dataPtr st
  let bump ← loadU8 d offBump
  let nonce ← loadU32 d offNonce
  -- 40 ix + 48 metas + 168 infos + 8 data + 8 seed buf + 48 seeds + 16 signers = 336
  let buf ← stackAlloc 336
  let metas := buf + 40
  let infos := buf + 88
  let data := buf + 256
  let seedBuf := buf + 264
  let seedsArr := buf + 272
  let signersArr := buf + 320
  storeU8 data 0 9
  writeMeta metas vaultTa 1 0
  writeMeta (metas + 16) dest 1 0
  writeMeta (metas + 32) st 0 1
  writeAccountInfo infos vaultTa
  writeAccountInfo (infos + 56) dest
  writeAccountInfo (infos + 112) st
  writeInstruction buf (AccountView.keyPtr tokProg) metas 3 data 1
  storeU32 seedBuf 0 nonce
  storeU8 seedBuf 4 bump
  storeU64 seedsArr 0 seedBuf
  storeU64 seedsArr 8 4
  storeU64 seedsArr 16 (d + offSender)
  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (seedBuf + 4)
  storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  let rc ← sysInvokeSignedC buf infos 3 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Shared settle: checks the stored mint / vault / sender, decides with the proven `payoutStep`,
    pays tokens, closes the vault token account (rent to sender), then empties the state account
    into the sender. -/
@[noinline] private def settle (st mint vaultTa toRecip toSender senderAcc tokProg : AccountView)
    (op : UInt8) (senderOk : Bool) : SolanaM Unit := do
  checkTokenProg tokProg
  let d := AccountView.dataPtr st
  SolanaM.require (← pubkeyEq (d + offMint) (AccountView.keyPtr mint)) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (d + offVault) (AccountView.keyPtr vaultTa)) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (d + offSender) (AccountView.keyPtr senderAcc)) Err.invalidArgument
  let now ← readUnixTime
  let releaseAt ← loadU64 d offRelAt
  let amount ← loadU64 d offAmount
  let bal ← loadU64 (AccountView.dataPtr vaultTa) taAmount
  let (r, s) ← payoutStep op senderOk now releaseAt amount bal
  payTokens st mint vaultTa toRecip tokProg r
  payTokens st mint vaultTa toSender tokProg s
  -- r + s = vault balance (Verify.payout_drains_vault), so the vault token account is now empty
  -- and CloseAccount can succeed; its rent lamports go to the stored sender (checked above).
  closeVaultToken st vaultTa senderAcc tokProg
  storeU64 d offMagic 0
  let lam ← AccountView.lamports st
  AccountView.setLamports st 0
  let sb ← AccountView.lamports senderAcc
  AccountView.setLamports senderAcc (← checkedAdd64 sb lam)

/-- Cancel (op 1) and reclaim (op 3) share one handler; `payoutStep` enforces the timing. -/
@[noinline] def cancel (sender : AccountView) (progId : Ptr) (op : UInt8) : SolanaM Unit := do
  let st ← AccountView.nextCursor sender
  let mint ← AccountView.nextCursor st
  let vaultTa ← AccountView.nextCursor mint
  let senderTa ← AccountView.nextCursor vaultTa
  let tokProg ← AccountView.nextCursor senderTa
  AccountView.requireNonDup sender
  AccountView.requireNonDup mint
  AccountView.requireNonDup vaultTa
  AccountView.requireNonDup senderTa
  AccountView.requireNonDup tokProg
  checkState st progId
  SolanaM.require (← AccountView.isWritable sender) Err.invalidAccountData
  let d := AccountView.dataPtr st
  -- the refund can only land in a token account owned by the stored sender
  checkTokenAccount senderTa mint (d + offSender) tokProg
  let isSender ← pubkeyEq (d + offSender) (AccountView.keyPtr sender)
  let signed ← AccountView.isSigner sender
  settle st mint vaultTa senderTa senderTa sender tokProg op (isSender && signed)

@[noinline] def release (st : AccountView) (progId : Ptr) : SolanaM Unit := do
  let mint ← AccountView.nextCursor st
  let vaultTa ← AccountView.nextCursor mint
  let recipTa ← AccountView.nextCursor vaultTa
  let sender ← AccountView.nextCursor recipTa
  let tokProg ← AccountView.nextCursor sender
  checkState st progId
  AccountView.requireNonDup mint
  AccountView.requireNonDup vaultTa
  AccountView.requireNonDup recipTa
  AccountView.requireNonDup sender
  AccountView.requireNonDup tokProg
  SolanaM.require (← AccountView.isWritable sender) Err.invalidAccountData
  let d := AccountView.dataPtr st
  -- the payment can only land in a token account owned by the stored recipient
  checkTokenAccount recipTa mint (d + offRecip) tokProg
  -- release never pays the sender tokens (toSender = vault balance - amount, normally 0)
  settle st mint vaultTa recipTa recipTa sender tokProg opRelease false

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  -- declared id (ProtectedTransfer/DeclaredId.lean): any other runtime id fails with IncorrectProgramId
  ProtectedTransfer.DeclaredId.checkTokenProgramId progId
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == opCreate then
    SolanaM.require (n >= 10) Err.notEnoughAccountKeys
    create a0 progId ix.ptr ix.len
  else if op == opCancel then
    SolanaM.require (n >= 6) Err.notEnoughAccountKeys
    cancel a0 progId opCancel
  else if op == opRelease then
    SolanaM.require (n >= 6) Err.notEnoughAccountKeys
    release a0 progId
  else if op == opReclaim then
    SolanaM.require (n >= 6) Err.notEnoughAccountKeys
    cancel a0 progId opReclaim
  else if op == opCreateDelegated then
    SolanaM.require (n >= 11) Err.notEnoughAccountKeys
    createDelegated a0 progId ix.ptr ix.len
  else if op == ProtectedTransfer.Pause.opSetPause then
    SolanaM.require (n >= 4) Err.notEnoughAccountKeys
    ProtectedTransfer.Pause.setPause a0 progId ix.ptr ix.len true
  else if op == ProtectedTransfer.Pause.opSetGuardian then
    SolanaM.require (n >= 4) Err.notEnoughAccountKeys
    ProtectedTransfer.Pause.setGuardian a0 progId ix.ptr ix.len true
  else if op == ProtectedTransfer.Mints.opSetMintCap then
    SolanaM.require (n >= 4) Err.notEnoughAccountKeys
    ProtectedTransfer.Mints.setMintCap a0 progId ix.ptr ix.len
  else
    SolanaM.fail Err.invalidInstructionData

end ProtectedTransfer.Token
