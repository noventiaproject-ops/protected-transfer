-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Noventia
/-
  VaultCaller: a minimal example of another program calling the SOL vault through a
  cross-program invocation (CPI). Example code for local tests. Not deployed anywhere, no review.

  The sender of the protected transfer is a PDA of THIS program, called the escrow:
    escrow = PDA([tag "ESCR" (4 bytes), authority (32 bytes), bump], this program)
  It is owned by the System Program and holds no data, so the vault's `create` can debit it.
  This program signs for it with `invoke_signed`; the authority decides when.

    op 0 Create   data: [0, escrowBump, 6 bytes padding, then the 32 bytes of the vault's `create`
                  data: 0, nonce u32 LE, vaultBump, 2 bytes padding, amount u64, delay u64, rent u64]
                  accounts: authority (S), escrow (W), vault (W), recipient, System Program, vault program,
                  the vault program's pause account
    op 1 Cancel   data: [1, escrowBump]
                  accounts: authority (S), escrow (W), vault (W), vault program
    op 3 Reclaim  data: [3, escrowBump]; the same accounts as Cancel

  Release needs no signature, so it needs no CPI: any wallet sends it to the vault program directly.
-/
import LeanSVM

open LeanSVM
open LeanSVM.CPI

namespace VaultCaller

/-- The SOL vault program on devnet, `98nkVrG2a1agCdsSVQxGjJDZsn5kVrjU7paHbUrkpR5D`, as 4 little-endian words. -/
abbrev VAULT_ID_W0 : UInt64 := 0xb1b0f7346c4adc78
abbrev VAULT_ID_W1 : UInt64 := 0xc69f0e3451715e1d
abbrev VAULT_ID_W2 : UInt64 := 0x3a55ec81841129c5
abbrev VAULT_ID_W3 : UInt64 := 0xbc32ca372c33b6a2

/-- Seed 0 of the escrow PDA: the bytes "ESCR". -/
abbrev escrowTag : UInt32 := 0x52435345

abbrev opCreate  : UInt8 := 0
abbrev opCancel  : UInt8 := 1
abbrev opReclaim : UInt8 := 3

/-- The callee must be the vault program, whatever account the caller was given. -/
@[noinline] private def checkVaultProgram (prog : AccountView) : SolanaM Unit := do
  let k := AccountView.keyPtr prog
  let w0 ← loadU64 k 0
  let w1 ← loadU64 k 8
  let w2 ← loadU64 k 16
  let w3 ← loadU64 k 24
  SolanaM.require (w0 == VAULT_ID_W0 && w1 == VAULT_ID_W1 && w2 == VAULT_ID_W2 && w3 == VAULT_ID_W3)
    Err.incorrectProgramId

/-- Signer seeds of the escrow, `[tag (4 bytes), authority key (32 bytes), bump (1 byte)]`, written into a
    72-byte buffer (seed bytes 8, seeds array 48, signers array 16). Returns the signers array. -/
@[inline] private def writeEscrowSigner (sbuf : Ptr) (authorityKey : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 56
  storeU32 sbuf 0 escrowTag
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf
  storeU64 seedsArr 8  4
  storeU64 seedsArr 16 authorityKey
  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (sbuf + 4)
  storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  return signersArr

/-- Lock funds of the escrow in a vault: the vault's `create`, with the escrow as the sender. -/
@[noinline] def createViaCpi (authority : AccountView) (ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen == 40) Err.invalidInstructionData
  let escrow ← AccountView.nextCursor authority
  let vault ← AccountView.nextCursor escrow
  let recip ← AccountView.nextCursor vault
  let sysProg ← AccountView.nextCursor recip
  let vaultProg ← AccountView.nextCursor sysProg
  let pause ← AccountView.nextCursor vaultProg
  AccountView.requireNonDup pause
  AccountView.requireNonDup authority
  AccountView.requireNonDup escrow
  AccountView.requireNonDup vault
  AccountView.requireNonDup recip
  AccountView.requireNonDup sysProg
  AccountView.requireNonDup vaultProg
  SolanaM.require (← AccountView.isSigner authority) Err.missingRequiredSignature
  checkVaultProgram vaultProg
  let bump ← loadU8 ixPtr 1
  -- the inner data must be a `create`
  SolanaM.require ((← loadU8 ixPtr 8) == opCreate) Err.invalidInstructionData
  -- 40 instruction + 80 metas + 280 account infos + 72 seeds = 472 bytes
  let buf ← stackAlloc 472
  let metas := buf + 40
  let infos := buf + 120
  let sbuf  := buf + 400
  writeMeta metas        escrow  1 1
  writeMeta (metas + 16) vault   1 0
  writeMeta (metas + 32) recip   0 0
  writeMeta (metas + 48) sysProg 0 0
  writeMeta (metas + 64) pause   0 0
  writeAccountInfo infos         escrow
  writeAccountInfo (infos + 56)  vault
  writeAccountInfo (infos + 112) recip
  writeAccountInfo (infos + 168) sysProg
  writeAccountInfo (infos + 224) pause
  writeInstruction buf (AccountView.keyPtr vaultProg) metas 5 (ixPtr + 8) 32
  let signers ← writeEscrowSigner sbuf (AccountView.keyPtr authority) bump
  let rc ← sysInvokeSignedC buf infos 5 signers 1
  SolanaM.require (rc == 0) rc

/-- Cancel (op 1) or reclaim (op 3) a vault whose sender is the escrow. The vault decides the timing. -/
@[noinline] def settleViaCpi (authority : AccountView) (ixPtr : Ptr) (op : UInt8) : SolanaM Unit := do
  let escrow ← AccountView.nextCursor authority
  let vault ← AccountView.nextCursor escrow
  let vaultProg ← AccountView.nextCursor vault
  AccountView.requireNonDup authority
  AccountView.requireNonDup escrow
  AccountView.requireNonDup vault
  AccountView.requireNonDup vaultProg
  SolanaM.require (← AccountView.isSigner authority) Err.missingRequiredSignature
  checkVaultProgram vaultProg
  let bump ← loadU8 ixPtr 1
  -- 40 instruction + 32 metas + 112 account infos + 8 data + 72 seeds = 264 bytes
  let buf ← stackAlloc 264
  let metas := buf + 40
  let infos := buf + 72
  let data  := buf + 184
  let sbuf  := buf + 192
  storeU8 data 0 op
  writeMeta metas        escrow 1 1
  writeMeta (metas + 16) vault  1 0
  writeAccountInfo infos        escrow
  writeAccountInfo (infos + 56) vault
  writeInstruction buf (AccountView.keyPtr vaultProg) metas 2 data 1
  let signers ← writeEscrowSigner sbuf (AccountView.keyPtr authority) bump
  let rc ← sysInvokeSignedC buf infos 2 signers 1
  SolanaM.require (rc == 0) rc

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, _) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 2) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == opCreate then
    SolanaM.require (n >= 7) Err.notEnoughAccountKeys
    createViaCpi a0 ix.ptr ix.len
  else if op == opCancel || op == opReclaim then
    SolanaM.require (n >= 4) Err.notEnoughAccountKeys
    settleViaCpi a0 ix.ptr op
  else
    SolanaM.fail Err.invalidInstructionData

end VaultCaller
