-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Noventia
/-
  TokenVaultCaller: a minimal example of another program creating a token vault through a
  cross-program invocation (CPI) of the token vault's create by a delegate (op 4).
  Example code for local tests. Not deployed anywhere, no review.

  The tokens stay in a token account of their owner. The owner approves a PDA of THIS program,
  called the delegate, as the SPL delegate of that token account for a limited amount:
    delegate = PDA([tag "DLGT" (4 bytes), operator (32 bytes), bump], this program)
  The delegate is owned by the System Program and holds no data, so the vault's create can take
  the state rent from it. This program signs for it with `invoke_signed`; the operator decides when.

    op 0 CreateDelegated
         data: [0, delegateBump, 6 bytes padding, then the 32 bytes of the token vault's op 4
               data: 4, nonce u32 LE, stateBump, 2 bytes padding, amount u64, delay u64, rent u64]
         accounts: operator (S), delegate (W), owner, state (W), recipient, mint, ownerToken (W),
                   vaultToken (W), System Program, SPL Token program, token vault program,
                   the token vault program's pause account, the token vault program's mint list

  The vault that comes out belongs to the owner: the state records the owner as the sender. So this
  program has no cancel and no reclaim. The owner sends those to the token vault directly with a
  wallet signature, and release needs no signature at all.
-/
import LeanSVM

open LeanSVM
open LeanSVM.CPI

namespace TokenVaultCaller

/-- The token vault program on devnet, `8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo`, as 4 little-endian words. -/
abbrev VAULT_ID_W0 : UInt64 := 0x12c2135a5da1a16b
abbrev VAULT_ID_W1 : UInt64 := 0x9a3c9850f5c40479
abbrev VAULT_ID_W2 : UInt64 := 0xea788185a351330e
abbrev VAULT_ID_W3 : UInt64 := 0xd6d5d4827e388021

/-- Seed 0 of the delegate PDA: the bytes "DLGT". -/
abbrev delegateTag : UInt32 := 0x54474c44

abbrev opCreateDelegated : UInt8 := 0
/-- The token vault's own tag for create by a delegate. -/
abbrev vaultOpCreateDelegated : UInt8 := 4

/-- The callee must be the token vault program, whatever account the caller was given. -/
@[noinline] private def checkVaultProgram (prog : AccountView) : SolanaM Unit := do
  let k := AccountView.keyPtr prog
  let w0 ← loadU64 k 0
  let w1 ← loadU64 k 8
  let w2 ← loadU64 k 16
  let w3 ← loadU64 k 24
  SolanaM.require (w0 == VAULT_ID_W0 && w1 == VAULT_ID_W1 && w2 == VAULT_ID_W2 && w3 == VAULT_ID_W3)
    Err.incorrectProgramId

/-- Signer seeds of the delegate, `[tag (4 bytes), operator key (32 bytes), bump (1 byte)]`, written into a
    72-byte buffer (seed bytes 8, seeds array 48, signers array 16). Returns the signers array. -/
@[inline] private def writeDelegateSigner (sbuf : Ptr) (operatorKey : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 56
  storeU32 sbuf 0 delegateTag
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf
  storeU64 seedsArr 8  4
  storeU64 seedsArr 16 operatorKey
  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (sbuf + 4)
  storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  return signersArr

/-- Move tokens of `owner` into a token vault: the vault's create by a delegate, with the delegate PDA as the
    signing authority. The SPL Token program checks the delegation and what is left of the approved amount. -/
@[noinline] def createDelegatedViaCpi (operator : AccountView) (ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen == 40) Err.invalidInstructionData
  let delegate ← AccountView.nextCursor operator
  let owner ← AccountView.nextCursor delegate
  let st ← AccountView.nextCursor owner
  let recip ← AccountView.nextCursor st
  let mint ← AccountView.nextCursor recip
  let ownerTa ← AccountView.nextCursor mint
  let vaultTa ← AccountView.nextCursor ownerTa
  let sysProg ← AccountView.nextCursor vaultTa
  let tokProg ← AccountView.nextCursor sysProg
  let vaultProg ← AccountView.nextCursor tokProg
  let pause ← AccountView.nextCursor vaultProg
  let mints ← AccountView.nextCursor pause
  AccountView.requireNonDup pause
  AccountView.requireNonDup mints
  AccountView.requireNonDup operator
  AccountView.requireNonDup delegate
  AccountView.requireNonDup owner
  AccountView.requireNonDup st
  AccountView.requireNonDup recip
  AccountView.requireNonDup mint
  AccountView.requireNonDup ownerTa
  AccountView.requireNonDup vaultTa
  AccountView.requireNonDup sysProg
  AccountView.requireNonDup tokProg
  AccountView.requireNonDup vaultProg
  SolanaM.require (← AccountView.isSigner operator) Err.missingRequiredSignature
  checkVaultProgram vaultProg
  let bump ← loadU8 ixPtr 1
  -- the inner data must be a create by a delegate
  SolanaM.require ((← loadU8 ixPtr 8) == vaultOpCreateDelegated) Err.invalidInstructionData
  -- 40 instruction + 176 metas + 616 account infos + 72 seeds = 904 bytes
  let buf ← stackAlloc 904
  let metas := buf + 40
  let infos := buf + 216
  let sbuf  := buf + 832
  writeMeta metas         delegate 1 1
  writeMeta (metas + 16)  owner    0 0
  writeMeta (metas + 32)  st       1 0
  writeMeta (metas + 48)  recip    0 0
  writeMeta (metas + 64)  mint     0 0
  writeMeta (metas + 80)  ownerTa  1 0
  writeMeta (metas + 96)  vaultTa  1 0
  writeMeta (metas + 112) sysProg  0 0
  writeMeta (metas + 128) tokProg  0 0
  writeMeta (metas + 144) pause    0 0
  writeMeta (metas + 160) mints    0 0
  writeAccountInfo infos         delegate
  writeAccountInfo (infos + 56)  owner
  writeAccountInfo (infos + 112) st
  writeAccountInfo (infos + 168) recip
  writeAccountInfo (infos + 224) mint
  writeAccountInfo (infos + 280) ownerTa
  writeAccountInfo (infos + 336) vaultTa
  writeAccountInfo (infos + 392) sysProg
  writeAccountInfo (infos + 448) tokProg
  writeAccountInfo (infos + 504) pause
  writeAccountInfo (infos + 560) mints
  writeInstruction buf (AccountView.keyPtr vaultProg) metas 11 (ixPtr + 8) 32
  let signers ← writeDelegateSigner sbuf (AccountView.keyPtr operator) bump
  let rc ← sysInvokeSignedC buf infos 11 signers 1
  SolanaM.require (rc == 0) rc

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, _) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 2) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == opCreateDelegated then
    SolanaM.require (n >= 13) Err.notEnoughAccountKeys
    createDelegatedViaCpi a0 ix.ptr ix.len
  else
    SolanaM.fail Err.invalidInstructionData

end TokenVaultCaller
