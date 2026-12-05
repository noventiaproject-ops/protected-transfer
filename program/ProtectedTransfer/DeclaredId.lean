-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Noventia
/-
  ProtectedTransfer.DeclaredId: the devnet program ids each program accepts, like Anchor's `declare_id!`.

  lean-svm (pinned bc9c7a14de2da65a05b34ea42e732fc3f94157cb) has no build-time program-id setting:
  `lake exe lean-svm build` takes only a module, a declaration and `-o`, and programs read their id
  from the instruction input. So each entrypoint compares that runtime id with the declared one
  below and fails with `IncorrectProgramId` if they differ, before it reads any account.
  PDAs, account layouts and payouts are unchanged: when the check passes, the runtime id equals
  the declared id, and every PDA is still derived from that same id.

  Source of truth: config/devnet-program-ids.json. Each id is written as 4 little-endian UInt64
  words (bytes 0..8, 8..16, 16..24, 24..32 of the 32-byte address), the same encoding lean-svm
  uses for `TOKEN_PROG_W0..W3`. scripts/check-program-ids.py checks these words against the JSON.
-/
import LeanSVM

open LeanSVM

namespace ProtectedTransfer.DeclaredId

/-- `98nkVrG2a1agCdsSVQxGjJDZsn5kVrjU7paHbUrkpR5D` (protected_transfer.so, devnet). -/
abbrev SOL_ID_W0 : UInt64 := 0xb1b0f7346c4adc78
abbrev SOL_ID_W1 : UInt64 := 0xc69f0e3451715e1d
abbrev SOL_ID_W2 : UInt64 := 0x3a55ec81841129c5
abbrev SOL_ID_W3 : UInt64 := 0xbc32ca372c33b6a2

/-- `8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo` (protected_transfer_token.so, devnet). -/
abbrev TOKEN_ID_W0 : UInt64 := 0x12c2135a5da1a16b
abbrev TOKEN_ID_W1 : UInt64 := 0x9a3c9850f5c40479
abbrev TOKEN_ID_W2 : UInt64 := 0xea788185a351330e
abbrev TOKEN_ID_W3 : UInt64 := 0xd6d5d4827e388021

/-- The SOL program runs only at its declared id. -/
@[noinline] def checkSolProgramId (progId : Ptr) : SolanaM Unit := do
  let w0 ← loadU64 progId 0
  let w1 ← loadU64 progId 8
  let w2 ← loadU64 progId 16
  let w3 ← loadU64 progId 24
  SolanaM.require (w0 == SOL_ID_W0 && w1 == SOL_ID_W1 && w2 == SOL_ID_W2 && w3 == SOL_ID_W3)
    Err.incorrectProgramId

/-- The token program runs only at its declared id. -/
@[noinline] def checkTokenProgramId (progId : Ptr) : SolanaM Unit := do
  let w0 ← loadU64 progId 0
  let w1 ← loadU64 progId 8
  let w2 ← loadU64 progId 16
  let w3 ← loadU64 progId 24
  SolanaM.require (w0 == TOKEN_ID_W0 && w1 == TOKEN_ID_W1 && w2 == TOKEN_ID_W2 && w3 == TOKEN_ID_W3)
    Err.incorrectProgramId

end ProtectedTransfer.DeclaredId
