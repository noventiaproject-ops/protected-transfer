-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Noventia
/-
  ProtectedTransfer.PauseIds: two addresses per program and the mint list of the token program, derived from the devnet program ids in
  config/devnet-program-ids.json and written by scripts/gen-pause-ids.py (do not edit by hand;
  `scripts/gen-pause-ids.py --cluster devnet --check` compares this file with the ids).

    pause account = program address of seeds ["PAUS", program id, bump] under the program itself
    program data  = program address of seeds [program id] under the upgradeable loader
    mint list     = program address of seeds ["MINT", program id, bump] under the token program

  Each address is 4 little-endian UInt64 words, as in DeclaredId.lean.
-/
import LeanSVM

open LeanSVM

namespace ProtectedTransfer.PauseIds

/-- `BPFLoaderUpgradeab1e11111111111111111111111`: the owner of every program data account. -/
abbrev LOADER_W0 : UInt64 := 0xb0a1884e91f6a802
abbrev LOADER_W1 : UInt64 := 0x2bae63f73e1510e2
abbrev LOADER_W2 : UInt64 := 0xd224c1163db9c200
abbrev LOADER_W3 : UInt64 := 0x00008004107a53c0

/-- Pause account of `98nkVrG2a1agCdsSVQxGjJDZsn5kVrjU7paHbUrkpR5D` (protected_transfer.so, devnet): `D3hoHQZj1imnXNAZAodXZRuqy4UrdotZQNudebjrvCvw`, bump 255. -/
abbrev SOL_PAUSE_W0 : UInt64 := 0x63d29a1c0089fdb2
abbrev SOL_PAUSE_W1 : UInt64 := 0x0bc103b934aa80d9
abbrev SOL_PAUSE_W2 : UInt64 := 0x9184083a7bd9a56b
abbrev SOL_PAUSE_W3 : UInt64 := 0x5ce48d2b75b2ba87
abbrev SOL_PAUSE_BUMP : UInt8 := 255

/-- Program data account of `98nkVrG2a1agCdsSVQxGjJDZsn5kVrjU7paHbUrkpR5D`: `7taBup4r4jXByyQDUs1sThsxozHhBitS2Bu6NMKSZrMP`. -/
abbrev SOL_DATA_W0 : UInt64 := 0xcb7b7920cc445c66
abbrev SOL_DATA_W1 : UInt64 := 0x48f9a0ed78ae347c
abbrev SOL_DATA_W2 : UInt64 := 0x3bd801bcb2ca36c8
abbrev SOL_DATA_W3 : UInt64 := 0xd29f37a796293a8e

/-- Pause account of `8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo` (protected_transfer_token.so, devnet): `5SPkXXbKuuz7HqAKZv2j64Taboc8U35N96HawNcdzAD1`, bump 255. -/
abbrev TOKEN_PAUSE_W0 : UInt64 := 0x6992a69cf0fdef41
abbrev TOKEN_PAUSE_W1 : UInt64 := 0x59340e29c0eda48f
abbrev TOKEN_PAUSE_W2 : UInt64 := 0x47a76159e20d26d5
abbrev TOKEN_PAUSE_W3 : UInt64 := 0x4496dd041276708e
abbrev TOKEN_PAUSE_BUMP : UInt8 := 255

/-- Program data account of `8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo`: `6vTcP8YW8T4zWzWTbCSr6kEuPASK29A9cPPSngCFmfyT`. -/
abbrev TOKEN_DATA_W0 : UInt64 := 0x7db39c91394efc57
abbrev TOKEN_DATA_W1 : UInt64 := 0x011398ea73147a00
abbrev TOKEN_DATA_W2 : UInt64 := 0xd54730dd2d810a6c
abbrev TOKEN_DATA_W3 : UInt64 := 0x02f56dc1dc41738a

/-- Mint list account of `8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo`: `Ut9suRbfF6wy8NfoQqcR1etifUeXd5K141hKbvg64Us`, bump 255. -/
abbrev TOKEN_MINTS_W0 : UInt64 := 0x97dc050053852407
abbrev TOKEN_MINTS_W1 : UInt64 := 0x6558b48ac1d5bb44
abbrev TOKEN_MINTS_W2 : UInt64 := 0x1b8d6cabcbf0da0b
abbrev TOKEN_MINTS_W3 : UInt64 := 0x944db14a51a86272
abbrev TOKEN_MINTS_BUMP : UInt8 := 255

end ProtectedTransfer.PauseIds
