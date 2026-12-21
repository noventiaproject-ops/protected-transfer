// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
//! A minimal program that creates, cancels and reclaims Protected Transfer vaults through a
//! cross-program invocation (CPI), for SOL and for a classic SPL token.
//!
//! Example code for local tests. It had no outside review and it is not deployed on any cluster.
//!
//! The sender of every vault is the escrow of the authority, a program derived address (PDA) of
//! THIS program:
//!
//! ```text
//! escrow = PDA(["ESCR", authority], this program)
//! ```
//!
//! The escrow is a plain address: owned by the System Program, zero bytes of data, funded by an
//! ordinary transfer. The vault takes the amount and the rent from the sender with a System
//! Program transfer, and the System Program moves lamports out of such an address alone. For a
//! token vault the tokens sit in a token account whose owner is the escrow.
//!
//! Instructions. Byte 0 is the operation, byte 1 the bump of the escrow.
//!
//! ```text
//! 0 CreateSol    data: [0, escrow bump, 6 bytes padding, 32 bytes of the vault's create data]
//!                accounts: authority (S), escrow (W), vault (W), recipient, System Program,
//!                          pause account of the SOL vault, SOL vault program
//! 1 CancelSol    data: [1, escrow bump]
//!                accounts: authority (S), escrow (W), vault (W), SOL vault program
//! 2 CreateToken  data: [2, escrow bump, 6 bytes padding, 32 bytes of the vault's create data]
//!                accounts: authority (S), escrow (W), state (W), recipient, mint,
//!                          escrow token account (W), vault token account (W), System Program,
//!                          SPL Token program, pause account of the token vault,
//!                          mint list of the token vault, token vault program
//! 3 CancelToken  data: [3, escrow bump]
//!                accounts: authority (S), escrow (W), state (W), mint, vault token account (W),
//!                          escrow token account (W), SPL Token program, token vault program
//! 4 ReclaimSol   data: [4, escrow bump]            accounts: as CancelSol
//! 5 ReclaimToken data: [5, escrow bump]            accounts: as CancelToken
//! ```
//!
//! Cancel works before the release time. Reclaim works from 7 days after the release time, when
//! nobody sent the release. Both return everything to the escrow.
//!
//! The accounts between the authority and the vault program are the vault's own account list, in
//! the vault's own order, with the escrow in the sender's place. Release takes no signature of
//! the sender, so it needs no CPI: anyone sends it to the vault program after the timer.

use solana_program::{
    account_info::AccountInfo,
    entrypoint,
    entrypoint::ProgramResult,
    instruction::{AccountMeta, Instruction},
    program::invoke_signed,
    program_error::ProgramError,
    pubkey,
    pubkey::Pubkey,
};

/// The SOL vault program.
pub const SOL_VAULT: Pubkey = pubkey!("98nkVrG2a1agCdsSVQxGjJDZsn5kVrjU7paHbUrkpR5D");
/// The token vault program.
pub const TOKEN_VAULT: Pubkey = pubkey!("8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo");

/// Seed 0 of the escrow.
pub const ESCROW_SEED: &[u8] = b"ESCR";

/// Tags of the vault programs (the same in both).
const VAULT_CREATE: u8 = 0;
const VAULT_CANCEL: u8 = 1;
const VAULT_RECLAIM: u8 = 3;
/// Length of the vault's create data.
const VAULT_CREATE_LEN: usize = 32;

/// One operation of this program: the callee, and which accounts of the vault's list are writable.
/// Slot 0 of the vault's list is the sender, here the escrow: signer and writable.
struct Call {
    vault_program: Pubkey,
    writable: &'static [bool],
    /// The tag of the vault program this operation sends.
    tag: u8,
}

const CREATE_SOL: Call = Call {
    vault_program: SOL_VAULT,
    // sender, vault, recipient, System Program, pause
    writable: &[true, true, false, false, false],
    tag: VAULT_CREATE,
};
const CANCEL_SOL: Call = Call {
    vault_program: SOL_VAULT,
    // sender, vault
    writable: &[true, true],
    tag: VAULT_CANCEL,
};
const CREATE_TOKEN: Call = Call {
    vault_program: TOKEN_VAULT,
    // sender, state, recipient, mint, sender token account, vault token account, System Program,
    // SPL Token program, pause, mint list
    writable: &[true, true, false, false, true, true, false, false, false, false],
    tag: VAULT_CREATE,
};
const CANCEL_TOKEN: Call = Call {
    vault_program: TOKEN_VAULT,
    // sender, state, mint, vault token account, sender token account, SPL Token program
    writable: &[true, true, false, true, true, false],
    tag: VAULT_CANCEL,
};

/// Reclaim has the account list of cancel.
const RECLAIM_SOL: Call = Call { vault_program: SOL_VAULT, writable: CANCEL_SOL.writable, tag: VAULT_RECLAIM };
const RECLAIM_TOKEN: Call = Call { vault_program: TOKEN_VAULT, writable: CANCEL_TOKEN.writable, tag: VAULT_RECLAIM };

entrypoint!(process_instruction);

pub fn process_instruction(program_id: &Pubkey, accounts: &[AccountInfo], data: &[u8]) -> ProgramResult {
    let (&op, rest) = data.split_first().ok_or(ProgramError::InvalidInstructionData)?;
    let (&bump, rest) = rest.split_first().ok_or(ProgramError::InvalidInstructionData)?;
    let call = match op {
        0 => CREATE_SOL,
        1 => CANCEL_SOL,
        2 => CREATE_TOKEN,
        3 => CANCEL_TOKEN,
        4 => RECLAIM_SOL,
        5 => RECLAIM_TOKEN,
        _ => return Err(ProgramError::InvalidInstructionData),
    };

    // The data for the vault: the caller's 32 bytes for a create, the one tag byte for a cancel or
    // a reclaim.
    let inner_data: Vec<u8> = if call.tag == VAULT_CREATE {
        let inner = rest.get(6..6 + VAULT_CREATE_LEN).ok_or(ProgramError::InvalidInstructionData)?;
        // This program lends the escrow's signature to a create and to nothing else.
        if inner[0] != VAULT_CREATE {
            return Err(ProgramError::InvalidInstructionData);
        }
        inner.to_vec()
    } else {
        vec![call.tag]
    };

    // accounts: authority, then the vault's own list (escrow first), then the vault program.
    let n = call.writable.len();
    if accounts.len() < n + 2 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let authority = &accounts[0];
    let inner_accounts = &accounts[1..1 + n];
    let escrow = &inner_accounts[0];
    let vault_program = &accounts[1 + n];

    if !authority.is_signer {
        return Err(ProgramError::MissingRequiredSignature);
    }
    // The callee is the vault program at its published address, whatever account was passed.
    if *vault_program.key != call.vault_program {
        return Err(ProgramError::IncorrectProgramId);
    }
    // The escrow belongs to this authority. The runtime checks the same seeds once more when it
    // sets the signer flag for the inner call.
    let seeds: &[&[u8]] = &[ESCROW_SEED, authority.key.as_ref(), &[bump]];
    let expected = Pubkey::create_program_address(seeds, program_id).map_err(|_| ProgramError::InvalidSeeds)?;
    if *escrow.key != expected {
        return Err(ProgramError::InvalidSeeds);
    }

    let metas: Vec<AccountMeta> = inner_accounts
        .iter()
        .zip(call.writable)
        .enumerate()
        .map(|(i, (account, &writable))| AccountMeta {
            pubkey: *account.key,
            is_signer: i == 0,
            is_writable: writable,
        })
        .collect();
    let instruction = Instruction { program_id: call.vault_program, accounts: metas, data: inner_data };
    invoke_signed(&instruction, inner_accounts, &[seeds])
}
