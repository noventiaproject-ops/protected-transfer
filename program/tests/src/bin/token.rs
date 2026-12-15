// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
//! Local-only LiteSVM tests for protected_transfer_token.so against the real SPL Token program
//! bundled with LiteSVM. No keypairs: sigverify is off, every address is a random test address, except
//! the program itself, which is loaded at its declared devnet id (no key for it is used here).
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::{AccountMeta, Instruction};
use solana_message::Message;
use solana_signature::Signature;
use solana_transaction::Transaction;
use std::str::FromStr;

const SYS: Address = Address::new_from_array([0u8; 32]);
fn tok() -> Address { Address::from_str("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA").unwrap() }
fn frz() -> Address { Address::new_from_array([7u8; 32]) } // test freeze authority (no key exists)
const WEEK: i64 = 7 * 86_400;
fn tok22() -> Address { Address::from_str("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb").unwrap() }

struct Env { svm: LiteSVM, prog: Address }

/// The devnet id the program declares (config/devnet-program-ids.json; same id as
/// program/ProtectedTransfer/DeclaredId.lean). The program fails with IncorrectProgramId anywhere else.
fn declared(key: &str) -> Address {
    let j = std::fs::read_to_string("../../config/devnet-program-ids.json").expect("config/devnet-program-ids.json");
    let k = format!("\"{key}\": \"");
    let i = j.find(&k).unwrap_or_else(|| panic!("{key} missing in config/devnet-program-ids.json")) + k.len();
    Address::from_str(&j[i..i + j[i..].find('"').unwrap()]).unwrap()
}
fn env() -> Env { env_at(declared("tokenProgram")) }
fn env_at(prog: Address) -> Env {
    let mut svm = LiteSVM::new().with_sigverify(false);
    svm.add_program(prog, &std::fs::read("../build/protected_transfer_token.so").unwrap()).unwrap();
    let mut c = svm.get_sysvar::<Clock>(); c.unix_timestamp = 1_800_000_000; svm.set_sysvar::<Clock>(&c);
    Env { svm, prog }
}
fn fund(e: &mut Env, who: &Address, l: u64) { e.svm.set_account(*who, Account { lamports: l, data: vec![], owner: SYS, executable: false, rent_epoch: 0 }).unwrap(); }
fn mk_mint(e: &mut Env, decimals: u8) -> Address {
    let m = Address::new_unique(); let mut d = vec![0u8; 82];
    d[0] = 1; d[4..36].copy_from_slice(Address::new_unique().as_ref()); d[36..44].copy_from_slice(&1_000_000_000_000u64.to_le_bytes()); d[44] = decimals; d[45] = 1;
    d[46] = 1; d[50..82].copy_from_slice(frz().as_ref()); // freeze authority set, like devnet/mainnet USDC
    let l = e.svm.minimum_balance_for_rent_exemption(82);
    e.svm.set_account(m, Account { lamports: l, data: d, owner: tok(), executable: false, rent_epoch: 0 }).unwrap(); m
}
fn mk_ta(e: &mut Env, mint: &Address, owner: &Address, amount: u64) -> Address { mk_ta_of(e, mint, owner, amount, tok()) }
fn mk_ta_of(e: &mut Env, mint: &Address, owner: &Address, amount: u64, prog: Address) -> Address {
    let a = Address::new_unique(); let mut d = vec![0u8; 165];
    d[0..32].copy_from_slice(mint.as_ref()); d[32..64].copy_from_slice(owner.as_ref()); d[64..72].copy_from_slice(&amount.to_le_bytes()); d[108] = 1;
    let l = e.svm.minimum_balance_for_rent_exemption(165);
    e.svm.set_account(a, Account { lamports: l, data: d, owner: prog, executable: false, rent_epoch: 0 }).unwrap(); a
}
fn lam(e: &Env, a: &Address) -> u64 { e.svm.get_account(a).map(|x| x.lamports).unwrap_or(0) }
fn gone(e: &Env, a: &Address) -> bool { lam(e, a) == 0 }
fn tbal(e: &Env, a: &Address) -> u64 { let x = e.svm.get_account(a).unwrap(); u64::from_le_bytes(x.data[64..72].try_into().unwrap()) }
fn send(e: &mut Env, payer: &Address, ix: Instruction) -> Result<u64, String> {
    let msg = Message::new_with_blockhash(&[ix], Some(payer), &e.svm.latest_blockhash());
    let n = msg.header.num_required_signatures as usize;
    let r = e.svm.send_transaction(Transaction { signatures: vec![Signature::default(); n], message: msg })
        .map(|m| m.compute_units_consumed).map_err(|f| format!("{:?}", f.err));
    e.svm.expire_blockhash(); r
}
macro_rules! tx { ($e:ident, $p:expr, $ix:expr) => {{ let ix = $ix; send(&mut $e, $p, ix) }} }
fn warp(e: &mut Env, s: i64) { let mut c = e.svm.get_sysvar::<Clock>(); c.unix_timestamp += s; e.svm.set_sysvar::<Clock>(&c); }

struct T { s: Address, r: Address, mint: Address, sta: Address, rta: Address, st: Address, bump: u8, vta: Address }
fn setup(e: &mut Env, nonce: u32) -> T {
    let (s, r) = (Address::new_unique(), Address::new_unique());
    fund(e, &s, 10_000_000_000);
    let mint = mk_mint(e, 6);
    let sta = mk_ta(e, &mint, &s, 100_000_000);
    let rta = mk_ta(e, &mint, &r, 0);
    let (st, bump) = Address::find_program_address(&[&nonce.to_le_bytes(), s.as_ref()], &e.prog);
    let vta = mk_ta(e, &mint, &st, 0);
    T { s, r, mint, sta, rta, st, bump, vta }
}
fn create_ix(e: &Env, t: &T, nonce: u32, vta: &Address, amount: u64, delay: u64) -> Instruction {
    create_ix_with(e, t, nonce, &t.mint, &t.sta, vta, tok(), amount, delay)
}
fn create_ix_with(e: &Env, t: &T, nonce: u32, mint: &Address, sta: &Address, vta: &Address, tp: Address, amount: u64, delay: u64) -> Instruction {
    let rent = e.svm.minimum_balance_for_rent_exemption(168);
    let mut d = vec![0u8; 32]; d[1..5].copy_from_slice(&nonce.to_le_bytes()); d[5] = t.bump;
    d[8..16].copy_from_slice(&amount.to_le_bytes()); d[16..24].copy_from_slice(&delay.to_le_bytes()); d[24..32].copy_from_slice(&rent.to_le_bytes());
    Instruction { program_id: e.prog, data: d, accounts: vec![
        AccountMeta::new(t.s, true), AccountMeta::new(t.st, false), AccountMeta::new_readonly(t.r, false),
        AccountMeta::new_readonly(*mint, false), AccountMeta::new(*sta, false), AccountMeta::new(*vta, false),
        AccountMeta::new_readonly(SYS, false), AccountMeta::new_readonly(tp, false)] }
}
fn cancel_ix(e: &Env, t: &T, who: &Address, dest: &Address) -> Instruction { cancel_ix_with(e, t, who, &t.mint, &t.vta, dest) }
fn cancel_ix_with(e: &Env, t: &T, who: &Address, mint: &Address, vta: &Address, dest: &Address) -> Instruction {
    Instruction { program_id: e.prog, data: vec![1], accounts: vec![
        AccountMeta::new(*who, true), AccountMeta::new(t.st, false), AccountMeta::new_readonly(*mint, false),
        AccountMeta::new(*vta, false), AccountMeta::new(*dest, false), AccountMeta::new_readonly(tok(), false)] }
}
fn release_ix(e: &Env, t: &T, mint: &Address, dest: &Address) -> Instruction { release_ix_with(e, t, mint, &t.vta, dest, tok()) }
fn release_ix_with(e: &Env, t: &T, mint: &Address, vta: &Address, dest: &Address, tp: Address) -> Instruction {
    Instruction { program_id: e.prog, data: vec![2], accounts: vec![
        AccountMeta::new(t.st, false), AccountMeta::new_readonly(*mint, false), AccountMeta::new(*vta, false),
        AccountMeta::new(*dest, false), AccountMeta::new(t.s, false), AccountMeta::new_readonly(tp, false)] }
}
fn reclaim_ix(e: &Env, t: &T, who: &Address, dest: &Address) -> Instruction { let mut ix = cancel_ix(e, t, who, dest); ix.data = vec![3]; ix }
/// Real SPL Token FreezeAccount (opcode 10) by the mint's freeze authority.
fn spl_freeze_ix(acct: &Address, mint: &Address) -> Instruction {
    Instruction { program_id: tok(), data: vec![10], accounts: vec![
        AccountMeta::new(*acct, false), AccountMeta::new_readonly(*mint, false), AccountMeta::new_readonly(frz(), true)] }
}
/// Direct SPL Token CloseAccount (opcode 9) on `acct`, with `authority` claiming to be its owner.
fn spl_close_ix(acct: &Address, dest: &Address, authority: &Address) -> Instruction {
    Instruction { program_id: tok(), data: vec![9], accounts: vec![
        AccountMeta::new(*acct, false), AccountMeta::new(*dest, false), AccountMeta::new_readonly(*authority, true)] }
}
/// Direct SPL Token Transfer (opcode 3) used to donate extra tokens into the vault.
fn spl_transfer_ix(src: &Address, dst: &Address, owner: &Address, amount: u64) -> Instruction {
    let mut d = vec![3u8]; d.extend_from_slice(&amount.to_le_bytes());
    Instruction { program_id: tok(), data: d, accounts: vec![
        AccountMeta::new(*src, false), AccountMeta::new(*dst, false), AccountMeta::new_readonly(*owner, true)] }
}

fn main() {
    let (mut pass, mut fail) = (0, 0);
    let mut check = |n: &str, ok: bool, i: String| { if ok { pass += 1; println!("PASS {n} {i}") } else { fail += 1; println!("FAIL {n} {i}") } };
    let amt = 25_000_000u64; // 25 USDC (6 decimals)
    const FEE: u64 = 5000;
    // 1. create, attackers fail, cancel by sender before timer: tokens back, vault token account closed, all rent to sender
    {
        let mut e = env(); let t = setup(&mut e, 1);
        let res = tx!(e, &t.s, create_ix(&e, &t, 1, &t.vta, amt, 120));
        check("token_create", res.is_ok() && tbal(&e, &t.vta) == amt && tbal(&e, &t.sta) == 100_000_000 - amt, format!("{:?}", res));
        let x = Address::new_unique(); fund(&mut e, &x, 1_000_000_000); let xta = mk_ta(&mut e, &t.mint, &x, 0);
        let res = tx!(e, &x, cancel_ix(&e, &t, &x, &xta));
        check("token_cancel_by_other_rejected", res.is_err(), format!("{:?}", res));
        let res = tx!(e, &t.s, cancel_ix(&e, &t, &t.s, &xta));
        check("token_cancel_refund_to_third_party_token_account_rejected", res.is_err(), format!("{:?}", res));
        let other = mk_mint(&mut e, 6); let osta = mk_ta(&mut e, &other, &t.s, 0);
        let res = tx!(e, &t.s, cancel_ix_with(&e, &t, &t.s, &other, &t.vta, &osta));
        check("token_cancel_wrong_mint_rejected", res.is_err(), format!("{:?}", res));
        let res = tx!(e, &x, cancel_ix(&e, &t, &x, &t.sta));
        check("token_cancel_by_other_signer_rejected_not_stored_sender", res.as_ref().err().map_or(false, |m| m.contains("InvalidArgument")), format!("{:?}", res));
        let mut ns = cancel_ix(&e, &t, &t.s, &t.sta); ns.accounts[0].is_signer = false;
        let res = tx!(e, &x, ns);
        check("token_cancel_without_sender_signature_rejected", res.as_ref().err().map_or(false, |m| m.contains("MissingRequiredSignature")), format!("{:?}", res));
        // CloseAccount outside the program: an EMPTY token account owned by the state PDA, closed by
        // someone who is not its owner -> SPL Token OwnerMismatch (Custom(4)).
        let empty_pda_ta = mk_ta(&mut e, &t.mint, &t.st, 0);
        let res = tx!(e, &x, spl_close_ix(&empty_pda_ta, &x, &x));
        check("token_close_by_non_authority_rejected_owner_mismatch", res.as_ref().err().map_or(false, |m| m.contains("Custom(4)")) && !gone(&e, &empty_pda_ta), format!("{:?}", res));
        let res = tx!(e, &t.s, spl_close_ix(&empty_pda_ta, &t.s, &t.s));
        check("token_close_by_sender_directly_rejected_owner_mismatch", res.as_ref().err().map_or(false, |m| m.contains("Custom(4)")), format!("{:?}", res));
        // and the live vault cannot be closed while it holds tokens (NonNativeHasBalance, Custom(11))
        let res = tx!(e, &x, spl_close_ix(&t.vta, &x, &x));
        check("token_close_live_vault_rejected", res.is_err() && tbal(&e, &t.vta) == amt, format!("{:?}", res));
        let (ta_rent, st_rent) = (lam(&e, &t.vta), lam(&e, &t.st));
        let s0 = lam(&e, &t.s);
        let res = tx!(e, &t.s, cancel_ix(&e, &t, &t.s, &t.sta));
        check("token_cancel_by_sender_closes_vault_rent_to_sender",
            res.is_ok() && tbal(&e, &t.sta) == 100_000_000 && gone(&e, &t.vta) && gone(&e, &t.st) && lam(&e, &t.s) == s0 + ta_rent + st_rent - FEE,
            format!("{:?} ta_rent={ta_rent} st_rent={st_rent}", res));
        let res = tx!(e, &t.s, cancel_ix(&e, &t, &t.s, &t.sta));
        check("token_cancel_twice_rejected", res.is_err(), format!("{:?}", res));
    }
    // 2. release: not before timer (vault stays open), wrong accounts rejected, then anyone releases; vault closed, rent to sender
    {
        let mut e = env(); let t = setup(&mut e, 2);
        tx!(e, &t.s, create_ix(&e, &t, 2, &t.vta, amt, 120)).unwrap();
        let x = Address::new_unique(); fund(&mut e, &x, 1_000_000_000); let xta = mk_ta(&mut e, &t.mint, &x, 0);
        let res = tx!(e, &x, release_ix(&e, &t, &t.mint, &t.rta));
        check("token_release_before_timer_rejected_vault_stays_open", res.is_err() && tbal(&e, &t.vta) == amt && !gone(&e, &t.st), format!("{:?}", res));
        warp(&mut e, 120);
        let res = tx!(e, &t.s, cancel_ix(&e, &t, &t.s, &t.sta));
        check("token_cancel_after_timer_rejected", res.is_err() && tbal(&e, &t.vta) == amt, format!("{:?}", res));
        let res = tx!(e, &x, release_ix(&e, &t, &t.mint, &xta));
        check("token_release_to_non_recipient_account_rejected", res.is_err(), format!("{:?}", res));
        let other = mk_mint(&mut e, 6); let orta = mk_ta(&mut e, &other, &t.r, 0);
        let res = tx!(e, &x, release_ix(&e, &t, &other, &orta));
        check("token_release_wrong_mint_rejected", res.is_err(), format!("{:?}", res));
        let fake_vault = mk_ta(&mut e, &t.mint, &t.st, 0); // a different token account the PDA owns
        let res = tx!(e, &x, release_ix_with(&e, &t, &t.mint, &fake_vault, &t.rta, tok()));
        check("token_release_with_substituted_vault_account_rejected", res.is_err(), format!("{:?}", res));
        let third = mk_ta(&mut e, &t.mint, &x, 5_000_000); // third party's own token account as "vault"
        let res = tx!(e, &x, release_ix_with(&e, &t, &t.mint, &third, &t.rta, tok()));
        check("token_release_with_third_party_vault_account_rejected", res.is_err() && tbal(&e, &third) == 5_000_000, format!("{:?}", res));
        let res = tx!(e, &x, release_ix_with(&e, &t, &t.mint, &t.vta, &t.rta, tok22()));
        check("token_release_with_token2022_program_rejected", res.is_err(), format!("{:?}", res));
        let (ta_rent, st_rent) = (lam(&e, &t.vta), lam(&e, &t.st));
        let s0 = lam(&e, &t.s);
        let res = tx!(e, &x, release_ix(&e, &t, &t.mint, &t.rta));
        check("token_release_by_anyone_after_timer_closes_vault_rent_to_sender",
            res.is_ok() && tbal(&e, &t.rta) == amt && gone(&e, &t.vta) && gone(&e, &t.st) && lam(&e, &t.s) == s0 + ta_rent + st_rent,
            format!("{:?}", res));
        let res = tx!(e, &x, release_ix(&e, &t, &t.mint, &t.rta));
        check("token_release_twice_rejected", res.is_err(), format!("{:?}", res));
    }
    // 3. create-time account checks
    {
        let mut e = env(); let t = setup(&mut e, 3);
        let bad = mk_ta(&mut e, &t.mint, &Address::new_unique(), 0);
        let res = tx!(e, &t.s, create_ix(&e, &t, 3, &bad, amt, 120));
        check("token_create_vault_not_owned_by_pda_rejected", res.is_err(), format!("{:?}", res));
        let other = mk_mint(&mut e, 6);
        let res = tx!(e, &t.s, create_ix_with(&e, &t, 3, &other, &t.sta, &t.vta, tok(), amt, 120));
        check("token_create_mint_mismatch_rejected_before_transfer_checked", res.is_err() && tbal(&e, &t.sta) == 100_000_000, format!("{:?}", res));
        // a rent argument of 0 with nothing at the state address: refused by the program (AccountNotRentExempt), nothing moves
        let mut ix = create_ix(&e, &t, 3, &t.vta, amt, 120); ix.data[24..32].copy_from_slice(&0u64.to_le_bytes());
        let res = tx!(e, &t.s, ix);
        check("token_create_rent_zero_rejected", matches!(&res, Err(m) if m.contains("AccountNotRentExempt")) && tbal(&e, &t.sta) == 100_000_000 && tbal(&e, &t.vta) == 0 && e.svm.get_account(&t.st).map(|x| x.lamports).unwrap_or(0) == 0, format!("{:?}", res));
        let res = tx!(e, &t.s, create_ix_with(&e, &t, 3, &t.mint, &t.sta, &t.vta, tok22(), amt, 120));
        check("token_create_with_token2022_program_rejected", res.is_err(), format!("{:?}", res));
        let sta22 = mk_ta_of(&mut e, &t.mint, &t.s, 100_000_000, tok22());
        let res = tx!(e, &t.s, create_ix_with(&e, &t, 3, &t.mint, &sta22, &t.vta, tok(), amt, 120));
        check("token_create_with_token2022_sender_account_rejected", res.is_err(), format!("{:?}", res));
        let vta22 = mk_ta_of(&mut e, &t.mint, &t.st, 0, tok22());
        let res = tx!(e, &t.s, create_ix_with(&e, &t, 3, &t.mint, &t.sta, &vta22, tok(), amt, 120));
        check("token_create_with_token2022_vault_account_rejected", res.is_err(), format!("{:?}", res));
        let res = tx!(e, &t.s, create_ix(&e, &t, 3, &t.vta, amt, 0));
        check("token_create_zero_delay_rejected", res.is_err(), format!("{:?}", res));
    }
    // 4. extra tokens pushed into the vault cannot block settlement or keep the account open
    {
        let mut e = env(); let t = setup(&mut e, 5);
        tx!(e, &t.s, create_ix(&e, &t, 5, &t.vta, amt, 60)).unwrap();
        let x = Address::new_unique(); fund(&mut e, &x, 1_000_000_000); let xta = mk_ta(&mut e, &t.mint, &x, 1_000);
        tx!(e, &x, spl_transfer_ix(&xta, &t.vta, &x, 1_000)).unwrap();
        warp(&mut e, 60);
        let res = tx!(e, &x, release_ix(&e, &t, &t.mint, &t.rta));
        check("token_release_with_donated_extra_tokens_still_closes", res.is_ok() && tbal(&e, &t.rta) == amt + 1_000 && gone(&e, &t.vta), format!("{:?}", res));
    }
    {
        // Control: the REAL SPL Token program in LiteSVM rejects TransferChecked with a mint account that is
        // not the token accounts' mint (same decimals). lean-svm-jit's built-in token program does not check this.
        let mut e = env(); let t = setup(&mut e, 4);
        let other = mk_mint(&mut e, 6);
        let mut d = vec![12u8]; d.extend_from_slice(&1_000_000u64.to_le_bytes()); d.push(6);
        let ix = Instruction { program_id: tok(), data: d, accounts: vec![
            AccountMeta::new(t.sta, false), AccountMeta::new_readonly(other, false), AccountMeta::new(t.rta, false), AccountMeta::new_readonly(t.s, true)] };
        let res = tx!(e, &t.s, ix);
        check("control_real_spl_token_rejects_transfer_checked_mint_mismatch", res.is_err(), format!("{:?}", res));
    }
    // 5. account counts, duplicate slots, recipient == sender
    {
        let mut e = env(); let t = setup(&mut e, 6);
        let has = |res: &Result<u64, String>, w: &str| res.as_ref().err().map_or(false, |m| m.contains(w));
        let mut ix = create_ix(&e, &t, 6, &t.vta, amt, 60); ix.accounts.pop();
        let res = tx!(e, &t.s, ix);
        check("token_create_too_few_accounts_rejected", has(&res, "NotEnoughAccountKeys"), format!("{:?}", res));
        let mut ix = create_ix(&e, &t, 6, &t.vta, amt, 60); ix.accounts[6] = AccountMeta::new(t.s, true);
        let res = tx!(e, &t.s, ix);
        check("token_create_duplicate_system_slot_rejected", has(&res, "InvalidAccountData"), format!("{:?}", res));
        let mut ix = create_ix(&e, &t, 6, &t.vta, amt, 60); ix.accounts[7] = AccountMeta::new_readonly(t.mint, false);
        let res = tx!(e, &t.s, ix);
        check("token_create_duplicate_token_program_slot_rejected", has(&res, "InvalidAccountData"), format!("{:?}", res));
        let mut ix = create_ix(&e, &t, 6, &t.vta, amt, 60); ix.accounts[2] = AccountMeta::new_readonly(t.s, false);
        let res = tx!(e, &t.s, ix);
        check("token_create_recipient_equals_sender_rejected", res.is_err() && tbal(&e, &t.sta) == 100_000_000, format!("{:?}", res));
        tx!(e, &t.s, create_ix(&e, &t, 6, &t.vta, amt, 60)).unwrap();
        let mut ix = cancel_ix(&e, &t, &t.s, &t.sta); ix.accounts.pop();
        let res = tx!(e, &t.s, ix);
        check("token_cancel_five_accounts_rejected", has(&res, "NotEnoughAccountKeys"), format!("{:?}", res));
        let mut ix = cancel_ix(&e, &t, &t.s, &t.sta); ix.accounts[5] = AccountMeta::new_readonly(t.mint, false);
        let res = tx!(e, &t.s, ix);
        check("token_cancel_duplicate_token_program_slot_rejected", has(&res, "InvalidAccountData"), format!("{:?}", res));
        let mut ix = cancel_ix(&e, &t, &t.s, &t.sta); ix.accounts[2] = AccountMeta::new(t.st, false);
        let res = tx!(e, &t.s, ix);
        check("token_cancel_duplicate_mint_slot_rejected", has(&res, "InvalidAccountData"), format!("{:?}", res));
        warp(&mut e, 60);
        let mut ix = release_ix(&e, &t, &t.mint, &t.rta); ix.accounts.pop();
        let res = tx!(e, &t.s, ix);
        check("token_release_too_few_accounts_rejected", has(&res, "NotEnoughAccountKeys"), format!("{:?}", res));
        let mut ix = release_ix(&e, &t, &t.mint, &t.rta); ix.accounts[2] = AccountMeta::new(t.st, false);
        let res = tx!(e, &t.s, ix);
        check("token_release_duplicate_vault_slot_rejected", has(&res, "InvalidAccountData"), format!("{:?}", res));
        let mut ix = release_ix(&e, &t, &t.mint, &t.rta); ix.accounts[5] = AccountMeta::new_readonly(t.mint, false);
        let res = tx!(e, &t.s, ix);
        check("token_release_duplicate_token_program_slot_rejected", has(&res, "InvalidAccountData"), format!("{:?}", res));
        let res = tx!(e, &t.s, release_ix(&e, &t, &t.mint, &t.rta));
        check("token_release_after_failed_attempts_still_works", res.is_ok() && tbal(&e, &t.rta) == amt, format!("{:?}", res));
    }
    // 6. reclaim: frozen recipient account blocks release; sender reclaims after releaseAt + 7 days
    {
        let mut e = env(); let t = setup(&mut e, 7);
        let x = Address::new_unique(); fund(&mut e, &x, 1_000_000_000); fund(&mut e, &frz(), 1_000_000_000);
        let has = |res: &Result<u64, String>, w: &str| res.as_ref().err().map_or(false, |m| m.contains(w));
        tx!(e, &t.s, create_ix(&e, &t, 7, &t.vta, amt, 60)).unwrap();
        let res = tx!(e, &frz(), spl_freeze_ix(&t.rta, &t.mint));
        let frozen = e.svm.get_account(&t.rta).map(|a| a.data[108] == 2).unwrap_or(false);
        check("token_freeze_recipient_account_with_real_spl_token", res.is_ok() && frozen, format!("{:?}", res));
        warp(&mut e, 60);
        let res = tx!(e, &x, release_ix(&e, &t, &t.mint, &t.rta));
        check("token_release_to_frozen_recipient_fails", res.is_err() && tbal(&e, &t.vta) == amt, format!("{:?}", res));
        let res = tx!(e, &t.s, cancel_ix(&e, &t, &t.s, &t.sta));
        check("token_cancel_after_timer_still_rejected", res.is_err(), format!("{:?}", res));
        warp(&mut e, WEEK - 1);
        let res = tx!(e, &t.s, reclaim_ix(&e, &t, &t.s, &t.sta));
        check("token_reclaim_before_7_days_rejected", has(&res, "InvalidArgument") && tbal(&e, &t.vta) == amt, format!("{:?}", res));
        warp(&mut e, 1);
        let mut short = reclaim_ix(&e, &t, &t.s, &t.sta); short.accounts.pop();
        let res = tx!(e, &t.s, short);
        check("token_reclaim_too_few_accounts_rejected", has(&res, "NotEnoughAccountKeys"), format!("{:?}", res));
        let xta = mk_ta(&mut e, &t.mint, &x, 0);
        let res = tx!(e, &x, reclaim_ix(&e, &t, &x, &xta));
        check("token_reclaim_by_non_sender_rejected", res.is_err() && tbal(&e, &t.vta) == amt, format!("{:?}", res));
        let res = tx!(e, &x, reclaim_ix(&e, &t, &x, &t.sta));
        check("token_reclaim_by_non_sender_to_sender_account_rejected", has(&res, "InvalidArgument"), format!("{:?}", res));
        let mut ns = reclaim_ix(&e, &t, &t.s, &t.sta); ns.accounts[0].is_signer = false;
        let res = tx!(e, &x, ns);
        check("token_reclaim_without_sender_signature_rejected", has(&res, "MissingRequiredSignature"), format!("{:?}", res));
        let (ta_rent, st_rent, s0) = (lam(&e, &t.vta), lam(&e, &t.st), lam(&e, &t.s));
        let res = tx!(e, &t.s, reclaim_ix(&e, &t, &t.s, &t.sta));
        check("token_reclaim_by_sender_after_7_days_closes_vault",
            res.is_ok() && tbal(&e, &t.sta) == 100_000_000 && gone(&e, &t.vta) && gone(&e, &t.st) && lam(&e, &t.s) == s0 + ta_rent + st_rent - FEE,
            format!("{:?}", res));
        let res = tx!(e, &t.s, reclaim_ix(&e, &t, &t.s, &t.sta));
        check("token_reclaim_twice_rejected", res.is_err(), format!("{:?}", res));
    }
    {
        let mut e = env(); let t = setup(&mut e, 8);
        let x = Address::new_unique(); fund(&mut e, &x, 1_000_000_000);
        tx!(e, &t.s, create_ix(&e, &t, 8, &t.vta, amt, 60)).unwrap();
        warp(&mut e, 60 + 3 * 86_400);
        let res = tx!(e, &x, release_ix(&e, &t, &t.mint, &t.rta));
        check("token_release_by_anyone_during_7_day_window", res.is_ok() && tbal(&e, &t.rta) == amt && gone(&e, &t.vta), format!("{:?}", res));
        warp(&mut e, WEEK);
        let res = tx!(e, &t.s, reclaim_ix(&e, &t, &t.s, &t.sta));
        check("token_reclaim_after_release_rejected", res.is_err(), format!("{:?}", res));
    }
    // 7. declared id: the same .so loaded at any other address rejects every instruction
    {
        let e0 = env();
        check("token_program_loaded_at_declared_id", e0.prog == declared("tokenProgram") && e0.prog.to_string() == "8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo", e0.prog.to_string());
        let mut e = env_at(Address::new_unique()); let t = setup(&mut e, 9);
        let res = tx!(e, &t.s, create_ix(&e, &t, 9, &t.vta, amt, 60));
        check("token_create_at_other_program_id_rejected", res.as_ref().err().map_or(false, |m| m.contains("IncorrectProgramId")) && tbal(&e, &t.sta) == 100_000_000 && tbal(&e, &t.vta) == 0, format!("{:?}", res));
        let res = tx!(e, &t.s, cancel_ix(&e, &t, &t.s, &t.sta));
        check("token_cancel_at_other_program_id_rejected", res.as_ref().err().map_or(false, |m| m.contains("IncorrectProgramId")), format!("{:?}", res));
    }
    println!("\n{pass} passed, {fail} failed"); if fail > 0 { std::process::exit(1) }
}
