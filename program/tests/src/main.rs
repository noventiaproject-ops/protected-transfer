// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
//! Local-only LiteSVM tests for protected_transfer.so. No keypairs are created anywhere:
//! signature verification is switched off and every address is a random test address, except the
//! program itself, which is loaded at its declared devnet id (no key for it is used here).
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

struct Env { svm: LiteSVM, prog: Address }

/// The devnet id the program declares (config/devnet-program-ids.json; same id as
/// program/ProtectedTransfer/DeclaredId.lean). The program fails with IncorrectProgramId anywhere else.
fn declared(key: &str) -> Address {
    let j = std::fs::read_to_string("../../config/devnet-program-ids.json").expect("config/devnet-program-ids.json");
    let k = format!("\"{key}\": \"");
    let i = j.find(&k).unwrap_or_else(|| panic!("{key} missing in config/devnet-program-ids.json")) + k.len();
    Address::from_str(&j[i..i + j[i..].find('"').unwrap()]).unwrap()
}

fn env() -> Env { env_at(declared("solProgram")) }

fn env_at(prog: Address) -> Env {
    let mut svm = LiteSVM::new().with_sigverify(false);
    let so = std::fs::read("../build/protected_transfer.so").expect("build the .so first");
    svm.add_program(prog, &so).unwrap();
    let mut clk = svm.get_sysvar::<Clock>();
    clk.unix_timestamp = 1_800_000_000;
    svm.set_sysvar::<Clock>(&clk);
    Env { svm, prog }
}

fn fund(svm: &mut LiteSVM, who: &Address, lamports: u64) {
    svm.set_account(*who, Account { lamports, data: vec![], owner: SYS, executable: false, rent_epoch: 0 }).unwrap();
}

fn send(e: &mut Env, payer: &Address, ix: Instruction) -> Result<u64, String> {
    let msg = Message::new_with_blockhash(&[ix], Some(payer), &e.svm.latest_blockhash());
    let n = msg.header.num_required_signatures as usize;
    let tx = Transaction { signatures: vec![Signature::default(); n], message: msg };
    let r = e.svm.send_transaction(tx).map(|m| m.compute_units_consumed).map_err(|f| format!("{:?}", f.err));
    e.svm.expire_blockhash();
    r
}

fn vault_of(prog: &Address, sender: &Address, nonce: u32) -> (Address, u8) {
    Address::find_program_address(&[&nonce.to_le_bytes(), sender.as_ref()], prog)
}

fn create_ix(e: &Env, sender: &Address, recip: &Address, nonce: u32, bump: u8, vault: &Address, amount: u64, delay: u64) -> Instruction {
    let rent = e.svm.minimum_balance_for_rent_exemption(96);
    let mut d = vec![0u8; 32];
    d[0] = 0; d[1..5].copy_from_slice(&nonce.to_le_bytes()); d[5] = bump;
    d[8..16].copy_from_slice(&amount.to_le_bytes());
    d[16..24].copy_from_slice(&delay.to_le_bytes());
    d[24..32].copy_from_slice(&rent.to_le_bytes());
    Instruction { program_id: e.prog, data: d, accounts: vec![
        AccountMeta::new(*sender, true), AccountMeta::new(*vault, false),
        AccountMeta::new_readonly(*recip, false), AccountMeta::new_readonly(SYS, false)] }
}
fn cancel_ix(e: &Env, sender: &Address, sender_signs: bool, vault: &Address) -> Instruction {
    Instruction { program_id: e.prog, data: vec![1], accounts: vec![
        AccountMeta::new(*sender, sender_signs), AccountMeta::new(*vault, false)] }
}
fn reclaim_ix(e: &Env, sender: &Address, sender_signs: bool, vault: &Address) -> Instruction {
    let mut ix = cancel_ix(e, sender, sender_signs, vault); ix.data = vec![3]; ix
}
const WEEK: i64 = 7 * 86_400;
fn release_ix(e: &Env, vault: &Address, recip: &Address, sender: &Address) -> Instruction {
    Instruction { program_id: e.prog, data: vec![2], accounts: vec![
        AccountMeta::new(*vault, false), AccountMeta::new(*recip, false), AccountMeta::new(*sender, false)] }
}
/// Must equal `minAmount` in program/ProtectedTransfer/Program.lean.
const MIN_AMOUNT: u64 = 1_000_000;
fn bal(e: &Env, a: &Address) -> u64 { e.svm.get_account(a).map(|x| x.lamports).unwrap_or(0) }
fn warp(e: &mut Env, secs: i64) { let mut c = e.svm.get_sysvar::<Clock>(); c.unix_timestamp += secs; e.svm.set_sysvar::<Clock>(&c); }

macro_rules! tx { ($e:ident, $p:expr, $ix:expr) => {{ let ix = $ix; send(&mut $e, $p, ix) }} }

fn main() {
    let mut pass = 0; let mut fail = 0;
    let mut check = |name: &str, ok: bool, info: String| { if ok { pass += 1; println!("PASS {name} {info}") } else { fail += 1; println!("FAIL {name} {info}") } };
    const SOL: u64 = 1_000_000_000;
    let amount = 2 * SOL;

    // 1. create + cancel by sender before the timer
    {
        let mut e = env();
        let (s, r) = (Address::new_unique(), Address::new_unique());
        fund(&mut e.svm, &s, 10 * SOL);
        let (v, b) = vault_of(&e.prog, &s, 7);
        let res = tx!(e, &s, create_ix(&e, &s, &r, 7, b, &v, amount, 300));
        let rent = e.svm.minimum_balance_for_rent_exemption(96);
        let acc = e.svm.get_account(&v);
        check("create", res.is_ok() && acc.as_ref().map(|a| a.owner == e.prog && a.lamports == amount + rent && &a.data[8..40] == s.as_ref()).unwrap_or(false), format!("{:?}", res));
        let before = bal(&e, &s);
        let res = tx!(e, &s, cancel_ix(&e, &s, true, &v));
        check("cancel_by_sender_before_timer", res.is_ok() && bal(&e, &s) == before + amount + rent - 5000 && bal(&e, &v) == 0, format!("{:?}", res));
        let res = tx!(e, &s, cancel_ix(&e, &s, true, &v));
        check("cancel_twice_rejected", res.is_err(), format!("{:?}", res));
    }
    // 2. attackers cannot cancel; release before timer fails; release after timer pays recipient
    {
        let mut e = env();
        let (s, r, x) = (Address::new_unique(), Address::new_unique(), Address::new_unique());
        fund(&mut e.svm, &s, 10 * SOL); fund(&mut e.svm, &x, 10 * SOL);
        let (v, b) = vault_of(&e.prog, &s, 1);
        tx!(e, &s, create_ix(&e, &s, &r, 1, b, &v, amount, 300)).unwrap();
        let rent = e.svm.minimum_balance_for_rent_exemption(96);
        let res = tx!(e, &x, cancel_ix(&e, &x, true, &v));
        check("cancel_by_other_signer_rejected", res.is_err(), format!("{:?}", res));
        let res = tx!(e, &x, cancel_ix(&e, &s, false, &v));
        check("cancel_with_sender_not_signing_rejected", res.is_err(), format!("{:?}", res));
        let res = tx!(e, &x, release_ix(&e, &v, &r, &s));
        check("release_before_timer_rejected", res.is_err(), format!("{:?}", res));
        warp(&mut e, 300);
        let res = tx!(e, &s, cancel_ix(&e, &s, true, &v));
        check("cancel_after_timer_rejected", res.is_err(), format!("{:?}", res));
        let res = tx!(e, &x, release_ix(&e, &v, &x, &s));
        check("release_to_wrong_recipient_rejected", res.is_err(), format!("{:?}", res));
        let res = tx!(e, &x, release_ix(&e, &v, &r, &x));
        check("release_with_wrong_sender_rejected", res.is_err(), format!("{:?}", res));
        let (rb, sb) = (bal(&e, &r), bal(&e, &s));
        let res = tx!(e, &x, release_ix(&e, &v, &r, &s));
        check("release_by_anyone_after_timer", res.is_ok() && bal(&e, &r) == rb + amount && bal(&e, &s) == sb + rent && bal(&e, &v) == 0, format!("{:?}", res));
        let res = tx!(e, &x, release_ix(&e, &v, &r, &s));
        check("release_twice_rejected", res.is_err(), format!("{:?}", res));
    }
    // 3. create must use the real PDA; no re-create over a live vault; zero-data program account is not a vault
    {
        let mut e = env();
        let (s, r) = (Address::new_unique(), Address::new_unique());
        fund(&mut e.svm, &s, 10 * SOL);
        let (v, b) = vault_of(&e.prog, &s, 3);
        let res = tx!(e, &s, create_ix(&e, &s, &r, 3, b.wrapping_sub(1), &v, amount, 60));
        check("create_wrong_bump_rejected", res.is_err(), format!("{:?}", res));
        let fake = Address::new_unique();
        let res = tx!(e, &s, create_ix(&e, &s, &r, 3, b, &fake, amount, 60));
        check("create_non_pda_vault_rejected", res.is_err(), format!("{:?}", res));
        tx!(e, &s, create_ix(&e, &s, &r, 3, b, &v, amount, 60)).unwrap();
        let res = tx!(e, &s, create_ix(&e, &s, &r, 3, b, &v, amount, 60));
        check("create_over_live_vault_rejected", res.is_err(), format!("{:?}", res));
        let res = tx!(e, &s, create_ix(&e, &s, &s, 4, vault_of(&e.prog, &s, 4).1, &vault_of(&e.prog, &s, 4).0, amount, 60));
        check("create_to_self_rejected", res.is_err(), format!("{:?}", res));
        let res = tx!(e, &s, create_ix(&e, &s, &r, 5, vault_of(&e.prog, &s, 5).1, &vault_of(&e.prog, &s, 5).0, amount, 0));
        check("create_zero_delay_rejected", res.is_err(), format!("{:?}", res));
        let z = Address::new_unique();
        e.svm.set_account(z, Account { lamports: SOL, data: vec![0u8; 96], owner: e.prog, executable: false, rent_epoch: 0 }).unwrap();
        warp(&mut e, 1000);
        let res = tx!(e, &s, release_ix(&e, &z, &r, &s));
        check("uninitialized_program_account_rejected", res.is_err(), format!("{:?}", res));
        let res = tx!(e, &s, cancel_ix(&e, &s, true, &z));
        check("cancel_uninitialized_rejected", res.is_err(), format!("{:?}", res));
    }
    // 4. account-count and duplicate-slot checks (no instruction has a legitimate alias)
    {
        let mut e = env();
        let (s, r) = (Address::new_unique(), Address::new_unique());
        fund(&mut e.svm, &s, 10 * SOL);
        let (v, b) = vault_of(&e.prog, &s, 9);
        let has = |res: &Result<u64, String>, w: &str| res.as_ref().err().map_or(false, |m| m.contains(w));
        let mut ix = create_ix(&e, &s, &r, 9, b, &v, amount, 60); ix.accounts.pop();
        let res = tx!(e, &s, ix);
        check("create_too_few_accounts_rejected", has(&res, "NotEnoughAccountKeys"), format!("{:?}", res));
        let mut ix = create_ix(&e, &s, &r, 9, b, &v, amount, 60); ix.accounts[3] = AccountMeta::new_readonly(r, false);
        let res = tx!(e, &s, ix);
        check("create_duplicate_system_slot_rejected", has(&res, "InvalidAccountData"), format!("{:?}", res));
        tx!(e, &s, create_ix(&e, &s, &r, 9, b, &v, amount, 60)).unwrap();
        let mut ix = cancel_ix(&e, &s, true, &v); ix.accounts.pop();
        let res = tx!(e, &s, ix);
        check("cancel_too_few_accounts_rejected", has(&res, "NotEnoughAccountKeys"), format!("{:?}", res));
        let mut ix = cancel_ix(&e, &s, true, &v); ix.accounts[1] = AccountMeta::new(s, true);
        let res = tx!(e, &s, ix);
        check("cancel_duplicate_slot_rejected", has(&res, "InvalidAccountData"), format!("{:?}", res));
        warp(&mut e, 60);
        let mut ix = release_ix(&e, &v, &r, &s); ix.accounts.pop();
        let res = tx!(e, &s, ix);
        check("release_too_few_accounts_rejected", has(&res, "NotEnoughAccountKeys"), format!("{:?}", res));
        let mut ix = release_ix(&e, &v, &r, &s); ix.accounts[2] = AccountMeta::new(r, false);
        let res = tx!(e, &s, ix);
        check("release_duplicate_slot_rejected", has(&res, "InvalidAccountData"), format!("{:?}", res));
        let res = tx!(e, &s, release_ix(&e, &v, &r, &s));
        check("release_after_failed_attempts_still_works", res.is_ok(), format!("{:?}", res));
    }
    // 5. reclaim: only the sender, only from releaseAt + 7 days; release stays open to anyone meanwhile
    {
        let mut e = env();
        let (s, r, x) = (Address::new_unique(), Address::new_unique(), Address::new_unique());
        fund(&mut e.svm, &s, 10 * SOL); fund(&mut e.svm, &x, 10 * SOL);
        let rent = e.svm.minimum_balance_for_rent_exemption(96);
        let (v, b) = vault_of(&e.prog, &s, 20);
        tx!(e, &s, create_ix(&e, &s, &r, 20, b, &v, amount, 300)).unwrap();
        let (v2, b2) = vault_of(&e.prog, &s, 21);
        tx!(e, &s, create_ix(&e, &s, &r, 21, b2, &v2, amount, 300)).unwrap();
        let has = |res: &Result<u64, String>, w: &str| res.as_ref().err().map_or(false, |m| m.contains(w));
        let res = tx!(e, &s, reclaim_ix(&e, &s, true, &v));
        check("reclaim_before_timer_rejected", has(&res, "InvalidArgument"), format!("{:?}", res));
        warp(&mut e, 300 + WEEK - 1);
        let res = tx!(e, &s, reclaim_ix(&e, &s, true, &v));
        check("reclaim_one_second_before_7_days_rejected", has(&res, "InvalidArgument"), format!("{:?}", res));
        let rb = bal(&e, &r);
        let res = tx!(e, &x, release_ix(&e, &v2, &r, &s));
        check("release_by_anyone_during_7_day_window", res.is_ok() && bal(&e, &r) == rb + amount, format!("{:?}", res));
        warp(&mut e, 1);
        let mut short = reclaim_ix(&e, &s, true, &v); short.accounts.pop();
        let res = tx!(e, &s, short);
        check("reclaim_too_few_accounts_rejected", has(&res, "NotEnoughAccountKeys"), format!("{:?}", res));
        let res = tx!(e, &x, reclaim_ix(&e, &x, true, &v));
        check("reclaim_by_non_sender_rejected", res.is_err(), format!("{:?}", res));
        let res = tx!(e, &x, reclaim_ix(&e, &s, false, &v));
        check("reclaim_without_sender_signature_rejected", has(&res, "MissingRequiredSignature"), format!("{:?}", res));
        let sb = bal(&e, &s);
        let res = tx!(e, &s, reclaim_ix(&e, &s, true, &v));
        check("reclaim_by_sender_after_7_days", res.is_ok() && bal(&e, &s) == sb + amount + rent - 5000 && bal(&e, &v) == 0, format!("{:?}", res));
        let res = tx!(e, &x, release_ix(&e, &v, &r, &s));
        check("release_after_reclaim_rejected", res.is_err(), format!("{:?}", res));
        let res = tx!(e, &s, reclaim_ix(&e, &s, true, &v));
        check("reclaim_twice_rejected", res.is_err(), format!("{:?}", res));
    }
    // 6. on-chain minimum amount (MIN_AMOUNT = minAmount in Program.lean): Custom(1) below it
    {
        let mut e = env();
        let s = Address::new_unique();
        fund(&mut e.svm, &s, 10 * SOL);
        let has = |res: &Result<u64, String>, w: &str| res.as_ref().err().map_or(false, |m| m.contains(w));
        check("min_amount_covers_litesvm_rent_exempt_zero", e.svm.minimum_balance_for_rent_exemption(0) <= MIN_AMOUNT, format!("{}", e.svm.minimum_balance_for_rent_exemption(0)));
        let fresh = Address::new_unique(); // brand-new recipient, never funded
        let (v, b) = vault_of(&e.prog, &s, 30);
        let res = tx!(e, &s, create_ix(&e, &s, &fresh, 30, b, &v, MIN_AMOUNT - 1, 60));
        check("create_below_min_amount_rejected", has(&res, "Custom(1)") && bal(&e, &v) == 0, format!("{:?}", res));
        let res = tx!(e, &s, create_ix(&e, &s, &fresh, 30, b, &v, 1_000, 60));
        check("create_1000_lamports_rejected_on_chain", has(&res, "Custom(1)") && bal(&e, &v) == 0, format!("{:?}", res));
        let res = tx!(e, &s, create_ix(&e, &s, &fresh, 30, b, &v, 0, 60));
        check("create_zero_amount_still_rejected", has(&res, "InvalidArgument"), format!("{:?}", res));
        let res = tx!(e, &s, create_ix(&e, &s, &fresh, 30, b, &v, MIN_AMOUNT, 60));
        check("create_exactly_min_amount_accepted", res.is_ok(), format!("{:?}", res));
        warp(&mut e, 60);
        let x = Address::new_unique(); fund(&mut e.svm, &x, SOL);
        let res = tx!(e, &x, release_ix(&e, &v, &fresh, &s));
        check("release_min_amount_to_brand_new_recipient", res.is_ok() && bal(&e, &fresh) == MIN_AMOUNT && bal(&e, &v) == 0, format!("{:?}", res));
    }
    // 7. declared id: the same .so loaded at any other address rejects every instruction
    {
        let e0 = env();
        check("program_loaded_at_declared_id", e0.prog == declared("solProgram") && e0.prog.to_string() == "98nkVrG2a1agCdsSVQxGjJDZsn5kVrjU7paHbUrkpR5D", e0.prog.to_string());
        let mut e = env_at(Address::new_unique());
        let (s, r) = (Address::new_unique(), Address::new_unique());
        fund(&mut e.svm, &s, 10 * SOL);
        let (v, b) = vault_of(&e.prog, &s, 40);
        let res = tx!(e, &s, create_ix(&e, &s, &r, 40, b, &v, amount, 60));
        check("create_at_other_program_id_rejected", res.as_ref().err().map_or(false, |m| m.contains("IncorrectProgramId")) && bal(&e, &v) == 0, format!("{:?}", res));
        let res = tx!(e, &s, cancel_ix(&e, &s, true, &v));
        check("cancel_at_other_program_id_rejected", res.as_ref().err().map_or(false, |m| m.contains("IncorrectProgramId")), format!("{:?}", res));
        let res = tx!(e, &s, release_ix(&e, &v, &r, &s));
        check("release_at_other_program_id_rejected", res.as_ref().err().map_or(false, |m| m.contains("IncorrectProgramId")), format!("{:?}", res));
    }
    println!("\n{pass} passed, {fail} failed");
    if fail > 0 { std::process::exit(1) }
}
