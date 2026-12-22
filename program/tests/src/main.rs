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

/// The upgradeable loader: the owner of every program data account.
fn loader() -> Address { Address::from_str("BPFLoaderUpgradeab1e11111111111111111111111").unwrap() }
/// The pause account of a program: seeds ["PAUS", program id] (ProtectedTransfer/PauseIds.lean holds the same address).
fn pause_of(prog: &Address) -> Address { Address::find_program_address(&[b"PAUS", prog.as_ref()], prog).0 }
/// The program data account of a program, where its upgrade authority is written.
fn progdata_of(prog: &Address) -> Address { Address::find_program_address(&[prog.as_ref()], &loader()).0 }
/// Write `authority` (or none) as the upgrade authority in the program data account, keeping the program bytes
/// when LiteSVM made one. No key is involved: signature checks are off and the authority is a test address.
fn set_upgrade_authority(svm: &mut LiteSVM, prog: &Address, authority: Option<&Address>) {
    let pd = progdata_of(prog);
    let mut acc = svm.get_account(&pd).unwrap_or(Account { lamports: 1_000_000_000, data: vec![], owner: loader(), executable: false, rent_epoch: 0 });
    if acc.data.len() < 45 { acc.data.resize(45, 0); }
    acc.data[0..4].copy_from_slice(&3u32.to_le_bytes());
    acc.owner = loader();
    match authority { Some(a) => { acc.data[12] = 1; acc.data[13..45].copy_from_slice(a.as_ref()); } None => { acc.data[12] = 0; for b in &mut acc.data[13..45] { *b = 0; } } }
    svm.set_account(pd, acc).unwrap();
}
fn set_pause_ix_with(prog: &Address, who: &Address, flag: u8, pause: &Address, progdata: &Address, rent: u64) -> Instruction {
    let mut d = vec![0u8; 16]; d[0] = 5; d[1] = flag; d[8..16].copy_from_slice(&rent.to_le_bytes());
    Instruction { program_id: *prog, data: d, accounts: vec![
        AccountMeta::new(*who, true), AccountMeta::new(*pause, false),
        AccountMeta::new_readonly(*progdata, false), AccountMeta::new_readonly(SYS, false)] }
}
fn set_pause_ix(e: &Env, who: &Address, flag: u8) -> Instruction {
    set_pause_ix_with(&e.prog, who, flag, &pause_of(&e.prog), &progdata_of(&e.prog), e.svm.minimum_balance_for_rent_exemption(48))
}
fn set_guardian_ix(e: &Env, who: &Address, guardian: &[u8; 32]) -> Instruction {
    let mut d = vec![0u8; 48]; d[0] = 6; d[8..16].copy_from_slice(&e.svm.minimum_balance_for_rent_exemption(48).to_le_bytes()); d[16..48].copy_from_slice(guardian);
    Instruction { program_id: e.prog, data: d, accounts: vec![
        AccountMeta::new(*who, true), AccountMeta::new(pause_of(&e.prog), false),
        AccountMeta::new_readonly(progdata_of(&e.prog), false), AccountMeta::new_readonly(SYS, false)] }
}
/// The pause flag as the account holds it; None when the account was not made yet.
fn paused(e: &Env) -> Option<u8> { e.svm.get_account(&pause_of(&e.prog)).filter(|a| a.owner == e.prog && a.data.len() == 48).map(|a| a.data[8]) }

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
        AccountMeta::new_readonly(*recip, false), AccountMeta::new_readonly(SYS, false),
        AccountMeta::new_readonly(pause_of(&e.prog), false)] }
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
/// Must equal `maxAmount` in program/ProtectedTransfer/Program.lean.
const MAX_AMOUNT: u64 = 5_000_000_000;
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
    // 8. the SOL ceiling: one lamport above it is refused with Custom(3); the ceiling itself is taken
    {
        let mut e = env();
        let (s, r) = (Address::new_unique(), Address::new_unique());
        fund(&mut e.svm, &s, 20 * SOL);
        let (v, b) = vault_of(&e.prog, &s, 50);
        let res = tx!(e, &s, create_ix(&e, &s, &r, 50, b, &v, MAX_AMOUNT + 1, 60));
        check("create_above_ceiling_rejected", res.as_ref().err().map_or(false, |m| m.contains("Custom(3)")) && bal(&e, &v) == 0, format!("{:?}", res));
        let res = tx!(e, &s, create_ix(&e, &s, &r, 50, b, &v, MAX_AMOUNT, 60));
        check("create_at_ceiling", res.is_ok() && bal(&e, &v) == MAX_AMOUNT + e.svm.minimum_balance_for_rent_exemption(96), format!("{:?}", res));
    }
    // 9. the pause: only new creates stop; cancel, release and reclaim of vaults made before it go on
    {
        let mut e = env();
        let (auth, x, r) = (Address::new_unique(), Address::new_unique(), Address::new_unique());
        let (s1, s2, s3, s4) = (Address::new_unique(), Address::new_unique(), Address::new_unique(), Address::new_unique());
        for a in [&auth, &x, &s1, &s2, &s3, &s4] { fund(&mut e.svm, a, 10 * SOL); }
        set_upgrade_authority(&mut e.svm, &e.prog.clone(), Some(&auth));
        let rent = e.svm.minimum_balance_for_rent_exemption(96);
        // a create names the pause account of this program and no other
        let (v0, b0) = vault_of(&e.prog, &s4, 60);
        let mut wrong = create_ix(&e, &s4, &r, 60, b0, &v0, amount, 300);
        wrong.accounts[4] = AccountMeta::new_readonly(Address::new_unique(), false);
        let res = tx!(e, &s4, wrong);
        check("create_with_other_pause_account_rejected", res.is_err() && bal(&e, &v0) == 0, format!("{:?}", res));
        let mut short = create_ix(&e, &s4, &r, 60, b0, &v0, amount, 300);
        short.accounts.pop();
        let res = tx!(e, &s4, short);
        check("create_without_pause_account_rejected", res.as_ref().err().map_or(false, |m| m.contains("NotEnoughAccountKeys")) && bal(&e, &v0) == 0, format!("{:?}", res));
        // three vaults made before the pause
        let (v1, b1) = vault_of(&e.prog, &s1, 61); tx!(e, &s1, create_ix(&e, &s1, &r, 61, b1, &v1, amount, 300)).unwrap();
        let (v2, b2) = vault_of(&e.prog, &s2, 62); tx!(e, &s2, create_ix(&e, &s2, &r, 62, b2, &v2, amount, 300)).unwrap();
        let (v3, b3) = vault_of(&e.prog, &s3, 63); tx!(e, &s3, create_ix(&e, &s3, &r, 63, b3, &v3, amount, 300)).unwrap();
        check("pause_account_not_made_reads_as_not_paused", paused(&e).is_none(), format!("{:?}", paused(&e)));
        // a stranger cannot pause, with the real program data or with one of its own making
        let res = tx!(e, &x, set_pause_ix(&e, &x, 1));
        check("pause_by_stranger_rejected", res.is_err() && paused(&e).is_none(), format!("{:?}", res));
        let fake = Address::new_unique();
        let mut fd = vec![0u8; 45]; fd[0] = 3; fd[12] = 1; fd[13..45].copy_from_slice(x.as_ref());
        e.svm.set_account(fake, Account { lamports: SOL, data: fd, owner: loader(), executable: false, rent_epoch: 0 }).unwrap();
        let res = tx!(e, &x, set_pause_ix_with(&e.prog, &x, 1, &pause_of(&e.prog), &fake, rent));
        check("pause_with_other_program_data_rejected", res.is_err() && paused(&e).is_none(), format!("{:?}", res));
        let res = tx!(e, &x, set_pause_ix_with(&e.prog, &x, 1, &Address::new_unique(), &progdata_of(&e.prog), rent));
        check("pause_of_other_account_rejected", res.is_err(), format!("{:?}", res));
        // a flag that is neither 0 nor 1 is refused even from the upgrade authority
        let res = tx!(e, &auth, set_pause_ix(&e, &auth, 2));
        check("pause_flag_two_rejected", res.is_err() && paused(&e).is_none(), format!("{:?}", res));
        // the upgrade authority pauses: the account is made on this first use
        let res = tx!(e, &auth, set_pause_ix(&e, &auth, 1));
        check("pause_by_upgrade_authority", res.is_ok() && paused(&e) == Some(1), format!("{:?}", res));
        let res = tx!(e, &s4, create_ix(&e, &s4, &r, 60, b0, &v0, amount, 300));
        check("create_while_paused_rejected", res.as_ref().err().map_or(false, |m| m.contains("Custom(2)")) && bal(&e, &v0) == 0, format!("{:?}", res));
        // every exit works while paused
        let before = bal(&e, &s1);
        let res = tx!(e, &s1, cancel_ix(&e, &s1, true, &v1));
        check("cancel_while_paused", res.is_ok() && bal(&e, &s1) == before + amount + rent - 5000 && bal(&e, &v1) == 0, format!("{:?}", res));
        warp(&mut e, 300);
        let (rb, sb) = (bal(&e, &r), bal(&e, &s2));
        let res = tx!(e, &x, release_ix(&e, &v2, &r, &s2));
        check("release_while_paused", res.is_ok() && bal(&e, &r) == rb + amount && bal(&e, &s2) == sb + rent && bal(&e, &v2) == 0, format!("{:?}", res));
        warp(&mut e, WEEK);
        let before = bal(&e, &s3);
        let res = tx!(e, &s3, reclaim_ix(&e, &s3, true, &v3));
        check("reclaim_while_paused", res.is_ok() && bal(&e, &s3) == before + amount + rent - 5000 && bal(&e, &v3) == 0, format!("{:?}", res));
        // a stranger cannot resume; the upgrade authority can, and creates go on
        let res = tx!(e, &x, set_pause_ix(&e, &x, 0));
        check("resume_by_stranger_rejected", res.is_err() && paused(&e) == Some(1), format!("{:?}", res));
        let res = tx!(e, &auth, set_pause_ix(&e, &auth, 0));
        check("resume_by_upgrade_authority", res.is_ok() && paused(&e) == Some(0), format!("{:?}", res));
        let res = tx!(e, &s4, create_ix(&e, &s4, &r, 60, b0, &v0, amount, 300));
        check("create_after_resume", res.is_ok() && bal(&e, &v0) == amount + rent, format!("{:?}", res));
        // the guardian: named by the upgrade authority only; it can pause and cannot resume
        let g = Address::new_unique(); fund(&mut e.svm, &g, SOL);
        let res = tx!(e, &x, set_guardian_ix(&e, &x, &x.to_bytes()));
        check("guardian_named_by_stranger_rejected", res.is_err(), format!("{:?}", res));
        let res = tx!(e, &g, set_pause_ix(&e, &g, 1));
        check("pause_by_key_not_yet_guardian_rejected", res.is_err() && paused(&e) == Some(0), format!("{:?}", res));
        let res = tx!(e, &auth, set_guardian_ix(&e, &auth, &g.to_bytes()));
        check("guardian_named_by_upgrade_authority", res.is_ok() && paused(&e) == Some(0), format!("{:?}", res));
        let res = tx!(e, &g, set_pause_ix(&e, &g, 1));
        check("pause_by_guardian", res.is_ok() && paused(&e) == Some(1), format!("{:?}", res));
        let res = tx!(e, &g, set_pause_ix(&e, &g, 0));
        check("resume_by_guardian_rejected", res.is_err() && paused(&e) == Some(1), format!("{:?}", res));
        let res = tx!(e, &s4, cancel_ix(&e, &s4, true, &v0));
        check("cancel_while_paused_by_guardian", res.is_ok() && bal(&e, &v0) == 0, format!("{:?}", res));
        // the guardian is removed: it can no longer pause
        tx!(e, &auth, set_pause_ix(&e, &auth, 0)).unwrap();
        let res = tx!(e, &auth, set_guardian_ix(&e, &auth, &[0u8; 32]));
        check("guardian_removed", res.is_ok(), format!("{:?}", res));
        let res = tx!(e, &g, set_pause_ix(&e, &g, 1));
        check("pause_by_removed_guardian_rejected", res.is_err() && paused(&e) == Some(0), format!("{:?}", res));
        // a program with no upgrade authority: nobody resumes or pauses through that role
        set_upgrade_authority(&mut e.svm, &e.prog.clone(), None);
        let res = tx!(e, &auth, set_pause_ix(&e, &auth, 1));
        check("pause_with_no_upgrade_authority_rejected", res.is_err() && paused(&e) == Some(0), format!("{:?}", res));
    }
    println!("\n{pass} passed, {fail} failed");
    if fail > 0 { std::process::exit(1) }
}
