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

/// `auth`: the test address written as the upgrade authority of the program (no key exists for it).
struct Env { svm: LiteSVM, prog: Address, auth: Address }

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
    let auth = Address::new_unique();
    svm.set_account(auth, Account { lamports: 10_000_000_000, data: vec![], owner: SYS, executable: false, rent_epoch: 0 }).unwrap();
    set_upgrade_authority(&mut svm, &prog, &auth);
    Env { svm, prog, auth }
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
/// A vault's accounts with the mint on the list (ceiling 1,000 tokens), as every create needs it.
fn setup(e: &mut Env, nonce: u32) -> T {
    let t = setup_unlisted(e, nonce);
    let auth = e.auth;
    let _ = send(e, &auth, set_mint_cap_ix(e, &auth, &t.mint, 1_000_000_000));
    t
}
fn setup_unlisted(e: &mut Env, nonce: u32) -> T {
    let (s, r) = (Address::new_unique(), Address::new_unique());
    fund(e, &s, 10_000_000_000);
    let mint = mk_mint(e, 6);
    let sta = mk_ta(e, &mint, &s, 100_000_000);
    let rta = mk_ta(e, &mint, &r, 0);
    let (st, bump) = Address::find_program_address(&[&nonce.to_le_bytes(), s.as_ref()], &e.prog);
    let vta = mk_ta(e, &mint, &st, 0);
    T { s, r, mint, sta, rta, st, bump, vta }
}
/// The upgradeable loader: the owner of every program data account.
fn loader() -> Address { Address::from_str("BPFLoaderUpgradeab1e11111111111111111111111").unwrap() }
/// The pause account of a program: seeds ["PAUS", program id] (ProtectedTransfer/PauseIds.lean holds the same address).
fn pause_of(prog: &Address) -> Address { Address::find_program_address(&[b"PAUS", prog.as_ref()], prog).0 }
fn progdata_of(prog: &Address) -> Address { Address::find_program_address(&[prog.as_ref()], &loader()).0 }
/// Write `authority` as the upgrade authority in the program data account, keeping the program bytes when
/// LiteSVM made one. No key is involved: signature checks are off and the authority is a test address.
fn set_upgrade_authority(svm: &mut LiteSVM, prog: &Address, authority: &Address) {
    let pd = progdata_of(prog);
    let mut acc = svm.get_account(&pd).unwrap_or(Account { lamports: 1_000_000_000, data: vec![], owner: loader(), executable: false, rent_epoch: 0 });
    if acc.data.len() < 45 { acc.data.resize(45, 0); }
    acc.data[0..4].copy_from_slice(&3u32.to_le_bytes());
    acc.owner = loader();
    acc.data[12] = 1; acc.data[13..45].copy_from_slice(authority.as_ref());
    svm.set_account(pd, acc).unwrap();
}
fn set_pause_ix(e: &Env, who: &Address, flag: u8) -> Instruction {
    let mut d = vec![0u8; 16]; d[0] = 5; d[1] = flag; d[8..16].copy_from_slice(&e.svm.minimum_balance_for_rent_exemption(48).to_le_bytes());
    Instruction { program_id: e.prog, data: d, accounts: vec![
        AccountMeta::new(*who, true), AccountMeta::new(pause_of(&e.prog), false),
        AccountMeta::new_readonly(progdata_of(&e.prog), false), AccountMeta::new_readonly(SYS, false)] }
}
/// The mint list of the token program: seeds ["MINT", program id] (ProtectedTransfer/PauseIds.lean holds the same address).
fn mints_of(prog: &Address) -> Address { Address::find_program_address(&[b"MINT", prog.as_ref()], prog).0 }
fn set_mint_cap_ix(e: &Env, who: &Address, mint: &Address, cap: u64) -> Instruction {
    let mut d = vec![0u8; 56]; d[0] = 7; d[8..16].copy_from_slice(&e.svm.minimum_balance_for_rent_exemption(336).to_le_bytes());
    d[16..24].copy_from_slice(&cap.to_le_bytes()); d[24..56].copy_from_slice(mint.as_ref());
    Instruction { program_id: e.prog, data: d, accounts: vec![
        AccountMeta::new(*who, true), AccountMeta::new(mints_of(&e.prog), false),
        AccountMeta::new_readonly(progdata_of(&e.prog), false), AccountMeta::new_readonly(SYS, false)] }
}
fn set_guardian_ix(e: &Env, who: &Address, guardian: &Address) -> Instruction {
    let mut d = vec![0u8; 48]; d[0] = 6; d[8..16].copy_from_slice(&e.svm.minimum_balance_for_rent_exemption(48).to_le_bytes());
    d[16..48].copy_from_slice(guardian.as_ref());
    Instruction { program_id: e.prog, data: d, accounts: vec![
        AccountMeta::new(*who, true), AccountMeta::new(pause_of(&e.prog), false),
        AccountMeta::new_readonly(progdata_of(&e.prog), false), AccountMeta::new_readonly(SYS, false)] }
}
/// The ceiling the list holds for `mint`, and how many entries hold it. None: the list was not made.
fn cap_of(e: &Env, mint: &Address) -> Option<(u64, usize)> {
    let a = e.svm.get_account(&mints_of(&e.prog)).filter(|a| a.owner == e.prog && a.data.len() == 336)?;
    let hits: Vec<u64> = (0..8).map(|i| 16 + 40 * i).filter(|&o| &a.data[o..o + 32] == mint.as_ref())
        .map(|o| u64::from_le_bytes(a.data[o + 32..o + 40].try_into().unwrap())).filter(|&c| c != 0).collect();
    Some((hits.first().copied().unwrap_or(0), hits.len()))
}
fn listed_count(e: &Env) -> usize {
    e.svm.get_account(&mints_of(&e.prog)).map_or(0, |a| (0..8).filter(|i| a.data.len() == 336 && a.data[48 + 40 * i..56 + 40 * i] != [0u8; 8]).count())
}
fn paused(e: &Env) -> Option<u8> { e.svm.get_account(&pause_of(&e.prog)).filter(|a| a.owner == e.prog && a.data.len() == 48).map(|a| a.data[8]) }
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
        AccountMeta::new_readonly(SYS, false), AccountMeta::new_readonly(tp, false),
        AccountMeta::new_readonly(pause_of(&e.prog), false), AccountMeta::new_readonly(mints_of(&e.prog), false)] }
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
    // 8. the pause: new token creates stop; cancel and release of vaults made before it go on
    {
        let mut e = env();
        let (t1, t2, t3) = (setup(&mut e, 70), setup(&mut e, 71), setup(&mut e, 72));
        let (auth, x) = (Address::new_unique(), Address::new_unique());
        fund(&mut e, &auth, 1_000_000_000); fund(&mut e, &x, 1_000_000_000);
        let prog = e.prog;
        set_upgrade_authority(&mut e.svm, &prog, &auth);
        let amt = 5_000_000u64;
        tx!(e, &t1.s, create_ix(&e, &t1, 70, &t1.vta, amt, 60)).unwrap();
        tx!(e, &t2.s, create_ix(&e, &t2, 71, &t2.vta, amt, 60)).unwrap();
        let mut wrong = create_ix(&e, &t3, 72, &t3.vta, amt, 60);
        let last = wrong.accounts.len() - 2;
        wrong.accounts[last] = AccountMeta::new_readonly(Address::new_unique(), false);
        let res = tx!(e, &t3.s, wrong);
        check("token_create_with_other_pause_account_rejected", res.is_err() && tbal(&e, &t3.vta) == 0, format!("{:?}", res));
        let res = tx!(e, &x, set_pause_ix(&e, &x, 1));
        check("token_pause_by_stranger_rejected", res.is_err() && paused(&e).is_none(), format!("{:?}", res));
        let res = tx!(e, &auth, set_pause_ix(&e, &auth, 1));
        check("token_pause_by_upgrade_authority", res.is_ok() && paused(&e) == Some(1), format!("{:?}", res));
        let res = tx!(e, &t3.s, create_ix(&e, &t3, 72, &t3.vta, amt, 60));
        check("token_create_while_paused_rejected", res.as_ref().err().map_or(false, |m| m.contains("Custom(2)")) && tbal(&e, &t3.vta) == 0, format!("{:?}", res));
        let before = tbal(&e, &t1.sta);
        let res = tx!(e, &t1.s, cancel_ix(&e, &t1, &t1.s, &t1.sta));
        check("token_cancel_while_paused", res.is_ok() && tbal(&e, &t1.sta) == before + amt && gone(&e, &t1.vta), format!("{:?}", res));
        warp(&mut e, 60);
        let res = tx!(e, &x, release_ix(&e, &t2, &t2.mint, &t2.rta));
        check("token_release_while_paused", res.is_ok() && tbal(&e, &t2.rta) == amt && gone(&e, &t2.vta), format!("{:?}", res));
        let res = tx!(e, &x, set_pause_ix(&e, &x, 0));
        check("token_resume_by_stranger_rejected", res.is_err() && paused(&e) == Some(1), format!("{:?}", res));
        let res = tx!(e, &auth, set_pause_ix(&e, &auth, 0));
        check("token_resume_by_upgrade_authority", res.is_ok() && paused(&e) == Some(0), format!("{:?}", res));
        let res = tx!(e, &t3.s, create_ix(&e, &t3, 72, &t3.vta, amt, 60));
        check("token_create_after_resume", res.is_ok() && tbal(&e, &t3.vta) == amt, format!("{:?}", res));
    }
    // 9. the mint list: a create needs the mint on the list and the amount inside its ceiling
    {
        let mut e = env();
        let (auth, x, g) = (e.auth, Address::new_unique(), Address::new_unique());
        fund(&mut e, &x, 1_000_000_000); fund(&mut e, &g, 1_000_000_000);
        let cap = 500_000_000u64;
        let t = setup_unlisted(&mut e, 80);
        let big = mk_ta(&mut e, &t.mint, &t.s, 2_000_000_000);
        let mk = |e: &Env, n: u32, vta: &Address, a: u64| create_ix_with(e, &t, n, &t.mint, &big, vta, tok(), a, 60);
        let res = tx!(e, &t.s, mk(&e, 80, &t.vta, amt));
        check("token_create_with_list_not_made_rejected", res.as_ref().err().map_or(false, |m| m.contains("Custom(100)")) && tbal(&e, &t.vta) == 0, format!("{:?}", res));
        let res = tx!(e, &x, set_mint_cap_ix(&e, &x, &t.mint, cap));
        check("token_set_mint_cap_by_stranger_rejected", res.is_err() && cap_of(&e, &t.mint).is_none(), format!("{:?}", res));
        tx!(e, &auth, set_guardian_ix(&e, &auth, &g)).unwrap();
        let res = tx!(e, &g, set_mint_cap_ix(&e, &g, &t.mint, cap));
        check("token_set_mint_cap_by_guardian_rejected", res.is_err() && cap_of(&e, &t.mint).is_none(), format!("{:?}", res));
        let other = mk_mint(&mut e, 6);
        let res = tx!(e, &auth, set_mint_cap_ix(&e, &auth, &other, cap));
        check("token_set_mint_cap_by_upgrade_authority", res.is_ok() && cap_of(&e, &other) == Some((cap, 1)), format!("{:?}", res));
        let res = tx!(e, &t.s, mk(&e, 80, &t.vta, amt));
        check("token_create_with_mint_not_listed_rejected", res.as_ref().err().map_or(false, |m| m.contains("Custom(100)")) && tbal(&e, &t.vta) == 0, format!("{:?}", res));
        tx!(e, &auth, set_mint_cap_ix(&e, &auth, &t.mint, cap)).unwrap();
        let mut wrong = mk(&e, 80, &t.vta, amt);
        let last = wrong.accounts.len() - 1;
        wrong.accounts[last] = AccountMeta::new_readonly(pause_of(&e.prog), false);
        let res = tx!(e, &t.s, wrong);
        check("token_create_with_other_list_account_rejected", res.is_err() && tbal(&e, &t.vta) == 0, format!("{:?}", res));
        let res = tx!(e, &t.s, mk(&e, 80, &t.vta, cap + 1));
        check("token_create_above_mint_cap_rejected", res.as_ref().err().map_or(false, |m| m.contains("Custom(3)")) && tbal(&e, &t.vta) == 0, format!("{:?}", res));
        let res = tx!(e, &t.s, mk(&e, 80, &t.vta, cap));
        check("token_create_at_mint_cap", res.is_ok() && tbal(&e, &t.vta) == cap, format!("{:?}", res));
        // a new ceiling replaces the old one in the same entry
        let res = tx!(e, &auth, set_mint_cap_ix(&e, &auth, &t.mint, 10_000_000));
        check("token_mint_cap_update_keeps_one_entry", res.is_ok() && cap_of(&e, &t.mint) == Some((10_000_000, 1)) && listed_count(&e) == 2, format!("{:?}", res));
        let (st2, _) = Address::find_program_address(&[&81u32.to_le_bytes(), t.s.as_ref()], &e.prog);
        let vta2 = mk_ta(&mut e, &t.mint, &st2, 0);
        let mut t2 = T { s: t.s, r: t.r, mint: t.mint, sta: big, rta: t.rta, st: st2, bump: 0, vta: vta2 };
        t2.bump = Address::find_program_address(&[&81u32.to_le_bytes(), t.s.as_ref()], &e.prog).1;
        let mk2 = |e: &Env, a: u64| create_ix_with(e, &t2, 81, &t2.mint, &big, &t2.vta, tok(), a, 60);
        let res = tx!(e, &t.s, mk2(&e, 10_000_001));
        check("token_create_above_lowered_cap_rejected", res.as_ref().err().map_or(false, |m| m.contains("Custom(3)")), format!("{:?}", res));
        // removal: by the authority only, and only of a mint that is listed
        let res = tx!(e, &x, set_mint_cap_ix(&e, &x, &t.mint, 0));
        check("token_mint_removal_by_stranger_rejected", res.is_err() && cap_of(&e, &t.mint) == Some((10_000_000, 1)), format!("{:?}", res));
        let unlisted = mk_mint(&mut e, 6);
        let res = tx!(e, &auth, set_mint_cap_ix(&e, &auth, &unlisted, 0));
        check("token_removal_of_unlisted_mint_rejected", res.is_err() && listed_count(&e) == 2, format!("{:?}", res));
        let res = tx!(e, &auth, set_mint_cap_ix(&e, &auth, &SYS, cap));
        check("token_set_cap_for_zero_mint_rejected", res.is_err() && listed_count(&e) == 2, format!("{:?}", res));
        let res = tx!(e, &auth, set_mint_cap_ix(&e, &auth, &t.mint, 0));
        check("token_mint_removed", res.is_ok() && cap_of(&e, &t.mint) == Some((0, 0)) && cap_of(&e, &other) == Some((cap, 1)), format!("{:?}", res));
        let res = tx!(e, &t.s, mk2(&e, amt));
        check("token_create_after_mint_removed_rejected", res.as_ref().err().map_or(false, |m| m.contains("Custom(100)")) && tbal(&e, &t2.vta) == 0, format!("{:?}", res));
        // the vault made while the mint was listed pays out with the mint off the list
        let tv = T { s: t.s, r: t.r, mint: t.mint, sta: big, rta: t.rta, st: t.st, bump: t.bump, vta: t.vta };
        warp(&mut e, 60);
        let res = tx!(e, &x, release_ix(&e, &tv, &tv.mint, &tv.rta));
        check("token_release_after_mint_removed", res.is_ok() && tbal(&e, &tv.rta) == cap && gone(&e, &tv.vta), format!("{:?}", res));
        // the list holds 8 mints and no more; a removal frees a place
        let mut more = vec![];
        for _ in 0..7 { let m = mk_mint(&mut e, 6); tx!(e, &auth, set_mint_cap_ix(&e, &auth, &m, cap)).unwrap(); more.push(m); }
        let ninth = mk_mint(&mut e, 6);
        let res = tx!(e, &auth, set_mint_cap_ix(&e, &auth, &ninth, cap));
        check("token_ninth_mint_rejected", res.is_err() && listed_count(&e) == 8, format!("{:?}", res));
        let res = tx!(e, &auth, set_mint_cap_ix(&e, &auth, &more[6], 7));
        check("token_update_in_full_list", res.is_ok() && cap_of(&e, &more[6]) == Some((7, 1)) && listed_count(&e) == 8, format!("{:?}", res));
        tx!(e, &auth, set_mint_cap_ix(&e, &auth, &more[2], 0)).unwrap();
        let res = tx!(e, &auth, set_mint_cap_ix(&e, &auth, &ninth, cap));
        check("token_mint_takes_freed_place", res.is_ok() && cap_of(&e, &ninth) == Some((cap, 1)) && listed_count(&e) == 8 && cap_of(&e, &other) == Some((cap, 1)), format!("{:?}", res));
    }
    // 10. a vault of a mint that left the list: cancel works as before
    {
        let mut e = env(); let t = setup(&mut e, 90); let auth = e.auth;
        tx!(e, &t.s, create_ix(&e, &t, 90, &t.vta, amt, 60)).unwrap();
        tx!(e, &auth, set_mint_cap_ix(&e, &auth, &t.mint, 0)).unwrap();
        let res = tx!(e, &t.s, cancel_ix(&e, &t, &t.s, &t.sta));
        check("token_cancel_after_mint_removed", res.is_ok() && tbal(&e, &t.sta) == 100_000_000 && gone(&e, &t.vta), format!("{:?}", res));
    }
    println!("\n{pass} passed, {fail} failed"); if fail > 0 { std::process::exit(1) }
}
