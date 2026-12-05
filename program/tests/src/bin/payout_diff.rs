// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
//! Differential test: the Lean definition `payoutStep` vs the compiled product programs.
//!
//! * Lean side: `program/tests/lean/PayoutDiff.lean`, run with `lake env lean --run`, evaluates
//!   `ProtectedTransfer.payoutStep op senderOk now releaseAt amount vaultLamports` in lean-svm's
//!   `SolanaM` semantics and prints `ok <toRecipient> <toSender>` or `err <code>`.
//! * Binary side: the unchanged product ELFs `../build/protected_transfer.so` and
//!   `../build/protected_transfer_token.so` in LiteSVM. `payoutStep` is not an entrypoint, so every
//!   case goes through the full instruction handler: the harness writes a valid vault / state account
//!   directly (owner, size, magic, stored sender / recipient / mint / vault, `amount`, `releaseAt`),
//!   sets the vault balance to `vaultLamports` (SOL: lamports; token: the vault token account's
//!   amount), sets `Clock.unix_timestamp` to `now` (same 64-bit pattern), and sends cancel (op 1),
//!   release (op 2) or reclaim (op 3) with every account check satisfied, so the first thing that can
//!   fail is `payoutStep` itself. `senderOk = false` is produced by the real handler inputs: the stored
//!   sender not signing, or (SOL only) another address signing.
//! * The program error is mapped back to the lean-svm `Err.*` value (ProgramError builtin index << 32),
//!   so both sides are compared as the same 64-bit r0 code. A success is compared on the money that
//!   moved: SOL lamport deltas of recipient / sender; token: the amounts and destinations of the
//!   inner SPL `TransferChecked` CPIs. In cancel / reclaim both outputs go to the same account, so
//!   only `toRecipient + toSender` is observable there.
//! * op 0 (create) and op >= 4 never reach `payoutStep` in either program (the entrypoint routes them
//!   elsewhere); they are evaluated in Lean and sent to the binary, but recorded as not comparable.
//!
//! Local only: signature verification off, test addresses only, no keypairs. Writes its case list,
//! the Lean output, a TSV of every result and the generated kernel-checked edge file to
//! `target/payout-diff/`. Usage: `cargo run --release --bin payout_diff -- [seed] [nSol] [nToken]`.
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::{AccountMeta, Instruction};
use solana_message::Message;
use solana_signature::Signature;
use solana_transaction::Transaction;
use std::collections::HashMap;
use std::fmt::Write as _;
use std::io::Write as _;
use std::str::FromStr;

const SYS: Address = Address::new_from_array([0u8; 32]);
const MAX: u64 = u64::MAX;
const W: u64 = 7 * 86_400; // reclaimDelay
const T0: u64 = 1_800_000_000;
const SOL_MAGIC: u64 = 0x3130565450564f4e; // "NOVPTV01"
const TOK_MAGIC: u64 = 0x3130544b54504f4e; // "NOPTKT01"
fn tok() -> Address { Address::from_str("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA").unwrap() }

#[derive(Clone, Copy, Debug)]
struct Case { op: u8, ok: bool, now: u64, rel: u64, amt: u64, bal: u64 }

#[derive(Clone, Debug, PartialEq)]
enum Out { Ok(u64, u64), Err(u64), Seq(Vec<u64>), Other(String) }
impl std::fmt::Display for Out {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self { Out::Ok(r, s) => write!(f, "ok {r} {s}"), Out::Err(c) => write!(f, "err {c}"),
            Out::Seq(v) => write!(f, "xfers {}", if v.is_empty() { "none".to_string() } else { v.iter().map(|a| a.to_string()).collect::<Vec<_>>().join(",") }), Out::Other(x) => write!(f, "other {x}") }
    }
}
fn parse_out(s: &str) -> Out {
    let w: Vec<&str> = s.split_whitespace().collect();
    match w.as_slice() {
        ["ok", r, s] => Out::Ok(r.parse().unwrap(), s.parse().unwrap()),
        ["err", c] => Out::Err(c.parse().unwrap()),
        _ => Out::Other(s.to_string()),
    }
}

// ---- deterministic RNG (splitmix64), no external crate ----
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15); let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9); z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB); z ^ (z >> 31) }
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
    fn special(&mut self) -> u64 {
        const S: [u64; 16] = [0, 1, 2, MAX, MAX - 1, W, W - 1, W + 1, MAX - W, MAX - W + 1, MAX - W - 1,
            1 << 63, (1 << 63) - 1, 1 << 32, 1_000_000, T0];
        S[self.below(S.len() as u64) as usize]
    }
    fn value(&mut self) -> u64 {
        match self.below(100) {
            0..=39 => self.next(),                          // uniform u64
            40..=54 => self.below(1001),                    // small
            55..=69 => MAX - self.below(1001),              // near max
            70..=84 => self.special(),                      // named edge values
            _ => 1_700_000_000 + self.below(200_000_000),   // realistic unix time
        }
    }
    fn case(&mut self, op: u8) -> Case {
        let (mut now, rel, mut amt, bal) = (self.value(), self.value(), self.value(), self.value());
        if self.below(100) < 40 { // put `now` near a timing boundary of `rel`
            let base = match self.below(3) { 0 => rel, 1 => rel.wrapping_add(W), _ => rel.wrapping_add(self.below(2 * W)) };
            let d = self.below(5) as i64 - 2; // -2..=2
            now = base.wrapping_add(d as u64);
        }
        if self.below(100) < 40 { // put `amount` near the balance
            amt = match self.below(5) { 0 => bal, 1 => bal.wrapping_sub(1), 2 => bal.wrapping_add(1), 3 => bal / 2, _ => 0 };
        }
        Case { op, ok: self.below(2) == 1, now, rel, amt, bal }
    }
}
fn random_op(r: &mut Rng) -> u8 {
    match r.below(100) { 0..=29 => 1, 30..=59 => 2, 60..=89 => 3, 90..=94 => 0, _ => 4 + r.below(252) as u8 }
}

fn edge_cases() -> Vec<Case> {
    let ab: [(u64, u64); 13] = [(0, 0), (0, 1), (1, 0), (1, 1), (0, MAX), (MAX, MAX), (MAX - 1, MAX), (MAX, MAX - 1),
        (MAX, 0), (1, MAX), (5_000_000, 5_000_000), (2_000_000, 3_000_000), (3_000_001, 3_000_000)];
    let nr: [(u64, u64); 20] = [
        (0, 0), (0, MAX), (MAX, 0), (MAX, MAX), (0, 1), (1, 0),
        (T0, T0), (T0 - 1, T0), (T0 + 1, T0),                       // now == releaseAt and either side
        (T0 + W - 1, T0), (T0 + W, T0), (T0 + W + 1, T0),           // reclaim boundary
        (MAX, MAX - W), (MAX - 1, MAX - W), (MAX - W, MAX - W),     // releaseAt + W == MAX exactly (no overflow)
        (MAX, MAX - W + 1), (0, MAX - W + 1), (MAX - W + 1, MAX - W + 1), // releaseAt + W overflows by 1
        (MAX, MAX - W - 1), (W - 1, 0),                             // releaseAt + W == MAX - 1; now == W - 1, rel 0
    ];
    let mut v = vec![];
    for op in [0u8, 1, 2, 3, 4, 255] { for ok in [false, true] { for (amt, bal) in ab { for (now, rel) in nr {
        v.push(Case { op, ok, now, rel, amt, bal });
    } } } }
    v
}

// ---- Lean side ----
fn run_lean(cases: &[Case], dir: &std::path::Path) -> Vec<Out> {
    let mut input = String::new();
    for (i, c) in cases.iter().enumerate() {
        writeln!(input, "{i} {} {} {} {} {} {}", c.op, c.ok as u8, c.now, c.rel, c.amt, c.bal).unwrap();
    }
    std::fs::write(dir.join("cases.txt"), &input).unwrap();
    let mut child = std::process::Command::new("lake")
        .args(["env", "lean", "--run", "tests/lean/PayoutDiff.lean"])
        .current_dir("..").stdin(std::process::Stdio::piped()).stdout(std::process::Stdio::piped())
        .spawn().expect("run lake (Lean toolchain) from program/");
    let mut stdin = child.stdin.take().unwrap();
    let feeder = std::thread::spawn(move || { stdin.write_all(input.as_bytes()).unwrap(); });
    let out = child.wait_with_output().unwrap();
    feeder.join().unwrap();
    assert!(out.status.success(), "Lean driver failed");
    let text = String::from_utf8(out.stdout).unwrap();
    std::fs::write(dir.join("lean-out.txt"), &text).unwrap();
    let mut res = vec![Out::Other("missing".into()); cases.len()];
    let mut n = 0;
    for line in text.lines() {
        let (id, rest) = line.split_once(' ').unwrap();
        res[id.parse::<usize>().unwrap()] = parse_out(rest); n += 1;
    }
    assert_eq!(n, cases.len(), "Lean driver returned a different number of results");
    res
}

// ---- binary side ----
fn err_code(e: &str) -> Out {
    // e.g. "InstructionError(0, InvalidArgument)" or "InstructionError(0, Custom(1))"
    let Some(inner) = e.strip_prefix("InstructionError(0, ").and_then(|x| x.strip_suffix(')')) else { return Out::Other(e.replace(' ', "_")) };
    if let Some(c) = inner.strip_prefix("Custom(").and_then(|x| x.strip_suffix(')')) { return Out::Err(c.parse().unwrap()) }
    let names = ["", "", "InvalidArgument", "InvalidInstructionData", "InvalidAccountData", "AccountDataTooSmall",
        "InsufficientFunds", "IncorrectProgramId", "MissingRequiredSignature", "AccountAlreadyInitialized",
        "UninitializedAccount", "NotEnoughAccountKeys", "AccountBorrowFailed", "MaxSeedLengthExceeded", "InvalidSeeds",
        "BorshIoError", "AccountNotRentExempt", "UnsupportedSysvar", "IllegalOwner", "MaxAccountsDataAllocationsExceeded",
        "InvalidRealloc", "MaxInstructionTraceLengthExceeded", "BuiltinProgramsMustConsumeComputeUnits",
        "InvalidAccountOwner", "ArithmeticOverflow"];
    match names.iter().position(|n| !n.is_empty() && *n == inner) { Some(i) => Out::Err((i as u64) << 32), None => Out::Other(inner.replace(' ', "_")) }
}

struct Bin { svm: LiteSVM, prog: Address, payer: Address, rent0: u64 }
impl Bin {
    /// `key` names the program's declared devnet id in config/devnet-program-ids.json; the program
    /// rejects every instruction (IncorrectProgramId) at any other address.
    fn new(so: &str, key: &str) -> Bin {
        let mut svm = LiteSVM::new().with_sigverify(false).with_transaction_history(0);
        let j = std::fs::read_to_string("../../config/devnet-program-ids.json").expect("config/devnet-program-ids.json");
        let k = format!("\"{key}\": \"");
        let i = j.find(&k).expect("declared id in config") + k.len();
        let prog: Address = j[i..i + j[i..].find('"').unwrap()].parse().expect("declared id");
        svm.add_program(prog, &std::fs::read(so).expect("product .so")).unwrap();
        let payer = Address::new_unique();
        let rent0 = svm.minimum_balance_for_rent_exemption(0);
        Bin { svm, prog, payer, rent0 }
    }
    fn put(&mut self, a: Address, lamports: u64, data: Vec<u8>, owner: Address) {
        self.svm.set_account(a, Account { lamports, data, owner, executable: false, rent_epoch: 0 }).unwrap();
    }
    fn lam(&self, a: &Address) -> u64 { self.svm.get_account(a).map(|x| x.lamports).unwrap_or(0) }
    fn set_clock(&mut self, now: u64) { let mut c = self.svm.get_sysvar::<Clock>(); c.unix_timestamp = now as i64; self.svm.set_sysvar::<Clock>(&c); }
    fn send(&mut self, ix: Instruction) -> (Result<litesvm::types::TransactionMetadata, String>, Message) {
        self.put(self.payer, 1_000_000_000_000_000, vec![], SYS);
        let msg = Message::new_with_blockhash(&[ix], Some(&self.payer), &self.svm.latest_blockhash());
        let n = msg.header.num_required_signatures as usize;
        let r = self.svm.send_transaction(Transaction { signatures: vec![Signature::default(); n], message: msg.clone() })
            .map_err(|f| format!("{:?}", f.err));
        self.svm.expire_blockhash();
        (r, msg)
    }
    /// pre-balance for an account that will receive `x` lamports: rent-exempt after, and no u64 overflow.
    fn pre_for(&self, x: u64) -> u64 { if x <= MAX - self.rent0 { self.rent0 } else { 0 } }
}

/// Run one case through protected_transfer.so. `expect` (Lean's answer) is used only to pick the
/// receiving accounts' starting balances so the post-payout credit cannot overflow or leave a
/// rent-paying account; payoutStep runs before any credit, so this cannot change its result.
fn run_sol(b: &mut Bin, i: usize, c: &Case, expect: &Out) -> (Out, &'static str) {
    let (s, r, v, x) = (Address::new_unique(), Address::new_unique(), Address::new_unique(), Address::new_unique());
    let mut d = vec![0u8; 96];
    d[0..8].copy_from_slice(&SOL_MAGIC.to_le_bytes()); d[8..40].copy_from_slice(s.as_ref()); d[40..72].copy_from_slice(r.as_ref());
    d[72..80].copy_from_slice(&c.amt.to_le_bytes()); d[80..88].copy_from_slice(&c.rel.to_le_bytes()); d[88] = 255;
    b.put(v, c.bal, d, b.prog);
    let (er, es) = match expect { Out::Ok(r, s) => (*r, *s), _ => (0, 0) };
    let (pr, ps) = if matches!(c.op, 1 | 3) { (0, b.pre_for(er.saturating_add(es))) } else { (b.pre_for(er), b.pre_for(es)) };
    b.put(r, pr, vec![], SYS); b.put(s, ps, vec![], SYS); b.put(x, b.rent0, vec![], SYS);
    b.set_clock(c.now);
    let (ix, kind) = match c.op {
        1 | 3 => {
            // senderOk = (key == stored sender) && is_signer. false: alternate "sender does not sign" / "other key signs".
            let (who, signs) = if c.ok { (s, true) } else if i % 2 == 0 { (s, false) } else { (x, true) };
            (Instruction { program_id: b.prog, data: vec![c.op], accounts: vec![AccountMeta::new(who, signs), AccountMeta::new(v, false)] }, "handler")
        }
        2 => (Instruction { program_id: b.prog, data: vec![2], accounts: vec![
            AccountMeta::new(v, false), AccountMeta::new(r, false), AccountMeta::new(s, false)] }, "handler"),
        _ => (Instruction { program_id: b.prog, data: vec![c.op], accounts: vec![AccountMeta::new(s, true), AccountMeta::new(v, false)] }, "not-comparable"),
    };
    // A SOL account with 0 lamports does not exist, so the handler sees no vault (IllegalOwner) and
    // payoutStep is never reached; vaultLamports = 0 is covered through the token program instead.
    let kind = if c.bal == 0 && kind == "handler" { "sol-zero-balance" } else { kind };
    let payer_before = 1_000_000_000_000_000u64;
    let (res, _msg) = b.send(ix);
    let out = match res {
        Err(e) => err_code(&e),
        Ok(meta) => {
            let (dr, ds) = (b.lam(&r).wrapping_sub(pr), b.lam(&s).wrapping_sub(ps));
            let vault_empty = b.lam(&v) == 0;
            let payer_ok = b.lam(&b.payer) == payer_before - meta.fee;
            if !vault_empty || !payer_ok { Out::Other(format!("vault_not_empty_or_fee_mismatch:{dr}:{ds}")) }
            else if matches!(c.op, 1 | 3) { Out::Ok(0, ds) } // only the sum is observable (both outputs = sender)
            else { Out::Ok(dr, ds) }
        }
    };
    (out, kind)
}

fn run_tok(b: &mut Bin, i: usize, c: &Case) -> (Out, &'static str) {
    let (s, r, mint, sta, rta, vta) = (Address::new_unique(), Address::new_unique(), Address::new_unique(), Address::new_unique(), Address::new_unique(), Address::new_unique());
    let nonce = i as u32;
    let (st, bump) = Address::find_program_address(&[&nonce.to_le_bytes(), s.as_ref()], &b.prog);
    let mut m = vec![0u8; 82]; m[36..44].copy_from_slice(&MAX.to_le_bytes()); m[44] = 6; m[45] = 1;
    let ml = b.svm.minimum_balance_for_rent_exemption(82); b.put(mint, ml, m, tok());
    let tl = b.svm.minimum_balance_for_rent_exemption(165);
    let ta = |owner: &Address, amount: u64| { let mut d = vec![0u8; 165]; d[0..32].copy_from_slice(mint.as_ref());
        d[32..64].copy_from_slice(owner.as_ref()); d[64..72].copy_from_slice(&amount.to_le_bytes()); d[108] = 1; d };
    b.put(sta, tl, ta(&s, 0), tok()); b.put(rta, tl, ta(&r, 0), tok()); b.put(vta, tl, ta(&st, c.bal), tok());
    let mut d = vec![0u8; 168];
    d[0..8].copy_from_slice(&TOK_MAGIC.to_le_bytes()); d[8..40].copy_from_slice(s.as_ref()); d[40..72].copy_from_slice(r.as_ref());
    d[72..104].copy_from_slice(mint.as_ref()); d[104..136].copy_from_slice(vta.as_ref());
    d[136..144].copy_from_slice(&c.amt.to_le_bytes()); d[144..152].copy_from_slice(&c.rel.to_le_bytes());
    d[152] = bump; d[153] = 6; d[156..160].copy_from_slice(&nonce.to_le_bytes());
    let sl = b.svm.minimum_balance_for_rent_exemption(168); b.put(st, sl, d, b.prog);
    b.put(s, b.rent0, vec![], SYS);
    b.set_clock(c.now);
    let (ix, kind, to_r, to_s) = match c.op {
        1 | 3 => (Instruction { program_id: b.prog, data: vec![c.op], accounts: vec![
            AccountMeta::new(s, c.ok), AccountMeta::new(st, false), AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vta, false), AccountMeta::new(sta, false), AccountMeta::new_readonly(tok(), false)] }, "handler", sta, sta),
        2 => (Instruction { program_id: b.prog, data: vec![2], accounts: vec![
            AccountMeta::new(st, false), AccountMeta::new_readonly(mint, false), AccountMeta::new(vta, false),
            AccountMeta::new(rta, false), AccountMeta::new(s, false), AccountMeta::new_readonly(tok(), false)] }, "handler", rta, rta),
        _ => (Instruction { program_id: b.prog, data: vec![c.op], accounts: vec![
            AccountMeta::new(s, true), AccountMeta::new(st, false), AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vta, false), AccountMeta::new(sta, false), AccountMeta::new_readonly(tok(), false)] }, "not-comparable", sta, sta),
    };
    let (res, msg) = b.send(ix);
    let out = match res {
        Err(e) => err_code(&e),
        Ok(meta) => {
            // inner SPL TransferChecked (opcode 12): [source, mint, destination, authority], data = 12 | amount u64 | decimals
            let keys = &msg.account_keys;
            let mut xfers = vec![];
            for ii in meta.inner_instructions.iter().flatten() {
                let ci = &ii.instruction;
                if keys[ci.program_id_index as usize] == tok() && ci.data.first() == Some(&12) {
                    xfers.push((keys[ci.accounts[2] as usize], u64::from_le_bytes(ci.data[1..9].try_into().unwrap())));
                }
            }
            let closed = b.lam(&vta) == 0 && b.lam(&st) == 0;
            let tb = |a: &Address| b.svm.get_account(a).map(|x| u64::from_le_bytes(x.data[64..72].try_into().unwrap())).unwrap_or(0);
            // Both outputs of every token op land in one token account (cancel/reclaim: the sender's,
            // release: the recipient's), and payTokens skips 0, so what is observable is the ordered
            // list of non-zero amounts: [toRecipient if > 0, toSender if > 0].
            let dest_ok = xfers.iter().all(|(d, _)| *d == to_r && *d == to_s);
            let amounts: Vec<u64> = xfers.iter().map(|x| x.1).collect();
            let total: u128 = amounts.iter().map(|a| *a as u128).sum();
            let bal_ok = tb(&to_r) as u128 == total;
            if !dest_ok || !closed || !bal_ok || amounts.len() > 2 { Out::Other(format!("inconsistent:{xfers:?}:{closed}:{bal_ok}").replace(' ', "")) }
            else { Out::Seq(amounts) }
        }
    };
    (out, kind)
}

/// Compare on equal terms: in cancel / reclaim (SOL and token) only `toRecipient + toSender` lands in one account.
fn same(c: &Case, lean: &Out, bin: &Out) -> bool {
    match (lean, bin) {
        (Out::Ok(r, s), Out::Ok(br, bs)) if matches!(c.op, 1 | 3) => *br == 0 && (*r as u128 + *s as u128) == *bs as u128,
        // token: the ordered non-zero transfers must be exactly [r if r > 0, s if s > 0]
        (Out::Ok(r, s), Out::Seq(v)) => *v == [*r, *s].into_iter().filter(|x| *x > 0).collect::<Vec<_>>(),
        _ => lean == bin,
    }
}

fn lean_ok_ctor(o: &Out) -> String {
    match o { Out::Ok(r, s) => format!(".ok {r} {s}"), Out::Err(c) => format!(".err {c}"), x => panic!("no Lean form for {x}") }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let seed: u64 = args.get(1).map(|x| x.parse().unwrap()).unwrap_or(20261201);
    let n_sol: usize = args.get(2).map(|x| x.parse().unwrap()).unwrap_or(200000);
    let n_tok: usize = args.get(3).map(|x| x.parse().unwrap()).unwrap_or(100000);
    let dir = std::path::PathBuf::from("target/payout-diff");
    std::fs::create_dir_all(&dir).unwrap();

    let edges = edge_cases();
    let mut rng = Rng(seed);
    let rand_sol: Vec<Case> = (0..n_sol).map(|_| { let op = random_op(&mut rng); rng.case(op) }).collect();
    let rand_tok: Vec<Case> = (0..n_tok).map(|_| { let op = random_op(&mut rng); rng.case(op) }).collect();
    // one Lean run over everything; the release cases are also evaluated with the other senderOk value
    let mut all: Vec<Case> = vec![];
    all.extend(&edges); all.extend(&rand_sol); all.extend(&edges); all.extend(&rand_tok);
    let n_main = all.len();
    for k in 0..n_main { let c = all[k]; if c.op == 2 { all.push(Case { ok: !c.ok, ..c }); } }
    let lean = run_lean(&all, &dir);
    // senderOk must not matter for release (the program passes false)
    let mut rel_indep = 0usize; let mut j = n_main;
    for k in 0..n_main { if all[k].op == 2 { assert_eq!(lean[k], lean[j], "Lean release depends on senderOk at case {k}"); rel_indep += 1; j += 1; } }

    let mut sol = Bin::new("../build/protected_transfer.so", "solProgram");
    let mut tokb = Bin::new("../build/protected_transfer_token.so", "tokenProgram");
    let mut tsv = String::from("id\tprogram\tset\top\tsenderOk\tnow\treleaseAt\tamount\tvaultBalance\tlean\tbinary\tclass\n");
    let mut edges_lean = String::new();
    let mut stats: HashMap<(&str, &str, u8, &str), usize> = HashMap::new();
    let mut mismatches = vec![];
    let mut not_cmp = 0usize;
    let mut outcomes: HashMap<(&str, String), usize> = HashMap::new();
    let mut idx = 0usize;
    for (prog, set, cases) in [("sol", "edge", &edges), ("sol", "random", &rand_sol), ("token", "edge", &edges), ("token", "random", &rand_tok)] {
        for (k, c) in cases.iter().enumerate() {
            let l = &lean[idx];
            let (bo, kind) = if prog == "sol" { run_sol(&mut sol, idx, c, l) } else { run_tok(&mut tokb, idx, c) };
            let class = if kind == "not-comparable" { not_cmp += 1; "not-comparable" }
                else if kind == "sol-zero-balance" { not_cmp += 1; "sol-zero-balance" }
                else if same(c, l, &bo) { "match" } else { mismatches.push(format!("{prog} {set} #{k} {c:?}: lean={l} binary={bo}")); "MISMATCH" };
            let opk = if c.op <= 3 { c.op } else { 4 };
            if class == "match" { *outcomes.entry((prog, match l { Out::Ok(_, _) => "ok".to_string(), Out::Err(e) => format!("err 0x{e:x}"), _ => "?".into() })).or_default() += 1; }
            *stats.entry((prog, set, opk, class)).or_default() += 1;
            writeln!(tsv, "{idx}\t{prog}\t{set}\t{}\t{}\t{}\t{}\t{}\t{}\t{l}\t{bo}\t{class}", c.op, c.ok, c.now, c.rel, c.amt, c.bal).unwrap();
            if set == "edge" {
                // kernel-checked: Lean definition (by `decide`) = what the binary did (ops 1-3) / Lean's own answer (others)
                let rhs = if kind == "handler" && class == "match" {
                    match &bo { Out::Err(_) => lean_ok_ctor(&bo), _ => lean_ok_ctor(l) } // success: Lean pair, equal to the binary's observable (checked above)
                } else { lean_ok_ctor(l) };
                let tag = if kind == "handler" { "binary" } else if kind == "sol-zero-balance" { "lean-only (SOL vault with 0 lamports cannot exist)" } else { "lean-only" };
                writeln!(edges_lean, "example : run {} {} {} {} {} {} = {rhs} := by decide -- {prog} {tag}", c.op, c.ok, c.now, c.rel, c.amt, c.bal).unwrap();
            }
            idx += 1;
        }
    }
    std::fs::write(dir.join("results.tsv"), &tsv).unwrap();
    let header = "/- Written by program/tests/src/bin/payout_diff.rs (do not edit): every edge case of the payoutStep\n   \
        differential test, each checked by the Lean kernel (`decide`) against the Lean definition `payoutStep`.\n   \
        `-- sol binary` / `-- token binary`: the case was run through the product .so in LiteSVM and matched.\n   \
        For an error the right-hand side IS the code the .so returned. For a success it is the Lean pair; the harness\n   \
        checked that the money the .so moved equals it (SOL release: both amounts; SOL cancel/reclaim: their sum,\n   \
        both go to the sender; token: the ordered list of non-zero TransferChecked amounts).\n   \
        `-- ... lean-only`: op 0 / op >= 4 (never reach payoutStep in the .so) or a SOL vault with 0 lamports\n   \
        (cannot exist); the right-hand side is the Lean interpreter's answer, so these check interpreter = kernel. -/\n\
        import ProtectedTransfer.Program\nopen LeanSVM\n\nnamespace PayoutDiffEdges\n\
        inductive Out where | ok (r s : UInt64) | err (c : UInt64) deriving DecidableEq\n\
        def run (op : UInt8) (ok : Bool) (now rel amt bal : UInt64) : Out :=\n  \
        match ProtectedTransfer.payoutStep op ok now rel amt bal SvmState.empty with\n  \
        | .ok (r, s) _ => .ok r s\n  | .err c _ => .err c\n\n";
    std::fs::write(dir.join("PayoutDiffEdges.lean"), format!("{header}{edges_lean}\nend PayoutDiffEdges\n")).unwrap();

    let mut keys: Vec<_> = stats.keys().cloned().collect(); keys.sort();
    for k in keys { println!("{:<6} {:<7} op{} {:<15} {}", k.0, k.1, if k.2 <= 3 { k.2.to_string() } else { ">=4".into() }, k.3, stats[&k]); }
    let mut ok_keys: Vec<_> = outcomes.keys().cloned().collect(); ok_keys.sort();
    for k in ok_keys { println!("matched outcome {:<6} {:<16} {}", k.0, k.1, outcomes[&k]); }
    let compared = idx - not_cmp;
    println!("seed {seed}; edge {} per program; random sol {n_sol}, token {n_tok}; total runs {idx}; compared {compared}; not comparable (op 0 / op >= 4, or SOL vault balance 0) {not_cmp}; release senderOk-independence checked in Lean {rel_indep}",
        edges.len());
    for m in &mismatches { println!("MISMATCH {m}"); }
    println!("RESULT {} mismatches out of {compared} compared", mismatches.len());
    if !mismatches.is_empty() { std::process::exit(1) }
}
