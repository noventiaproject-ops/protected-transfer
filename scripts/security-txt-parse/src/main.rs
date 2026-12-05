// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
//! security-txt-parse <file.so>...: runs solana_security_txt::parser::find_and_parse on each file
//! (what query-security-txt and explorers do with the program bytes) and prints the result.
use solana_security_txt::find_and_parse;

fn main() {
    let mut failed = false;
    for path in std::env::args().skip(1) {
        let data = std::fs::read(&path).expect("read file");
        match find_and_parse(&data) {
            Ok(txt) => println!("== {path}: parsed\n{txt}"),
            Err(e) => {
                println!("== {path}: ERROR {e}");
                failed = true;
            }
        }
    }
    std::process::exit(if failed { 1 } else { 0 });
}
