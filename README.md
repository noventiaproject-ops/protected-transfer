# Noventia protected transfer

Noventia starts on Solana. This repository holds two on-chain programs that make a payment reversible for a short
time: the sender locks funds in a vault with a timer, can cancel before the timer ends, and anyone can pay the
funds out to the recipient after it ends. The programs are written in Lean 4, compiled to sBPF with
[lean-svm](https://github.com/aeyakovenko/lean-svm), and the payout decision is covered by Lean proofs.

**Status: devnet prototype.** No third-party audit has been done. There is no Noventia token today.

- Reporting a problem: [SECURITY.md](SECURITY.md), support@noventia.xyz.

## How a vault works

- **Vault**: a program-derived address (PDA) of the sender, seeds `[nonce as u32 little-endian, sender]` under the
  program. The sender chooses the nonce, so one sender can have several vaults.
- **Create** (op 0): the sender signs and locks the amount. The timer (`delay`) is 1 to 86,400 seconds; the program
  stores `releaseAt` = its own clock + delay. It rejects `recipient == sender` and `amount == 0`. The SOL program
  also rejects `amount < 1,000,000` lamports.
- **Cancel** (op 1): the stored sender can cancel by signing, while `now < releaseAt`. Everything goes back to the
  sender.
- **Release** (op 2): anyone, once `now >= releaseAt` (there is no upper time limit). The amount goes to the stored
  recipient; rent and any extra lamports go back to the sender.
- **Reclaim** (op 3): the stored sender can reclaim by signing, from `releaseAt + 7 days` while the vault is still
  unreleased. Everything goes back to the sender. It covers a release that keeps failing, for example because the
  recipient's token account is frozen.
- **Two programs**: `protected_transfer.so` (SOL) and `protected_transfer_token.so` (classic SPL Token,
  `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`; Token-2022 and any other token program are rejected).
- The program code has no admin instruction, no fee and no upgrade instruction. The deployment is a separate matter,
  see the next section.

An off-chain lookalike check (`client/src/lookalike`) reads a sender's recent history over public RPC and flags a
recipient that shares the first and last characters with an address the sender paid before. A TypeScript example
agent (`examples/demo-agent`) can call a recipient check and this lookalike check, then pay directly, through the
token vault, or not at all.

## Devnet deployment and upgrade authority

| Role | Address |
|---|---|
| SOL program | `98nkVrG2a1agCdsSVQxGjJDZsn5kVrjU7paHbUrkpR5D` |
| token program | `8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo` |
| upgrade authority of both | `6FswgyFaF2CisNk97caToQZeRyqzHj9qqufSkZL2yu3H` |

**Both programs are upgradeable, and Noventia holds the upgrade authority.** Whoever holds that key can replace the
code. Setting the authority to none (a final deployment) has not happened. Until then, treat the code in this
repository as what is meant to run, and check the bytes yourself (below).

Each program checks at its entrypoint that it runs at its declared id (`program/ProtectedTransfer/DeclaredId.lean`)
and fails with `IncorrectProgramId` anywhere else. The ids and the deployer are in
`config/devnet-program-ids.json`.

Both programs carry a [security.txt](https://github.com/neodyme-labs/solana-security-txt) (contact, policy, source).
It sits in a non-loaded ELF section after the code: the code the loader maps is the same as in the build without it
(REVIEW.md §0.2). Devnet runs this build since Saturday 5 December 2026 (an in-place upgrade of the same program
ids, slots 529815178 and 529815262; no final deployment). `lean-verify check` of this repository against devnet
printed the same hash built and on chain for both programs that day (docs/lean-verify.md). Before the upgrade
devnet ran the build without that section: `protected_transfer.so` sha256 `6c5fe5dbf8b3b70de6b8f2cc93c0c1c609410b840b1312f2cf35b66b0f9e24b3`,
`protected_transfer_token.so` sha256 `156bbff8a3cc469e480b6e729c6046e37fbc457c4c84c8981ace1b60472f9cc3` (REVIEW.md §0).
That build is the `program/build/base/` output of this source.

## Devnet demo

Run by the Noventia team on devnet, 2 Dec 2026. A 0.01 SOL vault was created with a short timer and cancelled by
the sender; the funds returned to the sender. A second 0.01 SOL vault waited out the timer and was released to the
recipient. The four signatures below were read from the public devnet RPC (`https://api.devnet.solana.com`) as
confirmed, with no error, at the times shown in Europe/Warsaw (CET, UTC+1).

**SOL program:** [`98nkVrG2a1agCdsSVQxGjJDZsn5kVrjU7paHbUrkpR5D`](https://explorer.solana.com/address/98nkVrG2a1agCdsSVQxGjJDZsn5kVrjU7paHbUrkpR5D?cluster=devnet)

**Token program:** [`8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo`](https://explorer.solana.com/address/8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo?cluster=devnet)

Cancel flow (create, then cancel):

- create, 2 Dec 2026 19:40:56 Europe/Warsaw: [`4ATEkcqGmKaDYXZ9HgrJXF4XTXPHJgkFWZG5uQMJTgPMzdeRSfF63YtLctQJgWXBKZTEsBEENFyug7nMAHn5fANz`](https://explorer.solana.com/tx/4ATEkcqGmKaDYXZ9HgrJXF4XTXPHJgkFWZG5uQMJTgPMzdeRSfF63YtLctQJgWXBKZTEsBEENFyug7nMAHn5fANz?cluster=devnet)
- cancel, 2 Dec 2026 19:40:57 Europe/Warsaw: [`5EN34AweeUaSXxR5Yb4BW6N5krNmibPNN9PjUR8TE3tUuxQ3KH7FS6N2pYUkJn2HPF9hhRciakY9JdUEV6j5WhKF`](https://explorer.solana.com/tx/5EN34AweeUaSXxR5Yb4BW6N5krNmibPNN9PjUR8TE3tUuxQ3KH7FS6N2pYUkJn2HPF9hhRciakY9JdUEV6j5WhKF?cluster=devnet)

Release flow (create, then release):

- create, 2 Dec 2026 19:43:17 Europe/Warsaw: [`4Jhx5ifuNwkHN5mBcmw6kuqNUEgxLCmx49PqhU4966wfxsAQg4royBaRCADUBfErh94ckhuBSHoXnBbYTwiXKAgd`](https://explorer.solana.com/tx/4Jhx5ifuNwkHN5mBcmw6kuqNUEgxLCmx49PqhU4966wfxsAQg4royBaRCADUBfErh94ckhuBSHoXnBbYTwiXKAgd?cluster=devnet)
- release, 2 Dec 2026 19:44:20 Europe/Warsaw: [`5rNuL6X3ZyRbnxAqbGzj4gxPcxJygPoJ9iH1ZKmSq8aTU2Cgp7HxqAJJEGK9pmWF7HbSZRMvSxhTYQwGt3Y7PG4H`](https://explorer.solana.com/tx/5rNuL6X3ZyRbnxAqbGzj4gxPcxJygPoJ9iH1ZKmSq8aTU2Cgp7HxqAJJEGK9pmWF7HbSZRMvSxhTYQwGt3Y7PG4H?cluster=devnet)

The verified build record (solana-verify / Lean Verify) is published: on 5 December 2026 OtterSec's devnet
verifier rebuilt both programs from commit `9df105a5a41e42f4a03bd09aeb908f6f08cd17ae` of this repository and its
hashes equal the on-chain ones, so Solana Explorer shows "Program Source Verified" for both on devnet. The two
transactions above ran on the build before the 5 December upgrade, which added the security.txt section.

## What is proven and what is not

- `program/ProtectedTransfer/Verify.lean` proves statements about `payoutStep`, the pure function that decides who
  gets what: who can cancel and when, that release needs the timer to have ended, that reclaim needs the sender and
  seven days, and that the payouts add up to the vault balance. Axioms used: `propext`, `Classical.choice`,
  `Quot.sound` (`program/Axioms.lean`).
- The account wiring, the clock read, the system and token program calls (CPIs) and the compiler are **not**
  proven. They are covered by 44 (SOL) and 54 (token) LiteSVM tests, a differential test of `payoutStep` against
  both `.so` files (271,135 cases, 0 mismatches), and code review notes.
- The full list of gaps is in [REVIEW.md §5](REVIEW.md#5-not-proven--not-tested-read-all-of-it). Every way funds can
  leave a vault is mapped in [docs/SELF-REVIEW.md](docs/SELF-REVIEW.md).

## Repository layout

```
program/                    Lean 4 programs, proofs, LiteSVM tests (Rust)
  ProtectedTransfer/Program.lean   SOL vault
  ProtectedTransfer/Token.lean     classic SPL Token vault
  ProtectedTransfer/Verify.lean    proofs about payoutStep
  ProtectedTransfer/DeclaredId.lean  declared program ids
  SecurityTxt.lean, security-txt.conf  security.txt step and its values
  Axioms.lean                      axioms used by each theorem
  tests/                           LiteSVM tests: src/main.rs (SOL), src/bin/token.rs (token), payout_diff.rs
client/                     TypeScript clients for the SOL and token programs, lookalike check
                            -> client/README.md
examples/demo-agent/        off-chain example payment agent (devnet)
config/devnet-program-ids.json   public devnet addresses
verify-sol/, verify-token/       entry points for Lean Verify (see below)
scripts/                    build, test, deploy and verification scripts
docs/lean-verify.md         how to compare the bytes on chain with this source
docs/SELF-REVIEW.md         every way funds can leave a vault, and what covers it
docs/TEST-RUNS.txt          recorded local test runs
REVIEW.md                   what is checked, tested, proven and not proven
SECURITY.md                 how to report a problem
```

## Build and test

Toolchain used for the numbers here:

| Tool | Version |
|---|---|
| Lean | `leanprover/lean4:v4.36.0` (`program/lean-toolchain`), via elan |
| lean-svm | commit `bc9c7a14de2da65a05b34ea42e732fc3f94157cb` (`program/lakefile.toml`) |
| Rust / cargo | 1.100.1; `litesvm` crate 0.18.2 (`program/tests/Cargo.lock`) |
| Node.js | 22.18 or newer; npm `litesvm` 1.6.2, `@solana/kit` 8.6.0 |
| Python | 3 (standard library) |

```sh
./scripts/build-program.sh        # lake build (checks the proofs), lean-svm build of both programs, security.txt step
./scripts/test-program.sh         # LiteSVM tests: SOL and token programs
./scripts/test-payout-diff.sh     # payoutStep: Lean definition vs both .so files
./scripts/test-security-txt.sh    # security.txt checks and recorded hashes
(cd client && npm ci && npx tsc --noEmit && npm test)
sha256sum program/build/*.so
```

Expected `sha256` of the built programs (REVIEW.md §0 is the reference the scripts read):

<!-- readme-build-hashes:begin -->
```
b7a9b8e9bae50b3fbe27bc9205c8a0d19e8cb1b3e925dcb9d735bdd78ab62ec9  protected_transfer.so        (7,016 bytes)
eb5ad11f166eaf53edcd68101ebaa5497ffa2b626d1466ac798f6a4210705913  protected_transfer_token.so  (11,512 bytes)
```
<!-- readme-build-hashes:end -->

`program/build/base/` holds the lean-svm output alone (the code that runs); `program/build/` holds the files with the
security.txt section.

All tests are local: LiteSVM with signature verification turned off, fixed test addresses, and the real compiled
programs (each loaded at its declared id).

## Check the bytes on chain

[Lean Verify](docs/lean-verify.md) rebuilds a program from this repository in a pinned Docker image and compares it
with the bytes on chain: `scripts/lean-verify-devnet.sh status | build | check | fallback`. A match means the bytes
on chain are the bytes this commit builds. It does not say the code is correct.

The verified build (solana-verify / Lean Verify) is published. Both programs were verified on devnet on
5 December 2026 from commit `9df105a5a41e42f4a03bd09aeb908f6f08cd17ae`: read it at
`https://verify-devnet.osec.io/status/<program id>` or on the program's page in Solana Explorer (devnet).

`scripts/deploy-devnet.sh` is the devnet deploy script with a check of the deployed bytes. It is locked to the declared devnet ids,
needs the Agave CLI 4.3.2 or newer, refuses `--final`, and prints public addresses. It does not create or read
a key for you: you pass the keypair paths.

## Keys

This repository contains no keypair files and no seed phrases. `.gitignore` excludes `*keypair*.json`, `id.json`,
`wallet*.json` and `.env`. The scripts and clients take signers from the user at run time.

## License

Apache License 2.0 ([LICENSE](LICENSE)), Copyright 2026 Noventia. Third-party notices: [NOTICE](NOTICE) (lean-svm,
Apache-2.0, copy in [LICENSES/lean-svm/LICENSE](LICENSES/lean-svm/LICENSE)).

Contact: support@noventia.xyz
