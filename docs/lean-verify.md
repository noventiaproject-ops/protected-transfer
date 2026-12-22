# Checking the devnet programs with Lean Verify

Lean Verify rebuilds a Solana program written in Lean from its public repository, in a pinned Docker image, and compares the result with the bytes on chain. This repository carries what it needs: one folder per program.

| Program | Devnet address | Folder | Library name |
| --- | --- | --- | --- |
| SOL vault | `98nkVrG2a1agCdsSVQxGjJDZsn5kVrjU7paHbUrkpR5D` | `verify-sol/` | `protected_transfer` |
| Token vault | `8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo` | `verify-token/` | `protected_transfer_token` |

Each folder holds `build.sh` (runs `lake build`, which checks every proof, builds the program with lean-svm, then adds the security.txt section with the values committed in `program/security-txt.conf`, REVIEW.md §0.2) and the two Cargo files the verifier looks for. There is no Rust in them.

## What the match means

The bytes on chain are the bytes this commit builds. It does not say the code is correct. The proofs in `program/` say what their statements say; read those statements.

## Hashes

The hash Lean Verify compares is the SHA-256 of the program bytes up to the last byte that is not zero. Both programs end in zero bytes, so it differs from the plain `sha256sum` of the `.so` file.

| Program | Size | `sha256sum` of the file | Lean Verify hash |
| --- | --- | --- | --- |
| `protected_transfer.so` | 11848 | `ad87da77d7a87a39059d921df63678a36fdd6ab3b25abb75491323c9652d4467` | `3bd084fe004e8396ce5a1d6e9a6280716e36e473a7a74cb944c4ef2605d38b4b` |
| `protected_transfer_token.so` | 20744 | `dd2d5f05adfcf232e7583809d7457935593933a4133f7ea47b35561f303d3b23` | `24f803e9bae30ad95e10484d93dbe7b44531b9f37c99df50a869523b91f99746` |

Both rows are the builds of 22 December 2026. Devnet runs them since the upgrades of that day (slots 535831256 and 535831336), and the bytes on chain were read back that day and equal the built files. The verify records are written again for the commit that holds these builds once it is on the default branch.

Before that devnet ran the SOL build of 5 December 2026 and the token build of 15 December 2026 (the build with create by a delegate, op 4, plus the rent check at create); devnet ran that token build from the upgrade of 16 December 2026 (slot 533687094), and `check`, run that day at 11:28 UTC from a fresh clone, printed the same hash as "built here" and "on chain" for both programs. The record of the token program was uploaded again that day, and the devnet verifier of OtterSec reported it as verified at commit `d900801`. The on-chain verify record of the token program names commit `d5ec0c302392af5cab78e987c78b6cdc992ac852` (read on 21 December 2026), with the same program sources as `d900801`; the record of the SOL program names commit `9df105a5a41e42f4a03bd09aeb908f6f08cd17ae`. The same file was deployed once more that day, so the last deploy slot of the program reads 533833274; the bytes on chain were read back again and are the same. From 14 December 2026 (slot 533103381) until then devnet ran the token build of 12 December 2026 (11992 bytes, `sha256sum` `c30d809b62751596af0f6d14da1e62808504821e047de62c33e44007b3c1f57f`, Lean Verify hash `1547ab0b8a06061bcd9078943bfa278b91c0667855508ad6e7011cebd4401b61`); `check`, run on 14 December at 20:37 UTC from a fresh clone, printed that hash as "built here" and "on chain" for the token program. The token build devnet ran from 5 December 2026 until then is 11512 bytes, `sha256sum` `eb5ad11f166eaf53edcd68101ebaa5497ffa2b626d1466ac798f6a4210705913`, Lean Verify hash `bf3daddbd3d8e1ca24b2c033fc654ccbd2be90f31f275e9de983bb1aeca2061d`. `scripts/lean-verify-devnet.sh check`, run on 5 December 2026 at 17:17 UTC, printed the Lean Verify hash of the builds then recorded as both "built here" and "on chain" for each program.

## Commands

```sh
scripts/lean-verify-devnet.sh selftest   # offline
scripts/lean-verify-devnet.sh status     # read-only: is it on devnet, what does the devnet verifier say
scripts/lean-verify-devnet.sh build      # Docker: rebuild in the image, compare with the hashes above
scripts/lean-verify-devnet.sh check      # Docker: compare the rebuild with the bytes on devnet
scripts/lean-verify-devnet.sh fallback   # Solana CLI only: dump from devnet and hash by hand
```

Needs Docker for `build` and `check`, and Linux or WSL2.

`fallback` needs a default keypair file for the Solana CLI, although it signs nothing and sends nothing. On a machine
with no `~/.config/solana/id.json`, `solana program show` stops with `No default signer found` (seen with Agave 4.4.2
on 15 December 2026; `solana program dump` ran without the file). Make a throwaway one that holds no funds, then run
the step:

```sh
solana-keygen new --no-bip39-passphrase -o ~/.config/solana/id.json
scripts/lean-verify-devnet.sh fallback
```
