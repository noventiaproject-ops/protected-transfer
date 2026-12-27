# Noventia protected transfer

**The short way in: [QUICKSTART.md](QUICKSTART.md)** takes an empty folder to a created and cancelled vault with the SDK package, by copy and paste. The Rust CPI example is in [examples/cpi-rust](examples/cpi-rust/).

**Start here: the [Quickstart](#quickstart)** takes a fresh clone to a vault created and released on your own machine,
with no devnet SOL and no API key.

Noventia starts on Solana. This repository holds two on-chain programs that make a payment reversible for a short
time: the sender locks funds in a vault with a timer, can cancel before the timer ends, and anyone can pay the
funds out to the recipient after it ends. The programs are written in Lean 4, compiled to sBPF with
[lean-svm](https://github.com/aeyakovenko/lean-svm). The payout rules are proven in Lean (model level); the compiled
programs are tested. See [what is proven, tested and trusted](#what-is-proven-what-is-tested-what-is-trusted).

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
- **Accepted amounts and mints**: one SOL vault takes at most 5 SOL. The token program takes the mints on its list, 8 at
  most, each with a ceiling for one vault. A mint that is off the list is refused with `Custom(100)`.
- The program code has no fee and no upgrade instruction. The upgrade authority has two controls over new vaults: a
  pause in both programs (ops 5 and 6), and the mint list of the token program (op 7). A guardian it names can also
  pause. A vault that exists is out of their reach: cancel, release and reclaim read neither the pause nor the list. See
  [docs/vault-protocol.md](docs/vault-protocol.md#pause-for-new-creates). The deployment is a separate matter, see
  the next section.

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
(REVIEW.md §0.2). Since Tuesday 22 December 2026 devnet runs the builds with the pause for new creates, the ceiling of 5 SOL for one SOL
vault and the list of accepted mints with a ceiling for each (in-place upgrades of the same program ids, slots 535831256
and 535831336; no final deployment). The bytes on chain were read back that day and equal the two built files, and both
on-chain verify records name commit `6b5f4af`. The table is in "Check the bytes on chain" below.

Before that, devnet ran the SOL build of 5 December 2026 (slot 529815178) until 22 December, and the token build with
create by a delegate (op 4) from 14 December (slot 533103381). On 14 December the bytes on chain were read back and
equalled the built token file, and the devnet verifier of OtterSec reported the token program as verified at the commit
of that build. From 16 December (slot 533687094) to 22 December devnet ran the token build that also refuses a create
with no rent at the state address; its bytes were read back the same way and the verifier reported it as verified at
commit `d900801`, which holds the same program sources as `d5ec0c3`, the commit its record named. Create by a
delegate was simulated on devnet with real accounts after the upgrade, and on 15 December 2026 a signed create by a
delegate was sent there and cancelled by the owner (create
`5FXbcb1WVVuDFUfAwwV93RiXGfbLCd8v6sHcq2BUbYuotcp6aB92MQPcMkfAsjVQRqFjtMGYtkQPRbEKfi3yrcQy`, cancel
`4uakwGwfhjFPhY8t4cJ8nQKdrfvuQuFA44uXxDRebpFYgAEdymaDk1it9gxZnT1DrH25wFyRHMJ9QuQrCUhUNUcS`). A plain token create and its cancel were sent on the new build that day and passed. `lean-verify check`
of this repository against devnet printed the same hash built and on chain for both programs that day
(docs/lean-verify.md). Before the upgrade of 5 December devnet ran the build without that section: `protected_transfer.so` sha256 `6c5fe5dbf8b3b70de6b8f2cc93c0c1c609410b840b1312f2cf35b66b0f9e24b3`,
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
hashes equalled the on-chain ones, so Solana Explorer showed "Program Source Verified" for both on devnet. Both
programs were upgraded later, and their records name a later commit: see "Check the bytes on chain" below. The four transactions above ran on the build
before the 5 December upgrade, which added the security.txt section.

## Devnet run of 7 December 2026

Run by the Noventia team on devnet on 7 December 2026 between 20:26 and 20:30 UTC, on the build deployed on
5 December 2026 (the one with the security.txt section). The sender was the deployer address; the script read each
result back from the public devnet RPC and its checks passed. The token is a test mint made for this run
(classic SPL Token, 6 decimals): [`4bQz3hvP87hCc7KakcsFQWihuAGuciBJnaQTPRTEG8E4`](https://explorer.solana.com/address/4bQz3hvP87hCc7KakcsFQWihuAGuciBJnaQTPRTEG8E4?cluster=devnet), set up in [`u2mA5JVe4vfD5X8yNK8mTBYKb2BN6fL5qkC4XZiHPVnznq6jcFhkKXmx694NiVBLvKbweLBzDnCeb8LR6vVpSqg`](https://explorer.solana.com/tx/u2mA5JVe4vfD5X8yNK8mTBYKb2BN6fL5qkC4XZiHPVnznq6jcFhkKXmx694NiVBLvKbweLBzDnCeb8LR6vVpSqg?cluster=devnet).

Token program, 1 token per vault, 30 second timer:

- cancel flow: create [`3K6M5DWUf1dME5xiA4zrDqV5UXyS3irjNru7Piq5EKE7pKJySyo6HELJofnjWhNuhC9CXC1oz48zY3JwKA8iYpZV`](https://explorer.solana.com/tx/3K6M5DWUf1dME5xiA4zrDqV5UXyS3irjNru7Piq5EKE7pKJySyo6HELJofnjWhNuhC9CXC1oz48zY3JwKA8iYpZV?cluster=devnet), cancel [`35fJ3HzvRpqBqQ9RxoBi6UYgx15qrdynpzbsb1QBuSJL4SufvcB9Ve6u6tpyAiSXcS5QfHHmx3aSCvCC9jdLxm1J`](https://explorer.solana.com/tx/35fJ3HzvRpqBqQ9RxoBi6UYgx15qrdynpzbsb1QBuSJL4SufvcB9Ve6u6tpyAiSXcS5QfHHmx3aSCvCC9jdLxm1J?cluster=devnet). The sender held 10 tokens before and 10 after.
- release flow: create [`4vw5vYsBgLrwBWPirRE3NrxCBfz3oEVRAqscepLT2HBZYtA6q34jDGa5MYxhApAUbJMp4TgkHKbfwZwEGPBkZxdm`](https://explorer.solana.com/tx/4vw5vYsBgLrwBWPirRE3NrxCBfz3oEVRAqscepLT2HBZYtA6q34jDGa5MYxhApAUbJMp4TgkHKbfwZwEGPBkZxdm?cluster=devnet), release [`7gCqz6KQ1W9gbw1Uj8auvNmtaWpT7LyNqRtLfYokE9e11xQBE6BoRC2ccTY586ptr2wf6EAhnaZVkDKeWuKBHbX`](https://explorer.solana.com/tx/7gCqz6KQ1W9gbw1Uj8auvNmtaWpT7LyNqRtLfYokE9e11xQBE6BoRC2ccTY586ptr2wf6EAhnaZVkDKeWuKBHbX?cluster=devnet). The recipient's token account received 1 token.
- After each flow the state account and the vault token account were closed.

SOL program, 0.01 SOL per vault, 30 second timer:

- cancel flow: create [`5Ji2XBCmxmDe44saeAuyyAFTqb1aWXLRmCiSxtPj7eE1z5tpnfhKVo7BABXzNidrak2S5D1CMuornDF4pKuD4mYR`](https://explorer.solana.com/tx/5Ji2XBCmxmDe44saeAuyyAFTqb1aWXLRmCiSxtPj7eE1z5tpnfhKVo7BABXzNidrak2S5D1CMuornDF4pKuD4mYR?cluster=devnet), cancel [`65tca8EweBEfdET1N3PQ764ZPUTAZX1zQWKTUr1kYXqEtMPjSdcshLxSXZrX3XWmUSXXfCbzx93S5iBeT2NTbY2W`](https://explorer.solana.com/tx/65tca8EweBEfdET1N3PQ764ZPUTAZX1zQWKTUr1kYXqEtMPjSdcshLxSXZrX3XWmUSXXfCbzx93S5iBeT2NTbY2W?cluster=devnet).
- release flow: create [`5CPfPQNuDLwLroieLriTvvs3mnP8zuip4FqBApWFwtkBLtvx3TfdSM4uA2TvbvVrUaabHGQCynU8gMRiJr3wr9bk`](https://explorer.solana.com/tx/5CPfPQNuDLwLroieLriTvvs3mnP8zuip4FqBApWFwtkBLtvx3TfdSM4uA2TvbvVrUaabHGQCynU8gMRiJr3wr9bk?cluster=devnet), release [`7oXdLWaaKqQqpm1ZqCGvBJ1m2Mj22RLv9YxvVvdaPxKE4wsRpR1JqA3CCvMfwfD3VqQUwQGF5Mp6BFUgFS4dLq7`](https://explorer.solana.com/tx/7oXdLWaaKqQqpm1ZqCGvBJ1m2Mj22RLv9YxvVvdaPxKE4wsRpR1JqA3CCvMfwfD3VqQUwQGF5Mp6BFUgFS4dLq7?cluster=devnet).
- An earlier start of the same script that day made one more create and cancel pair ([`3mJ7LDh4m8TaLCa1VBQJMhFoPdVD9vZvKLzJjE8Aj8iCfwkp7L8fGsiBxLAgeN394zHLvqqBZhZ66CENyBJT9heA`](https://explorer.solana.com/tx/3mJ7LDh4m8TaLCa1VBQJMhFoPdVD9vZvKLzJjE8Aj8iCfwkp7L8fGsiBxLAgeN394zHLvqqBZhZ66CENyBJT9heA?cluster=devnet), [`4JEC1a2DppjTd3jXGLnTNjQsad4xnmFejbJCU5mWyRpDz2e8SEsySnxo9upEiZdmkVGD6mAT5SNsaydjc9ps2M5e`](https://explorer.solana.com/tx/4JEC1a2DppjTd3jXGLnTNjQsad4xnmFejbJCU5mWyRpDz2e8SEsySnxo9upEiZdmkVGD6mAT5SNsaydjc9ps2M5e?cluster=devnet)) and then
  stopped on an HTTP 429 answer of the public RPC, with no vault left open.

Vault left open for a reclaim: [`7Phub11A1bcJzD84XSCULBvzRVTwL3QTnjKWcBLYDKvM`](https://explorer.solana.com/address/7Phub11A1bcJzD84XSCULBvzRVTwL3QTnjKWcBLYDKvM?cluster=devnet), 0.001 SOL, created in [`2MXyANEj3boctoCpCMWHnytCUcGbQoHDPHgB499J9k2apv1DY6ChQXAtH8SgBFUDF3c1HYy99biuscp9MnwMEbgW`](https://explorer.solana.com/tx/2MXyANEj3boctoCpCMWHnytCUcGbQoHDPHgB499J9k2apv1DY6ChQXAtH8SgBFUDF3c1HYy99biuscp9MnwMEbgW?cluster=devnet),
`releaseAt` 2026-12-07T20:29:26Z. The sender can reclaim it from 2026-12-14T20:29:26Z if nobody releases it before
that. The sender reclaimed it on 14 December 2026 in [`2vuZdjeWcTnLdCaStsaaFkqARJBwSN8bwFTzUs4u7xCK1qQZLe3UgxyeLtUYA5pm4LdStpCttcf2VS65bFrHUBZE`](https://explorer.solana.com/tx/2vuZdjeWcTnLdCaStsaaFkqARJBwSN8bwFTzUs4u7xCK1qQZLe3UgxyeLtUYA5pm4LdStpCttcf2VS65bFrHUBZE?cluster=devnet): the sender
received everything the vault held less the fee, the recipient received nothing, the vault is closed.

## Devnet runs of 15 December 2026

Run by the Noventia team on devnet on 15 December 2026, on the token build with create by a delegate (op 4). Both runs
used test tokens and a made up recipient. In both the recipient check asked for a review, so the payment went into a
vault, and the owner cancelled it inside the cancel window.

Scheduled payouts by an agent key that holds a token approval of the owner (delegate):

- create by the delegate, 1,000 test tokens into vault [`7UXRJWYwdDBzfZTYjj6XGFwLPknpUU5cYVQkHSY9kMgT`](https://explorer.solana.com/address/7UXRJWYwdDBzfZTYjj6XGFwLPknpUU5cYVQkHSY9kMgT?cluster=devnet): [`5FXbcb1WVVuDFUfAwwV93RiXGfbLCd8v6sHcq2BUbYuotcp6aB92MQPcMkfAsjVQRqFjtMGYtkQPRbEKfi3yrcQy`](https://explorer.solana.com/tx/5FXbcb1WVVuDFUfAwwV93RiXGfbLCd8v6sHcq2BUbYuotcp6aB92MQPcMkfAsjVQRqFjtMGYtkQPRbEKfi3yrcQy?cluster=devnet)
- cancel signed by the owner: [`4uakwGwfhjFPhY8t4cJ8nQKdrfvuQuFA44uXxDRebpFYgAEdymaDk1it9gxZnT1DrH25wFyRHMJ9QuQrCUhUNUcS`](https://explorer.solana.com/tx/4uakwGwfhjFPhY8t4cJ8nQKdrfvuQuFA44uXxDRebpFYgAEdymaDk1it9gxZnT1DrH25wFyRHMJ9QuQrCUhUNUcS?cluster=devnet). The 1,000 tokens returned to the owner's token account.
- revoke of the approval signed by the owner: [`42gYNf4q1rjV7YL5cdhHByX8QeyKMSAfjZdymKXCEhWJ4NiwRYei4uwttV7WLvrhkBYpsa2iLJJyN8Nk5obhB8hi`](https://explorer.solana.com/tx/42gYNf4q1rjV7YL5cdhHByX8QeyKMSAfjZdymKXCEhWJ4NiwRYei4uwttV7WLvrhkBYpsa2iLJJyN8Nk5obhB8hi?cluster=devnet). A transfer by the agent key simulated after it was refused by the SPL Token program.

One payment request handled by a payment service built on the same client:

- create, 2 test tokens into vault [`CnxybUiGyukn8jXJziv9gHAZKUNHXUUQmEbjRKSQrhuZ`](https://explorer.solana.com/address/CnxybUiGyukn8jXJziv9gHAZKUNHXUUQmEbjRKSQrhuZ?cluster=devnet): [`ydQg4r3FY8zF2be7haEQrM5ZYGGYCNNVJrS47nK11YqFq4tmcgpp71vo1vS7o8Ut3VGt4o8cMvGm7WGwiTxHQ6t`](https://explorer.solana.com/tx/ydQg4r3FY8zF2be7haEQrM5ZYGGYCNNVJrS47nK11YqFq4tmcgpp71vo1vS7o8Ut3VGt4o8cMvGm7WGwiTxHQ6t?cluster=devnet)
- cancel: [`5cDKEehyKNYusmqZwzMxfDnsN2FYG3kU6JgmWY1P7uRAtjutPKLeHk63jCF6NQa9kX98ntEaLUbhrrCqKvW8qbqE`](https://explorer.solana.com/tx/5cDKEehyKNYusmqZwzMxfDnsN2FYG3kU6JgmWY1P7uRAtjutPKLeHk63jCF6NQa9kX98ntEaLUbhrrCqKvW8qbqE?cluster=devnet). The 2 tokens returned to the wallet that paid.

After each cancel the vault was closed.

## Devnet run of 18 December 2026

Run by the Noventia team on devnet on 18 December 2026, on the token build that devnet ran from 16 to 22 December. One
agent key paid as an SPL delegate of its owner's token account, with test tokens. The recipient check and the
transaction of the vault came from the agents calls of the Noventia core on its test deployment: each request was a
message signed by the owner's wallet or by the agent key. The agent key read the transaction before it signed: one
signer, the vault program and the Associated Token Account program, create by a delegate, the asked amount.

- test tokens for the run and SOL for the agent's fees, sent by the owner: [`43onVAD5mtLRUNrPiPouSJNPdeaSsEBVyWFU1XVDPboS2pMK6rakW5QdWFuaqKtTzfAhYfatzTM4pKiah5xu5oL8`](https://explorer.solana.com/tx/43onVAD5mtLRUNrPiPouSJNPdeaSsEBVyWFU1XVDPboS2pMK6rakW5QdWFuaqKtTzfAhYfatzTM4pKiah5xu5oL8?cluster=devnet)
- approval of 1,100 test tokens to the agent key, signed by the owner: [`5EUKmfaZcXq6LUdN2AiCJPQz9pR5Xxv3MhguLGsCVePzRVj6S9YRCDzBHimwNs17CgpaavCj7haKBhz8sNfx1Rhk`](https://explorer.solana.com/tx/5EUKmfaZcXq6LUdN2AiCJPQz9pR5Xxv3MhguLGsCVePzRVj6S9YRCDzBHimwNs17CgpaavCj7haKBhz8sNfx1Rhk?cluster=devnet)
- the check said allow: 5 test tokens paid directly by the agent key as the delegate: [`2bCyipoHHcxoHbd8DyuAvQ7QAbJwN5n97vRuaUjoR9zWvH4Qa2ipEunhYtqkaUihLw2iGynP4Xgi8xXigDYibHgr`](https://explorer.solana.com/tx/2bCyipoHHcxoHbd8DyuAvQ7QAbJwN5n97vRuaUjoR9zWvH4Qa2ipEunhYtqkaUihLw2iGynP4Xgi8xXigDYibHgr?cluster=devnet)
- the check said review: create by the delegate, 1,000 test tokens into vault `692UjATpCViQ9rJvBckjfbdoRBSMjrNjkA4mf6fp6TZF`, with the owner as the vault's sender: [`4R4ithqiG6RbBcW21TsT4Nfhtvm3kpjPesWxi1TQCtbk2fHFEj6Ht6YTVfz4M5bwgctxFcgwdCpyRvzgN98cm62h`](https://explorer.solana.com/tx/4R4ithqiG6RbBcW21TsT4Nfhtvm3kpjPesWxi1TQCtbk2fHFEj6Ht6YTVfz4M5bwgctxFcgwdCpyRvzgN98cm62h?cluster=devnet)
- cancel signed by the owner: [`2bR1mXbNDnXLgzxrgBSbkJcxhSuJpwYUSRPo4qn7DkmmLR2JoomaCmvWw4ZojFhupmBAUPS3xK1qEGg1WThDJLTB`](https://explorer.solana.com/tx/2bR1mXbNDnXLgzxrgBSbkJcxhSuJpwYUSRPo4qn7DkmmLR2JoomaCmvWw4ZojFhupmBAUPS3xK1qEGg1WThDJLTB?cluster=devnet). The 1,000 tokens returned to the owner's token account and the vault was closed.
- revoke of the approval signed by the owner: [`2s3UKNZyLLAc9SydGqjzX5FBNMFbNkkMq1hNMSjztGdCYGh8zw6ivojdno18Zbrt3Pm1aiLra9TaturPsHB9dJUd`](https://explorer.solana.com/tx/2s3UKNZyLLAc9SydGqjzX5FBNMFbNkkMq1hNMSjztGdCYGh8zw6ivojdno18Zbrt3Pm1aiLra9TaturPsHB9dJUd?cluster=devnet). After it the token account names no delegate.

The recipients were a made up address (review) and a wallet with an older history (allow). One run, test tokens, no
outside review.

## What is proven, what is tested, what is trusted

Short version: the Lean proofs cover `payoutStep`, the step that records the sender of a token vault, and the pure
rules of the pause and of the mint list. No proof in this repository is about the compiled sBPF bytecode, a whole
instruction handler or the token program as a whole. Those parts rest on tests and on the assumptions listed under
"Trusted".

### Proven

Checked by the Lean kernel each time `lake build` runs (`scripts/build-program.sh`). Every theorem is in
`program/ProtectedTransfer/Verify.lean`.

**The payout.** Statements about `payoutStep` (`program/ProtectedTransfer/Program.lean`), the function both programs
call to decide how a vault balance is split between recipient and sender. `senderOk` is the input flag that the
handlers set to "the key equals the stored sender and it signed".

| Theorem | What it states |
|---|---|
| `cancel_requires_sender` | If a cancel succeeds, `senderOk` was true and `now < releaseAt`. |
| `cancel_non_sender_rejected` | With `senderOk` false, a cancel fails. |
| `cancel_pays_only_sender` | If a cancel succeeds, the recipient share is 0 and the sender share is the whole balance. |
| `release_after_timer` | If a release succeeds, `releaseAt <= now` and the recipient share equals `amount`. |
| `reclaim_requires_sender_and_delay` | If a reclaim succeeds, `senderOk` was true and `releaseAt + 604,800 <= now`, counted without wrap-around. |
| `reclaim_before_delay_rejected` | Before `releaseAt + 604,800` seconds, a reclaim fails. |
| `reclaim_non_sender_rejected` | With `senderOk` false, a reclaim fails. |
| `reclaim_pays_only_sender` | If a reclaim succeeds, the recipient share is 0 and the sender share is the whole balance. |
| `payout_conserves` | On success the two shares add up to the vault balance exactly (as natural numbers), and the model state is unchanged. |
| `payout_drains_vault` | On success, taking out both shares leaves 0, with no underflow at either step. |
| `only_cancel_release_or_reclaim` | On success the instruction code is cancel, release or reclaim. |
| `reclaimDelay_eq` | The constant `reclaimDelay` equals 604,800 (7 days in seconds). |
| `minAmount_ge_legacy_rent_exempt_zero` | The constant `minAmount` is at least 890,880, and 128 * 6,960 = 890,880. A fact about two constants. |
| `payoutStep_ok` and five helper lemmas | The case split of a successful `payoutStep` that the theorems above use. |

**The recorded sender.** Statements about `recordSender` (`program/ProtectedTransfer/Token.lean`), the last step of a
token create, in lean-svm's memory model. They assume that the two 32-byte ranges do not overlap or wrap.

| Theorem | What it states |
|---|---|
| `pubkeyCopy_words` | After a successful 32-byte key copy the four words at the destination are the four words of the source, and the source is unchanged. |
| `recordSender_records_owner` | After `recordSender` the sender field of the state holds the owner's key. |
| `recorded_sender_is_owner` | After `recordSender` the key comparison that cancel and reclaim use returns true for the owner's key. |

**The pause and the SOL ceiling.** Statements about `createAllowed` and `setPauseAllowed`
(`program/ProtectedTransfer/Pause.lean`) and about one constant.

| Theorem | What it states |
|---|---|
| `create_allowed_when_never_made` | While the pause account was not made yet, a create may go on. |
| `create_allowed_iff_flag_zero` | With the pause account made, a create may go on exactly when the flag is 0. |
| `resume_needs_upgrade_authority` | If writing flag 0 is allowed, the signer is the upgrade authority. |
| `guardian_only_pauses` | If a write by a guardian is allowed, the flag is 1. |
| `stranger_cannot_set_pause` | A signer that is neither the upgrade authority nor the guardian may write no flag. |
| `set_pause_flag_is_bit` | If a write is allowed, the flag is 0 or 1. |
| `maxAmount_eq` | The constant `maxAmount` equals 5,000,000,000 lamports (5 SOL) and is at least `minAmount`. |

**The mint list.** Statements about the pure rules in `program/ProtectedTransfer/Mints.lean`. A scan returns the entry
that holds the mint, or 8 when no entry does.

| Theorem | What it states |
|---|---|
| `unlisted_mint_rejected` | A mint whose scan found no entry is not listed. |
| `list_never_made_lists_nothing` | While the list account was not made yet, no mint is listed. |
| `mint_listed_iff_entry_found` | With the list made, a mint is listed exactly when the scan found an entry inside the list. |
| `within_cap_iff` | An amount passes exactly when it is at most the mint's ceiling. |
| `zero_cap_accepts_nothing` | Under a ceiling of 0 the one amount that passes is 0, and a create requires more than 0. |
| `update_goes_to_own_entry` | A write for a mint that has an entry goes to that entry. |
| `set_cap_writes_inside_list` | If a write is allowed, it goes to one of the 8 entries. |
| `removal_needs_own_entry` | If a removal is allowed, the scan found the mint's own entry. |
| `mSize_eq` | The size of the list account equals its header plus 8 entries of 40 bytes. |

In addition, `program/tests/lean/PayoutDiffEdges.lean` holds 6,240 statements of the form
`example : run ... = ... := by decide`. Each one is a kernel-checked evaluation of `payoutStep` on one concrete input.

Markers of unfinished or unchecked proofs: a search of every `.lean` file under `program/` for `sorry`, `admit`,
`axiom`, `native_decide`, `unsafe`, `partial` and `implemented_by` finds no occurrence.

Build and axiom report of the [public CI run](https://github.com/noventiaproject-ops/protected-transfer/actions/runs/51778301259) at commit `2df3660cb08b6d10a9d8f184495ef1b85b1fd08e` with Lean 4.36.0 and
lean-svm `bc9c7a14de2da65a05b34ea42e732fc3f94157cb`. `lake build` ended with "Build completed successfully (55 jobs)".
`lake env lean Axioms.lean` printed:

```
'ProtectedTransfer.Verify.cancel_requires_sender' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtectedTransfer.Verify.cancel_pays_only_sender' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtectedTransfer.Verify.release_after_timer' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtectedTransfer.Verify.payout_conserves' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtectedTransfer.Verify.only_cancel_release_or_reclaim' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtectedTransfer.Verify.payout_drains_vault' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtectedTransfer.Verify.reclaimDelay_eq' does not depend on any axioms
'ProtectedTransfer.Verify.reclaim_requires_sender_and_delay' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtectedTransfer.Verify.reclaim_pays_only_sender' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtectedTransfer.Verify.reclaim_before_delay_rejected' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtectedTransfer.Verify.reclaim_non_sender_rejected' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtectedTransfer.Verify.cancel_non_sender_rejected' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtectedTransfer.Verify.minAmount_ge_legacy_rent_exempt_zero' does not depend on any axioms
'ProtectedTransfer.Verify.pubkeyCopy_words' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtectedTransfer.Verify.recordSender_records_owner' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtectedTransfer.Verify.recorded_sender_is_owner' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtectedTransfer.Verify.create_allowed_when_never_made' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtectedTransfer.Verify.create_allowed_iff_flag_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtectedTransfer.Verify.resume_needs_upgrade_authority' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtectedTransfer.Verify.guardian_only_pauses' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtectedTransfer.Verify.stranger_cannot_set_pause' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtectedTransfer.Verify.set_pause_flag_is_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtectedTransfer.Verify.maxAmount_eq' does not depend on any axioms
'ProtectedTransfer.Verify.unlisted_mint_rejected' depends on axioms: [propext]
'ProtectedTransfer.Verify.list_never_made_lists_nothing' depends on axioms: [propext]
'ProtectedTransfer.Verify.mint_listed_iff_entry_found' depends on axioms: [propext]
'ProtectedTransfer.Verify.within_cap_iff' depends on axioms: [propext]
'ProtectedTransfer.Verify.zero_cap_accepts_nothing' depends on axioms: [propext]
'ProtectedTransfer.Verify.update_goes_to_own_entry' depends on axioms: [propext]
'ProtectedTransfer.Verify.set_cap_writes_inside_list' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtectedTransfer.Verify.removal_needs_own_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtectedTransfer.Verify.mSize_eq' does not depend on any axioms
```

`propext`, `Classical.choice` and `Quot.sound` are the three standard Lean axioms. `payoutStep_ok` and the helper
lemmas have no line of their own; the theorems above depend on them, so their axioms are included. In the same run
`lake env lean tests/lean/PayoutDiffEdges.lean` checked the 6,240 evaluations with no error.

What these proofs are about: the Lean definitions, those of the payout and of the recorded sender evaluated in
lean-svm's model of a Solana program (`SolanaM` over `SvmState`). They say what these functions return, or leave in
memory, for given inputs. They say nothing about how the inputs are produced or about what happens to the outputs.

### Tested

- **LiteSVM, compiled programs.** 70 tests of the SOL program (`program/tests/src/main.rs`) and 84 tests of the token
  program (`program/tests/src/bin/token.rs`), run against the built `.so` files, the token ones with the SPL Token
  program bundled in LiteSVM. They cover the account checks, wrong signer, wrong recipient, wrong mint, duplicate
  account slots, the timer boundaries, reclaim after 7 days, Token-2022 rejection, the declared program id, the SOL
  ceiling, the pause and the mint list. Signature verification is off and the clock is set by the test. The names are
  in REVIEW.md §4 and the results in the log of each CI run; `docs/TEST-RUNS.txt` holds the runs of 2 December 2026.
- **Lean definition against the compiled programs.** `scripts/test-payout-diff.sh` compares `payoutStep` as Lean
  evaluates it with what both `.so` files do for cancel, release and reclaim: 271,135 cases compared, 0 mismatches
  (run of 1 December 2026, seed 20261201, on the build without the security.txt section). Each case goes through
  the whole instruction handler with a vault written directly by the test. It samples the input space and is not a
  proof (REVIEW.md §4.5).
- **TypeScript clients.** `client/test` runs the SOL and token clients against the compiled programs in LiteSVM.
- **Devnet.** The SOL program on 2 December 2026 and both programs on 7 December 2026: create then cancel, create
  then release (sections "Devnet demo" and "Devnet run of 7 December 2026"). On 5 December 2026 a rebuild of both programs from this repository produced the same
  hashes as the bytes on chain (section "Check the bytes on chain"). A hash match says which code runs. It does not
  say the code is correct.

### Trusted

Taken as given, with no proof here:

- **The compiler, lean-svm.** [lean-svm](https://github.com/aeyakovenko/lean-svm) (commit `bc9c7a14de2da65a05b34ea42e732fc3f94157cb`, pinned in `program/lakefile.toml`) translates the Lean definitions to sBPF.
  That translation is not proven end to end. lean-svm contains lemmas about individual compiler steps; we found no
  theorem there stating that a compiled program behaves as its Lean definition, and we did not re-check its lemmas.
  The LEMMA project reported two miscompilations in upstream lean-svm (REVIEW.md §5 item 4). The differential test
  above is the evidence we have for these two binaries.
- **The model.** The proofs hold in lean-svm's `SolanaM` and `SvmState` definitions. A call into another program
  (CPI) is a stub in that model.
- **Lean.** The Lean 4 kernel and toolchain (`program/lean-toolchain`) and the three standard axioms.
- **The Solana runtime.** sBPF v3 execution, the loader input (signer and writable flags, duplicate markers, the
  program id), the address check on signed CPIs that ties a vault to its seeds, the Clock sysvar and the rent rules.
- **Other programs.** The System program and the classic SPL Token program (`TransferChecked`, `CloseAccount`).
- **The upgrade authority.** Both programs are upgradeable; the holder of that key can replace the code.
- **LiteSVM** as a stand-in for a validator in the local tests.
- **The verified build tool, Lean Verify.** The verified build record comes from the Lean Verify image
  (`ghcr.io/midtermdev/lean-verify`, tag `4.36.0`, digest pinned in `scripts/lean-verify-devnet.sh`) and from
  OtterSec's devnet verifier, which rebuilds in that image. We did not review the image or the verifier. Their answer
  is a rebuild by a third party. The direct check is to build here and compare the bytes on chain yourself
  ("Check the bytes on chain" below).
- **slean, for optional local checks alone.** `scripts/check-fast-slean.sh` runs the proofs and the Lean tests with a
  pinned slean release as a quicker check on a developer's machine. slean is outside the deploy path: the deployed
  programs, the recorded hashes and the verified builds come from stock Lean 4.36.0, and `program/lean-toolchain`
  names stock Lean. A result from slean is a hint to rerun with stock Lean, and stock Lean has the last word.

### Not covered

Neither proven nor tested, or tested in part:

- No theorem is about the handlers (`create`, `cancel`, `release`, `settle`): that `senderOk` is computed from the
  stored sender and the signer flag, that the two shares are credited to the stored recipient and sender, the
  account checks, the clock read. This wiring is read in review and exercised by the LiteSVM tests.
- Two parts of the token program have theorems of their own: the recorded sender and the pure rules of the mint list.
  It calls the same `payoutStep` with the vault's token balance. The token transfers, the close of the vault token
  account, the scan of the list and the checks around them rest on tests.
- No theorem is about `create` as a whole, and it is outside the differential test. Its recorded sender, its pause rule
  and its mint list rules are proven as separate functions. That `create` calls them with the right accounts is
  exercised by tests.
- One reclaim has run on devnet, of a SOL vault (section "Devnet run of 7 December 2026"). No token reclaim has run there.
- A closed recipient token account and vaults at a non-canonical bump are untested. A frozen vault token account and
  a `rent` argument below the rent-exempt minimum are tested for create by a delegate (docs/op4-threat-review.md).
- No fuzzing of the handlers or of account inputs, and no compute budget stress test.
- No third-party audit. Nothing is deployed on mainnet.

The full list with details is in [REVIEW.md §5](REVIEW.md#5-not-proven--not-tested-read-all-of-it). Every way funds can
leave a vault is mapped in [docs/SELF-REVIEW.md](docs/SELF-REVIEW.md).

## Repository layout

```
program/                    Lean 4 programs, proofs, LiteSVM tests (Rust)
  ProtectedTransfer/Program.lean   SOL vault
  ProtectedTransfer/Token.lean     classic SPL Token vault
  ProtectedTransfer/Verify.lean    proofs about payoutStep
  ProtectedTransfer/Pause.lean     the pause for new creates and its guardian
  ProtectedTransfer/Mints.lean     the mint list of the token program
  ProtectedTransfer/DeclaredId.lean  declared program ids
  ProtectedTransfer/PauseIds.lean  addresses of the pause accounts and of the mint list
  SecurityTxt.lean, security-txt.conf  security.txt step and its values
  Axioms.lean                      axioms used by each theorem
  tests/                           LiteSVM tests: src/main.rs (SOL), src/bin/token.rs (token), payout_diff.rs
client/                     TypeScript clients for the SOL and token programs, lookalike check
                            -> client/README.md
sdk/                        the package @noventia/protected-transfer -> sdk/README.md
examples/cpi-rust/          a Rust program that calls both vaults through CPI
examples/cpi-caller/        two Lean programs that call the vaults through CPI
examples/demo-agent/        off-chain example payment agent (devnet)
examples/scheduled-payouts/ payouts on a schedule inside a spending limit (devnet)
examples/agent-mcp-payment/ an agent asks the Noventia MCP server for a payment through a vault, checks the transaction, signs it (devnet)
config/devnet-program-ids.json   public devnet addresses
verify-sol/, verify-token/       entry points for Lean Verify (see below)
scripts/                    build, test, deploy and verification scripts
QUICKSTART.md               from an empty folder to a created and cancelled vault
docs/vault-protocol.md      instructions, accounts, layouts and errors of both programs
docs/op4-threat-review.md   threat review of create by a delegate
docs/lean-verify.md         how to compare the bytes on chain with this source
docs/SELF-REVIEW.md         every way funds can leave a vault, and what covers it
docs/TEST-RUNS.txt          recorded local test runs
REVIEW.md                   what is checked, tested, proven and not proven
SECURITY.md                 how to report a problem
```

## Quickstart

Run on 14 December 2026 from a fresh clone with an empty npm cache: in a `node:lts` container (Debian 13,
Node.js 26.15) and on Windows 11.

| For | You need |
|---|---|
| every step | git, bash, curl, Python 3 and a C compiler. The `node:lts` image has them; on Ubuntu: `sudo apt-get install -y git curl python3 build-essential` |
| the TypeScript client and the examples | Node.js 22.18 or newer. Node runs the `.ts` files directly, and with an older version `npm ci` stops with `EBADENGINE` |
| building the programs | [elan](https://github.com/leanprover/elan). It installs the Lean version named in `program/lean-toolchain` on the first build |
| the Rust tests | Rust 1.97.1 or newer through [rustup](https://rustup.rs) (1.100.1 was used) |

The Solana CLI is not needed to build or to test. The toolchains and the build take about 6 GB of disk.

### The proofs alone, in one command

`lake build` compiles the Lean sources, and the Lean kernel checks every theorem on the way. With [elan](https://github.com/leanprover/elan) on the machine it is one command:

```sh
git clone https://github.com/noventiaproject-ops/protected-transfer.git && cd protected-transfer/program && lake build
```

- **Toolchain:** Lean 4.36.0 (`leanprover/lean4:v4.36.0`, named in `program/lean-toolchain`). elan downloads it on the first run, about 3 GB on disk; that took 90 s here. Lake fetches the one dependency, lean-svm, at the commit pinned in `program/lake-manifest.json`.
- **Expected result:** the last line is `Build completed successfully (55 jobs).`, with no `error` line and no `sorry` warning.
- **Expected time:** a clean build took 45 to 68 s in 17 runs on 21 December 2026 (Intel Core i5-11400H, 12 threads, in a Linux container with 6 GB of memory). The largest process used 2.2 GB.
- **The axioms of each theorem:** `lake env lean Axioms.lean`, a few seconds more.

Without elan: `curl -sSf https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain none`, then `export PATH="$HOME/.elan/bin:$PATH"`.

### A quicker check with slean

[slean](https://github.com/vjeux/slean) is a drop-in Lean 4 toolchain written in Rust. `./scripts/check-fast-slean.sh` runs the proofs and the Lean tests with one pinned release of it, `vjeux/slean:v4.36.0-slean.1.8.0`: `lake build`, the axioms report, both programs and both example callers, the LiteSVM tests, the differential test with its 6,240 kernel-checked edge cases, and the security.txt test.

- **Checks alone.** The builds that are deployed and the verified builds use stock Lean 4.36.0 through `./scripts/build-program.sh`. `program/lean-toolchain` stays stock, and the script removes what it built when it ends.
- **Compared on 21 December 2026** in one container, stock Lean 4.36.0 against slean 1.8.0 at commit `289a3f7`: all six `.so` files had the same sha256 (the two programs with and without security.txt, and the two example callers), the axioms report was the same, and every test count was the same with no failure.
- **Time here:** a clean `lake build` took 47 to 60 s with slean and 45 to 68 s with stock Lean on 12 threads. A build that repeats is where slean saves time: it keeps a cache of built modules and of checked proofs, and a second build of unchanged sources took under 4 s.
- **What slean keeps on the machine:** a cache in `~/.cache/slean` and in its own toolchain folder, and a background process for about 30 minutes after `lake env lean`. The script turns off slean's download of prebuilt packs (`SLEAN_CDN=0`).

### Independent rebuild (21 Dec 2026)

The Protected Transfer programs were rebuilt from the [public repository](https://github.com/noventiaproject-ops/protected-transfer) and their tests were run with two Lean toolchains, from a cold start.

#### The published run: [post on X by @Vjeux](https://x.com/vjeux/status/2134958397585780904)

- Toolchain: slean 1.8.0 against stock Lean 4.36.0
- Environment: 4 vCPU, cold, zero cache
- Built files: All six `.so` files have the same SHA-256 with both toolchains
- Tests: The 6,240 edge cases of the differential test, each checked by the Lean kernel, pass
- lake build: 39.0 s with stock Lean, 19.5 s with slean
- Build plus tests: 80.0 s with stock Lean, 48.3 s with slean, 27.0 s warm

#### Our own check, at commit 289a3f7

- Toolchain: slean 1.8.0 against stock Lean 4.36.0, both in one disposable Linux container with nothing mounted from the host
- Environment: 12 threads, 6 GB of memory. Cold: build outputs and every slean cache removed, network cut during the timed builds
- Built files: All six `.so` files have the same SHA-256 with both toolchains. The two deployable programs match the build recorded in the repository
- Proofs: 0 errors, 0 sorry, the same axioms report with both
- Tests: The same counts with both and no failure, among them 99 LiteSVM checks and the differential test: 306,240 runs and 6,240 edge cases checked by the Lean kernel
- lake build, cold: 45 to 68 s with stock Lean (17 runs), 47 to 60 s with slean (4 runs)
- lake build, warm: 0.2 to 3.8 s with slean, its caches kept. Stock Lean rebuilds in full
- Build plus tests, cold: 146.6 to 201.9 s with stock Lean, 105.3 to 190.4 s with slean (3 runs each, alternated, the machine busy during the first runs)
- Build plus tests, warm: 56.9 s with slean, its caches kept

Side by side: from cold, slean's `lake build` took half the time on 4 vCPU in the published run (19.5 s against 39.0 s). On 12 threads, the cold times of the two toolchains fall in the same range. Warm, with its caches kept, slean's `lake build` took under 4 s and build plus tests under a minute.

The deployed programs and the verified builds are built with stock Lean 4.36.0.

[Public CI](https://github.com/noventiaproject-ops/protected-transfer/actions/runs/50869309564): every push rebuilds both programs and compares the hashes with the bytes on devnet.

This checks reproducibility of the build and the tests. It is not a security audit.

### Linux, or any system with Docker

```sh
docker run --rm -it node:lts bash        # optional: a clean container; skip it on a Linux machine with Node.js 22.18 or newer

curl -sSf https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain none
curl -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal --default-toolchain 1.100.1
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:$PATH"

git clone https://github.com/noventiaproject-ops/protected-transfer.git
cd protected-transfer
./scripts/build-program.sh        # Lean proofs and both programs
./scripts/test-program.sh         # Rust tests of both programs
./scripts/test-payout-diff.sh     # Lean definition against both programs
./scripts/test-security-txt.sh
(cd client && npm ci && npx tsc --noEmit && npm test)
(cd examples/demo-agent && npm ci && npm test && npm run typecheck)
(cd examples/scheduled-payouts && npm ci && npm test && npm run typecheck)
sha256sum program/build/*.so      # compare with "Build and test" below
```

Measured in the container in two runs, downloads included: the build 115 and 199 s, the Rust tests 54 and 88 s, the
differential test 124 and 225 s, every other step under 30 s; 7 and 10 minutes in all. macOS was not run.

The third example has its own small Lean build ([examples/cpi-caller](examples/cpi-caller/README.md)), 79 s in the same container:

```sh
cd examples/cpi-caller
lake build && mkdir -p build
lake exe lean-svm build VaultCaller VaultCaller.entrypoint -o build/vault_caller.so
npm install
VAULT_SO=../../program/build/protected_transfer.so CALLER_SO=build/vault_caller.so npm test
```

### Windows

The build and test scripts are bash, and the `litesvm` npm package that the tests load has no Windows build (the
tests stop with `Cannot find native binding`). Run the block above inside WSL2: in Ubuntu, or in the `node:lts`
container with Docker in WSL2, which is how it was run on Windows 11.

Windows itself, in Git Bash with Node.js 22.18 or newer, runs the parts that need no program build: the installs,
the type checks, the command line tools and the dry runs.

```sh
git clone https://github.com/noventiaproject-ops/protected-transfer.git
cd protected-transfer/client && npm ci && npx tsc --noEmit
cd ../examples/demo-agent && npm ci && npm run typecheck
cd ../scheduled-payouts && npm ci && npm run typecheck
AGENT=<a devnet address> node scripts/devnet-run.ts     # dry run: reads devnet, sends nothing, needs no key; it says what the address still needs
```

### Run it on your machine: a test validator, no devnet SOL, no API key

Devnet SOL is hard to get for a newcomer: the airdrop of the public devnet RPC is closed (it answers HTTP 410 and
points to the web faucet), and the web faucet asks for a sign-in. A test validator on your own machine needs
neither, and the examples run on it without a Noventia API key. `solana-test-validator` comes with the
[Solana CLI](https://docs.anza.xyz/cli/install) (Agave 4.4.2 was used). Build the programs before this block.

```sh
sh -c "$(curl -sSfL https://release.anza.xyz/stable/install)"
export PATH="$HOME/.local/share/solana/install/active_release/bin:$PATH"

# a throwaway wallet of your own for this validator
solana-keygen new --no-bip39-passphrase -o ~/pt-local-wallet.json
WALLET="$(solana-keygen pubkey ~/pt-local-wallet.json)"

# terminal 1: a validator with both programs at their devnet ids; your wallet is their upgrade authority here,
# so it can list a test mint in the token vault program (step 2)
solana-test-validator --reset \
  --upgradeable-program 98nkVrG2a1agCdsSVQxGjJDZsn5kVrjU7paHbUrkpR5D program/build/protected_transfer.so "$WALLET" \
  --upgradeable-program 8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo program/build/protected_transfer_token.so "$WALLET"

# terminal 2: test SOL from the validator's faucet
solana airdrop 10 "$(solana-keygen pubkey ~/pt-local-wallet.json)" -u http://127.0.0.1:8899
export KEYPAIR_PATH=~/pt-local-wallet.json RPC_URL=http://127.0.0.1:8899
RECIPIENT=8515XnFqwJfJ2K3Hid36HCp7coYd8VzAUtnXJkgJZmDD     # any address other than your wallet

# 1. the vault client in 10 lines: lock 0.01 SOL, read the vault, cancel it
(cd client && SIGNER_MODULE=../examples/demo-agent/scripts/local-signer.ts RECIPIENT=$RECIPIENT node examples/vault-10-lines.ts)

# 2. a test token of your own, listed in the token vault program of this validator; the command prints the mint address
(cd examples/demo-agent && node scripts/make-test-mint.ts)

# 3. the scripted payouts run with a mock check: one payout paid directly, one into the vault and cancelled, one refused
(cd examples/scheduled-payouts && DEVNET_RPC=$RPC_URL RUN_MINT=<the mint address> DEMO_KEYPAIR_PATH=$KEYPAIR_PATH \
  node scripts/devnet-run.ts --send --mock-check)

# 4. a SOL vault from start to end: create, wait 30 s for the timer, release; it prints the balances before and after
(cd examples/demo-agent && RECIPIENT=$RECIPIENT node scripts/sol-full-cycle.ts)

# 5. create by a delegate (op 4): a second throwaway wallet is the delegate; the owner approves it, it creates the vault, the owner cancels
solana-keygen new --no-bip39-passphrase -o ~/pt-local-delegate.json
solana airdrop 1 "$(solana-keygen pubkey ~/pt-local-delegate.json)" -u http://127.0.0.1:8899
(cd examples/demo-agent && DELEGATE_KEYPAIR_PATH=~/pt-local-delegate.json RECIPIENT=$RECIPIENT node scripts/delegate-create.ts)
```

- **Mock check.** With `--mock-check` no request goes to Noventia. The verdicts are made up on your machine, and
  every log line and the result say so. It shows the paths of the agent; it checks no recipient. The agent CLIs take
  the same flag: [demo agent](examples/demo-agent/README.md#run-without-a-key), [scheduled payouts](examples/scheduled-payouts/README.md#run-it).
- **The examples accept** devnet and a validator on a localhost URL. Any other cluster is refused by its genesis hash.
- **Docker.** Start the container with `--security-opt seccomp=unconfined`. With Docker's default profile the
  validator stopped at start: `io_uring NOT supported: Operation not permitted`.
- **Windows.** `solana-test-validator` 4.3.2 stopped at start on Windows 11 with OS error 1314 (a privilege it
  needs for links). Run this block inside WSL2.
- **The wallet file** is yours and is made by `solana-keygen` on your machine. Nothing in this repository creates
  a key. `local-signer.ts` reads the file named in `KEYPAIR_PATH` and keeps it in memory for the run.

What was run for this block on 14 December 2026, in a `node:lts` container (Node 26.15, Agave 4.4.2) started with
`--security-opt seccomp=unconfined`: the CLI install (39 s), the validator with both programs (answering within
2 s; `solana program dump` of both ids gave the sha256 of the built files), then the block as written, with a wallet
made by `solana-keygen` inside that container and removed with it. Step 1 printed the create, the open vault, the
cancel and `after cancel: null`. Step 2 created the mint and minted 5,000 tokens. Step 3 ended with
`RESULT: all checks passed`: 5 tokens paid directly, 1,000 into the vault and returned by the cancel, 2,000 refused
by the limit. The three steps took under 15 s after `npm ci` in the three folders. Step 1 as a whole script, and the code
of steps 2 and 3, also run in the tests on LiteSVM.

Steps 4 and 5 were run on 15 December 2026 in the same kind of container, with two wallets made by `solana-keygen`
inside it and removed with it. Step 4 printed the create, the vault holding 0.01 SOL plus its rent, six lines of
waiting, the release, and the balances after: 0.01 SOL with the recipient and the rent back with the sender; 35 s in
all. Step 5 printed the approve signed by the owner, the create signed by the delegate, a vault that records the
owner as its sender, the cancel signed by the owner, and 5,000 tokens with the owner again, together with the rent
the delegate paid; 8 s in all. Step 4 also runs against devnet with `RPC_URL=https://api.devnet.solana.com` and a
wallet that holds devnet SOL; that was not run that day.

### Running the examples against devnet

Each example sends only with a signer that you provide, and its dry run sends nothing:
[examples/demo-agent](examples/demo-agent/README.md#run-devnet) (a payment agent; with `--mock-check` it needs no
Noventia API key), [examples/scheduled-payouts](examples/scheduled-payouts/README.md#run-it) (scheduled payouts;
`scripts/devnet-run.ts` has a dry run without a key) and [examples/cpi-caller](examples/cpi-caller/README.md) (local
tests only, deployed on no cluster). A wallet on devnet needs devnet SOL; see the block above for the state of the
faucets. The token vault program on devnet takes listed mints only: the examples pay in devnet USDC
(`4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU`), and test USDC comes from Circle's faucet,
https://faucet.circle.com (choose Solana Devnet). A mint of your own works on a test validator on your machine.

To run the tests of the client and of both agent examples, no key of any kind is needed: `npm test`.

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

The same steps run on GitHub for every push (`.github/workflows/build-and-check.yml`): both programs are built with
stock Lean 4.36.0, the SHA-256 of every built `.so` is printed, the two programs are compared with the hashes in
REVIEW.md and with the bytes devnet holds (`scripts/check-onchain-bytes.mjs`, two read-only RPC calls per program), the
proofs are checked and the tests run. The logs and the built files are kept with each run. The workflow holds no secret
and no key, and it sends no transaction. On a branch other than `main` a difference from the chain is printed and the
run goes on, because such a branch can hold a build that is not deployed.

Expected `sha256` of the built programs (REVIEW.md §0 is the reference the scripts read):

<!-- readme-build-hashes:begin -->
```
ad87da77d7a87a39059d921df63678a36fdd6ab3b25abb75491323c9652d4467  protected_transfer.so        (11,848 bytes)
dd2d5f05adfcf232e7583809d7457935593933a4133f7ea47b35561f303d3b23  protected_transfer_token.so  (20,744 bytes)
```
<!-- readme-build-hashes:end -->

Both lines are the builds of 22 December 2026: the pause for new creates in both programs, a ceiling of 5 SOL for one SOL vault, and in the token program a list of accepted mints with a ceiling for each. Devnet runs them since the in-place upgrades of 22 December 2026 (slots 535831256 and 535831336); the bytes on chain were read back that day and equal the built files. Before that devnet ran the SOL build of 5 December 2026 (`b7a9b8e9…2ec9`, 7,016 bytes) and the token build of 15 December 2026 (`335c2295…1f58`, 12,032 bytes).

The token build of 15 December 2026 is the build of 12 December 2026 (create by a delegate, op 4) with one more check at create, which refuses a create that would leave the state address with 0 lamports (REVIEW.md §2.7). Devnet ran it from the in-place upgrade of 16 December 2026 (slot 533687094) until 22 December 2026. That day the bytes on chain were read back and equal the built file, a create with a rent argument of 0 was simulated there and refused with `AccountNotRentExempt`, and the devnet verifier of OtterSec reported the token program as verified at commit `d900801`. The same file was deployed once more that day, so the last deploy slot of the program reads 533833274; the bytes on chain were read back again and are the same. The on-chain verify record of the token program named commit `d5ec0c3` when it was read on 21 December 2026; `d900801` and `d5ec0c3` hold the same program sources. From 14 to 16 December 2026 devnet ran the build of 12 December 2026 (`c30d809b…f57f`, 11,992 bytes, slot 533103381).
Before that devnet ran the token build of 5 December 2026 (`eb5ad11f…5913`, 11,512 bytes).

`program/build/base/` holds the lean-svm output alone (the code that runs); `program/build/` holds the files with the
security.txt section.

All tests are local: LiteSVM with signature verification turned off, fixed test addresses, and the real compiled
programs (each loaded at its declared id).

## Check the bytes on chain

[Lean Verify](docs/lean-verify.md) rebuilds a program from this repository in a pinned Docker image and compares it
with the bytes on chain: `scripts/lean-verify-devnet.sh status | build | check | fallback`. A match means the bytes
on chain are the bytes this commit builds. It does not say the code is correct.

Each program has its own verify record (solana-verify / Lean Verify) on devnet, and each record names the commit it was
built from. The builds devnet runs, with their records as read from devnet on 23 December 2026:

| Program | Deployed file | Commit in the verify record | Workspace |
| --- | --- | --- | --- |
| SOL vault `98nkVrG2a1agCdsSVQxGjJDZsn5kVrjU7paHbUrkpR5D` | `ad87da77d7a87a39059d921df63678a36fdd6ab3b25abb75491323c9652d4467` (11,848 bytes), on devnet since slot 535831256 | `6b5f4af6b8543dcc12b9178528302c23f362a27b` | `verify-sol` |
| Token vault `8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo` | `dd2d5f05adfcf232e7583809d7457935593933a4133f7ea47b35561f303d3b23` (20,744 bytes), on devnet since slot 535831336 | `6b5f4af6b8543dcc12b9178528302c23f362a27b` | `verify-token` |

OtterSec's devnet verifier has not confirmed these two builds. On 23 December 2026 it showed both programs as not
verified, with the commits of the earlier builds, and it answered a new request with "Build image is not approved": the
records name the Lean Verify image, which it accepted on 5 and 16 December. The records are the accounts
`RShSL4V3NorESjadAsEYvvBjB91ivUqReX7kuYHe6HX` (SOL) and `6tG6pgqZRYrMkPHYxeWoaPZYtQG7f7x1dDAVSox8fhrs` (token) of the
verify program `verifycLy8mB96wd9wqq3WDXQwM4oU6r42Th37Db9fC`. The verifier's own status is at
`https://verify-devnet.osec.io/status/<program id>` and on the program's page in Solana Explorer (devnet). The
workflow in `.github/workflows/build-and-check.yml` rebuilds both programs on every push and compares them with these
hashes, and with the bytes on devnet when the devnet RPC answers.

History, the builds before 22 December 2026:

| Program | Deployed file | Commit its verify record named | On devnet |
| --- | --- | --- | --- |
| SOL vault | `b7a9b8e9bae50b3fbe27bc9205c8a0d19e8cb1b3e925dcb9d735bdd78ab62ec9` (7,016 bytes) | `9df105a5a41e42f4a03bd09aeb908f6f08cd17ae` | slot 529815178 to slot 535831256 |
| Token vault | `335c22951ca6fa1aaf32b976fda75c79321787e57b88bc0c14dd0dfa55c21f58` (12,032 bytes) | `d5ec0c302392af5cab78e987c78b6cdc992ac852` | slot 533687094 to slot 535831336 |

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
