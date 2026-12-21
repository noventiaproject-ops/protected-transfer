# Calling the vault from a Rust program (CPI example)

One small Rust program that creates, cancels and reclaims vaults through a cross-program invocation (CPI): a SOL vault and a token vault. It is an example to read and copy from. It had no outside review and it is not deployed on any cluster.

The same idea in Lean is in [examples/cpi-caller](../cpi-caller/). The vault's own instructions are described in [docs/vault-protocol.md](../../docs/vault-protocol.md).

## Framework and versions

| Part | Version |
| --- | --- |
| Program | native Rust with the `solana-program` crate 6.0.0, no Anchor. Every dependency is fixed by `Cargo.lock` |
| Build | `cargo build-sbf` 4.5.0 of the Agave CLI 4.4.2 (platform tools v1.57, Rust 1.95.0) |
| Host Rust | 1.95.0 (`rust-toolchain.toml`) |
| Test validator | `solana-test-validator` of the Agave CLI 4.4.2 |
| Tests | Node.js 22.18 or newer (run here with 26.15.0), `@solana/kit` 8.6.0, `litesvm` 1.6.2 for the reclaim test, the TypeScript client in [client/](../../client/) |

The built program is 20,128 bytes.

## What it shows

The vault treats the account that signs `create` as the sender. A program has no private key, so it signs with a program derived address (PDA). Here that address is the escrow of an authority:

```
escrow = PDA(["ESCR", authority], example program)
```

The example passes the escrow's seeds to `invoke_signed`, the runtime sets the signer flag for the escrow, and the vault stores the escrow as the sender. Every refund of a cancel or a reclaim goes back to the escrow.

| Operation | Data | Accounts |
| --- | --- | --- |
| 0 CreateSol | `[0, escrow bump, 6 bytes of padding, 32 bytes of vault create data]` | authority (signer), escrow (writable), vault (writable), recipient, System Program, pause account of the SOL vault, SOL vault program |
| 1 CancelSol | `[1, escrow bump]` | authority (signer), escrow (writable), vault (writable), SOL vault program |
| 2 CreateToken | `[2, escrow bump, 6 bytes of padding, 32 bytes of vault create data]` | authority (signer), escrow (writable), state (writable), recipient, mint, escrow token account (writable), vault token account (writable), System Program, SPL Token program, pause account of the token vault, mint list of the token vault, token vault program |
| 3 CancelToken | `[3, escrow bump]` | authority (signer), escrow (writable), state (writable), mint, vault token account (writable), escrow token account (writable), SPL Token program, token vault program |
| 4 ReclaimSol | `[4, escrow bump]` | as CancelSol |
| 5 ReclaimToken | `[5, escrow bump]` | as CancelToken |

The accounts between the authority and the vault program are the vault's own account list in the vault's own order, with the escrow in the sender's place. The 32 bytes of create data are the vault's own layout: tag 0, nonce, bump of the vault address, amount, delay in seconds, rent.

Which call fits when:

| Time | Call | Who signs |
| --- | --- | --- |
| Before the release time | Cancel through the example | the authority; the escrow signs the inner call |
| From the release time | Release, sent straight to the vault program | any fee payer |
| From 7 days after the release time, when nobody sent the release | Reclaim through the example | the authority; the escrow signs the inner call |

Release takes no signature of the sender, so it needs no CPI and the example has no operation for it. Any wallet sends it to the vault program after the timer, with the escrow in the sender's place of the account list. The amount goes to the recipient and the rent goes back to the escrow. For a token vault the recipient's token account must exist at that moment.

The pause of a vault program stops new creates and nothing else. Cancel, release and reclaim do not read the pause account.

Before it lends the escrow's signature the example checks three things: the authority signed, the escrow is the one derived from that authority, and the callee is the vault program at its published address. For a create it also checks that the inner tag is 0. For a cancel and a reclaim the example writes the one tag byte itself.

## Conditions for the escrow

- It is a plain address: owned by the System Program, zero bytes of data, funded by an ordinary transfer. The vault takes the amount and the rent from the sender with a System Program transfer, and the System Program refuses to move lamports out of an account that another program owns or that holds data. Keep the caller's own records in a separate account.
- After a create it holds either zero lamports or at least the rent-exempt minimum of an empty account. The runtime refuses a transaction that leaves it in between.
- For a token vault the tokens sit in a token account whose owner is the escrow. The escrow pays the rent of the state account and gets it back when the vault closes, together with the rent of the vault token account.
- The vault token account exists before the create. The tests make it in the same transaction as the associated token account of the state address, paid by the wallet.

## Limits of the vault programs that a caller meets

| Refusal | Error of the vault program |
| --- | --- |
| SOL create above 5 SOL, token create above the mint's ceiling | `Custom(3)` |
| Token create with a mint that is not on the program's list | `Custom(100)` |
| A create while new creates are paused | `Custom(2)` |
| SOL create below 1,000,000 lamports | `Custom(1)` |

The error passes through the example program unchanged.

## Build

```sh
cd examples/cpi-rust
cargo build-sbf
```

The program file is `target/deploy/vault_cpi_example.so`. `cargo build-sbf` also writes a keypair file for the program address next to it. The tests use its public address and nothing else.

## Test on a validator on your machine

The tests send real transactions to `solana-test-validator`. They need the two vault programs built (`../../scripts/build-program.sh`, files in `program/build/`), a test wallet and a second key that holds the upgrade authority of the vault programs on that validator, because the token vault takes listed mints only and the upgrade authority alone changes the list. Use keys made for this test and nothing else.

```sh
solana-keygen new --no-bip39-passphrase -o /tmp/cpi-user.json
solana-keygen new --no-bip39-passphrase -o /tmp/cpi-authority.json
EXAMPLE_PROGRAM_ID=$(solana-keygen pubkey target/deploy/vault_cpi_example-keypair.json)

solana-test-validator --reset --ledger /tmp/cpi-ledger \
  --upgradeable-program 98nkVrG2a1agCdsSVQxGjJDZsn5kVrjU7paHbUrkpR5D ../../program/build/protected_transfer.so "$(solana-keygen pubkey /tmp/cpi-authority.json)" \
  --upgradeable-program 8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo ../../program/build/protected_transfer_token.so "$(solana-keygen pubkey /tmp/cpi-authority.json)" \
  --bpf-program "$EXAMPLE_PROGRAM_ID" target/deploy/vault_cpi_example.so &

solana airdrop 100 "$(solana-keygen pubkey /tmp/cpi-user.json)" -u http://127.0.0.1:8899
solana airdrop 100 "$(solana-keygen pubkey /tmp/cpi-authority.json)" -u http://127.0.0.1:8899

(cd ../../client && npm ci) && (cd ../demo-agent && npm ci) && npm ci
RPC_URL=http://127.0.0.1:8899 EXAMPLE_PROGRAM_ID=$EXAMPLE_PROGRAM_ID \
  KEYPAIR_PATH=/tmp/cpi-user.json AUTH_PATH=/tmp/cpi-authority.json npm test
```

The test refuses any RPC other than a validator on this machine. It pauses and resumes both vault programs of that validator with the second key.

## Test of the reclaim

Reclaim opens 7 days after the release time, and a test validator keeps real time. So the full reclaim runs in LiteSVM, where the test sets the clock. It loads the same three compiled programs, needs no validator and creates no key:

```sh
npm run test:reclaim
```

## What was run

Thirteen tests in [test/cpi-rust.test.ts](test/cpi-rust.test.ts) on `solana-test-validator` 4.4.2 with signature verification on, and two tests in [test/reclaim.test.ts](test/reclaim.test.ts) in LiteSVM 1.6.2. Both use the vault builds that have the pause, the SOL ceiling and the mint list (`protected_transfer.so` sha256 `ad87da77d7a87a39059d921df63678a36fdd6ab3b25abb75491323c9652d4467`, `protected_transfer_token.so` sha256 `dd2d5f05adfcf232e7583809d7457935593933a4133f7ea47b35561f303d3b23`).

| Test | Where | Result |
| --- | --- | --- |
| The escrow is funded by an ordinary transfer | validator | pass |
| SOL: create through CPI locks the amount, the vault stores the escrow as the sender, the escrow pays the amount and the rent | validator | pass |
| SOL: cancel through CPI closes the vault and the escrow has everything back | validator | pass |
| SOL: a create above 5 SOL is refused with `Custom(3)` and nothing moves | validator | pass |
| Another signer that names this authority's escrow is refused, and a callee other than the vault program is refused | validator | pass |
| SOL: after a timer of 2 seconds a second wallet sends release, the recipient has the amount and the escrow has the rent back | validator | pass |
| SOL: reclaim through CPI before its time is refused and the vault stays | validator | pass |
| Token: create through CPI moves the tokens from the escrow's token account to the vault token account, the escrow pays the state rent | validator | pass |
| Token: cancel through CPI returns the tokens and both rents to the escrow | validator | pass |
| Token: above the mint's ceiling is `Custom(3)`, a mint that is not on the list is `Custom(100)`, and nothing moves | validator | pass |
| Token: after a timer of 2 seconds a second wallet sends release, the recipient has the tokens and the escrow has both rents | validator | pass |
| Token: reclaim through CPI before its time is refused and the vault stays | validator | pass |
| Pause: while both programs are paused a create through CPI is refused with `Custom(2)` for SOL and for a token, a cancel through CPI still works, and creates work again after the resume | validator | pass |
| SOL: reclaim through CPI is refused one second before 7 days after the release time, and at that time returns everything to the escrow | LiteSVM, clock set by the test | pass |
| Token: the same for a token vault, the tokens and both rents return to the escrow | LiteSVM, clock set by the test | pass |

Not run: devnet, and a reclaim after 7 days of real time on a validator.

## Limits of the example

- One escrow per authority, no spending rules, no record keeping.
- Moving funds from the escrow back to end users is the calling program's own logic and its own responsibility.
- The example is outside the Lean proofs. The proofs cover the vault's payout rules at model level.
