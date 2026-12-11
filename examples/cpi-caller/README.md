# Calling the vault from another program (CPI example)

A minimal program that holds funds in its own escrow account and pays them out through the SOL vault with a cross-program invocation (CPI). It is an example to read and copy from. It has had no outside review and it is not deployed on any cluster.

## What it shows

The vault treats the account that signs `create` as the sender. A program has no private key, so it signs with a program derived address (PDA): the runtime sets the signer flag for that address when the calling program passes the matching seeds to `invoke_signed`. The vault reads the same signer flag for a wallet and for a PDA, so it needs no special case for callers.

| Step | Who starts it | How |
| --- | --- | --- |
| Create a vault | the authority wallet, through the example program | CPI with the escrow PDA as signer. The escrow becomes the stored sender and pays the amount and the rent. |
| Cancel before the release time | the authority wallet, through the example program | CPI with the escrow PDA as signer. Everything returns to the escrow. |
| Release after the release time | anyone | A direct call to the vault. No CPI and no signature from the sender. The recipient gets the amount, the escrow gets the rent back. |
| Reclaim 7 days after the release time | the authority wallet, through the example program | CPI with the escrow PDA as signer. Everything returns to the escrow. |

The escrow address is `PDA(["ESCR", authority], example program)`, so each authority has its own escrow.

## Two conditions for the paying account

The vault funds a new vault account with a System Program transfer from the sender. The System Program refuses to move lamports out of an account that another program owns or that holds data. A calling program therefore pays from a plain PDA: an address derived from its seeds, owned by the System Program, with zero bytes of data, funded by an ordinary transfer. A PDA that the calling program owns, or one that stores data, cannot be the sender of `create`.

Keep the caller's own records in a separate account.

## Instruction layout of the example program

| Operation | Data | Accounts |
| --- | --- | --- |
| Create | `[0, escrow bump, 6 bytes of padding, 32 bytes of vault create data]` | authority (signer), escrow (writable), vault (writable), recipient, System Program, vault program |
| Cancel | `[1, escrow bump]` | authority (signer), escrow (writable), vault (writable), vault program |
| Reclaim | `[3, escrow bump]` | authority (signer), escrow (writable), vault (writable), vault program |

The 32 bytes of vault create data are the vault's own `create` layout, described in [docs/vault-protocol.md](../../docs/vault-protocol.md): tag 0, nonce, vault bump, amount, delay in seconds, rent.

The example checks that the callee is the vault program at its published address before it lends the escrow's signature. A caller that skips this check would sign for any program a transaction names.

## What was run

Tested with LiteSVM against the same build that runs on devnet. Five tests in [test/cpi.test.mjs](test/cpi.test.mjs) run both compiled programs in LiteSVM, the in-process Solana virtual machine: the vault file `protected_transfer.so` with sha256 `b7a9b8e9bae50b3fbe27bc9205c8a0d19e8cb1b3e925dcb9d735bdd78ab62ec9`, which is the hash of the devnet deployment, and the example program built from [VaultCaller.lean](VaultCaller.lean).

| Test | Result |
| --- | --- |
| Create through CPI stores the escrow as sender; cancel through CPI returns everything | pass |
| Early release is refused; cancel after the timer is refused; a direct release by a third party pays the recipient | pass |
| Reclaim through CPI works from 7 days after the release time and is refused one second earlier | pass |
| Cancel is refused without the authority's signature, for another authority, and for a direct call without the escrow's signature | pass |
| Create is refused without the authority's signature, for another callee, and for an unfunded escrow | pass |

Compute units measured in that run, whole transaction: create through CPI 5,299; cancel through CPI 1,557; direct release 400.

Not run: `solana-test-validator` and a deployment of the example program to devnet. LiteSVM executes the same program bytes with the same runtime rules for CPI and signer seeds, and it is still a different harness from a validator.

## Build and test

Requirements: the Lean toolchain named in `lean-toolchain`, Node.js 22.

```
lake build
lake exe lean-svm build VaultCaller VaultCaller.entrypoint -o build/vault_caller.so
npm install
VAULT_SO=<path to protected_transfer.so> CALLER_SO=build/vault_caller.so npm test
```

Build `protected_transfer.so` from [program/](../../program/) as the main README describes.

## Limits of the example

- It covers the SOL vault. The token vault follows the same idea with token accounts owned by the PDA.
- One escrow per authority, no spending rules, no record keeping.
- The example program is outside the Lean proofs. The proofs cover the vault's payout rules at model level.
