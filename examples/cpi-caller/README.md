# Calling the vault from another program (CPI example)

Two minimal programs that reach the vaults with a cross-program invocation (CPI). They are examples to read and copy from. They have had no outside review and they are not deployed on any cluster.

| Program | Vault | Whose funds | Who is the vault's sender |
| --- | --- | --- | --- |
| [VaultCaller.lean](VaultCaller.lean) | SOL vault | Lamports the calling program holds in its own escrow PDA | The escrow PDA |
| [TokenVaultCaller.lean](TokenVaultCaller.lean) | Token vault, create by a delegate (op 4) | Tokens in a user's own token account, inside an amount the user approved | The user |

The first part of this page is about the SOL example. The token example has [its own section](#token-vault-create-by-a-delegate-through-cpi) below.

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
| Create | `[0, escrow bump, 6 bytes of padding, 32 bytes of vault create data]` | authority (signer), escrow (writable), vault (writable), recipient, System Program, vault program, the vault program's pause account |
| Cancel | `[1, escrow bump]` | authority (signer), escrow (writable), vault (writable), vault program |
| Reclaim | `[3, escrow bump]` | authority (signer), escrow (writable), vault (writable), vault program |

The 32 bytes of vault create data are the vault's own `create` layout, described in [docs/vault-protocol.md](../../docs/vault-protocol.md): tag 0, nonce, vault bump, amount, delay in seconds, rent.

The example checks that the callee is the vault program at its published address before it lends the escrow's signature. A caller that skips this check would sign for any program a transaction names.

## What was run

Tested with LiteSVM against the same build that runs on devnet. Five tests in [test/cpi.test.mjs](test/cpi.test.mjs) run both compiled programs in LiteSVM, the in-process Solana virtual machine: the vault file `protected_transfer.so` with sha256 `ad87da77d7a87a39059d921df63678a36fdd6ab3b25abb75491323c9652d4467`, which is the hash of the devnet deployment, and the example program built from [VaultCaller.lean](VaultCaller.lean).

| Test | Result |
| --- | --- |
| Create through CPI stores the escrow as sender; cancel through CPI returns everything | pass |
| Early release is refused; cancel after the timer is refused; a direct release by a third party pays the recipient | pass |
| Reclaim through CPI works from 7 days after the release time and is refused one second earlier | pass |
| Cancel is refused without the authority's signature, for another authority, and for a direct call without the escrow's signature | pass |
| Create is refused without the authority's signature, for another callee, and for an unfunded escrow | pass |

Compute units measured in that run, whole transaction: create through CPI 5,466; cancel through CPI 1,557; direct release 400.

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

## Token vault: create by a delegate through CPI

[TokenVaultCaller.lean](TokenVaultCaller.lean) pays out a user's tokens through the token vault without holding them. It needs the token vault build with create by a delegate (op 4). Devnet runs the token build with op 4 since 14 December 2026. On 15 December 2026 a signed create by a delegate was sent on devnet (1,000 test tokens into vault `7UXRJWYwdDBzfZTYjj6XGFwLPknpUU5cYVQkHSY9kMgT`) and the owner cancelled it: the tokens returned to the owner's token account. The signatures are in the [README of the repository](../../README.md#devnet-runs-of-15-december-2026). That create was signed by an agent key that held the approval itself. A create through CPI, with a PDA of a calling program as the delegate, has not been sent on devnet: this example runs in LiteSVM.

### How it works

1. The user keeps the tokens in a token account of their own and approves a PDA of the calling program as its SPL delegate, for a limited amount (SPL Token `Approve`). The PDA is `PDA(["DLGT", operator], example program)`.
2. The operator wallet calls the example program. The program calls the token vault's create by a delegate with the PDA as the signing authority, through `invoke_signed`.
3. The SPL Token program moves the tokens from the user's account into the vault. It checks the delegation and lowers what is left of the approved amount.
4. The vault records the user as its sender. The PDA is not stored in the vault.

| Step | Who starts it | How |
| --- | --- | --- |
| Approve an amount | the user | SPL Token `Approve` with the PDA as the delegate. One signature. |
| Create a vault | the operator wallet, through the example program | CPI with the PDA as signer. The PDA pays the state rent. |
| Cancel before the release time | the user | A direct call to the token vault with the user's wallet signature. The tokens return to a token account of the user, and the rent of both vault accounts goes to the user. |
| Release after the release time | anyone | A direct call to the token vault. The recipient gets the tokens, the user gets the rent of both accounts. |
| Reclaim 7 days after the release time | the user | A direct call, as for cancel. |
| End the program's access | the user | SPL Token `Revoke`. One signature. |

So the example program has one instruction. Cancel and reclaim belong to the user's wallet, and the calling program has no part in them.

### What limits the calling program

On chain, the calling program is limited by three things: the approved amount, the user's cancel window on every vault it creates, and `Revoke`. Inside the approved amount the calling program's own rules choose the recipient, the amount and the delay. In this example the rule is the operator's signature and nothing else. A real program puts its own conditions in front of the CPI.

### Conditions for the delegate PDA

- It is the same kind of plain PDA as the SOL escrow: owned by the System Program, zero bytes of data. The token vault takes the state rent from the account that signs create.
- It needs lamports for that rent, and after paying it holds either zero lamports or at least the rent-exempt minimum of an empty account.
- The state rent does not come back to the PDA. It goes to the user when the vault closes. A program that wants it back has to charge for it in its own rules.
- The vault token account exists before the CPI. The tests create it as the associated token account of the state PDA, in the same transaction, paid by the fee payer.

### Instruction layout

| Operation | Data | Accounts |
| --- | --- | --- |
| CreateDelegated | `[0, delegate bump, 6 bytes of padding, 32 bytes of token vault create data]` | operator (signer), delegate PDA (writable), owner, state (writable), recipient, mint, owner's token account (writable), vault token account (writable), System Program, SPL Token program, token vault program, the token vault program's pause account and mint list |

The 32 bytes are the token vault's own layout for op 4: tag 4, nonce, state bump, amount, delay in seconds, rent. The state is `PDA([nonce, owner], token vault program)`: the owner's address seeds it, whoever signs.

The example checks that the callee is the token vault program at its published address and that the inner tag is 4 before it lends the PDA's signature.

### What was run

Six tests in [test/cpi-token.test.mjs](test/cpi-token.test.mjs) run the example program and the token vault build of 22 December 2026 (`protected_transfer_token.so`, sha256 `dd2d5f05adfcf232e7583809d7457935593933a4133f7ea47b35561f303d3b23`) in LiteSVM, with the SPL Token and Associated Token Account programs that LiteSVM bundles. `Approve` and `Revoke` are the real SPL Token instructions.

| Test | Result |
| --- | --- |
| Create through CPI moves the tokens out of the user's account, lowers the approved amount and stores the user as the sender; the PDA pays the state rent and the user pays nothing | pass |
| The user cancels directly and gets the tokens and both rents; a cancel that names the PDA as the sender is refused; a cancel does not raise the approved amount again | pass |
| Early release is refused; after the window a cancel is refused and a direct release by a third party pays the recipient | pass |
| Above the approved amount, with it used up, and after `Revoke` the create is refused and nothing moves | pass |
| Refused without the operator's signature, for another operator's PDA, and for another operator that names the approved PDA | pass |
| Refused for another callee, for an inner instruction other than op 4, and for a PDA without lamports | pass |

Compute units measured in that run: vault token account plus create through CPI in one transaction 22,705; direct cancel by the user 3,166; direct release 3,134.

Not run: a validator, and any devnet transaction. Signature verification is off in LiteSVM; the PDA's signature comes from the runtime's own seed check in both harnesses.

```
lake build
lake exe lean-svm build TokenVaultCaller TokenVaultCaller.entrypoint -o build/token_vault_caller.so
npm install
TOKEN_VAULT_SO=<path to protected_transfer_token.so> TOKEN_CALLER_SO=build/token_vault_caller.so npm run test:token
```

## Limits of the examples

- One escrow per authority and one delegate per operator, no spending rules, no record keeping.
- The token example has no path for tokens the calling program holds itself. For that, give the token account to a PDA and use the token vault's own create (op 0) with that PDA as the sender; it needs the same two conditions as the SOL escrow, since the sender pays the state rent. That path is not built or tested here.
- The example programs are outside the Lean proofs. The proofs cover the vault's payout rules at model level.
