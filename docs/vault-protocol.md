# Vault protocol

This document describes the two vault programs as they are deployed on devnet, for a developer who wants to call them from a client or from another program. It is written from the source in `program/ProtectedTransfer/`. Line numbers refer to `Program.lean` (SOL) and `Token.lean` (SPL Token) at the commit that holds this file.

Status: devnet prototype. No third-party audit. Nothing is deployed on mainnet. Both programs are upgradeable and Noventia holds the upgrade authority (see [Trust](#what-is-proven-tested-and-trusted)).

## Programs

| Program | Devnet address | Asset |
| --- | --- | --- |
| SOL vault | `98nkVrG2a1agCdsSVQxGjJDZsn5kVrjU7paHbUrkpR5D` | lamports |
| Token vault | `8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo` | classic SPL Token (`TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`) |

Each program checks at its entrypoint that it runs at its declared address and fails with `IncorrectProgramId` anywhere else. Token-2022 mints and accounts are refused.

The programs have no fee instruction and no configuration of amounts, delays or recipients. Each program has a pause account that can stop new creates, and the token program has a list of the mints it takes, each with a ceiling for one vault. Cancel, release and reclaim read neither, so a vault that exists always runs to its end. See [Pause for new creates](#pause-for-new-creates) and [Mint list of the token program](#mint-list-of-the-token-program).

## Roles

| Role | Who | What it can do |
| --- | --- | --- |
| Sender | The account that signs `create`. A wallet or a program derived address (PDA) of a calling program. | Cancel before the release time. Reclaim 7 days after the release time. Receives the rent back in every outcome. |
| Recipient | The address named at `create`. Must differ from the sender. | Receives the amount on release. Has no instruction of its own and signs nothing. |
| Anyone | Any fee payer. | Release after the release time. The funds go to the stored recipient whoever sends the transaction. |
| Noventia | The upgrade authority of the deployment, and a guardian it can name. | Signs the pause, guardian and mint list instructions (tags 5, 6 and 7). No instruction gives it a vault's funds. Can replace the code of the programs. |

How the sender is recognised: the handlers read the runtime signer flag of the sender account and compare its key with the sender stored in the vault (`Program.lean` lines 145 and 184 to 187, `Token.lean` lines 140 and 287 to 289). The runtime sets that flag for a wallet that signed the transaction and for a PDA whose calling program passed the matching seeds to `invoke_signed`. The vault makes no distinction between the two.

## Life of a vault

```
            create (sender signs)
                    |
                    v
   +----------------------------------+
   | OPEN, now < releaseAt            |--- cancel (sender signs) ---> closed, all to sender
   +----------------------------------+
                    | time passes
                    v
   +----------------------------------+
   | RELEASABLE, now >= releaseAt     |--- release (anyone) --------> closed, amount to recipient
   +----------------------------------+
                    | 7 days pass, nobody released
                    v
   +----------------------------------+
   | RECLAIMABLE,                     |--- release (anyone) --------> closed, amount to recipient
   | now >= releaseAt + 604,800       |--- reclaim (sender signs) --> closed, all to sender
   +----------------------------------+
```

There is no state field for these stages. A vault is either live (the account exists with its magic value) or closed (the account is emptied and its magic is cleared in the same instruction). The stage follows from the cluster clock and `releaseAt`.

Timers:

- `releaseAt` = the Clock sysvar's `unix_timestamp` at `create` + `delay`. `delay` is 1 to 86,400 seconds.
- Cancel works while `now < releaseAt`.
- Release works once `now >= releaseAt`, with no upper limit.
- Reclaim works once `now >= releaseAt + 604,800` (7 days), if the vault is still live.
- Between `releaseAt` and `releaseAt + 604,800` the sender has no way to take the funds back. In that week the one possible outcome is a release to the recipient.

`now` is the cluster clock, which can differ from wall time by some seconds.

## Addresses

SOL vault account and token state account, same rule in both programs:

```
PDA(seeds = [nonce as u32 little-endian (4 bytes), sender (32 bytes)], program) with bump
```

The sender picks the nonce, so one sender can hold many vaults at once. Use a fresh nonce for each vault: a second `create` at the address of a closed vault is untested. The client finds the bump with the usual `findProgramAddress` search and passes it in the instruction data. The programs do not search for the bump: the runtime refuses the signed `Allocate` and `Assign` unless the vault address equals the PDA of those seeds. Use the canonical bump. A vault at another valid bump is untested.

The token vault also uses one SPL token account per vault (the "vault token account"), which the client creates before `create`. Any address works as long as the account meets the conditions listed under token `create`. The associated token account of the state PDA is the usual choice.

## SOL vault instructions

All multi-byte numbers are little-endian. Byte 0 of the data is the instruction tag. S = signer, W = writable.

### create (tag 0)

Data, 32 bytes:

| Offset | Size | Field |
| --- | --- | --- |
| 0 | 1 | tag = 0 |
| 1 | 4 | nonce (u32) |
| 5 | 1 | bump |
| 6 | 2 | padding, ignored |
| 8 | 8 | amount in lamports (u64) |
| 16 | 8 | delay in seconds (u64) |
| 24 | 8 | rent in lamports (u64) |

Accounts:

| # | Account | Flags | Checks |
| --- | --- | --- | --- |
| 0 | sender | S, W | signer flag set; differs from recipient |
| 1 | vault | W | must be the PDA of `[nonce, sender]` with `bump`; must not exist yet with data |
| 2 | recipient | none | any address other than the sender |
| 3 | System Program | none | `11111111111111111111111111111111` |
| 4 | pause | none | must be the pause address of the program; when it was made and its flag is set, the create fails with `Custom(2)` |

Rules: `1,000,000 <= amount <= 5,000,000,000` lamports (5 SOL), `1 <= delay <= 86,400`. `rent` is the rent-exempt minimum for a 96 byte account, which the caller reads from `getMinimumBalanceForRentExemption(96)`.

Effect: the sender pays `amount + rent` into the vault through a System Program transfer. The vault is allocated (96 bytes), assigned to the program and written.

Because the payment is a System Program transfer from the sender, the sender account must be owned by the System Program and hold no data. A wallet meets this. A PDA meets it when it is a plain derived address funded by a transfer. See [Calling from another program](#calling-from-another-program).

### cancel (tag 1) and reclaim (tag 3)

Data: one byte, the tag.

| # | Account | Flags | Checks |
| --- | --- | --- | --- |
| 0 | sender | S, W | key equals the stored sender and the signer flag is set |
| 1 | vault | W | owned by the program, 96 bytes, magic present |

Cancel requires `now < releaseAt`. Reclaim requires `now >= releaseAt + 604,800`. Both pay every lamport of the vault to the sender and close the vault.

### release (tag 2)

Data: one byte, the tag. No signer other than the fee payer, who can be anyone.

| # | Account | Flags | Checks |
| --- | --- | --- | --- |
| 0 | vault | W | owned by the program, 96 bytes, magic present |
| 1 | recipient | W | key equals the stored recipient |
| 2 | sender | W | key equals the stored sender |

Requires `now >= releaseAt`. Pays `amount` to the recipient and the rest of the vault balance (the rent, plus any lamports someone added) to the sender, then closes the vault.

### SOL vault account layout (96 bytes)

| Offset | Size | Field |
| --- | --- | --- |
| 0 | 8 | magic `NOVPTV01` |
| 8 | 32 | sender |
| 40 | 32 | recipient |
| 72 | 8 | amount (u64) |
| 80 | 8 | releaseAt, unix seconds (u64) |
| 88 | 1 | bump |
| 89 | 7 | padding |

To list the live vaults of a sender, call `getProgramAccounts` with a `dataSize` filter of 96 and a `memcmp` at offset 8. For a recipient use offset 40.

## Token vault instructions

Same tags and the same 32 byte `create` data layout as the SOL vault. Here `amount` is in the token's base units and `rent` is the rent-exempt minimum for the 168 byte state account. From the token build of 15 December 2026 (on devnet since 16 December 2026) the program refuses a create that would leave the state address with 0 lamports (`AccountNotRentExempt`); the runtime refuses a balance from 1 lamport up to the minimum less one. Lamports already at the state address count. There is no minimum amount other than `amount > 0`.

### create (tag 0)

| # | Account | Flags | Checks |
| --- | --- | --- | --- |
| 0 | sender | S, W | signer flag set; differs from recipient |
| 1 | state | W | the PDA of `[nonce, sender]` with `bump` |
| 2 | recipient | none | the recipient's wallet address (the owner of the token account that will be paid), other than the sender |
| 3 | mint | none | owned by the classic SPL Token program, 82 bytes |
| 4 | sender token account | W | SPL token account of `mint` whose owner is the sender, initialized |
| 5 | vault token account | W | SPL token account of `mint` whose owner is the state PDA, initialized, balance 0, no delegate, no close authority, not wrapped SOL |
| 6 | System Program | none | fixed address |
| 7 | Token Program | none | `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA` |
| 8 | pause | none | as in the SOL `create` |
| 9 | mint list | none | must be the mint list address of the program; the mint must be on it, else `Custom(100)`; `amount` must be at most the mint's ceiling, else `Custom(3)` |

The program takes the mints on its list and no other. Each entry carries a ceiling for one vault in the mint's base units. See [Mint list of the token program](#mint-list-of-the-token-program).

The vault token account must exist before `create`. Create it in an earlier instruction of the same transaction, for example with the Associated Token Account program for owner = state PDA. Its rent is paid by whoever creates it and returns to the sender when the vault closes.

Effect: the sender pays `rent` into the state account (System Program transfer, so the same two conditions on the sender account apply), the state is allocated and assigned, and `amount` tokens move from the sender token account to the vault token account with `TransferChecked`, authorised by the sender's signer flag.

### create by a delegate (tag 4)

On devnet since the upgrade of 14 December 2026 (slot 533103381). The token build devnet ran before that, of 5 December 2026, has tags 0 to 3.

The data is the 32 bytes of `create` with tag 4. An SPL delegate signs in place of the owner of the tokens.

| # | Account | Flags | Checks |
| --- | --- | --- | --- |
| 0 | authority | S, W | signer flag set |
| 1 | owner | none | differs from recipient; recorded as the vault's sender |
| 2 | state | W | the PDA of `[nonce, owner]` with `bump` |
| 3 | recipient | none | as in `create` |
| 4 | mint | none | as in `create` |
| 5 | owner token account | W | SPL token account of `mint` whose owner is account 1, initialized |
| 6 | vault token account | W | as in `create` |
| 7 | System Program | none | fixed address |
| 8 | Token Program | none | `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA` |
| 9 | pause | none | as in the SOL `create` |
| 10 | mint list | none | as in `create` |

Effect: the authority pays `rent` into the state account, the state is allocated and assigned with the seeds `[nonce, owner, bump]`, and `amount` tokens move from the owner token account to the vault token account with `TransferChecked`, authorised by the authority's signer flag. The SPL Token program accepts that transfer when the authority is the approved delegate of the owner token account and the remaining delegated amount covers `amount`. Without an `Approve`, above the delegated amount, or after a `Revoke`, the transfer fails and the whole transaction is rolled back.

The state has the same layout as after `create`, with the owner in the sender field. The key of the authority is not stored. What follows from that:

- `cancel` and `reclaim` need the owner's signature. The authority cannot send them.
- A refund goes to a token account whose owner is the owner. The owner picks which one when cancelling.
- The rent of the state account and of the vault token account goes to the owner when the vault closes. The authority paid the state rent at create, so that rent moves from the authority to the owner.
- A refund is an ordinary transfer. It does not restore the delegated amount; the owner gives a new `Approve` when needed.
- The owner token account can be any token account of the owner. A separate account for payouts keeps the delegation away from the owner's main balance.

### cancel (tag 1) and reclaim (tag 3)

| # | Account | Flags | Checks |
| --- | --- | --- | --- |
| 0 | sender | S, W | key equals the stored sender and the signer flag is set |
| 1 | state | W | owned by the program, 168 bytes, magic present |
| 2 | mint | none | equals the stored mint |
| 3 | vault token account | W | equals the stored vault token account |
| 4 | sender token account | W | SPL token account of the mint whose owner is the stored sender |
| 5 | Token Program | none | fixed address |

All tokens in the vault token account go to the sender token account. The vault token account is closed with the stored sender as destination of its rent, and the state account's lamports go to the sender.

### release (tag 2)

| # | Account | Flags | Checks |
| --- | --- | --- | --- |
| 0 | state | W | owned by the program, 168 bytes, magic present |
| 1 | mint | none | equals the stored mint |
| 2 | vault token account | W | equals the stored vault token account |
| 3 | recipient token account | W | SPL token account of the mint whose owner is the stored recipient, initialized |
| 4 | sender | W | key equals the stored sender |
| 5 | Token Program | none | fixed address |

All tokens in the vault token account go to the recipient token account, including any tokens someone added on top of `amount`. The rent of both closed accounts goes to the sender.

The recipient token account must exist at release time. The program does not create it. If it is missing or frozen, release fails and the sender can reclaim after 7 days.

### Token state account layout (168 bytes)

| Offset | Size | Field |
| --- | --- | --- |
| 0 | 8 | magic `NOPTKT01` |
| 8 | 32 | sender |
| 40 | 32 | recipient (wallet) |
| 72 | 32 | mint |
| 104 | 32 | vault token account |
| 136 | 8 | amount (u64) |
| 144 | 8 | releaseAt, unix seconds (u64) |
| 152 | 1 | bump |
| 153 | 1 | mint decimals |
| 154 | 2 | padding |
| 156 | 4 | nonce (u32) |
| 160 | 8 | padding |

## Rules that hold for every instruction

- Every account slot must be its own entry. An instruction that names the same account in two slots fails with `InvalidAccountData`.
- More accounts than listed are ignored. Fewer fail with `NotEnoughAccountKeys`.
- The programs write no logs and return no data. Read the result from the account changes.

## Fees and costs

The programs charge no fee and no address of Noventia receives funds in any instruction.

What a user pays:

- The network transaction fee.
- Rent for the vault account (and for the vault token account in the token vault). It is locked while the vault is live and returns to the sender when the vault closes, whatever the outcome.

Compute units measured in LiteSVM against the builds recorded in REVIEW.md §0: SOL create 4,078, cancel 353, release 400; token create 5,893, cancel 3,166, release 3,134. A create that goes through a calling program's CPI measured 5,466 for the whole transaction in the example under `examples/cpi-caller`.

## Errors

The programs return standard Solana program errors and three custom codes.

| Error | When |
| --- | --- |
| `IncorrectProgramId` | The program runs at an address other than its declared one, or the System or Token program account is not the expected program. |
| `InvalidInstructionData` | Empty data, unknown tag, or `create` data shorter than 32 bytes. |
| `NotEnoughAccountKeys` | Fewer accounts than the instruction needs. |
| `MissingRequiredSignature` | `create` without the sender's signer flag. Cancel or reclaim where the account in slot 0 is not the stored sender or did not sign. |
| `InvalidArgument` | Sender equals recipient; amount 0; delay outside 1 to 86,400; cancel at or after `releaseAt`; release before `releaseAt`; reclaim before `releaseAt + 604,800`; release with a recipient or sender account that differs from the stored one; token cancel, release or reclaim with a sender account that differs from the stored one. |
| `Custom(1)` | SOL `create` with an amount below 1,000,000 lamports. |
| `Custom(2)` | A create while new creates are paused. |
| `Custom(3)` | SOL `create` with an amount above 5,000,000,000 lamports. Token create, by the owner or by a delegate, with an amount above the mint's ceiling. |
| `Custom(100)` | Token create, by the owner or by a delegate, with a mint that is not on the program's list, or before the list was made. |
| `InvalidAccountData` | The same account in two slots; an account that must be writable is not marked writable; wrong data size; a token account with the wrong mint or owner or not initialized; a vault token account that is not empty or has a delegate or close authority; a mint or vault token account that differs from the stored one. |
| `IllegalOwner` | The vault or state account is not owned by the program; a mint or token account is not owned by the classic SPL Token program. |
| `UninitializedAccount` | The vault or state account has no magic value: it was closed or was not created by the program. |
| `InsufficientFunds` | The vault holds less than the stored amount. |
| `ArithmeticOverflow` | A sum of two u64 values does not fit. |
| `UnsupportedSysvar` | The Clock sysvar could not be read. |

Errors from inner calls pass through unchanged: for example a System Program error when the sender cannot pay or the vault address already holds an account, a runtime error when the vault address does not match its seeds, and SPL Token errors for a frozen account.

A note on reading errors: when two conditions fail at once, the handler reports the one it checks earlier. A cancel by the right sender after the timer gives `InvalidArgument`. In the SOL vault, a cancel by another signer gives `MissingRequiredSignature` at any time. In the token vault it gives `InvalidAccountData` when the refund account is the signer's own, and `InvalidArgument` when it is the sender's.

## Calling from another program

A program calls the vault with a cross-program invocation and signs as the sender with one of its PDAs. The working example, with tests, is in [examples/cpi-caller](../examples/cpi-caller/).

What the calling program must arrange:

1. **A plain PDA as sender.** The address is derived from the caller's seeds, stays owned by the System Program and holds zero bytes of data. Fund it with ordinary transfers. The System Program refuses to move lamports out of an account that is owned by another program or that holds data, so a PDA that stores the caller's records cannot pay for `create`.
2. **Signer seeds on every call that needs the sender**: `create`, `cancel`, `reclaim`. The account metas of the inner instruction mark the PDA as signer and writable.
3. **The vault address** is `PDA([nonce, caller's PDA], vault program)`. The caller's PDA takes the place of the wallet in the seeds.
4. **For tokens**, the sender token account is a token account whose owner is the caller's PDA. The PDA's signer flag authorises the inner `TransferChecked`.
5. **Rent of the plain PDA.** After `create` the PDA must hold either zero lamports or at least the rent-exempt minimum of an empty account. The runtime refuses a transaction that leaves it in between.
6. **A check of the callee.** Compare the vault program's address with the published one before lending the PDA's signature.

Release needs no CPI. Any wallet or bot can send it after the timer, and the calling program does not have to be involved.

Call depth: `create` makes inner calls to the System Program (and to the Token Program in the token vault), so the deepest call sits two levels below the calling program. Solana allows four nested calls below a transaction's own instruction. This fits when the transaction invokes the calling program directly; count the levels if another program calls it.

Every refund goes to the stored sender, which is the caller's PDA. Moving funds from that PDA back to end users is the calling program's own logic and its own responsibility.

## Calling from an off-chain operator

A service that holds a wallet key can use the vault with no program of its own: the operator wallet signs `create` as sender and signs `cancel` when a check fails within the timer. The TypeScript clients are in `client/src/sol` and `client/src/token`, and `examples/demo-agent` shows the flow. In this setup the operator wallet is the sender, so refunds land in the operator wallet and the operator key is what must be protected.

## What is proven, tested and trusted

The full statement is in the [README](../README.md#what-is-proven-what-is-tested-what-is-trusted). In short:

| Layer | Status |
| --- | --- |
| The payout rules: who can cancel, release and reclaim, when, and how the vault balance is split (`payoutStep`) | Proven in Lean at model level: 13 theorems, checked by the Lean kernel on every build. |
| The recorded sender of a token vault, the rules of the pause and of the mint list, the constant of the SOL ceiling | Proven in Lean at model level: 19 theorems, checked the same way. |
| The instruction handlers: account checks, how the sender flag is computed, where the two shares are credited, `create` as a whole, all token transfers | Tested, with no proof. 70 SOL tests and 84 token tests run the compiled programs in LiteSVM. A differential test compared the Lean definition with the compiled programs on 271,135 cases with 0 mismatches. |
| Devnet | Create with cancel and create with release ran for both programs. A SOL reclaim ran on devnet on 14 December 2026; a token reclaim has not run there. A release sent by a wallet other than the sender was confirmed by simulation against devnet and by the LiteSVM tests; the release transactions recorded so far were sent by the sender's wallet. |
| Calling through CPI | Tested in LiteSVM with the example programs. The Rust example also runs on a local validator in CI. Not run on devnet. |
| The compiler from Lean to sBPF, the Lean kernel, the Solana runtime, the System and SPL Token programs | Trusted. |
| The upgrade authority | Trusted. The holder of that key can replace the code of both programs. |

Known gaps, in addition to the list in the README: a vault at a non-canonical bump, a second `create` at the address of a closed vault and a closed recipient token account are untested. A frozen vault token account is tested for create by a delegate ([op4-threat-review.md](op4-threat-review.md)).

## Pause for new creates

Each program has one pause account at the address derived from the seeds `"PAUS"` and the program id. The address is compiled into the program. It is the last account of a SOL create, and the one before the mint list in a token create. An account that was not made yet reads as not paused.

| Offset | Size | Field |
| --- | --- | --- |
| 0 | 8 | magic `NOVPAUS1` |
| 8 | 1 | paused: 0 or 1 |
| 9 | 7 | zero |
| 16 | 32 | guardian, all zero when none is named |

Two instructions write it. Both take the same accounts: signer (S, W), pause (W), the program data account of the program, System Program. The account is made on the first of them, and the signer pays its rent then.

| Tag | Data | Who may sign |
| --- | --- | --- |
| 5, set pause | flag (u8) at offset 1, rent (u64) at offset 8 | flag 1: the upgrade authority or the guardian. Flag 0: the upgrade authority. |
| 6, set guardian | rent (u64) at offset 8, guardian key at offset 16 (all zero removes it) | the upgrade authority |

The upgrade authority is read on chain from the program data account, so the pause has the same holder as the upgrade right and moves with it. A program whose upgrade authority was removed can no longer be paused or resumed by anyone other than a guardian named before, who can pause.

What the pause can do: refuse new creates. What it cannot do: touch a vault, change a recipient, an amount or a timer, or stop a cancel, a release or a reclaim. Those instructions do not take the pause account.

## Mint list of the token program

The token program has one mint list account at the address derived from the seeds `"MINT"` and the program id. The address is compiled into the program, and both token creates name it as their last account, after the pause account. While the account was not made yet, the list is empty and every token create fails with `Custom(100)`.

Layout (336 bytes): the magic `NOVMINT1` (8 bytes), 8 bytes of padding, then 8 entries of 40 bytes: the mint (32 bytes) and its ceiling (u64, little-endian). An entry is in use when its ceiling is above 0.

| Tag | Data | Accounts | Who may sign |
| --- | --- | --- | --- |
| 7, set mint ceiling | rent (u64) at offset 8, ceiling (u64) at offset 16, mint key at offset 24 | signer (S, W), mint list (W), program data, System Program | the upgrade authority |

A ceiling above 0 lists the mint or replaces its ceiling in the same entry. A ceiling of 0 removes the mint. A ninth mint is refused while 8 are listed. `rent` is paid by the signer when the account is made, on first use.

The list has one holder: the upgrade authority, read on chain from the program data account, as for the pause. The guardian of the pause has no instruction that takes the list.

What the list can do: refuse a new token vault for a mint, or above an amount. What it cannot do: touch a vault. A vault whose mint left the list is cancelled, released and reclaimed as before; those instructions do not take the list account.

Since 22 December 2026 the list on devnet holds devnet USDC (`4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU`) and one test mint. A mint of your own is refused by the devnet program until it is listed.

## Versioning

The programs carry no version field in instructions. The magic values (`NOVPTV01`, `NOPTKT01`) identify the account layouts described here. A change of layout would use new magic values. The version with the pause account, the SOL ceiling and the mint list changed the account list of every create: a create built for the earlier version fails with `NotEnoughAccountKeys`. A create built for this version is accepted by the earlier one, which ignores the added accounts. While the programs are upgradeable, check the on-chain bytes against this repository as the README describes before relying on this document.
