# Create by a delegate (op 4): threat review

Written on 14 December 2026, before the upgrade of the token program on devnet to the build with op 4
(`protected_transfer_token.so`, sha256 `c30d809b62751596af0f6d14da1e62808504821e047de62c33e44007b3c1f57f`).
An internal review by the authors. No third party has reviewed op 4.

Update of 15 December 2026: the finding below is closed in the token build of that day (sha256
`335c22951ca6fa1aaf32b976fda75c79321787e57b88bc0c14dd0dfa55c21f58`). The review was published together with that build. Devnet ran it from the upgrade of 16 December 2026
(slot 533687094) until the upgrade of 22 December 2026; a create with a rent argument of 0, simulated there that day, was refused.
The rows and the tests below are as they stand for that build; T9 and T10 were rewritten, T11 was added.

Every row names the test that covers it. "T1" to "T11" are in `client/test/token-delegated-threats.test.ts`
(11 tests, added with this review); "D1" to "D10" are in `client/test/token-delegated.test.ts`; "CPI" is
`examples/cpi-caller/test/cpi-token.test.mjs`. All run against the compiled program in LiteSVM with LiteSVM's SPL
Token program, signature checks off. Run of 15 December 2026 against the build of that day: T1 to T11 pass, 11 of 11.

## Finding of 14 December 2026, closed in the build of 15 December 2026

**A rent argument of 0 stranded the tokens (T9, T10).** In the token builds of 5 and 12 December 2026, `create`
moved `rent` lamports to the state address and the program did not look at the result. With `rent = 0` and no
lamports at the state address the instruction succeeded, the runtime dropped the state account at the end of the
transaction (0 lamports), and the tokens stayed in the vault token account. That account belongs to the state
address, and every paying instruction reads the state first, so cancel, release and reclaim all failed. A second
create at the same nonce did not reach those tokens. Values from 1 lamport to the minimum less one were and are
refused by the runtime's rent rule (T5).

- It was older than op 4: a sender-signed create (op 0) did the same on the build devnet ran from 5 December 2026
  (`eb5ad11f…5913`) and on the build with op 4 (`c30d809b…f57f`). T10 shows both where the files are present.
  The SOL program was not affected (its vault account holds the amount itself, at least 1,000,000 lamports).
- It needed a wrong client. The SDK builders take the rent from the RPC (`getTokenStateRent`) and refuse
  `rentLamports` of 0 since 14 December 2026. A delegate that did it on purpose gained nothing over a plain
  transfer of the same tokens (row 1).
- Seen in LiteSVM. It was not sent to a cluster by us. Read on devnet on 12 December 2026, the program had no open
  token vaults; whether another caller ever sent such a create there was not checked.
- The fix, in the token build of 15 December 2026: after the transfer of `rent`, create requires the state address
  to hold more than 0 lamports, else `AccountNotRentExempt`, in the code shared by op 0 and op 4. The program does
  not read the cluster's rent-exempt minimum (REVIEW.md §2.7 says why); the runtime refuses every balance from 1
  lamport up to the minimum less one. Together a create passes when the state address ends with at least the
  minimum. T9 (op 4) and T10 (op 0) show the refusal, and that nothing moves.
- The fix does not reach tokens stranded by an earlier build. None are known.

T11 is the rehearsal for the upgrade from the build of 12 December 2026 and for the way back: vaults made under
either build, by op 0 and by op 4, are cancelled and released under the other. After a rollback the earlier build
accepts a rent of 0 again.

## Risks

| # | Risk | What the program does | Test | Result |
|---|---|---|---|---|
| 1 | The delegate spends inside the approval and outside the vault | Nothing can stop it: an SPL delegation lets the delegate send a plain `Transfer` with no vault. The delegate also picks the recipient and the window (the program accepts 1 second; the SDK builder refuses under 30). The one limit the chain holds is the approved amount, shared by both ways. The delegate's own signing account cannot be the recipient (same account in two slots). | T1 | pass: plain transfer works, 1 second window works, the amount limit holds |
| 2 | Approve and Revoke races | The delegation is read by the SPL Token program inside the same instruction that moves the tokens. Revoke first: create fails and leaves nothing. Create first: the vault stays and the owner cancels. A lower Approve and a change of delegate apply at once. Two creates in one transaction above the amount fail together. A refund does not give the amount back to the delegate (D2). | T2, D5 | pass |
| 3 | A malicious or wrong mint | The mint must be owned by the classic token program and be 82 bytes; a token account in the mint slot is refused; the source and the vault token account must be of that mint. The stored mint is checked again at every exit (D2 to D4 use it). A mint with a freeze authority: see row 5. | T3, T7, Rust `token_create_mint_mismatch_rejected_before_transfer_checked` | pass |
| 4 | Token-2022: transfer fees, transfer hooks, other extensions | Refused as a whole. The token program slot is pinned to the classic program, and the mint, the source and the vault token account must be owned by it. A Token-2022 mint with or without extension bytes, a Token-2022 token account in either slot and the Token-2022 program are each refused, and nothing moves. No extension reaches the program's logic. | T3 | pass |
| 5 | Freeze authority | A frozen source: create refused. A frozen vault token account: cancel, release and reclaim fail and the tokens stay until a thaw; after it the clock rules apply again. The freeze authority of a mint can hold a vault's tokens for as long as it wants. This is a power of the mint's issuer over any token account. | T6 | pass |
| 6 | Rent and close authority | The vault token account must be empty, with no delegate, no close authority, not wrapped SOL, not frozen, held by the state address. Nobody closes it or moves tokens out around the program. A rent argument from 1 lamport to the minimum less one is refused; lamports above the minimum, and lamports sent to the state address in advance, go to the owner at close. Rent 0 with nothing at the state address: refused by the program since the build of 15 December 2026 (the finding above). | T4, T5, T9, T10 | pass |
| 7 | Tokens sent to the vault token account before the create | The create at that nonce is refused (the account is not empty). It costs the sender of the dust the rent of a token account, and it costs the creator one nonce: the next nonce works. A client should retry with another nonce. | T4 | pass |
| 8 | CPI callers that pass unexpected accounts | Accounts after the nine are ignored. A wrong account in any slot, a read-only source or state, and one account in two slots are refused. Through CPI the delegate is a PDA of the caller: another callee, another inner instruction, a missing operator signature and a PDA without lamports for the rent are refused in the example program's tests. Depth: caller, vault, token program is 3 of the runtime's 4 levels; a program that calls the caller has one level left. | T7, D6, CPI | pass |
| 9 | Compute limits | Measured, whole transaction: vault token account plus create 19,196 units; create alone 5,673; cancel 3,161; release 3,129; reclaim 3,172; create through CPI with the vault token account 22,324. The default limit of one instruction is 200,000. | T8, CPI | pass |

## Not covered by this review

- Everything is LiteSVM. No row was run on a cluster.
- Non-canonical bumps for op 4 (the same gap as op 0, REVIEW.md §5).
- The proofs are about `payoutStep` and about the write of the sender field; no theorem is about the account checks
  of `createCore`.
- A delegate key that leaks: the approved amount is the loss limit, and the vault does not lower it.
