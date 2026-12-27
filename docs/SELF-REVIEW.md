# Self-review of the two protected-transfer programs

Status: a review by the authors of their own code, written on 2 December 2026. No third party has looked at it. On 2 December 2026 both programs were deployed to the devnet ids and read back from the public devnet RPC; the hashes are in REVIEW.md §0. The programs' `maxDelay` is 86,400 s. The SDK default timer is 60 s (SDK range 30–86,400 s), which the program does not see.

Update of 12 December 2026: the token program gained create by a delegate (op 4, row K1b). That token build is recorded in REVIEW.md §0, was tested locally. Update of 14 December 2026: devnet runs that token build since the upgrade in slot 533103381; create by a delegate was simulated there with real accounts, and on 15 December 2026 a signed create by a delegate was sent there and cancelled by the owner (signatures in README.md). Update of 15 December 2026: create refuses a state address left with 0 lamports (op 0 and op 4, `T:152`, REVIEW.md §2.7); that token build is recorded in REVIEW.md §0, and devnet runs it since the upgrade of 16 December 2026 (slot 533687094). Line numbers refer to the build of 15 December 2026 (commit `d5ec0c3`). Update of 22 December 2026: both programs gained the pause for new creates, the SOL program a ceiling of 5 SOL for one vault, and the token program the mint list (REVIEW.md §1.1, §1.2 and §2.3).

How to read it. Every row names the path funds could take, the line that governs it, and what blocks a wrong outcome. The last column says how strongly:

| Tag | Meaning |
|---|---|
| **PROVED** | A Lean theorem in `Verify.lean`. Unless a row says otherwise, the theorem is about `payoutStep` (`Program.lean:66-82`), the pure function that decides who gets what. |
| **DIFF** | `payoutStep` compared with the compiled `.so` on 271,135 inputs, 0 mismatches (REVIEW.md §4.5). Evidence that falls short of a proof. |
| **TESTED** | A LiteSVM test passes against the real `.so` (and the real SPL Token program for the token vault). Test names are in `program/tests/src/main.rs` (`M`) and `program/tests/src/bin/token.rs` (`K`). Signature verification is off in those tests, so a "signer" is the `is_signer` flag. |
| **RUNTIME** | The Solana runtime or the SPL Token program enforces it. We rely on it and do not prove or re-test it beyond the tests that exercise it. |
| **CODE** | Visible in the code, no dedicated test or proof. |
| **NOT COVERED** | Nothing proves or tests it. Listed again in section 5. |

File codes: `P` = `program/ProtectedTransfer/Program.lean`, `T` = `Token.lean`, `D` = `DeclaredId.lean`, `V` = `Verify.lean` (all in `program/ProtectedTransfer/`). `TM` = `program/tests/src/bin/timer.rs` on branch `vault-timer-limits` at `1025548` (tests of `releaseAt`; that branch is outside the public repository). `L` = lean-svm at `bc9c7a14de2da65a05b34ea42e732fc3f94157cb` (`LeanSVM/Input.lean`, `LeanSVM/CPI.lean`, a separate repository; line numbers were read in a local clone at that commit).

Test runs for this document (local, offline, 2026-12-02, the unchanged `.so` files with the hashes in REVIEW.md): SOL `44 passed, 0 failed`; token `54 passed, 0 failed` (full output in `docs/TEST-RUNS.txt`). The public CI run 51778301259 on the builds of 22 December 2026: SOL `70 passed, 0 failed`; token `84 passed, 0 failed`.

---

## 1. The map: every way funds can leave a vault

The code has no fee, no owner field, no upgrade logic and no instruction that moves funds other than the four operations (and the create by a delegate in the token program). Two more instructions write the pause account, and one more in the token program writes the list of mints with their ceilings. Only the creates read these two accounts: they can stop a new vault and cannot touch one that exists. A vault's funds can leave only through the paths below. Anything else is a bug to report, or sits outside the code (section 5, items 1 and 2).

### 1.1 SOL vault (`protected_transfer.so`, `98nkVrG2a1agCdsSVQxGjJDZsn5kVrjU7paHbUrkpR5D`)

Vault account: a PDA of the program, 96 bytes, `[magic "NOVPTV01" | sender | recipient | amount | releaseAt | bump]` (`P:23-26`). Funds in it are lamports.

| # | Path | Who may do it, when | Where | What blocks a wrong outcome | Status |
|---|---|---|---|---|---|
| S1 | **create** (op 0): funds go in, none go out | the sender signs | `P:121-157` | `P:130` sender is signer; `P:133` recipient differs from sender; `P:141` amount at least 1,000,000 lamports; `P:142` delay 1..86400; `P:144-145` checked adds; `P:148` the transfer into the vault is a system-program CPI signed by the sender | TESTED: `M:103`, `M:152`, `M:154`, `M:238-248`. Delay upper bound 86400: tested only on `TM:179,192`. |
| S2 | **cancel** (op 1): all lamports to the sender | stored sender, signing, only while `now < releaseAt` | `P:161-169` (handler), `P:69-72` (decision) | `P:166-169` `senderOk` = key equals the stored sender and `is_signer`; `P:70` needs `senderOk`; `P:71` needs `now < releaseAt`; `P:72` returns `(0, all)`; both credit slots are the `sender` account (`P:169`) | Decision **PROVED**: `V:97` `cancel_requires_sender`, `V:107` `cancel_pays_only_sender`, `V:221` `cancel_non_sender_rejected`. Wiring TESTED: `M:106`, `M:108`, `M:119`, `M:121`, `M:126`; clock edge on `TM:171,184`. |
| S3 | **release** (op 2): `amount` to the recipient, the rest (rent, donations) to the sender | anyone, once `now >= releaseAt`, no upper limit | `P:171-181`, `P:73-75` | `P:179` recipient key equals the stored recipient; `P:180` sender key equals the stored sender; `P:74` needs `now >= releaseAt`; `P:75` returns `(amount, balance - amount)` | Decision **PROVED**: `V:116` `release_after_timer`, `V:126` `payout_conserves`. Wiring TESTED: `M:123`, `M:128`, `M:130`, `M:133`, `M:135`; clock edge `TM:173,182`. |
| S4 | **reclaim** (op 3): all lamports to the sender | stored sender, signing, once `now >= releaseAt + 7 days` and nobody released | `P:161-169`, `P:76-80` | `P:77` needs `senderOk`; `P:78` `releaseAt + 604800` by `checkedAdd64`, so a wrap is an error; `P:79` needs `now >= reclaimAt` | **PROVED**: `V:173` `reclaim_requires_sender_and_delay` (over the naturals, so a wrapped sum cannot satisfy it), `V:198`, `V:206`, `V:214`. TESTED: `M:205-226`; `TM:226-229`. |
| S5 | any other opcode | nobody | `P:201-202`, `P:82` | fails with `InvalidInstructionData`; op 0 goes to `create` | `V:155` `only_cancel_release_or_reclaim` (about `payoutStep`). The unknown-opcode path itself is **CODE** only. |
| S6 | a CPI out of the program that moves vault funds | nobody | `P:148-150` | the only CPIs are Transfer, Allocate, Assign in `create`, to the pinned system program (`P:134`, `L: CPI.lean:303`). `cancel`, `release` and `reclaim` make no CPI | CODE (read all of `P`) |
| S7 | debit of the vault by another program or a stranger | nobody | runtime | before `P:150` the PDA is system-owned and has no private key; after it the account is program-owned and only the owner program can debit lamports | RUNTIME |
| S8 | **replace or close the program** (upgrade authority) | the upgrade authority, today the deployer | outside the code | nothing in the code | **NOT COVERED**. See section 5, items 1 and 2. |

Lamport accounting in `settle` (`P:107-117`): `payoutStep` runs first (`P:113`), then the magic is wiped (`P:114`), the vault balance goes to zero (`P:115`), and the two credits are applied with checked adds (`P:116-117`, `credit` at `P:93-96`). The theorem that the two payouts equal the vault balance (`V:126`, `V:143`) covers the numbers `payoutStep` returns. That `settle` credits the right accounts is TESTED and not proved.

### 1.2 Token vault (`protected_transfer_token.so`, `8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo`)

State account: a PDA of the program, 168 bytes (`T:39`, `T:50-60`). Tokens sit in a separate SPL token account (the "vault token account") owned by the state PDA. Classic SPL Token only.

| # | Path | Who may do it, when | Where | What blocks a wrong outcome | Status |
|---|---|---|---|---|---|
| K1 | **create** (op 0): tokens go in | the sender signs | `T:107-166` | `T:125` signer; `T:128` recipient differs; `T:129-130` system and token program pinned; `T:131-132` mint owned by the token program, length 82; `T:135` sender token account holds that mint, is owned by the sender, initialized; `T:136` vault token account holds that mint, is owned by the state PDA, initialized; `T:138-141` empty, no delegate, no close authority, no wrapped SOL; `T:147-148` amount above 0, delay 1..86400 | TESTED: `K:129`, `K:199`, `K:202-212`, `K:241-250`. Minimum amount: none (only `amount > 0`). |
| K1b | **create by a delegate** (op 4): tokens go in from the owner's token account | an SPL delegate of that account signs; the owner does not | `T:176-179`, `T:107-167` | as K1 with the roles apart: `T:125` the authority signs; `T:128` recipient differs from the owner; `T:135` the source token account is held by the owner; `T:154` PDA seeds use the owner; `T:156` the SPL Token program accepts the transfer only from the owner or a delegate with enough delegated amount; `T:167` the **owner** is stored as the sender, so K2 to K6 pay the owner and need the owner's signature | Recording step **PROVED** in the memory model (`V:414`, `V:426`; section 3). Everything else TESTED: `client/test/token-delegated.test.ts`, 10 tests. Delegation check: RUNTIME (SPL Token). |
| K2 | **cancel** (op 1): all tokens to the sender's token account, vault token account closed | stored sender, signing, only while `now < releaseAt` | `T:254-272`, `T:230-251` | `T:269` the destination token account is owned by the **stored** sender; `T:270-272` `senderOk`; `T:234-236` mint, vault token account and sender wallet equal the stored ones; `T:241` the same `payoutStep` | Decision **PROVED** (same theorems as S2). Wiring TESTED: `K:132-160`, `K:171`, `K:287`. |
| K3 | **release** (op 2): `amount` plus any donated tokens to the recipient's token account, vault token account closed | anyone, once `now >= releaseAt` | `T:274-291`, `T:230-251` | `T:289` the destination is owned by the **stored** recipient, holds the stored mint, state 1 (a frozen account is rejected); `T:291` both payouts go to that account | Decision **PROVED** (as S3). Wiring TESTED: `K:168`, `K:173-192`, `K:222`, `K:285`. |
| K4 | **reclaim** (op 3) | stored sender, signing, once `now >= releaseAt + 7 days` | `T:254-272` | as K2 plus `P:76-80` | **PROVED** decision. TESTED: `K:290-320`. |
| K5 | `CloseAccount` of the vault token account: its rent lamports go to the sender wallet | the program, signed by the state PDA | `T:194-225`, called at `T:246` | destination is the sender account whose key equals the stored sender (`T:236`); SPL requires zero balance and the owner's signature; `payout_drains_vault` (`V:143`) shows the two payouts leave 0 | TESTED: `K:147-156`, `K:188`. The CPI effect itself is RUNTIME (the lean-svm model stubs CPIs; REVIEW.md §5 item 2). |
| K6 | state account lamports to the sender | the program | `T:247-251` | checked add; the receiving account is pinned to the stored sender by `T:236` | TESTED (exact lamport equality, `K:156`, `K:188`). |
| K7 | any CPI other than system Transfer/Allocate/Assign, SPL `TransferChecked` and `CloseAccount` | nobody | `T:151-156`, `T:189`, `T:224` | the token program key is pinned at `T:130` and again at `T:232` (`L: CPI.lean:312`); `SetAuthority`, `Approve` and `Revoke` are not issued (no such opcode in `T`) | CODE. Token-2022 rejected: `K:184`, `K:204-210`. |
| K8 | someone else becomes the authority or a delegate of the vault token account | nobody | SPL Token | only the current owner (the state PDA) can change authority or approve; the program signs for the PDA only inside `T:189` and `T:213-224`, with seeds read from the stored state | RUNTIME + CODE. Delegate and close authority are checked empty at creation (`T:139-140`). |
| K9 | **replace or close the program** | upgrade authority | outside the code | nothing in the code | **NOT COVERED** (section 5). |

---

## 2. Vector by vector (both programs)

| Vector | SOL vault | Token vault | Status |
|---|---|---|---|
| **Signer checks** | create: `P:130`. cancel and reclaim: stored sender key and `is_signer`, `P:166-169`. release: none required, by design | create: `T:125`. cancel and reclaim: `T:270-272`. release: none | `ok = false` cannot succeed: **PROVED** (`V:214`, `V:221`). That `ok` is computed from the right bytes: TESTED (`M:119`, `M:121`, `M:219`, `M:217`; `K:139`, `K:142`, `K:302`) |
| **Owner checks** | vault owner equals the program id: `P:102` (`checkVault`, called at `P:164` and `P:174`) | state owner equals the program id: `T:94` (`checkState`); token accounts owned by the pinned token program: `T:84` | TESTED: `M:159`, `M:161` (program-owned account without the magic); `K:173-182` |
| **Account layout and magic** | length 96 and magic: `P:103-104` | length 168 and magic: `T:95-96` | TESTED (same tests) |
| **PDA seeds** | `[nonce u32 LE, sender, bump]`, proven by the runtime because Allocate and Assign are signed with those seeds (`P:149-150`). Cancel, release and reclaim do not recompute the PDA: they trust program ownership plus the magic | same seeds (`T:153-154`). Payouts are signed with seeds read back from the stored state (`T:183-189`, `T:214-224`) | RUNTIME. TESTED: wrong bump `M:144`, non-PDA `M:147`, live vault `M:150`. A program-owned account with the magic can only come from `create`, because only the owner program writes its data. **Non-canonical bumps are accepted** (a sender can make more than one vault for one nonce); this affects the sender's own addresses only. Untested. |
| **Close and reinit** | after payout the magic is zero and the balance is zero (`P:114-115`); the runtime removes the account at the end of the transaction. A second cancel, release or reclaim fails `checkVault` (`P:104`). `create` over a live vault fails because Allocate fails | `T:247-249` wipes the magic and moves the lamports; the vault token account is closed (`T:246`) | TESTED: `M:108`, `M:135`, `M:150`, `M:224`, `M:226`; `K:160`, `K:192`, `K:309`, `K:320`. **Not tested:** a vault re-funded by a later instruction in the same transaction (it stays with a zeroed magic; its lamports would be stranded and nobody would be paid), and `create` on a pre-funded PDA. |
| **Rent** | create sends `amount + rent` (`P:145`); `rent` comes from the caller. The vault is emptied to zero, so no rent-exempt balance is left in a half-closed account. Release credits `amount` to the recipient: a brand-new recipient must end rent-exempt, which `minAmount` (`P:53`, `P:141`) covers while the rate stays at or below 7,812 lamports per byte | state gets `rent` only (`T:151`); both rents go back to the sender (K5, K6) | TESTED: `M:238-248`. **Not tested:** a `rent` argument below the rent-exempt minimum (the runtime should reject the transaction). |
| **Overflow** | `P:144` (`now + delay`), `P:145` (`amount + rent`), `P:78` (`releaseAt + 604800`), `P:95` (credit); `P:68` guarantees `amount <= balance` before any subtraction (`P:75`) | `T:150`, `T:251`, and `payoutStep` | `V:37` `checkedAdd64_ok`, `V:126` `payout_conserves` (over the naturals), `V:173`. TESTED on the timer branch for hypothetical clocks (`TM:240`, `TM:252`, `TM:317`, `TM:324`). |
| **Clock edge** | cancel at `now == releaseAt` fails (`P:71`); release at `now == releaseAt` succeeds (`P:74`); reclaim opens at `releaseAt + 604800` (`P:79`). The clock is read with the Clock syscall (`P:86-90`), so no account can stand in for it | same, `T:73-77`, `T:237-241` | **PROVED** for the comparisons (`V:97`, `V:116`, `V:173`, `V:206`). TESTED at the boundaries: `M:126`, `M:208`; `TM:168-184`, `TM:226-229`, `TM:275-288`, `TM:309-312`. The cluster clock itself (validator-voted, can drift by seconds) is **NOT COVERED**. |
| **Account substitution** | wrong recipient or sender in release is rejected by key equality (`P:179-180`); a different live vault is accepted by `checkVault` but then its own stored sender and recipient apply | wrong mint, vault token account or sender wallet is rejected by `T:234-236`; a payout token account of another owner or mint by `T:269`, `T:289`; Token-2022 by `T:130`, `T:232` | TESTED: `M:128`, `M:130`; `K:134`, `K:137`, `K:173-182`, `K:184` |
| **Duplicate accounts** | every slot read goes through `requireNonDup` (`L: Input.lean:92`): `P:100`, `P:126-129`, `P:163`, `P:175-176`. The same key twice in one instruction fails with `InvalidAccountData` | `T:82`, `T:92`, `T:116-124`, `T:260-264`, `T:281-285` | TESTED: `M:175`, `M:182`, `M:189`; `K:244-250`, `K:257-270`. Not proved. |
| **Account count** | minimums before any slot is read: `P:190`, `P:193`, `P:196`, `P:199` | `T:300`, `T:303`, `T:306`, `T:309` | TESTED: `M:172`, `M:179`, `M:186`, `M:215`; `K:241`, `K:254`, `K:264`, `K:294` |
| **CPI target pinning** | system program key must be all zero: `P:134` (`L: CPI.lean:303`) | system `T:129`; token program `T:130` and `T:232` (`L: CPI.lean:312`) | TESTED: `M:175`; `K:184`, `K:204-210`, `K:244-247` |
| **Reentrancy** | the only CPIs go to the system program, which does not call back | system program and classic SPL Token, which do not call back; Token-2022 (which has transfer hooks) is rejected | CODE + RUNTIME (the runtime also limits CPI depth and forbids indirect reentrancy). No test of a hostile program, because none can be passed: both programs are pinned. |
| **Declared program id** | `D:36-42`, called at `P:186` before any account is read | `D:45-51`, called at `T:296` | TESTED: `M:253-263`; `K:325-330`. Not proved. The same `.so` at any other address rejects every instruction, so a mainnet vault needs a new build with new ids and new hashes. |
| **Unknown opcode** | `P:201-202` | `T:314-315` | CODE only |
| **Fee or third outflow** | none in `P` | none in `T` | CODE (the whole file contains no fee, admin or owner field). The two payouts sum to the vault balance (`V:126`). |

---

## 3. What the proofs say, exactly

All 32 theorems listed in `program/Axioms.lean` print only standard axioms or none (REVIEW.md §3). Thirteen state, for `payoutStep op ok now releaseAt amount balance`:

- success implies exactly one of: cancel with `ok` and `now < releaseAt` returning `(0, balance)`; release with `releaseAt <= now` returning `(amount, balance - amount)`; reclaim with `ok` and `releaseAt + 7 days <= now` (no wrap) returning `(0, balance)` (`V:46`);
- the two payouts add up to the balance and leave nothing behind (`V:126`, `V:143`);
- only these three operations can pay out (`V:155`).

Three state, for the last step of create in lean-svm's memory model: after `recordSender` the sender field of the state holds the owner's 32-byte key, and the comparison cancel and reclaim use returns true for that key (`V:354`, `V:414`, `V:426`). They assume the state data and the key do not overlap and do not wrap.

Sixteen state the pure rules of the pause, the constant of the SOL ceiling and the rules of the mint list (`V:443-525`, listed in REVIEW.md §3).

The theorems do not say anything about: the handlers (the rest of create included), which accounts receive the numbers, how `ok` is computed, the Clock read, any CPI, PDA derivation, account checks, or the compiler. Those are TESTED or CODE in the tables above.

## 4. Where the evidence is thinnest

1. **The step from the proof to the accounts.** "Funds go only to the stored sender or recipient" is proved for the numbers and rests on code review plus tests for the accounts that receive them (`P:116-117`, `P:169`, `P:181`; `T:242-243`, `T:269`, `T:289`).
2. **Compiler and loader.** The `.so` is trusted to behave like the Lean definitions. The differential test (271,135 cases, 0 mismatches, REVIEW.md §4.5) is evidence for these two binaries only. Third-party work found silent miscompilations in lean-svm earlier (REVIEW.md §5 item 4); more may exist.
3. **CPI effects.** lean-svm models a CPI as a stub, so the effect of `CloseAccount`, `TransferChecked` and the system calls is assumed and checked in LiteSVM with the real SPL Token program.
4. **No fuzzing of handlers, no compute-budget stress test, no automated test against a real upgradeable-loader deploy** (REVIEW.md §5 item 11). Devnet runs of these flows: the SOL program ran create then cancel and create then release on 2 December 2026 (README "Devnet demo"), and both programs ran the same two flows on 7 December 2026 (README "Devnet run of 7 December 2026"). One SOL reclaim ran on devnet on 14 December 2026. No token reclaim has run there.

## 5. Honest gaps (read all of it)

Funds could leave or become stuck in ways the programs do not govern:

1. **Upgrade authority.** Both programs are upgradeable. Whoever holds the upgrade authority can replace the code with code that moves any vault's funds. The authority is the deployer address (`config/devnet-program-ids.json`). The `--final` step has not happened. Until it does, "the program has no admin" describes the code and not the deployment. README.md says so.
2. **Closing the program.** The upgrade authority can also close the program, after which vaults cannot be settled. Same fix as item 1.
3. **Issuer freeze (token vault).** If the mint's freeze authority freezes the vault token account, release, cancel and reclaim all fail. Tested for a vault made by a delegate (docs/op4-threat-review.md, T6). USDC has such an authority.
4. **Frozen or closed sender token account (token vault).** Cancel and reclaim pay into the stored sender's token account (`T:269`, state must be 1). If it is frozen, they fail; if it is closed, they fail until someone recreates it (anyone can create an associated token account). Untested for the closed case.
5. **Recipient problems.** Release fails if the recipient token account is frozen (tested, `K:285`) or closed (untested), and for SOL if the recipient cannot be credited. Reclaim after 7 days is the way out (tested for the frozen case, `K:305`).
6. **Creation can be blocked by a donation (token vault).** `T:138` needs an empty vault token account. If someone deposits one unit into the vault token account of a known `(sender, nonce)` before `create`, that create fails; the sender picks another nonce. Liveness only. Untested.
7. **Pre-funded vault PDA (SOL).** `create` funds, then allocates and assigns, which the lean-svm helper documents as robust to pre-funding (`L: CPI.lean:228-232`). Untested here.
8. **Timer.** The program rejects a delay above 86,400 s (`P:142`, `T:148`). A release date weeks away cannot be set. The upper bound is tested only on the timer branch (`TM:192`).
9. **Cluster clock.** `unix_timestamp` is voted by validators and can drift by seconds. Boundary tests use a clock set by the test.
10. **Non-canonical bumps** are accepted (section 2, PDA row).
11. **Rent argument** below the rent-exempt minimum: the token program refuses a create that leaves the state address with 0 lamports (`T:152`), and the runtime refuses a balance from 1 lamport up to the minimum less one. Tested for the token program (REVIEW.md §2.7). The program does not read the minimum itself.
12. **Hypothetical clocks** (0, negative, `i64::MAX`) are tested only on the timer branch and cannot occur on a real cluster today.
13. **Signatures.** Every test runs with signature verification off. Real signature checking is the runtime's job.
14. **Differential test limits.** Op 0, ops 4 and above, and a zero SOL vault balance cannot reach `payoutStep` in the `.so` and were not compared.
15. **Mainnet.** Neither program exists on mainnet (read-only check on 2026-12-02, see section 6; both were deployed to devnet later that day). The current build accepts only the devnet ids, so it cannot run at a mainnet address.
16. **No third-party review.** Nothing in this document replaces one.
17. **Clock.** `releaseAt` follows the cluster clock (validator-voted `unix_timestamp`), which can differ from UTC wall time by some seconds; the stored value counts.
18. **Create by a delegate (op 4).** The program does not read the delegation; the SPL Token program checks it. Inside the delegated amount the delegate chooses recipient, amount and delay; the owner's tools are the cancel window and `Revoke`. The delegate does not get the state rent back. The devnet upgrade to this build was run on 14 December 2026; the upgrade rehearsal and the rollback rehearsal are LiteSVM program swaps (REVIEW.md §4.3, §5 item 15).

## 6. Checks run for this document

| Check | Result |
|---|---|
| Devnet ids on chain, public RPC, read-only, 2026-12-02 17:19 (Europe/Warsaw) | `getAccountInfo` returned null on devnet and on mainnet for both `98nkVrG2…pR5D` and `8F9a5e1k…aomVo`. The deployer address `6FswgyFa…u3H` exists on devnet only, as a plain system account with 5 SOL. At that time neither program was deployed. Both were deployed to devnet later that day. |
| `program/` hashes | The recorded `.so` hashes in REVIEW.md §0 match a local rebuild (`scripts/lean-verify-devnet.sh selftest`). |
| `.so` hashes | `sha256sum` and Lean Verify hashes of the local copies equal REVIEW.md (`6c5fe5db…24b3`, `156bbff8…9cc3`; trimmed `7a7f975b…e8cd`, `91f8ae17…f7d6`). |
| SOL LiteSVM tests (`pt-tests`) | 44 passed, 0 failed (output: `docs/TEST-RUNS.txt`) |
| Token LiteSVM tests (`token`, real SPL Token program) | 54 passed, 0 failed |
| Token build of 12 December 2026 (op 4), local | `lake build` green, no `sorry`; SOL `.so` byte-identical to devnet's; SOL tests 44 passed, token tests 54 passed, `client/test/token-delegated.test.ts` 10 passed, payout diff 271,135 cases with 0 mismatches. On devnet since 14 December 2026. |
| Lean proofs (`lake build`) | **not re-run** (the main checkout's lean-svm package is broken and `lake` is not run there; Lean Verify rebuilds them in Docker). REVIEW.md records them as checked at this commit. |

## 7. SDK timer default and the mainnet build tools

- SDK: `SDK_DEFAULT_DELAY_SECONDS = 60n`, `SDK_MIN_DELAY_SECONDS = 30n`, `SDK_MAX_DELAY_SECONDS = MAX_DELAY_SECONDS = 86_400n`. The program is unchanged. Payments that take the vault path (`chooseTransferPath`: a `review` verdict, or an `allow` without a complete read) use this timer; an `allow` with a complete read goes direct.
- The mainnet build tools (`scripts/mainnet-build.sh`, `record-program-hashes.py`, `mainnet-deploy-check.py`) stay in the repository for a later mainnet step. `mainnet-build.sh --cluster devnet` with the devnet ids rebuilt both `.so` files byte-identical to REVIEW.md (2 December 2026, temporary copy).
