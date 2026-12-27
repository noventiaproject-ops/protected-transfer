# REVIEW: read this before any deploy

This is for whoever reviews the two on-chain programs before they go to devnet. It lists every check the code makes, what each test exercises, and, most importantly, what is **not** proven or tested.

Status: prototype, **not audited**. Devnet only: deployed to devnet by the deployer on 2026-12-02 (the build without security.txt, §0); not on mainnet. Line numbers refer to the build of 15 December 2026 (commit `d5ec0c3`). The table in §1.1, the rows marked "today's source" and the known issues in §5 use the line numbers of the build of 22 December 2026.

Token build of 12 December 2026: `Token.lean` gained a fifth instruction, create by an SPL delegate (op 4, §2.8). Devnet runs that build (`c30d809b…f57f`, 11,992 bytes) since the upgrade of 14 December 2026 (slot 533103381); before that devnet ran the token build of 5 December 2026 (`eb5ad11f…5913`, 11,512 bytes). Token build of 15 December 2026: one more check in create, for op 0 and op 4 (§2.7, the rent argument). That build is recorded in §0; devnet runs it since the upgrade of 16 December 2026 (slot 533687094). Builds of 22 December 2026: both programs gained the pause for new creates (ops 5 and 6), the SOL program a ceiling of 5 SOL for one vault, and the token program a list of accepted mints with a ceiling for each. These builds are recorded in §0; devnet runs them since the upgrades of 22 December 2026 (slots 535831256 and 535831336), and the bytes on chain were read back that day and equal the built files.

Devnet program ids (2026-12-01): both programs now accept only their declared devnet id (§0.1). The ids are public addresses supplied by the deployer; no key is in this repository. Nothing was deployed or upgraded by us.

Scope, as of this commit:

| File | What it is |
|---|---|
| `program/ProtectedTransfer/Program.lean` | SOL vault |
| `program/ProtectedTransfer/DeclaredId.lean` | Declared devnet program ids and the entrypoint id checks (§0.1) |
| `config/devnet-program-ids.json` | Source of truth for the three devnet public addresses (deployer, SOL program, token program) |
| `scripts/check-program-ids.py` | Checks that the config, `DeclaredId.lean` and the deploy script hold the same ids |
| `program/ProtectedTransfer/Token.lean` | Classic SPL Token vault |
| `program/ProtectedTransfer/Verify.lean` | Proofs |
| `program/Axioms.lean` | Axiom report for every theorem |
| `program/SecurityTxt.lean`, `program/security-txt.conf` | Post-link step that adds the security.txt section, and its values (§0.2). Not program code |
| `scripts/security_txt.py`, `scripts/security-txt-parse/`, `scripts/test-security-txt.sh`, `scripts/record-security-txt-build.py` | security.txt: second implementation and parser, reference-parser check, test, hash recording (§0.2) |
| `program/tests/src/main.rs` | SOL LiteSVM tests |
| `program/tests/src/bin/token.rs` | Token LiteSVM tests |
| `program/tests/src/bin/payout_diff.rs`, `program/tests/lean/PayoutDiff.lean`, `program/tests/lean/PayoutDiffEdges.lean`, `scripts/test-payout-diff.sh` | Differential test of `payoutStep`: Lean definition vs both product `.so` files (§4.5) |
| `client/src/sol/index.ts`, `client/test/sol-client.test.ts` | TS client and its tests against the SOL `.so` |
| `client/src/token/index.ts`, `client/test/token-client.test.ts` | TS token client (create / cancel / release / reclaim builders, PDA and state helpers) and its tests against the token `.so` |
| `client/test/token-delegated.test.ts` | Tests of op 4 against the token `.so`, including an upgrade rehearsal from the build on devnet and a rollback rehearsal back to it (§4.3) |
| `examples/demo-agent/` | Off-chain example agent that uses the token client. **Not on chain** and not part of what is reviewed here; see its README |
| `scripts/deploy-devnet.sh` | Devnet deploy + deployed-bytes check (§6), locked to the three ids. **Not run** for a deploy. |

Product rules the code must keep:

0. **Create** (op 0): the sender signs; SOL `amount` must be at least 1,000,000 lamports (`minAmount`, §4.4).
   **Create by a delegate** (token program, op 4): an SPL delegate of the owner's token account signs. The owner is stored as the sender, so rules 1 to 3 treat the owner as the sender and the delegate has no right over the vault after create (§2.8).
1. **Cancel** (op 1): only the stored sender, signing, and only while `now < releaseAt`. Everything goes back to the sender.
2. **Release** (op 2): anyone, any time once `now >= releaseAt` (no upper limit). `amount` goes to the stored recipient. Rent and any leftover lamports go to the sender (SOL). Any extra tokens go to the recipient (token, see §2.7).
3. **Reclaim** (op 3): only the stored sender, signing, and only once `now >= releaseAt + 7 days` while the vault is still unreleased. Everything goes back to the sender. It exists so funds cannot be stuck forever when release keeps failing (for example, a frozen recipient token account).
4. There is no fee and no upgrade logic in the program. The one on-chain role is a pause for new creates (ops 5 and 6, added 20 December 2026): the upgrade authority, read from the program data account, can pause and resume, and a guardian it names can pause. No instruction of a vault that exists reads the pause. One SOL vault takes at most 5 SOL (`Custom(3)`). The token program takes only the mints on its list, each with a ceiling for one vault (op 7, written by the upgrade authority alone; `Custom(100)` for a mint off the list, `Custom(3)` above the ceiling); no instruction of a vault that exists reads the list. **Note:** the upgrade authority is a deploy-time choice and lives outside this code (see §5 and §6).

---

## 0. Rebuild and checksums

Toolchain: Lean `leanprover/lean4:v4.36.0` (`program/lean-toolchain`). lean-svm is pinned in `program/lakefile.toml` to `bc9c7a14de2da65a05b34ea42e732fc3f94157cb` (https://github.com/aeyakovenko/lean-svm). The LiteSVM tests use the `litesvm` crate 0.18.2 (`program/tests/Cargo.lock`); the client tests use npm `litesvm` 1.6.2.

```sh
./scripts/build-program.sh     # lake build (checks all proofs) + lean-svm build of both .so + axiom report
./scripts/test-program.sh      # cargo: SOL tests, then token tests
./scripts/test-payout-diff.sh  # payoutStep: Lean definition vs both .so files, edge + random inputs (§4.5)
cd client && npm ci && npx tsc --noEmit && npm test
sha256sum program/build/*.so
```

Expected checksums. Current devnet build, with the declared program ids and the security.txt section (§0.2). `scripts/record-security-txt-build.py` writes the three blocks below from the built files; `--check` compares them:

<!-- current-devnet-build:begin -->
```
ad87da77d7a87a39059d921df63678a36fdd6ab3b25abb75491323c9652d4467  protected_transfer.so        (11,848 bytes)
dd2d5f05adfcf232e7583809d7457935593933a4133f7ea47b35561f303d3b23  protected_transfer_token.so  (20,744 bytes)
```
<!-- current-devnet-build:end -->

Both binaries rebuilt byte-identical across separate builds (`cmp`). `scripts/deploy-devnet.sh`, `scripts/test-payout-diff.sh` and `scripts/lean-verify-devnet.sh` accept only these two lines; the deploy script reads them from between the `current-devnet-build` markers above, so the older hashes below cannot be picked up by accident.

Both lines are the builds of 22 December 2026 (the pause for new creates, the ceiling of a SOL vault, the list of accepted mints). Devnet runs them since 2026-12-22 (slots 535831256 and 535831336). The builds devnet ran until then:

    b7a9b8e9bae50b3fbe27bc9205c8a0d19e8cb1b3e925dcb9d735bdd78ab62ec9  protected_transfer.so        (7,016 bytes; Lean Verify 4385bd7f…83ba)
    335c22951ca6fa1aaf32b976fda75c79321787e57b88bc0c14dd0dfa55c21f58  protected_transfer_token.so  (12,032 bytes; Lean Verify 4a35c352…1385)

That token build is the build of 15 December 2026 with the rent check at create (§2.7), 40 bytes larger than the build of 12 December 2026 with op 4. Devnet ran it from 2026-12-16 (slot 533687094; the same file was deployed again that day in slot 533833274) until 2026-12-22. The build of 12 December ran there from 2026-12-14 (slot 533103381) until then; the tests load it for an upgrade and rollback rehearsal (T11, docs/op4-threat-review.md):

    c30d809b62751596af0f6d14da1e62808504821e047de62c33e44007b3c1f57f  protected_transfer_token.so  (11,992 bytes; Lean Verify 1547ab0b…1b61)

The token build devnet ran from 2026-12-05 until 2026-12-14, which the tests load for the upgrade rehearsal (§4.3):

    eb5ad11f166eaf53edcd68101ebaa5497ffa2b626d1466ac798f6a4210705913  protected_transfer_token.so  (11,512 bytes; Lean Verify bf3daddb…061d)

Lean Verify hashes of the same two builds (SHA-256 of the program bytes up to the last non-zero byte; both files end in zero bytes, so these differ from the `sha256sum` lines above; see `docs/lean-verify.md`). `scripts/mainnet-deploy-check.py` and `scripts/lean-verify-devnet.sh` compare the program data on chain with these values. There is no mainnet line: the current build accepts only the devnet ids (§0.1), so a mainnet run needs a new build with its own ids, new hashes and a line here first.

<!-- program-hashes:begin -->
```
devnet 98nkVrG2a1agCdsSVQxGjJDZsn5kVrjU7paHbUrkpR5D lean_verify_sha256=3bd084fe004e8396ce5a1d6e9a6280716e36e473a7a74cb944c4ef2605d38b4b size=11848 (protected_transfer.so, SOL vault, with security.txt)
devnet 8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo lean_verify_sha256=24f803e9bae30ad95e10484d93dbe7b44531b9f37c99df50a869523b91f99746 size=20744 (protected_transfer_token.so, token vault, with security.txt)
```
<!-- program-hashes:end -->


security.txt values baked into both binaries (§0.2):

<!-- security-txt-values:begin -->
```
protected_transfer.so: Noventia protected transfer (SOL)
protected_transfer_token.so: Noventia protected transfer (token)
project_url: https://noventia.xyz
contacts: email:support@noventia.xyz
policy: https://github.com/noventiaproject-ops/protected-transfer/blob/main/SECURITY.md
preferred_languages: en
source_code: https://github.com/noventiaproject-ops/protected-transfer
```
<!-- security-txt-values:end -->

The build deployed on devnet on 2026-12-02 (deploy slots 528750633 and 528750702) is the same code without the security.txt section. It is the lean-svm output of this commit (`program/build/base/`), byte-identical, and no script accepts it for a deploy any more:

    6c5fe5dbf8b3b70de6b8f2cc93c0c1c609410b840b1312f2cf35b66b0f9e24b3  protected_transfer.so        (6,584 bytes; Lean Verify 7a7f975b…e8cd)
    156bbff8a3cc469e480b6e729c6046e37fbc457c4c84c8981ace1b60472f9cc3  protected_transfer_token.so  (11,080 bytes; Lean Verify 91f8ae17…f7d6)

Previous recorded binaries (main `1624d6c`, before the declared ids; no longer accepted by any script). They rebuild byte-identical from `1624d6c` with the same toolchain (checked 2026-12-01):

    221f92403938b5c2eafe730fd45d4f187e534aa7757d934748d1b83524807fe8  protected_transfer.so        (6,376 bytes)
    a20a19c393f7b561f5a820c11045b9801e9f5df9fd98051f2baa9778b0c58357  protected_transfer_token.so  (10,872 bytes)

Before that, the SOL binary changed with the on-chain minimum amount (§1.2; previous 6,344-byte build `d0589417…2ba9`). After a deploy, compare the deployed bytes as described in §6. OtterSec's verifier also runs for devnet (https://verify-devnet.osec.io): on 5 December 2026 it rebuilt both programs from commit `9df105a5a41e42f4a03bd09aeb908f6f08cd17ae` of this repository and its hashes equalled the on-chain ones of that day (`4385bd7f…83ba` for the SOL vault, `bf3daddb…061d` for the token vault of 5 December), so Solana Explorer showed "Program Source Verified" for both on devnet. The token vault was upgraded on 14 and 16 December 2026, and both programs on 22 December 2026. The deployed files are the two in the block above, and both on-chain verify records name commit `6b5f4af6b8543dcc12b9178528302c23f362a27b`, as read from devnet on 23 December 2026. The verifier has not confirmed these two builds (README "Check the bytes on chain"). That badge says the deployed program was built from this source. It is not an audit, and comparing the bytes yourself stays the direct check.

### 0.1 Declared program ids (devnet)

| Role | Address |
|---|---|
| deployer (fee payer, upgrade authority) | `6FswgyFaF2CisNk97caToQZeRyqzHj9qqufSkZL2yu3H` |
| SOL program (`protected_transfer.so`) | `98nkVrG2a1agCdsSVQxGjJDZsn5kVrjU7paHbUrkpR5D` |
| token program (`protected_transfer_token.so`) | `8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo` |

All three are public addresses (base58, 32 bytes each). Source of truth: `config/devnet-program-ids.json`.

- **lean-svm has no build-time program id.** At the pinned commit, `lake exe lean-svm build` takes only a module, a declaration, `-o` and two dump flags, and programs read their id from the loader input (`Input.parseIxOnly`). There is no `declare_id` equivalent.
- **So the id is checked in the program, like Anchor's `declare_id!`.** `program/ProtectedTransfer/DeclaredId.lean` holds each id as 4 little-endian `UInt64` words (the encoding lean-svm uses for `TOKEN_PROG_W0..W3`). Each entrypoint first calls `checkSolProgramId` / `checkTokenProgramId` on the runtime program id and fails with `IncorrectProgramId` if it differs, before any account is read. The words are compiled into the ELF (`lddw` immediates, checked in both `.so` files).
- **What did not change:** account layouts, PDA seeds, `payoutStep`, every handler, the error codes of every other path. When the check passes, the runtime id equals the declared id and every PDA is derived from that same id. No admin, fee or upgrade path was added. The proofs are about `payoutStep` only and are unchanged (axiom report unchanged).
- **Consequence:** the same `.so` loaded at any other address rejects every instruction. All LiteSVM tests (Rust and TS) now load each program at its declared id; new tests load it elsewhere and expect `IncorrectProgramId` (§4.1, §4.2, §4.3).
- `scripts/check-program-ids.py` checks that `config/devnet-program-ids.json`, `DeclaredId.lean` and the `LOCK_*` lines of `scripts/deploy-devnet.sh` hold the same three addresses. To move to other ids, all three must change, the `.so` files must be rebuilt, and §0 must be updated.

### 0.2 security.txt

Both programs carry a [security.txt](https://github.com/neodyme-labs/solana-security-txt) so explorers and `query-security-txt` show how to report a problem: `name`, `project_url`, `contacts` (`email:support@noventia.xyz`), `policy` (a link to the reporting policy), `preferred_languages` (`en`) and `source_code`.

- **How it is added.** lean-svm (pinned) has no linker script or data-section option for this, so `program/SecurityTxt.lean` (`lake exe security-txt`) runs after `lean-svm build`. It writes the standard blob (`=======BEGIN SECURITY.TXT V1=======\0`, `key\0value\0` pairs, `=======END SECURITY.TXT V1=======\0`) into a new **non-loaded** ELF section `.security.txt`, placed after the code, rewrites `.shstrtab` and the section header table, and sets `e_shoff`, `e_shnum`, `e_shstrndx`. Explorers and `query-security-txt` find it by scanning the program bytes for the markers (solana-security-txt `find_and_parse`; Solana Explorer `packages/parsers/src/security-txt`).
- **What does not change.** The program headers, `.text` (and `.rodata`, which these programs do not have) keep their offsets and bytes. The sBPF v3 loader (solana-sbpf 0.23 / 0.24 `load_with_strict_parser`) reads only the ELF header fields other than `e_shoff`/`e_shnum`/`e_shstrndx` and the program headers; section headers are not read unless debug labels are on. So the code the loader maps is byte-identical to the deployed build: `scripts/test-security-txt.sh` compares every loaded byte with the lean-svm output, and the LiteSVM test output (44 SOL + 54 token tests, compute units included) is identical for both builds. The tool refuses any input that is not laid out the way lean-svm writes it, or that already has the section.
- **Two implementations.** `scripts/security_txt.py add` is an independent Python version; the test checks that both write the same bytes. `scripts/security_txt.py check` parses the result the way solana-security-txt 1.1.3 does, and `scripts/security-txt-parse` runs that crate's parser itself.
- **Values** come from `program/security-txt.conf`; `NOVENTIA_PROJECT_URL`, `NOVENTIA_POLICY_URL`, `NOVENTIA_SOURCE_URL` override them for one build. They are baked into the binary: a different URL is a different binary and needs another upgrade. For Lean Verify, which rebuilds from the repository, the final values must be committed in the conf file (the `verify-*/build.sh` scripts ignore the environment). A value starting with `FOUNDER-BLANK` is a placeholder: `deploy-devnet.sh` refuses such a build, and so do the upgrade steps.
- **Final values (this commit).** `project_url` `https://noventia.xyz`, `policy` `https://github.com/noventiaproject-ops/protected-transfer/blob/main/SECURITY.md`, `source_code` `https://github.com/noventiaproject-ops/protected-transfer`. They are recorded in the block above and in `program/security-txt.conf`.
- **Rebuilt on 5 December 2026.** After the `policy` value was changed to the SECURITY.md link, both programs were rebuilt (Lean 4.36.0, `scripts/build-program.sh`) and the three blocks in §0 were recorded again with `scripts/record-security-txt-build.py`. The lean-svm output is unchanged (`6c5fe5db…`, `156bbff8…`); the security.txt test, the LiteSVM tests and the payout-diff test pass on this build, and the Lean Verify image (`scripts/lean-verify-devnet.sh build`) rebuilds the same bytes.
- **Size.** This build is 7,016 and 11,512 bytes (432 bytes larger than the build devnet ran until 2026-12-05, 6,584 and 11,080). The devnet upgrade of 2026-12-05 (slots 529815178 and 529815262) let the Agave 4.3.2 CLI extend the program data during `solana program deploy`; an explicit `solana program extend` by 432 bytes was refused by that CLI as below its minimum. Read after the upgrade: program data accounts of 7,061 and 11,557 bytes, which is the 45-byte header plus 7,016 and 11,512; `solana program dump` hashes to the two sha256 values in §0, and `scripts/lean-verify-devnet.sh check` printed the same hash built and on chain for both programs.

- **Token build of 12 December 2026 (op 4).** 11,992 bytes, 480 more than the token build on devnet; the lean-svm output alone is 11,560 bytes (`37e3179e…650e`). The SOL build is unchanged. Read on devnet on 12 December 2026 (read-only RPC): the token program data account is 11,557 bytes, the 45-byte header plus 11,512, so the upgrade needs 480 more bytes. The rent-exempt minimum the RPC returned is 30,088,875 lamports for 11,557 bytes and 31,324,875 for 12,037, a difference of 1,236,000 lamports. The upgrade was run on 14 December 2026 (slot 533103381).

`program/build/axioms.log` should list only `[propext, Classical.choice, Quot.sound]` for each theorem in `Axioms.lean`, the three about the recorded sender included (`reclaimDelay_eq`, `minAmount_ge_legacy_rent_exempt_zero`, `maxAmount_eq` and `mSize_eq` are proved by `decide` and show no axioms). That means no `sorry`, no `native_decide`, and no `bv_decide` native axioms.

---

## 1. SOL program (`Program.lean`)

Instruction data: byte 0 = op.

**Create** data (≥ 32 bytes):

| Bytes | Field |
|---|---|
| `[1..5]` | `nonce` u32 LE |
| `[5]` | `bump` |
| `[6..8]` | padding |
| `[8..16]` | `amount` |
| `[16..24]` | `delay` |
| `[24..32]` | `rent` |

**Vault data** (96 bytes):

| Bytes | Field |
|---|---|
| `0..8` | magic `"NOVPTV01"` |
| `8..40` | sender |
| `40..72` | recipient |
| `72..80` | amount (lamports) |
| `80..88` | releaseAt (unix s) |
| `88` | bump |
| `89..96` | padding |


### 1.1 Entrypoint (`entrypoint` L201–226) and account counts

- Requires `ix.len >= 1`. Any op other than 0 to 3, 5 and 6 (SOL) or 0 to 7 (token) fails with `invalidInstructionData`.
- `progId` is the executing program id that the loader appends after the instruction data (`Input.parseIxOnly`).
- **Declared id first:** `DeclaredId.checkSolProgramId progId` (`Program.lean` L204; token: `checkTokenProgramId`, `Token.lean` L313) fails with `IncorrectProgramId` unless `progId` is the declared devnet id (§0.1). It runs before the instruction-length and account-count checks.
- Too few accounts fails with `notEnoughAccountKeys` **before** any account is read, so no handler walks past the end of the account list:

| Program | Op | Accounts (order) | Minimum `n` | Where |
|---|---|---|---|---|
| SOL | 0 create | sender, vault, recipient, system program, pause account | 5 | `Program.lean` L208 |
| SOL | 1 cancel | sender, vault | 2 | L211 |
| SOL | 2 release | vault, recipient, sender | 3 | L214 |
| SOL | 3 reclaim | sender, vault | 2 | L217 |
| SOL | 5 set pause, 6 set guardian | signer, pause account, program data, system program | 4 | L220, L223 |
| Token | 0 create | sender, state, recipient, mint, senderToken, vaultToken, system, token, pause account, mint list | 10 | `Token.lean` L317 |
| Token | 1 cancel | sender, state, mint, vaultToken, senderToken, token | **6** (was 5, fixed) | L320 |
| Token | 2 release | state, mint, vaultToken, recipientToken, sender, token | 6 | L323 |
| Token | 3 reclaim | same as cancel | 6 | L326 |
| Token | 4 create by a delegate | authority, owner, state, recipient, mint, ownerToken, vaultToken, system, token, pause account, mint list | 11 | L329 |
| Token | 5 set pause, 6 set guardian | signer, pause account, program data, system program | 4 | L332, L335 |
| Token | 7 set mint ceiling | signer, mint list, program data, system program | 4 | L338 |

Each minimum equals the number of slots the handler reads. Ops 0 to 4 have a too-few-accounts test (§4).

**Duplicate slots.** Every slot every handler reads goes through `AccountView.requireNonDup` (directly, or inside `checkVault` / `checkState` / `checkTokenAccount`). It rejects a slot whose first byte is not the non-duplicate marker `0xFF`, which matters because a duplicate entry is an 8-byte stub and `keyPtr` on it would read the next entry's bytes. No instruction has a legitimate alias, so `resolveDup` is **not used anywhere** (stated in both file headers). Consequence: passing the same key twice in one instruction always fails with `InvalidAccountData`.

### 1.2 `create`: accounts `[sender, vault, recipient, system program, pause account]`

| Check | Where | Notes |
|---|---|---|
| ix data ≥ 32 bytes | `create` L122 | |
| sender, vault, recipient, **system program** are not duplicate slots | `requireNonDup` L126–129 | system slot added this round |
| sender **is signer** | L130 | |
| sender writable, vault writable | L131–132 | |
| recipient ≠ sender | L133 | in practice the duplicate check fires first (same key twice ⇒ dup slot) |
| system program key == `11111111111111111111111111111111` | `checkSystemProg` L134 | |
| `amount > 0`; `0 < delay ≤ 86 400` | L140, L142 | |
| `releaseAt = now + delay`, `total = amount + rent` with overflow checks | `checkedAdd64` L144–145 | |
| **PDA seeds and bump** | L148–150 | No PDA syscall in lean-svm. The vault is funded, then `Allocate` and `Assign` are invoked **signed** with seeds `[nonce u32 LE, sender key, bump]`. The runtime rejects the CPI unless `vault == create_program_address(seeds, progId)`. |
| no re-create over a live vault | runtime | `Allocate` fails on an account that already has data or a non-system owner |
| **Clock** | `readUnixTime` L86–90 | `sol_get_clock_sysvar` must return 0. `unix_timestamp` is read at byte offset 32 and treated as u64 (negative never happens on a real cluster). |
| **Rent** | | Not checked by the program. `rent` is just extra lamports the sender adds. The runtime rejects the transaction if the vault ends up below rent-exempt for 96 bytes. |
| **`amount >= minAmount`** (1,000,000 lamports, `abbrev minAmount` L53), else `Custom(1)` (`errAmountBelowMinimum` L55) | L141 | new this round; checked after `amount > 0` (L140). See §4.4 for why and its limits. |
| **`amount <= maxAmount`** (5,000,000,000 lamports), else `Custom(3)` (`errAmountAboveMaximum`) | L159, today's source | build of 22 December 2026 |
| pause account: a slot of its own, the fixed address of this program, and no pause set, else `Custom(2)` | `Pause.requireNotPaused`, called at L144, today's source | an account that was not made yet reads as not paused |
| sender ≠ program id | L150, today's source | no vault can share the seeds of the pause account |

### 1.3 `cancel` (op 1) and `reclaim` (op 3): accounts `[sender, vault]`

One handler, `cancel (sender) (progId) (op)` L161–169; the entrypoint passes `opCancel` or `opReclaim`.

| Check | Where |
|---|---|
| sender not a duplicate slot; sender writable | L163, L165 |
| vault: not dup, writable, **owner == progId**, data len == 96, magic == `NOVPTV01` | `checkVault` L99–104 (called L164) |
| `senderOk = (sender key == stored sender) && sender.is_signer` | L166–169 |
| decision from `payoutStep op` (L66–82, proven, §3). Both ops need `amount ≤ vault lamports` and `senderOk`. Cancel: `now < releaseAt`. Reclaim: `reclaimAt = releaseAt + reclaimDelay` via `checkedAdd64` (overflow ⇒ error), then `now >= reclaimAt`. Both return `(0, all lamports)` | L68–72, L76–80 |
| `reclaimDelay : UInt64 := 7 * 86400` (named constant, = 604 800 s, `reclaimDelay_eq`) | L47 |
| settle: magic := 0, vault lamports := 0, then credit recipient-slot and sender-slot, which are **both the sender account** here; credits use checked adds | `settle` L107–117, `credit` L93–96 |

### 1.4 `release`: accounts `[vault, recipient, sender]`

| Check | Where |
|---|---|
| vault checks as above | `checkVault` (L174) |
| recipient and sender not dup, both writable | L175–178 |
| recipient key == stored recipient; sender key == stored sender | L179–180 |
| no signer required (anyone can release), no upper time limit (still works during the 7-day window and after it, until someone reclaims) | — |
| `payoutStep opRelease`: needs `amount ≤ vault lamports` and `now ≥ releaseAt`; returns `(amount, lamports − amount)` | L73–75, proven, §3 |
| settle: `amount` to recipient, the rest (rent and anything donated) to sender, vault zeroed, magic wiped | `settle` (L181) |

Lamport accounting: the vault is debited to 0 directly, which is allowed because the program owns it. Recipient and sender are only credited, which any program may do. The vault keeps 0 lamports and is garbage-collected at the end of the transaction. Its wiped magic means `checkVault` fails if it is used again within the same transaction, and also makes release-after-reclaim and reclaim-after-release fail (tested).

---

## 2. Token program (`Token.lean`), classic SPL Token only

**Create** data: same 32-byte layout as SOL. Here `rent` funds the **state** account (168 bytes).

**State data** (168 bytes):

| Bytes | Field |
|---|---|
| `0..8` | magic `"NOPTKT01"` |
| `8..40` | sender |
| `40..72` | recipient |
| `72..104` | mint |
| `104..136` | vault token account |
| `136..144` | amount |
| `144..152` | releaseAt |
| `152` | bump |
| `153` | decimals |
| `154..156` | padding |
| `156..160` | nonce u32 |
| `160..168` | padding |

The SPL token-account fields read are:

| Offset | Field |
|---|---|
| 0 | mint |
| 32 | owner |
| 64 | amount |
| 72 | delegate tag |
| 108 | state (1 = initialized; 2 = frozen is rejected) |
| 109 | is_native tag |
| 129 | close_authority tag |

The mint is checked as length 82, and decimals are read at offset 44.

### 2.1 `checkTokenAccount(ta, mint, ownerKey, tokProg)` (L80–89)

`ta` must:
- not be a duplicate slot,
- be writable,
- be **owned by `tokProg`** (account owner),
- have data length 165,
- have `mint` field == mint key and `owner` field == `ownerKey`,
- have state == 1 (initialized, not frozen).

### 2.2 `checkState` (L91–96)

The state account must not be a dup slot, must be writable, and must have **owner == progId**, length 168 and magic `NOPTKT01`.

### 2.3 `create`: `[sender, state, recipient, mint, senderToken, vaultToken, system, token, pause account, mint list]`

Since the op 4 change the body of create is `createCore authority owner st` (L107–167). Op 0 (`create`, L170–172) passes the sender as both `authority` and `owner`, so every check below reads the sender exactly as before; op 4 is in §2.8.

| Check | Where |
|---|---|
| ix ≥ 32 bytes; at least 10 accounts | L118, L317, today's source |
| **all ten slots** not dup: these eight (sender, state, recipient, mint, senderToken, vaultToken, system, token) | L116–124 |
| and the pause account and the mint list, each inside its own check (the two rows at the end) | `Pause.lean`, `Mints.lean` |
| sender **signer** + writable; state writable | L125–127 |
| **recipient ≠ sender** (new; SOL already had it). The duplicate check fires first in practice. | L128 |
| system program pinned | L129 |
| **token program pinned to `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA` only** (`checkTokenProg`, not `checkTokenOr2022Prog`) | L130 |
| mint owned by token program, length 82; decimals read from mint | L131–133 |
| senderToken: `checkTokenAccount` with owner = sender | L135 |
| vaultToken: `checkTokenAccount` with owner = **state PDA**; amount == 0; no delegate; no close authority; **not native** (no wrapped SOL) | L136–141 |
| `amount > 0`; `0 < delay ≤ 86 400`; `releaseAt` overflow-checked | L147–150 |
| PDA: fund state with `rent`; the state address must then hold lamports, else `AccountNotRentExempt` (§2.7); then `Allocate` + `Assign` **signed** with `[nonce, sender, bump]` | L151–154 |
| `TransferChecked(senderToken → vaultToken, amount, decimals)`, signed by the sender (unsigned CPI; sender's signature is forwarded) | L156 |
| state written: sender, recipient, mint, vault key, amount, releaseAt, bump, decimals, nonce | L157–166 |
| pause account: the fixed address of this program, and no pause set, else `Custom(2)` | `Pause.requireNotPaused`, called at L137, today's source |
| owner ≠ program id | L139, today's source |
| mint list: the fixed address of this program, the mint on the list, else `Custom(100)`, and the amount at most its ceiling, else `Custom(3)` | `Mints.requireListed`, called at L165, today's source |

### 2.4 `cancel` (op 1) and `reclaim` (op 3): `[sender, state, mint, vaultToken, senderToken, token]`

One handler, `cancel (sender) (progId) (op)` L254–272.

| Check | Where |
|---|---|
| sender, mint, vaultToken, senderToken, token program not dup | L260–264 |
| `checkState`; sender writable | L265–266 |
| senderToken: `checkTokenAccount` with owner = **stored sender** (the refund can only land in the sender's own account) | L269 |
| `senderOk = key == stored sender && is_signer` | L270–272 |
| settle: token program pinned again; mint == stored mint; vaultToken key == stored vault; sender account == stored sender | `settle` L232–236 |
| `payoutStep op` on the **vault token balance** (cancel: before the timer; reclaim: from `releaseAt + 7 days`, checked add) | L241 |
| pay `s` = whole balance to senderToken (`TransferChecked`, PDA-signed with stored seeds and stored decimals) | `payTokens` L183–189 |
| **CloseAccount** (SPL opcode 9) on vaultToken, destination = sender wallet, authority = state PDA (signed) | `closeVaultToken` L194–225 |
| state magic := 0, state lamports moved to the sender (checked add) | L247–251 |

### 2.5 `release`: `[state, mint, vaultToken, recipientToken, sender, token]`

| Check | Where |
|---|---|
| `checkState` | L280 |
| mint, vaultToken, recipientToken, sender, token program not dup; sender writable | L281–286 |
| recipientToken: `checkTokenAccount` with owner = **stored recipient**, state == 1 (a **frozen** recipient account is rejected here, before SPL) | L289 |
| settle as in cancel, with `op = release`, `senderOk = false` | L291 |
| pay `amount` and then `balance − amount` both to recipientToken; then CloseAccount (rent → sender); state lamports → sender | `settle` L242–251 |

### 2.6 Reclaim and frozen accounts

- If the issuer freezes the **recipient's** token account, release fails (our state == 1 check) and cancel is closed after the timer. Reclaim is the way out: from `releaseAt + 7 days` the sender gets the tokens back and both accounts are closed. This is tested with the real SPL `FreezeAccount` (§4.2).
- If the issuer freezes the **vault** token account itself, reclaim also fails (the outgoing `TransferChecked` / `CloseAccount` would be rejected by SPL), and only the mint's freeze authority can thaw it. Tested for a vault made by a delegate (§5 item 7).

### 2.7 Token amounts and rent

- `payoutStep` sees the vault token balance as "lamports". `payout_drains_vault` proves the two payouts sum to exactly that balance, so CloseAccount's "balance must be zero" precondition holds.
- Tokens someone pushes into the vault on top of `amount` follow the balance: to the sender on cancel, to the recipient on release. This is tested, and it means a donation cannot block the close.
- Rent of the vault token account goes to the **sender** through CloseAccount. Rent of the state account goes to the sender through a direct lamport move. Both are tested with exact lamport equality.
- **The rent argument at create (build of 15 December 2026).** After the `rent` lamports arrive, create requires the state address to hold more than 0 lamports, else `AccountNotRentExempt`. (`Token.lean` L152, in `createCore`, so op 0 and op 4 alike.) Why: the runtime drops an address left at 0 lamports when the transaction ends, while the tokens have already moved to the vault token account. That account belongs to the state address, and cancel, release and reclaim all read the state first, so the tokens would have no way out. The two earlier token builds accepted such a create (docs/op4-threat-review.md, finding of 14 December 2026).
- **What the program checks and what the runtime checks.** The program does not read the cluster's rent-exempt minimum: lean-svm at the pinned commit has no call for the Rent sysvar, and the minimum differs between clusters and changes over time (762,200 lamports for 168 bytes on devnet and on mainnet-beta on 15 December 2026, public RPC), so a number written into the program would go stale. The rule is held in two parts. The program refuses a balance of 0. The runtime refuses a transaction that leaves a new account with a balance from 1 lamport up to the minimum less one. Together a create passes when the state address ends with at least the rent-exempt minimum for 168 bytes. Lamports that were at the state address before the create count, and they go to the sender at close. Tests: `token_create_rent_zero_rejected` (§4.2), T5, T9 and T10 in `client/test/token-delegated-threats.test.ts`.
- **Proofs.** The check adds no theorem and changes none. `Axioms.lean` had 16 statements in that build, with the same axiom lists as for the build of 12 December 2026 (today it has 32, §3); `recordSender` is still the last step of create, and the SOL program file is byte-identical.

---

---

### 2.8 `createDelegated` (op 4): `[authority, owner, state, recipient, mint, ownerToken, vaultToken, system, token, pause account, mint list]`

For a payment made by an agent from a token account the owner has delegated to it with SPL `Approve`. Same 32-byte data as op 0. `createDelegated` (L176–179) reads `authority`, then `owner`, then calls the same `createCore` as op 0 with the two roles apart.

| Check | Where |
|---|---|
| at least 11 accounts | L329, today's source |
| authority and owner both not dup, then the other slots of op 0 | L116–124 |
| pause account and mint list: as op 0 | L137 and L165, today's source |
| **authority signs** and is writable. The owner does **not** sign | L125–126 |
| recipient ≠ **owner** | L128 |
| ownerToken: `checkTokenAccount` with owner = **owner** (the key of the second account), whoever signs | L135 |
| vaultToken, amount, delay: as op 0 | L136–150 |
| state rent is paid by the **authority** (system `Transfer`); the same check of the state address as op 0 (§2.7); PDA seeds are `[nonce, owner, bump]` | L151–154 |
| `TransferChecked(ownerToken → vaultToken)` with the authority as the signing account. The program does not read the delegate field: **the SPL Token program** accepts the transfer only if the authority is the account's owner or its delegate with enough delegated amount left, and lowers the delegated amount | L156 |
| state written as op 0; the sender field is written last, from the **owner** key (`recordSender`) | L157–167 |

Consequences, all from the stored sender being the owner:

- Cancel and reclaim need the owner's signature. The delegate's key is not stored anywhere in the state, so the delegate cannot cancel, reclaim or redirect a vault it created.
- A refund goes to a token account held by the owner (any such account of the mint, chosen by the owner at cancel time). The state rent the delegate paid and the vault token account's rent go to the owner's wallet when the vault closes.
- The owner ends the delegation with one SPL `Revoke`. After it, op 4 fails inside the token program and leaves nothing behind. Vaults already created stay as they are and settle by the same rules.
- What the delegate **can** do while the delegation holds: create vaults up to the delegated amount, to recipients of its choice. The delegated amount is the limit the chain enforces. The owner can cancel each vault before `releaseAt`.
- If the authority is the owner itself, op 4 behaves as op 0 with one more account, as long as the two accounts are different keys (the same key twice is a duplicate slot and is rejected).

Ops 1 to 3, the 168-byte state layout and the PDA seeds of existing vaults are unchanged: a vault created by the earlier token build is closed by this build (upgrade rehearsal, §4.3), and a vault created by this build, by op 0 or by op 4, is closed by the earlier build (rollback rehearsal, §4.3).

---

## 3. What the proofs cover, exactly

All theorems are in `Verify.lean`. Those in the first table are about **one function, `payoutStep`** (`Program.lean` L66–82), the pure decision both programs call before moving anything. They are stated over lean-svm's `SolanaM` semantics (`SvmState`). `program/Axioms.lean` prints the axioms of each; all use only the standard three, and the four proved by `decide` (`reclaimDelay_eq`, `minAmount_ge_legacy_rent_exempt_zero`, `maxAmount_eq`, `mSize_eq`) show none. Below, "succeeds" means `payoutStep op ok now rel amt bal s = .ok (toRecipient, toSender) s'`, and `ok` is the `senderOk` flag.

| Theorem | Statement |
|---|---|
| `payoutStep_ok` | success ⇒ `amt ≤ bal`, state unchanged, and exactly one of: cancel with `ok`, `now < rel`, `(0, bal)`; release with `rel ≤ now`, `(amt, bal − amt)`; reclaim with `ok`, `rel ≤ rel + reclaimDelay` (no wrap), `rel + reclaimDelay ≤ now`, `(0, bal)` |
| `cancel_requires_sender` | op = cancel ⇒ `ok = true` and `now < rel` |
| `cancel_pays_only_sender` | op = cancel ⇒ `toRecipient = 0` and `toSender = bal` |
| `cancel_non_sender_rejected` | op = cancel with `ok = false` never succeeds |
| `release_after_timer` | op = release ⇒ `rel ≤ now` and `toRecipient = amt` |
| `reclaimDelay_eq` | `reclaimDelay = 604800` (7 × 86 400) |
| `minAmount_ge_legacy_rent_exempt_zero` | `890880 ≤ minAmount` and `128 * 6960 = 890880`: the on-chain minimum is at least the legacy 0-byte rent-exempt minimum. A fact about two constants only; it says nothing about the current rent rate or about `create` (that `create` checks `minAmount` is code + tests). |
| `reclaim_requires_sender_and_delay` | op = reclaim ⇒ `ok = true` and `rel.toNat + 604800 ≤ now.toNat` (over ℕ, so a wrapped sum cannot satisfy it) |
| `reclaim_pays_only_sender` | op = reclaim ⇒ `toRecipient = 0` and `toSender = bal` |
| `reclaim_before_delay_rejected` | `now.toNat < rel.toNat + 604800` ⇒ reclaim never succeeds |
| `reclaim_non_sender_rejected` | op = reclaim with `ok = false` never succeeds |
| `payout_conserves` | `toRecipient + toSender = bal` (as naturals, so no overflow) and the state is unchanged |
| `payout_drains_vault` | `toRecipient ≤ bal`, `toSender ≤ bal − toRecipient`, and `bal − toRecipient − toSender = 0` (vault empty, so CloseAccount can succeed) |
| `only_cancel_release_or_reclaim` | success ⇒ op is cancel, release or reclaim (renamed from `only_cancel_or_release`) |

Three more theorems are about the last step of create, `recordSender` (`Token.lean` L101–102), in lean-svm's memory model:

| Theorem | Statement |
|---|---|
| `pubkeyCopy_words` | if `pubkeyCopy dst src` succeeds, each of the four 64-bit words at `dst` then holds what the word at `src` held before, and the words at `src` are unchanged. Hypotheses: the two 32-byte ranges do not overlap and neither wraps past 2^64 |
| `recordSender_records_owner` | the same for `recordSender d ownerKey`: the sender field of the state data at `d` then holds the 32 bytes of the owner key |
| `recorded_sender_is_owner` | after `recordSender`, `pubkeyEq (d + offSender) ownerKey` returns `true`. This is the comparison cancel and reclaim use to recognise the sender (`Token.lean` L270) |

Their limits: they cover that one step and say nothing about the rest of create (which account is passed as the owner, the checks before it, the CPIs). That `createCore` calls `recordSender` last with the owner's key is code (L166), checked by tests. The non-overlap and no-wrap hypotheses are assumptions about where the loader places the state data and the account key; they hold for the loader's input layout and are not proven here.

Seven theorems are about the pause and the SOL ceiling, and nine about the mint list (build of 22 December 2026). They state the pure rules in `Pause.lean` and `Mints.lean`, which the handlers call:

| Theorem | Statement |
|---|---|
| `create_allowed_when_never_made` | `createAllowed false p = true`: while the pause account was not made yet, a create may go on |
| `create_allowed_iff_flag_zero` | `createAllowed true p = true` exactly when `p = 0` |
| `resume_needs_upgrade_authority` | writing flag 0 is allowed ⇒ the signer is the upgrade authority |
| `guardian_only_pauses` | a write by a guardian is allowed ⇒ the flag is 1 |
| `stranger_cannot_set_pause` | a signer in neither role may write no flag |
| `set_pause_flag_is_bit` | a write is allowed ⇒ the flag is 0 or 1 |
| `maxAmount_eq` | `maxAmount = 5000000000` and `minAmount ≤ maxAmount`. A fact about two constants |
| `unlisted_mint_rejected` | a scan that found no entry ⇒ the mint is not listed |
| `list_never_made_lists_nothing` | while the list account was not made yet, no mint is listed |
| `mint_listed_iff_entry_found` | with the list made, a mint is listed exactly when `slot < mSlots` |
| `within_cap_iff` | `withinCap cap amount = true` exactly when `amount ≤ cap` |
| `zero_cap_accepts_nothing` | `withinCap 0 amount = true` ⇒ `amount = 0` |
| `update_goes_to_own_entry` | a write for a mint that has an entry goes to that entry |
| `set_cap_writes_inside_list` | a write is allowed ⇒ its entry is one of the 8 |
| `removal_needs_own_entry` | a removal is allowed ⇒ the scan found the mint's own entry |
| `mSize_eq` | the size of the list account is its header plus 8 entries |

Their limits: they are about these rules alone. That the handlers read the right accounts, scan the list correctly and pass the results to these rules is code, checked by tests.

Helper lemmas (`bind_ok`, `require_ok`, `pure_ok`, `fail_not_ok`, `checkedAdd64_ok`, and private byte-level lemmas for `readU64` / `writeU64`) are used by the above.

**Scope, exactly:** the `payoutStep` theorems say what the decision function returns for given inputs. "A non-sender cannot cancel/reclaim" is proven as "`ok = false` ⇒ failure"; that `ok` really means "key matches stored sender and signed" is code (`Program.lean` L166–169, `Token.lean` L270–272) checked by tests, not proof. Nothing here covers the handlers, account wiring, the Clock read, or any CPI (§5).

---

## 4. Tests and what each covers

All tests are local LiteSVM runs with **signature verification off**. They use random or fixed test addresses and never create a keypair. Because signatures are off, a "signer" in these tests is only the `is_signer` flag. The tests show that the **program** checks the flag. They cannot show anything about real signatures; that is the runtime's job.

### 4.1 SOL: `program/tests/src/main.rs` (70/70 pass)

| Test | Covers |
|---|---|
| `create` | happy path; vault owner = program, lamports = amount + rent, stored sender |
| `cancel_by_sender_before_timer` | sender gets amount + rent back (minus fee); vault 0 |
| `cancel_twice_rejected` | wiped / closed vault cannot be reused |
| `cancel_by_other_signer_rejected` | signer ≠ stored sender |
| `cancel_with_sender_not_signing_rejected` | right key, `is_signer = false` |
| `release_before_timer_rejected` | timer check on release |
| `cancel_after_timer_rejected` | **user decision**: cancel at `now == releaseAt` fails |
| `release_to_wrong_recipient_rejected` | recipient key must equal stored |
| `release_with_wrong_sender_rejected` | sender key must equal stored (rent cannot be redirected) |
| `release_by_anyone_after_timer` | third-party fee payer; recipient +amount, sender +rent, vault 0 |
| `release_twice_rejected` | no double pay |
| `create_wrong_bump_rejected` | right address, wrong bump ⇒ signed CPI fails |
| `create_non_pda_vault_rejected` | arbitrary vault address ⇒ signed CPI fails |
| `create_over_live_vault_rejected` | Allocate on an existing vault fails |
| `create_to_self_rejected` | recipient == sender |
| `create_zero_delay_rejected` | delay bounds (lower) |
| `uninitialized_program_account_rejected` | program-owned 96-byte account without magic cannot be released |
| `cancel_uninitialized_rejected` | same, for cancel |
| `create_too_few_accounts_rejected` | 3 accounts ⇒ `NotEnoughAccountKeys` |
| `create_duplicate_system_slot_rejected` | system slot as a duplicate ⇒ `InvalidAccountData` |
| `cancel_too_few_accounts_rejected` / `release_too_few_accounts_rejected` | 1 / 2 accounts ⇒ `NotEnoughAccountKeys` |
| `cancel_duplicate_slot_rejected` / `release_duplicate_slot_rejected` | duplicate slot ⇒ `InvalidAccountData` |
| `release_after_failed_attempts_still_works` | the rejected attempts above changed nothing |
| `reclaim_before_timer_rejected` | reclaim before `releaseAt` |
| `reclaim_one_second_before_7_days_rejected` | at `releaseAt + 7 days − 1 s` ⇒ `InvalidArgument` |
| `release_by_anyone_during_7_day_window` | release still permissionless inside the window |
| `reclaim_too_few_accounts_rejected` | 1 account ⇒ `NotEnoughAccountKeys` |
| `reclaim_by_non_sender_rejected` | stranger signs |
| `reclaim_without_sender_signature_rejected` | right key, no signer flag ⇒ `MissingRequiredSignature` |
| `reclaim_by_sender_after_7_days` | sender gets amount + rent (exact, minus fee); vault 0 |
| `release_after_reclaim_rejected` / `reclaim_twice_rejected` | no reuse after reclaim |
| `min_amount_covers_litesvm_rent_exempt_zero` | LiteSVM's 0-byte rent-exempt minimum (650,240) ≤ `MIN_AMOUNT` (1,000,000, mirrors `minAmount`) |
| `create_below_min_amount_rejected` | `MIN_AMOUNT − 1` ⇒ `Custom(1)`; vault not funded |
| `create_1000_lamports_rejected_on_chain` | 1,000 lamports ⇒ `Custom(1)` |
| `create_zero_amount_still_rejected` | 0 ⇒ `InvalidArgument` (the `amount > 0` check is kept) |
| `create_exactly_min_amount_accepted` | exactly 1,000,000 accepted |
| `release_min_amount_to_brand_new_recipient` | release of exactly the minimum to a never-funded recipient succeeds; recipient ends with 1,000,000 |
| `program_loaded_at_declared_id` | every other test runs the program at `98nkVrG2a1agCdsSVQxGjJDZsn5kVrjU7paHbUrkpR5D` (read from `config/devnet-program-ids.json`) |
| `create_at_other_program_id_rejected` / `cancel_at_other_program_id_rejected` / `release_at_other_program_id_rejected` | same `.so` at a random address ⇒ `IncorrectProgramId`; nothing moved |
| `create_above_ceiling_rejected` / `create_at_ceiling` | 5 SOL and 1 lamport ⇒ `Custom(3)`; exactly 5 SOL accepted |
| `create_with_other_pause_account_rejected` / `create_without_pause_account_rejected` | another account in the pause slot is refused; 4 accounts ⇒ `NotEnoughAccountKeys` |
| `pause_account_not_made_reads_as_not_paused` | creates work before the pause account exists |
| `pause_by_stranger_rejected` / `pause_with_other_program_data_rejected` / `pause_of_other_account_rejected` | a stranger, with the real program data, with an account of its own making in that slot, and with another account in the pause slot |
| `pause_flag_two_rejected` | a flag other than 0 and 1, sent by the upgrade authority |
| `pause_by_upgrade_authority` / `create_while_paused_rejected` | the pause account is made on this use; a create then ⇒ `Custom(2)` |
| `cancel_while_paused` / `release_while_paused` / `reclaim_while_paused` | the three exits of a vault made before the pause, with exact lamports |
| `resume_by_stranger_rejected` / `resume_by_upgrade_authority` / `create_after_resume` | the resume, and a create after it |
| `guardian_named_by_stranger_rejected` / `pause_by_key_not_yet_guardian_rejected` / `guardian_named_by_upgrade_authority` | naming a guardian |
| `pause_by_guardian` / `resume_by_guardian_rejected` / `cancel_while_paused_by_guardian` | a guardian can pause and cannot resume; a cancel still works |
| `guardian_removed` / `pause_by_removed_guardian_rejected` | an all-zero key removes the guardian |
| `pause_with_no_upgrade_authority_rejected` | a program with no upgrade authority: the former authority cannot pause |

### 4.2 Token: `program/tests/src/bin/token.rs` (84/84 pass, against the real SPL Token program bundled in LiteSVM)

The test mint now has a freeze authority (a fixed test address, no key) so the real SPL `FreezeAccount` (opcode 10) can be used.

| Test | Covers |
|---|---|
| `token_create` | happy path; tokens moved into the vault |
| `token_cancel_by_other_rejected` | stranger cancels, refund to the stranger's account |
| `token_cancel_refund_to_third_party_token_account_rejected` | sender signs but refund account is owned by someone else |
| `token_cancel_wrong_mint_rejected` | mint ≠ stored mint |
| `token_cancel_by_other_signer_rejected_not_stored_sender` | stranger signs with the sender's real token account ⇒ `InvalidArgument` (stored-sender check) |
| `token_cancel_without_sender_signature_rejected` | sender key without `is_signer` ⇒ `MissingRequiredSignature` |
| `token_close_by_non_authority_rejected_owner_mismatch` | direct SPL `CloseAccount` on an empty PDA-owned token account by a stranger ⇒ `Custom(4)` OwnerMismatch |
| `token_close_by_sender_directly_rejected_owner_mismatch` | same, by the sender: only the PDA can close |
| `token_close_live_vault_rejected` | direct close of the funded vault ⇒ `Custom(11)` NonNativeHasBalance |
| `token_cancel_by_sender_closes_vault_rent_to_sender` | tokens back; vault token account **closed**; state closed; sender lamports = before + vault-TA rent + state rent − fee (exact) |
| `token_cancel_twice_rejected` | no reuse |
| `token_release_before_timer_rejected_vault_stays_open` | early release fails; vault keeps the tokens; state still alive |
| `token_cancel_after_timer_rejected` | **user decision** on the token flow |
| `token_release_to_non_recipient_account_rejected` | payout account must be owned by the stored recipient |
| `token_release_wrong_mint_rejected` | other mint, even with a recipient-owned account of that mint |
| `token_release_with_substituted_vault_account_rejected` | another PDA-owned token account ≠ stored vault |
| `token_release_with_third_party_vault_account_rejected` | someone else's token account as "vault"; its balance untouched |
| `token_release_with_token2022_program_rejected` | Token-2022 program id passed |
| `token_release_by_anyone_after_timer_closes_vault_rent_to_sender` | recipient +amount; vault-TA and state closed; sender + both rents (exact) |
| `token_release_twice_rejected` | no double pay |
| `token_create_vault_not_owned_by_pda_rejected` | vault token account owner ≠ state PDA |
| `token_create_mint_mismatch_rejected_before_transfer_checked` | wrong mint account at create; the program rejects before the CPI; sender balance unchanged |
| `token_create_rent_zero_rejected` | a `rent` argument of 0 with nothing at the state address: `AccountNotRentExempt`; no token moved, no state account (§2.7) |
| `token_create_with_token2022_program_rejected` | `IncorrectProgramId` |
| `token_create_with_token2022_sender_account_rejected` | sender token account owned by Token-2022 |
| `token_create_with_token2022_vault_account_rejected` | vault token account owned by Token-2022 |
| `token_create_zero_delay_rejected` | delay bounds |
| `token_release_with_donated_extra_tokens_still_closes` | donation cannot block release or close |
| `control_real_spl_token_rejects_transfer_checked_mint_mismatch` | **control**: the real SPL Token rejects `TransferChecked` with a mismatched mint (`Custom(3)`), which lean-svm-jit's built-in does not |
| `token_create_too_few_accounts_rejected` | 7 accounts ⇒ `NotEnoughAccountKeys` |
| `token_create_duplicate_system_slot_rejected` / `token_create_duplicate_token_program_slot_rejected` | duplicate slots at create |
| `token_create_recipient_equals_sender_rejected` | recipient == sender (caught as a duplicate slot) |
| `token_cancel_five_accounts_rejected` | the n ≥ 6 fix |
| `token_cancel_duplicate_token_program_slot_rejected` / `token_cancel_duplicate_mint_slot_rejected` | duplicate slots at cancel |
| `token_release_too_few_accounts_rejected` | 5 accounts |
| `token_release_duplicate_vault_slot_rejected` / `token_release_duplicate_token_program_slot_rejected` | duplicate slots at release |
| `token_release_after_failed_attempts_still_works` | nothing changed by the rejected attempts |
| `token_freeze_recipient_account_with_real_spl_token` | real SPL `FreezeAccount` by the mint's freeze authority succeeds |
| `token_release_to_frozen_recipient_fails` | release to the frozen account ⇒ `InvalidAccountData` (our state == 1 check) |
| `token_cancel_after_timer_still_rejected` | cancel stays closed after the timer |
| `token_reclaim_before_7_days_rejected` | reclaim before `releaseAt + 7 days` |
| `token_reclaim_too_few_accounts_rejected` | 5 accounts |
| `token_reclaim_by_non_sender_rejected` / `token_reclaim_by_non_sender_to_sender_account_rejected` | stranger, with own or with the sender's token account |
| `token_reclaim_without_sender_signature_rejected` | `MissingRequiredSignature` |
| `token_reclaim_by_sender_after_7_days_closes_vault` | tokens back, vault token account and state closed, sender lamports exact |
| `token_reclaim_twice_rejected` | no reuse |
| `token_release_by_anyone_during_7_day_window` | release still works inside the window |
| `token_reclaim_after_release_rejected` | no reclaim after release |
| `token_program_loaded_at_declared_id` | every other test runs the program at `8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo` |
| `token_create_at_other_program_id_rejected` / `token_cancel_at_other_program_id_rejected` | same `.so` at a random address ⇒ `IncorrectProgramId`; no tokens moved |
| `token_create_with_other_pause_account_rejected` | another account in the pause slot |
| `token_pause_by_stranger_rejected` / `token_pause_by_upgrade_authority` / `token_create_while_paused_rejected` | the pause; a create while paused ⇒ `Custom(2)` |
| `token_cancel_while_paused` / `token_release_while_paused` | exits of vaults made before the pause |
| `token_resume_by_stranger_rejected` / `token_resume_by_upgrade_authority` / `token_create_after_resume` | the resume, and a create after it |
| `token_create_with_list_not_made_rejected` / `token_create_with_mint_not_listed_rejected` | no list account, or the mint off the list ⇒ `Custom(100)` |
| `token_set_mint_cap_by_stranger_rejected` / `token_set_mint_cap_by_guardian_rejected` / `token_set_mint_cap_by_upgrade_authority` | the upgrade authority alone writes the list |
| `token_create_with_other_list_account_rejected` | another account in the list slot |
| `token_create_above_mint_cap_rejected` / `token_create_at_mint_cap` | one unit above the ceiling ⇒ `Custom(3)`; the ceiling itself accepted |
| `token_mint_cap_update_keeps_one_entry` / `token_create_above_lowered_cap_rejected` | a new ceiling replaces the old one in the same entry |
| `token_mint_removal_by_stranger_rejected` / `token_removal_of_unlisted_mint_rejected` / `token_set_cap_for_zero_mint_rejected` | refused writes of the list |
| `token_mint_removed` / `token_create_after_mint_removed_rejected` | after a removal a create ⇒ `Custom(100)` |
| `token_release_after_mint_removed` / `token_cancel_after_mint_removed` | a vault whose mint left the list pays out as before |
| `token_ninth_mint_rejected` / `token_update_in_full_list` / `token_mint_takes_freed_place` | the list holds 8 mints; a removal frees a place |

### 4.3 TS client: `client/test/sol-client.test.ts` (13 tests, real `protected_transfer.so` in LiteSVM via npm `litesvm`) and `client/test/token-client.test.ts` (10 tests)

Both files load the program at its declared devnet id (read from `config/devnet-program-ids.json`). One new test in each loads the same `.so` at a fixed test address and expects `IncorrectProgramId`.

- Create: client PDA accepted, state decoded. Wrong-nonce vault rejected.
- Cancel before the timer; cancel at the timer rejected; stranger cancel and cancel without the signer flag rejected.
- Release: early rejected, wrong recipient or sender rejected, third-party payer pays out, double release rejected.
- Client-side limits; plain address vs caller-supplied signer; `getVaultRent` / `fetchVault`.
- **Reclaim** (`getReclaimInstruction`, `canReclaim`): only the sender, only from `releaseAt + 7 days`; release by anyone still works inside the window.
- **Minimum amount, client side** (§4.4): the test reads `abbrev minAmount` from `Program.lean` and checks it equals `MIN_AMOUNT_LAMPORTS`; `MIN − 1` is rejected; an override of 0 cannot let 1,000 lamports through (the override only raises the floor); `getMinimumAmount` returns the larger of the program minimum and the live value.
- **Minimum amount, on chain:** hand-built creates (client check bypassed by patching the amount bytes) with 1,000 and `MIN − 1` lamports are rejected with `custom program error: 0x1`; exactly the minimum creates and releases to a brand-new address.

`client/test/token-client.test.ts` (10 tests, real `protected_transfer_token.so` with the SPL Token and ATA programs bundled in npm `litesvm`): create through `prepareTokenCreate` (PDA, bump, state layout and `fetchTokenVault` match `Token.lean`); cancel before the timer; release by a third party after the timer (early and second release rejected); cancel at the timer rejected, reclaim rejected before `releaseAt + 7 days` and for a non-sender, accepted after; wrong mint; Token-2022 (client and on chain ⇒ `IncorrectProgramId`); recipient == sender; too few accounts for all four instructions ⇒ `NotEnoughAccountKeys`.

`client/test/token-delegated.test.ts` (10 tests, the token build of 12 December 2026; the delegation is made with the real SPL `Approve` and ended with the real `Revoke`):

1. Create by a delegate: tokens leave the owner's payout account, the stored sender is the owner, the delegated amount shrinks by the amount.
2. Cancel: the owner cancels inside the window and gets the tokens and both rents; a cancel signed by the delegate is rejected.
3. Release after the timer by a third party: tokens to the recipient, rents to the owner.
4. Reclaim after `releaseAt + 7 days` by the owner; the delegate is rejected.
5. No delegation, an amount above the delegated amount, a used-up delegation, and after `Revoke`: create is rejected and leaves no state account.
6. Refusals: no signature, a token account held by somebody else, owner = recipient, the same account twice, too few accounts.
7. The payout account is a separate token account of the owner (a plain token account beside the associated one); the main account is untouched, and the owner chooses where a refund lands.
8. Op 0 next to op 4: a sender-signed create still works and both kinds of vault settle side by side.
9. **Upgrade rehearsal:** three vaults are created by the token build that runs on devnet (`eb5ad11f…5913`, the test checks the hash of the file it loads), the program at the same id is replaced with this build, and the three vaults are closed by cancel, release and reclaim. It needs a copy of the devnet build at `program/build/deployed/protected_transfer_token.so` (or `DEPLOYED_TOKEN_SO`); the file is not in git.
10. **Rollback rehearsal:** the other direction. This build creates three vaults by op 0 and three by op 4, then the program at the same id is replaced with the build that runs on devnet (`eb5ad11f…5913`). That build reads the six states unchanged and closes all six: cancel, release and reclaim, one vault of each kind per instruction. A vault made by op 4 stays the owner's under the earlier build: the delegate's cancel is refused, the refund goes to the owner's token account, and the rent of both accounts goes to the owner. What stops after a rollback is op 4 itself: the earlier build answers `InvalidInstructionData`, nothing moves and the delegated amount is untouched. Op 0 keeps working, also with a nonce that an op 4 vault used before, and the owner's `Revoke` is unaffected (it is an SPL Token instruction).

Run on 12 December 2026 with this build: 9/9. In LiteSVM, replacing a program is `addProgram` at the same address. That shows the new code reads old state; it is not a run of the upgradeable loader (§5 item 11).

`client/test/lookalike-complete.test.ts` (2 tests) covers the off-chain lookalike check, which has no part in the programs. Client total in the public CI run 51778301259: 81 tests, 78 passed, 0 failed, 3 skipped. The three are the rehearsals against earlier token builds, which need files that are outside git (client/README.md).

`examples/demo-agent/` (13 tests; the token program is loaded at its declared id) is an example payment agent built on the token client and the lookalike check. It is off-chain, sends nothing in tests (LiteSVM, mocked Noventia HTTP) and adds nothing to what the programs guarantee.

### 4.4 SOL minimum amount: on chain, mirrored in the client

- **On chain:** `create` rejects `amount < minAmount` = 1,000,000 lamports with `Custom(1)` (`Program.lean` L53, L55, L141). The token program's amount rules are unchanged (token units, not lamports).
- **Client:** `MIN_AMOUNT_LAMPORTS = 1_000_000n` in `client/src/sol/index.ts`, checked against `Program.lean` by a test. `getCreateInstruction` rejects anything below it; `minAmountLamports` can only raise the floor. `getMinimumAmount(rpc)` = `max(MIN_AMOUNT_LAMPORTS, getMinimumBalanceForRentExemption(0))`.
- **Why:** a release credits `amount` to the recipient. A brand-new (empty, 0-byte system) recipient must end up rent-exempt, otherwise the runtime rejects the release with `InsufficientFundsForRent`, and since cancel is closed after the timer the funds would wait for the 7-day reclaim.
- **Rent values (corrected).** 0-byte rent-exempt minimum: **650,240** lamports on mainnet-beta and **329,600** on devnet (public RPC, 2026-12-01). **LiteSVM** (Rust crate 0.18.2 and npm 1.6.2) also returns **650,240**. An earlier version of this file said LiteSVM uses 890,880; that was wrong. **890,880** is only the legacy rate (128 × 6,960 lamports/byte). Rent docs: https://solana.com/developers/docs/core/rent (the rate is being lowered in stages, SIMD-0437).
- **Gap closed:** the previous "client-only minimum" gap (a hand-built transaction could lock a tiny amount until the 7-day reclaim) is **closed**: a 1,000-lamport hand-built create is rejected on chain (§4.1, §4.3).
- **Remaining limits:** 1,000,000 covers the 0-byte rent-exempt minimum only while the rate stays ≤ 7,812 lamports/byte (1,000,000 / 128 = 7,812.5). Rates have only gone down so far, but a future increase above that would reopen the gap until the constant is raised and the program redeployed. It also only reasons about a **0-byte** recipient; a recipient account with data needs more rent, but a SOL recipient here is a wallet (system account, 0 bytes), so this is not relevant in practice. A recipient that already exists and is rent-exempt is fine at any amount ≥ the minimum.

### 4.5 Differential test of `payoutStep`: Lean definition vs the product `.so` files

Run: `./scripts/test-payout-diff.sh` (optional args `[seed] [random SOL cases] [random token cases]`, defaults `20261201 200000 100000`). Last run (2026-12-01, current devnet build, each program loaded at its declared id): **0 mismatches in 271,135 compared cases**, 6,240 edge cases kernel-checked. The script checks the two product `.so` hashes (§0) before and after and never rebuilds them.

**How each side is run.**

- **Lean:** `program/tests/lean/PayoutDiff.lean` (`lake env lean --run`) evaluates `ProtectedTransfer.payoutStep op senderOk now releaseAt amount vaultLamports` from `SvmState.empty`, in lean-svm's `SolanaM` semantics. It prints `(toRecipient, toSender)` or the raw error value (`LeanSVM.Err.*`). This runs the definition through Lean's own evaluator, not through lean-svm's compiler.
- **Binary:** the product ELFs (`protected_transfer.so` `6c5fe5db…24b3`, `protected_transfer_token.so` `156bbff8…9cc3`) run at their declared ids in LiteSVM 0.18.2 through `program/tests/src/bin/payout_diff.rs`, with signature verification off and test addresses only. The ELFs have no symbols and `payoutStep` is not an entrypoint, so **every case goes through the full instruction handler**. The harness writes a valid vault account (SOL) or state account plus token accounts (token) directly: owner, size, magic, stored keys, `amount`, `releaseAt`. It sets the vault balance to `vaultLamports` (SOL: lamports; token: the vault token account's amount) and `Clock.unix_timestamp` to `now` (same 64-bit pattern). Then it sends cancel (1), release (2) or reclaim (3) with every account check satisfied, so the first check that can fail is `payoutStep`'s. `senderOk = false` comes from the real handler inputs: the stored sender not signing, or (SOL only) another key signing. Token settle rejects a non-sender key before `payoutStep` (`settle` L200, §2.4), so the token side uses only "not signing".
- **Equal terms:** a program error is mapped back to the lean-svm value (builtin `ProgramError` index << 32, e.g. `InsufficientFunds` = `0x600000000`), so both sides compare the same 64-bit code. A success is compared on the money that moved. For SOL release, the recipient and sender lamport deltas are both compared. For SOL cancel / reclaim, both outputs go to the sender, so **only `toRecipient + toSender`** is observable. For the token program, the ordered list of non-zero inner SPL `TransferChecked` amounts must equal `[toRecipient if > 0, toSender if > 0]`; both go to one token account in every op. The harness also checks that the vault ends empty (SOL) or closed (token) and that the fee payer paid only the fee. The receiving accounts' starting balances are chosen from the Lean answer so that the credit cannot overflow and the account ends rent-exempt. `payoutStep` runs before any credit, so this cannot change what it decides.
- **Kernel check of the edges:** `program/tests/lean/PayoutDiffEdges.lean` is written by the harness. The script checks it is byte-identical to the run's output. It holds all 6,240 edge runs as `example : run … = … := by decide`, so the Lean kernel itself evaluates the definition. For an error, the right-hand side is the code the `.so` returned. For a success, it is the Lean pair that the harness matched against the `.so`'s money movement.

**Inputs.**

- **Edge set, run on each program (3,120 per program):** ops {0, 1, 2, 3, 4, 255} × `senderOk` {false, true} × 13 `(amount, vaultLamports)` pairs × 20 `(now, releaseAt)` pairs.
  - `(amount, vaultLamports)` pairs: (0,0) (0,1) (1,0) (1,1) (0,max) (max,max) (max−1,max) (max,max−1) (max,0) (1,max) (5,000,000, 5,000,000) (2,000,000, 3,000,000) (3,000,001, 3,000,000). Here max = 2^64−1.
  - `(now, releaseAt)` pairs: 0 and max in all four combinations; (0,1) and (1,0); with T = 1,800,000,000 and W = `reclaimDelay` = 604,800: `now` = T−1, T, T+1, and T+W−1, T+W, T+W+1 against `releaseAt` = T.
  - `releaseAt` near overflow: `releaseAt` = max−W, so `releaseAt + W` = max exactly, with `now` = max, max−1 and max−W. `releaseAt` = max−W+1, which overflows by 1, with `now` = max, 0 and max−W+1. Also `releaseAt` = max−W−1 with `now` = max, and `releaseAt` = 0 with `now` = W−1.
- **Random:** **200,000** SOL and **100,000** token cases, splitmix64 seed **20261201** (one stream: SOL cases first, then token).
  - op: 1, 2 and 3 at 30 % each; 0 at 5 %; 4–255 at 5 %. `senderOk` is a fair coin.
  - Each u64 is drawn from: uniform (40 %), 0–1,000 (15 %), max−1,000…max (15 %), a named edge value (15 %: 0, 1, 2, max, max−1, W±1, W, max−W, max−W±1, 2^63, 2^63−1, 2^32, 1,000,000, T), or a realistic unix time (15 %).
  - In 40 % of cases `now` is moved to within ±2 s of `releaseAt`, `releaseAt + W` or a point in between. In 40 %, `amount` is set to the balance, balance ± 1 (wrapping), half of it, or 0.

**Results (seed 20261201).**

| | compared, all match | of which `ok` | `InsufficientFunds` | `MissingRequiredSignature` | `InvalidArgument` | `ArithmeticOverflow` | not compared |
|---|---|---|---|---|---|---|---|
| SOL (3,120 edge + 200,000 random) | 179,571 | 37,356 | 67,367 | 37,281 | 34,137 | 3,430 | 23,549 |
| Token (3,120 edge + 100,000 random) | 91,564 | 19,026 | 34,585 | 18,974 | 17,220 | 1,759 | 11,556 |

- **Not compared, and why.** op 0 and op ≥ 4 never reach `payoutStep` in either `.so`: the entrypoint sends op 0 to `create`, which returned `NotEnoughAccountKeys` with the 2 or 6 accounts given, and rejects op ≥ 4 with `InvalidInstructionData` (in the token build of 12 December 2026, op 4 goes to `createDelegated`, which also stops at the account count; in the builds of 22 December 2026, ops 5 and 6, and op 7 in the token program, go to the pause and mint list handlers, and ops above them are rejected as before). Lean's `payoutStep` returns `InsufficientFunds` when `amount > vaultLamports`, else `InvalidInstructionData`, for these ops. Those Lean answers are recorded and kernel-checked (edge set) but are **not** a comparison with the binary. Also, a SOL account with 0 lamports does not exist, so a SOL `vaultLamports = 0` case cannot reach `payoutStep` (the `.so` returned `IllegalOwner` for all 2,107 such cases). `vaultLamports = 0` is covered through the token program, where a 0 token balance is a real state.
- **Release and `senderOk`:** the program always passes `false` for release. For all 90,907 release cases, the Lean side was also evaluated with the other `senderOk` value, and the result was identical.
- **The harness can see a difference.** As a negative control, three mutants of the Lean definition were run locally against the same `.so` (5,000 + 2,500 random cases plus the edges) and then reverted; nothing was committed.
  - `now <= releaseAt` for cancel: 110 mismatches.
  - `reclaimDelay` − 1: 118 mismatches.
  - release returning the swapped pair: 1,057 mismatches.

**What this does and does not show.** It is evidence that, on these inputs, the compiled code in the two product binaries takes the same decision as the Lean definition, including the inlined `payoutStep` and the handler code between the account checks and the payout. It is **not** a proof. It also does not cover inputs that were not drawn, the `create` handler, or account layouts other than the valid one the harness writes. It is a payoutStep-through-the-handler comparison, not an isolated call of the compiled function. For SOL cancel / reclaim, and for the token program when one output is 0, it cannot tell `(0, x)` from `(x, 0)`, because both go to the same account; the result is the same money movement either way.

---

## 5. NOT proven / NOT tested (read all of it)

**Known issues of the devnet programs (review of December 2026)**

Two issues are open in the programs that run on devnet today. Both are fixed in the next program revision, which is deployed to devnet with a new verified build before any mainnet deploy. This section is updated when that revision is live.

*Issue 1 (medium): release of a token vault accepts any token account that the recipient owns.*

- Where: `Token.lean` L306 (`checkTokenAccount recipTa mint …`), described in §2.5.
- What happens: release needs no signature from the sender or the recipient, so anyone can send it once the timer has passed, and the caller chooses the recipient token account. The program checks the mint, the owner field (the stored recipient) and that the account is initialized and unfrozen. It does not require the recipient's associated token account.
- Effect: the tokens always land in an account whose owner field is the recipient. A third party can still create a second token account for the recipient and direct the release there. A wallet that watches the associated token account alone then shows no incoming payment. A recipient that is a program or a custodial address, and that can sign for one known token account alone, may be unable to move the tokens.
- Who is affected: the recipient of a token vault. The sender's exits (cancel before the timer, reclaim after 7 days) are unchanged. SOL vaults are unaffected.
- Today: the Noventia app and API build release with the recipient's associated token account. The program does not enforce that yet.
- Planned fix: release pays the recipient's associated token account and no other. When that account does not exist yet, release can create it, paid by the wallet that sends the release. A frozen recipient account still makes release fail, and reclaim stays the sender's way out. Tests for a missing, a frozen and a closed recipient account come with the fix.

*Issue 2 (low): the `rent` field of create has no upper bound.*

- Where: `Token.lean` L161 and L168 (`loadU64 ixPtr 24`, `systemTransfer sysProg authority st rent`); the SOL program reads the same field in its create (`Program.lean` L156, L166).
- What happens: create moves `rent` lamports from the signer into the vault's state account. The program checks that the state account ends with lamports in it and sets no ceiling on the field. On cancel, release or reclaim those lamports go to the stored sender.
- Effect: a signer who signs a create built by someone else can lock more SOL than the rent requires until the vault closes. In the create by a delegate (§2.8) the delegate signs and pays, and the lamports go to the owner when the vault closes, so a delegate key can lose SOL up to its balance to the owner.
- Who is affected: a wallet or an agent key that signs a create transaction it did not build. The loss is bounded by that signer's SOL balance. Token amounts are unaffected.
- Today: the Noventia API computes the rent from the cluster and takes no rent value from a request. A client that builds create itself should set the field to the rent-exempt minimum and check it before signing.
- Planned fix: the programs reject a create whose `rent` is above a fixed ceiling set a little over the rent-exempt minimum of the state account.

**Proof scope**

1. **The proofs cover pure rules and one step:** `payoutStep`, the recorded sender of a token create, and the rules of the pause and of the mint list (§3). They do not cover any of the following:
   - the handlers (`create` / `cancel` / `release` / `settle`, including the shared cancel/reclaim handler),
   - that `senderOk` is computed from the right bytes,
   - that `settle` credits the accounts the theorem calls "recipient" and "sender",
   - the account checks, account counts and duplicate-slot checks in §1–§2 (tested, not proven),
   - the Clock read.

   "Only the sender can cancel/reclaim" and "funds go only to sender or recipient" are proven **for the decision function**. That the program wires the right accounts into it is established by **code review + tests**, not by proof.
2. **No proof covers any CPI.** This includes system `Transfer` / `Allocate` / `Assign`, SPL `TransferChecked`, and `CloseAccount`. Inside lean-svm's model a CPI is the `defaultCpiHandler` stub (`LeanSVM/Runtime.lean`), so the effects of CloseAccount (balance must be 0, lamports to destination, account wiped) are **assumed from SPL Token's behaviour and checked only by LiteSVM tests**. `payout_drains_vault` only proves that the precondition (balance 0) is met *if the two TransferChecked CPIs move exactly `r` and `s`*.
3. **PDA derivation is not proven.** lean-svm has no `sol_create_program_address` / `sol_try_find_program_address` binding. The PDA is enforced by the runtime through signed CPIs.
   - **Non-canonical bumps are not rejected.** A sender can create vaults at a non-canonical bump for the same `(sender, nonce)`. This only affects the sender's own uniqueness, not other users' funds. It is untested.

**Compiler and toolchain**

4. **The compiler is not verified end to end.** The `.so` is trusted to behave like the Lean definitions. lean-svm proves lemmas about individual passes only. LEMMA (https://github.com/DosukaSOL/LEMMA) found, through differential testing, **two silent miscompilations in upstream lean-svm**:
   - **(a) `Nat` arithmetic lowered as wrapping 64-bit.** At our pinned commit, `Lower.lean` still lowers `Nat.add` / `Nat.mul` to `add64` / `mul64` (`Nat.sub` is now saturating). **Our programs use no `Nat` arithmetic**; they use `UInt64` with `checkedAdd64`. Keep it that way.
   - **(b) `Option`/sum payloads dropped at join points.** At our pinned commit, `valToReg` now **throws a compile error** instead of dropping the payload (`Lower.lean` L215–240). This comes from reading the code; it is not confirmed by LEMMA's regression test against this commit, so treat it as **unverified**. `payoutStep` returns a pair; the exact payout amounts in the LiteSVM tests give empirical, not formal, evidence that it compiles correctly.

   LEMMA itself says there may be more such bugs. **Differential test, limited (§4.5):** `payoutStep` was compared between its Lean definition (evaluated in lean-svm's `SolanaM` semantics) and the unchanged product `.so` files. The `.so` hashes were confirmed unchanged before and after: `221f9240…7fe8` and `a20a19c3…8357`. The test is `program/tests/src/bin/payout_diff.rs` + `program/tests/lean/PayoutDiff.lean`, run by `./scripts/test-payout-diff.sh`.
   - **Inputs:** 3,120 edge cases per program plus 200,000 SOL and 100,000 token random cases, splitmix64 seed 20261201.
   - **Edges:** 0 and 2^64−1, `amount` vs balance, `now == releaseAt`, `releaseAt + 7 days` − 1 / 0 / +1, and `releaseAt + reclaimDelay` exactly at and 1 past 2^64−1.
   - **Result:** 271,135 cases compared, **0 mismatches**. The 6,240 edge results are also checked by the Lean kernel (`by decide`).
   - **Limits:** each case runs the **full handler** in LiteSVM with a vault written directly, not the compiled function in isolation. op 0 / op ≥ 4 and a SOL vault balance of 0 cannot reach `payoutStep` in the `.so` and were not compared. For cancel / reclaim, only `toRecipient + toSender` is observable. Random inputs only sample the space. This is evidence for these two binaries, not a verification of the compiler.
5. **ELF / encoder, sBPF v3 semantics, and the loader's input ABI** (account layout, `is_signer` / `is_writable` truthfulness, the program id after the instruction data, duplicate markers) are trusted, as LEMMA's `docs/specs/trusted-base.md` also lists them.

**Local test environment**

6. **lean-svm-jit built-in token program (local only).**
   - It skips checks: TransferChecked mint mismatch, Burn, MintTo, Approve/Revoke.
   - Its CloseAccount (opcode 9) checks signer, owner field and zero balance.
   - This only matters for tests run on lean-svm-jit's built-in. **All tests here use LiteSVM with the real SPL Token program**, and the control test shows the real one rejects the mint mismatch.
   - A real deploy runs the real SPL Token program, so it is not affected. Do not use lean-svm-jit's built-in token program as evidence for token-flow safety.

**Untested or known gaps**

7. **Frozen vault token account.** If the mint's freeze authority freezes the **vault's own** token account, release, cancel and **reclaim all fail**; only the freeze authority can thaw it. **Tested for a vault made by a delegate** (T6 in `client/test/token-delegated-threats.test.ts`). (A frozen *recipient* account is handled by reclaim and is tested, §2.6.)
8. **Rent edge cases:**
   - a `rent` argument below rent-exempt is refused by the runtime. This is tested for create by a delegate (T5 in `client/test/token-delegated-threats.test.ts`) and untested for the SOL vault;
   - the tiny-amount gap is **closed** by the on-chain `minAmount` (§4.4). Remaining limit: it covers a 0-byte recipient only while the rent rate stays ≤ 7,812 lamports/byte.
9. **Token flow, other:** if the recipient's token account is closed, release fails until someone recreates a recipient-owned account (anyone can create the recipient's ATA); not tested. Reclaim does not touch the recipient account, so it should still work after 7 days (also not tested for this case).
10. **Clock**: `unix_timestamp` is validator-voted and can drift by seconds. Timers of minutes and the 7-day window are fine; exact boundaries (`now == releaseAt`, `releaseAt + 7 days − 1 s`) are tested only in LiteSVM with a set clock.
11. **No fuzzing** of the instruction handlers or account inputs (the §4.5 random differential test covers only `payoutStep`'s numeric inputs, against one valid account layout), no compute-budget stress test, and no automated test against a real upgradeable-loader deploy. **Devnet runs of these flows:** both programs are deployed on devnet (2 December 2026, upgraded in place on 5 December 2026), the SOL program ran create then cancel and create then release on 2 December 2026 (four transactions, README "Devnet demo"), and both programs ran the same two flows on 7 December 2026 on the build of 5 December (README "Devnet run of 7 December 2026"). One SOL reclaim ran on devnet on 14 December 2026. No token reclaim has run there. The checks of `scripts/deploy-devnet.sh` recorded in §6 are its refusing paths and `--selftest-ids` / `--selftest-compare`.
12. **Deploy-time trust is outside the code.** Whoever holds the **upgrade authority** can replace the program. "Noventia has no role" needs the program to be deployed **immutable** (`--final`) or with the authority set to none (`solana program set-upgrade-authority <id> --final`). Neither has happened, and the deploy script deliberately does not do it.
13. **Token-2022 is rejected, not supported.** Classic SPL Token only, by design.
14. **Declared-id check: tested, not proven.** `checkSolProgramId` / `checkTokenProgramId` are covered by LiteSVM tests (right id runs, other id ⇒ `IncorrectProgramId`) and by an `lddw`-immediate scan of both ELFs, not by a Lean theorem. The three public addresses come from the deployer; whether he holds the matching keypairs is checked only at deploy time (`solana address -k`, §6).
15. **Create by a delegate (op 4, §2.8): what is and is not covered.**
   - The delegation itself (who is the delegate, how much is left) is checked by the SPL Token program inside the `TransferChecked` CPI. The program does not read it. This is tested in LiteSVM with the real SPL Token program and is not proven.
   - The three theorems about `recordSender` cover the recording step alone (§3). That the owner account passed to it is the holder of the source token account rests on `checkTokenAccount` (code + tests).
   - Inside the delegated amount the delegate chooses the recipient, the amount and the delay. The chain enforces the amount limit and the owner's cancel window; any other limit (per recipient, per day) is off-chain policy of the agent.
   - The delegate pays the state rent and does not get it back; it goes to the owner when the vault closes. Tested.
   - Untested for op 4: non-canonical bumps (the same gap as op 0). A frozen owner token account and a rent argument below the minimum are tested (T5 and T6, docs/op4-threat-review.md).
   - After a rollback a client that sends op 4 gets `InvalidInstructionData` until the program is upgraded again; the SPL delegation stays in place, so the delegate can still move tokens with a plain SPL transfer inside the delegated amount.
   - The upgrade rehearsal and the rollback rehearsal replace the program in LiteSVM. The devnet upgrade was run on 14 December 2026, and a signed create by a delegate and its cancel ran there on 15 December 2026 (README). No rollback has been run on devnet.
16. **Not audited.**

Fixed in earlier rounds: token cancel now needs 6 accounts (was 5); `requireNonDup` on every slot (the old "duplicate-slot handling" gap); token create rejects recipient == sender. Fixed this round: the SOL minimum amount is enforced on chain (`minAmount`, §4.4), closing the client-only gap; the LiteSVM rent value is corrected (650,240).

---

## 6. Devnet deploy script (`scripts/deploy-devnet.sh`)

```sh
./scripts/deploy-devnet.sh --fee-payer <keypair.json> --sol-program <keypair.json> \
    --token-program <keypair.json> [--url devnet] [--build] [--check-only]
./scripts/deploy-devnet.sh --selftest-ids     # no keys, no network
```

The deployer holds all three keypairs; the script never generates, derives or prints a private key (it prints public addresses via `solana address -k`). It is locked to the three public addresses of §0.1 (`LOCK_DEPLOYER`, `LOCK_SOL_PROGRAM`, `LOCK_TOKEN_PROGRAM`). Order of checks:

0. Any argument containing `--final` (any `-…final…` flag) or `set-upgrade-authority` is refused before anything else runs.
1. `scripts/check-program-ids.py`: config, `DeclaredId.lean` and the script's `LOCK_*` lines agree.
2. `solana --version` must be the Agave client, version 4.3.2 or newer (`MIN_AGAVE_CLI`, §6.1). Checked locally, before any network call; Solana Labs 1.x CLIs are refused.
3. URL: anything containing `mainnet` is refused; `devnet` maps to `https://api.devnet.solana.com`.
4. The three keypair files must be readable and distinct; the solana CLI must be installed (tested with Agave `solana-cli 4.4.2`). `solana address -k` of the fee payer must be `6FswgyFaF2CisNk97caToQZeRyqzHj9qqufSkZL2yu3H`, of the SOL program keypair `98nkVrG2a1agCdsSVQxGjJDZsn5kVrjU7paHbUrkpR5D`, of the token program keypair `8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo`. Any other address is refused.
5. `getGenesisHash` must equal devnet's `EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG` (Solana SDK `ClusterType::Devnet`, https://github.com/solana-labs/solana/blob/master/sdk/src/genesis_config.rs; confirmed on `api.devnet.solana.com` on 2026-12-01). This catches mainnet behind a neutral-looking URL.
6. `--build` runs `scripts/build-program.sh`; otherwise the prebuilt `program/build/*.so` must exist.
7. sha256 of each `.so` must equal the current devnet build in §0, read only between the `current-devnet-build` markers (exactly one hash per file).
8. Read-only `getAccountInfo` of both program ids (prints whether each account exists, owner, executable).
9. `--check-only` stops here. Otherwise: `solana program deploy <so> --program-id <program keypair> --upgrade-authority <fee payer>` for each program, **without `--final`**.
10. `solana program dump <id>` for each locked id, then the comparison below; prints program ID, dumped sha256, expected sha256 and **MATCH/DIFFER**, and the upgrade authority (must be the deployer, else the script exits non-zero).
11. Prints a reminder that both programs are still upgradeable by the deployer. It does not pass `--final` and does not run `set-upgrade-authority`.

`--selftest-ids` (run 2026-12-01, no keys, no network): ids agree; Agave 4.3.2, 4.4.2, 4.5.0-rc.1 and 10.0.0 version strings accepted, Solana Labs 1.18.26, Agave 4.3.1 and 3.1.14, a non-Agave 4.4.2 and garbage refused; each locked address is accepted for its own role and every other tested address (the other two ids, the System Program, SPL Token) is refused; `--final`, `--final=true` and `set-upgrade-authority` are refused; §0 yields exactly the two current hashes; the deploy command line has no `--final`.

**How the dumped-bytes comparison works.** `solana program dump` writes the ProgramData account's data after its metadata header (Agave `cli/src/program.rs`, `process_dump`: `programdata_account.data[size_of_programdata_metadata()..]`), i.e. the ELF followed by zero padding up to the allocated length. The script takes `N` = size of the local `.so` and requires: dump length ≥ N; `sha256(dump[0..N])` == the §0 value; `dump[0..N]` == local `.so`; every byte after `N` is zero. It does **not** trim trailing zeros, because an ELF may itself end in zero bytes. It also prints `sha256` of the whole dump for reference. The comparison was exercised offline with `--selftest-compare` (padded copy ⇒ MATCH; one flipped byte, a non-zero padding byte, or a truncated dump ⇒ DIFFER).


### 6.1 SBPF v3 and the minimum solana CLI (2026-12-01)

**What lean-svm emits** (read from both `.so` files with `readelf`): ELF64 little-endian, `ET_DYN`, `e_machine` 247 (`EM_BPF`), **`e_flags` = 3 (SBPF v3)**, `e_entry` = `0x100000000`; one program header (`PT_LOAD`, flags `PF_X`, file offset `0x78`, vaddr `0x100000000`, align 8); sections: null, `.text` (`PROGBITS`, `AX`, addr `0x100000000`, offset `0x78`; size `0x1868` SOL / `0x29f8` token), `.shstrtab`. No `.rodata`, no dynamic section, no relocations, no symbols. This is the SBPF v3 layout of SIMD-0189 (lean-svm `LeanSVM/SBPF/ELF.lean` at the pin: "`e_flags = 3` (`SBPFVersion::V3`)").

**Devnet accepts SBPF v3.** Feature accounts read over public RPC on 2026-12-01 (slot about 528,443,000): `enable_sbpf_v1_deployment_and_execution` `JE86WkYvTrzW8HgNmrHY7dFYpCmSptUpKupbo2AdQ9cG` active since slot 389,664,000; `enable_sbpf_v2_deployment_and_execution` `F6UVKh1ujTEFK3en2SyAL3cdVnqko1FVEXWhmdLRu6WP` active since 396,576,000; `enable_sbpf_v3_deployment_and_execution` `5cC3foj77CWun58pC51ebHFUWavHWKarWyR5UUik7dnC` active since 461,808,000 (ids from agave `feature-set/src/lib.rs`, v4.0.0). Devnet `getVersion`: `solana-core` 4.5.0-beta.0.

**Why Solana Labs CLI 1.18.26 refuses both files.** Its `read_and_verify_elf` (solana-labs/solana v1.18.26 `cli/src/program.rs` L2543–2567) calls `Executable::from_elf` from `solana_rbpf` =0.8.3. In `solana_rbpf` 0.8.3 `src/elf.rs`, `load_with_parser` maps any `e_flags` other than 2 to `SBPFVersion::V1`, so `e_flags` = 3 is read as V1. Then the check at L424–429 returns `ElfError::ValueOutOfBounds` because `reject_broken_elfs` is true (deployment), V1 has no ELF vaddr (`enable_elf_vaddr()` false), and `.text` `sh_addr` (`0x100000000`) ≠ `sh_offset` (`0x78`). The second half of that condition (`vaddr_end > MM_STACK_START`) is false (`0x200000000` = `0x200000000`). Reproduced with an instrumented copy of 0.8.3 and the 1.18.26 crates: both files give exactly `ELF error: ELF error: Offset or value is out of bounds`, and `Executable` is never constructed. 1.18.26 has no SBPF v3 support at all; a newer CLI is the fix, the ELF is not changed.

**Current Agave loads both.** The same check as the CLI's `verify_elf` (`from_elf` with `reject_broken_elfs`, `RequisiteVerifier`, then the CLI's SBPF v3 local verifier), with the runtime environment built from the **devnet feature set** read the way the CLI's `fetch_feature_set` does: Agave **4.4.2** (`solana-sbpf` 0.24.0, `LocalVerifier`) and **4.3.2** (`solana-sbpf` 0.23.0, `cli/src/local_verifier.rs`) both detect `V3`, enable `V0..=V3`, and accept both files. LiteSVM 0.18.2 runs both programs (§4).

**Minimum CLI.** The script requires the Agave client **4.3.2 or newer**: the oldest version checked here. Agave 4.4.0 and later have no prebuilt Windows release (agave `CHANGELOG.md` at v4.4.0: "Prebuilt Windows releases are no longer provided."); 4.3.2 is the last tagged release with Windows binaries. Agave 2.2 to 4.2 also contain SBPF v3 support gated on the feature above, but they were **not** checked here.

---

## 7. Licenses

Read-only check on 2026-12-01 of the pinned compiler and of what the build actually puts into the `.so` files. No license was assumed. Links are the files as they stand at the named commit.

### lean-svm (`aeyakovenko/lean-svm` at `bc9c7a14de2da65a05b34ea42e732fc3f94157cb`)

**Apache License, Version 2.0.**

- File: [`LICENSE`](https://github.com/aeyakovenko/lean-svm/blob/bc9c7a14de2da65a05b34ea42e732fc3f94157cb/LICENSE) (201 lines). Local copy at `program/.lake/packages/lean-svm/LICENSE` is byte-identical to that URL (`sha256 cc1012a2bd755625d30eba375e67075b67d7ee95f458334be642e157ca60b177`).
- Opens with:

      Apache License
      Version 2.0, January 2004
      http://www.apache.org/licenses/

- Appendix of the same file, exact text:

      Copyright 2026 lean-svm contributors

      Licensed under the Apache License, Version 2.0 (the "License");
      you may not use this file except in compliance with the License.
      You may obtain a copy of the License at

          http://www.apache.org/licenses/LICENSE-2.0

      Unless required by applicable law or agreed to in writing, software
      distributed under the License is distributed on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
      See the License for the specific language governing permissions and
      limitations under the License.

- [`README.md`](https://github.com/aeyakovenko/lean-svm/blob/bc9c7a14de2da65a05b34ea42e732fc3f94157cb/README.md), section "License & Disclaimer", line 173: `Licensed under the [Apache License, Version 2.0](LICENSE).` Line 5 also says the software is provided "AS IS" without warranty under the Apache License 2.0, "strictly for educational and research purposes", not audited, "not intended for production deployment or custody of real user funds".
- [`lakefile.toml`](https://github.com/aeyakovenko/lean-svm/blob/bc9c7a14de2da65a05b34ea42e732fc3f94157cb/lakefile.toml) has `name`, `version`, `defaultTargets` and target stanzas only. **There is no `license` field.**
- `lake-manifest.json` of that commit lists `"packages": []` (no other Lean packages).
- GitHub's repository license API reports `Apache-2.0` for the repo (default branch, not the pin). A search of issues for "license" returned 0 results on 2026-12-01. That is not a statement that no issue ever mentioned it.

### What is compiled into `protected_transfer.so` and `protected_transfer_token.so`

`scripts/build-program.sh` runs `lake exe lean-svm build ProtectedTransfer.Program …` and the same for `ProtectedTransfer.Token`. Our `program/lake-manifest.json` requires only lean-svm at the pin above. `Program.lean` and `Token.lean` `import LeanSVM`. The library modules under that import (Types, Runtime, Input, Math, CPI, Sha256, and whatever of those the entrypoints actually use) are therefore compiled from the same Apache-2.0 tree.

- **lean-svm-jit is not compiled into either `.so`.** It is not in `program/lakefile.toml` or `program/lake-manifest.json`. It appears in this repo only as a comment and as REVIEW.md item 6 (a local test runtime whose built-in token program the tests do not use). The tests use LiteSVM. Recorded here only because it was asked about:
  - [`LICENSE`](https://github.com/aeyakovenko/lean-svm-jit/blob/bb5360d645db9bd9952ef4fa2efe47b724bd7982/LICENSE) at `bb5360d645db9bd9952ef4fa2efe47b724bd7982` (same bytes as `main` on 2026-12-01, `sha256 cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30`) is the Apache License, Version 2.0, January 2004, opening `Apache License` / `Version 2.0, January 2004` / `http://www.apache.org/licenses/`.
  - Appendix of that file still uses the template line `Copyright [yyyy] [name of copyright owner]`, not a filled-in name.
  - [`crates/lean-svm-jit/Cargo.toml`](https://github.com/aeyakovenko/lean-svm-jit/blob/bb5360d645db9bd9952ef4fa2efe47b724bd7982/crates/lean-svm-jit/Cargo.toml) line 6: `license = "Apache-2.0"`.
  - [`lakefile.toml`](https://github.com/aeyakovenko/lean-svm-jit/blob/bb5360d645db9bd9952ef4fa2efe47b724bd7982/lakefile.toml) has no `license` field.
  - [`README.md`](https://github.com/aeyakovenko/lean-svm-jit/blob/bb5360d645db9bd9952ef4fa2efe47b724bd7982/README.md) at that commit has no license section (headings: Core Design Goals, Quick Start, Repository Layout, hardware benchmarks, Verification Results).
  - [Issue #1](https://github.com/aeyakovenko/lean-svm-jit/issues/1) (opened 2026-11-29 23:08 CET, closed) said: "The repo has no `LICENSE` file yet (the Rust crate's `Cargo.toml` declares Apache-2.0)." `LICENSE` was added in [`f98c548`](https://github.com/aeyakovenko/lean-svm-jit/commit/f98c5484e6d7e2cca2309642639eb6d882223a87) (2026-11-30 00:51 CET, "Add Apache-2.0 LICENSE…"). [aeyakovenko commented](https://github.com/aeyakovenko/lean-svm-jit/issues/1#issuecomment-7265428439) at 2026-11-30 01:37 CET: "We've added the Apache-2.0 `LICENSE` file at the repo root (`f98c548`)."
- **`equiv-asymmetric-svm/`** sits inside the lean-svm checkout as its own lake package. It is not required by `lean-svm`'s `lakefile.toml`, and that commit's `lake-manifest.json` has `"packages": []`. It was not used to build these `.so` files. It contains **no LICENSE or COPYING file**. Its `lakefile.toml` has no license field and requires `svm` from `https://github.com/asymmetric-research/lean-svm` at `61170a60b7ce155b2c95f95a896d9043fab707d6`. That other repo was not opened for this check, because it is not in our `.so` build.
- Neither `.so` contains the strings `license` or `apache` (sizes 6,376 and 10,872 bytes). Absence of a string is not a license.
- **In this repo:** `NOTICE` (top level) attributes lean-svm, and `LICENSES/lean-svm/LICENSE` is a byte-identical copy of the pinned LICENSE (same sha256 as above), so the license text is in the git tree.
- **Not established:** whether any Lean 4 standard-library definition from `leanprover/lean4:v4.36.0` (the `lean-toolchain` of both this repo and the pin) is lowered into the ELF. No separate third-party package is in the lake manifest. This check does not assign a license to that toolchain as "compiled into the `.so`".
