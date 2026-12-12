# Client: vault client, lookalike check, SOL and token protected-transfer builders

TypeScript modules for Node ≥ 22.18. Node runs the `.ts` files directly; there is no build step.

```sh
cd client
npm install
npm run typecheck
npm test            # offline: SOL and token clients against the real .so files in LiteSVM
```

`npm test` needs `program/build/protected_transfer.so` and `program/build/protected_transfer_token.so`. Build both with `../scripts/build-program.sh` before running the tests.

Nothing here creates, loads or stores a keypair or seed phrase.

## 0. Vault client (`src/vault`): one entry for both programs

`solVault` and `tokenVault` each have `create`, `cancel`, `release`, `reclaim` and `fetch`. Every call returns the instructions to send and the accounts of the vault instruction by name, in the order the program reads them. The program ids default to the devnet deployment. The client builds instructions and reads accounts; you sign and send with your own stack.

Usage, 10 lines (SOL vault; `rpc` is a `@solana/kit` RPC, `signer` your `TransactionSigner`, `sendTx` your own send function):

```ts
import { solVault, vaultStage, parseVaultError } from "./src/vault/index.ts";

const created = await solVault.create({ rpc, sender: signer, recipient, nonce: 1, amount: 10_000_000n, delaySeconds: 300n });
await sendTx(created.instructions);                          // 0.01 SOL locked for 300 s
const vault = await solVault.fetch(rpc, created.vault);      // { sender, recipient, amount, releaseAt, bump }
if (vault && vaultStage(vault, nowUnix) === "open") {
  try { await sendTx(solVault.cancel({ sender: signer, vault: created.vault }).instructions); }   // all back to the sender
  catch (e) { const err = parseVaultError(e, "cancel"); console.error(err?.code, err?.message); }
}
// after the timer anyone can send: solVault.release({ vault: created.vault, state: vault }).instructions
```

The token vault has the same shape: `tokenVault.create({ rpc, sender, recipient, mint, nonce, amount })` returns two instructions (the vault token account, then create), and `tokenVault.release({ state, stored, createRecipientTokenAccount: payer })` adds the recipient's associated token account when it is missing.

Typed parts:

| Export | What it is |
| --- | --- |
| `SolCreateAccounts`, `SolSenderAccounts`, `SolReleaseAccounts`, `TokenCreateAccounts`, `TokenSenderAccounts`, `TokenReleaseAccounts` | The accounts of each instruction by name |
| `VaultState`, `TokenVaultState` | The decoded vault account |
| `vaultStage(vault, nowUnix)` and `ALLOWED` | `open`, `releasable` or `reclaimable`, and the operations each stage allows |
| `VaultError`, `VaultErrorCode`, `parseVaultError(error, operation)` | A failed transaction as a typed error: `code` (for example `InvalidArgument`, `MissingRequiredSignature`, `AmountBelowMinimum`), `instructionIndex`, and a message that says what the code means for the operation you sent |

`parseVaultError` accepts the `err` value of an RPC answer, a thrown error that carries it, or its text. It returns `null` for anything that is not an instruction error of the vault programs.

Tests: `test/vault-client.test.ts`, 8 tests against both compiled programs in LiteSVM: create, cancel, release by a third party, reclaim after 7 days, the refusals as typed errors, Token-2022 refusal, error parsing and stages. Tested with LiteSVM against the same build that runs on devnet. This vault client has not been run on devnet yet.

The full protocol is in [docs/vault-protocol.md](../docs/vault-protocol.md). The lower-level builders this module uses are in `src/sol` and `src/token` (sections 2 and 3).

## 1. Lookalike check (`src/lookalike`)

Before a send, this module reads the sender's recent history from a public Solana RPC and flags a recipient
that shares its opening and closing characters with an address the sender paid before (address poisoning).

`looksAlike(A, B, { prefix, suffix })` is true when A and B are different and they share the opening `prefix`
and closing `suffix` characters (default 3 and 3). The report also records dust sent from the recipient to the
sender and transfers that look like payments the sender did not sign.

```ts
import { checkLookalike } from "./src/lookalike/index.ts";

const r = await checkLookalike(sender, recipient, {
  rule: { prefix: 3, suffix: 3 },
  maxSignatures: 200,
  rpc: { url: "https://api.mainnet-beta.solana.com" },
});
// r.risk is "high" | "medium" | "none". Each evidence row has a signature and an explorer link.
```

CLI (prints JSON; exit code 0 = none, 1 = medium, 3 = high):

```sh
node src/lookalike/cli.ts <sender> <recipient> [--prefix 3] [--suffix 3] [--max 200] [--before SIG] [--rpc URL]
```

The public endpoint rate-limits hard. The reader retries with backoff and runs two requests at a time.

## 2. SOL protected-transfer client (`src/sol`)

Instruction builders for `program/ProtectedTransfer/Program.lean`, built on `@solana/kit`. Pass the `programId` of the deployment you use (devnet ids: `config/devnet-program-ids.json`).

| | Accounts (in order) | Data | Who signs |
|---|---|---|---|
| `create` | sender (w, s), vault (w), recipient, system program | `[0, nonce u32 LE, bump, 0, 0, amount u64, delay u64, rent u64]` (32 bytes) | sender |
| `cancel` | sender (w, s), vault (w) | `[1]` | sender, before `releaseAt` (`now < releaseAt`) |
| `release` | vault (w), recipient (w), sender (w) | `[2]` | nobody in the list; any fee payer, from `releaseAt` on (`now >= releaseAt`) |
| `reclaim` | sender (w, s), vault (w) | `[3]` | sender, from `releaseAt + 7 days` on (`now >= releaseAt + 7 days`, nobody released) |

### Minimum amount

The **program** rejects `create` with `amount < 1,000,000` lamports (`minAmount` in `program/ProtectedTransfer/Program.lean`, error `Custom(1)`). The client mirrors it as `MIN_AMOUNT_LAMPORTS = 1_000_000n` (a test reads `Program.lean` and checks the two are equal), and `getCreateInstruction` rejects anything below it before sending.

Why: a release credits `amount` to the recipient, and a brand-new (empty) recipient must end up rent-exempt, or the runtime rejects the release with `InsufficientFundsForRent`. Cancel is closed after the timer, so such funds would sit until the 7-day reclaim. 1,000,000 is above every 0-byte rent-exempt minimum we know of: 890,880 at the legacy 6,960 lamports/byte rate, 650,240 on mainnet-beta (and in LiteSVM) and 329,600 on devnet (public RPC reads on 2026-12-01; [rent docs](https://solana.com/developers/docs/core/rent), the rate is being lowered in stages, SIMD-0437).

- `minAmountLamports` **raises** the floor and cannot lower it: the effective minimum is `max(MIN_AMOUNT_LAMPORTS, minAmountLamports)`.
- `getMinimumAmount(rpc)` returns `max(MIN_AMOUNT_LAMPORTS, getMinimumBalanceForRentExemption(0))`, in case the rate is ever raised.

`vault = PDA([nonce as u32 little-endian, sender], programId)`. Each `(sender, nonce)` gives one live vault. The timer is 1 to 86 400 s. On release the recipient gets `amount` and the sender gets the rent back. On cancel the sender gets everything. Reclaim also gives the sender everything. It exists so funds cannot stay locked forever if nobody releases: release is still allowed at any time after `releaseAt`, and reclaim opens 7 days later (`RECLAIM_DELAY_SECONDS`).

### Timer limits

The create instruction carries a delay in seconds. The caller does not pass `releaseAt`: the program reads the cluster clock and stores `releaseAt = Clock.unix_timestamp + delay` (checked addition).

| Layer | Delay accepted | Default |
|---|---|---|
| Program (both SOL and token) | 1 to 86,400 s; 0 or more than 86,400 fails with `InvalidArgument` | none (the delay is required) |
| This SDK (`getCreateInstruction`, `getTokenCreateInstruction`) | 30 to 86,400 s (30 seconds to 24 hours); anything else throws `RangeError` before a transaction is built | 60 s when `delaySeconds` is omitted |

`resolveDelaySeconds(delaySeconds?)` returns the delay the SDK will encode. The constants are `SDK_DEFAULT_DELAY_SECONDS`, `SDK_MIN_DELAY_SECONDS` and `SDK_MAX_DELAY_SECONDS`.

The 30-second floor is an SDK rule; the program does not enforce it. Anyone who builds the 32-byte create instruction without this SDK can still choose 1 to 29 seconds; the program keeps its own 86,400 s ceiling. Wallets or agents that show a vault from another source should read `releaseAt` from the account (`fetchVault`, `fetchTokenVault`) and treat a short remaining time accordingly.

```ts
import { createSolanaRpc, address, pipe, createTransactionMessage, setTransactionMessageFeePayerSigner,
  setTransactionMessageLifetimeUsingBlockhash, appendTransactionMessageInstruction,
  signAndSendTransactionMessageWithSigners } from "@solana/kit";
import { getCreateInstruction, getCancelInstruction, getReleaseInstruction, getReclaimInstruction, getVaultRent, fetchVault,
  findVaultAddress, canCancel, canRelease } from "./src/sol/index.ts";

const rpc = createSolanaRpc("https://api.devnet.solana.com");
const programId = address("<your devnet program id>");
const signer = walletSigner;            // supplied by the caller, e.g. a wallet-adapter TransactionSigner

const ix = await getCreateInstruction({
  programId, sender: signer, recipient: address("<recipient>"),
  nonce: 1, amount: 100_000_000n /* 0.1 SOL */, delaySeconds: 300n,
  rentLamports: await getVaultRent(rpc),
});
// ix.vault is the PDA. Build, sign and send with your usual kit pipeline:
const { value: bh } = await rpc.getLatestBlockhash().send();
const msg = pipe(createTransactionMessage({ version: 0 }),
  (m) => setTransactionMessageFeePayerSigner(signer, m),
  (m) => setTransactionMessageLifetimeUsingBlockhash(bh, m),
  (m) => appendTransactionMessageInstruction(ix, m));
// await signAndSendTransactionMessageWithSigners(msg)  // the wallet signs; this module does not

const v = await fetchVault(rpc, programId, ix.vault);   // null once cancelled/released
getCancelInstruction({ programId, sender: signer, vault: ix.vault });            // before releaseAt
getReclaimInstruction({ programId, sender: signer, vault: ix.vault });           // from releaseAt + 7 days
getReleaseInstruction({ programId, vault: ix.vault, recipient: v!.recipient, sender: v!.sender }); // after
```

You can pass `sender` as a plain `Address` (for example to build an unsigned transaction for a wallet to sign later) or as a kit `TransactionSigner`. A signer is attached to the account meta and is used for nothing else. This module does not ask for, make or hold a key.

For `@solana/web3.js` v1 wallets, convert:
`new TransactionInstruction({ programId: new PublicKey(ix.programAddress), keys: ix.accounts.map(a => ({ pubkey: new PublicKey(a.address), isSigner: a.role >= 2, isWritable: (a.role & 1) === 1 })), data: Buffer.from(ix.data) })`.

### Tests (local)

`test/sol-client.test.ts` loads the real `protected_transfer.so` into LiteSVM (npm `litesvm`) with **signature verification off**. Every address is a fixed test address made of repeated bytes, which nobody has a key for, except the program itself, which is loaded at its declared devnet id (`config/devnet-program-ids.json`); one test loads it elsewhere and expects `IncorrectProgramId`. The tests cover: create (PDA accepted, state stored, balances), create with a wrong vault rejected, cancel before the timer, cancel at/after the timer rejected, cancel by a stranger or without the sender's signature rejected, release before the timer rejected, release with a wrong recipient or sender rejected, release by a third-party fee payer, double cancel and double release rejected, client-side limits, signer/no-signer metas, and `getVaultRent`/`fetchVault`. Run with `SHOW_ERRS=1` to see the program's rejection reason for each negative case.

---

## 3. Token protected-transfer client (`src/token`)

Builders for the classic SPL Token vault program (`program/ProtectedTransfer/Token.lean`). Same rules as the SOL client: the program ID is an argument, the sender is a plain address or a caller-supplied kit `TransactionSigner`, and nothing creates or loads a keypair.

**Classic SPL Token** (`TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`); Token-2022 is not supported. Every builder puts that program in the token slot and throws if a caller passes another `tokenProgram` (a clear message for Token-2022). `prepareTokenCreate` / `checkClassicMint` / `checkClassicTokenAccount` read the accounts and reject Token-2022 or foreign mints and token accounts before anything is sent. The program rejects them too.

| Instruction | Builder | Accounts, in order (Token.lean) | Data | Who signs / when |
|---|---|---|---|---|
| create | `getTokenCreateInstruction`, or `prepareTokenCreate(rpc, …)` (checks the accounts before building) | sender (w, s), state (w), recipient, mint, senderToken (w), vaultToken (w), system program, token program | 32 bytes: `[0]` op 0, `[1..5]` nonce u32 LE, `[5]` bump, `[6..8]` padding, `[8..16]` amount, `[16..24]` delay, `[24..32]` rent | sender; 1 to 86 400 s timer |
| cancel | `getTokenCancelInstruction` | sender (w, s), state (w), mint, vaultToken (w), senderToken (w), token program | `[1]` | sender, before `releaseAt` (`now < releaseAt`) |
| release | `getTokenReleaseInstruction` | state (w), mint, vaultToken (w), recipientToken (w), sender (w), token program | `[2]` | anyone, when `now >= releaseAt` |
| reclaim | `getTokenReclaimInstruction` | same as cancel | `[3]` | sender, when `now >= releaseAt + 7 days` |

- `state = PDA([nonce as u32 LE, sender], programId)` (`findTokenStateAddress`), the same seeds the program signs with.
- `rent` funds the **168-byte** state account: `getTokenStateRent(rpc)`.
- The **vault token account must exist before create**: an initialized token account of `mint` owned by the state PDA, empty, with no delegate, no close authority, and not native. `getCreateVaultTokenAccountInstruction` builds an Associated Token Account `CreateIdempotent` for the state PDA (`findAssociatedTokenAddress`); send it before create, in the same or an earlier transaction.
- The program reads decimals from the mint and moves tokens with `TransferChecked`; the data carries no decimals.
- Settle (cancel, release, reclaim) pays tokens, then `CloseAccount` on the vault token account (its rent goes to the sender), then the state account's lamports go to the sender. Extra tokens someone pushes into the vault follow the balance: to the sender on cancel/reclaim, to the recipient on release.
- The refund account must be owned by the stored sender; the payout account must be owned by the stored recipient. A frozen recipient account makes release fail; reclaim after 7 days is the way out.
- No minimum amount for tokens (amounts are token base units; `amount > 0`).
- Read helpers: `decodeTokenVault`, `fetchTokenVault`, `canCancelToken` / `canReleaseToken` / `canReclaimToken`.

```ts
import { getCreateVaultTokenAccountInstruction, prepareTokenCreate, getTokenStateRent,
  getTokenReleaseInstruction, findAssociatedTokenAddress } from "./src/token/index.ts";

const vix = await getCreateVaultTokenAccountInstruction({ programId, payer: signer, sender: signer.address, nonce: 1, mint });
const ix = await prepareTokenCreate(rpc, { programId, sender: signer, recipient, mint,
  senderTokenAccount: await findAssociatedTokenAddress({ owner: signer.address, mint }),
  nonce: 1, amount: 25_000_000n, delaySeconds: 300n, rentLamports: await getTokenStateRent(rpc) });
// send [vix, ix] signed by the user's own wallet. Later, anyone:
getTokenReleaseInstruction({ programId, state: ix.state, mint, vaultTokenAccount: ix.vaultTokenAccount,
  recipientTokenAccount: await findAssociatedTokenAddress({ owner: recipient, mint }), sender: signer.address });
```

### Tests (local)

`test/timer-limits.test.ts` (6 tests) covers the SDK timer limits: the default of 60 s, 30 and 86,400 accepted, 29 and 86,401 rejected by both builders, `releaseAt = cluster time + 60` on the real `protected_transfer.so` in LiteSVM, and a hand-built create with a 1 s delay that the program accepts (what a caller outside the SDK can do). The program itself is unchanged by the SDK default: it still accepts 1..86,400 s.

`test/token-client.test.ts` (8 tests) loads the real `protected_transfer_token.so` into LiteSVM next to the real SPL Token and Associated Token Account programs bundled with npm `litesvm`, with **signature verification off** and fixed test addresses. Each vault token account is created through the real ATA program with `getCreateVaultTokenAccountInstruction`, and each create goes through `prepareTokenCreate`. Covered: create (PDA, bump, state layout and `fetchTokenVault` match Token.lean, tokens moved, state rent charged); cancel before the timer (tokens back, vault token account and state closed, sender lamports exact); release by a third party after the timer (tokens to the recipient, both rents to the sender, exact; early and second release rejected); cancel at the timer rejected; reclaim rejected right after the timer and 1 s before `releaseAt + 7 days`, rejected for a non-sender, accepted after (exact); wrong mint (client check, and cancel/release on chain); Token-2022 (builders, mint and account checks, and a hand-built create on chain ⇒ `IncorrectProgramId`); recipient == sender (client, and on chain ⇒ duplicate slot); too few accounts for all four instructions ⇒ `NotEnoughAccountKeys`.
