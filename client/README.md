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

Usage, 10 lines (SOL vault): lock 0.01 SOL for 300 s, read the vault, cancel it.

```ts
const created = await solVault.create({ rpc, sender: signer, recipient, nonce: 1, amount: 10_000_000n, delaySeconds: 300n });
console.log("create:", await sendTx(created.instructions));  // 0.01 SOL locked for 300 s
const vault = await solVault.fetch(rpc, created.vault);      // { sender, recipient, amount, releaseAt, bump }
console.log("vault:", created.vault, vault && { amount: vault.amount, releaseAt: vault.releaseAt, stage: vaultStage(vault, nowUnix) });
if (vault && vaultStage(vault, nowUnix) === "open") {
  try { console.log("cancel:", await sendTx(solVault.cancel({ sender: signer, vault: created.vault }).instructions)); }   // all back to the sender
  catch (e) { const err = parseVaultError(e, "cancel"); console.error(err?.code, err?.message); process.exitCode = 1; }
}
console.log("after cancel:", await solVault.fetch(rpc, created.vault));   // null: the vault is closed
// after the timer anyone can send: solVault.release({ vault: created.vault, state: vault }).instructions
```

`rpc` is a `@solana/kit` RPC, `signer` your `TransactionSigner`, `sendTx` your own send function. One way to define them:

```ts
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";
import {
  address, appendTransactionMessageInstructions, createSolanaRpc, createTransactionMessage, getBase64EncodedWireTransaction,
  getSignatureFromTransaction, pipe, setTransactionMessageFeePayerSigner, setTransactionMessageLifetimeUsingBlockhash,
  signTransactionMessageWithSigners, type Instruction, type TransactionSigner,
} from "@solana/kit";
import { solVault, vaultStage, parseVaultError, getClusterTime } from "../src/vault/index.ts";

const rpc = createSolanaRpc(process.env.RPC_URL ?? "http://127.0.0.1:8899");
const signerModule = (await import(pathToFileURL(resolve(process.env.SIGNER_MODULE!)).href)) as { getSigner(): Promise<TransactionSigner> };
const signer = await signerModule.getSigner();
const recipient = address(process.env.RECIPIENT!);

async function sendTx(instructions: Instruction[]): Promise<string> {
  const { value: blockhash } = await rpc.getLatestBlockhash().send();
  const message = pipe(
    createTransactionMessage({ version: 0 }),
    (m) => setTransactionMessageFeePayerSigner(signer, m),
    (m) => setTransactionMessageLifetimeUsingBlockhash(blockhash, m),
    (m) => appendTransactionMessageInstructions(instructions, m),
  );
  const tx = await signTransactionMessageWithSigners(message);
  const signature = getSignatureFromTransaction(tx);
  await rpc.sendTransaction(getBase64EncodedWireTransaction(tx), { encoding: "base64" }).send();
  for (let i = 0; i < 60; i++) {
    const { value } = await rpc.getSignatureStatuses([signature]).send();
    const status = value[0];
    if (status?.err) throw new Error(`transaction ${signature} failed: ${JSON.stringify(status.err, (_k, v) => (typeof v === "bigint" ? v.toString() : v))}`);
    if (status?.confirmationStatus === "confirmed" || status?.confirmationStatus === "finalized") return signature;
    await new Promise((r) => setTimeout(r, 500));
  }
  throw new Error(`transaction ${signature} was not confirmed within 30 s`);
}
const nowUnix = await getClusterTime(rpc);                   // the cluster's clock, the one the program compares against
```

Both blocks together are [`examples/vault-10-lines.ts`](examples/vault-10-lines.ts), a script you can run as it is:

```sh
RPC_URL=http://127.0.0.1:8899 SIGNER_MODULE=../examples/demo-agent/scripts/local-signer.ts KEYPAIR_PATH=<your test wallet file> \
  RECIPIENT=<any other address> node examples/vault-10-lines.ts
```

`RPC_URL` is a cluster where both programs run at their devnet ids: devnet, or a test validator on your machine (the repository README, "Run it on your machine"). `SIGNER_MODULE` is a module that exports `getSigner()`; the one named above reads a keypair file you made yourself. The wallet needs about 0.012 SOL: the amount, the vault rent and two fees. The amount and the rent come back with the cancel.

`npm test` runs this script in its own process against the compiled SOL program in LiteSVM, through a small JSON-RPC server in the test and a test signer that holds no key (`test/vault-10-lines.test.ts`). The same test checks that the two blocks above are the script's own lines. The script has not been run by us with a real signature on a validator or on devnet.

The token vault has the same shape: `tokenVault.create({ rpc, sender, recipient, mint, nonce, amount })` returns two instructions (the vault token account, then create), and `tokenVault.release({ state, stored, createRecipientTokenAccount: payer })` adds the recipient's associated token account when it is missing.

Typed parts:

| Export | What it is |
| --- | --- |
| `SolCreateAccounts`, `SolSenderAccounts`, `SolReleaseAccounts`, `TokenCreateAccounts`, `TokenSenderAccounts`, `TokenReleaseAccounts` | The accounts of each instruction by name |
| `VaultState`, `TokenVaultState` | The decoded vault account |
| `vaultStage(vault, nowUnix)` and `ALLOWED` | `open`, `releasable` or `reclaimable`, and the operations each stage allows |
| `VaultError`, `VaultErrorCode`, `parseVaultError(error, operation)` | A failed transaction as a typed error: `code` (for example `InvalidArgument`, `MissingRequiredSignature`, `AmountBelowMinimum`), `instructionIndex`, and a message that says what the code means for the operation you sent |

`parseVaultError` accepts the `err` value of an RPC answer, a thrown error that carries it, or its text. It returns `null` for anything that is not an instruction error of the vault programs.

Tests: `test/vault-client.test.ts`, 10 tests against both compiled programs in LiteSVM: create, cancel, release by a third party, reclaim after 7 days, the refusals as typed errors, Token-2022 refusal, error parsing and stages. Tested with LiteSVM against the same build that runs on devnet. This vault client has not been run on devnet yet.

The full protocol is in [docs/vault-protocol.md](../docs/vault-protocol.md). The lower-level builders this module uses are in `src/sol` and `src/token` (sections 2 and 3).

### Helpers for a vault screen (`src/vault/ui.ts`)

Read-only helpers for an interface, exported from `src/vault/index.ts` next to the rest. They build no transaction and hold no key.

| Function | What it gives |
| --- | --- |
| `getVaultStatus(rpc, vault, options?)` | One `VaultStatus` for a live or a closed vault, or `null` |
| `listVaultsBySender(rpc, wallet, options?)` | `VaultStatus[]`: the live vaults a wallet created |
| `listVaultsByRecipient(rpc, wallet, options?)` | `VaultStatus[]`: the live vaults that pay a wallet |
| `previewCreateCost(rpc, { kind, amount })` | `CreateCostPreview`: rent, network fee and what leaves the wallet, before anything is signed |
| `explainVaultError(error, { operation, kind })` | `VaultErrorText` (`code`, `title`, `message`, `nextStep`, `retryLater`) or `null` |
| `getClusterTime(rpc)` | The cluster's clock in unix seconds, the value the programs compare against |

```ts
import { getVaultStatus, listVaultsBySender, previewCreateCost, explainVaultError } from "./src/vault/index.ts";

const cost = await previewCreateCost(rpc, { kind: "sol", amount: 10_000_000n });
// { lamportsOut: 10_581_800n, rent: { total: 576_800n, ... }, networkFee: 5000n, protocolFee: 0n, lamportsBackOnClose: 576_800n, ... } on devnet
const status = await getVaultStatus(rpc, vault);     // { state: "held", secondsUntilRelease: 212n, can: { cancel: true, ... }, ... }
const mine = await listVaultsBySender(rpc, wallet);  // live vaults, earliest release first
try { await sendTx(cancelInstructions); }
catch (e) { const t = explainVaultError(e, { operation: "cancel", kind: "sol" }); show(t?.title, t?.message, t?.nextStep); }
```

**States.** A vault screen has seven states. `check` and `choose` come before a vault exists and belong to the interface. The other five are what `VaultStatus.state` returns:

| State | Meaning | Read from |
| --- | --- | --- |
| `held` | The vault is live and the cancel window is open | the vault account and the cluster clock |
| `ready_to_release` | The release time has passed; anyone can release | the vault account and the cluster clock |
| `reclaimable` | 7 days after the release time nobody has released; the sender can reclaim, and release still works | the vault account and the cluster clock |
| `cancelled` | Closed, everything went back to the sender. `closed.by` is `cancel` or `reclaim` | the transactions of the vault's address |
| `released` | Closed, the recipient was paid | the transactions of the vault's address |

**`VaultStatus`.** Amounts and times are `bigint`. Times are unix seconds.

```ts
{
  kind: "sol" | "token",
  vault: Address,              // SOL vault: the vault account; token vault: the state account
  state: "held" | "cancelled" | "ready_to_release" | "released" | "reclaimable",
  live: boolean,               // true while the account exists
  now: bigint,                 // cluster time the status was computed with
  sender: Address | null, recipient: Address | null,
  amount: bigint | null,       // lamports, or base units of mint
  mint: Address | null,        // token vault
  decimals: number | null,     // token vault, while live
  releaseAt: bigint | null, reclaimAt: bigint | null,                   // null once closed
  secondsUntilRelease: bigint | null, secondsUntilReclaim: bigint | null, // 0 once passed; null once closed
  can: { cancel: boolean, release: boolean, reclaim: boolean },       // cancel and reclaim also need the sender's signature
  closed: { by: "cancel" | "release" | "reclaim", at: bigint | null, signature: string } | null,
  created: { at: bigint | null, signature: string } | null,          // closed vaults, when the create was among the transactions read
}
```

- A live vault costs two RPC reads: the account and the clock sysvar. Pass `nowUnix` to skip the clock.
- A closed vault has no account. Its end is read from the latest transactions of its address: one `getSignaturesForAddress` and one `getTransaction` per transaction, 10 at most by default (`maxTransactions`). When the create is outside that read, `amount` and `created` are `null`.
- An address can be used again after a close (same sender and nonce). The status is that of the latest vault at the address.
- `null` means: no live vault at the address, and no close among the transactions read. An RPC node that has dropped old transactions answers like this for an old closed vault.
- The two lists make one `getProgramAccounts` call per program, filtered on the sender or the recipient field. They return live vaults. A closed vault is gone from the list; keep the addresses of the vaults your interface created and ask `getVaultStatus` for each to show how they ended.
- `options.programs` takes other program ids; the default is the devnet deployment.
- A vault created by a delegate (op 4, section 3) records the owner of the tokens as its sender. `listVaultsBySender(owner)` lists it and `getVaultStatus` shows the owner as `sender`, live and after the close. The delegate's address is not part of the status.

**Cost of a create.** `previewCreateCost` reads the rent from the cluster and returns `rent.vaultAccount`, `rent.vaultTokenAccount` (token vault), `rent.total`, `networkFee` (5,000 lamports per signature, no priority fee), `protocolFee` (the programs charge nothing, so it is `0n`), `lamportsOut`, `tokensOut`, `lamportsBackOnClose` (the rent returns to the sender when the vault closes, however it closes), `netCostLamports` and `amountAccepted` (`false` for a SOL amount under 0.001 SOL or above 5 SOL). A token release into a wallet without a token account for the mint also needs the rent of that account, paid by whoever sends the release; it is outside the preview.

**Error texts.** `VAULT_ERROR_TEXT` has one entry per code, `VAULT_ERROR_TEXT_BY_OPERATION` has narrower ones where the operation says what the code means (a refused cancel after the release time reads "Cancel window is over"). The codes are the fifteen of `VaultErrorCode` plus five that the System Program and the SPL Token program answer inside a vault instruction: `InsufficientLamports`, `TokenInsufficientFunds`, `TokenOwnerMismatch`, `TokenAccountFrozen`, `VaultAlreadyExists`. `Custom(1)` has three meanings; pass `kind` so the token meaning is chosen for a token vault. `explainVaultError` reads the `err` value of an RPC answer, log text and the SolanaError that @solana/kit throws. It returns `null` for failures that are not instruction errors (network, expired blockhash, a declined signature request).

**What was run.** `test/vault-ui.test.ts`, 12 tests against both compiled programs in LiteSVM: every state of a SOL and of a token vault, an address used again, a vault created by a delegate, both lists, the cost preview against the real balance changes, the error texts against real refusals, and the error that `sendTransaction(...).send()` of @solana/kit throws when its preflight simulation fails. LiteSVM keeps no transaction history and has no `getProgramAccounts`, so the tests answer those two calls from the transactions they sent themselves.

Read against devnet on 13 December 2026 with the public RPC, read-only: `getVaultStatus` on one live SOL vault, on closed SOL vaults (one released, one cancelled) and on closed token vaults (one released, one cancelled); both lists; the cost preview for both kinds. Not run on devnet yet: the state `reclaimable` and a close by reclaim (no vault on devnet has reached that point), and the error texts against a failed devnet transaction. The public devnet RPC limits request rates; reading several closed vaults in a row needs pauses or your own RPC endpoint.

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

`r.scanned.complete` is `false` when the read stopped at `maxSignatures`: older history of the sender was not read.
Read `"none"` together with it. A sender who received many small transfers has a full window, and the payments
that would show a lookalike can sit behind it. Raise `maxSignatures`, page with `before`, or treat the result as a
reason to review.

CLI (prints JSON; exit code 0 = none, 1 = medium, 3 = high):

```sh
node src/lookalike/cli.ts <sender> <recipient> [--prefix 3] [--suffix 3] [--max 200] [--before SIG] [--rpc URL]
```

The public endpoint rate-limits hard. The reader retries with backoff and runs two requests at a time.

## 2. SOL protected-transfer client (`src/sol`)

Instruction builders for `program/ProtectedTransfer/Program.lean`, built on `@solana/kit`. Pass the `programId` of the deployment you use (devnet ids: `config/devnet-program-ids.json`).

| | Accounts (in order) | Data | Who signs |
|---|---|---|---|
| `create` | sender (w, s), vault (w), recipient, system program, pause account | `[0, nonce u32 LE, bump, 0, 0, amount u64, delay u64, rent u64]` (32 bytes) | sender |
| `cancel` | sender (w, s), vault (w) | `[1]` | sender, before `releaseAt` (`now < releaseAt`) |
| `release` | vault (w), recipient (w), sender (w) | `[2]` | nobody in the list; any fee payer, from `releaseAt` on (`now >= releaseAt`) |
| `reclaim` | sender (w, s), vault (w) | `[3]` | sender, from `releaseAt + 7 days` on (`now >= releaseAt + 7 days`, nobody released) |

### Minimum amount

The **program** rejects `create` with `amount < 1,000,000` lamports (`minAmount` in `program/ProtectedTransfer/Program.lean`, error `Custom(1)`). The client mirrors it as `MIN_AMOUNT_LAMPORTS = 1_000_000n` (a test reads `Program.lean` and checks the two are equal), and `getCreateInstruction` rejects anything below it before sending.

Why: a release credits `amount` to the recipient, and a brand-new (empty) recipient must end up rent-exempt, or the runtime rejects the release with `InsufficientFundsForRent`. Cancel is closed after the timer, so such funds would sit until the 7-day reclaim. 1,000,000 is above every 0-byte rent-exempt minimum we know of: 890,880 at the legacy 6,960 lamports/byte rate, 650,240 on mainnet-beta (and in LiteSVM) and 329,600 on devnet (public RPC reads on 2026-12-01; [rent docs](https://solana.com/developers/docs/core/rent), the rate is being lowered in stages, SIMD-0437).

- `minAmountLamports` **raises** the floor and cannot lower it: the effective minimum is `max(MIN_AMOUNT_LAMPORTS, minAmountLamports)`.
- `getMinimumAmount(rpc)` returns `max(MIN_AMOUNT_LAMPORTS, getMinimumBalanceForRentExemption(0))`, in case the rate is ever raised.

`rentLamports` is the rent-exempt minimum of the 96-byte vault account: `getVaultRent(rpc)`. `getCreateInstruction` refuses `0n`, and anything below `rentExemptMinimum` when you pass that value.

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
| create | `getTokenCreateInstruction`, or `prepareTokenCreate(rpc, …)` (checks the accounts before building) | sender (w, s), state (w), recipient, mint, senderToken (w), vaultToken (w), system program, token program, pause account, mint list | 32 bytes: `[0]` op 0, `[1..5]` nonce u32 LE, `[5]` bump, `[6..8]` padding, `[8..16]` amount, `[16..24]` delay, `[24..32]` rent | sender; 1 to 86 400 s timer |
| create by a delegate | `getTokenCreateDelegatedInstruction` | authority (w, s), owner, state (w), recipient, mint, ownerToken (w), vaultToken (w), system program, token program, pause account, mint list | the 32 bytes of create with op 4 | the SPL delegate of `ownerToken`; on devnet since 14 December 2026 |
| cancel | `getTokenCancelInstruction` | sender (w, s), state (w), mint, vaultToken (w), senderToken (w), token program | `[1]` | sender, before `releaseAt` (`now < releaseAt`) |
| release | `getTokenReleaseInstruction` | state (w), mint, vaultToken (w), recipientToken (w), sender (w), token program | `[2]` | anyone, when `now >= releaseAt` |
| reclaim | `getTokenReclaimInstruction` | same as cancel | `[3]` | sender, when `now >= releaseAt + 7 days` |

- `state = PDA([nonce as u32 LE, sender], programId)` (`findTokenStateAddress`), the same seeds the program signs with.
- `rent` funds the **168-byte** state account: `getTokenStateRent(rpc)`. The builders refuse `rentLamports: 0n`. `prepareTokenCreate` reads the minimum from the cluster and refuses anything below it; `getTokenCreateInstruction` and `getTokenCreateDelegatedInstruction` do the same when you pass `rentExemptMinimum`.
- The **vault token account must exist before create**: an initialized token account of `mint` owned by the state PDA, empty, with no delegate, no close authority, and not native. `getCreateVaultTokenAccountInstruction` builds an Associated Token Account `CreateIdempotent` for the state PDA (`findAssociatedTokenAddress`); send it before create, in the same or an earlier transaction.
- The program reads decimals from the mint and moves tokens with `TransferChecked`; the data carries no decimals.
- Settle (cancel, release, reclaim) pays tokens, then `CloseAccount` on the vault token account (its rent goes to the sender), then the state account's lamports go to the sender. Extra tokens someone pushes into the vault follow the balance: to the sender on cancel/reclaim, to the recipient on release.
- The refund account must be owned by the stored sender; the payout account must be owned by the stored recipient. A frozen recipient account makes release fail; reclaim after 7 days is the way out.
- No minimum amount for tokens (amounts are token base units; `amount > 0`).
- Create by a delegate (op 4): the state PDA is derived from the owner and the state records the owner as the sender, so cancel, reclaim and every refund are the owner's, and both rents go to the owner. The delegate signs create and pays the state rent. The SPL Token program checks the delegation and its remaining amount. The token program on devnet has this instruction since 14 December 2026.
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

`test/token-delegated.test.ts` (10 tests) covers create by a delegate with the real SPL Token `Approve` and `Revoke`: the owner as the recorded sender, cancel and reclaim by the owner and their refusal for the delegate, release by a third party, the refusals without a delegation, above it and after `Revoke`, the account checks, a separate payout account, op 0 next to op 4, and an upgrade rehearsal in which vaults created by the earlier token build of 5 December 2026 are closed by the new build, and a rollback rehearsal in which vaults created by the new build (op 0 and op 4) are closed by that earlier build. Both rehearsals need the earlier build (sha256 `eb5ad11f…5913`, 11,512 bytes; devnet ran it until 14 December 2026) at `program/build/deployed/protected_transfer_token.so` or at the path in `DEPLOYED_TOKEN_SO`, and check its SHA-256. That file is not in git. On a clone without it the two rehearsals are skipped with the message "the earlier token build of 5 Dec 2026, eb5ad11f…, is missing" and `npm test` still exits 0, with 8 of the 10 tests run. To run them, check out the commit before create by a delegate was added (`git checkout 8f003ef~1`), run `scripts/build-program.sh` there and copy `program/build/protected_transfer_token.so` to `program/build/deployed/`; a file with another hash is refused. The rehearsals ran in LiteSVM.

`test/token-delegated-threats.test.ts` (11 tests) holds the tests of [docs/op4-threat-review.md](../docs/op4-threat-review.md), T1 to T11: what a delegate can do inside the approved amount, Approve and Revoke around a create, Token-2022 in every slot, the state of the vault token account, the rent argument (a rent of 0 with nothing at the state address is refused by the program, values below the minimum by the runtime), a frozen source and a frozen vault token account, unexpected accounts, and compute units. T10 also loads the two earlier token builds where the files are present and shows that they accepted a rent of 0; T11 is an upgrade and rollback rehearsal against the token build of 12 December 2026 (sha256 `c30d809b…f57f`, 11,992 bytes; devnet ran it from 14 to 16 December 2026), which it reads from `program/build/previous/protected_transfer_token.so` or from the path in `PREVIOUS_TOKEN_SO`. That file is not in git; without it T11 is skipped with a message and T10 says which builds it did not run.

`test/token-client.test.ts` (10 tests) loads the real `protected_transfer_token.so` into LiteSVM next to the real SPL Token and Associated Token Account programs bundled with npm `litesvm`, with **signature verification off** and fixed test addresses. Each vault token account is created through the real ATA program with `getCreateVaultTokenAccountInstruction`, and each create goes through `prepareTokenCreate`. Covered: create (PDA, bump, state layout and `fetchTokenVault` match Token.lean, tokens moved, state rent charged); cancel before the timer (tokens back, vault token account and state closed, sender lamports exact); release by a third party after the timer (tokens to the recipient, both rents to the sender, exact; early and second release rejected); cancel at the timer rejected; reclaim rejected right after the timer and 1 s before `releaseAt + 7 days`, rejected for a non-sender, accepted after (exact); wrong mint (client check, and cancel/release on chain); Token-2022 (builders, mint and account checks, and a hand-built create on chain ⇒ `IncorrectProgramId`); recipient == sender (client, and on chain ⇒ duplicate slot); too few accounts for all four instructions ⇒ `NotEnoughAccountKeys`; a rent of 0 and a rent below the cluster's minimum refused by the client.
