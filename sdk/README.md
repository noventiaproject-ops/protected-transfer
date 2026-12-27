# @noventia/protected-transfer

Protected Transfer vaults on Solana in six calls. A vault holds SOL or a listed token for a recipient until a release time. Until then the sender can cancel and take everything back.

Status: devnet. The programs run on devnet at the ids in `DEVNET_PROGRAMS`. They have had no outside audit.

The package is not on npm yet. Build it from a clone of this repository and install the file:

```sh
(cd client && npm ci) && (cd sdk && npm ci && npm pack)
npm install /path/to/protected-transfer/sdk/noventia-protected-transfer-0.2.0.tgz @solana/kit@8.6.0
```

Node.js 20.18 or newer to use the package, 22.18 or newer to build it from this repository. ES modules and CommonJS, with types.

## The six calls

| Call | What it does | Who signs |
| --- | --- | --- |
| `checkRecipient({ to, from?, apiKey? })` | Asks the Noventia recipient check about an address before you pay it | nobody |
| `createVault({ rpc, sender, recipient, amount, mint?, delaySeconds? })` | Locks SOL, or a listed token when `mint` is set | sender |
| `cancel({ rpc, sender, vault })` | Everything returns to the sender. Open until the release time | sender |
| `release({ rpc, vault })` | Pays the recipient. Open from the release time on | anyone |
| `reclaim({ rpc, sender, vault })` | The sender takes back a vault nobody released. Opens 7 days after the release time | sender |
| `getVault(rpc, vault)` | The vault, live or closed. A closed vault says how it ended and in which transaction | nobody |

`createVault`, `cancel`, `release` and `reclaim` return `{ instructions }`. Sign and send them with your own stack, or pass them to `send({ rpc, signer, instructions })`, which signs with your `TransactionSigner`, sends and waits for confirmation. The package creates, reads and stores no key.

## Example

```ts
import { createSolanaRpc, address } from "@solana/kit";
import { createVault, cancel, getVault, send } from "@noventia/protected-transfer";

const rpc = createSolanaRpc("https://api.devnet.solana.com");
// signer: your TransactionSigner, for example from createKeyPairSignerFromBytes
const created = await createVault({ rpc, sender: signer, recipient: address("<recipient>"), amount: 10_000_000n, delaySeconds: 300n });
console.log("create", await send({ rpc, signer, instructions: created.instructions, operation: "create" }));
console.log(await getVault(rpc, created.vault));              // state "held", can.cancel true
const { instructions } = await cancel({ rpc, sender: signer, vault: created.vault });
console.log("cancel", await send({ rpc, signer, instructions, operation: "cancel" }));
console.log(await getVault(rpc, created.vault));              // state "cancelled", closed.by "cancel", closed.signature
```

## Limits of the devnet programs

| Rule | Value | Error code |
| --- | --- | --- |
| Smallest SOL vault | 1,000,000 lamports | `AmountBelowMinimum` |
| Largest SOL vault | 5,000,000,000 lamports (5 SOL) | `AmountAboveMaximum` |
| Token vaults | Only mints on the program's list, each with its own ceiling for one vault | `MintNotListed`, `AmountAboveMaximum` |
| Pause | New vaults can be paused. Cancel, release and reclaim of existing vaults keep working | `CreatesPaused` |
| Delay | 30 to 86,400 seconds, default 60 | `InvalidArgument` |

## Errors

| Class | When | Fields |
| --- | --- | --- |
| `VaultError` | A vault program refused, or the same rule was found before sending | `code` (`CreatesPaused`, `AmountAboveMaximum`, `MintNotListed`, `AmountBelowMinimum`, `InvalidArgument`, `MissingRequiredSignature`, and the other program errors), `operation`, `message` |
| `VaultStateError` | The vault is missing or closed, or the caller is not its sender | `code`: `VaultNotFound`, `VaultClosed`, `NotTheSender` |
| `SendError` | A sent transaction failed or was not confirmed in time | `signature`, `vaultError` (a `VaultError` when a vault program refused) |
| `RecipientCheckError` | The recipient check gave no result | `status`, `code` (`unauthorized`, `rate_limited`, `network`, and the service's other codes) |

`createVault` reads the pause state and the mint list first and throws the typed error before anything is sent. Pass `precheck: false` to skip these reads. The programs apply every rule again on chain. `parseVaultError(e, operation)` reads a vault error out of any failed transaction.

## The recipient check

`checkRecipient` returns `{ decision, reasons, accountKind }` where `decision` is `allow`, `review` or `block`. It reads mainnet history, so on devnet it tells you about the address as mainnet knows it. A token mint or a program id as recipient is a `block`. With `apiKey` (from noventia.xyz/cabinet) it calls `/v1/public/recipient`; without one it calls the limited endpoint with no key.

## Develop

```sh
cd sdk
npm ci
npm run typecheck
npm run build        # dist/: index.js (ES module), index.cjs (CommonJS), index.d.ts
npm test             # Node.js 22.18 or newer; needs ../program/build/*.so (scripts/build-program.sh)
```

The tests run the built package against the compiled programs in LiteSVM. Sources of the instruction builders are in `../client/src`; this package bundles them.

Apache-2.0.
