# Quickstart: a vault in 10 minutes

From an empty folder to a vault that was created and cancelled, by copy and paste. You lock 0.01 SOL for a recipient for 5 minutes, read the vault, cancel it, and get everything back.

You need Linux or macOS, Node.js 20.18 or newer, `git`, `curl` and `bzip2`. Nothing here touches mainnet. The programs are on devnet and had no outside audit.

## 1. The Solana CLI and a wallet for this test

```sh
sh -c "$(curl -sSfL https://release.anza.xyz/v4.4.2/install)"
export PATH="$HOME/.local/share/solana/install/active_release/bin:$PATH"
mkdir vault-quickstart && cd vault-quickstart
solana-keygen new --no-bip39-passphrase --silent -o wallet.json
solana-keygen pubkey wallet.json
```

`wallet.json` is a new key for this test alone. Keep your real keys away from it.

## 2. Test SOL

Pick one of the two.

**A. A validator on your machine.** No faucet. It copies the two vault programs from devnet and gives you local SOL.

```sh
solana-test-validator --ledger ./test-ledger --url https://api.devnet.solana.com \
  --clone-upgradeable-program 98nkVrG2a1agCdsSVQxGjJDZsn5kVrjU7paHbUrkpR5D \
  --clone-upgradeable-program 8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo > validator.log 2>&1 &
until solana -u http://127.0.0.1:8899 genesis-hash > /dev/null 2>&1; do sleep 1; done
export RPC_URL=http://127.0.0.1:8899
solana airdrop 5 "$(solana-keygen pubkey wallet.json)" -u "$RPC_URL"
```

**B. Devnet.** Send 0.1 SOL or more to the address that step 1 printed, from one of the public faucets:

- https://faucet.solana.com (the Solana Foundation faucet)
- https://faucet.quicknode.com/solana/devnet
- `solana airdrop 1 "$(solana-keygen pubkey wallet.json)" -u devnet` (the same faucet from the terminal; it is often rate limited)

```sh
export RPC_URL=https://api.devnet.solana.com
solana balance "$(solana-keygen pubkey wallet.json)" -u "$RPC_URL"
```

## 3. The package

The package is not on npm yet, so this step builds it from the repository. It needs `git`.

```sh
git clone --depth 1 https://github.com/noventiaproject-ops/protected-transfer.git
(cd protected-transfer/client && npm ci) && (cd protected-transfer/sdk && npm ci && npm pack --pack-destination ..)
npm init -y > /dev/null && npm pkg set type=module > /dev/null
npm install ./protected-transfer/noventia-protected-transfer-0.2.0.tgz @solana/kit@8.6.0
```

## 4. The script

```sh
cat > vault.mjs <<'EOF'
import { readFileSync } from "node:fs";
import { createKeyPairSignerFromBytes, createSolanaRpc, generateKeyPairSigner } from "@solana/kit";
import { cancel, checkRecipient, createVault, getVault, send } from "@noventia/protected-transfer";

const rpc = createSolanaRpc(process.env.RPC_URL ?? "https://api.devnet.solana.com");
const signer = await createKeyPairSignerFromBytes(new Uint8Array(JSON.parse(readFileSync("wallet.json", "utf8"))));
const recipient = (await generateKeyPairSigner()).address; // a new address: nobody is paid in this run

// 1. Ask about the recipient before paying. The check reads mainnet history.
const check = await checkRecipient({ to: recipient }).catch((e) => ({ decision: "not checked", reasons: [{ text: e.message }] }));
console.log("recipient check:", check.decision, "|", check.reasons.map((r) => r.text).join(" "));

// 2. Lock 0.01 SOL for 300 seconds.
const created = await createVault({ rpc, sender: signer, recipient, amount: 10_000_000n, delaySeconds: 300n });
console.log("create:", await send({ rpc, signer, instructions: created.instructions, operation: "create" }));

// 3. Read the vault.
const held = await getVault(rpc, created.vault);
console.log("vault:", created.vault, "|", held.state, "|", `${held.amount} lamports`, "|", `cancel is open for ${held.secondsUntilRelease} s`);

// 4. Cancel: everything returns to the sender.
const { instructions } = await cancel({ rpc, sender: signer, vault: created.vault });
console.log("cancel:", await send({ rpc, signer, instructions, operation: "cancel" }));

// 5. Read it again: the vault is closed, and its history says how.
const closed = await getVault(rpc, created.vault);
console.log("after cancel:", closed.state, "| closed by", closed.closed.by, "| transaction", closed.closed.signature);
EOF
```

## 5. Run it

```sh
node vault.mjs
solana balance "$(solana-keygen pubkey wallet.json)" -u "$RPC_URL"
```

You see five lines: the recipient check, the create transaction, the vault as `held`, the cancel transaction, and the vault as `cancelled`. The balance is back to what you had, less two transaction fees of 5,000 lamports each.

On devnet, open a transaction at `https://explorer.solana.com/tx/<signature>?cluster=devnet`.

## What to try next

| Try | How |
| --- | --- |
| Let the recipient be paid | Use `delaySeconds: 30n`, wait, then `release({ rpc, vault })`. Anyone can send it |
| A token vault | Pass `mint`. Only mints on the program's list are taken: on devnet the USDC of Circle (`4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU`, faucet at https://faucet.circle.com) |
| See a refusal | `amount: 6_000_000_000n` throws a `VaultError` with code `AmountAboveMaximum`: one vault takes at most 5 SOL |
| The full recipient check | Pass `from` and an `apiKey` from https://noventia.xyz/cabinet to `checkRecipient` |
| Call the vault from your own program | The Rust example in [examples/cpi-rust](examples/cpi-rust/) and the Lean one in [examples/cpi-caller](examples/cpi-caller/) |

Every call and error of the package: [sdk/README.md](sdk/README.md). The programs and their proofs: [README.md](README.md).

## When you are done

```sh
kill %1 2> /dev/null; rm -rf test-ledger validator.log wallet.json
```
