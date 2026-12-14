// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
/**
 * The vault client in 10 lines, as a script: lock 0.01 SOL for 300 s, read the vault, cancel it.
 *
 *   RPC_URL=http://127.0.0.1:8899 SIGNER_MODULE=./signer.ts RECIPIENT=<any other address> node examples/vault-10-lines.ts
 *
 * RPC_URL is a cluster where both vault programs run at their devnet ids: devnet, or a test validator on your
 * machine (README, "Run it on your machine"). SIGNER_MODULE is your code and exports
 * `getSigner(): Promise<TransactionSigner>`; this script creates, reads and stores no key.
 */
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";
import {
  address, appendTransactionMessageInstructions, createSolanaRpc, createTransactionMessage, getBase64EncodedWireTransaction,
  getSignatureFromTransaction, pipe, setTransactionMessageFeePayerSigner, setTransactionMessageLifetimeUsingBlockhash,
  signTransactionMessageWithSigners, type Instruction, type TransactionSigner,
} from "@solana/kit";
import { solVault, vaultStage, parseVaultError, getClusterTime } from "../src/vault/index.ts";

for (const name of ["SIGNER_MODULE", "RECIPIENT"]) {
  if (!process.env[name]) { console.error(`Set ${name}. The comment at the top of this file shows the whole command.`); process.exit(2); }
}

// ---- rpc, signer and sendTx are yours. This is one way to define them.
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

// ---- the 10 lines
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
