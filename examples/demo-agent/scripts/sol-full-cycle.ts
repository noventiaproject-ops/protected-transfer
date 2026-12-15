// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
/**
 * A SOL vault from start to end: create, wait for the timer, release. It prints the balances before and after.
 *
 *   RPC_URL=http://127.0.0.1:8899 KEYPAIR_PATH=<your test wallet file> RECIPIENT=<any other address> node scripts/sol-full-cycle.ts
 *
 * RPC_URL is devnet or a test validator on your machine (the repository README, "Run it on your machine").
 * Optional: AMOUNT_LAMPORTS (default 10000000, which is 0.01 SOL) and DELAY_SECONDS (default 30, the shortest
 * timer the client builds). The wallet file is yours; this script creates and stores no key.
 */
import { address, createSolanaRpc, type Address } from "@solana/kit";
import { getClusterTime, solVault, vaultStage } from "../../../client/src/vault/index.ts";
import { KitDevnetChain } from "../src/chain.ts";
import { getSigner } from "./local-signer.ts";

for (const name of ["KEYPAIR_PATH", "RECIPIENT"]) {
  if (!process.env[name]) { console.error(`Set ${name}. The comment at the top of this file shows the whole command.`); process.exit(2); }
}
const url = process.env.RPC_URL ?? "http://127.0.0.1:8899";
const amount = BigInt(process.env.AMOUNT_LAMPORTS ?? "10000000");
const delaySeconds = BigInt(process.env.DELAY_SECONDS ?? "30");
const chain = new KitDevnetChain(url);
try {
  await chain.assertDevnet();
} catch (e) {
  console.error(`${url} did not answer as devnet or as a test validator on this machine: ${e instanceof Error ? e.message : e}`);
  process.exit(1);
}
const rpc = createSolanaRpc(url);
const wallet = await getSigner();
const recipient = address(process.env.RECIPIENT!);
const sol = (lamports: bigint): string => `${(Number(lamports) / 1e9).toFixed(9)} SOL`;
const balance = async (a: Address): Promise<bigint> => (await rpc.getBalance(a, { commitment: "confirmed" }).send()).value;
const show = async (title: string, vault: Address | null): Promise<void> => {
  console.log(title);
  console.log(`  sender    ${wallet.address}  ${sol(await balance(wallet.address))}`);
  console.log(`  recipient ${recipient}  ${sol(await balance(recipient))}`);
  if (vault) console.log(`  vault     ${vault}  ${sol(await balance(vault))}`);
};

console.log(`cluster: ${chain.cluster}`);
await show("before:", null);

// 1. create: the amount and the rent of the vault account leave the sender's wallet
const nonce = Math.floor(Date.now() / 1000) % 0x1_0000_0000;
const created = await solVault.create({ rpc: chain.rpc, sender: wallet, recipient, nonce, amount, delaySeconds });
console.log(`create : ${await chain.send(wallet, created.instructions)}`);
const state = await solVault.fetch(chain.rpc, created.vault);
if (!state) throw new Error("the vault account was not found after the create");
await show(`in the vault: ${sol(state.amount)} until ${new Date(Number(state.releaseAt) * 1000).toISOString()} (the sender can cancel until then)`, created.vault);

// 2. wait: the program compares against the cluster's clock, so this reads the same clock
for (;;) {
  const now = await getClusterTime(chain.rpc);
  if (vaultStage(state, now) !== "open") break;
  console.log(`wait   : ${state.releaseAt - now} s left on the cluster's clock`);
  await new Promise((r) => setTimeout(r, 5000));
}

// 3. release: anyone can send it after the timer. Here the sender's wallet pays the fee.
console.log(`release: ${await chain.send(wallet, solVault.release({ vault: created.vault, state }).instructions)}`);
console.log(`vault after the release: ${(await solVault.fetch(chain.rpc, created.vault)) === null ? "closed" : "still open"}`);
await show("after: the amount is with the recipient, the rent of the vault is back with the sender", null);
