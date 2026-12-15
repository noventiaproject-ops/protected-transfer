// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
/**
 * Create by a delegate (op 4) on a test validator on your machine: an owner approves a delegate for an amount of
 * a test token, the delegate creates a token vault from the owner's token account, and the owner cancels it.
 *
 *   RPC_URL=http://127.0.0.1:8899 KEYPAIR_PATH=<owner wallet file> DELEGATE_KEYPAIR_PATH=<delegate wallet file> \
 *     RECIPIENT=<any other address> node scripts/delegate-create.ts
 *
 * Both wallet files are yours, made with solana-keygen for this validator; both need test SOL (solana airdrop).
 * The script makes the owner's test token when it is missing (scripts/make-test-mint.ts does the same).
 * What it shows: the vault records the owner as its sender, so the cancel and every refund are the owner's,
 * and the delegate holds no right over the vault after the create.
 */
import { AccountRole, address, createSolanaRpc, type Address, type Instruction, type TransactionSigner } from "@solana/kit";
import {
  MINT_SIZE, TOKEN_PROGRAM_ADDRESS, fetchTokenVault, findAssociatedTokenAddress, getCreateVaultTokenAccountInstruction,
  getTokenCancelInstruction, getTokenCreateDelegatedInstruction, getTokenStateRent,
} from "../../../client/src/token/index.ts";
import { DEVNET_PROGRAMS } from "../../../client/src/vault/index.ts";
import { KitDevnetChain } from "../src/chain.ts";
import { formatUiAmount, parseUiAmount } from "../src/spl.ts";
import { TEST_MINT_DECIMALS, findTestMintAddress, getTestMintInstructions } from "../src/test-mint.ts";
import { getSignerFromEnv } from "./local-signer.ts";

for (const name of ["KEYPAIR_PATH", "DELEGATE_KEYPAIR_PATH", "RECIPIENT"]) {
  if (!process.env[name]) { console.error(`Set ${name}. The comment at the top of this file shows the whole command.`); process.exit(2); }
}
const url = process.env.RPC_URL ?? "http://127.0.0.1:8899";
const chain = new KitDevnetChain(url);
try {
  await chain.assertDevnet();
} catch (e) {
  console.error(`${url} did not answer as devnet or as a test validator on this machine: ${e instanceof Error ? e.message : e}`);
  process.exit(1);
}
const rpc = createSolanaRpc(url);
const owner = await getSignerFromEnv("KEYPAIR_PATH");
const delegate = await getSignerFromEnv("DELEGATE_KEYPAIR_PATH");
const recipient = address(process.env.RECIPIENT!);
if (owner.address === delegate.address) { console.error("KEYPAIR_PATH and DELEGATE_KEYPAIR_PATH name the same wallet. The delegate is a second wallet."); process.exit(2); }
const programId = DEVNET_PROGRAMS.token;
const amount = parseUiAmount("25", TEST_MINT_DECIMALS);
const approved = parseUiAmount("100", TEST_MINT_DECIMALS);
const ui = (raw: bigint): string => formatUiAmount(raw, TEST_MINT_DECIMALS);

/** SPL Token Approve (4): the owner lets `delegate` move up to `amount` from `source`. */
const approve = (source: Address, to: Address, by: TransactionSigner, max: bigint): Instruction => {
  const data = new Uint8Array(9);
  data[0] = 4;
  new DataView(data.buffer).setBigUint64(1, max, true);
  return { programAddress: TOKEN_PROGRAM_ADDRESS, data, accounts: [{ address: source, role: AccountRole.WRITABLE }, { address: to, role: AccountRole.READONLY }, { address: by.address, role: AccountRole.READONLY_SIGNER, signer: by }] } as Instruction;
};
/** SPL Token Revoke (5): the owner ends the delegation on `source`. */
const revoke = (source: Address, by: TransactionSigner): Instruction =>
  ({ programAddress: TOKEN_PROGRAM_ADDRESS, data: new Uint8Array([5]), accounts: [{ address: source, role: AccountRole.WRITABLE }, { address: by.address, role: AccountRole.READONLY_SIGNER, signer: by }] }) as Instruction;

const tokens = async (account: Address): Promise<bigint> => {
  const { value } = await rpc.getAccountInfo(account, { encoding: "base64", commitment: "confirmed" }).send();
  if (!value) return 0n;
  const d = Buffer.from(value.data[0], "base64");
  return d.length >= 72 ? d.readBigUInt64LE(64) : 0n;
};
const lamports = async (a: Address): Promise<bigint> => (await rpc.getBalance(a, { commitment: "confirmed" }).send()).value;

// 0. the owner's test token
const mint = await findTestMintAddress(owner.address);
const ownerTokenAccount = await findAssociatedTokenAddress({ owner: owner.address, mint });
const { value: mintInfo } = await rpc.getAccountInfo(mint, { encoding: "base64" }).send();
if (mintInfo === null || (await tokens(ownerTokenAccount)) < amount) {
  const built = await getTestMintInstructions({ wallet: owner, amount: parseUiAmount("5000", TEST_MINT_DECIMALS), mintExists: mintInfo !== null, mintRent: BigInt(await rpc.getMinimumBalanceForRentExemption(BigInt(MINT_SIZE)).send()) });
  console.log(`test token : ${await chain.send(owner, built.instructions)} (mint ${mint})`);
}
const show = async (title: string, vaultTokenAccount: Address | null): Promise<void> => {
  console.log(title);
  console.log(`  owner    ${owner.address}  ${ui(await tokens(ownerTokenAccount))} tokens, ${await lamports(owner.address)} lamports`);
  console.log(`  delegate ${delegate.address}  ${await lamports(delegate.address)} lamports`);
  if (vaultTokenAccount) console.log(`  vault token account ${vaultTokenAccount}  ${ui(await tokens(vaultTokenAccount))} tokens`);
};
console.log(`cluster: ${chain.cluster}, mint ${mint}`);
await show("before:", null);

// 1. the owner approves the delegate for 100 tokens on the owner's token account
console.log(`approve    : ${await chain.send(owner, [approve(ownerTokenAccount, delegate.address, owner, approved)])} (owner signs, up to ${ui(approved)} tokens)`);

// 2. the delegate signs the create and pays its fee and the rent of the vault. The owner does not sign.
const nonce = Math.floor(Date.now() / 1000) % 0x1_0000_0000;
const vaultTokenAccountIx = await getCreateVaultTokenAccountInstruction({ programId, payer: delegate, sender: owner.address, nonce, mint });
const create = await getTokenCreateDelegatedInstruction({
  programId, authority: delegate, owner: owner.address, recipient, mint, ownerTokenAccount, nonce, amount, delaySeconds: 300n,
  rentLamports: await getTokenStateRent(chain.rpc),
});
console.log(`create     : ${await chain.send(delegate, [vaultTokenAccountIx, create])} (delegate signs, ${ui(amount)} tokens for 300 s)`);
const state = await fetchTokenVault(chain.rpc, programId, create.state);
if (!state) throw new Error("the vault state account was not found after the create");
console.log(`vault      : ${create.state}`);
console.log(`  recorded sender ${state.sender} (${state.sender === owner.address ? "the owner" : "NOT the owner"}), recipient ${state.recipient}, amount ${ui(state.amount)}`);
await show("in the vault:", state.vaultTokenAccount);

// 3. the owner cancels: the tokens return to the owner's token account, the rent the delegate paid goes to the owner
const cancel = getTokenCancelInstruction({ programId, state: create.state, mint, vaultTokenAccount: state.vaultTokenAccount, sender: owner, senderTokenAccount: ownerTokenAccount });
console.log(`cancel     : ${await chain.send(owner, [cancel])} (owner signs)`);
console.log(`vault after the cancel: ${(await fetchTokenVault(chain.rpc, programId, create.state)) === null ? "closed" : "still open"}`);

// 4. the owner ends the delegation
console.log(`revoke     : ${await chain.send(owner, [revoke(ownerTokenAccount, owner)])} (owner signs)`);
await show("after: the tokens are back with the owner, and so is the rent of the vault", null);
if (state.sender !== owner.address) process.exitCode = 1;
