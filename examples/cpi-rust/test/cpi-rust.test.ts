// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
/**
 * The Rust CPI example against the two vault programs on a test validator on this machine.
 * Real transactions, real signatures. See ../README.md for how the validator is started.
 *
 *   RPC_URL=http://127.0.0.1:8899 EXAMPLE_PROGRAM_ID=<id the example was loaded at>
 *   KEYPAIR_PATH=<test wallet> AUTH_PATH=<upgrade authority of the vault programs on that validator>
 *   node --test test/cpi-rust.test.ts
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import {
  AccountRole, address, createSolanaRpc, generateKeyPairSigner, getAddressEncoder, getProgramDerivedAddress,
  type Address, type Instruction, type TransactionSigner,
} from "@solana/kit";
import {
  PAUSE_SIZE, SYSTEM_PROGRAM_ADDRESS, fetchPause, fetchVault, findPauseAddress, findVaultAddress, getReleaseInstruction, getSetPauseInstruction,
  getVaultRent,
} from "../../../client/src/sol/index.ts";
import {
  MINT_LIST_SIZE, MINT_SIZE, TOKEN_PROGRAM_ADDRESS, fetchTokenVault, findAssociatedTokenAddress, findMintListAddress,
  findTokenStateAddress, getCreateAssociatedTokenAccountIdempotentInstruction, getSetMintCapInstruction, getTokenReleaseInstruction, getTokenStateRent,
} from "../../../client/src/token/index.ts";
import { DEVNET_PROGRAMS, errorText } from "../../../client/src/vault/index.ts";
import { KitDevnetChain } from "../../demo-agent/src/chain.ts";
import { getTransferCheckedInstruction } from "../../demo-agent/src/spl.ts";
import { TEST_MINT_DECIMALS, getTestMintInstructions } from "../../demo-agent/src/test-mint.ts";
import { getSignerFromEnv } from "../../demo-agent/scripts/local-signer.ts";

const url = process.env.RPC_URL ?? "http://127.0.0.1:8899";
const EXAMPLE = address(process.env.EXAMPLE_PROGRAM_ID ?? "");
const SOL_VAULT = DEVNET_PROGRAMS.sol;
const TOKEN_VAULT = DEVNET_PROGRAMS.token;
const chain = new KitDevnetChain(url);
await chain.assertDevnet();
if (chain.cluster !== "local") throw new Error("this test sends transactions: run it against a test validator on this machine");
const rpc = createSolanaRpc(url);
const authority = await getSignerFromEnv("KEYPAIR_PATH");
const listHolder = await getSignerFromEnv("AUTH_PATH");
const recipient = (await generateKeyPairSigner()).address;
const enc = getAddressEncoder();

// ---------------------------------------------------------------- the client side of the example program

const OP = { createSol: 0, cancelSol: 1, createToken: 2, cancelToken: 3, reclaimSol: 4, reclaimToken: 5 } as const;
const ro = (a: Address) => ({ address: a, role: AccountRole.READONLY });
const rw = (a: Address) => ({ address: a, role: AccountRole.WRITABLE });
const signer = (s: TransactionSigner) => ({ address: s.address, role: AccountRole.READONLY_SIGNER, signer: s });

/** escrow = PDA(["ESCR", authority], example program) */
async function findEscrow(who: Address): Promise<readonly [Address, number]> {
  const [escrow, bump] = await getProgramDerivedAddress({ programAddress: EXAMPLE, seeds: [new TextEncoder().encode("ESCR"), enc.encode(who)] });
  return [escrow, bump];
}

/** The vault's own create data, 32 bytes: tag 0, nonce, bump of the vault address, amount, delay, rent. */
function vaultCreateData(p: { nonce: number; bump: number; amount: bigint; delaySeconds: bigint; rent: bigint }): Uint8Array {
  const d = new Uint8Array(32);
  const v = new DataView(d.buffer);
  v.setUint32(1, p.nonce, true);
  d[5] = p.bump;
  v.setBigUint64(8, p.amount, true);
  v.setBigUint64(16, p.delaySeconds, true);
  v.setBigUint64(24, p.rent, true);
  return d;
}

/** Data of a create of the example: [op, escrow bump, 6 bytes padding, the vault's 32 bytes]. */
function createData(op: number, escrowBump: number, inner: Uint8Array): Uint8Array {
  const d = new Uint8Array(8 + 32);
  d[0] = op;
  d[1] = escrowBump;
  d.set(inner, 8);
  return d;
}

async function createSol(p: { who: TransactionSigner; escrowOf?: Address; nonce: number; amount: bigint; delaySeconds?: bigint; vaultProgram?: Address }) {
  const [escrow, escrowBump] = await findEscrow(p.escrowOf ?? p.who.address);
  const [vault, bump] = await findVaultAddress({ programId: SOL_VAULT, sender: escrow, nonce: p.nonce });
  const [pause] = await findPauseAddress({ programId: SOL_VAULT });
  const inner = vaultCreateData({ nonce: p.nonce, bump, amount: p.amount, delaySeconds: p.delaySeconds ?? 300n, rent: await getVaultRent(chain.rpc) });
  const instruction = {
    programAddress: EXAMPLE,
    accounts: [signer(p.who), rw(escrow), rw(vault), ro(recipient), ro(SYSTEM_PROGRAM_ADDRESS), ro(pause), ro(p.vaultProgram ?? SOL_VAULT)],
    data: createData(OP.createSol, escrowBump, inner),
  } as Instruction;
  return { instruction, escrow, vault };
}

/** Cancel, or with `reclaim: true` the reclaim operation: the same accounts. */
async function cancelSol(p: { who: TransactionSigner; vault: Address; reclaim?: boolean }): Promise<Instruction> {
  const [escrow, escrowBump] = await findEscrow(p.who.address);
  const op = p.reclaim ? OP.reclaimSol : OP.cancelSol;
  return { programAddress: EXAMPLE, accounts: [signer(p.who), rw(escrow), rw(p.vault), ro(SOL_VAULT)], data: new Uint8Array([op, escrowBump]) } as Instruction;
}

async function createToken(p: { who: TransactionSigner; mint: Address; nonce: number; amount: bigint; delaySeconds?: bigint }) {
  const [escrow, escrowBump] = await findEscrow(p.who.address);
  const [state, bump] = await findTokenStateAddress({ programId: TOKEN_VAULT, sender: escrow, nonce: p.nonce });
  const [pause] = await findPauseAddress({ programId: TOKEN_VAULT });
  const [mintList] = await findMintListAddress({ programId: TOKEN_VAULT });
  const escrowToken = await findAssociatedTokenAddress({ owner: escrow, mint: p.mint });
  // The vault token account must exist before the create: the associated token account of the state address.
  const vaultToken = await getCreateAssociatedTokenAccountIdempotentInstruction({ payer: p.who, owner: state, mint: p.mint });
  const inner = vaultCreateData({ nonce: p.nonce, bump, amount: p.amount, delaySeconds: p.delaySeconds ?? 300n, rent: await getTokenStateRent(chain.rpc) });
  const instruction = {
    programAddress: EXAMPLE,
    accounts: [
      signer(p.who), rw(escrow), rw(state), ro(recipient), ro(p.mint), rw(escrowToken), rw(vaultToken.tokenAccount),
      ro(SYSTEM_PROGRAM_ADDRESS), ro(TOKEN_PROGRAM_ADDRESS), ro(pause), ro(mintList), ro(TOKEN_VAULT),
    ],
    data: createData(OP.createToken, escrowBump, inner),
  } as Instruction;
  return { instructions: [vaultToken as Instruction, instruction], escrow, escrowToken, state, vaultToken: vaultToken.tokenAccount };
}

async function cancelToken(p: { who: TransactionSigner; mint: Address; state: Address; vaultToken: Address; reclaim?: boolean }): Promise<Instruction> {
  const [escrow, escrowBump] = await findEscrow(p.who.address);
  const escrowToken = await findAssociatedTokenAddress({ owner: escrow, mint: p.mint });
  return {
    programAddress: EXAMPLE,
    accounts: [signer(p.who), rw(escrow), rw(p.state), ro(p.mint), rw(p.vaultToken), rw(escrowToken), ro(TOKEN_PROGRAM_ADDRESS), ro(TOKEN_VAULT)],
    data: new Uint8Array([p.reclaim ? OP.reclaimToken : OP.cancelToken, escrowBump]),
  } as Instruction;
}

// ---------------------------------------------------------------- helpers of the test

const lamports = async (a: Address): Promise<bigint> => BigInt((await rpc.getBalance(a, { commitment: "confirmed" }).send()).value);
const tokens = async (a: Address): Promise<bigint> => BigInt((await rpc.getTokenAccountBalance(a, { commitment: "confirmed" }).send()).value.amount);
const exists = async (a: Address): Promise<boolean> => (await rpc.getAccountInfo(a, { commitment: "confirmed", encoding: "base64" }).send()).value !== null;
const transferSol = (from: TransactionSigner, to: Address, amount: bigint): Instruction => {
  const d = new Uint8Array(12);
  const v = new DataView(d.buffer);
  v.setUint32(0, 2, true);
  v.setBigUint64(4, amount, true);
  return { programAddress: SYSTEM_PROGRAM_ADDRESS, accounts: [{ address: from.address, role: AccountRole.WRITABLE_SIGNER, signer: from }, rw(to)], data: d } as Instruction;
};
/** Sends and expects a refusal whose text matches `want`. */
async function refused(instructions: Instruction[], want: RegExp): Promise<void> {
  let text: string | null = null;
  try { await chain.send(authority, instructions); } catch (e) { text = errorText(e) + String(e); }
  assert.notEqual(text, null, "the transaction was accepted");
  assert.match(text ?? "", want);
}
/** Sends as `who` once the cluster clock passed the release time: retries while the vault answers "too early". */
async function sendAfterTimer(who: TransactionSigner, instructions: Instruction[], delaySeconds: bigint): Promise<void> {
  await new Promise((r) => setTimeout(r, Number(delaySeconds) * 1000));
  for (let i = 0; ; i++) {
    try { await chain.send(who, instructions); return; } catch (e) {
      if (i >= 20 || !/InvalidArgument|invalid program argument/i.test(errorText(e) + String(e))) throw e;
      await new Promise((r) => setTimeout(r, 1000));
    }
  }
}
const TOO_EARLY = /InvalidArgument|invalid program argument/i;
/** A test mint of the wallet, some of it in the escrow's token account. `listed`: with a ceiling of 500 tokens for one vault. */
async function mintFor(seed: string, listed: boolean): Promise<{ mint: Address; escrowToken: Address }> {
  const [escrow] = await findEscrow(authority.address);
  const mintRent = BigInt(await rpc.getMinimumBalanceForRentExemption(BigInt(MINT_SIZE)).send());
  const made = await getTestMintInstructions({ wallet: authority, amount: 5_000n * UNIT, mintRent, seed });
  const escrowAta = await getCreateAssociatedTokenAccountIdempotentInstruction({ payer: authority, owner: escrow, mint: made.mint });
  await chain.send(authority, [
    ...made.instructions, escrowAta as Instruction,
    getTransferCheckedInstruction({ source: made.tokenAccount, mint: made.mint, destination: escrowAta.tokenAccount, authority, amount: 1_000n * UNIT, decimals: TEST_MINT_DECIMALS }),
  ]);
  if (listed) {
    const rentLamports = BigInt(await rpc.getMinimumBalanceForRentExemption(BigInt(MINT_LIST_SIZE)).send());
    await chain.send(listHolder, [await getSetMintCapInstruction({ programId: TOKEN_VAULT, authority: listHolder, mint: made.mint, cap: 500n * UNIT, rentLamports })]);
  }
  return { mint: made.mint, escrowToken: escrowAta.tokenAccount };
}

const UNIT = 10n ** BigInt(TEST_MINT_DECIMALS);
const SOL = 1_000_000_000n;
let nonce = Math.floor(Date.now() / 1000) % 0x1_0000_0000;
const [escrow] = await findEscrow(authority.address);

// ---------------------------------------------------------------- SOL

test("the escrow is funded by an ordinary transfer", async () => {
  await chain.send(authority, [transferSol(authority, escrow, 1n * SOL)]);
  assert.equal(await lamports(escrow), 1n * SOL);
});

let solVaultAddress: Address;
test("SOL: create through CPI locks the amount with the escrow as the sender", async () => {
  const amount = 50_000_000n;
  const rent = await getVaultRent(chain.rpc);
  const c = await createSol({ who: authority, nonce: ++nonce, amount });
  await chain.send(authority, [c.instruction]);
  solVaultAddress = c.vault;
  const vault = await fetchVault(chain.rpc, SOL_VAULT, c.vault);
  assert.ok(vault, "no vault at the address");
  assert.equal(vault.sender, escrow);
  assert.equal(vault.recipient, recipient);
  assert.equal(vault.amount, amount);
  assert.equal(await lamports(c.vault), amount + rent);
  assert.equal(await lamports(escrow), 1n * SOL - amount - rent);
});

test("SOL: cancel through CPI closes the vault and the escrow has everything back", async () => {
  await chain.send(authority, [await cancelSol({ who: authority, vault: solVaultAddress })]);
  assert.equal(await fetchVault(chain.rpc, SOL_VAULT, solVaultAddress), null);
  assert.equal(await lamports(escrow), 1n * SOL);
});

test("SOL: a create above the ceiling of 5 SOL is refused by the vault with Custom(3)", async () => {
  const c = await createSol({ who: authority, nonce: ++nonce, amount: 5n * SOL + 1n });
  await refused([c.instruction], /Custom\D{0,12}3\b/);
  assert.equal(await exists(c.vault), false);
  assert.equal(await lamports(escrow), 1n * SOL);
});

test("refused: another signer cannot use this authority's escrow, and another callee is not called", async () => {
  const other = await generateKeyPairSigner();
  const asOther = await createSol({ who: other, escrowOf: authority.address, nonce: ++nonce, amount: 50_000_000n });
  await refused([asOther.instruction], /InvalidSeeds|Provided seeds do not result in a valid address/);
  const otherCallee = await createSol({ who: authority, nonce: ++nonce, amount: 50_000_000n, vaultProgram: TOKEN_PROGRAM_ADDRESS });
  await refused([otherCallee.instruction], /IncorrectProgramId/);
  assert.equal(await lamports(escrow), 1n * SOL);
});

test("SOL: after the timer a wallet that is not the sender sends release; the recipient has the amount, the escrow the rent", async () => {
  const amount = 50_000_000n;
  const before = await lamports(escrow);
  const c = await createSol({ who: authority, nonce: ++nonce, amount, delaySeconds: 2n });
  await chain.send(authority, [c.instruction]);
  // Release takes no signature of the sender: no CPI, the fee payer here is the second test wallet.
  await sendAfterTimer(listHolder, [getReleaseInstruction({ programId: SOL_VAULT, vault: c.vault, recipient, sender: escrow })], 2n);
  assert.equal(await fetchVault(chain.rpc, SOL_VAULT, c.vault), null);
  assert.equal(await lamports(recipient), amount);
  assert.equal(await lamports(escrow), before - amount);
});

test("SOL: reclaim through CPI before its time is refused by the vault, and the vault stays", async () => {
  const before = await lamports(escrow);
  const c = await createSol({ who: authority, nonce: ++nonce, amount: 50_000_000n });
  await chain.send(authority, [c.instruction]);
  await refused([await cancelSol({ who: authority, vault: c.vault, reclaim: true })], TOO_EARLY);
  assert.ok(await fetchVault(chain.rpc, SOL_VAULT, c.vault), "the vault is gone");
  await chain.send(authority, [await cancelSol({ who: authority, vault: c.vault })]);
  assert.equal(await lamports(escrow), before);
});

// ---------------------------------------------------------------- token

let listed: { mint: Address; escrowToken: Address };
let tokenVault: { state: Address; vaultToken: Address };
test("token: create through CPI moves the tokens out of the escrow's token account", async () => {
  listed = await mintFor("cpi-rust-listed", true);
  const amount = 25n * UNIT;
  const before = await lamports(escrow);
  const c = await createToken({ who: authority, mint: listed.mint, nonce: ++nonce, amount });
  await chain.send(authority, c.instructions);
  tokenVault = { state: c.state, vaultToken: c.vaultToken };
  const state = await fetchTokenVault(chain.rpc, TOKEN_VAULT, c.state);
  assert.ok(state, "no state at the address");
  assert.equal(state.sender, escrow);
  assert.equal(state.recipient, recipient);
  assert.equal(state.mint, listed.mint);
  assert.equal(state.amount, amount);
  assert.equal(await tokens(c.vaultToken), amount);
  assert.equal(await tokens(listed.escrowToken), 1_000n * UNIT - amount);
  assert.equal(await lamports(escrow), before - (await getTokenStateRent(chain.rpc)));
});

test("token: cancel through CPI returns the tokens and both rents to the escrow", async () => {
  const before = await lamports(escrow);
  const vaultTokenRent = await lamports(tokenVault.vaultToken);
  await chain.send(authority, [await cancelToken({ who: authority, mint: listed.mint, ...tokenVault })]);
  assert.equal(await fetchTokenVault(chain.rpc, TOKEN_VAULT, tokenVault.state), null);
  assert.equal(await exists(tokenVault.vaultToken), false);
  assert.equal(await tokens(listed.escrowToken), 1_000n * UNIT);
  // The state rent the escrow paid, and the rent of the vault token account the wallet paid: both go to the sender.
  assert.equal(await lamports(escrow), before + (await getTokenStateRent(chain.rpc)) + vaultTokenRent);
});

test("token: above the mint's ceiling is Custom(3), and a mint that is not on the list is Custom(100)", async () => {
  const above = await createToken({ who: authority, mint: listed.mint, nonce: ++nonce, amount: 500n * UNIT + 1n });
  await refused(above.instructions, /Custom\D{0,12}3\b/);
  const unlisted = await mintFor("cpi-rust-unlisted", false);
  const c = await createToken({ who: authority, mint: unlisted.mint, nonce: ++nonce, amount: 25n * UNIT });
  await refused(c.instructions, /Custom\D{0,12}100\b/);
  assert.equal(await tokens(unlisted.escrowToken), 1_000n * UNIT);
  assert.equal(await tokens(listed.escrowToken), 1_000n * UNIT);
});

test("token: after the timer a wallet that is not the sender sends release; the recipient has the tokens, the escrow both rents", async () => {
  const amount = 25n * UNIT;
  const recipientAta = await getCreateAssociatedTokenAccountIdempotentInstruction({ payer: authority, owner: recipient, mint: listed.mint });
  const c = await createToken({ who: authority, mint: listed.mint, nonce: ++nonce, amount, delaySeconds: 2n });
  const before = await lamports(escrow);
  // The recipient token account must exist at release time: the wallet makes it with the create.
  await chain.send(authority, [...c.instructions, recipientAta as Instruction]);
  const vaultTokenRent = await lamports(c.vaultToken);
  await sendAfterTimer(listHolder, [getTokenReleaseInstruction({
    programId: TOKEN_VAULT, state: c.state, mint: listed.mint, vaultTokenAccount: c.vaultToken, recipientTokenAccount: recipientAta.tokenAccount, sender: escrow,
  })], 2n);
  assert.equal(await fetchTokenVault(chain.rpc, TOKEN_VAULT, c.state), null);
  assert.equal(await tokens(recipientAta.tokenAccount), amount);
  assert.equal(await tokens(listed.escrowToken), 1_000n * UNIT - amount);
  assert.equal(await lamports(escrow), before + vaultTokenRent);
});

test("token: reclaim through CPI before its time is refused by the vault, and the vault stays", async () => {
  const c = await createToken({ who: authority, mint: listed.mint, nonce: ++nonce, amount: 25n * UNIT });
  await chain.send(authority, c.instructions);
  await refused([await cancelToken({ who: authority, mint: listed.mint, state: c.state, vaultToken: c.vaultToken, reclaim: true })], TOO_EARLY);
  assert.ok(await fetchTokenVault(chain.rpc, TOKEN_VAULT, c.state), "the vault is gone");
  await chain.send(authority, [await cancelToken({ who: authority, mint: listed.mint, state: c.state, vaultToken: c.vaultToken })]);
  assert.equal(await tokens(listed.escrowToken), 975n * UNIT);
});

// ---------------------------------------------------------------- pause

test("pause: a create through CPI is refused with Custom(2) for SOL and for a token, a cancel still works, creates work again after the resume", async () => {
  const pauseRent = BigInt(await rpc.getMinimumBalanceForRentExemption(BigInt(PAUSE_SIZE)).send());
  const setPause = async (paused: boolean) => {
    for (const programId of [SOL_VAULT, TOKEN_VAULT]) {
      await chain.send(listHolder, [await getSetPauseInstruction({ programId, signer: listHolder, paused, rentLamports: pauseRent })]);
    }
  };
  const before = await lamports(escrow);
  const held = await createSol({ who: authority, nonce: ++nonce, amount: 50_000_000n });
  await chain.send(authority, [held.instruction]);
  await setPause(true);
  try {
    assert.equal((await fetchPause(chain.rpc, SOL_VAULT)).paused, true);
    const sol = await createSol({ who: authority, nonce: ++nonce, amount: 50_000_000n });
    await refused([sol.instruction], /Custom\D{0,12}2\b/);
    assert.equal(await exists(sol.vault), false);
    const token = await createToken({ who: authority, mint: listed.mint, nonce: ++nonce, amount: 25n * UNIT });
    await refused(token.instructions, /Custom\D{0,12}2\b/);
    assert.equal(await tokens(listed.escrowToken), 975n * UNIT);
    // The pause stops new creates only: the vault made before it is cancelled through CPI as usual.
    await chain.send(authority, [await cancelSol({ who: authority, vault: held.vault })]);
    assert.equal(await lamports(escrow), before);
  } finally {
    await setPause(false);
  }
  assert.equal((await fetchPause(chain.rpc, SOL_VAULT)).paused, false);
  const again = await createSol({ who: authority, nonce: ++nonce, amount: 50_000_000n });
  await chain.send(authority, [again.instruction]);
  await chain.send(authority, [await cancelSol({ who: authority, vault: again.vault })]);
  assert.equal(await lamports(escrow), before);
});
