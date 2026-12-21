// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
/**
 * Reclaim through CPI, in LiteSVM. Reclaim opens 7 days after the release time, and a test validator keeps
 * real time, so this one test file runs the compiled programs in LiteSVM and moves the clock there.
 * Signature verification is off, every address is a fixed test address nobody has a key for, and no keypair
 * is created.
 *
 *   EXAMPLE_SO=<vault_cpi_example.so>   default target/deploy/vault_cpi_example.so
 *   VAULT_SO, TOKEN_VAULT_SO            default ../../program/build/
 *   node --test test/reclaim.test.ts
 */
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import {
  AccountRole, appendTransactionMessageInstructions, compileTransaction, createTransactionMessage, getAddressDecoder, getAddressEncoder,
  getProgramDerivedAddress, lamports, pipe, setTransactionMessageFeePayer, setTransactionMessageLifetimeUsingBlockhash,
  type Address, type Blockhash, type Instruction, type SignatureBytes,
} from "@solana/kit";
import { Clock, FailedTransactionMetadata, LiteSVM } from "litesvm";
import { RECLAIM_DELAY_SECONDS, SYSTEM_PROGRAM_ADDRESS, decodeVault, findPauseAddress, findVaultAddress, VAULT_SIZE } from "../../../client/src/sol/index.ts";
import { TOKEN_PROGRAM_ADDRESS, TOKEN_STATE_SIZE, findAssociatedTokenAddress, findMintListAddress, findTokenStateAddress } from "../../../client/src/token/index.ts";
import { DEVNET_PROGRAMS } from "../../../client/src/vault/index.ts";
import { mintLister } from "../../../client/test/fixtures/mint-list.ts";

const file = (env: string, rel: string) => readFileSync(process.env[env] ?? fileURLToPath(new URL(rel, import.meta.url)));
const SOL_VAULT = DEVNET_PROGRAMS.sol;
const TOKEN_VAULT = DEVNET_PROGRAMS.token;
const enc = getAddressEncoder();
const testAddr = (b: number) => getAddressDecoder().decode(new Uint8Array(32).fill(b));
const EXAMPLE = testAddr(0x77), AUTHORITY = testAddr(0x11), RECIPIENT = testAddr(0x22), MINT = testAddr(0x44);
const SOL = 1_000_000_000n, T0 = 1_800_000_000n, DELAY = 300n;
const OP = { createSol: 0, cancelSol: 1, createToken: 2, cancelToken: 3, reclaimSol: 4, reclaimToken: 5 } as const;
const ro = (a: Address) => ({ address: a, role: AccountRole.READONLY });
const rw = (a: Address) => ({ address: a, role: AccountRole.WRITABLE });
const signs = (a: Address) => ({ address: a, role: AccountRole.READONLY_SIGNER });
const [ESCROW, ESCROW_BUMP] = await getProgramDerivedAddress({ programAddress: EXAMPLE, seeds: [new TextEncoder().encode("ESCR"), enc.encode(AUTHORITY)] });
const listMint = await mintLister(TOKEN_VAULT);

function chain() {
  const svm = new LiteSVM().withSigverify(false);
  svm.addProgram(SOL_VAULT, file("VAULT_SO", "../../../program/build/protected_transfer.so"));
  svm.addProgram(TOKEN_VAULT, file("TOKEN_VAULT_SO", "../../../program/build/protected_transfer_token.so"));
  svm.addProgram(EXAMPLE, file("EXAMPLE_SO", "../target/deploy/vault_cpi_example.so"));
  const setTime = (t: bigint) => { const k = svm.getClock(); svm.setClock(new Clock(k.slot, k.epochStartTimestamp, k.epoch, k.leaderScheduleEpoch, t)); };
  setTime(T0);
  const rent = (n: number) => BigInt(svm.minimumBalanceForRentExemption(BigInt(n)));
  const set = (address: Address, owner: Address, data: Uint8Array, l?: bigint) =>
    svm.setAccount({ address, lamports: lamports(l ?? rent(data.length)), data, programAddress: owner, executable: false, space: BigInt(data.length) });
  set(AUTHORITY, SYSTEM_PROGRAM_ADDRESS, new Uint8Array(), 10n * SOL);
  set(ESCROW, SYSTEM_PROGRAM_ADDRESS, new Uint8Array(), 1n * SOL);
  /** Sends one instruction of the example with the authority as fee payer. Returns the error text, or null. */
  const send = (instruction: Instruction): string | null => {
    const message = pipe(
      createTransactionMessage({ version: 0 }),
      (m) => setTransactionMessageFeePayer(AUTHORITY, m),
      (m) => setTransactionMessageLifetimeUsingBlockhash({ blockhash: svm.latestBlockhash() as Blockhash, lastValidBlockHeight: 1000n }, m),
      (m) => appendTransactionMessageInstructions([instruction], m),
    );
    const tx = compileTransaction(message);
    const res = svm.sendTransaction({ ...tx, signatures: { [AUTHORITY]: new Uint8Array(64).fill(7) as SignatureBytes } } as typeof tx);
    svm.expireBlockhash();
    return res instanceof FailedTransactionMetadata ? String(res.err()) + " " + res.meta().logs().join(" | ") : null;
  };
  const balance = (a: Address) => BigInt(svm.getBalance(a) ?? 0n);
  const data = (a: Address) => { const acc = svm.getAccount(a); return acc.exists && acc.lamports > 0n ? acc.data : null; };
  const tokenAccount = (at: Address, owner: Address, amount: bigint) => {
    const d = new Uint8Array(165);
    d.set(enc.encode(MINT), 0); d.set(enc.encode(owner), 32);
    new DataView(d.buffer).setBigUint64(64, amount, true);
    d[108] = 1;
    set(at, TOKEN_PROGRAM_ADDRESS, d);
  };
  const tokens = (at: Address) => { const d = data(at); return d && d.length === 165 ? new DataView(d.buffer, d.byteOffset).getBigUint64(64, true) : null; };
  return { svm, setTime, rent, set, send, balance, data, tokenAccount, tokens };
}

/** [op, escrow bump, 6 bytes padding, the vault's 32 bytes: tag 0, nonce, bump, amount, delay, rent]. */
function createData(op: number, p: { nonce: number; bump: number; amount: bigint; rent: bigint }): Uint8Array {
  const d = new Uint8Array(40);
  const v = new DataView(d.buffer);
  d[0] = op; d[1] = ESCROW_BUMP;
  v.setUint32(9, p.nonce, true);
  d[13] = p.bump;
  v.setBigUint64(16, p.amount, true);
  v.setBigUint64(24, DELAY, true);
  v.setBigUint64(32, p.rent, true);
  return d;
}

test("SOL: reclaim through CPI is refused until 7 days after the release time, then returns everything to the escrow", async () => {
  const c = chain();
  const amount = 50_000_000n;
  const [vault, bump] = await findVaultAddress({ programId: SOL_VAULT, sender: ESCROW, nonce: 1 });
  const [pause] = await findPauseAddress({ programId: SOL_VAULT });
  const create = { programAddress: EXAMPLE, accounts: [signs(AUTHORITY), rw(ESCROW), rw(vault), ro(RECIPIENT), ro(SYSTEM_PROGRAM_ADDRESS), ro(pause), ro(SOL_VAULT)], data: createData(OP.createSol, { nonce: 1, bump, amount, rent: c.rent(VAULT_SIZE) }) } as Instruction;
  assert.equal(c.send(create), null);
  const stored = decodeVault(c.data(vault)!);
  assert.ok(stored, "no vault at the address");
  assert.equal(stored.sender, ESCROW);
  assert.equal(c.balance(ESCROW), 1n * SOL - amount - c.rent(VAULT_SIZE));

  const reclaim = { programAddress: EXAMPLE, accounts: [signs(AUTHORITY), rw(ESCROW), rw(vault), ro(SOL_VAULT)], data: new Uint8Array([OP.reclaimSol, ESCROW_BUMP]) } as Instruction;
  const opens = stored.releaseAt + RECLAIM_DELAY_SECONDS;
  c.setTime(opens - 1n);
  assert.match(c.send(reclaim) ?? "accepted", /InvalidArgument|invalid program argument/i);
  assert.ok(c.data(vault), "the vault is gone");
  c.setTime(opens);
  assert.equal(c.send(reclaim), null);
  assert.equal(c.data(vault), null);
  assert.equal(c.balance(ESCROW), 1n * SOL);
  assert.equal(c.balance(RECIPIENT), 0n);
});

test("token: reclaim through CPI after 7 days returns the tokens and both rents to the escrow", async () => {
  const c = chain();
  const amount = 25_000_000n;
  // a classic mint with 6 decimals and no freeze authority, on the program's list
  const mint = new Uint8Array(82);
  mint[0] = 1; mint.set(enc.encode(testAddr(0x99)), 4);
  new DataView(mint.buffer).setBigUint64(36, 1_000_000_000_000n, true);
  mint[44] = 6; mint[45] = 1;
  c.set(MINT, TOKEN_PROGRAM_ADDRESS, mint);
  listMint(c.svm, MINT);
  const [state, bump] = await findTokenStateAddress({ programId: TOKEN_VAULT, sender: ESCROW, nonce: 1 });
  const [pause] = await findPauseAddress({ programId: TOKEN_VAULT });
  const [mintList] = await findMintListAddress({ programId: TOKEN_VAULT });
  const escrowToken = await findAssociatedTokenAddress({ owner: ESCROW, mint: MINT });
  const vaultToken = await findAssociatedTokenAddress({ owner: state, mint: MINT });
  c.tokenAccount(escrowToken, ESCROW, 100_000_000n);
  c.tokenAccount(vaultToken, state, 0n);
  const vaultTokenRent = c.balance(vaultToken);

  const create = {
    programAddress: EXAMPLE,
    accounts: [signs(AUTHORITY), rw(ESCROW), rw(state), ro(RECIPIENT), ro(MINT), rw(escrowToken), rw(vaultToken), ro(SYSTEM_PROGRAM_ADDRESS), ro(TOKEN_PROGRAM_ADDRESS), ro(pause), ro(mintList), ro(TOKEN_VAULT)],
    data: createData(OP.createToken, { nonce: 1, bump, amount, rent: c.rent(TOKEN_STATE_SIZE) }),
  } as Instruction;
  assert.equal(c.send(create), null);
  assert.equal(c.tokens(vaultToken), amount);
  assert.equal(c.balance(ESCROW), 1n * SOL - c.rent(TOKEN_STATE_SIZE));

  const reclaim = {
    programAddress: EXAMPLE,
    accounts: [signs(AUTHORITY), rw(ESCROW), rw(state), ro(MINT), rw(vaultToken), rw(escrowToken), ro(TOKEN_PROGRAM_ADDRESS), ro(TOKEN_VAULT)],
    data: new Uint8Array([OP.reclaimToken, ESCROW_BUMP]),
  } as Instruction;
  c.setTime(T0 + DELAY + RECLAIM_DELAY_SECONDS - 1n);
  assert.match(c.send(reclaim) ?? "accepted", /InvalidArgument|invalid program argument/i);
  assert.equal(c.tokens(vaultToken), amount);
  c.setTime(T0 + DELAY + RECLAIM_DELAY_SECONDS);
  assert.equal(c.send(reclaim), null);
  assert.equal(c.data(state), null);
  assert.equal(c.data(vaultToken), null);
  assert.equal(c.tokens(escrowToken), 100_000_000n);
  assert.equal(c.balance(ESCROW), 1n * SOL + vaultTokenRent);
});
