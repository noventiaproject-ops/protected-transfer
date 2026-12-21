// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
/**
 * Test set-up only: puts mints on the token program's list by writing the list account straight into LiteSVM,
 * the way these tests write mints and token accounts. The SetMintCap instruction itself, and who may sign it,
 * is tested in program/tests/src/bin/token.rs and in vault-client.test.ts.
 */
import { getAddressEncoder, lamports, type Address } from "@solana/kit";
import { findMintListAddress, MINT_LIST_MAGIC, MINT_LIST_SIZE, MINT_LIST_SLOTS } from "../../src/token/index.ts";

/** The part of LiteSVM this set-up uses, by shape, so every package's own copy of litesvm fits. */
interface Svm {
  getAccount(a: Address): { exists: boolean; data?: Uint8Array; programAddress?: Address };
  setAccount(a: { address: Address; lamports: ReturnType<typeof lamports>; data: Uint8Array; programAddress: Address; executable: boolean; space: bigint }): unknown;
  minimumBalanceForRentExemption(n: bigint): bigint | number;
}

/** The ceiling the tests list a mint with: 1,000,000 tokens at 6 decimals, above every amount they lock. */
export const TEST_MINT_CAP = 1_000_000_000_000n;

/** Returns `list(svm, mint, cap?)`: adds the mint to the list of `programId`, or replaces its ceiling. */
export async function mintLister(programId: Address): Promise<(svm: Svm, mint: Address, cap?: bigint) => void> {
  const [at] = await findMintListAddress({ programId });
  const enc = getAddressEncoder();
  return (svm, mint, cap = TEST_MINT_CAP) => {
    const have = svm.getAccount(at);
    const data = new Uint8Array(MINT_LIST_SIZE);
    if (have.exists && have.programAddress === programId && have.data?.length === MINT_LIST_SIZE) data.set(have.data);
    data.set(MINT_LIST_MAGIC, 0);
    const dv = new DataView(data.buffer);
    const key = enc.encode(mint);
    const same = (o: number) => key.every((b, i) => data[o + i] === b);
    let slot = -1;
    for (let i = 0; i < MINT_LIST_SLOTS; i++) if (dv.getBigUint64(16 + 40 * i + 32, true) !== 0n && same(16 + 40 * i)) slot = i;
    for (let i = 0; slot < 0 && i < MINT_LIST_SLOTS; i++) if (dv.getBigUint64(16 + 40 * i + 32, true) === 0n) slot = i;
    if (slot < 0) throw new Error("the test mint list is full");
    data.set(key, 16 + 40 * slot);
    dv.setBigUint64(16 + 40 * slot + 32, cap, true);
    svm.setAccount({ address: at, lamports: lamports(BigInt(svm.minimumBalanceForRentExemption(BigInt(MINT_LIST_SIZE)))), data, programAddress: programId, executable: false, space: BigInt(MINT_LIST_SIZE) });
  };
}
