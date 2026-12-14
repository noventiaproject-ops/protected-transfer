// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
/**
 * A signer module for tests. It holds no key: it "signs" with 64 fixed bytes, which only a chain with signature
 * verification off accepts (LiteSVM in these tests). The address is a fixed test address nobody has a key for.
 */
import { getAddressDecoder, type SignatureBytes, type TransactionSigner } from "@solana/kit";

export const TEST_SIGNER_ADDRESS = getAddressDecoder().decode(new Uint8Array(32).fill(0x11));

export async function getSigner(): Promise<TransactionSigner> {
  return {
    address: TEST_SIGNER_ADDRESS,
    signTransactions: async (txs) => txs.map(() => ({ [TEST_SIGNER_ADDRESS]: new Uint8Array(64).fill(7) as SignatureBytes })),
  };
}
