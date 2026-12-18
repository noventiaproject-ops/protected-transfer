// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
/**
 * The direct payment of an allowed recipient: one System Program transfer from the payer, built on this machine.
 * No vault and no cancel window. SOL only.
 */
import {
  AccountRole, appendTransactionMessageInstructions, compileTransaction, createTransactionMessage, getBase64EncodedWireTransaction, getBase64Encoder, pipe,
  setTransactionMessageFeePayer, setTransactionMessageLifetimeUsingBlockhash, type Address, type Instruction,
} from "@solana/kit";
import { SYSTEM_PROGRAM } from "./inspect.ts";

/** The unsigned wire bytes of a transfer of `lamports` from `payer` to `recipient`. */
export function directTransferWire(p: { payer: Address; recipient: Address; lamports: bigint; blockhash: string }): Uint8Array {
  if (p.lamports <= 0n || p.lamports > 0xffff_ffff_ffff_ffffn) throw new RangeError("the amount must be a u64 above 0");
  const data = new Uint8Array(12);
  const view = new DataView(data.buffer);
  view.setUint32(0, 2, true); // System Program: Transfer
  view.setBigUint64(4, p.lamports, true);
  const transfer: Instruction = {
    programAddress: SYSTEM_PROGRAM,
    accounts: [{ address: p.payer, role: AccountRole.WRITABLE_SIGNER }, { address: p.recipient, role: AccountRole.WRITABLE }],
    data,
  };
  const message = pipe(
    createTransactionMessage({ version: "legacy" }),
    (m) => setTransactionMessageFeePayer(p.payer, m),
    (m) => setTransactionMessageLifetimeUsingBlockhash({ blockhash: p.blockhash as never, lastValidBlockHeight: 0n }, m),
    (m) => appendTransactionMessageInstructions([transfer], m),
  );
  return Uint8Array.from(getBase64Encoder().encode(getBase64EncodedWireTransaction(compileTransaction(message) as never)));
}
