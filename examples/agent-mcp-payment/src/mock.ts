// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
/**
 * A stand-in for the Noventia MCP server, for trying the example with no key (`--mock-check`). It makes no request:
 * no recipient is checked and nothing is read from a cluster. The verdict is made up on this machine, and the
 * create of the SOL vault is built here with the vault client of this repository. The agent then reads that
 * transaction the same way it reads one from the live server. Use it to see the path; it is not a check.
 */
import {
  appendTransactionMessageInstructions, compileTransaction, createTransactionMessage, getBase64EncodedWireTransaction, pipe,
  setTransactionMessageFeePayer, setTransactionMessageLifetimeUsingBlockhash, type Address,
} from "@solana/kit";
import { getCreateInstruction } from "../../../client/src/sol/index.ts";
import type { McpClient } from "./mcp.ts";

export type MockDecision = "allow" | "review" | "block";
export const MOCK_DECISIONS: readonly string[] = ["allow", "review", "block"];
/** The label every answer of the mock carries. */
export const MOCK_CHECK_NOTE = "MOCK CHECK: no request was made to Noventia. This answer is made up on this machine and says nothing about the recipient.";
/** The rent-exempt minimum of the 96 bytes of a SOL vault. The live server reads it from the cluster. */
const VAULT_RENT_LAMPORTS = 1_559_040n;
/** No blockhash is read, so the transaction of a mock run cannot be sent. */
const PLACEHOLDER_BLOCKHASH = "11111111111111111111111111111111";

export function mockMcpClient(o: { decision: MockDecision; solProgram: Address; nonce?: number }): McpClient {
  if (!MOCK_DECISIONS.includes(o.decision)) throw new Error("the mock decision must be allow, review or block");
  return {
    tools: () => Promise.resolve(["prepare_protected_payment"]),
    async call(tool, args) {
      if (tool !== "prepare_protected_payment") throw new Error(`${tool}: the mock answers prepare_protected_payment only`);
      if (args["mint"] !== undefined) throw new Error("the mock builds a SOL payment only");
      const verdict = { decision: o.decision, complete: true, reasons: [{ code: "mock_check", decision: o.decision, text: MOCK_CHECK_NOTE }] };
      const text = `${o.decision} (mock_check)\n${MOCK_CHECK_NOTE}`;
      if (o.decision === "block") return { text, data: { cluster: "devnet", mock: true, verdict, prepared: false, vault: null, transaction: null } };
      const payer = args["payer"] as Address;
      const recipient = args["recipient"] as Address;
      const create = await getCreateInstruction({
        programId: o.solProgram, sender: payer, recipient, nonce: o.nonce ?? Math.floor(Date.now() / 1000) % 0x1_0000_0000,
        amount: BigInt(String(args["amount"])), delaySeconds: BigInt(Number(args["timer_seconds"])), rentLamports: VAULT_RENT_LAMPORTS,
      });
      const message = pipe(
        createTransactionMessage({ version: "legacy" }),
        (m) => setTransactionMessageFeePayer(payer, m),
        (m) => setTransactionMessageLifetimeUsingBlockhash({ blockhash: PLACEHOLDER_BLOCKHASH as never, lastValidBlockHeight: 0n }, m),
        (m) => appendTransactionMessageInstructions([create], m),
      );
      return {
        text,
        data: {
          cluster: "devnet", mock: true, verdict, prepared: true,
          vault: { address: create.vault, kind: "sol", payer, recipient, amount: String(args["amount"]), timerSeconds: Number(args["timer_seconds"]) },
          transaction: { base64: getBase64EncodedWireTransaction(compileTransaction(message) as never), version: "legacy", feePayer: payer, signers: [payer], recentBlockhash: PLACEHOLDER_BLOCKHASH, lastValidBlockHeight: null },
        },
      };
    },
  };
}
