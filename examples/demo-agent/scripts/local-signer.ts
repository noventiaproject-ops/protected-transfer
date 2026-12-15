/**
 * A signer module for test runs on devnet or on a test validator on your machine. It reads a Solana CLI keypair
 * file that you made yourself and name in KEYPAIR_PATH. Use a wallet that holds test funds and nothing else.
 *
 *   --signer-module ../demo-agent/scripts/local-signer.ts        (the example CLIs)
 *   SIGNER_MODULE=../examples/demo-agent/scripts/local-signer.ts (client/examples/vault-10-lines.ts)
 */
import { readFileSync, statSync } from "node:fs";
import { createKeyPairSignerFromBytes, type TransactionSigner } from "@solana/kit";

/** The signer of the keypair file named in the environment variable `variable`. */
export async function getSignerFromEnv(variable: string): Promise<TransactionSigner> {
  const p = process.env[variable];
  if (!p) throw new Error(`set ${variable} to the keypair file of your test wallet`);
  if (!statSync(p).isFile()) throw new Error(`${variable} does not name a file`);
  const raw: unknown = JSON.parse(readFileSync(p, "utf8"));
  if (!Array.isArray(raw) || raw.length !== 64) throw new Error(`${variable} is not a Solana CLI keypair file`);
  const bytes = new Uint8Array(raw as number[]);
  try { return await createKeyPairSignerFromBytes(bytes); } finally { bytes.fill(0); }
}

export function getSigner(): Promise<TransactionSigner> {
  return getSignerFromEnv("KEYPAIR_PATH");
}
