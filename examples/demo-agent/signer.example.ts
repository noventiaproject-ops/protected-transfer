/**
 * TEMPLATE for the signer module the CLI loads with --signer-module. Copy it to signer.ts (git-ignored)
 * and return YOUR TransactionSigner (@solana/kit): a wallet adapter, a KMS / HSM signer, a remote signing
 * service, or your own key loading. This repository does not create, derive, load or store keys, so this
 * template only throws. The agent refuses to send anything until you replace it.
 */
import type { TransactionSigner } from "@solana/kit";

export async function getSigner(): Promise<TransactionSigner> {
  throw new Error("signer.example.ts is a template: implement getSigner() in your own signer.ts");
}
