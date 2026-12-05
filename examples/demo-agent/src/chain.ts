/**
 * What the agent needs from a chain: account reads, the cluster clock and "send these instructions".
 * Tests implement it on LiteSVM. `KitDevnetChain` implements it on a devnet RPC with a signer the USER supplies.
 * Nothing here creates, derives, loads or stores a key.
 */
import {
  appendTransactionMessageInstructions, createSolanaRpc, createTransactionMessage, getBase64EncodedWireTransaction,
  getSignatureFromTransaction, pipe, setTransactionMessageFeePayerSigner, setTransactionMessageLifetimeUsingBlockhash,
  signTransactionMessageWithSigners, type Address, type Instruction, type TransactionSigner,
} from "@solana/kit";
import type { TokenRpc } from "../../../client/src/token/index.ts";

export interface Chain {
  /** Read surface used by the token client helpers (getAccountInfo, getMinimumBalanceForRentExemption). */
  rpc: TokenRpc;
  /** Cluster time in unix seconds (the program compares against the Clock sysvar, not the local clock). */
  nowUnix(): Promise<bigint>;
  /** Send one atomic transaction paid by `payer`; resolves to its signature or throws. */
  send(payer: Address | TransactionSigner, instructions: Instruction[]): Promise<string>;
}

/** Devnet genesis hash; the same constant scripts/deploy-devnet.sh checks. */
export const DEVNET_GENESIS_HASH = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG";

/**
 * A devnet chain over JSON-RPC. Refuses any cluster whose genesis hash is not devnet's (so a mainnet URL cannot
 * be used by mistake). Not exercised by the tests (they make no network calls); see README "Running on devnet".
 */
export class KitDevnetChain implements Chain {
  readonly rpc;
  readonly #raw;
  #checked = false;

  constructor(url: string) {
    if (/mainnet/i.test(url)) throw new Error("refusing a mainnet RPC URL: this demo is devnet only");
    this.#raw = createSolanaRpc(url);
    this.rpc = this.#raw as unknown as TokenRpc;
  }

  async assertDevnet(): Promise<void> {
    if (this.#checked) return;
    const g = await this.#raw.getGenesisHash().send();
    if (g !== DEVNET_GENESIS_HASH) throw new Error(`cluster is not devnet (genesis ${g}, expected ${DEVNET_GENESIS_HASH})`);
    this.#checked = true;
  }

  async nowUnix(): Promise<bigint> {
    const slot = await this.#raw.getSlot({ commitment: "confirmed" }).send();
    const t = await this.#raw.getBlockTime(slot).send();
    if (t === null) throw new Error("cluster time unavailable");
    return BigInt(t);
  }

  async send(payer: Address | TransactionSigner, instructions: Instruction[]): Promise<string> {
    await this.assertDevnet();
    if (typeof payer === "string") throw new Error("a real send needs a TransactionSigner, not an address");
    const { value: bh } = await this.#raw.getLatestBlockhash({ commitment: "confirmed" }).send();
    const msg = pipe(
      createTransactionMessage({ version: 0 }),
      (m) => setTransactionMessageFeePayerSigner(payer, m),
      (m) => setTransactionMessageLifetimeUsingBlockhash(bh, m),
      (m) => appendTransactionMessageInstructions(instructions, m),
    );
    const signed = await signTransactionMessageWithSigners(msg);
    const sig = getSignatureFromTransaction(signed);
    await this.#raw.sendTransaction(getBase64EncodedWireTransaction(signed), { encoding: "base64", preflightCommitment: "confirmed" }).send();
    for (;;) {
      const { value } = await this.#raw.getSignatureStatuses([sig]).send();
      const st = value[0];
      if (st?.err) throw new Error(`transaction ${sig} failed: ${JSON.stringify(st.err, (_k, x) => (typeof x === "bigint" ? x.toString() : x))}`);
      if (st && (st.confirmationStatus === "confirmed" || st.confirmationStatus === "finalized")) return sig;
      const h = await this.#raw.getBlockHeight({ commitment: "confirmed" }).send();
      if (h > bh.lastValidBlockHeight) throw new Error(`transaction ${sig} expired before confirmation`);
      await new Promise((r) => setTimeout(r, 1000));
    }
  }
}
