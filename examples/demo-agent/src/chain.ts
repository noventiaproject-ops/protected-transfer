/**
 * What the agent needs from a chain: account reads, the cluster clock and "send these instructions".
 * Tests implement it on LiteSVM. `KitDevnetChain` implements it on a devnet RPC, or on a validator running on this
 * machine, with a signer the USER supplies.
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

/** Genesis hashes of the two other public clusters. A local URL that answers with one of them is refused. */
export const MAINNET_GENESIS_HASH = "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d";
export const TESTNET_GENESIS_HASH = "4uhcVJyU9pJkvQyS88uRDiswHXSCkY3zQawwpjk2NsNY";

/** True for an RPC URL of this machine (localhost, 127.0.0.1, ::1): a local test validator. */
export function isLocalRpcUrl(url: string): boolean {
  try {
    const h = new URL(url).hostname;
    return h === "localhost" || h === "127.0.0.1" || h === "[::1]" || h === "::1";
  } catch {
    return false;
  }
}

/**
 * Which cluster a genesis hash belongs to for this demo. Devnet is accepted from any URL. A URL of this machine
 * is accepted as a local test validator unless it answers with the mainnet or testnet genesis hash. Everything
 * else throws, so a mainnet URL cannot be used by mistake.
 */
export function clusterOf(url: string, genesisHash: string): "devnet" | "local" {
  if (genesisHash === DEVNET_GENESIS_HASH) return "devnet";
  if (genesisHash === MAINNET_GENESIS_HASH || genesisHash === TESTNET_GENESIS_HASH) throw new Error(`cluster is not devnet or a local test validator (genesis ${genesisHash})`);
  if (isLocalRpcUrl(url)) return "local";
  throw new Error(`cluster is not devnet (genesis ${genesisHash}, expected ${DEVNET_GENESIS_HASH}); a local test validator is accepted on a localhost URL`);
}

/**
 * A devnet chain over JSON-RPC; a test validator on this machine is accepted too. Refuses every other cluster
 * (see `clusterOf`). Its sends are not exercised by the tests (they make no network calls).
 */
export class KitDevnetChain implements Chain {
  readonly rpc;
  readonly #raw;
  readonly #url: string;
  #checked = false;
  /** Set by `assertDevnet`: "devnet", or "local" for a test validator on this machine. */
  cluster: "devnet" | "local" | null = null;

  constructor(url: string) {
    if (/mainnet/i.test(url)) throw new Error("refusing a mainnet RPC URL: this demo is devnet only");
    this.#url = url;
    this.#raw = createSolanaRpc(url);
    this.rpc = this.#raw as unknown as TokenRpc;
  }

  async assertDevnet(): Promise<void> {
    if (this.#checked) return;
    const g = await this.#raw.getGenesisHash().send();
    this.cluster = clusterOf(this.#url, g);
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
