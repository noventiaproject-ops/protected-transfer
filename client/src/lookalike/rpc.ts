/** Minimal JSON-RPC reader for a public Solana endpoint (read-only methods only). */
export interface RpcOptions {
  url?: string;
  /** Max parallel getTransaction calls. Public endpoints rate-limit hard; keep this low. */
  concurrency?: number;
  maxRetries?: number;
  fetchImpl?: typeof fetch;
}

export const MAINNET_PUBLIC_RPC = "https://api.mainnet-beta.solana.com";

export class SolanaReader {
  readonly url: string;
  private readonly concurrency: number;
  private readonly maxRetries: number;
  private readonly fetchImpl: typeof fetch;
  private id = 0;

  constructor(opts: RpcOptions = {}) {
    this.url = opts.url ?? MAINNET_PUBLIC_RPC;
    this.concurrency = opts.concurrency ?? 2;
    this.maxRetries = opts.maxRetries ?? 8;
    this.fetchImpl = opts.fetchImpl ?? fetch;
  }

  async call<T>(method: string, params: unknown[]): Promise<T> {
    let delay = 500;
    for (let attempt = 0; ; attempt++) {
      let res: Response | undefined;
      let err: unknown;
      try {
        res = await this.fetchImpl(this.url, {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({ jsonrpc: "2.0", id: ++this.id, method, params }),
        });
      } catch (e) {
        err = e;
      }
      const retryable = !res || res.status === 429 || res.status >= 500;
      if (!retryable && res) {
        const body = (await res.json()) as { result?: T; error?: { code: number; message: string } };
        if (body.error) {
          // -32429 / "Too many requests" style errors are retryable too
          if (attempt < this.maxRetries && /too many|rate/i.test(body.error.message)) {
            await sleep(delay);
            delay *= 2;
            continue;
          }
          throw new Error(`${method}: ${body.error.code} ${body.error.message}`);
        }
        return body.result as T;
      }
      if (attempt >= this.maxRetries) throw new Error(`${method}: gave up after ${attempt + 1} tries (${res?.status ?? err})`);
      const ra = Number(res?.headers.get("retry-after"));
      await sleep(Number.isFinite(ra) && ra > 0 ? ra * 1000 : delay);
      delay = Math.min(delay * 2, 16000);
    }
  }

  /** Newest-first signatures for `address`, paging until `max` or the start of history. */
  async signatures(address: string, max: number, before?: string): Promise<SignatureInfo[]> {
    const out: SignatureInfo[] = [];
    let cursor = before;
    while (out.length < max) {
      const page = await this.call<SignatureInfo[]>("getSignaturesForAddress", [
        address,
        { limit: Math.min(1000, max - out.length), ...(cursor ? { before: cursor } : {}) },
      ]);
      if (page.length === 0) break;
      out.push(...page);
      cursor = page[page.length - 1].signature;
      if (page.length < Math.min(1000, max)) break;
    }
    return out.slice(0, max);
  }

  async transactions(sigs: string[]): Promise<(ParsedTx | null)[]> {
    const out: (ParsedTx | null)[] = new Array(sigs.length).fill(null);
    let next = 0;
    const worker = async () => {
      while (next < sigs.length) {
        const i = next++;
        out[i] = await this.call<ParsedTx | null>("getTransaction", [
          sigs[i],
          { encoding: "jsonParsed", maxSupportedTransactionVersion: 0, commitment: "confirmed" },
        ]);
      }
    };
    await Promise.all(Array.from({ length: Math.max(1, this.concurrency) }, worker));
    return out;
  }
}

export interface SignatureInfo {
  signature: string;
  slot: number;
  blockTime: number | null;
  err: unknown;
}

export interface ParsedIx {
  program?: string;
  programId: string;
  parsed?: { type: string; info: Record<string, any> } | string;
}

export interface TokenBalance {
  accountIndex: number;
  mint: string;
  owner?: string;
  uiTokenAmount: { amount: string; decimals: number; uiAmountString?: string };
}

export interface ParsedTx {
  slot: number;
  blockTime: number | null;
  transaction: {
    signatures: string[];
    message: { accountKeys: { pubkey: string; signer: boolean; writable: boolean }[]; instructions: ParsedIx[] };
  };
  meta: {
    err: unknown;
    innerInstructions?: { index: number; instructions: ParsedIx[] }[] | null;
    preTokenBalances?: TokenBalance[] | null;
    postTokenBalances?: TokenBalance[] | null;
  } | null;
}

const sleep = (ms: number) => new Promise((r) => setTimeout(r, ms));
