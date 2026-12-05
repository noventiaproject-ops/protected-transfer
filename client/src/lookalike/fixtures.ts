import type { ParsedTx, SignatureInfo, SolanaReader } from "./rpc.ts";

/** Recorded public RPC responses so a case can be replayed offline. */
export interface Fixture {
  source: string;
  recordedAt: string;
  signatures: Record<string, SignatureInfo[]>; // key: `${address}|${max}|${before ?? ""}`
  transactions: Record<string, ParsedTx | null>;
}

export function recordingReader(inner: SolanaReader, fx: Fixture): Pick<SolanaReader, "signatures" | "transactions"> {
  return {
    async signatures(address, max, before) {
      const r = await inner.signatures(address, max, before);
      fx.signatures[`${address}|${max}|${before ?? ""}`] = r;
      return r;
    },
    async transactions(sigs) {
      const missing = sigs.filter((s) => !(s in fx.transactions));
      const got = await inner.transactions(missing);
      missing.forEach((s, i) => (fx.transactions[s] = got[i]));
      return sigs.map((s) => fx.transactions[s]);
    },
  };
}

export function replayReader(fx: Fixture): Pick<SolanaReader, "signatures" | "transactions"> {
  return {
    async signatures(address, max, before) {
      const r = fx.signatures[`${address}|${max}|${before ?? ""}`];
      if (!r) throw new Error(`no recorded signatures for ${address} max=${max} before=${before}`);
      return r;
    },
    async transactions(sigs) {
      return sigs.map((s) => {
        if (!(s in fx.transactions)) throw new Error(`no recorded transaction ${s}`);
        return fx.transactions[s];
      });
    },
  };
}
