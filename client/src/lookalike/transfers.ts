import type { ParsedIx, ParsedTx } from "./rpc.ts";

/** One value movement seen in a transaction, normalised to wallet (owner) addresses where possible. */
export interface Transfer {
  signature: string;
  slot: number;
  blockTime: number | null;
  kind: "SOL" | "TOKEN";
  /** Wallet that sent it (SOL source, or owner/authority of the source token account). */
  from: string;
  /** Wallet that received it (SOL destination, or owner of the destination token account if known). */
  to: string;
  /** Raw token account addresses for TOKEN transfers. */
  fromTokenAccount?: string;
  toTokenAccount?: string;
  mint?: string;
  /** Raw integer amount (lamports for SOL, base units for tokens) as a decimal string. */
  amount: string;
  decimals: number;
  uiAmount: string;
  /** Accounts that signed the transaction (a transfer "from" the sender that the sender did not sign is spoofed). */
  signers: string[];
}

const TOKEN_PROGRAMS = new Set(["spl-token", "spl-token-2022"]);

export function extractTransfers(tx: ParsedTx): Transfer[] {
  if (!tx.meta || tx.meta.err) return []; // failed transactions move nothing
  const sig = tx.transaction.signatures[0];
  const keys = tx.transaction.message.accountKeys.map((k) => k.pubkey);
  const signers = tx.transaction.message.accountKeys.filter((k) => k.signer).map((k) => k.pubkey);
  const tokenInfo = new Map<string, { owner?: string; mint: string; decimals: number }>();
  for (const b of [...(tx.meta.preTokenBalances ?? []), ...(tx.meta.postTokenBalances ?? [])]) {
    const acct = keys[b.accountIndex];
    if (acct) tokenInfo.set(acct, { owner: b.owner, mint: b.mint, decimals: b.uiTokenAmount.decimals });
  }
  const all: ParsedIx[] = [...tx.transaction.message.instructions];
  for (const inner of tx.meta.innerInstructions ?? []) all.push(...inner.instructions);

  const out: Transfer[] = [];
  for (const ix of all) {
    if (!ix.parsed || typeof ix.parsed === "string") continue;
    const { type, info } = ix.parsed;
    const base = { signature: sig, slot: tx.slot, blockTime: tx.blockTime, signers };
    if (ix.program === "system" && (type === "transfer" || type === "transferWithSeed")) {
      const from = info.source ?? info.from;
      const lamports = BigInt(info.lamports);
      out.push({ ...base, kind: "SOL", from, to: info.destination, amount: lamports.toString(), decimals: 9, uiAmount: ui(lamports, 9) });
    } else if (ix.program === "system" && (type === "createAccount" || type === "createAccountWithSeed")) {
      const lamports = BigInt(info.lamports);
      out.push({ ...base, kind: "SOL", from: info.source, to: info.newAccount, amount: lamports.toString(), decimals: 9, uiAmount: ui(lamports, 9) });
    } else if (ix.program && TOKEN_PROGRAMS.has(ix.program) && (type === "transfer" || type === "transferChecked")) {
      const src = tokenInfo.get(info.source);
      const dst = tokenInfo.get(info.destination);
      const mint: string | undefined = info.mint ?? src?.mint ?? dst?.mint;
      const decimals: number = info.tokenAmount?.decimals ?? src?.decimals ?? dst?.decimals ?? 0;
      const raw = BigInt(info.tokenAmount?.amount ?? info.amount);
      out.push({
        ...base,
        kind: "TOKEN",
        from: src?.owner ?? info.authority ?? info.multisigAuthority ?? info.source,
        to: dst?.owner ?? info.destination,
        fromTokenAccount: info.source,
        toTokenAccount: info.destination,
        mint,
        amount: raw.toString(),
        decimals,
        uiAmount: ui(raw, decimals),
      });
    }
  }
  return out;
}

export function ui(raw: bigint, decimals: number): string {
  if (decimals === 0) return raw.toString();
  const neg = raw < 0n;
  const s = (neg ? -raw : raw).toString().padStart(decimals + 1, "0");
  const whole = s.slice(0, -decimals);
  const frac = s.slice(-decimals).replace(/0+$/, "");
  return (neg ? "-" : "") + whole + (frac ? "." + frac : "");
}
