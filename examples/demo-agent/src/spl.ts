/** Small SPL Token helpers the token client does not have: TransferChecked and decimal amounts. */
import { AccountRole, type Address, type Instruction, type TransactionSigner } from "@solana/kit";
import { TOKEN_PROGRAM_ADDRESS } from "../../../client/src/token/index.ts";

/**
 * SPL Token `TransferChecked` (instruction 12): data [12, amount u64 LE, decimals u8];
 * accounts source (w), mint, destination (w), authority (signer). Classic SPL Token only.
 */
export function getTransferCheckedInstruction(p: {
  source: Address; mint: Address; destination: Address; authority: Address | TransactionSigner; amount: bigint; decimals: number;
}): Instruction {
  if (p.amount <= 0n || p.amount > 0xffff_ffff_ffff_ffffn) throw new RangeError("amount must be a u64 > 0");
  if (!Number.isInteger(p.decimals) || p.decimals < 0 || p.decimals > 255) throw new RangeError("decimals must be a u8");
  const data = new Uint8Array(10);
  data[0] = 12;
  new DataView(data.buffer).setBigUint64(1, p.amount, true);
  data[9] = p.decimals;
  const auth = p.authority;
  return {
    programAddress: TOKEN_PROGRAM_ADDRESS,
    accounts: [
      { address: p.source, role: AccountRole.WRITABLE },
      { address: p.mint, role: AccountRole.READONLY },
      { address: p.destination, role: AccountRole.WRITABLE },
      typeof auth === "string"
        ? { address: auth, role: AccountRole.READONLY_SIGNER }
        : { address: auth.address, role: AccountRole.READONLY_SIGNER, signer: auth },
    ],
    data,
  } as Instruction;
}

/** SPL Token `MintTo` (instruction 7): mint (w), destination (w), mint authority (signer). Classic SPL Token only. */
export function getMintToInstruction(p: { mint: Address; destination: Address; authority: Address | TransactionSigner; amount: bigint }): Instruction {
  if (p.amount <= 0n || p.amount > 0xffff_ffff_ffff_ffffn) throw new RangeError("amount must be a u64 > 0");
  const data = new Uint8Array(9);
  data[0] = 7;
  new DataView(data.buffer).setBigUint64(1, p.amount, true);
  const auth = p.authority;
  return {
    programAddress: TOKEN_PROGRAM_ADDRESS,
    accounts: [
      { address: p.mint, role: AccountRole.WRITABLE },
      { address: p.destination, role: AccountRole.WRITABLE },
      typeof auth === "string"
        ? { address: auth, role: AccountRole.READONLY_SIGNER }
        : { address: auth.address, role: AccountRole.READONLY_SIGNER, signer: auth },
    ],
    data,
  } as Instruction;
}

/** "1.25" with 6 decimals -> 1_250_000n. Exact; rejects more decimals than the mint has. */
export function parseUiAmount(s: string, decimals: number): bigint {
  if (!/^\d+(\.\d+)?$/.test(s)) throw new Error(`amount "${s}" is not a positive decimal number`);
  const [whole, frac = ""] = s.split(".");
  if (frac.length > decimals) throw new Error(`amount "${s}" has more than ${decimals} decimals`);
  const v = BigInt(whole) * 10n ** BigInt(decimals) + BigInt(frac.padEnd(decimals, "0") || "0");
  if (v <= 0n) throw new Error("amount must be > 0");
  return v;
}

export function formatUiAmount(raw: bigint, decimals: number): string {
  const s = raw.toString().padStart(decimals + 1, "0");
  const w = s.slice(0, s.length - decimals);
  const f = s.slice(s.length - decimals).replace(/0+$/, "");
  return f ? `${w}.${f}` : w;
}
