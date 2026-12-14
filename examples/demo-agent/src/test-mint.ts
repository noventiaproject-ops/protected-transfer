/**
 * A test token of your own, for devnet or a test validator on your machine: a classic SPL Token mint with
 * 6 decimals whose mint authority is your wallet, and tokens in your wallet's associated token account.
 *
 * The mint's address is derived from your wallet and a seed text (System Program, create account with seed), so
 * no second key is needed and the same wallet and seed always give the same mint. A test token has no value.
 */
import { AccountRole, createAddressWithSeed, getAddressEncoder, type Address, type Instruction, type TransactionSigner } from "@solana/kit";
import { SYSTEM_PROGRAM_ADDRESS } from "../../../client/src/sol/index.ts";
import { MINT_SIZE, TOKEN_PROGRAM_ADDRESS, getCreateAssociatedTokenAccountIdempotentInstruction } from "../../../client/src/token/index.ts";
import { getMintToInstruction } from "./spl.ts";

export const TEST_MINT_DECIMALS = 6;
export const TEST_MINT_SEED = "pt-test-mint";

const addrOf = (p: Address | TransactionSigner): Address => (typeof p === "string" ? p : p.address);

/** The mint address this wallet and seed give. */
export function findTestMintAddress(wallet: Address, seed: string = TEST_MINT_SEED): Promise<Address> {
  return createAddressWithSeed({ baseAddress: wallet, programAddress: TOKEN_PROGRAM_ADDRESS, seed });
}

/**
 * Instructions for one transaction: create and initialize the mint (skipped with `mintExists`), create the
 * wallet's associated token account if it is missing, and mint `amount` base units into it.
 * `mintRent` is the rent-exempt minimum for 82 bytes.
 */
export async function getTestMintInstructions(p: { wallet: Address | TransactionSigner; amount: bigint; mintRent: bigint; seed?: string; mintExists?: boolean }): Promise<{ mint: Address; tokenAccount: Address; instructions: Instruction[] }> {
  const wallet = addrOf(p.wallet);
  const seed = p.seed ?? TEST_MINT_SEED;
  const mint = await findTestMintAddress(wallet, seed);
  const enc = getAddressEncoder();
  const payerMeta = typeof p.wallet === "string" ? { address: wallet, role: AccountRole.WRITABLE_SIGNER } : { address: wallet, role: AccountRole.WRITABLE_SIGNER, signer: p.wallet };
  const instructions: Instruction[] = [];
  if (!p.mintExists) {
    if (p.mintRent <= 0n) throw new RangeError("mintRent must be the rent-exempt minimum for 82 bytes");
    // System Program CreateAccountWithSeed (3): base, seed (u64 length + bytes), lamports, space, owner
    const seedBytes = new TextEncoder().encode(seed);
    const d = new Uint8Array(4 + 32 + 8 + seedBytes.length + 8 + 8 + 32);
    const dv = new DataView(d.buffer);
    dv.setUint32(0, 3, true);
    d.set(enc.encode(wallet), 4);
    dv.setBigUint64(36, BigInt(seedBytes.length), true);
    d.set(seedBytes, 44);
    let o = 44 + seedBytes.length;
    dv.setBigUint64(o, p.mintRent, true); o += 8;
    dv.setBigUint64(o, BigInt(MINT_SIZE), true); o += 8;
    d.set(enc.encode(TOKEN_PROGRAM_ADDRESS), o);
    instructions.push({ programAddress: SYSTEM_PROGRAM_ADDRESS, data: d, accounts: [payerMeta, { address: mint, role: AccountRole.WRITABLE }] } as Instruction);
    // SPL Token InitializeMint2 (20): decimals, mint authority, no freeze authority
    const m = new Uint8Array(1 + 1 + 32 + 1);
    m[0] = 20;
    m[1] = TEST_MINT_DECIMALS;
    m.set(enc.encode(wallet), 2);
    instructions.push({ programAddress: TOKEN_PROGRAM_ADDRESS, data: m, accounts: [{ address: mint, role: AccountRole.WRITABLE }] } as Instruction);
  }
  const ata = await getCreateAssociatedTokenAccountIdempotentInstruction({ payer: p.wallet, owner: wallet, mint });
  instructions.push(ata);
  if (p.amount > 0n) instructions.push(getMintToInstruction({ mint, destination: ata.tokenAccount, authority: p.wallet, amount: p.amount }));
  return { mint, tokenAccount: ata.tokenAccount, instructions };
}
