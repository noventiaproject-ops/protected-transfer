/**
 * Makes a test token of your own on a test validator on your machine, mints some to your wallet and lists the mint
 * in the token vault program there.
 *
 *   RPC_URL=http://127.0.0.1:8899 KEYPAIR_PATH=<your test wallet file> node scripts/make-test-mint.ts [tokens, default 5000]
 *
 * It prints the mint address. Run it again to mint more: the same wallet always gets the same mint.
 * The mint has 6 decimals, your wallet is its mint authority, and the token has no value.
 *
 * The token vault program takes listed mints only, and its upgrade authority alone changes the list. On your
 * validator that is your wallet when the validator was started as the repository README shows, so this script
 * lists the mint with a ceiling of 500 tokens for one vault. On devnet the list holds devnet USDC, and a mint of
 * your own is refused there: use devnet USDC from https://faucet.circle.com.
 */
import { KitDevnetChain } from "../src/chain.ts";
import { parseUiAmount } from "../src/spl.ts";
import { TEST_MINT_DECIMALS, findTestMintAddress, getTestMintInstructions } from "../src/test-mint.ts";
import { MINT_LIST_SIZE, MINT_SIZE, fetchMintList, getSetMintCapInstruction } from "../../../client/src/token/index.ts";
import type { Address } from "@solana/kit";
import { getSigner } from "./local-signer.ts";

const url = process.env.RPC_URL ?? "http://127.0.0.1:8899";
const amount = parseUiAmount(process.argv[2] ?? "5000", TEST_MINT_DECIMALS);
const chain = new KitDevnetChain(url);
try {
  await chain.assertDevnet();
} catch (e) {
  console.error(`${url} did not answer as devnet or as a test validator on this machine: ${e instanceof Error ? e.message : e}`);
  console.error("Start solana-test-validator first (the repository README, \"Run it on your machine\"), or set RPC_URL.");
  process.exit(1);
}
const wallet = await getSigner();
const mint = await findTestMintAddress(wallet.address);
const { value: existing } = await chain.rpc.getAccountInfo(mint, { encoding: "base64" }).send();
const built = await getTestMintInstructions({
  wallet, amount, mintExists: existing !== null,
  mintRent: BigInt(await chain.rpc.getMinimumBalanceForRentExemption(BigInt(MINT_SIZE)).send()),
});
const signature = await chain.send(wallet, built.instructions);
console.log(`cluster      : ${chain.cluster}`);
console.log(`mint         : ${built.mint}${existing ? " (it existed already)" : " (created)"}`);
console.log(`token account: ${built.tokenAccount}`);
console.log(`minted       : ${process.argv[2] ?? "5000"} tokens, transaction ${signature}`);

const programId = (process.env.PROGRAM_ID ?? "8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo") as Address;
const CEILING = parseUiAmount("500", TEST_MINT_DECIMALS);
if ((await fetchMintList(chain.rpc, programId)).some((m) => m.mint === built.mint)) {
  console.log(`mint list    : the token vault program ${programId} lists this mint already`);
} else if (chain.cluster !== "local") {
  console.log(`mint list    : NOT listed. The token vault program on devnet takes listed mints only, so a create with this mint is refused there.`);
  console.log("               On devnet use devnet USDC, 4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU, from https://faucet.circle.com (Solana Devnet).");
} else {
  try {
    const rentLamports = BigInt(await chain.rpc.getMinimumBalanceForRentExemption(BigInt(MINT_LIST_SIZE)).send());
    const listed = await chain.send(wallet, [await getSetMintCapInstruction({ programId, authority: wallet, mint: built.mint, cap: CEILING, rentLamports })]);
    console.log(`mint list    : listed with a ceiling of 500 tokens for one vault, transaction ${listed}`);
  } catch (e) {
    console.error(`mint list    : NOT listed: ${e instanceof Error ? e.message : e}`);
    console.error("               Only the upgrade authority of the program changes the list. Start the validator with your wallet as the");
    console.error("               upgrade authority of both programs: the repository README, \"Run it on your machine\".");
    process.exit(1);
  }
}
