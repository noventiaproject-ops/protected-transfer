/**
 * Makes a test token of your own and mints some to your wallet (devnet, or a test validator on your machine).
 *
 *   RPC_URL=http://127.0.0.1:8899 KEYPAIR_PATH=<your test wallet file> node scripts/make-test-mint.ts [tokens, default 5000]
 *
 * It prints the mint address. Run it again to mint more: the same wallet always gets the same mint.
 * The mint has 6 decimals, your wallet is its mint authority, and the token has no value.
 */
import { KitDevnetChain } from "../src/chain.ts";
import { parseUiAmount } from "../src/spl.ts";
import { TEST_MINT_DECIMALS, findTestMintAddress, getTestMintInstructions } from "../src/test-mint.ts";
import { MINT_SIZE } from "../../../client/src/token/index.ts";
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
