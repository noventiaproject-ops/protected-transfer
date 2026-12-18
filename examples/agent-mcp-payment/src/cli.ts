// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
/**
 * An agent pays through a vault, with the Noventia MCP server doing the recipient check and building the
 * transaction. Devnet.
 *
 *   node src/cli.ts pay --recipient <wallet> --amount <raw units> --timer 300 [--mint <mint>] [--send --signer-module <file>]
 *   node src/cli.ts status <vault>
 *   node src/cli.ts cancel <vault> [--send --signer-module <file>]
 *   no key: node src/cli.ts pay --payer <wallet> --recipient <wallet> --amount <lamports> --mock-check [--mock-decision allow|review|block]
 *
 * The verdict decides the path: allow is paid directly (one System Program transfer, SOL only, built here), review goes
 * into the vault, block pays nothing. --always-vault pays through the vault on allow as well.
 * Without --send nothing is signed and nothing is sent: the command prints what it would sign. The signer module
 * is your code and exports `getSigner(): Promise<TransactionSigner>`; this example creates and stores no key.
 * With --mock-check no request is made: the verdict is made up on this machine and labelled as a mock, the SOL
 * create is built here, and the agent reads it as it reads one from the live server. A mock run sends nothing.
 */
import { readFileSync } from "node:fs";
import { resolve } from "node:path";
import { parseArgs } from "node:util";
import { pathToFileURL } from "node:url";
import {
  address, createSolanaRpc, getBase58Decoder, getBase64Decoder, getTransactionDecoder, type Address, type TransactionSigner,
} from "@solana/kit";
import { planCancel, planPayment } from "./agent.ts";
import { directTransferWire } from "./direct.ts";
import type { VaultPrograms } from "./inspect.ts";
import { mcpClient, type McpClient } from "./mcp.ts";
import { MOCK_CHECK_NOTE, MOCK_DECISIONS, mockMcpClient, type MockDecision } from "./mock.ts";

const IDS = JSON.parse(readFileSync(new URL("../../../config/devnet-program-ids.json", import.meta.url), "utf8")) as { genesisHash: string; solProgram: Address; tokenProgram: Address };
const PROGRAMS: VaultPrograms = { solProgram: IDS.solProgram, tokenProgram: IDS.tokenProgram };
const MCP_URL = process.env.NOVENTIA_MCP_URL ?? "https://core.noventia.app/mcp";
const RPC_URL = process.env.RPC_URL ?? "https://api.devnet.solana.com";

const fail = (message: string, code = 2): never => { console.error(message); process.exit(code); };
// A server that cannot be asked, or that refuses the call, ends the command with one line and no stack.
process.on("uncaughtException", (e) => fail(`error: ${e instanceof Error ? e.message : String(e)}`, 5));
const USAGE = "usage: cli.ts pay|status|cancel (see the comment at the top of src/cli.ts)";
function readArgs() {
  try {
    return parseArgs({
      allowPositionals: true,
      options: {
        recipient: { type: "string" }, amount: { type: "string" }, timer: { type: "string", default: "300" }, mint: { type: "string" },
        payer: { type: "string" }, send: { type: "boolean", default: false }, "signer-module": { type: "string" },
        "mock-check": { type: "boolean", default: false }, "mock-decision": { type: "string" }, "always-vault": { type: "boolean", default: false },
      },
    });
  } catch (e) {
    return fail(`${(e as Error).message}\n${USAGE}`);
  }
}
const { values, positionals } = readArgs();
const [command, target] = positionals;
if (!command || !["pay", "status", "cancel"].includes(command)) fail(USAGE);

/** An address from the command line, or exit 2 with the name of the argument. */
const addressArg = (value: string, name: string): Address => {
  try { return address(value); } catch { return fail(`${name} is not a Solana address: ${value}`); }
};
const mock = values["mock-check"] === true;
const mockDecision = values["mock-decision"];
if (mockDecision !== undefined && !mock) fail("--mock-decision needs --mock-check");
if (mockDecision !== undefined && !MOCK_DECISIONS.includes(mockDecision)) fail("--mock-decision is allow, review or block");
if (mock && command !== "pay") fail("--mock-check belongs to pay: status and cancel read a vault on devnet through the live server");
if (mock && values.send) fail("--mock-check sends nothing: its transaction is built on this machine with no blockhash of a cluster. Leave out --send");
if (mock && values.mint) fail("--mock-check builds a SOL payment only. Leave out --mint");
if (!mock && !process.env.NOVENTIA_API_KEY)
  fail("NOVENTIA_API_KEY is not set (the key is read from the environment only). Get a key in the developer cabinet at noventia.xyz/cabinet.\nTo try this with no key, add --mock-check to pay: the verdict is then made up on this machine and labelled as a mock.");
if (!mock && !/^https:\/\/|^http:\/\/(127\.0\.0\.1|localhost)[:/]/.test(MCP_URL)) fail("NOVENTIA_MCP_URL must be https, or http on this machine");

const mcp: McpClient = mock
  ? mockMcpClient({ decision: (mockDecision ?? "review") as MockDecision, solProgram: PROGRAMS.solProgram })
  : mcpClient({ url: MCP_URL, apiKey: process.env.NOVENTIA_API_KEY ?? "" });

async function loadSigner(): Promise<TransactionSigner | null> {
  const file = values["signer-module"];
  if (!file) return null;
  const mod = (await import(pathToFileURL(resolve(file)).href)) as { getSigner(): Promise<TransactionSigner> };
  return mod.getSigner();
}

/** Sign the checked transaction with the one signer it names, send it to devnet and wait until it is confirmed. */
async function signAndSend(wire: Uint8Array, signer: TransactionSigner): Promise<string> {
  const rpc = createSolanaRpc(RPC_URL);
  const genesis = await rpc.getGenesisHash().send();
  if (genesis !== IDS.genesisHash) fail(`RPC_URL is not devnet (genesis hash ${genesis}). Nothing was signed.`, 3);
  if (!("signTransactions" in signer)) fail("the signer module must return a signer with signTransactions", 3);
  const [signatures] = await (signer as unknown as { signTransactions(t: unknown[]): Promise<Record<string, Uint8Array>[]> }).signTransactions([getTransactionDecoder().decode(wire)]);
  const signature = signatures?.[signer.address];
  if (!signature || signature.length !== 64) fail("the signer returned no signature for its own address", 3);
  const signed = Uint8Array.from(wire);
  signed.set(signature!, 1); // one signature slot, right after the one-byte count
  const id = getBase58Decoder().decode(signature!);
  await rpc.sendTransaction(getBase64Decoder().decode(signed) as never, { encoding: "base64", preflightCommitment: "confirmed" }).send();
  for (let i = 0; i < 40; i++) {
    await new Promise((r) => setTimeout(r, 1500));
    const { value } = await rpc.getSignatureStatuses([id as never]).send();
    const s = value[0];
    if (s?.err) fail(`the transaction failed on the cluster: ${JSON.stringify(s.err, (_k, v) => (typeof v === "bigint" ? v.toString() : v))}`, 4);
    if (s && (s.confirmationStatus === "confirmed" || s.confirmationStatus === "finalized")) return id;
  }
  return fail(`not confirmed after 60 s: https://explorer.solana.com/tx/${id}?cluster=devnet`, 4);
}

const explorer = (signature: string) => `https://explorer.solana.com/tx/${signature}?cluster=devnet`;

if (command === "status") {
  if (!target) fail("usage: cli.ts status <vault>");
  console.log((await mcp.call("get_vault_status", { address: target })).text);
} else if (command === "pay") {
  if (!values.recipient || !values.amount) fail("pay needs --recipient and --amount");
  if (!/^[0-9]{1,20}$/.test(values.amount!) || BigInt(values.amount!) === 0n) fail("--amount is a whole number of raw units above 0 (lamports for SOL)");
  if (!/^[0-9]{1,9}$/.test(values.timer)) fail("--timer is a whole number of seconds");
  const recipient = addressArg(values.recipient!, "--recipient");
  const mint = values.mint ? addressArg(values.mint, "--mint") : null;
  const signer = await loadSigner();
  if (values.send && !signer) fail("--send needs --signer-module");
  const payer = signer?.address ?? (values.payer ? addressArg(values.payer, "--payer") : fail("without a signer module, name the paying wallet with --payer"));
  if (mock) console.log(`${MOCK_CHECK_NOTE} The recipient gets "${mockDecision ?? "review"}".`);
  const tools = await mcp.tools();
  if (!tools.includes("prepare_protected_payment")) fail("this MCP server does not list prepare_protected_payment for your key", 3);
  const plan = await planPayment(mcp, {
    payer, recipient, amount: BigInt(values.amount!), timerSeconds: Number(values.timer), mint, alwaysVault: values["always-vault"],
  }, PROGRAMS);
  console.log(plan.text);
  if (plan.status === "blocked") fail(`\nVerdict ${plan.verdict}: no transaction was built. The agent pays nothing.`, 1);
  if (plan.status === "refused") fail(`\nThe transaction in the answer is not the one asked for. Nothing was signed:\n${plan.problems.map((p) => `  - ${p}`).join("\n")}`, 3);
  if (plan.status === "direct") {
    if (mint !== null) fail("\nVerdict allow: this agent pays an allowed recipient directly, and this example builds a direct payment in SOL only. Pay the token with a transfer of your own, or add --always-vault to pay through the vault.");
    console.log(`\nVerdict allow: the agent pays the recipient directly. No vault is created, so there is no timer and no cancel.`);
    console.log(`Direct transfer: ${values.amount} lamports from ${payer} to ${recipient}, one System Program transfer built on this machine.`);
    if (mock) console.log("Mock run: nothing signed, nothing sent. With a key, the same command without --mock-check asks the live server.");
    else if (!values.send || !signer) console.log("Dry run: nothing signed, nothing sent. Add --send --signer-module <file> to send it on devnet. Add --always-vault to pay through the vault instead.");
    else {
      const { value: latest } = await createSolanaRpc(RPC_URL).getLatestBlockhash({ commitment: "confirmed" }).send();
      console.log(`Paid: ${explorer(await signAndSend(directTransferWire({ payer, recipient, lamports: BigInt(values.amount!), blockhash: latest.blockhash }), signer))}`);
    }
  }
  if (plan.status === "ready") {
    console.log(`\nChecked before signing: one signer (${payer}), one create of the vault program, the asked recipient, amount and timer.`);
    console.log(`Vault: ${plan.vault}`);
    if (mock) console.log("Mock run: nothing signed, nothing sent. With a key, the same command without --mock-check asks the live server.");
    else if (!values.send || !signer) console.log("Dry run: nothing signed, nothing sent. Add --send --signer-module <file> to send it on devnet.");
    else {
      const signature = await signAndSend(plan.wire, signer);
      console.log(`Created: ${explorer(signature)}`);
      console.log((await mcp.call("get_vault_status", { address: plan.vault })).text);
      console.log(`\nThe payer can cancel until the timer ends: node src/cli.ts cancel ${plan.vault} --send --signer-module <file>`);
    }
  }
} else {
  if (!target) fail("usage: cli.ts cancel <vault>");
  const signer = await loadSigner();
  if (values.send && !signer) fail("--send needs --signer-module");
  const payer = signer?.address ?? (values.payer ? addressArg(values.payer, "--payer") : fail("without a signer module, name the paying wallet with --payer"));
  const plan = await planCancel(mcp, payer, addressArg(target!, "the vault"), PROGRAMS);
  console.log(plan.text);
  if (plan.status === "refused") fail(`\nThe transaction in the answer is not a cancel of this vault by this payer. Nothing was signed:\n${plan.problems.map((p) => `  - ${p}`).join("\n")}`, 3);
  if (plan.status === "ready") {
    if (!values.send || !signer) console.log("\nDry run: nothing signed, nothing sent.");
    else {
      console.log(`Cancelled: ${explorer(await signAndSend(plan.wire, signer))}`);
      console.log((await mcp.call("get_vault_status", { address: target })).text);
    }
  }
}
