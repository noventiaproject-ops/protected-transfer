# An agent pays through a vault, over MCP

A small example for devnet. An agent wants to pay a wallet. It calls one tool of the Noventia MCP server,
`prepare_protected_payment`. The server runs the recipient check and answers a verdict and an unsigned transaction.
The agent reads that transaction, compares it with what it asked for, signs it with its own wallet and sends it.
The amount then waits in a vault for the timer. Until the timer ends the paying wallet can cancel and get
everything back. After it anyone can release the amount to the recipient.

The vault is one of the two programs of this repository. They are written in Lean 4, and the function that decides
every payout, `payoutStep`, has machine-checked theorems. What is proven, what is tested and what is trusted is in
the [README of the repository](../../README.md#what-is-proven-what-is-tested-what-is-trusted). Read that section
before you rely on the word "proven": the proofs are about that function, and the rest stands on tests.

## What happens

| Step | Who | What |
|---|---|---|
| 1 | agent | calls `prepare_protected_payment` with payer, recipient, amount, timer (and a mint for a token) |
| 2 | Noventia | runs the recipient check. `block`: no transaction, the call ends. `allow` or `review`: builds the create of a vault and simulates it |
| 3 | agent | parses the transaction and refuses it unless it is the asked one: one signer (the payer), one create of the vault program, the asked recipient, amount and timer ([src/inspect.ts](src/inspect.ts)) |
| 4 | agent's wallet | signs and sends it to devnet |
| 5 | anyone | `get_vault_status` says the state in plain words |
| 6 | paying wallet | `prepare_vault_cancel` answers the cancel; the wallet signs it. Possible until the timer ends |

What the agent does with the verdict:

| Verdict | The agent |
|---|---|
| `allow` | pays the recipient directly: one System Program transfer that it builds itself. No vault, no timer, no cancel. SOL in this example; with `--always-vault` it pays through the vault as for `review` |
| `review` | pays through the vault: steps 3 to 6 |
| `block` | pays nothing |

Noventia holds no key in this. It signs nothing and sends nothing. Step 3 is why the agent does not have to take the
transaction on trust: the check is one short file that you can read.

## Who can cancel

The wallet that signs the create is the sender of the vault, and the sender is the one who can cancel. In this
example that is the wallet the agent signs with. If the owner holds that wallet's key, the owner cancels with the
same command.

An owner who wants the agent to pay from the owner's funds with no power to cancel uses create by a delegate (op 4
of the token vault): the agent's key holds an SPL approval with a limit, the vault records the owner as its sender,
and cancel belongs to the owner alone. The runs below used it.

## Run it

Node 22.18 or newer. From this folder:

```
npm install
npm test
```

The tests need no key, no wallet and no network. They need the compiled programs: `scripts/build-program.sh` at the
root of the repository.

With no key, add `--mock-check` to `pay`:

```
node src/cli.ts pay --payer <a devnet wallet> --recipient <another wallet> --amount 10000000 --timer 300 --mock-check
```

The recipient check is then a **mock**. No request is made to Noventia or to a cluster, and no recipient is
checked. The verdict is made up on this machine: `review` by default, or the one named in
`--mock-decision allow|review|block`. With `review` the create of the SOL vault is built here with the client of
this repository, and the agent reads it the same way it reads one from the live server (step 3 of the table).
With `allow` the output describes the direct transfer and names no vault. The run
starts with a line that begins with `MOCK CHECK` and sends nothing. `--send`, `--mint`, `status` and `cancel`
need the live server.

A dry run against the live server. Nothing is signed and nothing is sent:

```
export NOVENTIA_API_KEY=...        # your key; keep it out of files you commit
node src/cli.ts pay --payer <your devnet wallet> --recipient <another wallet> --amount 10000000 --timer 300
```

Get a key in the developer cabinet at noventia.xyz/cabinet.

To send it on devnet, give the command a signer module. It is your code and exports
`getSigner(): Promise<TransactionSigner>`. This repository creates, reads and stores no key.
[../demo-agent/scripts/local-signer.ts](../demo-agent/scripts/local-signer.ts) is one for test runs: it reads the
keypair file of a test wallet that you made yourself and name in `KEYPAIR_PATH`.

```
node src/cli.ts pay --recipient <wallet> --amount 10000000 --timer 300 --send --signer-module ../demo-agent/scripts/local-signer.ts
node src/cli.ts status <vault>
node src/cli.ts cancel <vault> --send --signer-module ../demo-agent/scripts/local-signer.ts
```

The amount is in lamports (10000000 is 0.01 SOL; the SOL vault takes 1,000,000 lamports or more). With `--mint` the
payment is in a classic SPL token and the amount is in its raw units. The paying wallet needs devnet SOL for the
amount, the vault's deposit and the fee. The deposit returns when the vault closes.

| Variable | Default | Meaning |
|---|---|---|
| `NOVENTIA_API_KEY` | none, needed without `--mock-check` | Your key. Read from the environment, sent in the `Authorization` header, kept out of URLs and logs |
| `NOVENTIA_MCP_URL` | `https://core.noventia.app/mcp` | The MCP server |
| `RPC_URL` | `https://api.devnet.solana.com` | Where the signed transaction goes. The command checks that it is devnet before it signs |

Exit codes: 0 done, 1 the verdict was block, 2 wrong arguments or no key, 3 the transaction in the answer was
refused before signing, 4 the cluster refused or did not confirm it, 5 the server could not be asked or refused
the call.

## What was run, and what was not

- The nine tests in [test/agent.test.ts](test/agent.test.ts): the whole path with a stand-in for the MCP server, the
  transaction the agent accepts run against the compiled SOL vault program in LiteSVM (create, then the payer's
  cancel), ten transactions that differ from the asked one and are refused, the handling of the key, the command
  with `--mock-check` and with wrong arguments, the transaction the mock builds, and the direct transfer of an
  allowed payment run in LiteSVM.
- The command of this folder ran with `--mock-check` only. It has not been run against the live server or sent on devnet by us: that needs a key
  and a wallet, and this repository holds neither. The token path (`--mint`) of the transaction check is not covered by a test here.
- The vault programs themselves ran on devnet on 15 December 2026 with a signed create and a cancel by the owner.
  Those runs came from the scheduled payouts agent and from a payment service built on the same client. This
  command made none of them. Their five signatures, on [Solana Explorer](https://explorer.solana.com/?cluster=devnet):

| What | Signature |
|---|---|
| create by the agent's key as a delegate, 1,000 test tokens into vault `7UXRJWYwdDBzfZTYjj6XGFwLPknpUU5cYVQkHSY9kMgT` | [`5FXbcb1W…yrcQy`](https://explorer.solana.com/tx/5FXbcb1WVVuDFUfAwwV93RiXGfbLCd8v6sHcq2BUbYuotcp6aB92MQPcMkfAsjVQRqFjtMGYtkQPRbEKfi3yrcQy?cluster=devnet) |
| cancel signed by the owner: the 1,000 tokens returned to the owner's token account | [`4uakwGwf…UNUcS`](https://explorer.solana.com/tx/4uakwGwfhjFPhY8t4cJ8nQKdrfvuQuFA44uXxDRebpFYgAEdymaDk1it9gxZnT1DrH25wFyRHMJ9QuQrCUhUNUcS?cluster=devnet) |
| revoke of the agent's approval, signed by the owner | [`42gYNf4q…hB8hi`](https://explorer.solana.com/tx/42gYNf4q1rjV7YL5cdhHByX8QeyKMSAfjZdymKXCEhWJ4NiwRYei4uwttV7WLvrhkBYpsa2iLJJyN8Nk5obhB8hi?cluster=devnet) |
| create by a payment service, 2 test tokens into vault `CnxybUiGyukn8jXJziv9gHAZKUNHXUUQmEbjRKSQrhuZ` | [`ydQg4r3F…xHQ6t`](https://explorer.solana.com/tx/ydQg4r3FY8zF2be7haEQrM5ZYGGYCNNVJrS47nK11YqFq4tmcgpp71vo1vS7o8Ut3VGt4o8cMvGm7WGwiTxHQ6t?cluster=devnet) |
| cancel: the 2 tokens returned to the wallet that paid | [`5cDKEehy…8qbqE`](https://explorer.solana.com/tx/5cDKEehyKNYusmqZwzMxfDnsN2FYG3kU6JgmWY1P7uRAtjutPKLeHk63jCF6NQa9kX98ntEaLUbhrrCqKvW8qbqE?cluster=devnet) |

The recipient check reads the mainnet history of the two addresses, as every check does. The transaction is for
devnet. Neither program is on mainnet.

## Files

```
src/mcp.ts       the MCP client: initialize, tools/list, tools/call over HTTP
src/inspect.ts   reads an unsigned legacy transaction and compares it with what was asked
src/agent.ts     the two decisions: may this create be signed, may this cancel be signed
src/direct.ts    the direct transfer of an allowed payment
src/mock.ts      the stand-in of --mock-check: a made-up verdict and a create built on this machine
src/cli.ts       pay, status, cancel
```
