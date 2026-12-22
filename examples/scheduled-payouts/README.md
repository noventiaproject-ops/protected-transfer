# Scheduled payouts: a template agent (devnet)

A small TypeScript agent that pays a list of recipients on a schedule, inside a spending limit its owner sets. It is built on the [demo agent](../demo-agent/) and adds three things: a schedule, a limit and a ledger.

Status: working logic with tests, devnet only, no outside review. It refuses a mainnet RPC URL.

## What it does

1. The owner writes a plan: recipients, amounts, times, repeat intervals and one spending limit.
2. A timer or a cron job calls `tick`. For each payout that is due, the agent:
   - checks the limit. A payout above the limit per payout is refused. A payout that does not fit into the current window waits for a later tick;
   - asks the Noventia recipient check and runs the lookalike check on its own payment history;
   - acts on the answer:

| Answer | What happens |
| --- | --- |
| allow, with a complete read | A direct token transfer to the recipient. |
| review, or allow with an incomplete read | The tokens go into the token vault. The owner can cancel while the window is open. |
| block | Nothing is sent. The payout stops and the reasons are logged. |
| the check cannot be read | Nothing is sent. The agent tries again on later ticks, 3 times by default, then stops. |

3. When the cancel window of a vault payout has passed, the next `tick` sends the release and the recipient is paid.
4. Every step is written to the ledger file and to the decision log.

## The spending limit

```json
"limit": { "perPayout": "50", "perPeriod": "200", "periodSeconds": 86400 }
```

- `perPayout`: the largest single payout, in token units.
- `perPeriod` over `periodSeconds`: the largest total inside any window of that length. The window slides: a payout counts from the moment it is sent until `periodSeconds` later.
- Tokens in the vault count against the limit. A cancelled payout stops counting. A payout that was blocked or refused does not count.

The limit is enforced by this code, off chain. It gives no on-chain guarantee: whoever holds the agent's key can sign any transfer. Keep in the agent wallet what it may spend and no more; the wallet balance is the limit the chain enforces.

## The cancel window

A "review" payout sits in the token vault for `cancelWindowSeconds` (30 to 86,400; 300 in the example config).

- Inside the window: `cancel <payout key>` returns all tokens to the agent wallet. The payout is closed and is not sent again.
- After the window: the sender can no longer cancel. The next `tick` releases the vault to the recipient. Anyone else can send that release too; the tokens go to the stored recipient either way.
- If a release keeps failing, for example because the recipient's token account is frozen, the sender can reclaim the tokens 7 days after the release time with the demo agent's `reclaim` command.

The vault rules themselves are described in the repository README and in the vault protocol description.

## No double payment

Each occurrence of a payout has a key, `<id>#<number>`, for example `contractor-anna#0`. Before the agent sends anything it writes a `started` event for that key. If the process stops between sending and recording the result, the occurrence stays in `started`. The agent then reports it as `unknown_outcome`, counts its amount against the limit and does not send it again. The owner looks at the wallet history and either leaves it or runs `retry <payout key>`.

A failed send is treated the same way: it stops and waits for `retry`.

A vault that the agent finds closed without a record of its own is marked `settled_elsewhere`: somebody else sent the release, or a cancel ran and the process stopped before recording it. The amount keeps counting against the limit and the payout is not sent again.

## Plan format

```json
{
  "limit": { "perPayout": "50", "perPeriod": "200", "periodSeconds": 86400 },
  "maxCheckAttempts": 3,
  "returnTo": "<your own wallet, optional: where revoke sends the agent balance>",
  "payouts": [
    { "id": "contractor-anna", "recipient": "<address>", "amount": "25", "firstAt": 1800000000, "everySeconds": 604800, "times": 4 },
    { "id": "one-off-refund", "recipient": "<address>", "amount": "3.5", "firstAt": 1800000000 }
  ]
}
```

`firstAt` is unix seconds and is compared with the cluster clock. `everySeconds` is 60 or more. Without `everySeconds` the payout happens once. With it and without `times` it repeats with no end. Occurrences missed while the agent was off are all due on the next tick, oldest first, and the limit paces them.

Keys are built from the id and the occurrence number. Once an id has ledger entries, keep its `firstAt` and `everySeconds` as they are; to change the schedule, end the old id with `times` and add a new id.

## Run it

Requirements: Node.js 22.18 or newer; `npm ci` in `client/`, in `examples/demo-agent/` and here. Get a key in the developer cabinet at noventia.xyz/cabinet.

```
cp config.example.json payouts.config.json     # set the recipients and the plan
export NOVENTIA_API_KEY=...                    # read from the environment only

node src/cli.ts tick   --config payouts.config.json --dry-run --from <agent address>
node src/cli.ts tick   --config payouts.config.json --signer-module ./signer.ts
node src/cli.ts status --config payouts.config.json --from <agent address>
node src/cli.ts cancel contractor-anna#0 --config payouts.config.json --signer-module ./signer.ts
node src/cli.ts retry  contractor-anna#0 --config payouts.config.json --from <agent address>
node src/cli.ts pause  --config payouts.config.json --from <agent address>
node src/cli.ts resume --config payouts.config.json --from <agent address>
node src/cli.ts log    --config payouts.config.json --from <agent address>
node src/cli.ts revoke --config payouts.config.json --signer-module ./signer.ts
```

The signer module is your own code and exports `getSigner()`, as in [the demo agent's template](../demo-agent/signer.example.ts). This example creates, reads and stores no key.

`tick --dry-run` runs the checks and prints what would happen. It sends nothing and writes nothing to the ledger.

Run the tests without a key: `npm test`.

To try `tick` with no Noventia key, add `--mock-check`. The recipient check is then a mock: no request is made to Noventia, every recipient gets one made-up decision (`review` by default, or `--mock-decision allow|review|block`), and the run and every payment line are labelled as a mock. It shows the paths of the agent and says nothing about a recipient.

```
node src/cli.ts tick --config payouts.config.json --dry-run --from <agent address> --mock-check
```

## Owner controls: pause, revoke, action log

`pause` stops the agent: every tick does nothing until `resume`, so no payout goes out and no vault payout is released by the agent. A cancel still works while the agent is paused. After `resume` the payouts that came due in the meantime go out on the next tick, inside the limit.

`revoke` takes the agent's access away and cannot be undone in the same ledger. In order:

1. the ledger is marked revoked, so every later tick does nothing;
2. each vault payout whose cancel window is open is cancelled and its tokens return to the agent wallet;
3. with `"returnTo": "<your own wallet>"` in the plan, the whole token balance of the agent wallet is sent to that wallet.

The result lists what was cancelled, what was swept, and `leftInVault`: vault payouts whose window had passed. Those tokens are on their way to the recipient, and anyone can send the release.

Pause and revoke are rules of this process and its ledger file. They are not enforced on chain: a copy of the agent's key that runs elsewhere does not read this ledger. A revoke is complete when the agent wallet is empty (the sweep above) and you delete the agent's key or stop using it.

`log` prints the action log, oldest action first: every step of the agent and every action of the owner.

```json
{ "at": "1800000350", "actor": "owner", "action": "revoke", "key": null, "recipient": null, "amount": null, "signature": null, "note": null }
{ "at": "1800000000", "actor": "agent", "action": "paid", "key": "contractor-anna#0", "recipient": "<address>", "amount": "25", "signature": "<signature>", "note": null }
```

`actor` is `agent` or `owner`. For the agent `action` is a ledger status (`started`, `paid`, `in_vault`, `released`, `settled_elsewhere`, `blocked`, `over_payout_limit`, `check_failed`, `failed`, `invalid`). For the owner it is `pause`, `resume`, `revoke`, `sweep`, `cancel` or `retry`. `at` is cluster time in unix seconds, `amount` is in token units.

## Devnet test runs: devnet USDC and pricing the amount for the check

The token vault program on devnet takes listed mints only, as on mainnet, and devnet USDC (`4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU`) is on its list. The example config names it. Test USDC for the agent's wallet comes from Circle's faucet, https://faucet.circle.com: choose Solana Devnet and paste the wallet's address. One vault of a listed mint has a ceiling; `fetchMintList` of the client reads the list and the ceilings.

The check reads mainnet, where the devnet USDC mint does not exist, so a check that looks at the size of a payment cannot value it. For test runs the config has an option:

```json
"noventia": { "priceAs": { "mint": "EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v", "decimals": 6 } }
```

With it the amount is priced as USDC for the check and paid in devnet USDC: the check request names the given mint with the same amount in token units, and the payment uses the configured `mint`. Every decision log line of such a payment carries `checkPricing` with the note "amount priced as USDC for the check, paid in a devnet test token". Leave the option out when the paid token is one the check can value.

A second option is a rule of the owner: `"vaultFromAmount": "5"` sends every payout of 5 tokens or more through the vault with its cancel window when the checks say allow. It only raises a decision: a block stays a block.

`scripts/devnet-run.ts` is one scripted devnet run that uses both options: a payout of 1 USDC (allow, paid directly), a payout of 5 USDC (allow, raised to review by the owner's rule, into the vault, then cancelled) and a payout of 20 USDC above the limit (refused by the agent). Its default mode is a dry run that reads no key file and no API key and sends nothing. Start it with `AGENT=<agent address> node scripts/devnet-run.ts`.

The run needs 6 devnet USDC in the agent's wallet. With less, the script stops before sending anything and names the faucet. It also reads the program's mint list first and stops when the mint is not on it.

With no API key and no devnet SOL, the same script runs on a test validator on your machine with `--send --mock-check` and a test mint of your own as `RUN_MINT`: the repository README, "Run it on your machine". `../demo-agent/scripts/make-test-mint.ts` makes that mint and lists it in the program of your validator. In that mode every verdict is an allow made up on your machine and every line says so.

## Live devnet run, 13 December 2026

This run is from before the mint list. It paid in a test token of that time and locked 1,000 tokens, which the list of today would refuse: the script now pays in devnet USDC with the amounts above.

`scripts/devnet-run.ts --send` ran once on devnet with the live recipient check of the staging API. One wallet was the agent and held the test tokens. Amount priced as USDC for the check, paid in a devnet test token.

| Payout | Check answer | What the agent did | Transaction |
| --- | --- | --- | --- |
| small, 5 tokens | allow (`no_warnings`, `young_recipient`) | paid directly | [`392sncdb…2deu`](https://explorer.solana.com/tx/392sncdbvLemZEYJmjjRvVdTxFF4r2NXFcEF5v8dMkbArdSn5sb8pW6xkgksBfxjphyfGF4yqSKWMRAUPDQo2deu?cluster=devnet) |
| large, 1,000 tokens | review (`young_recipient`, `large_amount`, `first_transfer`) | created a vault with a 300 s cancel window | [`NjXgvSvv…54ek`](https://explorer.solana.com/tx/NjXgvSvv1wHPLjSpKiXL93D5Q2uRDv5Vrkz2YyYer96GRi6exZt2dcUmhUKEkk24efdGb1zkkP5oDj94Aar54ek?cluster=devnet) |
| large, cancel | | cancelled inside the window, 1,000 tokens returned | [`58kt9a1U…sLJ5`](https://explorer.solana.com/tx/58kt9a1UtjvwrmwzsHbHVABAJdMum6N1oSgWmRYv6uoEoU7C38JPFvbc1y1SC1TQqMkoeXd1kdq1wcL98ERYsLJ5?cluster=devnet) |
| over, 2,000 tokens | not asked | refused by the limit per payout, nothing sent | |

Before the payouts the script minted the test tokens the run needed ([`4tTAju1r…MbQu`](https://explorer.solana.com/tx/4tTAju1rXhBLxWXPVrL5vQrPEhVpnk5yk1w3stTXpzc5AW1Wr7bhvG7zve3vZf4W1tFMvyNJTQYdaDWiRiWvMbQu?cluster=devnet)). The run made 2 recipient checks and its 7 checks of balances and outcomes passed. All four transactions are finalized. The vault `7mCTFXLEK4akLHsszmCFAXmv4qbkky3GkgaMrD2rJsz2` is closed.

What this run shows and what it leaves open:

- This is version 0 of the template. The agent's wallet holds the tokens and is the sender of the vault, so the cancel was signed by the agent's key and the tokens returned to the agent's wallet. An owner who wants the funds back depends on the process that holds that key.
- Version 1 changes this with create by a delegate (op 4 of the token vault program): the tokens stay in an account of the owner, the agent pays as an SPL delegate inside an approved amount, the owner is the sender of every vault, and a cancel returns the tokens to the owner. Devnet runs the token build with op 4 since 14 December 2026. On 15 December 2026 a signed create by a delegate was sent on devnet (1,000 test tokens into vault `7UXRJWYwdDBzfZTYjj6XGFwLPknpUU5cYVQkHSY9kMgT`) and the owner cancelled it: the tokens returned to the owner's token account. The signatures are in the [README of the repository](../../README.md#devnet-runs-of-15-december-2026). The run in the table above is the earlier one, of version 0.
- The run covered allow, review with a cancel, and the limit. A release after the window, a block answer and an unreadable check ran in tests only.
- One run on devnet with a test token. No outside review.

## Tests

```
npm test
```

17 tests run the real token vault program in LiteSVM with mocked recipient check answers: direct payouts and repeats, the vault path with cancel and with release, a vault closed by somebody else, both limits, block, a check that cannot be read, a failed send, an unrecorded send, a restart on the same ledger file, dry run, check pricing, pause and resume, revoke with the sweep, the action log, plan rules and the CLI refusals.

The tests make no network call. The one devnet run with the live recipient check is described above. The dry run of `scripts/devnet-run.ts` reads devnet and simulates its transactions.

## Limits of this template

- Classic SPL Token only, one mint per agent.
- One process at a time per ledger file. Two agents on the same file can pay twice.
- The limit, the schedule and the ledger live off chain, in this process and its files.
- A verdict is advice. The agent turns "block" into "do not pay"; a product that shows the verdict to a person can choose differently in the policy.
