# Demo agent: check before paying, protect when in doubt (devnet)

A small TypeScript payment agent another team can copy. It pays USDC (classic SPL Token) to a list of
recipients and, **before each payment**:

1. asks the **Noventia recipient check** over REST (`POST /v1/public/recipient`),
2. runs the **lookalike check** (`client/src/lookalike`) on the agent's **own** payment history,
3. combines both into one decision and acts:
   - `allow` with a complete read → a direct SPL Token `TransferChecked` to the recipient's associated token account,
   - `review` (and `allow` without a complete read) → a **protected transfer** through this repo's token vault program (`create` with a short timer; default 60 s, range 30 s to 24 h),
   - `block` → nothing is sent; the reasons are logged,
   - check failed (unreachable, timeout, HTTP error, malformed answer) → **nothing is sent** by default.
4. logs every decision as a JSON line with its evidence, plus one readable line.

It is an off-chain example. Nothing here is on chain except the transactions it sends with **your** signer.
It is meant for **devnet**: it refuses a mainnet RPC URL and any cluster whose genesis hash is not devnet's.

## Noventia API: what is real and what is not

The recipient check follows Noventia's **public** documentation, read on 1 December 2026:

- https://noventia.xyz/developers, sections "A recipient, before a transfer", "The verdict", "Error codes"
- https://github.com/noventiaproject-ops/noventia-api-examples (MIT, `typescript/noventia.ts`: same base URL, same env names)

| | As documented |
|---|---|
| Base | `https://core.noventia.app/v1/public` (override with `NOVENTIA_API_BASE`) |
| Call | `POST /recipient` |
| Auth | header `Authorization: Bearer <key>` |
| Body | `{ "from": "<wallet>", "to": "<address>", "mint": "<mint, optional>", "amount": "<whole number in the smallest units, optional>" }` |
| Answer | `verdict: { decision: "allow" \| "review" \| "block", complete, reasons: [{ code, decision, messageCode, text, params, factIds, proofs }] }`; proofs are "transaction signatures or an account at a slot" |
| Refusal | `{ "error": { code, message, messageCode, params } }` with 401 / 400 / 404 / 429 / 502 / 503 |

What this code assumes beyond that:

- It reads **only** `verdict`. The docs show a recipient *verdict* but not a full recipient answer, so every
  other field is logged as returned (`noventia.answer`) and nothing depends on it.
- An answer without `verdict`, with a decision other than the three, or with no reasons is treated as
  **malformed** (the docs say a verdict is always present with at least one reason).
- The test answers are built in the documented shape. The `review` answer is the documented example verbatim;
  the `allow` / `block` reason codes (`earlier_transfer`, `not_a_wallet`) are documented codes; every
  signature and slot inside them is test data.
- No test and no part of this repo calls a live Noventia URL. Keys are given by hand during early access
  (see the docs page); this repo has none.

`NoventiaCheckClient` (`src/noventia.ts`) is a one-method interface, so you can swap the HTTP client for
Noventia's MCP tool `check_recipient` or your own wrapper.

Noventia's docs say a verdict is advice ("A block is advice"): Noventia holds no funds and signs for no one.
This agent turns that advice into a conservative default: `block` means no payment. Change `policy` if your
product shows the verdict to a person who decides instead.

## Decision flow

```
            Noventia verdict (or onCheckFailure if the check failed)
                         │
                         ▼
     lookalike risk on the agent's own history ── escalates, never lowers
                         │
      allow (complete) ─► TransferChecked     review ─► token vault (timer 60 s default)     block / skip ─► nothing
```

Rules (`src/policy.ts`):

1. Start from the Noventia decision as returned. An `allow` whose `verdict.complete` is not exactly `true`
   (false, missing, or not a boolean) is treated as `review`, and the log's `policy.why` says
   `incomplete verdict: allow with complete=<false|missing> -> review`; https://noventia.xyz/developers ("The verdict") says that with `complete: false` the decision is
   `review` or `block`; this rule still treats an incomplete or missing `allow` as review. `review` and `block` are not changed by `complete`. If the check failed, use `policy.onCheckFailure`:
   `"skip"` (default: no payment) or `"review"` (pay only through the vault).
2. Apply the lookalike finding. Each level maps to one rule:
   `"none"` (no change), `"toReview"` (allow → review), `"oneStep"` (allow → review, review → block), `"block"`.
3. Escalation only goes up (`block` > `review` > `allow`). A failed check that resolved to `skip` stays `skip`.

| Lookalike result | Default rule | Effect |
|---|---|---|
| `high`: the recipient imitates an address the agent paid **and** dusted the agent (or planted fake history) | `oneStep` | allow → review, review → block |
| `medium`: one of the two | `toReview` | allow → review |
| `none` | — | no change |
| check failed (RPC error) | `toReview` | allow → review |

The lookalike rule here is the client's default. Noventia's own
`look_alike_address` reason compares opening and closing characters by its own rule; both can fire, and the stricter outcome wins.

## Files

```
examples/demo-agent/
  src/noventia.ts     NoventiaCheckClient, HttpNoventiaClient (documented API), parseVerdict, redaction
  src/policy.ts       decide(): Noventia + lookalike -> allow / review / block / skip
  src/agent.ts        DemoAgent: pay(), payAll(), vaultStatus(), cancel(), release(), reclaim()
  src/chain.ts        Chain interface; KitDevnetChain (devnet RPC + your signer, genesis check)
  src/lookalike.ts    lookalike check on the agent's history (sender = the agent)
  src/spl.ts          TransferChecked builder, exact decimal amounts
  src/log.ts          JSON lines + readable lines, redacted
  src/cli.ts          command line
  src/test-mint.ts    instructions for a test token of your own (no second key: the mint address comes from a seed)
  scripts/make-test-mint.ts   makes that token on a local test validator and lists it in the token vault program there
  scripts/local-signer.ts     a signer module that reads the keypair file you name in KEYPAIR_PATH
  scripts/sol-full-cycle.ts   a SOL vault from start to end: create, wait for the timer, release, with the balances
  scripts/delegate-create.ts  create by a delegate (op 4) on a local test validator: approve, create, cancel by the owner
  signer.example.ts   template for YOUR signer module (only throws)
  config.example.json
  test/agent.test.ts  LiteSVM + mocked Noventia + recorded-style history
```

It imports the token vault builders from `../../client/src/token` and the lookalike check from
`../../client/src/lookalike`.

## Environment

| Variable | Needed | Use |
|---|---|---|
| `NOVENTIA_API_KEY` | for `pay` without `--mock-check` | Your Noventia key. Read from the environment only. Sent only in the `Authorization` header. Never logged, never in a URL, never in an error. |
| `NOVENTIA_API_BASE` | no | Override the documented base URL (e.g. a staging core you were given). |

## Config (`agent.config.json`, copy `config.example.json`)

| Key | Default | Meaning |
|---|---|---|
| `rpcUrl` | — | A **devnet** RPC (e.g. `https://api.devnet.solana.com`), or a test validator on your machine (`http://127.0.0.1:8899`). Mainnet URLs are refused. |
| `mint` | — | Classic SPL Token mint. Devnet USDC is `4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU` per Circle's [USDC contract addresses](https://developers.circle.com/stablecoins/usdc-contract-addresses) (Solana Devnet, 6 decimals; test USDC from https://faucet.circle.com). Token-2022 mints are refused. |
| `programId` | — | The `protected_transfer_token` program the agent sends to. The example config names the devnet deployment, `8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo` (`config/devnet-program-ids.json`); a test validator on your machine loads the same program at the same id. For a deployment of your own, put its id here. |
| `reviewTimerSeconds` | 60 | Vault timer for `review` (30..86400; the program allows 1..86,400 s). `reviewTimerMinutes` is still accepted as minutes × 60 when this field is omitted. |
| `vaultFromAmount` | none | A rule of your own, in token units: a payment of this amount or more goes through the vault when the checks say allow. It only raises a decision. |
| `noventia.baseUrl`, `noventia.timeoutMs` | documented base, 10000 | |
| `policy.onCheckFailure` | `"skip"` | `"skip"` or `"review"`. |
| `policy.lookalike.high` / `.medium` / `.onFailure` | `oneStep` / `toReview` / `toReview` | `none`, `toReview`, `oneStep`, `block`. |
| `policy.lookalike.incomplete` | `toReview` | The rule when the scan found nothing and stopped at `lookalikeMaxSignatures`: older history was not read. Raise `lookalikeMaxSignatures` for an agent with a long history. |
| `lookalikeMaxSignatures` | 200 | How much of the agent's history the lookalike check reads. |
| `createRecipientAta` | true | Create the recipient's ATA (idempotent; the agent pays its rent) on direct pay and on release. |
| `logFile` | stdout | JSON lines. The readable lines go to stderr. |
| `vaultsFile` | `vaults.jsonl` | Vaults this agent created, for cancel / release / reclaim later. |
| `recipients` | — | `[{ "address": "...", "amount": "1.25" }]`, amounts in token units (exact; at most the mint's decimals). Also `--to <address>:<amount>`. |

## Run (devnet)

You supply the signer. The agent **refuses to send anything without it**, and this repo never creates,
derives, loads or stores a key.

Get a key in the developer cabinet at noventia.xyz/cabinet.

```sh
cd examples/demo-agent && npm install
cp config.example.json agent.config.json         # set the recipients (the example names one made-up devnet address)
cp signer.example.ts signer.ts                   # implement getSigner() with YOUR wallet / KMS
export NOVENTIA_API_KEY=...                      # your key; never commit it

# checks and log only, nothing sent, no signer needed:
node src/cli.ts pay --config agent.config.json --dry-run --from <agent address>
# pay:
node src/cli.ts pay --config agent.config.json --signer-module ./signer.ts
```

The agent's wallet needs devnet SOL for fees and rent and a USDC associated token account with a balance.
`KitDevnetChain` (real RPC sending) is **not exercised by the tests**, which make no network calls.

### Run without a key

Run the tests without a key: `npm test`. They need no Noventia key, no wallet and no network.

To try the agent itself with no Noventia key, add `--mock-check` to `pay`:

```sh
node src/cli.ts pay --config agent.config.json --dry-run --from <agent address> --mock-check
node src/cli.ts pay --config agent.config.json --signer-module ./signer.ts --mock-check --mock-decision allow
```

The recipient check is then a **mock**. No request is made to Noventia. Every recipient gets one made-up decision:
`review` by default (the path through the vault), or the one named in `--mock-decision allow|review|block`. The
run starts with a line that begins with `MOCK CHECK`, every payment line shows the reason code `mock_check`, and
the logged answer carries `"mock": true`. A mock run shows what the agent does with each decision. It says nothing
about a recipient. The lookalike check on the agent's own history still runs for real.

The first of the two commands runs with the example config as it is: `config.example.json` names a devnet
mint and one made-up devnet recipient, and a dry run sends nothing, so the wallet in `--from` needs no tokens of
that mint and no devnet SOL. The run then starts with a note that the agent holds none of the mint and goes on to
the plan. A run that pays needs the tokens: the agent's wallet must hold the mint named in `mint`. The token
vault program on devnet takes listed mints only, and devnet USDC is on its list. Get test USDC for the agent's
wallet at Circle's faucet, https://faucet.circle.com (choose Solana Devnet and paste the wallet's address).

With no devnet SOL, run the agent on a test validator on your machine: the repository README, "Run it on your
machine". Set `rpcUrl` to `http://127.0.0.1:8899`, `programId` to `8F9a5e1k4VsgUtiT43ZbdrvrRL3Rb8ptumqmqE2aomVo`
and `mint` to a test mint of your own. `scripts/make-test-mint.ts` makes one (6 decimals, your wallet is the mint
authority) and lists it in the token vault program of your validator, which works when the validator was started
with your wallet as the upgrade authority, as that README block shows. `scripts/local-signer.ts` is a signer module that reads the keypair file you name in `KEYPAIR_PATH`.

### Later: settle a vault the agent created

```sh
node src/cli.ts vaults  --config agent.config.json --from <agent address>          # live?, canCancel / canRelease / canReclaim
node src/cli.ts cancel  <state> --config agent.config.json --signer-module ./signer.ts   # sender, before the timer
node src/cli.ts release <state> --config agent.config.json --signer-module ./signer.ts   # anyone, after the timer
node src/cli.ts reclaim <state> --config agent.config.json --signer-module ./signer.ts   # sender, from releaseAt + 7 days
```

Times are cluster time (the Clock sysvar), as the program checks them. Release is permissionless: the
recipient or anyone else can send it with the client's `getTokenReleaseInstruction` without this agent.

## Log

One JSON line per payment (`event: "payment"`), with: `sender`, `recipient`, `mint`, `amountUi`, `amountRaw`,
`noventia` (`decision`, `complete`, `reasons` with their `proofs` as returned, and the whole `answer`; or
`failure`, `status`, `code`, `message`), `lookalike` (`risk`, `reasons`, `matches` with the evidence
transactions, `dustFromRecipient`, `spoofedPaymentsToRecipient`), `policy` (`base`, `escalation`, `final`,
`why`), `action` (`direct` / `vault` / `none`), `status` (`sent` / `not_sent` / `planned` / `failed` /
`invalid`), `signature`, and for a vault `vault.state`, `nonce`, `vaultTokenAccount`, `releaseAt`.
`cancel` / `release` / `reclaim` log one line each. Every line passes through redaction of the key.

## Test

```sh
cd client && npm install && cd ../examples/demo-agent && npm install
bash ../../scripts/build-program.sh        # if program/build/protected_transfer_token.so is missing
npm test && npm run typecheck
```

17 tests, local only: the real `protected_transfer_token.so` in LiteSVM with LiteSVM's SPL Token and ATA
programs, signature checks off, fixed test addresses, mocked Noventia HTTP (allow, review, block, 503,
non-JSON, no verdict, unknown decision, timeout, network error), a hand-built history of the agent replayed
offline for the lookalike check, and the global `fetch` replaced so any real network call fails the run.

- allow → the recipient's ATA receives the amount; the request matches the documented call
- review → tokens in the vault, none at the recipient; early release refused; release by a stranger after the timer reaches the recipient
- allow with `complete: false` → vault; allow with `complete` missing → vault; allow with `complete: true` → direct
- block → no balance change, not even a fee
- every check failure → no payment; `onCheckFailure: "review"` → vault only
- lookalike: high allow → review, high review → block, medium allow → review, check failure allow → review, the real payee stays allow
- cancel before the timer, reclaim after 7 days, a non-sender refused
- dry run sends nothing; Token-2022, bad amounts, paying itself refused
- CLI refuses without a signer, without `NOVENTIA_API_KEY`, with a mainnet URL, with a program id that is not an address
- mock check: review goes to the vault, allow is paid directly, block sends nothing, every line carries the mock label; the CLI needs no key with `--mock-check`
- a test mint of your own: made from the wallet and a seed, minted by the wallet, used by the agent
- the owner's own rule: an allow of `vaultFromAmount` or more goes through the vault, a smaller one is paid directly, a block stays
- the cluster check: devnet from any URL, a test validator on a localhost URL, mainnet and testnet refused
- **the key never appears**: a distinctive fake key is used everywhere, the mocked server echoes it in a 503
  body and a network error; the last test scans every JSON and readable line written by all tests and fails
  on any occurrence (and checks `inspect`, `JSON.stringify` and `String` of the client). Removing both
  redaction layers (client and log) makes it fail; this was checked.

## Security notes

- **No Noventia key on chain.** The vault program has no Noventia key, account or role. Noventia only answers a check.
- **The agent holds its own key, which you provide** through your signer module. This code never creates,
  derives, loads or stores a key, and refuses to send without one.
- **The vault is the sender's PDA** (`[nonce u32 LE, sender]` under the program). Only the agent (stored
  sender) can cancel before the timer or reclaim after 7 days; anyone can release to the stored recipient.
- The vault token account is created and funded in the **same transaction** as `create`, so a failed create
  leaves nothing behind.
- The Noventia key goes only into the `Authorization` header. All output is redacted.
- Devnet only: mainnet URLs and non-devnet genesis hashes are refused.

## Copy it in about an hour

1. (10 min) Copy `examples/demo-agent/` and `client/src/{token,sol,lookalike}`; fix the relative imports.
2. (10 min) Write `signer.ts` returning your `TransactionSigner`; fill `agent.config.json` (program id, mint, recipients).
3. (10 min) Get a Noventia key (docs page), `export NOVENTIA_API_KEY=...`, run `pay --dry-run` and read the log.
4. (15 min) Choose your policy: `onCheckFailure`, the lookalike rules, the review timer.
5. (15 min) Run `npm test`, then one small devnet payment per path; check `vaults` and settle one vault.
