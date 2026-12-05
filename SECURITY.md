# Security

## Report a vulnerability

Email **support@noventia.xyz** with:

- a description of the problem and what it lets someone do;
- the steps to reproduce it;
- the transaction signatures, program id and commit you used.

Please write to us before you open a public issue for a problem that could move funds.

We reply within 7 days. There is no reward for a report.

## Scope

- The Lean programs in `program/` and the two devnet deployments listed in [README.md](README.md).
- The clients and scripts in this repository.

Out of scope: the Solana runtime, the SPL Token program, RPC providers, explorers and wallets; social engineering;
use of Noventia's keys.

## Upgradeable programs

Both devnet programs are upgradeable and Noventia holds the upgrade authority until a final deployment (see
[README.md](README.md)).
