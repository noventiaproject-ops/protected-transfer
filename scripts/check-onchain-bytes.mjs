#!/usr/bin/env node
// Read only. Compares the two built programs with (1) the hashes recorded in REVIEW.md and (2) the bytes devnet holds.
// No key, no transaction: two getAccountInfo calls per program on a public RPC.
//
//   node scripts/check-onchain-bytes.mjs [--chain=must|report|skip]
//
//   must    a difference from the chain fails the run (default)
//   report  a difference from the chain is printed and the run goes on (a branch whose build is not deployed yet)
//   skip    the chain is not read
// RPC_URL overrides the RPC (default https://api.devnet.solana.com). An RPC that does not answer is reported as
// "not read" with exit code 3, so a caller can tell it from a difference (exit code 1).
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const ROOT = join(dirname(fileURLToPath(import.meta.url)), '..');
const RPC = process.env.RPC_URL ?? 'https://api.devnet.solana.com';
const mode = (process.argv.find((a) => a.startsWith('--chain=')) ?? '--chain=must').slice(8);
if (!['must', 'report', 'skip'].includes(mode)) {
  console.error('usage: check-onchain-bytes.mjs [--chain=must|report|skip]');
  process.exit(2);
}

const ids = JSON.parse(readFileSync(join(ROOT, 'config/devnet-program-ids.json'), 'utf8'));
const idOf = (name) => {
  const hit = Object.entries(ids).find(([k, v]) => typeof v === 'string' && (name.includes('token') ? /token/i.test(k) : /sol/i.test(k) && !/token/i.test(k)));
  if (hit === undefined) throw new Error(`config/devnet-program-ids.json has no id for ${name}`);
  return hit[1];
};

const review = readFileSync(join(ROOT, 'REVIEW.md'), 'utf8');
const block = review.split('<!-- current-devnet-build:begin -->')[1]?.split('<!-- current-devnet-build:end -->')[0] ?? '';
const recorded = new Map([...block.matchAll(/^([0-9a-f]{64}) {2}(protected_transfer(?:_token)?\.so)/gm)].map((m) => [m[2], m[1]]));
if (recorded.size !== 2) {
  console.error('REVIEW.md: expected two lines in the current-devnet-build block');
  process.exit(1);
}

const sha = (b) => createHash('sha256').update(b).digest('hex');
const B58 = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
const b58 = (bytes) => {
  let n = BigInt('0x' + Buffer.from(bytes).toString('hex'));
  let s = '';
  while (n > 0n) {
    s = B58[Number(n % 58n)] + s;
    n /= 58n;
  }
  for (const b of bytes) {
    if (b !== 0) break;
    s = '1' + s;
  }
  return s;
};

class NotRead extends Error {}
async function rpc(method, params) {
  let last = '';
  for (let attempt = 0; attempt < 5; attempt += 1) {
    try {
      const res = await fetch(RPC, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ jsonrpc: '2.0', id: 1, method, params }), signal: AbortSignal.timeout(20_000) });
      if (res.ok) {
        const body = await res.json();
        if (body.error === undefined) return body.result;
        last = `RPC error ${String(body.error.code)}`;
      } else {
        last = `HTTP ${String(res.status)}`;
      }
    } catch (err) {
      last = err instanceof Error ? err.name : 'error';
    }
    await new Promise((r) => setTimeout(r, 2000 * (attempt + 1)));
  }
  throw new NotRead(`${method}: ${last}`);
}

/** The program as the chain holds it: the program data account is a 45-byte header, the program, then zeros. */
async function onChain(programId) {
  const program = await rpc('getAccountInfo', [programId, { encoding: 'base64', commitment: 'finalized' }]);
  if (program?.value == null) throw new Error(`${programId} is not on this cluster`);
  const head = Buffer.from(program.value.data[0], 'base64');
  const dataAddress = b58(head.subarray(4, 36));
  const info = await rpc('getAccountInfo', [dataAddress, { encoding: 'base64', commitment: 'finalized' }]);
  const data = Buffer.from(info.value.data[0], 'base64');
  return { slot: data.readBigUInt64LE(4), authority: data[12] === 1 ? b58(data.subarray(13, 45)) : 'none', body: data.subarray(45) };
}

let differs = false;
let notRead = false;
for (const [name, want] of recorded) {
  const file = readFileSync(join(ROOT, 'program/build', name));
  const built = sha(file);
  const sameAsReview = built === want;
  console.log(`${name}: built ${built} (${String(file.length)} bytes)`);
  console.log(`  REVIEW.md   ${want}  ${sameAsReview ? 'same' : 'DIFFERENT'}`);
  if (!sameAsReview) differs = true;
  if (mode === 'skip') continue;
  const id = idOf(name);
  try {
    const chain = await onChain(id);
    const head = chain.body.subarray(0, file.length);
    const same = chain.body.length >= file.length && head.equals(file) && chain.body.subarray(file.length).every((b) => b === 0);
    console.log(`  devnet ${id}, last deploy slot ${String(chain.slot)}, upgrade authority ${chain.authority}`);
    console.log(`  on chain    ${sha(head)}  ${same ? 'same bytes, zeros after them' : 'DIFFERENT'}`);
    if (!same) {
      if (mode === 'must') differs = true;
      else console.log('  (reported only: this build is not what devnet runs)');
    }
  } catch (err) {
    if (!(err instanceof NotRead)) throw err;
    notRead = true;
    console.log(`  on chain    not read (${err.message})`);
  }
}
if (differs) {
  console.error('RESULT: a difference was found');
  process.exit(1);
}
if (notRead) {
  console.error('RESULT: the recorded hashes are the same; the chain was not read');
  process.exit(3);
}
console.log(mode === 'skip' ? 'RESULT: the built programs equal the recorded hashes' : 'RESULT: the built programs equal the recorded hashes; the chain was compared');
