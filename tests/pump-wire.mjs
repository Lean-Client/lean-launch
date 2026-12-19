// Only public transaction fields and the locally simulated sale record cross
// this boundary. Compare the website builders with the instructions LiteSVM
// executes, using the script's own snapshot decoder.
import { strict as assert } from 'node:assert';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import {
  PUMP_ID, decodePump, parsePumpAccounts, pumpAnnounceIx, pumpFinalizeIx, pumpQuote, samePump,
} from '../web/pump.js';

const [dir, program, launch, launcher, payer, sale, immediate] = process.argv.slice(2);
const state = Buffer.from(sale, 'hex');
const load = (owner, file) => ({owner, data:readFileSync(join(dir, file))});
const params = parsePumpAccounts(
  load(PUMP_ID, 'global.bin'),
  load('pfeeUxB6jkeY1Hxd7CsFCAjcbHA9rWtchMGdZ6VojVZ', 'fee_config.bin'),
);
const decoded = decodePump(state);
assert(samePump(decoded, params));
const {name, symbol, uri} = decoded;
const walletBps = state.readUInt16LE(14);
const walletCap = walletBps ? 0n :
  BigInt(state.readUInt32LE(356)) + (BigInt(state.readUInt32LE(372)) << 32n);
const opens = Number(state.readBigUInt64LE(184));
const closes = Number(state.readBigUInt64LE(192));
const start = immediate === 'true' ? 0 : opens;
const end = immediate === 'true' ? closes - opens : closes;
const soft = state.readBigUInt64LE(208);
const hard = state.readBigUInt64LE(216);
const announce = pumpAnnounceIx({
  program, launch, launcher, name, symbol, uri, start, end, soft, hard,
  walletCap, walletBps, fill:state[600], params,
});
const finish = pumpFinalizeIx({program, launch, payer, params});
const {tokens, used} = pumpQuote(params, hard);
for (const ix of [announce, finish]) {
  console.log([ix.programId, ix.data.toString('hex'),
    ...ix.keys.map(k => [k.pubkey, k.isSigner, k.isWritable].join(','))].join(' '));
}
console.log(tokens.toString(), used.toString());
