// Check public fee destinations independently of the compiler and fixtures.
import { createRequire } from 'node:module';
import { readFileSync } from 'node:fs';
import assert from 'node:assert/strict';
const { PublicKey } = createRequire(new URL('../web/package.json', import.meta.url))('@solana/web3.js');
const { NETS, scheduledNet } = await import('../web/launch.js');
const { usdc, treasury, buyback } = NETS.mainnet;
const mint = new PublicKey(usdc);
assert.equal(usdc, 'EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v');
const token = new PublicKey('TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA');
const associated = new PublicKey('ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL');
const source = readFileSync(new URL('../LeanLaunch/Scheduled.lean',import.meta.url),'utf8');
for (const [name, owner] of Object.entries({ treasury, buyback })) {
  const [ata] = PublicKey.findProgramAddressSync([
    new PublicKey(owner).toBuffer(), token.toBuffer(), mint.toBuffer()
  ], associated);
  assert.equal(scheduledNet()[name+'Usdc'], ata.toBase58());
  const words = [0,8,16,24].map(i=>'0x'+ata.toBuffer().readBigUInt64LE(i).toString(16).padStart(16,'0'));
  assert.ok(source.includes('abbrev '+name+'ATA : Keys.W := ('+words.join(', ')+')'),name);
}
console.log('Both USDC destinations match the canonical SPL associated accounts.');
