import { test } from 'node:test';
import assert from 'node:assert/strict';
import { PublicKey } from '@solana/web3.js';
import { createHash } from 'node:crypto';
import * as L from '../launch.js';

const k = n => new PublicKey(Buffer.alloc(32,n));
const program = k(2), seed = Buffer.from('rewards');
const [destination,destBump] = PublicKey.findProgramAddressSync([seed],program);
const valid = {program, seed, destination, destBump};
const request = {program:k(3), contributor:k(4),receipt:k(5),amount:10000000n};
const sale = protocol => ({...request,L:{key:k(6),quote:0,protocol}});

test('protocol destination must match the exact recorded program, seeds and bump',()=>{
  for (const protocol of [valid, null, {...valid, destination:String(destination),program:String(program)}]) {
    assert(L.validHandover(protocol));
    assert.doesNotThrow(()=>L.contribute(sale(protocol)));
  }
  for(const patch of [{destBump:destBump+256},{destBump:undefined},{destBump:-1},{destination:k(7)},
    {program:k(9)},{seed:Buffer.alloc(33)},{seed:Buffer.from('wrong')}]) {
    assert(!L.validHandover({...valid,...patch}));
    assert.throws(()=>L.contribute(sale({...valid,...patch})),/Invalid protocol destination/);
  }
});

test('a matching raw hash on curve blocks announcement and contributions without blocking refunds',()=>{
  let bump=0;
  const raw=b=>new PublicKey(createHash('sha256').update(seed).update(Buffer.from([b]))
    .update(program.toBuffer()).update('ProgramDerivedAddress').digest());
  while (bump<256 && !PublicKey.isOnCurve(raw(bump).toBytes())) bump++;
  assert(bump<256);
  const bad = {...valid, destBump:bump,destination:raw(bump)};
  assert.equal(L.destination(seed,bump,program),null);
  assert.throws(()=>L.announce({launch:k(6),program:k(3),protocol:{...bad,bump}}),/Invalid protocol destination/);
  assert.throws(()=>L.contribute(sale(bad)),/Invalid protocol destination/);
  assert.throws(()=>L.finalize(sale(bad)),/Invalid protocol destination/);
  assert.doesNotThrow(()=>L.refund(sale(bad)));
});
