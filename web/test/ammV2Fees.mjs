// Offline. Loader fixtures are local release binaries at deterministic public addresses.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { existsSync, readFileSync } from 'node:fs';
import { PublicKey } from '@solana/web3.js';
import * as L from '../launch.js';
import { verifyV2, V2_AMM, V2_GENESIS, announceV2, decodeLaunchV2 } from '../ammV2.js';
import { FIXED_V2_FEES, validateV2Fees, validateV2Reserves, encodeV2Fees, decodeV2Fees,
  protocolV2Rate, endingV2Fee } from '../ammV2Fees.js';

const MAX = (1n << 64n) - 1n;
const k = x => new PublicKey(Buffer.alloc(32,x));
const key = (d,o,p) => d.set(new PublicKey(p).toBytes(),o);
const complex = {
  mode:2, schedule:2, byTime:true, adjustable:true, dynamic:true,
  cliff:23_456_789n, periods:8n, frequency:42n, reduction:250n,
  compound:4721, filter:31, decay:120, dynamicReduction:5000, maxVolatility:5214411, control:9900123,
  virtualA:(5n << 32n) + 7n, virtualB:(11n << 32n) + 13n, activationDelay:2678400n,
};

test('creator wire format uses 74 bytes around the LP address, including high virtual words',()=>{
  const bytes = encodeV2Fees(complex);
  assert.deepEqual(decodeV2Fees(bytes),complex);
  const record = Buffer.from(bytes);
  assert.equal(record.length,74);
  assert.deepEqual([...record.subarray(0,4)],[58,1,8,0]);
  for (const [off,expected] of [[8,4721],[10,0],[28,31],[30,120],[32,5000]])
    assert.equal(record.readUInt16LE(off),expected);
  for (const [off,expected] of [[4,23456789],[34,5214411],[38,9900123],[42,7],[46,5],[50,13],[54,11]])
    assert.equal(record.readUInt32LE(off),expected);
  for (const [off,expected] of [[12,42n],[20,250n],[58,2678400n],[66,0n]])
    assert.equal(record.readBigUInt64LE(off),expected);
  for (const [i,b] of [[0,64],[0,3],[0,12],[1,2],[10,1],[11,1],[66,1],[73,1]]) {
    const bad = bytes.slice();
    bad[i] = b;
    assert.throws(()=>decodeV2Fees(bad));
  }
  assert.throws(()=>decodeV2Fees(new Uint8Array(74)));
  assert.throws(()=>decodeV2Fees(bytes.slice(1)));
});

test('AMM fee boundaries, integer rounding and scheduled minimum are checked before signing',()=>{
  assert.equal(protocolV2Rate(4999999n),2499999n);
  assert.equal(protocolV2Rate(5000000n),2500000n);
  assert.equal(protocolV2Rate(10000000n),2500000n);
  assert.equal(protocolV2Rate(31000000n),4600000n);
  assert.equal(endingV2Fee({cliff:500000n}),500000n);
  assert.equal(endingV2Fee({cliff:890000000n}),890000000n);
  assert.equal(endingV2Fee({...complex,cliff:8000000n,periods:4n,reduction:5000n}),500000n);
  assert.equal(endingV2Fee({...complex,schedule:1,cliff:500008n,reduction:1n}),500000n);
  assert.equal(endingV2Fee({...complex,schedule:1,cliff:500001n,reduction:1n,periods:1n,frequency:MAX}),500000n);
  for(const t of [
    {cliff:499999n}, {cliff:890000001n}, {cliff:500000}, {cliff:500000n,feeBps:1},
    {cliff:1000000n,frequency:1n}, {cliff:1000000n,control:1}, {...complex,periods:65536n},
    {...complex,frequency:MAX}, {...complex,compound:10001}, {...complex,mode:1},
    {...complex,virtualA:-1n}, {...complex,virtualB:MAX+1n}, {...complex,activationDelay:2678401n},
    {...complex,byTime:false,activationDelay:6696001n}, {...complex,cliff:7999999n,periods:4n,reduction:5000n},
    {...complex,dynamicReduction:10000}, {...complex,filter:120}, {...complex,decay:65536},
    {...complex,control:16777216}, {...complex,maxVolatility:16777216}, {...complex,adjustable:1},
    {...complex,schedule:1,cliff:500007n,reduction:1n}, {...complex,reduction:10000n},
  ]) assert.throws(()=>encodeV2Fees(t));
  const onEdge = {...complex,virtualA:MAX-10000n,virtualB:MAX-950001n};
  validateV2Reserves(onEdge,10000n,1000001n);
  assert.throws(()=>validateV2Reserves(onEdge,10001n,1000001n));
  const oneTooMany = {...onEdge,virtualB:onEdge.virtualB+1n};
  assert.throws(()=>validateV2Reserves(oneTooMany,10000n,1000001n));
  validateV2Reserves(oneTooMany,10000n,1000001n,9500n,true);
});

function loader(program, path, padded=false) {
  const elf = readFileSync(new URL('../../'+path,import.meta.url));
  const header = Buffer.alloc(36), data = Buffer.alloc(45 + elf.length * (padded?2:1));
  header.writeUInt32LE(2);
  key(header,4,L.programData(program));
  data.writeUInt32LE(3);
  data.writeBigUInt64LE(1n,4);
  data.set(elf,45);
  return {program,executable:{data:header,owner:L.LOADER_UPG,executable:true},
    programData:{data,owner:L.LOADER_UPG,executable:false}};
}

function release(walletCaps, cluster='mainnet', configurableFees=true) {
  const net = cluster === 'mainnet' ? '' : '_devnet';
  const prefix = net && !configurableFees ? 'tests/fixtures/' : 'build/';
  const file = prefix + 'lean_launch_' + (configurableFees?'creator':'amm_v2') + (walletCaps?'_capped':'') + net + '.so';
  return {cluster,walletCaps,configurableFees,genesisHash:V2_GENESIS[cluster],slot:5,
    launch:loader(k(12),file), venue:loader(V2_AMM[cluster],'tests/fixtures/lean_amm_v2'+net+'.so',true)};
}

const networks = ['lean_amm_v2','lean_launch_amm_v2','lean_launch_amm_v2_capped']
  .every(name=>existsSync(new URL('../../tests/fixtures/'+name+'_devnet.so',import.meta.url)))
  ? ['mainnet','devnet'] : ['mainnet'];
for (const network of networks) for (const walletCaps of [false,true])
test('pinned creator program '+network+(walletCaps?' with':' without')+' wallet limits',async()=>{
  const fixture = release(walletCaps,network);
  const pin = await verifyV2(fixture);
  assert.equal(pin.configurableFees,true);
  await assert.rejects(verifyV2({...fixture,configurableFees:false}));
  await assert.rejects(verifyV2({...fixture,walletCaps:!walletCaps}));
  const fixed = await verifyV2(release(walletCaps,network,false));
  const oldTerms = {lpDest:k(6),lpLock:1,fill:1};
  const terms = {...oldTerms,ammV2Fees:complex};
  const base = {venue:4,quote:0,launch:k(2),mint:k(3),launcher:k(4),launcherToken:k(5),team:k(4),
    start:123456,end:123999,soft:L.MIN_SOL,hard:9999999999n,terms,
    table:[[1,10000000n],[2,9500000n]],walletCap:walletCaps ? (1n<<32n)+17n : 0n};
  const oldIx = announceV2(fixed,{...base,terms:oldTerms});
  assert(!oldIx.data.subarray(198,240).some(Boolean));
  assert.throws(()=>announceV2(fixed,base));
  assert.throws(()=>announceV2(pin,{...base,terms:oldTerms}));
  assert.throws(()=>announceV2(pin,{...base,terms:{...terms,cliff:1n}}));
  assert.throws(()=>announceV2(pin,{...base,terms:{...terms,feeBps:10}}));
  for (const typo of ['feeBps','lpFeeBps','amm_v2_fees','dynamicFee','swap_fee_pct'])
    assert.throws(()=>announceV2(fixed,{...base,terms:oldTerms,[typo]:10}),/terms.ammV2Fees/);
  assert.throws(()=>announceV2(pin,{...base,mintMode:2}));
  assert.throws(()=>announceV2(pin,{...base,mintMode:1}));
  const growing = {...base,walletCap:0n,walletCapBps:200};
  if (walletCaps) {
    const dynamic = announceV2(pin,growing).data;
    assert.equal(dynamic.length,314);
    assert.equal(dynamic.readBigUInt64LE(304),0n);
    assert.equal(dynamic.readUInt16LE(312),200);
    assert.throws(()=>announceV2(pin,{...growing,walletCap:1n}));
    assert.throws(()=>announceV2(fixed,{...growing,terms:oldTerms}));
    for(const bps of [0,-1,2.5,10001,'200',NaN]) assert.throws(()=>announceV2(pin,{...growing,walletCapBps:bps}));
  } else assert.throws(()=>announceV2(pin,growing));
  assert.throws(()=>announceV2({...pin},base));
  assert.throws(()=>L.announce({...base,venue:undefined,program:pin.program}));
  for(const quote of (network==='mainnet'?[0,1]:[0])) for(const fees of [
    {cliff:1_300_000n}, FIXED_V2_FEES, {...complex,schedule:1}, complex,
  ]) {
    const sale={...base,terms:{...terms,ammV2Fees:fees},quote,
      usdc:quote?L.scheduledNet().usdc:null,mintMode:2,customToken:true};
    const ix = announceV2(pin,sale).data;
    assert.equal(ix.length,walletCaps ? 312 : 304);
    assert.equal(ix[42],2);
    assert.equal(ix[43],1);
    assert.deepEqual(L.decodeTerms(ix.subarray(196,304),4),{...oldTerms,ammV2Fees:validateV2Fees(fees)});
    const record = Buffer.alloc(L.LAUNCH_SIZE);
    record.write('LLAUNCH1');
    record.set([ix[1],quote,4,L.ANNOUNCED,6,quote?6:9],8);
    if(quote) key(record,80,k(10));
    record.set(ix.subarray(18,34),208);
    record.writeBigUInt64LE(9500000n,232);
    record.set(ix.subarray(34,42),448);
    record.set(ix.subarray(42,44),464);
    record.set(ix.subarray(196,272),600);
    for(const [target,source] of [[388,272],[404,276],[420,280],[436,284],[468,288]])
      record.set(ix.subarray(source,source+4),target);
    if(walletCaps) {
      record.set(ix.subarray(304,308),356);
      record.set(ix.subarray(308),372);
    }
    const account = {owner:pin.program,data:record};
    const read = () => decodeLaunchV2(pin,sale.launch,account);
    const decoded = read();
    assert.equal(decoded.walletCap,sale.walletCap);
    if(walletCaps) {
      record.writeUInt16LE(200,14);
      assert.throws(read);
      const initial = L.openingCap(sale.soft,200);
      record.writeUInt32LE(Number(initial),356);
      record.writeUInt32LE(0,372);
      assert.equal(read().walletCapBps,200);
      assert.equal(read().walletCap,initial);
      assert.equal(L.effectiveMinimum(read()),initial);
      // A pro-rata sale can raise beyond the hard cap before refunds.
      record[600] = 0;
      record.writeBigUInt64LE(50n * (sale.hard + 1n),256);
      assert.equal(read().walletCap,sale.hard+1n);
    }
    assert.equal(decoded.mintMode,2);
    assert.equal(decoded.customToken,true);
    assert.deepEqual(decoded.terms.ammV2Fees,validateV2Fees(fees));
    assert.throws(()=>decodeLaunchV2(fixed,sale.launch,account));
    record[11]=L.FINALIZED;
    key(record,quote?676:80,k(11));
    assert.deepEqual(read().terms.ammV2Fees,decoded.terms.ammV2Fees);
    assert.equal(String(read().position),String(k(11)));
    record[612]=1;
    assert.throws(read);
  }
});

test('percentage allowance uses the prior gross raised and exact remaining exception',()=>{
  for (const quote of [0,1]) {
    const soft = quote ? L.MIN_USDC : L.MIN_SOL;
    const l = {quote,soft,hard:10n*soft,raised:0n,walletCapBps:200,terms:{fill:0}};
    const initial = soft / 50n;
    assert.equal(L.walletCapAt(l),initial);
    assert.equal(L.effectiveMinimum(l),initial);
    assert.equal(L.contribution(l,initial-1n).error,8);
    assert.equal(L.contribution(l,initial+1n).error,23);
    assert.equal(L.contribution(l,initial).accepted,initial);
    l.raised = 3n * soft;
    assert.equal(L.contribution(l,initial,initial).remainingAfter,initial+initial/50n);
    assert.equal(L.contribution(l,1n,3n*initial-1n).accepted,1n);
    assert.equal(L.contribution(l,1n,3n*initial-2n).error,8);
    assert.equal(L.contribution(l,initial,3n*initial).error,23);
    l.terms.fill = 1;
    l.raised = l.hard - 2n;
    assert.equal(L.contribution(l,initial).accepted,2n);
    l.raised = (1n<<64n)-1n;
    assert.equal(L.walletCapAt(l),l.raised/50n);
  }
});
