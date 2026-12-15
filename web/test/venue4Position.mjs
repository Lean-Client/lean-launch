// Offline only. Fixture keys are deterministic public addresses.
import test from 'node:test';
import { strict as assert } from 'node:assert';
import { existsSync, readFileSync } from 'node:fs';
import { PublicKey } from '@solana/web3.js';
import * as L from '../launch.js';
import { V2_AMM, verifyV2, decodeLaunchV2 } from '../ammV2.js';
import { positionAccountsV2, inspectPositionV2 } from '../venue4Position.js';

const id = n => new PublicKey(Buffer.alloc(32, n));
const put = (buf, off, k) => buf.set(k.toBytes(), off);
const raw = (owner, data, lamports = 1) => ({ owner, data, executable:false, lamports });
function loader(program, file, padded=false) {
  const elf = readFileSync(new URL('../../' + file, import.meta.url));
  const header = Buffer.alloc(36), data = Buffer.alloc(45 + elf.length*(padded?2:1));
  header.writeUInt32LE(2);
  put(header, 4, L.programData(program));
  data.writeUInt32LE(3);
  data.writeBigUInt64LE(12n, 4);
  data.set(elf, 45);
  return { program, executable:{ ...raw(L.LOADER_UPG, header), executable:true }, programData:raw(L.LOADER_UPG, data) };
}
async function release(walletCaps) {
  return verifyV2({ cluster:'mainnet', genesisHash:'5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d',
    slot:99, walletCaps, launch:loader(id(20), 'build/lean_launch_amm_v2' + (walletCaps ? '_capped' : '') + '.so'),
    venue:loader(V2_AMM.mainnet, 'tests/fixtures/lean_amm_v2.so',true) });
}
const normal = await release(false), capped = await release(true);
function fixture(pin = normal, token = L.TOKEN, locked = true, protocol = false, usdc=false,qtp=L.TOKEN) {
  const launch = id(1), mint = id(2), pool = id(3), position = id(4), nft = id(5), recipient = id(6);
  const [creator, sb] = L.authority(launch, pin.program), [auth, bump] = L.authority(pool, pin.amm);
  const quote=pin.customQuote?id(77):usdc?new PublicKey(L.NETS.mainnet.usdc):L.NATIVE_MINT;
  const a = L.ata(auth, mint, token), b = L.ata(auth, quote,qtp), ata = L.ata(recipient, nft);
  const saleData = Buffer.alloc(744), p = Buffer.alloc(1024), q = Buffer.alloc(320), n = Buffer.alloc(82);
  saleData.write('LLAUNCH1');
  saleData.set([sb, Number(usdc), 4, L.FINALIZED, 6, usdc?6:9], 8);
  put(saleData,16,mint); put(saleData,48,L.ata(creator,mint,token));
  put(saleData,80,usdc?L.ata(creator,quote,qtp):position);
  const bps = protocol ? 6000n : 9500n;
  for (const [offset, value] of [[208,20000000n],[216,40000000n],[224,100000000n],[232,bps*10000n],
    [256,50000000n],[272,40000000n],[448,bps]]) saleData.writeBigUInt64LE(value,offset);
  if (pin.walletCaps) saleData.writeUInt32LE(30000000,356);
  if (protocol) put(saleData,472,id(7));
  put(saleData,320,pool);
  saleData.set(L.encodeTerms({lpLock:locked ? 0 : 1,lpDest:recipient}),600);
  if(usdc)put(saleData,676,position);
  put(saleData,712,nft);
  const quoteVaultAccount=holding(qtp,quote,creator,10000000n);
  if (pin.customQuote) {
    saleData[13]=8;
    saleData.writeUInt32LE(10000000,606);
    saleData.writeBigUInt64LE(1n,176);saleData.writeBigUInt64LE(1n,184);
    saleData.writeBigUInt64LE(86401n,192);saleData.writeBigUInt64LE(259201n,200);
  }
  const launchAccount = raw(pin.program,saleData), sale = decodeLaunchV2(pin,launch,launchAccount,quoteVaultAccount);
  p.write('LEANAMM2'); p.set([bump,6,saleData[13]],8);
  put(p,16,mint); put(p,48,quote); put(p,80,a); put(p,112,b); put(p,144,auth); put(p,392,creator);
  // Current reserves and LP state have moved since settlement.
  for (const [offset,value] of [[176,60000000n],[184,64567890n],[208,70000000n],[216,locked?61000000n:0n],
    [256,700n],[264,1100n],[272,300n],[280,400n],[288,10000000n],[320,98n],[384,2n]])
    p.writeBigUInt64LE(value,offset);
  q.write('LEANPOS2'); put(q,8,pool); put(q,40,nft); q.writeBigUInt64LE(locked?61000000n:60000000n,locked?80:72);
  n[45] = 1; n.writeBigUInt64LE(1n,36);
  function holding(tp, asset, owner, amount, native = false) {
    const d = Buffer.alloc(tp.equals(L.TOKEN_2022) ? 170 : 165);
    put(d,0,asset); put(d,32,owner); d.writeBigUInt64LE(amount,64); d[108]=1;
    if (d.length === 170) d.set([2,7,0,0,0],165);
    if (native) { d.writeUInt32LE(1,109); d.writeBigUInt64LE(2039280n,113); }
    return raw(tp, d, native ? Number(amount)+2039280 : 1);
  }
  const va = holding(token,mint,auth,60001000n), vb = holding(qtp,quote,auth,64569395n,!usdc);
  const receiver = holding(L.TOKEN,nft,recipient,1n);
  const accounts = new Map([[launch,launchAccount],[pool,raw(pin.amm,p)],[position,raw(pin.amm,q)],
    [a,va],[b,vb],[nft,raw(L.TOKEN,n)],[ata,receiver]].map(([k,v])=>[String(k),v]));
  if(pin.customQuote) {
    const mintData=Buffer.alloc(82);
    mintData[44]=8;mintData[45]=1;
    accounts.set(String(quote),raw(qtp,mintData));
    accounts.set(String(sale.quoteVault),quoteVaultAccount);
  }
  return {pin,sale,token,accounts,p,q,n,va,vb,ata,receiver,saleData,
    inspect:()=>inspectPositionV2(pin,sale,token,accounts)};
}

test('mainnet regular and capped positions track current balances and original allocations separately',()=>{
  for (const pin of [normal,capped]) for (const token of [L.TOKEN,L.TOKEN_2022]) for (const locked of [true,false]) {
    const f = fixture(pin,token,locked,!locked);
    const keys = positionAccountsV2(pin,f.sale,token);
    assert(keys.every(k=>k instanceof PublicKey));
    assert.deepEqual(new Set(keys.map(String)),new Set(f.accounts.keys()));
    const result = JSON.parse(JSON.stringify(f.inspect()));
    assert.equal(result.slot,99); assert.equal(result.position,String(f.sale.position));
    assert.equal(result.pool,String(f.sale.pool)); assert.equal(result.original.feeLamports,'2000000');
    assert.equal(result.original.poolLamports,locked?'38000000':'24000000');
    assert.equal(result.original.protocolLamports,locked?'0':'14000000');
    assert.equal(result.original.poolTokens,locked?'95000000':'60000000');
    assert.equal(result.original.lock,locked?'permanent':'unlocked');
    assert.equal(result.feeBps,100); assert.equal(result.protocolFeeBps,25);
    assert.equal(result.original.liquidity,locked?'60083275':'37947331');
    assert.equal(result.liquidity.permanentFloorMet,locked?true:null);
    assert.equal(result.liquidity.locked,locked?'61000000':'0');
    assert.equal(result.liquidity.unlocked,locked?'0':'60000000');
    assert.equal(result.liquidity.positions,'2');
    assert.equal(result.nft.status,'at_original_recipient');
    assert.equal(result.nft.observedOwner,String(f.sale.terms.lpDest));
    assert.equal(result.vaultA.required,'60001000'); assert.equal(result.vaultB.margin,'5'); assert(result.covered);
  }
});

test('permanent floor distinguishes an impaired lock and 64-bit product rounding',()=>{
  const f=fixture();
  f.q.writeBigUInt64LE(60083274n,80);
  assert.equal(f.inspect().liquidity.permanentFloorMet,false);
  f.saleData.writeBigUInt64LE(10000000000000000n,224);
  f.saleData.writeBigUInt64LE(9500000000000000n,232);
  assert.equal(f.inspect().original.liquidity,'600792400652');
});

test('a transfer, account closure, changed authority and burn are different observations',()=>{
  const f=fixture();
  put(f.receiver.data,32,id(14));
  assert.equal(f.inspect().nft.status,'ata_authority_changed');
  f.receiver.data.writeBigUInt64LE(0n,64);
  assert.equal(f.inspect().nft.status,'original_ata_empty');
  assert.equal(f.inspect().nft.observedOwner,null);
  f.accounts.set(String(f.ata),null);
  assert.equal(f.inspect().nft.status,'original_ata_missing');
  f.n.writeBigUInt64LE(0n,36);
  assert.equal(f.inspect().nft.status,'burned');
  f.accounts.delete(String(f.ata));
  assert.throws(f.inspect,/Incomplete/);
});

test('reports actual shortfall and current lock buckets after claims and withdrawal',()=>{
  const f=fixture(normal,L.TOKEN,false);
  f.saleData.writeBigUInt64LE(500000n,296);
  f.q.writeBigUInt64LE(9000n,72); f.q.writeBigUInt64LE(1000n,88);
  f.va.data.writeBigUInt64LE(60000999n,64);
  const current=f.inspect();
  assert(!current.covered); assert(!current.vaultA.covered); assert(current.vaultB.covered);
  assert.equal(current.vaultA.margin,'-1'); assert.equal(current.liquidity.total,'10000');
  assert.equal(current.liquidity.vesting,'1000');
});

test('rejects substituted releases, addresses and malformed or incomplete state',()=>{
  const r=fixture();
  assert.throws(()=>positionAccountsV2({...normal,cluster:'devnet'},r.sale,r.token));
  assert.throws(()=>inspectPositionV2({...normal},r.sale,r.token,r.accounts));
  assert.throws(()=>inspectPositionV2(capped,r.sale,r.token,r.accounts));
  assert.throws(()=>positionAccountsV2(normal,r.sale,id(10)));
  assert.throws(()=>positionAccountsV2(normal,{...r.sale,state:L.ANNOUNCED},r.token));
  for (const mutate of [
    f=>f.saleData[80]++, f=>f.saleData[320]++, f=>f.saleData[712]++, f=>f.saleData[644]++,
    f=>f.accounts.get(String(f.sale.pool)).owner=L.TOKEN, f=>f.accounts.get(String(f.sale.position)).executable=true,
    f=>f.p[0]++, f=>f.p[8]++, f=>f.p[10]++, f=>f.p[11]++, f=>f.p[15]++, f=>f.p[16]++, f=>f.p[48]++,
    f=>f.p[80]++, f=>f.p[112]++, f=>f.p[144]++, f=>f.p[192]++, f=>f.p[288]++, f=>f.p[392]++,
    f=>f.q[0]++, f=>f.q[8]++, f=>f.q[40]++, f=>f.q[80]++, f=>f.n[0]++, f=>f.n[36]++,
    f=>f.n[46]++, f=>f.receiver.data[0]++, f=>f.receiver.data[64]++, f=>f.va.data[32]++,
    f=>f.va.data[72]++, f=>f.vb.data[109]--, f=>f.vb.lamports--, f=>f.vb.data[129]++,
  ]) { const f=fixture(); mutate(f); assert.throws(f.inspect); }
});

test('USDC keeps the refund vault and position separate and uses quote units throughout',()=>{
  for (const pin of [normal,capped]) for (const token of [L.TOKEN,L.TOKEN_2022]) for (const locked of [true,false]) {
    const f=fixture(pin,token,locked,!locked,true);
    const r=f.inspect();
    assert.equal(r.original.currency,'USDC');assert.equal(r.original.decimals,6);
    assert.equal(r.original.fee,'2000000');
    assert.equal(r.original.feeLamports,undefined);
    assert.equal(r.vaultB.mint,L.NETS.mainnet.usdc);
    assert.equal(r.position,String(id(4)));assert(!f.sale.quoteVault.equals(f.sale.position));
    assert.equal(f.sale.terms.config,null);
    assert.equal(r.vaultB.margin,'5');assert(r.covered);
    f.saleData[676]++;
    assert.throws(f.inspect,/links changed/);
  }
});

test('post-settlement quote vault and LP inspection independently bind the SPL mint and decimals',
  {skip:!existsSync(new URL('../../build/lean_launch_quote_creator.so',import.meta.url))},async()=>{
  const pin=await verifyV2({cluster:'mainnet',genesisHash:'5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d',
    slot:99,walletCaps:false,configurableFees:true,customSplit:true,instant:true,customQuote:true,
    launch:loader(id(20),'build/lean_launch_quote_creator.so'),venue:loader(V2_AMM.mainnet,'tests/fixtures/lean_amm_v2.so',true)});
  const f=fixture(pin,L.TOKEN_2022,true,false,true);
  assert.deepEqual(new Set(positionAccountsV2(pin,f.sale,f.token).map(String)),new Set(f.accounts.keys()));
  const result=f.inspect();
  assert.equal(result.original.currency,'SPL');
  assert.equal(result.original.quoteMint,String(id(77)));
  assert.equal(result.original.decimals,8);
  assert.equal(result.vaultB.mint,result.original.quoteMint);
  assert.equal(result.vaultB.decimals,8);
  for(const [d,i] of [[f.accounts.get(String(id(77))).data,44],[f.accounts.get(String(f.sale.quoteVault)).data,0],
      [f.p,48],[f.p,10],[f.vb.data,0]]) {
    d[i]^=1;assert.throws(f.inspect);d[i]^=1;
  }
  const t22=fixture(pin,L.TOKEN,true,false,true,L.TOKEN_2022);
  const check=t22.inspect();
  assert.equal(check.vaultB.tokenProgram,String(L.TOKEN_2022));
  assert.equal(check.original.quoteTokenProgram,String(L.TOKEN_2022));
  const vault=t22.accounts.get(String(t22.sale.quoteVault)), raw=t22.accounts.get(String(t22.sale.key));
  vault.data[108]=2;
  assert.throws(()=>decodeLaunchV2(pin,t22.sale.key,raw,vault));
  const frozen=decodeLaunchV2(pin,t22.sale.key,raw,vault,{allowFrozenFinalized:true});
  assert(frozen.quoteVaultFrozen);
  assert.equal(inspectPositionV2(pin,frozen,t22.token,t22.accounts).original.quoteMint,String(id(77)));
  vault.data[108]=1;
  t22.accounts.get(String(id(77))).owner=L.TOKEN;
  assert.throws(t22.inspect);
});

test('extended quote positions count spendable reserves and leave historical fee credit unspecified',
  {skip:!existsSync(new URL('../../build/lean_launch_extended_quote_creator.so',import.meta.url))},async()=>{
  const pin=await verifyV2({cluster:'mainnet',genesisHash:'5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d',
    slot:99,walletCaps:false,configurableFees:true,customSplit:true,instant:true,customQuote:true,extendedQuote:true,
    launch:loader(id(20),'build/lean_launch_extended_quote_creator.so'),venue:loader(V2_AMM.mainnet,'tests/fixtures/lean_amm_v2.so',true)});
  const f=fixture(pin,L.TOKEN,true,false,true,L.TOKEN_2022);
  const mint=f.accounts.get(String(id(77)));
  mint.data=Buffer.concat([mint.data,Buffer.alloc(83),Buffer.from([1,1,0,108,0]),Buffer.alloc(108)]);
  for(const a of [f.vb,f.accounts.get(String(f.sale.quoteVault))]) {
    a.data=Buffer.concat([a.data,Buffer.from([2,0,8,0]),Buffer.alloc(8)]);
    a.data.writeBigUInt64LE(7000n,174);
  }
  const r=f.inspect();
  assert.equal(r.original.liquidity,null);
  assert.equal(r.liquidity.permanentFloorMet,null);
  assert.equal(r.vaultB.margin,'5');
  f.vb.data[170]=3;
  assert.throws(f.inspect);
});
