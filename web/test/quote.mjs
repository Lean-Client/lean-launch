// Deterministic local accounts, no RPC or signing.
import {test} from 'node:test';
import assert from 'node:assert/strict';
import {PublicKey} from '@solana/web3.js';
import * as L from '../launch.js';
import {isV2FeeBuild} from '../ammV2.js';
import {instantBuilds} from '../instantBuilds.js';
import {quoteBuilds} from '../quoteBuilds.js';
import {extendedQuoteBuilds} from '../extendedQuoteBuilds.js';
import {addQuoteHook,hookKeys,quotePolicy} from '../creatorHook.js';

const key=i=>new PublicKey(Buffer.alloc(32,i));
const program=key(1),launch=key(2),mint=key(3),owner=key(4),quoteMint=key(5);
const [auth,bump]=L.authority(launch,program), quoteVault=L.ata(auth,quoteMint);
const net=L.scheduledNet();
const sale={key:launch,launch,program,mint,launcher:owner,launcherToken:key(6),team:owner,vault:key(7),
  quote:1,customQuote:true,quoteMint,quoteVault,quoteDecimals:8,decimals:6,bump,venue:2,
  soft:1000000n,hard:2000000n,raised:3000000n,start:0,end:86400,state:L.ANNOUNCED,
  table:[[1,5000000n],[2,2000000n]],tPresale:5000000n,tPool:2000000n,poolBps:9500n,
  terms:{config:key(8),fill:0,lpLock:0,lpDest:owner}};
const legacyAccount=size=>({owner:L.TOKEN,executable:false,data:Buffer.alloc(size)});
const held=legacyAccount(165);
held.data.set(quoteMint.toBytes());held.data.set(auth.toBytes(),32);held.data[108]=1;
const at=(ix,i)=>ix.keys[i].pubkey;

function hookFixture() {
  const tp=L.TOKEN_2022, extendedQuote=true;
  const [hook,list]=hookKeys(key(45),quoteMint);
  const qv=L.ata(auth,quoteMint,tp), vault={owner:tp,data:Buffer.concat([held.data,
    Buffer.from([2,7,0,0,0,15,0,1,0,0,2,0,8,0]),Buffer.alloc(8)])};
  const x=L.bindQuote({...sale,venue:4,quoteVault:qv},vault,program,{extendedQuote});
  const mint={owner:tp,data:Buffer.alloc(346)},d=mint.data;
  d[0]=d[45]=d[46]=d[165]=1;d[44]=8;
  d.set([14,0,64,0],166); d.set(hook.toBytes(),202);
  d.set([1,0,108,0],234); d.writeUInt16LE(100,326);d.writeUInt16LE(200,344);
  const extra={owner:hook,data:Buffer.alloc(51)};
  extra.data.set([105,37,101,197,75,251,102,26,39,0,0,0,1,0,0,0,1,3,0,3,2,2,8,8]);
  const entries=new Map([[String(quoteMint),mint],[String(hook),{executable:true}],[String(list),extra]]);
  const read=async keys=>keys.map(k=>entries.get(k)??null);
  return {tp,hook,list,mint,x,vault,read,extra};
}

test('extended quotes require the new verified pin and keep permanent delegates out of vault custody',()=>{
  const {tp,x,mint,vault,hook}=hookFixture();
  const [size,build]=extendedQuoteBuilds[4];
  const pin={customSplit:true,instant:true,customQuote:true,extendedQuote:true,size,build};
  assert.equal(isV2FeeBuild('mainnet',pin),size>0);
  for (const bad of [{extendedQuote:false},{customQuote:false},{instant:false},{walletCaps:true},
      {size:quoteBuilds[4][0],build:quoteBuilds[4][1]}]) assert(!isV2FeeBuild('mainnet',{...pin,...bad}));
  assert.throws(()=>L.quoteMintDecimals(quoteMint,mint));
  assert.equal(L.quoteMintDecimals(quoteMint,mint,x),8);
  const policy=quotePolicy(x,mint);
  assert.equal(policy.transferHook,String(hook));
  assert.deepEqual(policy.extensions,[14,1]);
  assert(policy.mintAuthority && policy.freezeAuthority);
  assert(!L.validQuoteAccount(vault,tp));
  assert(L.validQuoteAccount(vault,tp,x));
  assert.throws(()=>L.bindQuote(x,vault,program));
  assert.throws(()=>L.bindQuote({...x,venue:3},vault,program,x));
  for (const [i,b] of [[166,12],[166,3],[234,14],[234,1],[168,63],[45,0],[93,1]]) {
    const data=Buffer.from(mint.data);
    data[i]=b;
    if(i===234 && b===1) data.writeUInt16LE(10001,344);
    assert.throws(()=>L.quoteMintDecimals(quoteMint,{...mint,data},x));
  }
  for(const [i,b] of [[165,1],[166,9],[170,7],[174,1],[175,8],[177,9],[108,2]]) {
    const data=Buffer.from(vault.data);data[i]=b;
    assert(!L.validQuoteAccount({...vault,data},tp,x));
  }
});

test('extended deposits include minimum net credit and do not clip, hook seeds use gross debit and both accounts',async()=>{
  const {tp,x,hook,list,read}=hookFixture();
  const active={...x,terms:{fill:1},raised:x.hard-99n};
  assert.equal(L.contribution(active,100n).error,21);
  assert.equal(L.contribution(active,99n).accepted,99n);
  assert.equal(L.contribution({...active,extendedQuote:false},100n).accepted,99n);
  const args={program,L:active,receipt:key(9),contributor:owner,amount:101n};
  for(const minNet of [undefined,0n,102n]) assert.throws(()=>L.contribute({...args,minNet}));
  const deposit=L.contribute({...args,minNet:99n});
  assert.equal(deposit.data.length,17);
  assert.equal(deposit.data.readBigUInt64LE(1),101n);
  assert.equal(deposit.data.readBigUInt64LE(9),99n);
  await assert.rejects(addQuoteHook(deposit,read,{sale:active,amount:99n}));
  const ata=L.ata(owner,quoteMint,tp),gross=Buffer.alloc(8);
  gross.writeBigUInt64LE(101n);
  for(const [ix,start,from,to] of [[deposit,7,ata,x.quoteVault],[L.refund(args),8,x.quoteVault,ata]]) {
    await addQuoteHook(ix,read,{sale:active,amount:101n});
    const expected=PublicKey.findProgramAddressSync([from.toBytes(),to.toBytes(),gross],hook)[0];
    assert.deepEqual(ix.keys.slice(start).map(k=>String(k.pubkey)),[expected,hook,list].map(String));
  }
});

test('extended claims preserve sold extras, skip zero transfers and require explicit consent to a taxed excess',async()=>{
  const {x,read,extra}=hookFixture();
  const final={...x,state:L.FINALIZED,used:x.hard};
  const args={program,L:final,receipt:key(19),contributor:owner,tokenAccount:key(20),receiptAmount:3n};
  const standard=L.claim(args);
  assert(!standard.keys[2].isSigner);
  await addQuoteHook(standard,read,{sale:final,amount:1n});
  assert.deepEqual([...standard.data],[6,0]);
  const claim=L.claim({...args,acceptWithheldExcess:true});
  assert(claim.keys[2].isSigner);
  assert.deepEqual([...claim.data],[6,0x80]);
  claim.keys.push({pubkey:key(155),isSigner:false,isWritable:false});
  await addQuoteHook(claim,read,{sale:final,amount:1n});
  assert.deepEqual([...claim.data],[6,0x81]);
  assert.equal(claim.keys.length,16);
  assert.throws(()=>L.claim({...args,receiptAmount:2n,acceptWithheldExcess:true}));
  const zero=L.claim({...args,receiptAmount:2n});
  await addQuoteHook(zero,()=>assert.fail('unexpected quote read'),{sale:final,amount:0n});
  assert.deepEqual([...zero.data],[6,0]);
  assert(!zero.keys[8].isWritable && !zero.keys[9].isWritable);
  extra.data[16]=0;
  extra.data.set(final.vault.toBuffer(),17);
  await assert.rejects(addQuoteHook(L.claim(args),read,{sale:final,amount:1n}),/overlap/);
});

test('quote hook discovery distinguishes a missing manifest from a failed read',async()=>{
  const {x,read,hook,list}=hookFixture();
  const refund=()=>L.refund({program,L:x,receipt:key(19),contributor:owner});
  const withManifest=value=>async keys=>(await read(keys)).map((a,i)=>keys[i]===String(list)?value:a);
  const ix=await addQuoteHook(refund(),withManifest(null),{sale:x,amount:1n});
  assert.equal(ix.keys.length,9);
  assert.equal(String(at(ix,8)),String(hook));
  for(const wrong of [undefined,{owner:key(44),data:Buffer.alloc(60)},{owner:hook,data:Buffer.alloc(2)}])
    await assert.rejects(addQuoteHook(refund(),withManifest(wrong),{sale:x,amount:1n}));
  await assert.rejects(addQuoteHook(refund(),async keys=>keys.length===1?read(keys):[],{sale:x,amount:1n}));
});

test('the quote pin cannot authorize a legacy release or be selected without its explicit family flag',()=>{
  const [size,build]=quoteBuilds[4], [oldSize,oldBuild]=instantBuilds[4];
  const pin={size,build,instant:true,customSplit:true,customQuote:true};
  assert(isV2FeeBuild('mainnet',pin));
  assert(!isV2FeeBuild('devnet',pin));
  for(const bad of [{customQuote:false},{customQuote:'true'},{instant:false},{customSplit:false},
      {walletCaps:true},{size:oldSize,build:oldBuild}]) assert(!isV2FeeBuild('mainnet',{...pin,...bad}));
  assert(isV2FeeBuild('mainnet',{...pin,size:oldSize,build:oldBuild,customQuote:false}));
});

test('Quote mint identity comes from the stored SPL vault and launch authority',()=>{
  const d=Buffer.alloc(L.LAUNCH_SIZE);
  d.write('LLAUNCH1');d.set([bump,1,2,L.ANNOUNCED,6,8],8);d.set(mint.toBytes(),16);
  d.set(quoteVault.toBytes(),80);
  const raw=L.decodeLaunch(d,launch);
  assert(!raw.customQuote);
  const bound=L.bindQuote(raw,held,program);
  assert(bound.customQuote && bound.quoteMint.equals(quoteMint));
  assert.equal(L.quoteCurrency(bound).currency,'SPL');
  assert.throws(()=>L.bindQuote(raw,held,key(60)));
  assert.throws(()=>L.bindQuote(raw,{...held,pubkey:key(60)},program));
  assert.throws(()=>L.bindQuote(raw,{...held,owner:L.TOKEN_2022},program));
  for(const i of [32,72,108,109,129]) {
    const data=Buffer.from(held.data);
    data[i]^=1;
    assert.throws(()=>L.bindQuote(raw,{...held,data},program));
  }
  for (let other=bump-1;other>=0;other--) {
    const hint={...raw,bump:other};
    let alternate;
    try { alternate=L.authOf(hint,program); } catch { continue; }
    const data=Buffer.from(held.data);
    data.set(alternate.toBytes(),32);
    assert(L.bindQuote(hint,{...held,data},program).quoteMint.equals(quoteMint));
    return;
  }
  assert.fail('Expected a second valid bump');
});

test('frozen quote vaults permit read-only zero-excess claims only on finalized quote launches',()=>{
  const opt={allowFrozenFinalized:true};
  for(const [venue,tp] of [[2,L.TOKEN],[3,L.TOKEN],[4,L.TOKEN],[4,L.TOKEN_2022],[5,L.TOKEN]]) {
    const data=tp===L.TOKEN ? Buffer.from(held.data) : Buffer.concat([held.data,Buffer.from([2,7,0,0,0])]);
    data[108]=2;
    const vault={owner:tp,data,pubkey:L.ata(auth,quoteMint,tp)};
    const finalized={...sale,venue,quoteVault:vault.pubkey,state:L.FINALIZED,used:sale.hard};
    assert(!L.validQuoteAccount(vault,tp));
    assert.throws(()=>L.bindQuote(finalized,vault,program));
    assert.throws(()=>L.bindQuote(finalized,vault,program,{allowFrozenFinalized:1}));
    for (const state of [L.ANNOUNCED,L.RECLAIMED])
      assert.throws(()=>L.bindQuote({...finalized,state},vault,program,opt));
    for (const i of [0,32,72,108,109,129]) {
      data[i]^=1;
      assert.throws(()=>L.bindQuote(finalized,vault,program,opt));
      data[i]^=1;
    }
    const bound=L.bindQuote(finalized,vault,program,opt);
    assert(bound.quoteVaultFrozen);
    const args={program,receipt:key(19),contributor:owner,tokenAccount:key(20)};
    for(const receiptAmount of [undefined,0n,3n]) assert.throws(()=>L.claim({...args,L:bound,receiptAmount}),/Frozen/);
    // Even on an oversubscribed sale, 2/3 of a raw unit rounds down to zero.
    for(const [L0,receiptAmount] of [[bound,2n],[{...bound,raised:sale.hard},sale.hard]]) {
      const claim=L.claim({...args,L:L0,receiptAmount});
      assert.equal(claim.data[0],6);
      assert.equal(claim.keys.length,12);
      assert(at(claim,8).equals(L.ata(owner,quoteMint,tp)));
      assert(at(claim,9).equals(bound.quoteVault));
      assert(at(claim,10).equals(quoteMint));
      assert(at(claim,11).equals(tp));
      assert(claim.keys.slice(8).every(k=>!k.isWritable));
    }
    data[108]=1;
    const thawed=L.bindQuote(bound,vault,program);
    assert(!thawed.quoteVaultFrozen);
    assert(L.claim({...args,L:thawed,receiptAmount:3n}).keys.slice(8,10).every(k=>k.isWritable));
  }
  const usdc={...sale,customQuote:false,quoteMint:L.NETS.mainnet.usdc,state:L.FINALIZED,used:sale.hard};
  const historical=L.claim({program,L:usdc,receipt:key(19),contributor:owner,tokenAccount:key(20),receiptAmount:2n});
  assert(historical.keys.slice(8,10).every(k=>k.isWritable));
});

test('legacy token mint validation, base-unit minima and precise token-denominated prices',()=>{
  const account=legacyAccount(82);
  account.data[45]=1;account.data[0]=1;account.data[46]=1;
  for(const decimals of [0,6,8,9,18,255]) {
    account.data[44]=decimals;
    assert.equal(L.quoteMintDecimals(quoteMint,account),decimals);
  }
  assert.throws(()=>L.quoteMintDecimals(L.NATIVE_MINT,account));
  assert.equal(L.quoteMintDecimals(quoteMint,{...account,owner:L.TOKEN_2022}),255);
  assert.throws(()=>L.quoteMintDecimals(quoteMint,{...account,owner:L.SYSTEM}));
  assert.throws(()=>L.quoteMintDecimals(quoteMint,{...account,data:Buffer.alloc(83)}));
  account.data[45]=0;assert.throws(()=>L.quoteMintDecimals(quoteMint,account));
  assert.equal(L.quoteMinimum(sale),1n);
  assert.equal(L.quoteMinimum({...sale,quoteMint:net.usdc}),L.MIN_USDC);
  assert.equal(L.quoteMinimum({quote:1}),L.MIN_USDC);
  assert.equal(L.quoteSoftMinimum(sale),106n);
  assert.equal(L.quoteSoftMinimum({...sale,venue:5}),947369n);
  assert.equal(L.quoteSoftMinimum({...sale,venue:4,quoteMint:net.usdc}),L.MIN_USDC);
  assert.equal(L.contribution({...sale,walletCap:1n},1n).accepted,1n);
  assert.equal(L.contribution({...sale,walletCap:1n},2n).error,23);
  assert.equal(L.effectiveMinimum({...sale,walletCapBps:200}),1n);
  assert.equal(L.effectiveMinimum({...sale,walletCapBps:200,quoteMint:net.usdc}),20000n);
  assert.deepEqual(L.wholePrice(sale,L.price(sale).pool),[1900000n,200000000n]);
  assert.deepEqual(L.wholePrice({...sale,quoteDecimals:0},[7n,10n]),[7000000n,10n]);
  assert.deepEqual(L.shares(sale,300n),{tokens:500n,back:100n,used:200n});
});

test('SPL announcement, contribution, claim, refund and fee accounts bind the same mint',()=>{
  const announce=L.announce({...sale,walletCap:1n,quoteVault:undefined});
  assert.equal(announce.data[0],1);
  assert.equal(announce.data.readBigUInt64LE(304),1n);
  assert(at(announce,8).equals(quoteVault) && at(announce,9).equals(quoteMint));
  for(const bad of [{customQuote:false},{mint:quoteMint},{quoteMint:L.NATIVE_MINT},{soft:105n},{quote:0},
    {quoteDecimals:-1},{quoteDecimals:256},{quoteMint:undefined},{usdc:net.usdc}])
    assert.throws(()=>L.announce({...sale,...bad}));
  const args={program,L:sale,contributor:owner,receipt:key(9),amount:1n,tokenAccount:key(10)};
  for(const [build,tag,offset] of [[L.contribute,3,3],[L.claim,6,8],[L.refund,8,3]]) {
    const ix=build(args);
    assert.equal(ix.data[0],tag);
    assert(at(ix,offset).equals(L.ata(owner,quoteMint)));
    assert(at(ix,offset+1).equals(quoteVault));
    assert(at(ix,offset+2).equals(quoteMint));
    assert(at(build({...args,contributorQuote:key(11)}),offset).equals(key(11)));
    assert.throws(()=>build({...args,quoteMint:net.usdc}));
    assert.throws(()=>build({...args,L:{...sale,customQuote:false}}));
  }
  const create=L.quoteFeeAtas({payer:owner,L:sale});
  for(const [i,who] of [net.treasury,net.buyback].entries()) {
    assert(create[i].programId.equals(L.ATA) && create[i].data[0]===1);
    assert(at(create[i],1).equals(L.ata(who,quoteMint)));
    assert(at(create[i],3).equals(quoteMint));
  }
  assert.equal(L.scheduledNet(quoteMint).treasuryUsdc,String(at(create[0],1)));
});

test('CPMM, DAMM and DLMM bind pool addresses and post-launch fee accounts to the SPL mint',()=>{
  for(const venue of [2,3,5]) {
    const {config,...common}=sale.terms;
    const terms=venue===2?sale.terms:venue===3?{...common,cliff:1000000n}:{...common,binStep:100,baseFeeBps:35};
    const current={...sale,venue,terms};
    const ann=venue===5?L.announceDlmm(current):L.announce(current);
    assert(at(ann,9).equals(quoteMint));
    const args={L:current,program,net,nftMint:key(12),owner,payer:owner,feeKey:key(13)};
    const build=venue===2?L.cpmmVenue:venue===3?L.dammVenue:L.dlmmVenue;
    const pool=build(args);
    assert.throws(()=>build({...args,quoteMint:net.usdc}));
    const finish=L.finalize({...args,venue:pool,finalizer:owner});
    assert(at(finish,6).equals(quoteVault) && at(finish,7).equals(quoteMint));
    assert(at(finish,10).equals(L.ata(net.treasury,quoteMint)));
    assert(at(finish,11).equals(L.ata(net.buyback,quoteMint)));
    const final={...current,state:L.FINALIZED,pool:pool.pool,lpKey:pool.position,
      terms:{...terms,activeId:pool.active}};
    const out={...args,L:final};
    if (venue===2) assert(at(L.lockLp(out).instructions.at(-1),4).equals(pool.pool));
    const fees=venue===2?L.cpmmCollectFees(out).at(-1):venue===3?L.dammClaimFees(out).at(-1):L.dlmmManage(out);
    assert(fees.keys.some(k=>k.pubkey.equals(L.ata(owner,quoteMint))));
    assert(fees.keys.some(k=>k.pubkey.equals(quoteMint)));
    assert(!fees.keys.some(k=>String(k.pubkey)===net.usdc));
  }
});

test('Token-2022 quote mints admit only initialized plain or well-formed metadata layouts',()=>{
  const mintBytes=(entries=[],padding=0)=>{
    const data=Buffer.alloc(166+entries.reduce((s,[,n])=>s+n+4,0)+padding);
    data[44]=8;data[45]=1;data[165]=1;
    let i=166;
    for(const [type,size] of entries) {
      data.writeUInt16LE(type,i);data.writeUInt16LE(size,i+2);
      if(type===19) data.set(quoteMint.toBytes(),i+36);
      i+=4+size;
    }
    return {owner:L.TOKEN_2022,data};
  };
  const pointer=[18,64],metadata=[19,80];
  for(const entries of [[pointer],[metadata],[pointer,metadata],[metadata,pointer]]) {
    const info=mintBytes(entries);
    assert.equal(L.quoteMintDecimals(quoteMint,info),8);
    assert.throws(()=>L.quoteMintDecimals(quoteMint,{...info,owner:L.TOKEN}));
  }
  assert.equal(L.quoteMintDecimals(quoteMint,mintBytes([[19,185]],2)),8);
  assert.throws(()=>L.quoteMintDecimals(quoteMint,mintBytes([])));
  assert.throws(()=>L.quoteMintDecimals(quoteMint,mintBytes([[19,185]])));
  for(const bad of [[[1,108]],[[12,32]],[[14,64]],[[18,63]],[[19,79]],[pointer,pointer],[metadata,metadata]])
    assert.throws(()=>L.quoteMintDecimals(quoteMint,mintBytes(bad)));
  for(const i of [0,45,46,82,164,165,168,202]) {
    const info=mintBytes([metadata]);
    info.data[i]^=2;
    assert.throws(()=>L.quoteMintDecimals(quoteMint,info));
  }
  assert.throws(()=>L.quoteMintDecimals(quoteMint,mintBytes([metadata],2)));
  assert.throws(()=>L.quoteMintDecimals(L.NATIVE_MINT_2022,mintBytes([])));
});

test('Token-2022 receipts, vault checks and fee ATAs are restricted to the native quote release',()=>{
  const tp=L.TOKEN_2022;
  const vault={owner:tp,data:Buffer.concat([held.data,Buffer.from([2,7,0,0,0])])};
  const current=L.bindQuote({...sale,venue:4,quoteVault:L.ata(auth,quoteMint,tp)},vault,program);
  assert(current.quoteTokenProgram.equals(tp));
  assert(L.validQuoteAccount(vault,tp));
  assert(!L.validQuoteAccount(vault,L.TOKEN));
  assert(!L.validQuoteAccount({...vault,data:Buffer.concat([vault.data,Buffer.alloc(4)])},tp));
  assert(L.validQuoteAccount({owner:tp,data:held.data},tp));
  for (const venue of [2,3,5]) {
    assert.throws(()=>L.bindQuote({...sale,venue},vault,program));
    assert.throws(()=>L.quoteAccounts({...current,venue}));
  }
  const args={program,L:current,contributor:owner,receipt:key(9),amount:1n,tokenAccount:key(10),tokenProgram:tp};
  for(const [build,n] of [[L.contribute,3],[L.claim,8],[L.refund,3]]) {
    const ix=build(args);
    assert(at(ix,n).equals(L.ata(owner,quoteMint,tp)));
    assert(at(ix,n+1).equals(current.quoteVault));
    assert(ix.keys.at(-1).pubkey.equals(tp));
  }
  const atas=L.quoteFeeAtas({payer:owner,L:current});
  assert(at(atas[0],1).equals(L.ata(net.treasury,quoteMint,tp)));
  assert(at(atas[1],1).equals(L.ata(net.buyback,quoteMint,tp)));
  assert(atas.every(ix=>at(ix,5).equals(tp)));
  vault.data[166]=8;
  assert.throws(()=>L.bindQuote(current,vault,program));
});
