import { strict as assert } from 'node:assert';
import { existsSync, readFileSync } from 'node:fs';
import test from 'node:test';
import { createHash } from "node:crypto";
import { AddressLookupTableProgram, AddressLookupTableAccount, PublicKey, TransactionMessage, VersionedTransaction, SYSVAR_CLOCK_PUBKEY } from '@solana/web3.js';
import * as L from '../launch.js';
import { hookKeys } from "../creatorHook.js";
import { inspectV1 } from '../launchWire.js';
import { CREATOR_TABLE, creatorAddresses, preflightSettlementV2, settlementAccountsV2, announceV2, decodeLaunchV2, settlementV2, V2_AMM, verifyV2 } from '../ammV2.js';

const k = n => new PublicKey(Buffer.alloc(32, n));
// Prior rehearsals used distinct SOL-only binaries. The public mainnet
// replay never substitutes new candidate builds for those old deployments.
const devnet = ['lean_launch_amm_v2_devnet','lean_launch_amm_v2_capped_devnet','lean_amm_v2_devnet']
  .every(name=>existsSync(new URL('../../tests/fixtures/'+name+'.so',import.meta.url)));
const clusters=devnet?['mainnet','devnet']:['mainnet'];
function loaderSnapshot(program, file, frozen) {
  const elf = readFileSync(new URL('../../' + file, import.meta.url));
  const data = Buffer.alloc(45 + elf.length * 2), header = Buffer.alloc(36);
  header.writeUInt32LE(2);
  L.programData(program).toBuffer().copy(header, 4);
  data.writeUInt32LE(3);
  data.writeBigUInt64LE(8n, 4);
  data[12] = frozen ? 0 : 1;
  elf.copy(data, 45);
  return { program, executable: { data: header, executable: true, owner: L.LOADER_UPG },
    programData: { data, executable: false, owner: L.LOADER_UPG } };
}

function fixtures(cluster = 'mainnet', walletCaps = false, fixedProgram = k(14)) {
  const net = cluster === 'mainnet' ? '' : '_devnet', suffix = walletCaps ? '_capped' : '';
  const launch = loaderSnapshot(fixedProgram, (net ? 'tests/fixtures/' : 'build/') + 'lean_launch_amm_v2' + suffix + net + '.so', !net);
  const venue = loaderSnapshot(V2_AMM[cluster], 'tests/fixtures/lean_amm_v2' + net + '.so', false);
  const authority = new PublicKey(net ? 'GS9oLBwqu8FQg6Jcq3EVHYUfXRspguijXy2m8bpYPHq8' : 'FPgQsNzM9kyPYP9bVM5513mDJNbqKGLkAtirSGC9h37F');
  for (const item of [launch, venue]) if (item.programData.data[12]) item.programData.data.set(authority.toBytes(), 13);
  const genesisHash = net ? 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG' : '5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d';
  return { cluster, genesisHash, walletCaps, launch, venue, slot: 10 };
}

const protocolSeed = Buffer.from('vault');
const [protocolDest, protocolBump] = PublicKey.findProgramAddressSync([protocolSeed], k(7));

function sale(pin, proto = false) {
  const args = { venue: 4, quote: 0, launch: k(2), mint: k(3), launcher: k(4), launcherToken: k(5), team: k(4),
    terms: { lpLock: 0, lpDest: k(6) }, start: 123456, end: 123999, soft: L.MIN_SOL, hard: 100000000n,
    table: [[1, 10000000n], [2, 9500000n]], walletCap: pin.walletCaps ? L.MIN_SOL : 0n };
  const [auth, bump] = L.authority(args.launch, pin.program);
  const data = Buffer.alloc(744);
  data.write('LLAUNCH1');
  data.set([bump, 0, 4, L.ANNOUNCED], 8);
  data.set(args.mint.toBytes(), 16);
  data.set(L.ata(auth, args.mint).toBytes(), 48);
  data.writeBigUInt64LE(args.soft, 208);
  data.writeBigUInt64LE(args.hard, 216);
  data.writeBigUInt64LE(args.hard, 256);
  data.writeUInt32LE(Number(args.walletCap), 356);
  if (proto) {
    data.set(k(7).toBytes(), 472);
    data.set(protocolDest.toBytes(), 536);
    data[466] = protocolSeed.length;
    data[467] = protocolBump;
    data.set(protocolSeed, 568);
    data[464] = 1;
  }
  data.set(L.encodeTerms(args.terms), 600);
  const table = new AddressLookupTableAccount({ key: new PublicKey(L.ALTS[pin.cluster]),
    state: { addresses: L.altAddresses(L.NETS[pin.cluster]), deactivationSlot: 2n ** 64n - 1n } });
  const settle = { launch: args.launch, account: { data, owner: pin.program }, payer: k(9),
    pool: k(10), position: k(11), nft: k(12), wsol: k(13), tokenProgram: L.TOKEN,
    rent: n => (128 + n) * 2575, table };
  return { args, settle };
}

for (const cluster of clusters) for (const capped of [false, true]) {
  test(cluster + ' cap=' + capped + ' unsigned instruction layout and wire sizes', async () => {
    const pin = await verifyV2(fixtures(cluster, capped));
    assert.equal(pin.launchFrozen, cluster === 'mainnet');
    assert.equal(pin.venueFrozen, false);
    for (const proto of [false, true]) for (const tp of [L.TOKEN, L.TOKEN_2022]) {
      const { args, settle } = sale(pin, proto);
      settle.tokenProgram = tp;
      const announce = announceV2(pin, args);
      assert.equal(String(announce.programId), pin.program);
      assert.equal(announce.data.length, capped ? 312 : 304);
      assert.equal(announce.data[197], 0);
      const { prepare, finalize } = settlementV2(pin, settle);
      const wire = (instructions, signatures) => {
        const message = new TransactionMessage({ payerKey: settle.payer, instructions, recentBlockhash: String(k(31)) })
          .compileToV0Message([settle.table]);
        assert.equal(message.header.numRequiredSignatures, signatures);
        return new VersionedTransaction(message).serialize().length;
      };
      assert.equal(wire(prepare, 5), 1152);
      assert.equal(wire(finalize, 3), (proto ? 1152 : 1008) + (tp === L.TOKEN ? 0 : 1));
      const last = finalize.at(-1), [ammAuth, bump] = L.authority(settle.pool, pin.amm);
      assert.equal(String(last.programId), pin.program);
      assert.deepEqual([...last.data], [4, bump]);
      assert.equal(last.keys.length, proto ? 29 : 24);
      assert.deepEqual(last.keys.filter(m => m.isSigner).map(m => String(m.pubkey)), [settle.payer, settle.pool, settle.position].map(String));
      assert.equal(last.keys[4].isWritable, proto);
      const net = L.NETS[cluster];
      assert.deepEqual(last.keys.slice(10, 24).map(m => String(m.pubkey)), [
        net.treasury, net.buyback, pin.amm, settle.pool, ammAuth, L.ata(ammAuth, args.mint, tp),
        L.ata(ammAuth, L.NATIVE_MINT), settle.position, settle.nft, L.ata(L.authority(args.launch, pin.program)[0], settle.nft),
        args.terms.lpDest, L.ata(args.terms.lpDest, settle.nft), L.programData(pin.amm), SYSVAR_CLOCK_PUBKEY,
      ].map(String));
      if (proto) assert.deepEqual(last.keys.slice(24).map(m => String(m.pubkey)), [
        k(7), L.programData(k(7)), protocolDest, L.ata(protocolDest, args.mint, tp), L.RENT_SYSVAR,
      ].map(String));
      settle.account.data[11] = L.FINALIZED;
      settle.account.data.set(settle.position.toBytes(), 80);
      assert.ok(decodeLaunchV2(pin, args.launch, settle.account).position.equals(settle.position));
      assert.throws(() => settlementV2(pin, settle), /cannot settle/);
    }
  });
}

test('rejects stale, malformed, substituted and cross-network deployments', async () => {
  for (const change of [
    f => { f.genesisHash = null; }, f => { f.venue.programData.data[13] ^= 1; },
    f => { f.walletCaps = true; }, f => { f.slot = 8; }, f => { f.cluster = 'devnet'; },
    f => { f.launch.program = L.PROGRAM_IDS.mainnet.amm; }, f => { f.venue.program = L.NETS.mainnet.amm; },
    f => { f.launch.programData.data[12] = 1; }, f => { f.launch.programData.data[60] ^= 1; },
    f => { f.venue.programData.data[60] ^= 1; }, f => { f.venue.programData.data.subarray(-1).fill(1); },
    f => { f.venue.executable.data[4] ^= 1; }, f => { f.launch.programData.owner = L.TOKEN; },
  ]) {
    const f = fixtures();
    change(f);
    await assert.rejects(verifyV2(f));
  }
});

test('legacy and unverified v2 paths fail closed', async () => {
  const pin = await verifyV2(fixtures());
  const { args, settle } = sale(pin);
  assert.throws(() => announceV2({ ...pin }, args), /Verify/);
  assert.throws(() => L.announce({ ...args, program: L.PROGRAM_IDS.mainnet.amm }), /announceV2/);
  for (const legacy of [L.ammPrepare, L.finalize, L.finalizePrelude, L.lockLp])
    assert.throws(() => legacy({ L: args }), /settlementV2/);
  for (const arg of [{ quote: 1 }, { venue: 1 }, { soft: 1n }, { walletCap: L.MIN_SOL }, { program: L.PROGRAM_IDS.mainnet.amm },
    { terms: { ...args.terms, lpLock: 2 } }, { terms: { ...args.terms, dynamicFee: 1 } }, { terms: { lpLock: 0 } }])
    assert.throws(() => announceV2(pin, { ...args, ...arg }));
  for (const opt of [{ table: null }, { position: settle.pool }, { tokenProgram: L.SYSTEM },
    { account: { ...settle.account, owner: L.PROGRAM_IDS.mainnet.amm } }])
    assert.throws(() => settlementV2(pin, { ...settle, ...opt }));
  settle.account.data[10] = 1;
  assert.throws(() => settlementV2(pin, settle), /venue 4/);
});

test('detect conflicting settlement accounts before Announce or Prepare and allow defined aliases', async () => {
  for (const cluster of clusters) for (const capped of [false, true]) {
    const pin = await verifyV2(fixtures(cluster, capped));
    const { args, settle } = sale(pin);
    const [auth] = L.authority(args.launch, pin.program);
    const lp = lpDest => ({ ...args, terms: { ...args.terms, lpDest } });
    const withRecipient = key => {
      const data = Buffer.from(settle.account.data);
      data.set(L.encodeTerms(lp(key).terms), 600);
      return { ...settle, account: { ...settle.account, data } };
    };
    for (const key of [args.launch, args.mint, auth, L.TOKEN, L.NATIVE_MINT,
      L.NETS[cluster].treasury, L.NETS[cluster].buyback, pin.amm, L.programData(pin.amm), SYSVAR_CLOCK_PUBKEY]) {
      assert.throws(() => announceV2(pin, lp(key)), /Conflicting/);
      assert.throws(() => settlementV2(pin, withRecipient(key)), /Conflicting/);
    }
    for (const key of [settle.pool, settle.position, settle.nft, settle.wsol])
      assert.throws(() => settlementV2(pin, withRecipient(key)), /Conflicting/);
    assert.doesNotThrow(() => announceV2(pin, lp(settle.payer)));
    assert.doesNotThrow(() => settlementV2(pin, withRecipient(settle.payer)));
    const proto = sale(pin, true).settle;
    proto.account.data.set(L.encodeTerms(lp(protocolDest).terms), 600);
    assert.doesNotThrow(() => settlementV2(pin, proto));
    assert.throws(() => settlementV2(pin, { ...proto, payer: protocolDest }), /Conflicting/);
    assert.throws(() => settlementV2(pin, { ...settle, table: { ...settle.table, state:
      { ...settle.table.state, deactivationSlot: 1n } } }), /table/);
  }
});

// Synthetic finalized ledger. Real candidate ELFs, actual SPL offsets and
// lookup-table encoding, no signing material and no transport.
const end = 123999;
const sysvar = new PublicKey('Sysvar1111111111111111111111111111111111111');
const addresses = Array.from({length:100}, (_,i)=>k(i+70)).filter(key=>PublicKey.isOnCurve(key.toBytes()));
const rent = size => (size + 128) * 2575;
const raw = (owner, size, lamports=rent(size)) => ({owner, executable:false, data:Buffer.alloc(size), lamports});
function token(tp, mint, owner, amount, native=false) {
  const a = raw(tp, tp.equals(L.TOKEN_2022) ? 170 : 165), d = a.data;
  d.set(mint.toBytes()); d.set(owner.toBytes(),32); d.writeBigUInt64LE(amount,64); d[108]=1;
  if(native) { d[109]=1;d.writeBigUInt64LE(BigInt(a.lamports),113); }
  if(d.length===170) {d[165]=2;d[166]=7;}
  return a;
}
function mintInfo(tp, supply, decimals, authority) {
  const a = raw(tp, tp.equals(L.TOKEN_2022) ? 234 : 82), d = a.data;
  if(authority) {d[0]=1; d.set(authority.toBytes(),4);}
  d.writeBigUInt64LE(supply,36);d[44]=decimals;d[45]=1;
  if(d.length>82){d[165]=1;d[166]=18;d[168]=64;}
  return a;
}
function finalized({cluster='mainnet',capped=false,tp=L.TOKEN,protocol=false,lpLock=0,fixedProgram,usdc=false,creator=false,fill=false,customQuote=false,qtp=L.TOKEN,extendedQuote=false}={}) {
  if (extendedQuote) { customQuote=true; qtp=L.TOKEN_2022; }
  if (customQuote) { usdc=true;creator=true; }
  const fixture=fixtures(cluster,capped,fixedProgram), program=fixture.launch.program, net=L.NETS[cluster];
  const release={cluster,program,walletCaps:capped};
  if (creator) {
    release.configurableFees=true;
    fixture.launch=loaderSnapshot(program,'build/lean_launch_creator'+(capped?'_capped':'')+'.so',true);
  }
  if (customQuote) {
    Object.assign(release,{customQuote:true,customSplit:true,instant:true});
    if(extendedQuote) release.extendedQuote=true;
    fixture.launch=loaderSnapshot(program,'build/lean_launch_'+(extendedQuote?'extended_':'')+'quote_creator.so',true);
  }
  const {args:saleArgs,settle:args}=sale(release);
  const [payer,pool,position,nft,wsol]=addresses;
  Object.assign(args,{payer,pool,position,nft,wsol,tokenProgram:tp,rent,maxRentLamports:12_000_000n});
  const {launch,account}=args, {mint,start,hard}=saleArgs, data=account.data, raised=hard+(fill?0n:10_000_000n);
  const [auth]=L.authority(launch,program), [ammAuth]=L.authority(pool,V2_AMM[cluster]);
  const vault=L.ata(auth,mint,tp);
  const lpDest=saleArgs.terms.lpDest;
  account.executable=false;
  const quoteMint=customQuote?k(55):new PublicKey(net.usdc), quoteVault=L.ata(auth,quoteMint,qtp);
  account.lamports=(usdc?0:Number(raised))+rent(744);
  data[12]=6;data[13]=usdc?6:9;data[600]=Number(fill);data[601]=lpLock;
  if (usdc) {
    data[9]=1;data.set(quoteVault.toBytes(),80);data.writeBigUInt64LE(L.MIN_USDC,208);
    if(capped)data.writeUInt32LE(Number(L.MIN_USDC),356);
  }
  data.set(vault.toBytes(),48);data.set(saleArgs.launcher.toBytes(),112);data.set(saleArgs.team.toBytes(),144);
  for (const [off,value] of [[176,BigInt(start)-net.notice],[184,start],[192,end],[200,BigInt(end)+net.window],
    [224,10_000_000],[232,9_500_000],[248,L.VEST],[256,raised],[264,capped?11:2],[312,usdc?0:rent(744)],[448,9500]])
    data.writeBigUInt64LE(BigInt(value),off);
  data[352]=1;data[368]=2;data.writeBigUInt64LE(10_000_000n,360);data.writeBigUInt64LE(9_500_000n,376);
  if (customQuote) {
    data[13]=8;
    for(const offset of [176,184])data.writeBigUInt64LE(BigInt(end)-86400n,offset);
    data.writeBigUInt64LE(106n,208);
    data.writeUInt32LE(1,356);
  }
  const accounts=new Map();
  const put=(key,value)=>accounts.set(String(key),value), get=key=>accounts.get(String(key));
  for(const prog of [fixture.launch,fixture.venue]) {
    put(prog.program,prog.executable);
    put(L.programData(prog.program),prog.programData);
  }
  let handover;
  if(protocol) {
    handover=k(7);
    const seed=Buffer.from('vault'), [dest,bump]=PublicKey.findProgramAddressSync([seed],handover);
    data[464]=1;data[466]=seed.length;data[467]=bump;data.set(seed,568);
    data.set(handover.toBytes(),472);data.set(dest.toBytes(),536);
    const pd=L.programData(handover), code=raw(L.LOADER_UPG,81), header=raw(L.LOADER_UPG,36);
    code.data[0]=3;code.data[4]=4;code.data[45]=7;
    header.executable=true;header.data[0]=2;header.data.set(pd.toBytes(),4);
    data.set(createHash('sha256').update(code.data.subarray(45)).digest(),504);
    put(handover,header);put(pd,code);
  }
  const clock=raw(sysvar,40);clock.data.writeBigUInt64LE(1000n);clock.data.writeBigInt64LE(BigInt(end),32);
  const refs=creator?creatorAddresses():L.altAddresses(net), alt=raw(AddressLookupTableProgram.programId,56+refs.length*32);
  if (customQuote) args.table=new AddressLookupTableAccount({key:new PublicKey(CREATOR_TABLE),
    state:{addresses:refs,deactivationSlot:2n**64n-1n}});
  alt.data.writeUInt32LE(1);alt.data.writeBigUInt64LE(2n**64n-1n,4);alt.data.writeBigUInt64LE(22n,12);
  refs.forEach((key,i)=>alt.data.set(key.toBytes(),56+32*i));
  put(SYSVAR_CLOCK_PUBKEY,clock);put(creator?CREATOR_TABLE:L.ALTS[cluster],alt);put(launch,account);
  if(usdc) {
    put(quoteMint,mintInfo(qtp,2_000_000_000n,data[13],k(101)));
    put(quoteVault,token(qtp,quoteMint,auth,raised));
    if (customQuote) args.quoteVaultAccount=get(quoteVault);
    for(const owner of [net.treasury,net.buyback])
      put(L.ata(owner,quoteMint,qtp),token(qtp,quoteMint,new PublicKey(owner),123n));
  } else {
    put(net.treasury,raw(L.SYSTEM,0));put(net.buyback,raw(L.SYSTEM,0));
  }
  put(payer,raw(L.SYSTEM,0,100_000_000));
  put(mint,mintInfo(tp,19_500_000n,6,protocol?auth:null));
  put(vault,token(tp,mint,auth,19_500_000n));
  if(creator) {
    data.writeUInt32LE(3_000_000,606);
    if(capped){
      data.writeUInt16LE(200,14);
      data.writeUInt32LE(Number(data.readBigUInt64LE(208)/50n),356);
    }
  }
  const requested=settlementAccountsV2(release,args);
  assert.equal(new Set(requested.map(String)).size,requested.length);
  assert([...accounts.keys()].every(key=>requested.some(k=>String(k)===key)));
  for(const key of requested) if(!accounts.has(String(key))) put(key,null);
  const snapshot={commitment:'finalized',genesisHash:fixture.genesisHash,slot:1000,
    blockhash:String(k(39)),blockHeight:200,lastValidBlockHeight:350,accounts};
  const simulations=[];
  const simulate=async(tx, opts)=>{
    assert.deepEqual(opts,{commitment:'finalized',minContextSlot:snapshot.slot,sigVerify:false,replaceRecentBlockhash:false});
    if (tx instanceof Uint8Array) {
      const v1=inspectV1(tx);
      assert(v1.signatures.every(sig=>!sig.some(Boolean)));
      assert.equal(v1.heapSize,262144);
      assert.equal(v1.computeUnitLimit,1400000);
      assert.equal(v1.loadedAccountsDataSizeLimit,64*1024*1024);
      assert.equal(v1.blockhash,snapshot.blockhash);
      simulations.push(Uint8Array.from(tx));
    } else {
      assert(tx.signatures.every(sig=>!sig.some(Boolean)));
      simulations.push(tx.serialize());
    }
    return {context:{slot:snapshot.slot},value:{err:null}};
  };
  const input={release,args,snapshot,recovery:null,simulate,now:end};
  function advance(time=end+5,height=205) {
    input.now=time;
    snapshot.slot+=5;
    clock.data.writeBigUInt64LE(BigInt(snapshot.slot));clock.data.writeBigInt64LE(BigInt(time),32);
    snapshot.blockHeight=height;snapshot.lastValidBlockHeight=height+150;
    snapshot.blockhash=String(k(40+simulations.length));
  }
  function land() {
    put(pool,raw(V2_AMM[cluster],1024));put(position,raw(V2_AMM[cluster],320));
    put(nft,mintInfo(L.TOKEN,0n,0,ammAuth));
    if (!usdc) put(wsol,token(L.TOKEN,L.NATIVE_MINT,auth,0n,true));
    if (usdc && protocol) {
      const dst=L.decodeLaunch(data).protocol.destination;
      put(L.ata(ammAuth,mint,tp),token(tp,mint,ammAuth,0n));
      put(L.ata(dst,mint,tp),token(tp,mint,dst,0n));
      put(L.ata(dst,quoteMint,qtp),token(qtp,quoteMint,dst,10n));
    }
    put(L.ata(auth,nft),token(L.TOKEN,nft,auth,0n));put(L.ata(lpDest,nft),token(L.TOKEN,nft,lpDest,0n));
    advance();
  }
  return {input,get,put,data,land,advance,mint,vault,auth,ammAuth,lpDest,program,net,clock,alt,fixture,handover,simulations,quoteMint,quoteVault};
}

for(const cluster of clusters) for(const capped of [true,false]) {
  test(cluster+' cap='+capped+' preflight emits only the simulated transaction and resumes from public state', async()=>{
    for(const protocol of [true,false]) for(const tp of [L.TOKEN,L.TOKEN_2022]) {
      const f=finalized({cluster,capped,protocol,tp,lpLock:protocol?1:0});
      const {input,simulations}=f;
      const started=await preflightSettlementV2(input);
      assert.equal(started.stage,'prepare');
      assert.equal(started.pin.launchFrozen,cluster==='mainnet');
      assert.equal(started.pin.venueFrozen,false);
      assert.equal(started.quote.used,100_000_000n);
      assert.equal(started.quote.excess,10_000_000n);
      assert.equal(started.quote.fee,5_000_000n);
      assert.equal(started.quote.poolQuote,95_000_000n);
      assert.equal(started.quote.poolTokens,9_500_000n);
      assert.equal(started.quote.lpLock,protocol?1:0);
      assert.equal(started.quote.prepareRent,6_924_175n);
      assert.equal(started.signers.length,5);
      assert.deepEqual(started.transaction.serialize(),simulations[0]);
      input.recovery=JSON.parse(JSON.stringify(started.recovery));
      await assert.rejects(preflightSettlementV2(input),/may still land/);
      f.land();
      const next=await preflightSettlementV2(input);
      assert.equal(next.stage,'finalize');
      assert.equal(next.signers.length,3);
      assert.deepEqual(next.transaction.serialize(),simulations[1]);
      assert.deepEqual(new Set(next.signers),new Set(['payer','pool','position'].map(r=>String(input.args[r]))));
      assert.equal(next.transaction.message.recentBlockhash,input.snapshot.blockhash);
      input.recovery=next.recovery;
      await assert.rejects(preflightSettlementV2(input),/may still land/);
      assert.equal(simulations.length,2);
    }
  });
}

async function refused(f,change,why) {
  const count=f.simulations.length;
  change(f);
  await assert.rejects(preflightSettlementV2(f.input),why,change.toString());
  assert.equal(f.simulations.length,count,'unexpected simulation for '+change);
}

test('mainnet always waits for the announced end. The deadline is exclusive',async()=>{
  for(const change of [
    f=>f.advance(end-1),
    f=>{f.advance(end-1);f.data[600]=1;f.data.writeBigUInt64LE(99_999_999n,256);},
    f=>{f.advance(end-1);f.data.writeBigUInt64LE(100_000_000n,256);},
    f=>{f.data[600]=1;},
    f=>f.advance(end+Number(f.net.window)),
    f=>f.advance(end+Number(f.net.window)-60),
    f=>{f.data.writeBigUInt64LE(1n,288);},
    f=>{f.data.writeBigUInt64LE(0n,264);},
    f=>{f.data.writeBigUInt64LE(1n,256);},
    f=>{f.data[11]=L.RECLAIMED;},f=>{f.data[11]=L.FINALIZED;},
    f=>{f.data[200]^=1;},f=>{f.data[320]=1;},
    f=>{f.data[712]=1;},f=>{f.data[80]=1;},
  ]) await refused(finalized(),change);
  for(const cluster of clusters){
    const full=finalized({cluster,fill:true});
    full.advance(end-1);
    if(cluster==='mainnet') await assert.rejects(preflightSettlementV2(full.input),/announced close/);
    else assert.equal((await preflightSettlementV2(full.input)).stage,'prepare');
  }
  const f=finalized();
  f.input.recovery=(await preflightSettlementV2(f.input)).recovery;
  f.land();
  f.advance(end+Number(f.net.window)-1);
  assert.equal((await preflightSettlementV2(f.input)).stage,'finalize');
  await refused(f,f=>f.advance(end+Number(f.net.window)),/expired/);
});

test('a substituted release, network, clock, program payload or table cannot authorize spending',async()=>{
  for(const change of [
    f=>{f.input.release.program=k(22);},f=>{f.input.release.walletCaps=true;},
    f=>{f.input.release.cluster='devnet';},f=>{f.input.snapshot.genesisHash=String(k(96));},
    f=>{f.input.snapshot.commitment='confirmed';},f=>{f.input.snapshot.slot++;},
    f=>{f.input.snapshot.lastValidBlockHeight=f.input.snapshot.blockHeight;},
    f=>{f.input.now+=121;},f=>{f.input.now-=31;},f=>{f.clock.owner=L.SYSTEM;},
    f=>{f.fixture.launch.programData.data[12]=1;},
    f=>{f.fixture.launch.executable.data[5]^=1;},
    f=>{f.fixture.launch.executable.executable=false;},
    f=>{f.fixture.launch.programData.data[56]^=1;},
    f=>{f.fixture.venue.programData.data[56]^=1;},
    f=>{f.fixture.venue.programData.data.writeBigUInt64LE(1000n,4);},
    f=>{f.fixture.venue.programData.data[13]^=1;},
    f=>{f.fixture.venue.programData.data=f.fixture.venue.programData.data.subarray(0,44661);},
    f=>{f.alt.owner=L.SYSTEM;},f=>{f.alt.data[4]^=1;},f=>{f.alt.data[21]=1;},
    f=>{f.alt.data.writeBigUInt64LE(1000n,12);},f=>{f.alt.data[99]^=1;},
    f=>{f.input.snapshot.accounts.delete(String(f.input.args.pool));}
  ]) await refused(finalized(),change);
});

test('every plan rechecks sale, allocations, custody, token program, fee accounts and spending limit', async()=>{
  for (const change of [
    f=>{f.input.args.program=k(100);},f=>{f.input.args.venue=3;},f=>{f.data[464]=1;},
    f=>{f.data[10]=1;},f=>{f.data[9]=1;},f=>{f.data[8]^=1;},
    f=>{f.data[224]^=1;},f=>{f.data[360]^=1;},f=>{f.data[368]=0;},
    f=>{f.data[601]=2;},f=>{f.data[602]=1;},
    f=>{f.get(f.input.args.launch).owner=L.SYSTEM;},f=>{f.get(f.input.args.launch).lamports--;},
    f=>{f.get(f.input.args.launch).executable=true;},f=>{f.input.args.tokenProgram=L.TOKEN_2022;},
    f=>{f.get(f.mint).owner=L.TOKEN_2022;},f=>{f.get(f.mint).data[44]^=1;},
    f=>{f.get(f.mint).data[45]=0;},f=>{f.get(f.mint).data[46]=1;},
    f=>{f.get(f.mint).data[0]=1;},f=>{f.get(f.mint).data[36]^=1;},
    f=>{f.get(f.vault).data[0]^=1;},f=>{f.get(f.vault).data[32]^=1;},
    f=>{f.get(f.vault).data[64]^=1;},f=>{f.get(f.vault).data[72]=1;},
    f=>{f.get(f.vault).data[108]=2;},f=>{f.get(f.vault).data[109]=1;},
    f=>{f.get(f.vault).data[129]=1;},f=>{f.get(f.vault).owner=L.SYSTEM;},
    f=>{f.get(f.net.treasury).lamports=0;},f=>{f.get(f.net.buyback).owner=L.TOKEN;},
    f=>{f.get(f.input.args.payer).lamports=1;},f=>{f.input.args.maxRentLamports=500_000n;},
    f=>{f.input.args.rent=()=>-1;},f=>{f.input.args.maxRentLamports=undefined;},
    f=>{f.put(f.lpDest,{...raw(L.SYSTEM,0),executable:true});},
    f=>{f.put(L.ata(f.ammAuth,f.mint),raw(L.TOKEN,165));},
  ]) await refused(finalized(),change);
  for(const change of [f=>{f.get(f.mint).data[166]=1;},f=>{f.get(f.mint).data[168]=65;},
    f=>{f.get(f.vault).data[166]=1;}]) await refused(finalized({tp:L.TOKEN_2022}),change);
  const changed=finalized();
  changed.put(changed.input.args.launch,{...changed.input.args.account,data:Buffer.from(changed.data)});
  await refused(changed,f=>{f.get(f.input.args.launch).data[11]=L.RECLAIMED;},/reclaimed/);
});

test('the standalone settlement builder also checks the recorded handover', async () => {
  const pin = await verifyV2(fixtures());
  const { settle } = sale(pin, true);
  assert.doesNotThrow(() => settlementV2(pin, settle));
  settle.account.data[536] ^= 1;
  assert.throws(() => settlementV2(pin, settle), /Invalid protocol destination/);
});

test('LP conflicts and unverified protocol handovers are refused before preparation',async()=>{
  for(const change of [
    f=>{f.get(L.programData(f.handover)).data[12]=1;},
    f=>{f.get(L.programData(f.handover)).data[79]^=1;},
    f=>{f.get(f.handover).data[5]^=1;},f=>{f.get(f.handover).executable=false;},
    f=>{f.data[537]^=1;},f=>{f.data[467]^=1;},
    f=>{f.get(f.mint).data[4]^=1;},
    f=>{f.input.args.position=f.input.args.pool;},
  ]) await refused(finalized({protocol:true}),change);
  for(const dest of [f=>f.auth,f=>f.program,f=>f.input.args.pool,f=>f.mint,f=>f.net.treasury,f=>f.net.buyback]) {
    const f=finalized();
    const address=new PublicKey(dest(f));
    f.data.set(address.toBytes(),644);
    for(const key of settlementAccountsV2(f.input.release,f.input.args))
      if(f.get(key)===undefined)f.put(key,null);
    await refused(f,()=>{},/Conflicting/);
  }
});

test('partial or corrupted prepared state cannot trigger a second setup or advance to Finalize',async()=>{
  for(const change of [
    f=>{f.input.recovery=null;},
    f=>{f.input.recovery={...f.input.recovery,position:String(k(88))};},
    f=>{f.input.recovery={...f.input.recovery,cluster:'devnet'};},
    f=>{f.data[601]^=1;},f=>{f.put(f.input.args.position,null);},
    f=>{f.get(f.input.args.pool).data[0]=1;},
    f=>{f.get(f.input.args.position).owner=L.TOKEN;},
    f=>{f.get(f.input.args.nft).data[4]^=1;},
    f=>{f.get(f.input.args.nft).data[36]^=1;},
    f=>{f.get(f.input.args.wsol).lamports++;},
    f=>{f.get(L.ata(f.auth,f.input.args.nft)).data[72]=1;},
    f=>{f.get(L.ata(f.lpDest,f.input.args.nft)).data[32]^=1;},
    f=>{f.fixture.venue.programData.data[54]^=1;},
    f=>{f.get(f.vault).data[64]^=1;},
    f=>{f.data[11]=L.FINALIZED;},
  ]) {
    const f=finalized();
    f.input.recovery=(await preflightSettlementV2(f.input)).recovery;
    f.land();
    await refused(f,change);
  }
});

test('retry requires finalized expiry, new blockhash and a fresh successful simulation at each stage',async()=>{
  const f=finalized(), input=f.input;
  const prepare=await preflightSettlementV2(input);
  input.recovery=prepare.recovery;
  await refused(f,f=>f.advance(end+5,350),/may still land/);
  await assert.rejects(preflightSettlementV2({...input,recovery:{...prepare.recovery,lastValidBlockHeight:348}}),/Corrupt/);
  await refused(f,f=>{f.advance(end+6,351);input.snapshot.blockhash=prepare.recovery.blockhash;},/may still land/);
  f.advance(end+7,352);
  const retried=await preflightSettlementV2(input);
  assert.equal(retried.stage,'prepare');
  assert.equal(retried.recovery.pool,prepare.recovery.pool);
  input.recovery=retried.recovery;
  f.land();f.advance(end+10,355);
  const finish=await preflightSettlementV2(input);
  input.recovery=finish.recovery;
  await refused(f,f=>f.advance(end+20,500),/may still land/);
  f.advance(end+61,510);
  const simulate=input.simulate;
  for(const failed of [undefined,async()=>({context:{slot:1},value:{err:null}}),
    async()=>({context:{slot:input.snapshot.slot},value:{err:{failed:true}}}),
    async()=>({context:{slot:input.snapshot.slot},value:{}}),async()=>{throw Error('unavailable');}])
    await assert.rejects(preflightSettlementV2({...input,simulate:failed}));
  await assert.rejects(preflightSettlementV2({...input,simulate:async(tx,opts)=>{
    const result=await simulate(tx,opts);
    tx.message.recentBlockhash=String(k(60));
    return result;
  }}),/changed during simulation/);
  const resumed=await preflightSettlementV2(input);
  assert.equal(resumed.stage,'finalize');
  assert.equal(resumed.transaction.message.recentBlockhash,input.snapshot.blockhash);
  assert.deepEqual(resumed.transaction.serialize(),f.simulations[4]);
  assert.equal(f.simulations.length,5);
});

test('one handover can receive the protocol share and locked LP rights without claiming the fee',async()=>{
  const f=finalized({protocol:true});
  const { data, input }=f;
  const destination=new PublicKey(data.subarray(536,568));
  data.set(destination.toBytes(),644);
  data.writeBigUInt64LE(9000n,448);
  data.writeBigUInt64LE(9_000_000n,232);
  data.writeBigUInt64LE(9_000_000n,376);
  data.writeBigUInt64LE(500_000n,456);
  data[384]=4;
  data.writeBigUInt64LE(500_000n,392);
  for(const address of settlementAccountsV2(input.release,input.args))
    if(f.get(address)===undefined) f.put(address,null);
  const {quote}=await preflightSettlementV2(input);
  assert.equal(quote.lpDest,String(destination));
  assert.equal(quote.poolQuote,90_000_000n);
  assert.equal(quote.poolTokens,9_000_000n);
  assert.equal(quote.protocolQuote,5_000_000n);
  assert.equal(quote.treasury+quote.buyback,quote.fee);
  assert.equal(quote.fee+quote.poolQuote+quote.protocolQuote,quote.used);
  f.put(L.ata(destination,f.mint),token(L.TOKEN,f.mint,destination,0n));
  const result=await preflightSettlementV2(input);
  assert.equal(result.quote.finalizeRent,quote.finalizeRent-BigInt(rent(165)));
  await refused(f,f=>{f.get(L.ata(destination,f.mint)).data[32]^=1;},/custody/);
});

test('lost prepared accounts, changed commitments and an absent journal never silently create a second plan',async()=>{
  const f=finalized(), {input}=f;
  await assert.rejects(preflightSettlementV2({...input,recovery:undefined}),/Recovery/);
  await assert.rejects(preflightSettlementV2({...input,simulate:undefined}),/Simulation/);
  await assert.rejects(preflightSettlementV2({...input,simulate:async()=>({
    context:{slot:input.snapshot.slot},value:{err:null,replacementBlockhash:{blockhash:String(k(30))}}
  })}),/simulation/);
  const setup=await preflightSettlementV2(input);
  input.recovery=setup.recovery;
  f.land();
  const prepared=await preflightSettlementV2(input);
  input.recovery=prepared.recovery;
  f.advance(end+155,390);
  const {pool,position,nft,wsol}=input.args;
  for(const k of [pool,position,nft,wsol,L.ata(f.auth,nft),L.ata(f.lpDest,nft)]) f.put(k,null);
  await assert.rejects(preflightSettlementV2(input),/disappeared/);
  assert.equal(f.simulations.length,2);
});

import { DEVNET_V4, prepareVenue4Step, reviewVenue4, settlementFigures, verifyVenue4Release } from '../venue4Client.js';

function connected(capped=false,mainnet=false,usdc=false,options={}) {
  const f=finalized({ cluster:mainnet?'mainnet':'devnet', capped, usdc,
    ...options,
    fixedProgram:mainnet?k(14):new PublicKey(capped?DEVNET_V4.capped:DEVNET_V4.regular) });
  const {snapshot:s,args,simulate}=f.input;
  const ctx=()=>({slot:s.slot});
  const connection={
    getGenesisHash:async()=>s.genesisHash,
    getAccountInfoAndContext:async pk=>({context:ctx(),value:f.get(pk)}),
    getMultipleAccountsInfoAndContext:async(keys,opts)=>{
      assert.equal(opts.commitment,'finalized'); assert(opts.minContextSlot<=s.slot);
      return {context:ctx(),value:keys.map(k=>f.get(k))};
    },
    getBlockHeight:async()=>s.blockHeight,
    getLatestBlockhashAndContext:async()=>({context:ctx(),value:s}),
    simulateTransaction:simulate,
    getMinimumBalanceForRentExemption:async size=>Number(args.rent(size)),
  };
  let persisted=null;
  const journal={load:async()=>persisted,compareAndSet:async(key,prev,next)=>{
    if ((persisted?.checksum??null)!==prev)return false;
    persisted=JSON.parse(JSON.stringify(next));
    return true;
  }};
  return {f,args,connection,journal};
}
test('devnet wallet client persists each public step before returning bytes, including after a restart',{skip:!devnet},async t=>{
  const saved=Date.now;
  t.after(()=>{Date.now=saved;});
  for(const capped of [true,false]){
    const {f,args,connection,journal}=connected(capped);
    Date.now=()=>f.input.now*1000;
    const summary=await reviewVenue4(connection,args.launch);
    assert.equal(summary.figures.mode,'projected');
    assert.equal(summary.figures.fee,String(L.fee(L.decodeLaunch(args.account.data).hard)));
    assert.equal(summary.position,null);
    assert.equal(!!summary.figures.walletCap,capped);
    const step=await prepareVenue4Step(connection,args,journal);
    assert.equal(step.stage,'prepare');
    assert.equal((await journal.load(step.journalKey)).checksum,step.recovery.checksum);
    assert(step.transaction.signatures.every(sig=>!sig.some(Boolean)));
    await assert.rejects(prepareVenue4Step(connection,args,journal),/may still land/);
    f.land();
    const next=await prepareVenue4Step(connection,args,{...journal});
    assert.equal(next.stage,'finalize');
    assert.equal(next.journalKey,step.journalKey);
    assert.equal(f.simulations.length,2);
    assert.equal((await journal.load(next.journalKey)).stage,'finalize');
  }
});
test('devnet client rejects missing storage, races, stale data and arbitrary release pins',{skip:!devnet},async t=>{
  const {args,connection,journal,f}=connected();
  const saved=Date.now;
  t.after(()=>{Date.now=saved;}); Date.now=()=>f.input.now*1000;
  await assert.rejects(prepareVenue4Step(connection,args,null),/storage/);
  await assert.rejects(prepareVenue4Step(connection,args,{...journal,compareAndSet:async()=>false}),/Another settlement/);
  await assert.rejects(prepareVenue4Step(connection,args,{...journal,compareAndSet:async()=>true}),/persist/);
  await assert.rejects(reviewVenue4({...connection,getGenesisHash:async()=>'mainnet'},args.launch),/devnet only/);
  await assert.rejects(reviewVenue4(connection,args.launch,end+999),/too old/);
  await assert.rejects(prepareVenue4Step({...connection,getLatestBlockhashAndContext:async()=>({context:{slot:1}})},args,journal),/Stale/);
  f.get(args.launch).owner=k(77);
  await assert.rejects(prepareVenue4Step(connection,args,journal),/Unknown native presale/);
});
test('missed minimum, deadline and overfunding never charge fees on refunds',()=>{
  const {args}=connected(false,true);
  const sale=L.decodeLaunch(args.account.data);
  const missed=settlementFigures({...sale,raised:10000n},end);
  assert.equal(missed.fee,'0');assert.equal(missed.remainingRefunds,'10000');
  const expired=settlementFigures({...sale,paidBack:1n},sale.deadline);
  assert.equal(expired.mode,'refund');assert.equal(expired.remainingRefunds,String(sale.raised-1n));
  const full=settlementFigures({...sale,state:L.FINALIZED,used:sale.hard,paidBack:3n},end);
  assert.equal(full.remainingRefunds,String(sale.raised-sale.hard-3n));
  assert.throws(()=>settlementFigures({...sale,state:L.FINALIZED,used:1n},end),/Inconsistent/);
});

test('mainnet USDC programs enforce the mint, fee accounts and recipient before Announce',async()=>{
  for (const walletCaps of [true,false]) for (const fill of [0,1]) {
    const pin=await verifyV2(fixtures('mainnet',walletCaps));
    const {args}=sale(pin);
    const net=L.scheduledNet();
    const a={...args,quote:1,usdc:net.usdc,soft:L.MIN_USDC,walletCap:walletCaps?L.MIN_USDC:0n,
      terms:{...args.terms,fill}};
    const [auth]=L.authority(a.launch,pin.program);
    const ix=announceV2(pin,a);
    assert.equal(ix.data[0],1); assert.equal(ix.data[196],fill);
    assert.equal(ix.data.length,walletCaps?312:304);
    assert(ix.keys[8].pubkey.equals(L.ata(auth,net.usdc)));
    assert.equal(String(ix.keys[9].pubkey),net.usdc);
    for (const bad of [{soft:L.MIN_USDC-1n},{usdc:L.NATIVE_MINT},{quoteVault:a.launch},
        {terms:{...a.terms,lpDest:net.treasuryUsdc}},{terms:{...a.terms,lpDest:net.buybackUsdc}}])
      assert.throws(()=>announceV2(pin,{...a,...bad}));
    if(devnet){const dev=await verifyV2(fixtures('devnet',walletCaps));assert.throws(()=>announceV2(dev,a),/venue 4/);}
  }
});

test('USDC Prepare and Finalize fit the frozen ALT for every mint, protocol and cap mode',async()=>{
  const net=L.scheduledNet();
  for (const capped of [false,true]) for(const tp of [L.TOKEN,L.TOKEN_2022])
    for (const protocol of [false,true]) for (const fill of [false,true]) {
      const f=finalized({usdc:true,capped,tp,protocol,fill,lpLock:fill?1:0});
      const {input}=f, {args}=input;
      await refused(f,x=>x.advance(end-1),/announced close/);
      f.advance(end);
      const start=await preflightSettlementV2(input);
      assert.equal(start.quote.currency,'USDC');assert.equal(start.quote.decimals,6);
      assert.equal(start.quote.fee,5_000_000n);assert.equal(start.quote.excess,fill?0n:10_000_000n);
      assert.equal(start.signers.length,4);
      assert(!start.signers.includes(String(args.wsol)));
      assert.equal(start.transaction.serialize().length,protocol?1183+Number(tp===L.TOKEN_2022):926);
      input.recovery=start.recovery;
      f.land();
      const finish=await preflightSettlementV2(input);
      assert.equal(finish.signers.length,3);
      assert.equal(finish.transaction.serialize().length,(protocol?1225:1070)+Number(tp===L.TOKEN_2022));
      const instructions=settlementV2(finish.pin,args);
      const ix=instructions.finalize.at(-1);
      assert(ix.keys[6].pubkey.equals(f.quoteVault));assert(ix.keys[7].pubkey.equals(f.quoteMint));
      assert.equal(String(ix.keys[10].pubkey),net.treasuryUsdc);
      assert.equal(String(ix.keys[11].pubkey),net.buybackUsdc);
      assert(ix.keys[16].pubkey.equals(L.ata(f.ammAuth,f.quoteMint)));
      if (protocol) {
        assert(ix.keys[28].pubkey.equals(L.ata(ix.keys[26].pubkey,f.quoteMint)));
        assert(ix.keys[28].isWritable);
      }
      for(const ix of [...instructions.prepare,...instructions.finalize])
        assert(!ix.keys.some(({pubkey:k})=>k.equals(args.wsol)||k.equals(L.NATIVE_MINT)));
    }
});

test('USDC preflight checks gross backing, SPL custody, and prepared protocol accounts',async()=>{
  const net=L.scheduledNet();
  for(const change of [
    f=>{f.data[13]=9;},f=>{f.data[80]++;},f=>{f.data[312]++;},f=>{f.data[676]++;},
    f=>{f.get(f.quoteMint).data[44]++;},f=>{f.get(f.quoteMint).owner=L.TOKEN_2022;},
    f=>{f.get(f.quoteVault).data.writeBigUInt64LE(109999999n,64);},
    f=>{f.get(f.quoteVault).data[72]=1;},f=>{f.get(f.quoteVault).data[108]=2;},
    f=>{f.get(net.buybackUsdc).data[32]++;},f=>{f.get(net.treasuryUsdc).data[0]++;},
  ]) await refused(finalized({usdc:true}),change);
  const f=finalized({usdc:true,protocol:true});
  f.get(f.quoteVault).data.writeBigUInt64LE(110000001n,64);
  f.input.recovery=(await preflightSettlementV2(f.input)).recovery;
  f.land();
  const destination=L.decodeLaunch(f.data).protocol.destination;
  await refused(f,()=>f.put(L.ata(destination,f.quoteMint),null),/Prepared protocol/);
});

test('mainnet wallet verifies the release before Announce and pins both stages to its owner and cluster',async t=>{
  const saved=Date.now;
  t.after(()=>{Date.now=saved;});
  for(const capped of [true,false]) for(const usdc of [true,false]) {
    const {f,args,connection,journal}=connected(capped,true,usdc);
    Date.now=()=>f.input.now*1000;
    const release=f.input.release;
    const pin=await verifyVenue4Release(connection,release);
    assert.equal(pin.cluster,'mainnet');assert.equal(pin.walletCaps,capped);
    assert.equal(pin.program,String(release.program));
    await assert.rejects(verifyVenue4Release(connection,{...release,walletCaps:!capped}));
    await assert.rejects(reviewVenue4(connection,args.launch),/devnet only/);
    await assert.rejects(prepareVenue4Step(connection,args,journal,{...release,program:k(100)}),/Unknown native/);
    const summary=await reviewVenue4(connection,args.launch,undefined,release);
    assert.equal(summary.network,'mainnet');assert.equal(summary.figures.currency,usdc?'USDC':'SOL');
    assert.equal(summary.figures.poolQuote,'95000000');
    const first=await prepareVenue4Step(connection,args,journal,release);
    assert.equal(first.stage,'prepare');
    assert.equal(first.journalKey,['v4',f.input.snapshot.genesisHash,pin.program,args.launch,args.payer].join('/'));
    f.land();
    const next=await prepareVenue4Step(connection,args,{...journal},release);
    assert.equal(next.stage,'finalize');assert.equal(next.journalKey,first.journalKey);
    assert.equal((await journal.load(next.journalKey)).checksum,next.recovery.checksum);
    assert.equal(f.simulations.length,2);
  }
});

function attachHook(f) {
  const {input,data,mint,put,get}=f;
  const [hook,list]=hookKeys(k(190),mint);
  data[465]=1;
  const mintAcc=get(mint), mintData=Buffer.alloc(234);
  mintData.set(mintAcc.data.subarray(0,82));
  mintData[165]=1;
  mintData.set([14,0,64,0],166);
  mintData.set(hook.toBytes(),202);
  mintAcc.data=mintData;
  input.args.hookHint=hook;
  const manifest=raw(hook,51);
  manifest.data.set([105,37,101,197,75,251,102,26,39,0,0,0,1]);
  manifest.data.set(k(191).toBytes(),17);
  manifest.data[50]=1;
  put(list,manifest);
  put(hook,{...raw(L.LOADER_UPG,36),executable:true});
}

test('creator settlement uses its pinned table for both transfers, cap modes and quotes', async()=>{
  for(const capped of [false,true]) for(const usdc of [false,true]) for(const protocol of [false,true]){
    const f=finalized({capped,usdc,protocol,tp:L.TOKEN_2022,creator:true});
    attachHook(f);
    const {input}=f;
    const first=await preflightSettlementV2(input);
    assert.equal(first.stage,'prepare');
    assert.equal(first.quote.ammV2Fees.cliff,3_000_000n);
    input.recovery=first.recovery;
    f.land();
    const final=await preflightSettlementV2(input);
    assert.equal(final.stage,'finalize');
    assert(final.transaction.serialize().length<=1232);
    assert.equal(String(final.transaction.message.addressTableLookups[0].accountKey),CREATOR_TABLE);
    const instruction=final.transaction.message.compiledInstructions.at(-1);
    assert.equal(instruction.data[2],3);
    assert.equal(instruction.accountKeyIndexes.length,protocol?35:27);
  }
});

const quoteBuild={skip:!existsSync(new URL('../../build/lean_launch_quote_creator.so',import.meta.url))};
test('SPL creator announcements bind the verified token release, not the older USDC release',quoteBuild,async()=>{
  const f=finalized({customQuote:true}), base={...f.fixture,...f.input.release};
  const pin=await verifyV2(base);
  assert(pin.customQuote && pin.customSplit && pin.instant);
  for (const bad of [{instant:false},{customQuote:false},{walletCaps:true},{customSplit:false}])
    await assert.rejects(verifyV2({...base,...bad}));
  const {args}=sale(pin);
  const x={...args,quote:1,quoteMint:f.quoteMint,customQuote:true,quoteDecimals:8,soft:106n,
    start:0,end:86400,walletCap:1n,terms:{...args.terms,ammV2Fees:L.decodeLaunch(f.data).terms.ammV2Fees}};
  const ix=announceV2(pin,x);
  assert(ix.keys[8].pubkey.equals(f.quoteVault) && ix.keys[9].pubkey.equals(f.quoteMint));
  assert.equal(ix.data.readBigUInt64LE(304),1n);
  const t22=announceV2(pin,{...x,quoteTokenProgram:L.TOKEN_2022});
  assert(t22.keys[8].pubkey.equals(L.ata(f.auth,f.quoteMint,L.TOKEN_2022)));
  assert.deepEqual(t22.data,ix.data);
  assert.equal(t22.keys.length,ix.keys.length);
  for(const bad of [{quote:0},{customQuote:false},{quoteMint:x.mint},{quoteMint:L.NATIVE_MINT},{soft:105n},
    {quoteDecimals:256},{quoteMint:L.NETS.mainnet.usdc,quoteDecimals:6}])
    assert.throws(()=>announceV2(pin,{...x,...bad}));
  assert.throws(()=>decodeLaunchV2(pin,x.launch,f.input.args.account));
  const legacy=await verifyV2(fixtures());
  assert.throws(()=>announceV2(legacy,{...x,terms:args.terms}));
});

test('SPL settlement keeps small transactions on v0, preserves v1 budget and simulates exact bytes',quoteBuild,async()=>{
  for(const protocol of [false,true]) for(const tp of [L.TOKEN,L.TOKEN_2022]) for(const qtp of [L.TOKEN,L.TOKEN_2022]) {
    const f=finalized({customQuote:true,protocol,tp,qtp});
    if (tp===L.TOKEN_2022) attachHook(f);
    const {input}=f;
    const start=await preflightSettlementV2(input);
    assert.equal(start.stage,'prepare');
    assert.equal(start.quote.currency,'SPL');
    assert.equal(start.quote.quoteMint,String(f.quoteMint));
    assert.equal(start.quote.quoteTokenProgram,String(qtp));
    assert.equal(start.slot,input.snapshot.slot);
    if (!start.v1) assert(start.transaction.message.getAccountKeys({addressLookupTableAccounts:[start.table]}).length);
    assert.equal(start.quote.decimals,8);
    input.recovery=start.recovery;
    f.land();
    const finish=await preflightSettlementV2(input);
    const step=settlementV2(finish.pin,{...input.args,mintAccount:f.get(f.mint),hookRead:f.get}).finalize.at(-1);
    assert(step.keys[6].pubkey.equals(f.quoteVault) && step.keys[7].pubkey.equals(f.quoteMint));
    assert(step.keys[8].pubkey.equals(L.TOKEN));
    assert(step.keys[10].pubkey.equals(L.ata(f.net.treasury,f.quoteMint,qtp)));
    assert(step.keys[11].pubkey.equals(L.ata(f.net.buyback,f.quoteMint,qtp)));
    assert(step.keys[16].pubkey.equals(L.ata(f.ammAuth,f.quoteMint,qtp)));
    const shift=Number(qtp===L.TOKEN_2022);
    if(shift) assert(step.keys[24].pubkey.equals(L.TOKEN_2022));
    assert.equal(finish.stage,'finalize');
    assert.equal(!!finish.v1,!!start.finalizeRequiresV1);
    if(protocol) assert(step.keys[28+shift].pubkey.equals(L.ata(step.keys[26+shift].pubkey,f.quoteMint,qtp)));
    if(protocol && tp===L.TOKEN_2022) {
      assert(finish.v1 && !finish.transaction && finish.bytes.length<=4096);
      assert.deepEqual(finish.bytes,f.simulations.at(-1));
      assert.deepEqual(finish.signers,inspectV1(finish.bytes).signerKeys.map(String));
      await assert.rejects(preflightSettlementV2({...input,simulate:async(bytes,opts)=>{
        const result=await input.simulate(bytes,opts);
        bytes[8]^=1;
        return result;
      }}),/changed/);
    } else {
      assert(!finish.v1 && finish.transaction.serialize().length<=1232);
      assert(finish.transaction.message.getAccountKeys({addressLookupTableAccounts:[finish.table]}).length);
    }
  }
});

test('SPL settlement verifies finalized custody and budgets for missing fee accounts',quoteBuild,async()=>{
  for (const change of [
    f=>{f.get(f.quoteVault).data[0]++;},f=>{f.get(f.quoteVault).owner=L.TOKEN_2022;},
    f=>{f.get(f.quoteMint).data[44]++;},f=>{f.get(f.quoteVault).data[108]=2;},
    f=>{f.get(L.ata(f.net.treasury,f.quoteMint)).data[32]++;},f=>{f.get(f.quoteMint).data[45]=0;},
    f=>{f.data[13]=6;},f=>{f.data[80]++;},f=>{f.get(f.quoteVault).data[129]=1;},
    f=>{f.get(f.quoteVault).data.writeBigUInt64LE(10n,64);}
  ]) await refused(finalized({customQuote:true}),change);
  const f=finalized({customQuote:true}), before=await preflightSettlementV2(f.input);
  f.put(L.ata(f.net.treasury,f.quoteMint),null);
  f.put(L.ata(f.net.buyback,f.quoteMint),null);
  const after=await preflightSettlementV2(f.input);
  assert.equal(after.quote.prepareRent-before.quote.prepareRent,2n*BigInt(rent(165)));
  await assert.rejects(preflightSettlementV2({...f.input,args:{...f.input.args,
    maxRentLamports:before.quote.prepareRent+before.quote.finalizeRent}}),/budget/);
  const t22=finalized({customQuote:true,qtp:L.TOKEN_2022});
  const checked=await preflightSettlementV2(t22.input);
  assert.equal(checked.quote.finalizeRent-before.quote.finalizeRent,BigInt(rent(170)-rent(165)));
  t22.get(t22.quoteMint).data[166]=14;
  await assert.rejects(preflightSettlementV2(t22.input));
  t22.get(t22.quoteMint).data[166]=18;
  t22.put(t22.quoteMint,mintInfo(L.TOKEN,2_000_000_000n,8,k(101)));
  await assert.rejects(preflightSettlementV2(t22.input));
});

test('public client reads arbitrary quote identity and routes v1 simulation without signatures',quoteBuild,async t=>{
  const {f,args,journal,connection}=connected(false,true,false,{customQuote:true,protocol:true,tp:L.TOKEN_2022,qtp:L.TOKEN_2022});
  attachHook(f);
  const saved=Date.now;t.after(()=>{Date.now=saved;});Date.now=()=>f.input.now*1000;
  const release=f.input.release;
  const r=await reviewVenue4(connection,args.launch,undefined,release);
  assert.equal(r.figures.quoteMint,String(f.quoteMint));
  assert.equal(r.figures.decimals,8);
  const setup=await prepareVenue4Step(connection,{...args,simulateV1:f.input.simulate},journal,release);
  assert(setup.finalizeRequiresV1);
  f.land();
  const finish=await prepareVenue4Step(connection,{...args,simulateV1:f.input.simulate},journal,release);
  assert.equal(finish.stage,'finalize');
  assert(finish.v1 && finish.bytes.length);
  assert.equal(f.simulations.length,2);
});

function feeHook(f){
  const {quoteMint,quoteVault,net,input:{args},get,put}=f, qtp=L.TOKEN_2022;
  const [hook,list]=hookKeys(k(192),quoteMint);
  const info=get(quoteMint);
  info.data=Buffer.concat([info.data,Buffer.from([14,0,64,0]),Buffer.alloc(32),hook.toBuffer(),
    Buffer.from([1,0,108,0]),Buffer.alloc(108)]);
  const fee=306;
  info.data.writeBigUInt64LE(50_000_000n,fee+80);
  info.data.writeUInt16LE(100,fee+88);
  info.data.writeBigUInt64LE(10n,fee+90);
  info.data.writeBigUInt64LE(50_000_000n,fee+98);
  info.data.writeUInt16LE(500,fee+106);
  for(const address of [quoteVault,...[net.treasury,net.buyback].map(owner=>L.ata(owner,quoteMint,qtp))]) {
    const a=get(address);
    a.data=Buffer.concat([a.data,Buffer.from([15,0,1,0,0,2,0,8,0]),Buffer.alloc(8)]);
    a.data.writeBigUInt64LE(102n,179);
  }
  const manifest=raw(hook,51);
  manifest.data.set([105,37,101,197,75,251,102,26,39,0,0,0,1,0,0,0,1,3,0,3,2,2,8,8]);
  put(list,manifest);
  put(hook,{...raw(L.LOADER_UPG,36),executable:true});
  args.quoteHookHint=hook;
  return {hook,list,info,manifest};
}

const extensionBuild={skip:!existsSync(new URL('../../build/lean_launch_extended_quote_creator.so',import.meta.url))};
test('only the extended mainnet release accepts the extended token instruction format',extensionBuild,async()=>{
  const f=finalized({extendedQuote:true});
  const base={...f.fixture,...f.input.release},pin=await verifyV2(base);
  for(const bad of [{extendedQuote:false},{extendedQuote:'true'},{instant:false},{customQuote:false},{walletCaps:true}])
    await assert.rejects(verifyV2({...base,...bad}));
  const {args}=sale(pin);
  const x={...args,quote:1,quoteMint:f.quoteMint,quoteTokenProgram:L.TOKEN_2022,extendedQuote:true,customQuote:true,
    quoteDecimals:8,soft:106n,start:0,end:86400,walletCap:1n,terms:{...args.terms,ammV2Fees:L.decodeLaunch(f.data).terms.ammV2Fees}};
  const ix=announceV2(pin,x);
  assert.equal(ix.data[0],1);
  assert(ix.keys[8].pubkey.equals(f.quoteVault) && ix.keys[9].pubkey.equals(f.quoteMint));
  assert.throws(()=>announceV2(pin,{...x,quoteTokenProgram:L.TOKEN}));
  assert.throws(()=>announceV2(pin,{...x,extendedQuote:false}));
});

test('extended quotes derive all six hook groups, debit gross amounts, and price pool funding net of epoch fees',extensionBuild,async t=>{
  const saved=Date.now;t.after(()=>{Date.now=saved;});
  const {f,args,connection,journal}=connected(false,true,false,{extendedQuote:true,tp:L.TOKEN_2022,protocol:true});
  const {input,auth,data,quoteMint,quoteVault}=f;
  Date.now=()=>input.now*1000;
  attachHook(f);
  const {hook,list}=feeHook(f);
  for(const [off,n] of [[208,112n],[232,9_000_000n],[376,9_000_000n],[384,4n],[392,500_000n],[448,9000n],[456,500_000n]])
    data.writeBigUInt64LE(n,off);
  const release=input.release;
  const review=await reviewVenue4(connection,args.launch,undefined,release);
  assert.equal(review.currentQuote.transferHook,String(hook));
  assert.equal(review.figures.poolQuoteCredit,'89100000');
  assert.equal(review.figures.openingPrice,null);
  assert.doesNotThrow(()=>JSON.stringify(review));
  const prepare=await prepareVenue4Step(connection,{...args,simulateV1:input.simulate},journal,release);
  assert.equal(prepare.quote.poolQuoteCredit,89_100_000n);
  assert.equal(prepare.quote.finalizeRent,BigInt(rent(187)));
  assert(prepare.finalizeRequiresV1);
  f.land();f.clock.data.writeBigUInt64LE(10n,16);
  const result=await prepareVenue4Step(connection,{...args,simulateV1:input.simulate},journal,release);
  assert(result.v1);
  assert.equal(result.quote.poolQuote,90_000_000n);
  assert.equal(result.quote.poolQuoteCredit,85_500_000n);
  assert.equal(result.quote.protocolQuoteCredit,4_750_000n);
  assert.equal(result.quote.treasuryCredit,2_375_000n);
  assert.equal(result.quote.buybackCredit,2_375_000n);
  const step=settlementV2(result.pin,{...args,mintAccount:f.get(f.mint),hookRead:f.get}).finalize.at(-1);
  assert.deepEqual([...step.data.slice(2)],[3,3,3,3,3,3]);
  for(const [i,destination,amount] of [[33,16,90_000_000n],[39,29,5_000_000n],[42,10,2_500_000n],[45,11,2_500_000n]]) {
    const token=step.keys[destination].pubkey;
    const debit=Buffer.alloc(8);debit.writeBigUInt64LE(amount);
    const expected=PublicKey.findProgramAddressSync([quoteVault.toBytes(),token.toBytes(),debit],hook)[0];
    assert.deepEqual(step.keys.slice(i,i+3).map(k=>String(k.pubkey)),[expected,hook,list].map(String));
  }
  assert(step.keys[2].pubkey.equals(auth));
  assert(step.keys[7].pubkey.equals(quoteMint));
});

test('extended settlement rejects unverified hook inputs and unusable credits before preparing',extensionBuild,async()=>{
  for (const invalidate of [
    (f,p)=>{f.get(p.hook).executable=false;},
    (f,p)=>{p.manifest.owner=k(21);},
    (f,p)=>{p.manifest.data[49]=1;},
    (f,p)=>{p.info.data.writeUInt16LE(10000,394);p.info.data.writeBigUInt64LE(100_000_000n,386);},
    (f,p)=>{p.info.data[234]=12;},
    f=>{f.get(f.quoteVault).data[174]=1;},
    f=>{f.get(f.quoteVault).data.writeBigUInt64LE(109999999n,64);},
  ]) {
    const f=finalized({extendedQuote:true});
    invalidate(f,feeHook(f));
    await assert.rejects(preflightSettlementV2(f.input));
    assert.equal(f.simulations.length,0);
  }
  const f=finalized({extendedQuote:true});
  feeHook(f);
  const start=await preflightSettlementV2(f.input);
  const step=settlementV2(start.pin,{...f.input.args,mintAccount:f.get(f.mint),hookRead:f.get}).finalize.at(-1);
  assert.deepEqual([...step.data.slice(2)],[0,3,0,0,3,3]);
});
