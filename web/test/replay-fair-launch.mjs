import {test} from "node:test";
import assert from "node:assert/strict";
import {copyFileSync,existsSync,mkdirSync,mkdtempSync,readFileSync,rmSync,symlinkSync,writeFileSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";
import {execFileSync} from "node:child_process";
import {createHash} from "node:crypto";
import {fileURLToPath} from "node:url";
import {compareBuild, releaseFor, replay, inspect} from "../../scripts/replay-fair-launch.mjs";
import {PublicKey} from "@solana/web3.js";
import * as L from "../launch.js";
import {V2_AMM,V2_GENESIS} from "../ammV2.js";
import {splitBuilds} from "../splitBuilds.js";
import {instantBuilds} from "../instantBuilds.js";
import {quoteBuilds} from "../quoteBuilds.js";
import {extendedQuoteBuilds} from "../extendedQuoteBuilds.js";

const root=fileURLToPath(new URL("../../",import.meta.url));
const releases=JSON.parse(readFileSync(root+"scripts/fair-launch-releases.json","utf8"));
const program=Object.keys(releases.v5.programs)[0],release=releaseFor(program);
const bytes=readFileSync(root+release.file),address=String(L.SYSTEM),mint=String(L.TOKEN);
const fixture=async()=>({release,bytes,observation:{slot:100,program,mint}});
test("all pinned mainnet hashes, lengths and manifests belong to the specified release",()=>{
  const distinct=new Set();
  for(const [family,group] of Object.entries(releases))for(const id of Object.keys(group.programs)){
    const p=releaseFor(id);
    assert.equal(String(new PublicKey(id)),id);
    assert(!distinct.has(id)); distinct.add(id);
    assert.equal(p.family,family);
    const show=file=>execFileSync("git",["-C",root,"show",p.revision+":"+file]);
    const data=show(p.file);
    assert.equal(data.length,p.size);
    assert.equal(createHash("sha256").update(data).digest("hex"),p.sha256);
    assert(show(p.manifest).toString().trim().split(/\r?\n/).some(row=>row.split(/\s+/).join(" ")===p.sha256+" "+p.file));
    assert.equal(p.proofs.length===0,family==="creator"&&!p.capped);
  }
  assert.equal(distinct.size,21+["instant","quote","extended-quote"].reduce((n,k)=>n+Object.keys(releases[k]?.programs??{}).length,0));
  if(releases.quote) assert.deepEqual(Object.values(releases.quote.programs).map(p=>p.venue).sort(),[2,3,4,5]);
  if(releases["extended-quote"]) assert.deepEqual(Object.values(releases["extended-quote"].programs).map(p=>p.venue),[4]);
  assert.throws(()=>releaseFor(address));
  assert.throws(()=>compareBuild(root,release,Buffer.alloc(bytes.length)));
});

// Use a local release list for the fixtures. Tests never register fixture
// addresses with the real replay module, including before a deployment.
for(const family of ["split","instant","quote","extended-quote"]) test(family+" binds the frozen build, timing, cap policy, table and proof scope",async t=>{
  const instant=family!=="split", extendedQuote=family==="extended-quote",customQuote=extendedQuote || family==="quote";
  const dir=mkdtempSync(join(tmpdir(),"lean-split-replay-"));
  t.after(()=>rmSync(dir,{recursive:true,force:true}));
  mkdirSync(join(dir,"scripts"));
  symlinkSync(join(root,"web"),join(dir,"web"),"dir");
  const runner=join(dir,"scripts/replay-fair-launch.mjs");
  copyFileSync(join(root,"scripts/replay-fair-launch.mjs"),runner);
  const key=i=>new PublicKey(Buffer.alloc(32,i));
  const programs={};
  for(const venue of extendedQuote ? [4] : [2,3,4,5]) {
    const [size,sha256]=(extendedQuote ? extendedQuoteBuilds : customQuote ? quoteBuilds : instant ? instantBuilds : splitBuilds)[venue];
    const file="build/lean_launch_"+family.replace("-","_")+"_"+({2:"cpmm",3:"damm",4:"creator",5:"dlmm"})[venue]+".so";
    programs[key(venue)]={venue,size,sha256,file,capped:false};
  }
  const group={manifest:"build/"+family.toUpperCase()+"-SHA256SUMS",build:"check-"+family+"-built",proofs:[family+"-proofs"],programs};
  const pins=join(dir,"scripts/fair-launch-releases.json");
  writeFileSync(pins,JSON.stringify({[family]:group}));
  const mock=await import(runner);
  writeFileSync(pins,JSON.stringify({[family]:{...group,proofs:[instant?"split-proofs":"creator-proofs"]}}));
  const stale=await import(runner+"?stale");
  assert.throws(()=>stale.releaseFor(String(key(4))));
  const account=(owner,raw,executable=false)=>({owner:String(owner),data:[raw.toString("base64"),"base64"],executable});
  const loader=(program,bytes,pad=false)=>{
    const header=Buffer.alloc(36), data=Buffer.alloc(45+bytes.length*(pad?2:1));
    header.writeUInt32LE(2);
    header.set(L.programData(program).toBuffer(),4);
    data.writeUInt32LE(3);
    data.writeBigUInt64LE(program===L.DLMM_PROGRAM ? 423977638n : 1n,4);
    data.set(bytes,45);
    return [account(L.LOADER_UPG,header,true),account(L.LOADER_UPG,data)];
  };
  const context={slot:440000000}, clock=Buffer.alloc(40);
  clock.writeBigUInt64LE(BigInt(context.slot));
  clock.writeBigInt64LE(BigInt(Math.floor(Date.now()/1000)),32);
  const ammFile=join(root,"tests/fixtures/lean_amm_v2.so");
  for(const [id,{venue,file}] of Object.entries(programs)) {
    assert.throws(()=>releaseFor(id));
    const release=mock.releaseFor(id), elf=readFileSync(root+file);
    assert.deepEqual(release.proofs,[family+"-proofs"]);
    compareBuild(root,release,elf);
    if((venue===4&&!existsSync(ammFile)) || (venue===5&&!process.env.DLMM_ELF)) {
      t.diagnostic("Missing venue fixture, only the build was checked for venue "+venue);
      continue;
    }
    const venueRows=venue===4 ? loader(V2_AMM.mainnet,readFileSync(ammFile),true) :
      venue===5 ? loader(L.DLMM_PROGRAM,readFileSync(process.env.DLMM_ELF)) : [];
    const sale=Buffer.alloc(L.LAUNCH_SIZE);
    sale.write("LLAUNCH1");
    sale.set([L.authority(address,id)[1],0,venue,L.ANNOUNCED,6,9],8);
    sale.set(key(8).toBuffer(),16);
    const qm=key(18), authority=L.authority(address,id)[0], qtp=venue===4?L.TOKEN_2022:L.TOKEN, qv=L.ata(authority,qm,qtp);
    const mintData=Buffer.alloc(extendedQuote?234:82), vaultData=Buffer.alloc(extendedQuote?175:165);
    if(customQuote) {
      sale[9]=1; sale[13]=8; sale.set(qv.toBuffer(),80);
      mintData[44]=8; mintData[45]=1;
      mintData[46]=1; mintData.set(key(19).toBuffer(),50);
      vaultData.set(qm.toBuffer()); vaultData.set(authority.toBuffer(),32); vaultData[108]=1;
      if (extendedQuote) {
        mintData.set([1,14,0,64,0],165);mintData.set(key(23).toBuffer(),202);
        vaultData.set([2,7,0,0,0,15,0,1,0,0],165);
      }
    }
    for(const [offset,value] of [[176,1],[208,1000000000],[216,2000000000],
        [224,8000000],[232,2000000],[352,1],[360,8000000],[368,2],[376,2000000],[448,9500]])
      sale.writeBigUInt64LE(BigInt(value),offset);
    sale.set(key(10).toBuffer(),644);
    if(venue===2) sale.set(key(11).toBuffer(),676);
    if(venue===3) sale.writeBigUInt64LE(1000000n,606);
    if(venue===4) sale.writeUInt32LE(3000000,606);
    if(venue===5){sale.writeUInt16LE(50,602);sale.writeUInt16LE(35,604);}
    const read=(tamper=()=>{})=>mock.inspect(address,async (method,[keyOrKeys])=>{
      if(method==="getGenesisHash")return V2_GENESIS.mainnet;
      if(method==="getAccountInfo") {
        if(keyOrKeys===address) return {context,value:account(id,sale)};
        assert(customQuote && keyOrKeys===String(qv));
        return {context,value:account(qtp,vaultData)};
      }
      assert.equal(method,"getMultipleAccounts");
      const value=[account("Sysvar1111111111111111111111111111111111111",clock),
        account(id,sale),...loader(id,elf),...venueRows];
      if(customQuote) {
        assert.deepEqual(keyOrKeys.slice(-2),[String(qv),String(qm)]);
        value.push(account(qtp,vaultData),account(qtp,mintData));
      }
      tamper(value);
      return {context,value};
    });
    const dates=(open,duration)=>{
      sale.writeBigUInt64LE(open,184);
      sale.writeBigUInt64LE(open+duration,192);
      sale.writeBigUInt64LE(open+duration+172800n,200);
    };
    if(instant) {
      for(const [open,duration] of [[0n,86401n],[1n,86399n],[86401n,86399n],
          [2592002n,86400n],[1n,2592001n]]) {
        dates(open,duration);
        await assert.rejects(read());
      }
      dates(2592001n,2592000n);
      assert.equal((await read()).observation.funding_window.duration_seconds,"2592000");
      dates(1n,86400n);
      sale.writeBigUInt64LE(259200n,200);
      await assert.rejects(read());
      dates(1n,86400n);
    } else {
      dates(1n,86400n);
      await assert.rejects(read());
      dates(86401n,1n);
    }
    const {observation}=await read();
    if(instant) assert.deepEqual(observation.funding_window,{announced:"1",start:"1",end:"86401",
      duration_seconds:"86400",settlement_deadline:"259201"});
    assert.equal(observation.wallet_limit,null);
    assert.deepEqual(observation.token_units,{contributors:"8000000",pool:"2000000",team:"0",protocol:"0"});
    if(customQuote) {
      assert.deepEqual(observation.quote,{mint:String(qm),vault:String(qv),token_program:String(qtp),
        ...(extendedQuote ? {extensions:[14],transfer_hook:String(key(23)),hook_authority:null,transfer_fee:null,
          mint_sha256:createHash("sha256").update(mintData).digest("hex")} : {}),
        decimals:8,minimum_deposit_units:"1",vault_units:"0",vault_frozen:false,mint_authority:null,freeze_authority:String(key(19)),
        treasury_ata:String(L.ata(L.NETS.mainnet.treasury,qm,qtp)),buyback_ata:String(L.ata(L.NETS.mainnet.buyback,qm,qtp))});
      const fixture=async()=>({release,bytes:elf,observation});
      assert.equal((await mock.replay(address,{checkOnly:true,quoteMint:String(qm)},fixture)).family,family);
      await assert.rejects(mock.replay(address,{checkOnly:true,quoteMint:address},fixture));
      for(const [row,off] of [[-1,44],[-1,45],[-2,0],[-2,32],[-2,72],[-2,108],[-2,129],[1,80]]) {
        await assert.rejects(read(rows=>{
          const a=rows.at(row), bytes=Buffer.from(a.data[0],"base64");
          bytes[off]^=1; a.data[0]=bytes.toString("base64");
        }));
      }
      await assert.rejects(read(rows=>{rows.at(-1).owner=String(qtp===L.TOKEN?L.TOKEN_2022:L.TOKEN);}));
      vaultData[108]=2;
      await assert.rejects(read());
      sale[11]=L.FINALIZED;
      if(venue===4) sale.set(key(21).toBytes(),676);
      assert.equal((await read()).observation.quote.vault_frozen,true);
      vaultData[129]=1;
      await assert.rejects(read());
      vaultData[129]=0;vaultData[108]=1;sale[11]=L.ANNOUNCED;
      if(venue===4) sale.fill(0,676,708);
    }
    sale.writeUInt32LE(1,356);
    if(customQuote) assert.deepEqual((await read()).observation.wallet_limit,{fixed_units:"1"});
    else await assert.rejects(read());
    sale.writeUInt32LE(20000000,356);
    assert.deepEqual((await read()).observation.wallet_limit,{fixed_units:"20000000"});
    sale.writeUInt16LE(200,14);
    if(venue>=4) assert.deepEqual((await read()).observation.wallet_limit,{bps:200});
    else await assert.rejects(read());
    sale.writeUInt16LE(0,14);
    sale[360]^=1;
    await assert.rejects(read());
    sale[360]^=1;
    elf[0]^=1;
    await assert.rejects(read());
  }
});
test("no command when evidence is missing, identities conflict or check-only was specified",async()=>{
  let ran=0;
  const none=()=>ran++;
  await assert.rejects(inspect("address; anything",none));
  await assert.rejects(inspect(address,async method=>method==="getGenesisHash"?V2_GENESIS.devnet:{}));
  for(const args of [{program:mint},{mint:address}])await assert.rejects(replay(address,args,fixture,none));
  assert.equal((await replay(address,{checkOnly:true},fixture,none)).source_proofs,"not_run");
  assert.equal(ran,0);
});
test("dispatch the approved local sequence, fail closed after an error or mismatched second read",async()=>{
  const calls=[];
  const run=(dir,targets)=>{calls.push(targets)};
  const result=await replay(address,{program,mint},fixture,run);
  assert.deepEqual(calls,[["check-built"],["proofs"]]);
  assert.equal(result.family,"v5");
  const reject=()=>{throw Error("fixture")};
  await assert.rejects(replay(address,{},fixture,reject),/fixture/);
  let n=0;
  const change=async()=>{const f=await fixture(); if(n++)f.observation.mint=address;return f};
  await assert.rejects(replay(address,{},change,run));
});
