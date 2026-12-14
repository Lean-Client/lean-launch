import {test} from "node:test";
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
import {createHash} from "node:crypto";
import {fileURLToPath} from "node:url";
import {compareBuild, releaseFor, replay, inspect} from "../../scripts/replay-fair-launch.mjs";
import {PublicKey} from "@solana/web3.js";
import * as L from "../launch.js";
import {V2_GENESIS} from "../ammV2.js";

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
  assert.equal(distinct.size,16);
  assert.throws(()=>releaseFor(address));
  assert.throws(()=>compareBuild(root,release,Buffer.alloc(bytes.length)));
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
