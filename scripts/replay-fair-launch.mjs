#!/usr/bin/env node
// Run on the reviewer's machine. No MCP response, mint name or on-chain
// string can choose a shell command, git revision, file name or build target.
import {createHash} from "node:crypto";
import {execFileSync, spawnSync} from "node:child_process";
import {mkdtempSync, readFileSync, rmSync, symlinkSync} from "node:fs";
import {tmpdir} from "node:os";
import {join, resolve} from "node:path";
import {fileURLToPath} from "node:url";
import {createRequire} from "node:module";
const {PublicKey}=createRequire(new URL("../web/package.json",import.meta.url))("@solana/web3.js");
import * as L from "../web/launch.js";
import {decodeLaunchV2, verifyV2, V2_AMM, V2_GENESIS} from "../web/ammV2.js";
import {splitBuilds} from "../web/splitBuilds.js";
import {instantBuilds} from "../web/instantBuilds.js";
import {quoteBuilds} from "../web/quoteBuilds.js";
import {extendedQuoteBuilds} from "../web/extendedQuoteBuilds.js";
import {quotePolicy} from "../web/creatorHook.js";

const root=fileURLToPath(new URL("../",import.meta.url));
const pins=JSON.parse(readFileSync(new URL("fair-launch-releases.json",import.meta.url),"utf8"));
const clock="SysvarC1ock11111111111111111111111111111111";
const sha=data=>createHash("sha256").update(data).digest("hex");
const requireThat=x=>{ if (!x) throw Error("Invalid release or chain evidence"); };
const canonical=s=>typeof s==="string" && /^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(s) && String(new PublicKey(s))===s;

export function releaseFor(program) {
  for(const [family,p] of Object.entries(pins)) {
    if(Object.hasOwn(p.programs,program)) {
      const {programs,...terms}=p;
      const r={family,program,...terms,...programs[program]};
      if(["split","instant","quote","extended-quote"].includes(family)) {
        // One pinned executable per venue. Optional limits live in each sale.
        const expected=({instant:instantBuilds,split:splitBuilds,quote:quoteBuilds,"extended-quote":extendedQuoteBuilds})[family][r.venue];
        requireThat(expected && r.capped===false && r.size>0 && r.size===expected[0] && r.sha256===expected[1] &&
          r.manifest==="build/"+family.toUpperCase()+"-SHA256SUMS" && r.build==="check-"+family+"-built" &&
          r.proofs.length===1 && r.proofs[0]===family+"-proofs");
      }
      return {...r,proofs:family==="creator" && !r.capped ? [] : r.proofs};
    }
  }
  throw Error("Unrecognized release");
}

// Read every allocation slot, including unused slots omitted by decodeLaunch.
// These amounts are the recorded partition. Replay does not prove the original
// mint supply, transfer tax or the number of tokens any one wallet will receive.
function splitEvidence(l,raw,instant) {
  const minimum=L.quoteMinimum(l);
  const {notice,window}=L.NETS.mainnet;
  requireThat(l.quote<=1 && l.deadline===l.end+window && !L.checkPoolTerms(l.venue,l.terms) &&
    (l.venue>=4 || raw.readUInt16LE(14)===0) &&
    (l.walletCapBps || !l.walletCap || (l.walletCap>=minimum && l.walletCap<=l.hard)));
  const table=[], totals=[0n,0n,0n,0n,0n];
  for(let i=0;i<6;i++) {
    const k=raw[352+16*i], n=raw.readBigUInt64LE(360+16*i);
    requireThat(k<=4 && (k || !n));
    table.push([k,n]);
    totals[k]+=n;
  }
  const supply=l.tPresale+l.tPool+l.tTeam+l.tProtocol;
  requireThat(supply<(1n<<64n) && totals[1]===l.tPresale && totals[2]===l.tPool &&
    totals[3]===l.tTeam && totals[4]===l.tProtocol &&
    !L.checkTerms({...l,now:l.announced,notice,supply,table,customSplit:true,instant}));
  if(l.venue===5) requireThat(l.tPool>=1000000n && l.soft*l.poolBps/10000n>=900000n);
  return {token_units:{contributors:String(l.tPresale),pool:String(l.tPool),
    team:String(l.tTeam),protocol:String(l.tProtocol)},
    wallet_limit:l.walletCapBps ? {bps:l.walletCapBps} : l.walletCap ? {fixed_units:String(l.walletCap)} : null,
    ...(instant ? {funding_window:{announced:String(l.announced),start:String(l.start),
      end:String(l.end),duration_seconds:String(l.end-l.start),settlement_deadline:String(l.deadline)}} : {})};
}

async function rpc(method,params) {
  const url=process.env.SOLANA_RPC_URL || "https://api.mainnet-beta.solana.com";
  requireThat(new URL(url).protocol==="https:");
  const response=await fetch(url,{method:"POST",redirect:"error",signal:AbortSignal.timeout(30000),
    headers:{"content-type":"application/json"},body:JSON.stringify({jsonrpc:"2.0",id:1,method,params})});
  requireThat(response.ok);
  const body=await response.json();
  requireThat(body.id===1 && !body.error);
  return body.result;
}

const accountInfo=a=>{
  requireThat(a?.data?.[1]==="base64" && typeof a.data[0]==="string");
  return {...a,data:Buffer.from(a.data[0],"base64")};
};
function quoteEvidence(l,account,vault) {
  const {mint,tokenProgram,treasury,buyback}=L.quoteAccounts(l);
  const decimals=L.quoteMintDecimals(mint,account,l);
  requireThat(String(account.owner)===String(tokenProgram) && decimals===l.quoteDecimals && l.soft>=L.quoteSoftMinimum(l));
  const authorityAt=offset=>account.data.readUInt32LE(offset) ?
    String(new PublicKey(account.data.subarray(offset+4,offset+36))) : null;
  const policy=l.extendedQuote?quotePolicy(l,account):null;
  return {mint:String(mint),token_program:String(tokenProgram),decimals,vault:String(l.quoteVault),
    ...(policy ? {transfer_hook:policy.transferHook,hook_authority:policy.transferHookAuthority,
      transfer_fee:JSON.parse(JSON.stringify(policy.transferFee,(_,v)=>typeof v==="bigint"?String(v):v)),
      mint_sha256:sha(account.data),extensions:policy.extensions} : {}),
    vault_units:String(vault.data.readBigUInt64LE(64)),vault_frozen:l.quoteVaultFrozen,minimum_deposit_units:String(L.effectiveMinimum(l)),
    mint_authority:authorityAt(0),freeze_authority:authorityAt(46),
    treasury_ata:String(treasury),buyback_ata:String(buyback)};
}

// Discover the program and, on token-quote releases, the mint through the
// immutable vault. Re-read all identities together in one finalized bank.
export async function inspect(address,query=rpc) {
  requireThat(canonical(address));
  const opts={commitment:"finalized",encoding:"base64"};
  const [genesisHash,first]=await Promise.all([query("getGenesisHash",[]),query("getAccountInfo",[address,opts])]);
  requireThat(genesisHash===V2_GENESIS.mainnet && Number.isSafeInteger(first.context.slot));
  const program=first.value.owner, release=releaseFor(program), amm=V2_AMM.mainnet;
  const keys=[clock,address,program,String(L.programData(program))];
  if(release.venue===5) keys.push(String(L.DLMM_PROGRAM),String(L.DLMM_DATA));
  if(release.venue===4) keys.push(amm,String(L.programData(amm)));
  const extendedQuote=release.family==="extended-quote",customQuote=extendedQuote || release.family==="quote";
  let minContextSlot=first.context.slot;
  if(customQuote) {
    const hint=L.decodeLaunch(accountInfo(first.value).data,address);
    requireThat(hint?.quote===1 && hint.venue===release.venue);
    const vault=await query("getAccountInfo",[String(hint.quoteVault),{...opts,minContextSlot}]);
    requireThat(Number.isSafeInteger(vault.context.slot) && vault.context.slot>=minContextSlot);
    minContextSlot=vault.context.slot;
    const bound=L.bindQuote(hint,accountInfo(vault.value),program,{allowFrozenFinalized:true,extendedQuote});
    keys.push(String(bound.quoteVault),String(bound.quoteMint));
  }
  const {context,value}=await query("getMultipleAccounts",[keys,{...opts,minContextSlot}]);
  const slot=context.slot;
  requireThat(Number.isSafeInteger(slot) && slot>=minContextSlot && keys.length===value.length);
  const rows=value.map(accountInfo);
  const [ck,sale,executable,programData,venueExe,venueData]=rows;
  requireThat(ck.owner==="Sysvar1111111111111111111111111111111111111" && ck.data.length===40 &&
    Number(ck.data.readBigUInt64LE(0))===slot && Math.abs(Number(ck.data.readBigInt64LE(32))-Date.now()/1000)<100);
  requireThat(!sale.executable && sale.owner===program);
  let l=L.decodeLaunch(sale.data,address);
  const instant=customQuote || release.family==="instant", customSplit=instant || release.family==="split";
  requireThat(l && l.venue===release.venue && (customSplit || release.family==="dlmm" || !!l.walletCap===release.capped));
  if(customQuote) {
    l=L.bindQuote(l,rows.at(-2),program,{allowFrozenFinalized:true,extendedQuote});
    requireThat(String(l.quoteVault)===keys.at(-2) && String(l.quoteMint)===keys.at(-1));
  }
  const evidence=customSplit ? splitEvidence(l,sale.data,instant) : {};
  if(customQuote) evidence.quote=quoteEvidence(l,rows.at(-1),rows.at(-2));
  if(l.venue===4 && !customSplit) L.checkV2Sale(l,release.family==="creator");
  const p=executable.data,d=programData.data;
  requireThat(executable.executable && !programData.executable && executable.owner===String(L.LOADER_UPG) &&
    programData.owner===String(L.LOADER_UPG) && p.length===36 && p.readUInt32LE()===2 &&
    p.subarray(4).equals(L.programData(program).toBuffer()) && d.readUInt32LE()===3 && d[12]===0 &&
    d.readBigUInt64LE(4)>0n && d.readBigUInt64LE(4)<BigInt(slot));
  const bytes=d.subarray(45,45+release.size);
  requireThat(bytes.length===release.size && sha(bytes)===release.sha256 && !d.subarray(45+release.size).some(Boolean));
  let settlement=null;
  if (l.venue===5) {
    requireThat(venueExe.executable && !venueData.executable &&
      venueExe.owner===String(L.LOADER_UPG) && venueData.owner===String(L.LOADER_UPG) &&
      venueExe.data.readUInt32LE()===2 && venueExe.data.subarray(4).equals(L.DLMM_DATA.toBuffer()) &&
      venueData.data.readUInt32LE()===3 && !L.checkPoolTerms(5,l.terms));
    const hash=sha(venueData.data.subarray(45));
    settlement={program:String(L.DLMM_PROGRAM),frozen:venueData.data[12]===0,sha256:hash,
      pinned_build:venueData.data.readBigUInt64LE(4)===423977638n &&
        hash==="d296c6771cec945601027613ca637c1be6721044c5859009d41c453477844c1f"};
    requireThat(settlement.pinned_build);
  }
  if(l.venue===4){
    const pin=await verifyV2({cluster:"mainnet",slot,genesisHash,walletCaps:release.capped,
      configurableFees:customSplit || release.family==="creator",customSplit,instant,customQuote,extendedQuote,launch:{program,executable,programData},
      venue:{program:amm,executable:venueExe,programData:venueData}});
    if(customSplit) decodeLaunchV2(pin,address,sale,customQuote ? rows.at(-2) : undefined,{allowFrozenFinalized:true});
    settlement={program:amm,frozen:pin.venueFrozen,pinned_build:true};
  }
  return {release,bytes,observation:{address,mint:String(l.mint),program,slot,sale_sha256:sha(sale.data),
    frozen:true,build_sha256:release.sha256,settlement,...evidence}};
}

// Keep credentials and inherited Make overrides out of all build subprocesses.
// Use a private checkout so pre-existing .olean files cannot satisfy the replay.
function buildEnv(){
  const env={LEAN_NUM_THREADS:"4",CARGO_BUILD_JOBS:"1"};
  for (const name of ["PATH","HOME","LANG","XDG_RUNTIME_DIR","DBUS_SESSION_BUS_ADDRESS","ELAN_HOME","TMPDIR"])
    if(process.env[name]) env[name]=process.env[name];
  return env;
}
const git=(cwd,...args)=>execFileSync("git",["-C",cwd,...args],
  {encoding:"utf8",env:buildEnv(),stdio:["ignore","pipe","ignore"]}).trim();
// The historical v5 make target prints the axiom inventory. Check the
// transitive axiom set as a Lean command too, so an extra axiom fails replay.
export function auditV5(cwd,source) {
  const names=[...source.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]);
  requireThat(names.length===66);
  const code=[
    "import Lean.Util.CollectAxioms",
    "import LeanLaunch",
    "open Lean LeanLaunch LeanLaunch.Proofs FairPresale",
    "run_cmd do",
    "  let names : Array Name := #["+names.map(n=>"``"+n).join(", ")+"]",
    "  for n in names do",
    "    for ax in ← collectAxioms n do",
    "      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do",
    '        throwError "Unexpected axiom {ax} in {n}"',
    '  logInfo m!"Checked {names.size} v5 references with standard axioms only."',
    ""
  ].join("\n");
  const result=spawnSync("scripts/run.sh",["lake","--no-cache","env","lean","--stdin"],
    {cwd,env:buildEnv(),input:code,stdio:["pipe",2,2]});
  requireThat(result.status===0 && !result.signal && !result.error);
}
export function make(cwd,targets) {
  const result=spawnSync("make",["-j1",...targets],{cwd,env:buildEnv(),stdio:["ignore",2,2]});
  requireThat(result.status===0 && !result.signal && !result.error);
  if(targets.includes("proofs"))auditV5(cwd,readFileSync(join(cwd,"scripts/Axioms.lean"),"utf8"));
}

export function compareBuild(dir,release,bytes) {
  const entries=readFileSync(join(dir,release.manifest),"utf8").trim().split(/\r?\n/);
  requireThat(entries.some(line=>line.trim().split(/\s+/).join(" ")===release.sha256+" "+release.file));
  const local=readFileSync(join(dir,release.file));
  requireThat(local.length===release.size && sha(local)===release.sha256 && local.equals(bytes));
}

export async function replay(address,{checkOnly=false,program,mint,quoteMint}={},read=inspect,run=make) {
  const {release:r,bytes,observation:before}=await read(address);
  requireThat((!program || program===r.program) && (!mint || mint===before.mint) &&
    (!quoteMint || quoteMint===before.quote?.mint));
  const report={family:r.family,revision:r.revision,release_file:r.file,initial:before,
    rebuild:"not_run",source_proofs:r.proofs.length?"not_run":"not_applicable",
    scope:r.family==="extended-quote"
      ? "Release-specific source checks only. Quote fees, issuer controls and hook programs may change. Replaying does not verify hook behavior, future payouts or executable equivalence."
      : r.family==="quote"
      ? "Source checks for SPL mint, custody, fee owners and liquidity bounds. These do not freeze the issuer's authorities or prove executable equivalence or full settlement."
      : r.family==="instant"
      ? "Split.instantDates source timing and allocation checks under stated assumptions. This excludes the full announcement, executable equivalence and settlement."
      : r.family==="split"
      ? "Split.terms source checks and client allocation arithmetic under stated assumptions. This excludes the full announcement, executable equivalence and settlement."
      : "Release-specific source results under assumptions. Review the separate token, custody and settlement risks again before signing."};
  if(checkOnly) return report;
  const dir=mkdtempSync(join(tmpdir(),"lean-replay-"));
  try {
    git(root,"clone","--local","--no-checkout",root,dir);
    git(dir,"checkout","--detach",r.revision);
    requireThat(git(dir,"rev-parse","HEAD")===r.revision && !git(dir,"status","--porcelain"));
    if(r.family==="scheduled") symlinkSync(join(root,"web/node_modules"),join(dir,"web/node_modules"),"dir");
    run(dir,[r.build]);
    compareBuild(dir,r,bytes);
    report.rebuild="matched";
    if(r.proofs.length) {
      run(dir,r.proofs);
      report.source_proofs="completed";
      report.targets=r.proofs;
    }
    const after=await read(address);
    requireThat(after.observation.slot>=before.slot && after.release.program===r.program &&
      after.observation.mint===before.mint && after.bytes.equals(bytes) &&
      ["mint","vault","decimals","token_program"].every(k=>after.observation.quote?.[k]===before.quote?.[k]));
    return {...report,latest:after.observation,sale_account_changed:after.observation.sale_sha256!==before.sale_sha256};
  } finally { rmSync(dir,{recursive:true,force:true}); }
}

if(process.argv[1] && resolve(process.argv[1])===fileURLToPath(import.meta.url)) {
  try {
    const args=process.argv.slice(2);
    const checkOnly=args[0]==="--check-only";
    if(checkOnly) args.shift();
    requireThat([1,3,4].includes(args.length) && args.every(canonical));
    const [address,program,mint,quoteMint]=args;
    console.log(JSON.stringify(await replay(address,{checkOnly,program,mint,quoteMint}),null,2));
  } catch {
    console.error("Replay incomplete. Check the mainnet sale address, expected program and mint, finalized RPC, pinned source checkout and toolchain. Do not rely on an incomplete run.");
    process.exitCode=1;
  }
}
