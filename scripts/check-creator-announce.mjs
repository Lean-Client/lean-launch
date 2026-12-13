// Default mode builds four local unsigned packets. To inspect a deployment
// before freezing, invoke with --simulate-mainnet REGULAR_ID CAPPED_ID and
// supply the network endpoint privately in SOLANA_RPC_URL. No wallet files,
// signing calls or submission methods. All simulated token accounts are for
// fresh random mints. The USDC vault starts empty and receives no deposits.
import assert from 'node:assert/strict';
import { randomBytes, createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { createRequire } from 'node:module';
import * as L from '../web/launch.js';
import { V2_GENESIS, isV2FeeBuild } from '../web/ammV2.js';
import { encodeV2Fees, validateV2Fees } from '../web/ammV2Fees.js';
const { PublicKey, TransactionMessage, TransactionInstruction, VersionedTransaction } =
  createRequire(new URL('../web/package.json', import.meta.url))('@solana/web3.js');

const owner = new PublicKey('FPgQsNzM9kyPYP9bVM5513mDJNbqKGLkAtirSGC9h37F');
const usdc = new PublicKey(L.scheduledNet().usdc);
const commitment = 'finalized';
const fresh = () => {
  let bytes;
  do { bytes = randomBytes(32); } while (!PublicKey.isOnCurve(bytes));
  return new PublicKey(bytes);
};
const w = (pubkey,isSigner=false) => ({ pubkey, isSigner, isWritable:true });
const ro = (pubkey,isSigner=false) => ({ pubkey, isSigner, isWritable:false });
const ix = (programId,keys,bytes) => new TransactionInstruction({programId,keys,data:Buffer.from(bytes)});
const ata = (holder,mint) => ix(L.ATA,[w(owner,true),w(L.ata(holder,mint)),ro(holder),ro(mint),ro(L.SYSTEM),ro(L.TOKEN)],[1]);
const token = (keys,data) => ix(L.TOKEN,keys,data);
const presale = 2_000_000_000n, pool = 1_900_000_000n, supply = presale + pool;
const amount = Buffer.alloc(8);
amount.writeBigUInt64LE(supply);

// The pre-freeze program has no production SDK pin yet. Exercise the actual
// Announce instruction format with the shared encoder and verifier instead.
function packet(program, capped, quote, start, rents) {
  const mint = fresh(), launch = fresh(), lpDest = fresh();
  const launcherToken = L.ata(owner,mint);
  const [auth] = L.authority(launch,program);
  const vault = L.ata(auth,mint), quoteVault = quote ? L.ata(auth,usdc) : null;
  const soft = quote ? 5_000_000n : 500_000_000n, hard = 4n * soft;
  const fees = validateV2Fees({
    mode:2,compound:5000,cliff:3_000_000n,schedule:1,periods:4n,frequency:60n,reduction:500_000n,
    byTime:true,activationDelay:120n,virtualA:100_000n,virtualB:200_000n
  });
  const terms = { fill:1,lpLock:0,lpDest };
  const sale = {
    program, quote, launch, launcher:owner, launcherToken, mint, team:L.SYSTEM, vault, quoteVault, usdc,
    start, end:start+86_400n, soft, hard, table:[[1,presale],[2,pool]], poolBps:9500, terms
  };
  const announce = L.announce(sale);
  const full = {...terms,ammV2Fees:fees};
  L.checkV2Sale({...sale,terms:full,walletCapBps:capped ? 200 : 0},true);
  const data = Buffer.alloc(capped ? 314 : 304);
  data.set(announce.data);
  data.set(L.encodeTerms(full),196);
  if (capped) data.writeUInt16LE(200,312);
  announce.data = data;
  const instructions = [
    ...L.computeBudget(),
    L.createAccount({from:owner,account:mint,program:L.TOKEN,space:82,lamports:rents.mint}),
    token([w(mint)],[20,6,...owner.toBytes(),0]),
    ata(owner,mint),
    token([w(mint),w(launcherToken),ro(owner,true)],[7,...amount]),
    token([w(mint),ro(owner,true)],[6,0,0]),
    L.createAccount({from:owner,account:launch,program,space:L.LAUNCH_SIZE,lamports:rents.launch}),
    ata(auth,mint), ...(quote ? [ata(auth,usdc)] : []), announce
  ];
  // This invalid placeholder blockhash is only replaced inside simulation.
  const msg = new TransactionMessage({payerKey:owner,recentBlockhash:String(L.SYSTEM),instructions}).compileToV0Message();
  const wire = new VersionedTransaction(msg).serialize();
  assert(wire.length <= 1232);
  const tx = VersionedTransaction.deserialize(wire);
  assert.equal(tx.signatures.length,3);
  assert(tx.signatures.every(sig=>sig.every(byte=>byte===0)));
  const last = tx.message.compiledInstructions.at(-1);
  assert(tx.message.staticAccountKeys[last.programIdIndex].equals(program));
  assert.equal(last.data.length,capped ? 314 : 304);
  assert.equal(last.data[0],quote);
  assert.deepEqual(L.decodeTerms(last.data.slice(196,304),4).ammV2Fees,fees);
  if (capped) assert.equal(Buffer.from(last.data).readUInt16LE(312),200);
  return {wire, sale, fees, lpDest, auth, capped};
}

const body = a => {
  assert.equal(a?.data?.[1],'base64');
  return Buffer.from(a.data[0],'base64');
};
function verifyAccounts(test,accounts) {
  const {sale:s,fees,lpDest,auth,capped} = test;
  const [record,mint,vault,source,quote] = accounts;
  assert.equal(record.owner,String(s.program));
  const l = L.decodeLaunch(body(record),s.launch);
  assert.equal(l.venue,4);
  assert.equal(l.state,L.ANNOUNCED);
  assert.equal(l.quote,s.quote);
  assert.equal(l.soft,s.soft);
  assert.equal(l.hard,s.hard);
  assert.equal(l.start,s.start);
  assert.equal(l.end,s.end);
  assert.equal(l.tPresale,presale);
  assert.equal(l.tPool,pool);
  assert.equal(l.walletCapBps,capped ? 200 : 0);
  assert.equal(l.walletCap,capped ? L.openingCap(s.soft,200) : 0n);
  assert(l.launcher.equals(owner) && l.mint.equals(s.mint) && l.vault.equals(s.vault));
  assert(l.terms.lpDest.equals(lpDest));
  assert.equal(l.terms.fill,1);
  assert.equal(l.terms.lpLock,0);
  assert.deepEqual(encodeV2Fees(l.terms.ammV2Fees),encodeV2Fees(fees));
  assert.equal(mint.owner,String(L.TOKEN));
  const md = body(mint);
  assert.equal(md.readUInt32LE(0),0);
  assert.equal(md.readUInt32LE(46),0);
  assert.equal(md.readBigUInt64LE(36),supply);
  function balance(account,asset,holder,n) {
    assert.equal(account.owner,String(L.TOKEN));
    const b = body(account);
    assert(b.subarray(0,32).equals(asset.toBuffer()) && b.subarray(32,64).equals(holder.toBuffer()));
    assert.equal(b.readBigUInt64LE(64),n);
    assert.equal(b[108],1);
  }
  balance(vault,s.mint,auth,supply);
  balance(source,s.mint,owner,0n);
  if (s.quote) {
    assert(l.quoteVault.equals(s.quoteVault));
    balance(quote,usdc,auth,0n);
  }
}

const methods = new Set(['getGenesisHash','getMultipleAccounts','getMinimumBalanceForRentExemption','simulateTransaction']);
async function request(method,params=[]) {
  assert(methods.has(method) && process.argv[2]==='--simulate-mainnet');
  const url = new URL(process.env.SOLANA_RPC_URL);
  assert.equal(url.protocol,'https:');
  const reply = await fetch(url,{method:'POST',redirect:'error',signal:AbortSignal.timeout(45000),
    headers:{'content-type':'application/json'},body:JSON.stringify({jsonrpc:'2.0',id:1,method,params})});
  assert(reply.ok);
  const answer = await reply.json();
  assert(!answer.error && answer.result);
  return answer.result;
}

function checkBuild(program, capped, loaded) {
  const name = capped ? 'lean_launch_creator_capped.so' : 'lean_launch_creator.so';
  const elf = readFileSync(new URL('../build/'+name,import.meta.url));
  const build = createHash('sha256').update(elf).digest('hex');
  assert(isV2FeeBuild('mainnet',{build,size:elf.length,walletCaps:capped}));
  if (!loaded) return;
  const [exe,pd] = loaded;
  const header=body(exe), bytes=body(pd);
  assert(exe.executable && !pd.executable);
  assert.equal(exe.owner,String(L.LOADER_UPG));
  assert.equal(pd.owner,String(L.LOADER_UPG));
  assert.equal(header.length,36);
  assert.equal(header.readUInt32LE(0),2);
  assert(header.subarray(4).equals(L.programData(program).toBuffer()));
  assert.equal(bytes.readUInt32LE(0),3);
  assert(bytes[12]===0 || (bytes[12]===1 && bytes.subarray(13,45).equals(owner.toBuffer())));
  assert(bytes.subarray(45,45+elf.length).equals(elf));
  assert(bytes.subarray(45+elf.length).every(v=>v===0));
}

let stage = 'arguments';
async function main() {
  const [mode='--offline',...ids] = process.argv.slice(2);
  const online = mode==='--simulate-mainnet';
  assert(online || mode==='--offline');
  assert(ids.length===2 || (!online && !ids.length));
  const programs = ids.length ? ids.map(x=>new PublicKey(x)) : [fresh(),fresh()];
  assert(!programs[0].equals(programs[1]));
  let start = BigInt(Math.floor(Date.now()/1000))+172_800n;
  const rents = {mint:(128+82)*2575,launch:(128+L.LAUNCH_SIZE)*2575};
  let reads;
  if (online) {
    stage='network';
    assert.equal(await request('getGenesisHash'),V2_GENESIS.mainnet);
    stage='program accounts';
    reads = await request('getMultipleAccounts',[
      [...programs.flatMap(p=>[String(p),String(L.programData(p))]),'SysvarC1ock11111111111111111111111111111111'],
      {commitment,encoding:'base64'}
    ]);
    start = body(reads.value[4]).readBigInt64LE(32)+172_800n;
    stage='rent';
    for (const [label,size] of [['mint',82],['launch',L.LAUNCH_SIZE]]) {
      rents[label]=await request('getMinimumBalanceForRentExemption',[size,{commitment}]);
      assert(Number.isSafeInteger(rents[label]) && rents[label]>0);
    }
  }
  stage='build identity';
  programs.forEach((p,i)=>checkBuild(p,!!i,reads?.value.slice(2*i,2*i+2)));
  for (const [index,program] of programs.entries()) for (const quote of [0,1]) {
    const title=(index ? 'capped ' : 'regular ')+(quote ? 'USDC' : 'SOL');
    stage=title+' build';
    const test = packet(program,!!index,quote,start,rents);
    if (online) {
      stage=title+' simulation';
      const s=test.sale;
      const addresses=[s.launch,s.mint,s.vault,s.launcherToken,...(quote ? [s.quoteVault] : [])].map(String);
      const {value} = await request('simulateTransaction',[Buffer.from(test.wire).toString('base64'),
        {commitment,encoding:'base64',sigVerify:false,replaceRecentBlockhash:true,minContextSlot:reads.context.slot,
          accounts:{encoding:'base64',addresses}}]);
      if (Number.isSafeInteger(value.err?.InstructionError?.[0])) stage+=' instruction '+value.err.InstructionError[0];
      assert.equal(value.err,null);
      stage=title+' state';
      verifyAccounts(test,value.accounts);
    }
    console.log(title+' '+test.wire.length+' bytes '+(online ? 'simulated and verified' : 'unsigned packet verified'));
  }
}

main().catch(()=>{ console.error('Creator check failed at '+stage+'.'); process.exitCode=1; });
