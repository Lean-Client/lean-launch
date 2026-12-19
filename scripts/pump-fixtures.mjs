// Explicit, read-only fetch of public mainnet bytes used by tests/src/pump.rs.
// Do not echo the RPC URL, response, or thrown exceptions.
import {createHash} from "node:crypto";
import {mkdir,writeFile} from "node:fs/promises";
import {join} from "node:path";
import {PUMP_ID,PUMP_DATA,PUMP_SLOT,GLOBAL,CONFIG,parsePumpAccounts} from "../web/pump.js";

const mayhem="MAyhSmzXzV1pTf7LsNkrNwkWKTo4ougAJ1PPg47MD4e";
const mayhemData="4TXghKDfUy26yBMjicyfSfAp995GbLtNvW1d1uPSknub";
const params="13ec7XdrjF3h3YcqBTFDSReRcUFwbCnJaAQspM4j6DDJ";
const loader="BPFLoaderUpgradeab1e11111111111111111111111";
const sha=b=>createHash("sha256").update(b).digest("hex");
const check=ok=>{if(!ok)throw Error();};
async function rpc(method,params) {
  const url=new URL(process.env.SOLANA_RPC_URL);
  check(url.protocol==="https:");
  const res=await fetch(url,{method:"POST",redirect:"error",signal:AbortSignal.timeout(60000),
    headers:{"content-type":"application/json"},body:JSON.stringify({id:1,jsonrpc:"2.0",method,params})});
  check(res.ok);
  const reply=await res.json();
  check(reply.id===1 && !reply.error);
  return reply.result;
}
async function main() {
  const dir=process.env.PUMP_FIXTURES;
  if(!dir || !process.env.SOLANA_RPC_URL){
    console.error("Set PUMP_FIXTURES to a new directory and SOLANA_RPC_URL to a mainnet endpoint.");
    process.exitCode=1;
    return;
  }
  check(await rpc("getGenesisHash",[])==="5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d");
  const bank=await rpc("getMultipleAccounts",[[PUMP_DATA,mayhemData,GLOBAL,CONFIG,params],
    {encoding:"base64",commitment:"finalized"}]);
  const [pd,md,g,f,m]=bank.value.map(a=>{
    check(a && !a.executable && a.data[1]==="base64");
    return {owner:a.owner,data:Buffer.from(a.data[0],"base64")};
  });
  for(const a of [pd,md])check(a.owner===loader && a.data.readUInt32LE(0)===3);
  const pump=pd.data.subarray(45), aux=md.data.subarray(45);
  check(pd.data.readBigUInt64LE(4)===PUMP_SLOT && g.owner===PUMP_ID && m.owner===mayhem);
  check(sha(pump)==="ab497fa0c0194a80337ac4fe532753e5a363ff451d5278077782e07f9cb25bfe");
  check(sha(aux)==="a87fa9f866272514e6acb852b668c4a08aeb173d56c883039991d114d1199bdb");
  check(parsePumpAccounts(g,f).maxGross===91492610144n);
  await mkdir(dir,{mode:0o700});
  for(const [name,data] of Object.entries({"pump.so":pump,"pump_programdata.bin":pd.data,
    "mayhem.so":aux,"global.bin":g.data,"fee_config.bin":f.data,"global_params.bin":m.data}))
    await writeFile(join(dir,name),data,{flag:"wx",mode:0o600});
  console.log("Finalized snapshot saved at slot",bank.context.slot);
}
main().catch(()=>{
  console.error("Snapshot unavailable. Check RPC access, output directory and the pinned Pump release and terms.");
  process.exitCode=1;
});
