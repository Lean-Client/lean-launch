import { test } from 'node:test';
import assert from 'node:assert/strict';
import { PublicKey } from '@solana/web3.js';
import { hookKeys, resolveHook, appendHook } from '../creatorHook.js';
import { inspectCreatorMint, netAmount } from '../creatorToken.js';

const k=i=>new PublicKey(Buffer.alloc(32,i));
function setup(){
  const hook=k(11), mint=k(7), data=Buffer.alloc(51);
  const [program,list]=hookKeys(hook,mint);
  data.set([105,37,101,197,75,251,102,26]);
  data.writeUInt32LE(39,8);
  data.writeUInt32LE(1,12);
  data[16]=1;
  // literal, account index (mint), slice of the execute data (u64 amount)
  data.set([1,1,99,3,1,2,8,8],17);
  data[50]=1;
  const read=p=>p.equals(program)?{executable:true}:p.equals(list)?{owner:program,data}:null;
  const transfer={hook,mint,authority:k(3),source:k(1),destination:k(2),read,amount:123n};
  return {data,transfer,program,list};
}
test('hook extras use the mint, the specific transfer amount and their own program',()=>{
  const {transfer,program,list}=setup();
  const rows=resolveHook(transfer);
  const expected=PublicKey.findProgramAddressSync([Buffer.from([99]),k(7).toBuffer(),Buffer.from([123,0,0,0,0,0,0,0])],program)[0];
  assert.deepEqual(rows.map(x=>String(x.pubkey)),[expected,program,list].map(String));
  assert.deepEqual(rows.map(x=>x.isWritable),[true,false,false]);
  assert(rows.every(x=>!x.isSigner));
  assert(!expected.equals(resolveHook({...transfer,amount:124n})[0].pubkey));
  assert.throws(()=>appendHook({programId:k(20),keys:[{pubkey:expected}]},rows));
  const ix=appendHook({programId:k(20),keys:[]},rows,rows);
  assert.equal(ix.keys.length,6);
});
test('hook cannot substitute a signer, a malformed list, a base account or a missing program',()=>{
  const {data,transfer}=setup();
  for(const [i,byte] of [[0,2],[49,1],[50,3],[12,7],[8,4],[16,2],[16,180],[20,4]]){
    const old=data[i];
    data[i]=byte;
    assert.throws(()=>resolveHook(transfer));
    data[i]=old;
  }
  data[16]=0; data.set(k(3).toBuffer(),17);
  assert.throws(()=>resolveHook(transfer));
  assert.throws(()=>resolveHook({...transfer,read:()=>null}));
});
test('gross to net uses ceiling rounding, the active epoch, and the maximum transfer tax',()=>{
  const bytes=Buffer.alloc(166+112+36+68);
  bytes[45]=1; bytes[165]=1;
  bytes.set([1,0,108,0],166);
  bytes.set(k(2).toBuffer(),170);
  bytes.set(k(3).toBuffer(),202);
  bytes.writeBigUInt64LE(30n,250); bytes.writeUInt16LE(200,258);
  bytes.writeBigUInt64LE(100n,260); bytes.writeBigUInt64LE(5n,268); bytes.writeUInt16LE(400,276);
  bytes.set([12,0,32,0],278);bytes.set(k(4).toBuffer(),282);
  bytes.set([14,0,64,0],314);bytes.set(k(5).toBuffer(),318);bytes.set(k(6).toBuffer(),350);
  const m=inspectCreatorMint(bytes);
  assert.deepEqual([m.transferFee.authority,m.transferFee.withdrawAuthority,m.permanentDelegate,
    m.transferHookAuthority,m.transferHook],[2,3,4,5,6].map(i=>String(k(i))));
  assert.equal(netAmount(101n,m.transferFee,99n),98n);
  assert.equal(netAmount(101n,m.transferFee,100n),96n);
  assert.equal(netAmount(10000n,m.transferFee,101n),9995n);
  assert.throws(()=>netAmount(100n,m.transferFee));
  assert.throws(()=>inspectCreatorMint(bytes.subarray(0,380)));
});
