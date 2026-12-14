import {test} from 'node:test';
import assert from 'node:assert/strict';
import {PublicKey} from '@solana/web3.js';
import * as L from '../launch.js';

const key = i => new PublicKey(new Uint8Array(32).fill(i));
const program=key(1), launch=key(2), mint=key(3), owner=key(4);
const terms={binStep:100,baseFeeBps:35,lpDest:owner,lpLock:0,fill:0};
const sale={venue:5,program,launch,launcher:owner,team:owner,launcherToken:key(5),mint,
  quote:0,start:1,end:2,soft:10000000000n,hard:20000000000n,terms,
  table:[[1,400000000000000n],[2,380000000000000n]]};
const raw={key:launch,venue:5,mint,terms,bump:L.authority(launch,program)[1],state:L.ANNOUNCED,
  quote:0,raised:sale.hard,hard:sale.hard,tPool:sale.table[1][1],vault:key(6)};

test('fixed point prices agree with all four steps in the pinned DLMM fixture',()=>{
  for(const [step,id,p] of [[25,-6733,922105223026n],[50,-1986,920706213540357n],
    [100,-996,915864941615953n],[200,-849,921242354513n]]) {
    assert.equal(L.dlmmPrice(step,id),p);
    assert.equal(L.dlmmBin(step,1000000n,1000000n),0);
    assert.equal(L.dlmmBin(step,1000001n,1000000n),-1);
    for(const [x,y] of [[1000000n,19000000000n],[380000000000000n,19000000n],[2n**64n-1n,900000n]]) {
      const i=L.dlmmBin(step,x,y);
      assert.ok(L.dlmmPrice(step,i)*x<=y<<64n);
      assert.ok(L.dlmmPrice(step,i+1)*x>y<<64n);
    }
  }
});
test('DLMM wire format and bounds are distinct from DAMM',()=>{
  assert.throws(()=>L.announce(sale));
  assert.throws(()=>L.announceDlmm({...sale,terms:{...terms,cliff:500000n}}));
  for (const [binStep,baseFeeBps] of [[12,33],[50,0],[25,1001],[100,0.1]]) {
    assert.throws(()=>L.announceDlmm({...sale,terms:{...terms,binStep,baseFeeBps}}));
  }
  for(const [cap,len] of [[{},308],[{walletCap:1000000000n},316],[{walletCapBps:200},318]]){
    const ix=L.announceDlmm({...sale,...cap});
    assert.equal(ix.data.length,len);
    assert.equal(ix.data.readUInt16LE(len-4),100);
    assert.equal(ix.data.readUInt16LE(len-2),35);
    assert.ok(ix.keys[8].pubkey.equals(L.DLMM_DATA));
    if(len===318) assert.equal(ix.data.readUInt16LE(312),200);
  }
});
test('DLMM position bound to launch authority, bin range and recorded beneficiary',()=>{
  const quoteMint=L.NATIVE_MINT;
  const venue=L.dlmmVenue({L:raw,program,quoteMint});
  assert.equal(venue.active,-996);
  const inst=L.finalize({program,net:L.NETS.mainnet,L:raw,finalizer:owner,quoteSource:key(8),venue});
  assert.equal(inst.data.readInt32LE(1),venue.active);
  assert.ok(inst.keys[12].pubkey.equals(L.DLMM_PROGRAM));
  assert.equal(inst.keys.filter(k=>k.isSigner).length,1);
  const a={program,owner,quoteMint,L:{...raw,state:L.FINALIZED,terms:{...terms,activeId:venue.active},pool:venue.pool,lpKey:venue.position}};
  assert.equal(L.dlmmManage(a).data[0],12);
  assert.throws(()=>L.dlmmManage({...a,owner:key(9)}));
  assert.throws(()=>L.dlmmManage({...a,remove:true}));
  a.L.terms.lpLock=1;
  assert.equal(L.dlmmManage({...a,remove:true}).data[0],13);
  a.L.lpKey=key(7);
  assert.throws(()=>L.dlmmManage(a));
});
