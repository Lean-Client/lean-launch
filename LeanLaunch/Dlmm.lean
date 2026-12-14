import LeanLaunch.CreatorCap
import LeanLaunch.Scheduled

/-!
Meteora DLMM is a separate launch program. A customizable permissionless pair
is created from the escrow accounts, never from a caller-selected existing pool.
The launch PDA owns the position. Only the published recipient can withdraw
principal on unlocked launches. Locked launches expose fee collection only.
-/
open LeanSVM Kit LeanSVM.CPI LeanSVM.Math
namespace LeanLaunch.Dlmm

abbrev program : Keys.W := (0x26e884bc2fe1e904, 0xce0c64e2e9cc32c9, 0x92b073621c0c5915, 0xbcb020853bba0857)
abbrev programData : Keys.W := (0xcb224180488015f6,0xd16706b59b1428d5,0x548f3b49a7f4e3a8,0x58ca324f957527d9)
abbrev deployment : UInt64 := 423977638
abbrev venue : UInt8 := 5
abbrev net := Scheduled.network venue program
abbrev stepOffset : UInt64 := lCollect
abbrev feeOffset : UInt64 := lCollect + 2
abbrev activeOffset : UInt64 := lCollect + 4

-- A mainnet loader-v3 upgrade changes this canonical ProgramData slot.
-- Never forward the launch authority to a replacement deployment during
-- settlement. Claims and refunds do not call DLMM or need ProgramData.
@[noinline] def checkRelease (pd : AccountView) : SolanaM Unit := do
  requireKeyIs pd programData E.venue
  SolanaM.require (← keyIs pd.ownerPtr Keys.loaderUpg) E.venue
  SolanaM.require ((← AccountView.dataLen pd) == 2229821 &&
     (← AccountView.readDataU32 pd 0) == 3 &&
     (← AccountView.readDataU64 pd 4) == deployment) E.venue

-- Ten equal slices of each asset. The active bin receives both.
abbrev radius : UInt32 := 9
abbrev width : UInt32 := 19

@[inline] def validTerms (step fee : UInt64) : Bool :=
  (step == 25 || step == 50 || step == 100 || step == 200) &&
    fee >= 1 && fee <= 1000

-- A fee power of one encodes all four steps exactly, including a 10%
-- base fee at step 25. The largest base factor is 40,000.
@[inline] def baseFactor (step fee : UInt64) := fee * 1000 / step

@[inline] def xShare (j : UInt32) : UInt16 := if j >= radius then 1000 else 0
@[inline] def yShare (j : UInt32) : UInt16 := if j <= radius then 1000 else 0

/-- The common Announce bytes stay intact. Append step and base fee (u16 bps each)
after the optional fixed or proportional cap. Reject dust-sized pool allocations. -/
@[noinline] def start (a0 : AccountView) (n ix len : UInt64) (q : UInt8) (id : Ptr) : SolanaM Unit := do
  SolanaM.require (len == 308 || len == 316 || len == 318) Err.invalidInstructionData
  let base := accountsOf venue q + 1
  SolanaM.require (n == base || n == base + 2) Err.notEnoughAccountKeys
  let step ← loadU16 ix (len - 4)
  let fee ← loadU16 ix (len - 2)
  SolanaM.require (validTerms step.toUInt64 fee.toUInt64) E.badPool
  let a1 ← nextDistinct a0
  let a2 ← nextDistinct a1
  let a3 ← nextDistinct a2
  let a4 ← nextDistinct a3
  let a5 ← nextDistinct a4
  let a6 ← nextDistinct a5
  let c7 ← AccountView.nextCursor a6
  let a7 ← programSlot c7 a1 1
  let a8 ← if q == 1 then nextDistinct c7 else pure a0
  let a9 ← if q == 1 then nextDistinct a8 else pure a0
  if q == 1 then requireKeyIs a9 net.usdc E.wrongQuote
  let release ← nextDistinct (if q == 1 then a9 else c7)
  checkRelease release
  let (pp,pd) ← announceProto n base a0 release ix
  announce a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 pp pd a0 q net.notice net.window venue id ix
  let d := a0.dataPtr
  if len != 308 then Creator.setLimit d ix (len - 4) (if q == 1 then minUsdc else minSol)
  let minQuote ← mulDiv64 (← loadU64 d lSoft) (← loadU64 d lPoolBps) 10000
  SolanaM.require ((← loadU64 d lPool) >= 1000000 && minQuote >= 900000) E.badPool
  storeU16 d stepOffset step
  storeU16 d feeOffset fee

structure Pair where
  pool : AccountView
  x : AccountView
  y : AccountView
  oracle : AccountView
  event : AccountView
  position : AccountView
  lo : AccountView
  hi : AccountView
  rent : AccountView

-- initialize_customizable_permissionless_lb_pair2. No activation delay,
-- alpha vault, creator pause control, token badges or extended bitmap.
@[inline] def createPair (buf : Ptr) (a : FinAccs) (v : Pair) (active : UInt32) : SolanaM Unit := do
  let metas := buf + 40
  let infos := buf + 312
  let data := buf + 1264
  zeroWords data 0 11
  let step ← loadU16 a.launch.dataPtr stepOffset
  let fee ← loadU16 a.launch.dataPtr feeOffset
  storeU64 data 0 0x6bf113337e8149f3
  storeU32 data 8 active
  storeU16 data 12 step
  storeU16 data 14 (baseFactor step.toUInt64 fee.toUInt64).toUInt16
  storeU8 data 16 1
  storeU8 data 20 1
  put metas infos 0 v.pool 1 0
  put metas infos 1 a.venueProg 0 0
  put metas infos 2 a.mint 0 0
  put metas infos 3 a.quoteMint 0 0
  put metas infos 4 v.x 1 0
  put metas infos 5 v.y 1 0
  put metas infos 6 v.oracle 1 0
  put metas infos 7 a.vault 0 0
  put metas infos 8 a.auth 1 1
  put metas infos 9 a.venueProg 0 0
  put metas infos 10 a.venueProg 0 0
  put metas infos 11 a.tokProg 0 0
  put metas infos 12 a.spl 0 0
  put metas infos 13 a.sysProg 0 0
  put metas infos 14 a.quoteSrc 0 0
  put metas infos 15 v.event 0 0
  put metas infos 16 a.venueProg 0 0
  invokeAuth buf a.venueProg metas infos 17 data 83 (buf+1352) a.launch.keyPtr (← loadU8 a.launch.dataPtr lBump)

-- Bias the signed bin ID by 512 whole arrays before dividing, including
-- for IDs just below zero. Reject IDs requiring a bitmap extension.
@[inline] def biased (active : UInt32) : UInt64 := (active + 35840).toUInt64
@[inline] def lower (active : UInt32) := (biased active - 9) / 70
@[inline] def upper (active : UInt32) := (biased active + 9) / 70

@[inline] def initArray (buf : Ptr) (a : FinAccs) (pool arr : AccountView) (idx : UInt64) : SolanaM Unit := do
  let metas := buf + 40
  let infos := buf + 104
  let data := buf + 328
  storeU64 data 0 0xd34bd44eb9135623
  storeU64 data 8 (idx - 512)
  put metas infos 0 pool 0 0
  put metas infos 1 arr 1 0
  put metas infos 2 a.finalizer 1 1
  put metas infos 3 a.sysProg 0 0
  invokeAuth buf a.venueProg metas infos 4 data 16 (buf+344) a.launch.keyPtr (← loadU8 a.launch.dataPtr lBump)

@[inline] def initPosition (buf : Ptr) (a : FinAccs) (v : Pair) (active : UInt32) : SolanaM Unit := do
  let metas := buf + 40
  let infos := buf + 184
  let data := buf + 688
  storeU64 data 0 0x99e48d55927d522e
  storeU32 data 8 (active - radius)
  storeU32 data 12 width
  put metas infos 0 a.finalizer 1 1
  put metas infos 1 a.auth 0 1
  put metas infos 2 v.position 1 0
  put metas infos 3 v.pool 0 0
  put metas infos 4 a.auth 0 1
  put metas infos 5 a.sysProg 0 0
  put metas infos 6 v.rent 0 0
  put metas infos 7 v.event 0 0
  put metas infos 8 a.venueProg 0 0
  invokeAuth buf a.venueProg metas infos 9 data 16 (buf+704) a.launch.keyPtr (← loadU8 a.launch.dataPtr lBump)

@[noinline] def distribute (p : Ptr) (active i : UInt32) : SolanaM Unit := do
  if _hzero : i = 0 then return ()
  let j := i - 1
  let off := j.toUInt64 * 8
  storeU32 p off (active + j - radius)
  storeU16 p (off + 4) (xShare j)
  storeU16 p (off + 6) (yShare j)
  distribute p active j
termination_by i.toNat
decreasing_by
  have h1 : (1 : UInt32).toNat = 1 := rfl
  have hp : 0 < i.toNat := Nat.pos_of_ne_zero (fun hz => _hzero (UInt32.toNat_inj.mp (by rw [hz]; rfl)))
  change (i - 1).toNat < i.toNat
  rw [UInt32.toNat_sub_of_le, h1]
  · omega
  · exact UInt32.le_iff_toNat_le.mpr (by rw [h1]; omega)

@[inline] def add (buf : Ptr) (a : FinAccs) (v : Pair) (active : UInt32) (o : Offer) : SolanaM Unit := do
  let metas := buf + 40
  let infos := buf + 296
  let data := buf + 1192
  storeU64 data 0 0x7374db461c4ea2e4
  storeU64 data 8 o.tokens
  storeU64 data 16 o.quote
  storeU32 data 24 width
  distribute (data+28) active width
  storeU32 data 180 0
  put metas infos 0 v.position 1 0
  put metas infos 1 v.pool 1 0
  put metas infos 2 a.venueProg 0 0
  put metas infos 3 a.vault 1 0
  put metas infos 4 a.quoteSrc 1 0
  put metas infos 5 v.x 1 0
  put metas infos 6 v.y 1 0
  put metas infos 7 a.mint 0 0
  put metas infos 8 a.quoteMint 0 0
  put metas infos 9 a.auth 0 1
  put metas infos 10 a.tokProg 0 0
  put metas infos 11 a.spl 0 0
  put metas infos 12 v.event 0 0
  put metas infos 13 a.venueProg 0 0
  put metas infos 14 v.lo 1 0
  put metas infos 15 v.hi 1 0
  invokeAuth buf a.venueProg metas infos (if lower active == upper active then 15 else 16)
    data 184 (buf+1376) a.launch.keyPtr (← loadU8 a.launch.dataPtr lBump)


-- Compare a Q64.64 price to the exact reserve ratio without converting
-- either side to floating point. Subtract the integer part first.
@[inline] def highProduct (a b : UInt64) : UInt64 :=
  let mask : UInt64 := 0xFFFFFFFF
  let p0 := (a &&& mask) * (b &&& mask)
  let p1 := (a &&& mask) * (b >>> 32)
  let p2 := (a >>> 32) * (b &&& mask)
  let mid := (p0 >>> 32) + (p1 &&& mask) + (p2 &&& mask)
  (a >>> 32) * (b >>> 32) + (p1 >>> 32) + (p2 >>> 32) + (mid >>> 32)

@[inline] def atMost (whole fraction x y : UInt64) : Bool :=
  if x == 0 || whole > y / x then false else
  let rest := y - whole * x
  let high := highProduct fraction x
  high < rest || (high == rest && fraction * x == 0)

@[inline] def binFits (v : Pair) (active : UInt32) (delta : UInt64) (o : Offer) : SolanaM Bool := do
  let i := biased active + delta
  let arr := if i / 70 == lower active then v.lo else v.hi
  SolanaM.require ((← AccountView.readDataU64 arr 8) == i / 70 - 512) E.badPool
  requireKey v.pool (arr.dataPtr + 24) E.badPool
  let off := 72 + (i % 70) * 144
  let frac ← AccountView.readDataU64 arr off
  let whole ← AccountView.readDataU64 arr (off + 8)
  SolanaM.require (frac != 0 || whole != 0) E.badPool
  return atMost whole frac o.tokens o.quote

@[inline] def verify (a : FinAccs) (v : Pair) (active : UInt32) (o : Offer) : SolanaM Unit := do
  requireOwner v.pool a.venueProg.keyPtr E.badPool
  requireOwner v.position a.venueProg.keyPtr E.badPool
  requireOwner v.lo a.venueProg.keyPtr E.badPool
  requireOwner v.hi a.venueProg.keyPtr E.badPool
  requireKey v.pool (v.position.dataPtr + 8) E.badPool
  requireKey a.auth (v.position.dataPtr + 40) E.notLocked
  SolanaM.require ((← AccountView.readDataU32 v.position 7912) == active - radius &&
     (← AccountView.readDataU32 v.position 7916) == active + radius) E.notLocked
  let step ← loadU16 a.launch.dataPtr stepOffset
  let fee ← loadU16 a.launch.dataPtr feeOffset
  SolanaM.require ((← AccountView.readDataU8 v.pool 75) == 2 &&
    (← AccountView.readDataU32 v.pool 76) == active &&
    (← loadU16 v.pool.dataPtr 80) == step &&
    (← AccountView.readDataU8 v.pool 34) == 1 &&
    (← loadU16 v.pool.dataPtr 8).toUInt64 * step.toUInt64 == fee.toUInt64 * 1000 &&
    (← AccountView.readDataU8 v.pool 82) == 0 && (← AccountView.readDataU8 v.pool 87) == 0) E.badPool
  requireKey a.mint (v.pool.dataPtr + 88) E.badPool
  requireKey a.quoteMint (v.pool.dataPtr + 120) E.badPool
  requireKey v.x (v.pool.dataPtr + 152) E.badPool
  requireKey v.y (v.pool.dataPtr + 184) E.badPool
  checkCustody v.x v.pool
  checkCustody v.y v.pool
  let x ← AccountView.readDataU64 v.x 64
  let y ← AccountView.readDataU64 v.y 64
  SolanaM.require (x <= o.tokens && o.tokens - x < 10 && y <= o.quote && o.quote - y < 10) E.remainder
  SolanaM.require ((← binFits v active 0 o) && !(← binFits v active 1 o)) E.badPool

@[noinline] def openPool (launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
    venueProg pool x y oracle event position lo hi rent : AccountView)
    (tokens quote : UInt64) (active : UInt32) : SolanaM Unit := do
  let buf ← stackAlloc 1448
  let a : FinAccs := ⟨launch,finalizer,auth,vault,mint,tokProg,quoteSrc,quoteMint,spl,sysProg,treasury,buyback,venueProg⟩
  let v : Pair := ⟨pool,x,y,oracle,event,position,lo,hi,rent⟩
  let o : Offer := ⟨quote,tokens,0,0,0,0,0,0,0⟩
  createPair buf a v active
  initArray buf a pool lo (lower active)
  if lower active != upper active then initArray buf a pool hi (upper active)
  initPosition buf a v active
  add buf a v active o
  verify a v active o

@[noinline] def finalize (launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
    venueProg pool x y oracle event position lo hi rent pprog pdata pdest ptok pquote : AccountView)
    (id : Ptr) (active : UInt32) : SolanaM Unit := do
  let a : FinAccs := ⟨launch,finalizer,auth,vault,mint,tokProg,quoteSrc,quoteMint,spl,sysProg,treasury,buyback,venueProg⟩
  let p : ProtoAccs := ⟨pprog,pdata,pdest,ptok,pquote⟩
  requireSigner finalizer
  let k ← finalizeKeys net quoteMint treasury buyback venueProg pool pool
  let d := launch.dataPtr
  SolanaM.require ((← loadU8 d lVenue) == venue && biased active >= 9 && biased active < 71671) E.badPool
  let o ← finalizeBegin a p pool k id
  openPool launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
    venueProg pool x y oracle event position lo hi rent o.tokens o.quote active
  copyKey (d + lLpKey) position.keyPtr
  storeU32 d activeOffset active
  finalizeEnd a p o (← measureWsol a)

@[noinline] def settle (a0 : AccountView) (n ix len : UInt64) (id : Ptr) : SolanaM Unit := do
  SolanaM.require (len == 5) Err.invalidInstructionData
  Scheduled.onSchedule a0 id
  let active ← loadU32 ix 1
  let proto ← declared a0.dataPtr
  SolanaM.require (n == (if proto then 28 else 23)) Err.notEnoughAccountKeys
  let a1 ← nextDistinct a0
  let a2 ← nextDistinct a1
  let a3 ← nextDistinct a2
  let a4 ← nextDistinct a3
  let a5 ← nextDistinct a4
  let a6 ← nextDistinct a5
  let a7 ← nextDistinct a6
  let c8 ← AccountView.nextCursor a7
  let a8 ← programSlot c8 a5 5
  let a9 ← nextDistinct c8
  let a10 ← nextDistinct a9
  let a11 ← nextDistinct a10
  let a12 ← nextDistinct a11
  let a13 ← nextDistinct a12
  let a14 ← nextDistinct a13
  let a15 ← nextDistinct a14
  let a16 ← nextDistinct a15
  let a17 ← nextDistinct a16
  let a18 ← nextDistinct a17
  let a19 ← nextDistinct a18
  let c20 ← AccountView.nextCursor a19
  let a20 ← AccountView.resolveDup c20 19 a19
  SolanaM.require ((← pubkeyEq a19.keyPtr a20.keyPtr) == (lower active == upper active)) E.badPool
  let rent ← nextDistinct c20
  let release ← nextDistinct rent
  checkRelease release
  if proto then
    let (p0,p1,p2,p3,p4) ← protoWalk release a1 1
    finalize a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 rent p0 p1 p2 p3 p4 id active
  else
    finalize a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 rent a0 a0 a0 a0 a0 id active

-- 12 collects fees, 13 removes the full position. Both outputs are
-- the recorded beneficiary's token accounts. A lock has no removal path.
@[noinline] def operate (launch auth owner pool position rx ry outX outY x y tp spl memo event dlmm lo hi : AccountView)
    (id : Ptr) (remove : Bool) : SolanaM Unit := do
  let buf ← stackAlloc 1360
  let metas := buf + 40
  let infos := buf + 312
  let data := buf + 1264
  let d := launch.dataPtr
  checkLaunch launch id
  requireState d FINALIZED
  requireKeyIs dlmm program E.venue
  requireKeyIs memo (0x062129995a534a05,0x7c38da6071e8244d,0x81bb92bcddb5357c,0x8d44054140a81fe4) E.venue
  requireKey pool (d + lPoolKey) E.venue
  requireKey position (d + lLpKey) E.venue
  requireOwner position dlmm.keyPtr E.venue
  requireKey auth (position.dataPtr + 40) E.wrongDest
  requireKey owner (d + lLpDest) E.wrongDest
  requireSigner owner
  requireKey x (d + lMint) E.wrongDest
  requireKey y (pool.dataPtr + 120) E.wrongDest
  checkTokProg tp x
  SolanaM.require ((← tokenKind spl.keyPtr) == 1) Err.incorrectProgramId
  checkOwnedBy outX owner.keyPtr E.wrongDest
  checkOwnedBy outY owner.keyPtr E.wrongDest
  requireOwner outX tp.keyPtr E.wrongDest
  requireOwner outY spl.keyPtr E.wrongDest
  requireKey x outX.dataPtr E.wrongDest
  requireKey y outY.dataPtr E.wrongDest
  let active ← loadU32 d activeOffset
  let count := if lower active == upper active then 1 else 2
  let bump ← loadU8 d lBump
  storeU32 data 8 (active - radius)
  storeU32 data 12 (active + radius)
  if remove then
    SolanaM.require ((← lpLock d) == 1) E.notLocked
    storeU64 data 0 0xcd91913591c302cc
    storeU16 data 16 10000
    storeU32 data 18 0
    put metas infos 0 position 1 0
    put metas infos 1 pool 1 0
    put metas infos 2 dlmm 0 0
    put metas infos 3 outX 1 0
    put metas infos 4 outY 1 0
    put metas infos 5 rx 1 0
    put metas infos 6 ry 1 0
    put metas infos 7 x 0 0
    put metas infos 8 y 0 0
    put metas infos 9 auth 0 1
    put metas infos 10 tp 0 0
    put metas infos 11 spl 0 0
    put metas infos 12 memo 0 0
    put metas infos 13 event 0 0
    put metas infos 14 dlmm 0 0
    put metas infos 15 lo 1 0
    put metas infos 16 hi 1 0
    invokeAuth buf dlmm metas infos (15+count) data 22 (buf+1288) launch.keyPtr bump
  else
    storeU64 data 0 0xbb7f901cab65bf70
    storeU32 data 16 0
    put metas infos 0 pool 1 0
    put metas infos 1 position 1 0
    put metas infos 2 auth 0 1
    put metas infos 3 rx 1 0
    put metas infos 4 ry 1 0
    put metas infos 5 outX 1 0
    put metas infos 6 outY 1 0
    put metas infos 7 x 0 0
    put metas infos 8 y 0 0
    put metas infos 9 tp 0 0
    put metas infos 10 spl 0 0
    put metas infos 11 memo 0 0
    put metas infos 12 event 0 0
    put metas infos 13 dlmm 0 0
    put metas infos 14 lo 1 0
    put metas infos 15 hi 1 0
    invokeAuth buf dlmm metas infos (14+count) data 20 (buf+1288) launch.keyPtr bump

@[noinline] def manage (a0 : AccountView) (id : Ptr) (remove : Bool) : SolanaM Unit := do
  let a1 ← nextDistinct a0
  let a2 ← nextDistinct a1
  let a3 ← nextDistinct a2
  let a4 ← nextDistinct a3
  let a5 ← nextDistinct a4
  let a6 ← nextDistinct a5
  let a7 ← nextDistinct a6
  let a8 ← nextDistinct a7
  let a9 ← nextDistinct a8
  let a10 ← nextDistinct a9
  let a11 ← nextDistinct a10
  let c12 ← AccountView.nextCursor a11
  let a12 ← programSlot c12 a11 11
  let a13 ← nextDistinct c12
  let a14 ← nextDistinct a13
  let a15 ← nextDistinct a14
  let a16 ← nextDistinct a15
  let c17 ← AccountView.nextCursor a16
  let a17 ← AccountView.resolveDup c17 16 a16
  operate a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 id remove

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n,a0,ix,id) ← Input.parseIxOnly input
  SolanaM.require (ix.len > 0 && n > 0) Err.invalidInstructionData
  AccountView.requireNonDup a0
  let op ← loadU8 ix.ptr 0
  if op <= 1 then start a0 n ix.ptr ix.len op id
  else if op == 4 then settle a0 n ix.ptr ix.len id
  else if op == 2 || op == 3 then
    SolanaM.require (ix.len == 9 && n == accountsOf venue op) Err.invalidInstructionData
    checkLaunch a0 id
    let limited := (← Capped.readCap a0.dataPtr) != 0
    let amount ← loadU64 ix.ptr 1
    let a1 ← nextDistinct a0
    let a2 ← nextDistinct a1
    let a3 ← nextDistinct a2
    if op == 2 then
      if limited then Creator.limitedSol a0 a1 a2 a3 id amount
      else contributeSol a0 a1 a2 a3 id amount
    else
      let a4 ← nextDistinct a3
      let a5 ← nextDistinct a4
      let a6 ← nextDistinct a5
      requireKeyIs a5 net.usdc E.wrongQuote
      if limited then Creator.limitedUsdc a0 a1 a2 a3 a4 a5 a6 id amount
      else contributeUsdc a0 a1 a2 a3 a4 a5 a6 id amount
  else if op == 12 || op == 13 then
    SolanaM.require (ix.len == 1 && n == 18) Err.invalidInstructionData
    manage a0 id (op == 13)
  else run net noLockLp noLockLp input

end LeanLaunch.Dlmm
