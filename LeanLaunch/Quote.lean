import LeanLaunch.Quote2022

/-!
# Token-denominated Fair Launches

One new program per venue. Announce accepts legacy SPL mints with exact
transfers. The Lean AMM v2 program additionally handles plain and
metadata-only Token-2022 quote mints. SOL launches use the existing programs. The token instruction
tags, account slots and 744-byte launch record match the instant family.

The immutable quote vault address at lQVault commits to the mint. SPL Token
cannot change an initialized token account's mint. Only the launch PDA can
close this vault and there is no such instruction. Every payment checks the
recorded vault, its mint, authority, custody and the recorded decimal count.
The mint issuer may still mint or freeze if it retained those powers.
-/

open LeanSVM Kit LeanSVM.CPI LeanSVM.Math
namespace LeanLaunch.Quote

/-- The initialized 82-byte legacy SPL Mint layout. Mint and freeze authorities
are optional. An account with extensions, a token account and a multisig cannot
pass as a legacy mint. -/
@[noinline] def mint (m : AccountView) : SolanaM Unit := do
  SolanaM.require ((← tokenKind m.ownerPtr) == 1 && (← AccountView.dataLen m) == 82) E.wrongQuote
  SolanaM.require ((← AccountView.readDataU8 m 45) == 1 &&
    (← AccountView.readDataU32 m 0) <= 1 && (← AccountView.readDataU32 m 46) <= 1 &&
    !(← keyIs m.keyPtr Keys.nativeMint)) E.wrongQuote

/-- Exact non-native legacy SPL account of the specified mint. -/
@[noinline] def token (a m : AccountView) : SolanaM Unit := do
  requireOwner a m.ownerPtr E.wrongQuote
  SolanaM.require ((← AccountView.dataLen a) == 165) E.wrongQuote
  requireKey m a.dataPtr E.wrongQuote
  SolanaM.require ((← AccountView.readDataU8 a 108) == 1 &&
    (← AccountView.readDataU32 a 109) == 0) E.wrongQuote

/-- The vault and fee destinations may have neither a delegate nor a
separate close authority. -/
@[noinline] def exclusive (a : AccountView) : SolanaM Unit := do
  SolanaM.require ((← AccountView.readDataU32 a 72) == 0 &&
    (← AccountView.readDataU32 a 129) == 0) E.badVault

/-- Check the same binding even on Contribute, which has no explicit PDA
account. Announce also proves that these seeds sign for the actual authority.
The 36 seed bytes are the concatenation of "auth" and the launch public key. -/
@[noinline] def bound (launch vault m : AccountView) (id : Ptr) : SolanaM Unit := do
  checkLaunch launch id
  let d := launch.dataPtr
  requireQuote d 1
  requireKey vault (d + lQVault) E.badVault
  mint m
  token vault m
  exclusive vault
  SolanaM.require (!(← pubkeyEq m.keyPtr (d + lMint)) &&
    (← AccountView.readDataU8 m 44) == (← loadU8 d lQDec)) E.wrongQuote
  let b ← stackAlloc 72
  storeU32 b 4 tagAuth
  copyKey (b+8) launch.keyPtr
  derive (b+4) 36 (d+lBump) id (b+40)
  SolanaM.require (← pubkeyEq (vault.dataPtr+32) (b+40)) E.badVault

/-- Only the two fixed fee recipients can spend their fee accounts. Retain
the published USDC account addresses. For other mints use the same owners. -/
@[noinline] def recipients (treasury buyback m : AccountView) : SolanaM Unit := do
  token treasury m
  token buyback m
  exclusive treasury
  exclusive buyback
  SolanaM.require ((← keyIs (treasury.dataPtr+32) Keys.treasuryMain) &&
    (← keyIs (buyback.dataPtr+32) Keys.buybackMain)) E.venue
  if ← keyIs m.keyPtr Keys.usdcMain then
    requireKeyIs treasury Scheduled.treasuryATA E.venue
    requireKeyIs buyback Scheduled.buybackATA E.venue

@[inline] def minimum (usdc : Bool) : UInt64 := if usdc then minUsdc else 1

/-- Reserve at least 100 raw quote units at the soft cap, or the higher
DLMM floor. The estimate rounds down even without a protocol, where the
actual pool amount is rounded up. No quote arithmetic depends on 10^decimals. -/
@[noinline] def liquidity (d : Ptr) (venue : UInt8) (usdc : Bool) : SolanaM Unit := do
  let soft ← loadU64 d lSoft
  let bps ← loadU64 d lPoolBps
  let q ← mulDiv64 soft bps 10000
  SolanaM.require (q >= (if venue == 5 then 900000 else 100)) E.badPool
  if venue == 5 then SolanaM.require ((← loadU64 d lPool) >= 1000000) E.badPool
  if venue == 4 && usdc then SolanaM.require (soft >= minUsdc) E.badParams

/-- Announce uses the instant terms and token custody routines. Fee and
contribution minima are in raw units of the verified quote mint. -/
@[inline] def start (net : Net) (native dlmm : Bool) (a0 : AccountView)
    (n ix len : UInt64) (id : Ptr) : SolanaM Unit := do
  let size := if dlmm then len - 4 else len
  SolanaM.require (size == 304 || size == 312 || ((native || dlmm) && size == 314)) Err.invalidInstructionData
  let base := accountsOf net.venue 1 + (if dlmm then 1 else 0)
  let none ← keyIs (ix + 100) (0, 0, 0, 0)
  let core := if none then base else base + 2
  SolanaM.require (n >= core && n - core <= (if native then Creator.maxExtras else 0)) Err.notEnoughAccountKeys
  let a1 ← nextDistinct a0
  let a2 ← nextDistinct a1
  let a3 ← nextDistinct a2
  let a4 ← nextDistinct a3
  let a5 ← nextDistinct a4
  let a6 ← nextDistinct a5
  let c7 ← AccountView.nextCursor a6
  let a7 ← programSlot c7 a1 1
  let a8 ← nextDistinct c7
  let a9 ← nextDistinct a8
  let t22 ← if native then do pure ((← tokenKind a9.ownerPtr) == 2) else pure false
  if !t22 then
    mint a9
    token a8 a9
  SolanaM.require (!(← pubkeyEq a4.keyPtr a9.keyPtr)) E.wrongQuote
  let cfg ← if net.venue == 2 || dlmm then nextDistinct a9 else pure a9
  if net.venue == 2 then SolanaM.require (← keyIs cfg.ownerPtr net.venueProg) E.badPool
  if dlmm then Dlmm.checkRelease cfg
  let (pp, pd) ← announceProto core base a0 cfg ix
  if native then
    if t22 then
      Quote2022.nativeInstant a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 pp pd net.notice net.window id ix (← Creator.skipN a0 core) (n - core)
    else
      Split.nativeInstant a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 pp pd 1 net.notice net.window id ix (← Creator.skipN a0 core) (n - core)
  else
    Split.standardInstant a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 pp pd cfg 1 net.notice net.window net.venue id ix
  let d := a0.dataPtr
  if native && t22 then Quote2022.bound a0 a8 a9 id else bound a0 a8 a9 id
  requireBalance a8 0
  let usdc ← keyIs a9.keyPtr Keys.usdcMain
  liquidity d net.venue usdc
  if size != 304 then Creator.setLimit d ix size (minimum usdc)
  if dlmm then
    let step ← loadU16 ix (len - 4)
    let fee ← loadU16 ix (len - 2)
    SolanaM.require (Dlmm.validTerms step.toUInt64 fee.toUInt64) E.badPool
    storeU16 d Dlmm.stepOffset step
    storeU16 d Dlmm.feeOffset fee

@[noinline] def contribute (launch receipt contributor src vault m spl : AccountView) (id amount : UInt64) :
    SolanaM Unit := do
  bound launch vault m id
  checkSpl spl
  token src m
  checkOwnedBy src contributor.keyPtr E.wrongDest
  let d := launch.dataPtr
  notVault src d
  notVault contributor d
  notVault m d
  notVault spl d
  let floor := minimum (← keyIs m.keyPtr Keys.usdcMain)
  let taken ← if (← Capped.readCap d) != 0 then
      Creator.recordLimited launch receipt contributor id 1 amount floor
    else do
      let taken ← contributeChecks launch id 1 amount floor
      record launch receipt contributor id taken
      pure taken
  take spl src m vault contributor taken (← loadU8 d lQDec)
  bound launch vault m id

/- Finalize checks all venue and fee addresses in the shared account walker.
   The native and DLMM bodies use the existing opening, custody and settlement
   helpers with feeKind fixed to 1. -/
open Creator in
@[noinline] def nativePool (launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
    venueProg pool ammAuth vaultA vaultB position nft receipt lpDest lpOut pd clock quoteProgram pprog pdata pdest ptok pquote : AccountView)
    (progId ix extra nPool nProto : Ptr) : SolanaM Unit := do
  let a : FinAccs := ⟨launch,finalizer,auth,vault,mint,tokProg,quoteSrc,quoteMint,spl,sysProg,treasury,buyback,venueProg⟩
  let v : AmmV2.Pool := ⟨pool,ammAuth,vaultA,vaultB,position,nft,receipt⟩
  let l : LpAccs := ⟨lpDest,lpOut⟩
  let p : ProtoAccs := ⟨pprog,pdata,pdest,ptok,pquote⟩
  requireSigner finalizer
  AmmV2.checkDeployment venueProg pd clock false
  checkLaunch launch progId
  SolanaM.require ((← AccountView.readDataU8 launch lVenue) == AmmV2.venue && (← lpLock launch.dataPtr) <= 1) E.badLaunch
  requireSigner pool
  requireSigner position
  checkOut a l nft
  checkCustody lpOut lpDest
  requireOwner receipt spl.keyPtr E.notLocked
  checkOwnedBy receipt auth.keyPtr E.notLocked
  requireKey nft receipt.dataPtr E.notLocked
  checkCustody receipt auth
  SolanaM.require ((← AccountView.readDataU64 receipt 64) == 0 && (← AccountView.readDataU64 lpOut 64) == 0) E.notLocked
  let o ← finalizeBegin a p pool 1 progId
  let gross0 ← if (← declared launch.dataPtr) then gross p.tok else pure 0
  SolanaM.require ((← gross v.vaultA) == 0) E.badVault
  Quote2022.openPool quoteProgram a v o (← loadU8 ix 1) extra nPool
  let liq ← AccountView.readDataU64 pool 208
  let locked := (← lpLock launch.dataPtr) == 0
  if locked then AmmV2.lockAll a v liq
  let bump ← loadU8 launch.dataPtr lBump
  paySigned spl receipt nft lpOut auth 1 0 launch.keyPtr bump
  SolanaM.require ((← AccountView.readDataU64 receipt 64) == 0) E.notLocked
  -- Resolve hook account duplicates before closing the receipt changes its size.
  if (← declared launch.dataPtr) then
    payToken tokProg vault mint ptok auth launch (← loadU64 launch.dataPtr lProtoTok) (← skipN extra nPool) nProto
  closeSigned spl receipt finalizer auth launch.keyPtr bump
  -- Token claims still need the quote vault. Venue 4 never uses a CPMM config.
  copyKey (launch.dataPtr + lConfig) position.keyPtr
  copyKey (launch.dataPtr + lLpKey) nft.keyPtr
  SolanaM.require ((← measureWsol a) == 0) E.remainder
  finish { a with spl := quoteProgram } p o gross0
  confirmPool a v o liq locked
  if (← tokenKind quoteProgram.keyPtr) == 2 then
    Quote2022.token vaultB quoteMint
  else token vaultB quoteMint
  SolanaM.require ((← AccountView.readDataU32 nft 0) == 0 && (← AccountView.readDataU64 nft 36) == 1 &&
    (← AccountView.readDataU32 nft 46) == 0 && (← AccountView.lamports receipt) == 0 &&
    (← AccountView.readDataU64 lpOut 64) == 1) E.notLocked
  checkOut a l nft
  checkCustody lpOut lpDest

open Dlmm in
@[noinline] def dlmmPool (launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
    venueProg pool x y oracle event position lo hi rent pprog pdata pdest ptok pquote : AccountView)
    (id : Ptr) (active : UInt32) : SolanaM Unit := do
  let a : FinAccs := ⟨launch,finalizer,auth,vault,mint,tokProg,quoteSrc,quoteMint,spl,sysProg,treasury,buyback,venueProg⟩
  let p : ProtoAccs := ⟨pprog,pdata,pdest,ptok,pquote⟩
  requireSigner finalizer
  let d := launch.dataPtr
  SolanaM.require ((← loadU8 d lVenue) == venue && biased active >= 9 && biased active < 71671) E.badPool
  let o ← finalizeBegin a p pool 1 id
  openPool launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
    venueProg pool x y oracle event position lo hi rent o.tokens o.quote active
  copyKey (d + lLpKey) position.keyPtr
  storeU32 d activeOffset active
  finalizeEnd a p o (← measureWsol a)

/-- The launch owner selects the venue, never the caller. Check the two
fee account owners and the mint both before and after external calls. -/
@[inline] def settleVenue (net : Net) (a0 : AccountView) (n ix len id : UInt64) : SolanaM Unit := do
  Scheduled.onSchedule a0 id
  let proto ← declared a0.dataPtr
  let base := (if net.venue == 5 then 23 else accountsOf net.venue 4) + (if proto then 5 else 0)
  SolanaM.require (n >= base && n - base <= (if net.venue == 4 then 2 * Creator.maxExtras + 1 else 0)) Err.notEnoughAccountKeys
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
  requireKeyIs a12 net.venueProg E.venue
  let t22 ← if net.venue == 4 then do pure ((← tokenKind a7.ownerPtr) == 2) else pure false
  if net.venue == 4 && t22 then
    Quote2022.bound a0 a6 a7 id
    Quote2022.recipients a10 a11 a7
  else
    bound a0 a6 a7 id
    recipients a10 a11 a7
  let a13 ← nextDistinct a12
  let a14 ← nextDistinct a13
  let a15 ← nextDistinct a14
  let a16 ← nextDistinct a15
  let a17 ← nextDistinct a16
  let a18 ← nextDistinct a17
  let a19 ← nextDistinct a18
  let c20 ← AccountView.nextCursor a19
  if net.venue == 5 then
    SolanaM.require (len == 5) Err.invalidInstructionData
    let active ← loadU32 ix 1
    let a20 ← AccountView.resolveDup c20 19 a19
    SolanaM.require ((← pubkeyEq a19.keyPtr a20.keyPtr) == (Dlmm.lower active == Dlmm.upper active)) E.badPool
    let rent ← nextDistinct c20
    let release ← nextDistinct rent
    Dlmm.checkRelease release
    if proto then
      let (p0,p1,p2,p3,p4) ← protoWalk release a1 1
      dlmmPool a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 rent p0 p1 p2 p3 p4 id active
    else
      dlmmPool a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 rent a0 a0 a0 a0 a0 id active
  else if net.venue == 4 then
    SolanaM.require (len == 2 || len == 3) Err.invalidInstructionData
    let base := if t22 then base + 1 else base
    let nPool ← if len == 3 then loadU8 ix 2 else pure 0
    let poolCount := nPool.toUInt64
    SolanaM.require (poolCount <= Creator.maxExtras && n >= base + poolCount &&
      n - base - poolCount <= (if proto then Creator.maxExtras else 0) &&
      ((n == base) == (len == 2))) Err.notEnoughAccountKeys
    let extra ← Creator.skipN a0 base
    let a20 ← lpDestSlot c20 a1
    let a21 ← nextDistinct c20
    let a22 ← nextDistinct a21
    let a23 ← nextDistinct a22
    -- The additional Token-2022 program slot can repeat the sold token's
    -- program at 5. Walk from the cursor even when its entry is a duplicate.
    let tail ← if t22 then AccountView.nextCursor a23 else pure a23
    let quoteProgram ← if t22 then programSlot tail a5 5 else pure a8
    if t22 then Quote2022.program a7 quoteProgram
    if proto then
      let (p0,p1,p2,p3,p4) ← protoWalk tail a20 20
      nativePool a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 quoteProgram p0 p1 p2 p3 p4 id ix extra poolCount (n - base - poolCount)
    else
      nativePool a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 quoteProgram a0 a0 a0 a0 a0 id ix extra poolCount (n - base - poolCount)
  else if net.venue == 3 then
    SolanaM.require (len == 34) Err.invalidInstructionData
    let a20 ← programSlot c20 a5 5
    let a21 ← nextDistinct c20
    let c22 ← AccountView.nextCursor a21
    let a22 ← lpDestSlot c22 a1
    let a23 ← nextDistinct c22
    let a24 ← nextDistinct a23
    if proto then
      let (p0, p1, p2, p3, p4) ← protoWalk a24 a22 22
      finalizeDamm a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24
        p0 p1 p2 p3 p4 1 id ix
    else
      finalizeDamm a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24
        a0 a0 a0 a0 a0 1 id ix
  else
    SolanaM.require (len == 2) Err.invalidInstructionData
    let a20 ← nextDistinct a19
    let a21 ← nextDistinct a20
    let a22 ← nextDistinct a21
    let a23 ← nextDistinct a22
    requireKeyIs a14 net.cpmmAuth E.venue
    requireKeyIs a20 net.cpmmFee E.venue
    if proto then
      let p0 ← nextDistinct a23
      let p1 ← nextDistinct p0
      let p2 ← nextDistinct p1
      let p3 ← nextDistinct p2
      let p4 ← nextDistinct p3
      finalizeCpmm a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 p0 p1 p2 p3
        p4 1 id ix
    else
      finalizeCpmm a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a0 a0 a0 a0 a0
        1 id ix
  if net.venue == 4 && t22 then
    Quote2022.bound a0 a6 a7 id
    Quote2022.recipients a10 a11 a7
  else
    bound a0 a6 a7 id
    recipients a10 a11 a7

@[noinline] def finCreator (a0 : AccountView) (n ix len id : UInt64) :=
  settleVenue (Scheduled.network AmmV2.venue AmmV2.program) a0 n ix len id
@[noinline] def finCpmm (a0 : AccountView) (n ix len id : UInt64) :=
  settleVenue (Scheduled.network 2 Keys.cpmmMain) a0 n ix len id
@[noinline] def finDamm (a0 : AccountView) (n ix len id : UInt64) :=
  settleVenue (Scheduled.network 3 Keys.damm) a0 n ix len id
@[noinline] def finDlmm (a0 : AccountView) (n ix len id : UInt64) :=
  settleVenue Dlmm.net a0 n ix len id

/-- Only the quote share computed by claimChecks decides whether the
quote leg is necessary. Excess can round to zero for an individual receipt
even when the sale as a whole was oversubscribed. -/
@[noinline] def claimRoute (launch receipt owner dest vault sold tokProg : AccountView) (id : Ptr) :
    SolanaM (UInt64 × Bool) := do
  let (amount, back) ← claimChecks launch receipt owner dest vault sold tokProg id 1
  return (amount, back == 0)

/-- A sold-token hook cannot reintroduce the quote vault, mint or destination
as an extra account on a claim which has no quote leg. -/
def soldExtras (cur launch dest vault mint : AccountView) (n : UInt64) : SolanaM Unit := do
  if h : n = 0 then
    return ()
  else
    let acc ← Creator.resolveAt cur launch
    requireDistinct acc vault E.badVault
    requireDistinct acc mint E.wrongQuote
    requireDistinct acc dest E.wrongDest
    soldExtras (← AccountView.nextCursor cur) launch dest vault mint (n - 1)
termination_by n.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < n.toNat := by
    have hne : n.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (n - 1).toNat < n.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

/-- The same receipt, counters, sold-token checks and exact payment as the
normal claim. Keep the vault, mint and token program identity checks read-only.
A freeze, closed recipient account or metadata change cannot require a zero
transfer to complete. No quote account is forwarded to a token program. -/
@[inline] def soldOnly (native : Bool)
    (launch receipt owner dest vault sold auth tp qDest qVault qMint qp : AccountView)
    (amount extra count : UInt64) : SolanaM Unit := do
  let d := launch.dataPtr
  requireKey qVault (d + lQVault) E.badVault
  checkTokProg qp qMint
  requireOwner qVault qp.keyPtr E.wrongQuote
  SolanaM.require ((← AccountView.dataLen qVault) >= 165) E.badVault
  requireKey qMint qVault.dataPtr E.wrongQuote
  if native then soldExtras extra launch qDest qVault qMint count
  checkCustody vault auth
  let vw ← checkedSub64 (← AccountView.readDataU64 vault 64) amount E.moved
  let ow ← checkedAdd64 (← AccountView.lamports owner) (← AccountView.lamports receipt)
  settle d receipt amount 0
  if native then
    Creator.payToken tp vault sold dest auth launch amount extra count
  else
    let dw ← checkedAdd64 (← AccountView.readDataU64 dest 64) amount
    paySigned tp vault sold dest auth amount (← loadU8 d lDec) launch.keyPtr (← loadU8 d lBump)
    requireBalance dest dw
  moveLamports receipt owner (← AccountView.lamports receipt)
  requireBalance vault vw
  requireLamports owner ow
  checkCustody vault auth

@[inline] def dispatch (net : Net) (native dlmm : Bool)
    (finish : AccountView → UInt64 → UInt64 → UInt64 → Ptr → SolanaM Unit) (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, id) ← Input.parseIxOnly input
  SolanaM.require (ix.len > 0 && n > 0) Err.invalidInstructionData
  AccountView.requireNonDup a0
  let op ← loadU8 ix.ptr 0
  if op == 1 then start net native dlmm a0 n ix.ptr ix.len id
  else if op == 4 then finish a0 n ix.ptr ix.len id
  else if dlmm && (op == 12 || op == 13) then
    SolanaM.require (ix.len == 1 && n == 18) Err.invalidInstructionData
    Dlmm.manage a0 id (op == 13)
  else if net.venue == 2 && op == 11 then Scheduled.lockCpmm a0 n ix.ptr ix.len id
  else
    SolanaM.require (op == 3 || op == 6 || op == 8 || op == 9 || op == 10) Err.invalidInstructionData
    let base := accountsOf net.venue op
    let hooks := native && (op == 6 || op == 9 || op == 10)
    SolanaM.require (n >= base && n - base <= (if hooks then Creator.maxExtras else 0)) Err.notEnoughAccountKeys
    SolanaM.require (ix.len == (if op == 3 then 9 else 1)) Err.invalidInstructionData
    let a1 ← nextDistinct a0
    let a2 ← nextDistinct a1
    let a3 ← nextDistinct a2
    let a4 ← nextDistinct a3
    let a5 ← nextDistinct a4
    let extra ← if native then Creator.skipN a0 base else pure 0
    let count := n - base
    if op == 10 then
      if native then Creator.customTeamClaim a0 a1 a2 a3 a4 a5 id extra count
      else teamClaim a0 a1 a2 a3 a4 a5 id
    else
      let a6 ← nextDistinct a5
      if op == 3 then
        if native then
          if (← tokenKind a5.ownerPtr) == 2 then Quote2022.contribute a0 a1 a2 a3 a4 a5 a6 id (← loadU64 ix.ptr 1)
          else contribute a0 a1 a2 a3 a4 a5 a6 id (← loadU64 ix.ptr 1)
        else contribute a0 a1 a2 a3 a4 a5 a6 id (← loadU64 ix.ptr 1)
      else if op == 9 then
        if native then Creator.customReclaim a0 a1 a2 a3 a4 a5 a6 id extra count
        else reclaim a0 a1 a2 a3 a4 a5 a6 id
      else
        let a7 ← nextDistinct a6
        if op == 8 then
          let t22 ← if native then do pure ((← tokenKind a5.ownerPtr) == 2) else pure false
          if native && t22 then Quote2022.refund a0 a1 a2 a3 a4 a5 a6 a7 id
          else
            bound a0 a4 a5 id
            token a3 a5
            refundUsdc a0 a1 a2 a3 a4 a5 a6 a7 id
            bound a0 a4 a5 id
        else
          let a8 ← nextDistinct a7
          let a9 ← nextDistinct a8
          let a10 ← nextDistinct a9
          let c11 ← AccountView.nextCursor a10
          let a11 ← programSlot c11 a7 7
          let (amount, noExcess) ← claimRoute a0 a1 a2 a3 a4 a5 a7 id
          if noExcess then
            soldOnly native a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 amount extra count
          else
            let t22 ← if native then do pure ((← tokenKind a10.ownerPtr) == 2) else pure false
            if native && t22 then Quote2022.claim a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 id extra count
            else
              bound a0 a9 a10 id
              token a8 a10
              if native then Creator.customClaimUsdc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 id extra count
              else claimUsdc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 id
              bound a0 a9 a10 id

def entrypointCreator (input : Ptr) : SolanaM Unit :=
  dispatch (Scheduled.network AmmV2.venue AmmV2.program) true false finCreator input
def entrypointCpmm (input : Ptr) : SolanaM Unit :=
  dispatch (Scheduled.network 2 Keys.cpmmMain) false false finCpmm input
def entrypointDamm (input : Ptr) : SolanaM Unit :=
  dispatch (Scheduled.network 3 Keys.damm) false false finDamm input
def entrypointDlmm (input : Ptr) : SolanaM Unit :=
  dispatch Dlmm.net false true finDlmm input

end LeanLaunch.Quote
