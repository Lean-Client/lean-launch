import LeanLaunch.CreatorCap
import LeanLaunch.CreatorToken

/-!
Creator-configured native Fair Launch. Reuses the frozen release's receipt, contribution,
refund, schedule, deployment pin, custody and LP checks. Code with different transfer or
account selection semantics lives here, outside the frozen entrypoints and their proofs.
-/

open LeanSVM Kit LeanSVM.CPI LeanSVM.Math
namespace LeanLaunch.Creator

@[noinline] def creatorTerms (d ix : Ptr) (now notice window supply : UInt64) : SolanaM UInt64 := do
  let start ← loadU64 ix 2
  let stop ← loadU64 ix 10
  let soft ← loadU64 ix 18
  let hard ← loadU64 ix 26
  let bps ← loadU64 ix 34
  let opens ← checkedAdd64 now notice
  SolanaM.require (start >= opens && stop > start && start - now <= maxDelay && stop - start <= maxLen) E.badParams
  let deadline ← checkedAdd64 stop window
  SolanaM.require (soft > 0 && soft <= hard) E.badParams
  let tPresale ← loadU64 d lPresale
  let tPool ← loadU64 d lPool
  let tTeam ← loadU64 d lTeamAmt
  let tProto ← loadU64 d lProtoTok
  SolanaM.require (tPresale >= minPresale && tPool >= minPool) E.badTable
  let total ← checkedAdd64 (← checkedAdd64 (← checkedAdd64 tPresale tPool) tTeam) tProto
  SolanaM.require (total == supply && tTeam <= supply / 10) E.badTable
  SolanaM.require (bps > 0 && bps <= 9500 && tPool == (← mulDiv64 tPresale bps 10000)) E.badParams
  let declared := !(← keyIs (ix + 100) (0, 0, 0, 0))
  if !declared then
    SolanaM.require (tProto == 0 && bps == 9500 && (← loadU8 ix 42) != 1) E.badTable
  else
    SolanaM.require ((← loadU8 ix 44) <= 32) E.badParams
  return deadline

@[noinline] def createSale (launch launcher launcherTok vault mint auth tokProg team quoteVault quoteMint pprog pdata : AccountView)
    (quote : UInt8) (notice window : UInt64) (progId ix extra count : Ptr) : SolanaM Unit := do
  let a : AnnounceAccs := ⟨launch, launcher, launcherTok, vault, mint, auth, tokProg, team⟩
  requireSigner a.launch
  requireWritable a.launch
  requireOwner a.launch progId Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen a.launch) == launchSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 a.launch 0) == 0) Err.accountAlreadyInitialized
  requireSigner a.launcher
  checkOwnedBy a.launcherTok a.launcher.keyPtr E.wrongDest
  SolanaM.require (!(← AccountView.isSigner a.auth)) E.authSigned
  let held ← loadU8 ix 42
  let custom ← loadU8 ix 43
  validatePool ix
  mintPolicy a.tokProg a.mint a.auth held custom
  if custom == 0 then
    checkHeld a.vault a.auth a.tokProg.keyPtr a.mint.keyPtr
  else
    requireOwner a.vault a.tokProg.keyPtr E.badVault
    SolanaM.require ((← AccountView.dataLen a.vault) >= 165 &&
      (← AccountView.readDataU8 a.vault 108) == 1 && (← AccountView.readDataU32 a.vault 109) == 0) E.badVault
    checkSealed a.vault a.auth a.mint 0
    SolanaM.require ((← gross a.vault) == 0) E.badVault
  if quote != 0 then
    SolanaM.require ((← tokenKind quoteMint.ownerPtr) == 1) E.wrongQuote
    checkHeld quoteVault a.auth quoteMint.ownerPtr quoteMint.keyPtr
  -- the pinned protocol is frozen and of the pinned bytes already, so that a launch cannot pin a program its
  -- launcher could still change (and so stop the Finalize)
  if !(← keyIs (ix + 100) (0, 0, 0, 0)) then
    requireKey pprog (ix + 100) E.notFrozen
    checkFrozen pprog pdata (ix + 132)
  let now ← clockNow
  let supply ← AccountView.readDataU64 a.mint 36
  let dec ← AccountView.readDataU8 a.mint 44
  let qdec ← if quote == 0 then pure 9 else AccountView.readDataU8 quoteMint 44
  let bump ← loadU8 ix 1
  -- Receive the full gross supply, then allocate only the actual spendable proceeds.
  provePda a.tokProg a.mint a.auth a.launch bump
  transferX a.tokProg a.launcherTok a.mint a.vault a.launcher supply dec extra a.launch count 0 0
  let deposited ← AccountView.readDataU64 a.vault 64
  SolanaM.require ((← gross a.vault) == supply && deposited <= supply) E.supply
  let d := a.launch.dataPtr
  zeroWords d 0 93
  allocate d ix 0
  allocate d ix 1
  allocate d ix 2
  allocate d ix 3
  allocate d ix 4
  allocate d ix 5
  let deadline ← creatorTerms d ix now notice window deposited
  storeU64 d lPoolBps (← loadU64 ix 34)
  storeU8 d lMintMode held
  storeU8 d lLpMode (← loadU8 ix 43)
  storeU8 d lSeedLen (← loadU8 ix 44)
  storeU8 d lDestBump (← loadU8 ix 45)
  copyKey (d + lProto) (ix + 100)
  copyKey (d + lElfHash) (ix + 132)
  copyKey (d + lSeeds) (ix + 164)
  recordPool d ix
  if !(← keyIs (ix + 100) (0, 0, 0, 0)) then derive (ix + 164) (← loadU8 ix 44).toUInt64 (ix + 45) (ix + 100) (d + lDest)
  storeU64 d 0 launchMagic
  storeU8 d lBump bump
  storeU8 d lQuote quote
  storeU8 d lVenue AmmV2.venue
  storeU8 d lState ANNOUNCED
  storeU8 d lDec dec
  storeU8 d lQDec qdec
  copyKey (d + lMint) a.mint.keyPtr
  copyKey (d + lVault) a.vault.keyPtr
  if quote == 0 then zeroWords d lQVault 4 else copyKey (d + lQVault) quoteVault.keyPtr
  copyKey (d + lLauncher) a.launcher.keyPtr
  copyKey (d + lTeam) a.team.keyPtr
  storeU64 d lAnnounced now
  storeU64 d lStart (← loadU64 ix 2)
  storeU64 d lEnd (← loadU64 ix 10)
  storeU64 d lDeadline deadline
  storeU64 d lSoft (← loadU64 ix 18)
  storeU64 d lHard (← loadU64 ix 26)
  storeU64 d lVest vestLen
  let base ← AccountView.lamports a.launch
  storeU64 d lBase (if quote == 0 then base else 0)
  mintPolicy a.tokProg a.mint a.auth held custom
  SolanaM.require ((← AccountView.readDataU64 a.mint 36) == supply) E.supply
  checkSealed a.vault a.auth a.mint deposited
  if quote != 0 then checkCustody quoteVault a.auth

@[noinline] def customClaimSol (launch receipt owner dest vault mint auth tokProg : AccountView) (progId extra count : Ptr) :
    SolanaM Unit := do
  let (tok, back) ← claimChecks launch receipt owner dest vault mint tokProg progId 0
  checkCustody vault auth
  let d := launch.dataPtr
  let vw ← checkedSub64 (← AccountView.readDataU64 vault 64) tok E.moved
  let ow ← checkedAdd64 (← checkedAdd64 (← AccountView.lamports owner) back) (← AccountView.lamports receipt)
  settle d receipt tok back
  payToken tokProg vault mint dest auth launch tok extra count
  moveLamports launch owner back
  moveLamports receipt owner (← AccountView.lamports receipt)
  requireBalance vault vw
  requireLamports owner ow
  checkCustody vault auth

@[noinline] def customClaimUsdc (launch receipt owner dest vault mint auth tokProg qDest quoteVault usdc spl : AccountView)
    (progId extra count : Ptr) : SolanaM Unit := do
  let (tok, back) ← claimChecks launch receipt owner dest vault mint tokProg progId 1
  checkSpl spl
  let d := launch.dataPtr
  requireKey quoteVault (d + lQVault) E.badLaunch
  checkCustody vault auth
  checkCustody quoteVault auth
  checkOwnedBy qDest owner.keyPtr E.wrongDest
  SolanaM.require (← pubkeyEq qDest.dataPtr quoteVault.dataPtr) E.wrongDest
  let vw ← checkedSub64 (← AccountView.readDataU64 vault 64) tok E.moved
  let qw ← checkedSub64 (← AccountView.readDataU64 quoteVault 64) back E.moved
  let qdw ← checkedAdd64 (← AccountView.readDataU64 qDest 64) back
  let ow ← checkedAdd64 (← AccountView.lamports owner) (← AccountView.lamports receipt)
  settle d receipt tok back
  payToken tokProg vault mint dest auth launch tok extra count
  paySigned spl quoteVault usdc qDest auth back (← loadU8 d lQDec) launch.keyPtr (← loadU8 d lBump)
  moveLamports receipt owner (← AccountView.lamports receipt)
  requireBalance vault vw
  requireBalance quoteVault qw
  requireBalance qDest qdw
  requireLamports owner ow
  checkCustody vault auth
  checkCustody quoteVault auth

@[noinline] def customReclaim (launch launcher launcherTok vault mint auth tokProg : AccountView) (progId extra count : Ptr) :
    SolanaM Unit := do
  checkLaunch launch progId
  let d := launch.dataPtr
  requireState d ANNOUNCED
  requireSigner launcher
  requireKey launcher (d + lLauncher) E.badLaunch
  requireKey vault (d + lVault) E.badLaunch
  requireKey mint (d + lMint) E.badLaunch
  checkTokProg tokProg mint
  checkCustody vault auth
  checkOwnedBy launcherTok launcher.keyPtr E.wrongDest
  notVault launcherTok d
  notVault launcher d
  notVault mint d
  notVault auth d
  notVault tokProg d
  let now ← clockNow
  let early := now < (← loadU64 d lStart)
  SolanaM.require (early || (← refundable d now)) E.notNow
  let all ← AccountView.readDataU64 vault 64
  storeU8 d lState RECLAIMED
  payToken tokProg vault mint launcherTok auth launch all extra count
  requireBalance vault 0
  checkCustody vault auth

@[noinline] def customTeamClaim (launch teamTok vault mint auth tokProg : AccountView) (progId extra count : Ptr) : SolanaM Unit := do
  checkLaunch launch progId
  let d := launch.dataPtr
  requireState d FINALIZED
  requireKey vault (d + lVault) E.badLaunch
  requireKey mint (d + lMint) E.badLaunch
  checkTokProg tokProg mint
  checkCustody vault auth
  checkOwnedBy teamTok (d + lTeam) E.wrongDest
  notVault teamTok d
  notVault mint d
  notVault auth d
  notVault tokProg d
  let v ← vested d (← clockNow)
  let due ← checkedSub64 v (← loadU64 d lTeamClaimed) Err.arithmeticOverflow
  let vw ← checkedSub64 (← AccountView.readDataU64 vault 64) due E.moved
  storeU64 d lTeamClaimed v
  payToken tokProg vault mint teamTok auth launch due extra count
  requireBalance vault vw
  checkCustody vault auth

@[inline] def finish (a : FinAccs) (p : ProtoAccs) (o : Offer) (gross0 : UInt64) : SolanaM Unit := do
  let left : UInt64 := 0
  let d := a.launch.dataPtr
  let bump ← loadU8 d lBump
  let used ← loadU64 d lUsed
  let q ← loadU8 d lQuote
  let dec ← declared d
  let ptoks ← loadU64 d lProtoTok
  if q == 0 then
    closeSigned a.spl a.quoteSrc a.auth a.auth a.launch.keyPtr bump
  if dec then
    if q != 0 then
      paySigned a.spl a.quoteSrc a.quoteMint p.quote a.auth o.proto (← loadU8 d lQDec) a.launch.keyPtr bump
    if (← loadU8 d lMintMode) == 1 then
      setMintAuthoritySigned a.tokProg a.mint a.auth (d + lDest) a.launch.keyPtr bump
  if q == 0 then
    if left != 0 then transferSigned a.sysProg a.auth a.launch a.launch left bump
  else
    paySigned a.spl a.quoteSrc a.quoteMint a.treasury a.auth (treasuryCut used) (← loadU8 d lQDec) a.launch.keyPtr bump
    paySigned a.spl a.quoteSrc a.quoteMint a.buyback a.auth (buybackCut used) (← loadU8 d lQDec) a.launch.keyPtr bump
  let rest ← AccountView.lamports a.auth
  if rest != 0 then
    transferSigned a.sysProg a.auth a.finalizer a.launch rest bump
  -- after the last call (a lamport move between accounts a call does not name would unbalance it), and never a call
  -- to a fee address: the runtime does not write back the lamports of an executable account a call credits
  if q == 0 then
    moveLamports a.launch a.treasury (treasuryCut used)
    moveLamports a.launch a.buyback (buybackCut used + left)
    if dec then moveLamports a.launch p.dest o.proto
  -- the measurements
  let vTaken ← checkedSub64 o.vault0 (← AccountView.readDataU64 a.vault 64) E.remainder
  let protoTaken := if dec then ptoks else 0
  SolanaM.require (protoTaken <= vTaken) E.remainder
  let poolTaken := vTaken - protoTaken
  SolanaM.require (poolTaken == o.tokens) E.remainder
  let pPaid ← checkedSub64 o.purse0
    (← if q == 0 then AccountView.lamports a.launch else AccountView.readDataU64 a.quoteSrc 64) E.remainder
  SolanaM.require (pPaid == used) E.remainder
  let t1 ← if q == 0 then AccountView.lamports a.treasury else AccountView.readDataU64 a.treasury 64
  let b1 ← if q == 0 then AccountView.lamports a.buyback else AccountView.readDataU64 a.buyback 64
  SolanaM.require (rose t1 o.treasury0 (treasuryCut used) && rose b1 o.buyback0 (buybackCut used + if q == 0 then left else 0))
    E.moved
  if dec then
    SolanaM.require (rose (← gross p.tok) gross0 ptoks) E.moved
    let pq ← if q == 0 then AccountView.lamports p.dest else AccountView.readDataU64 p.quote 64
    SolanaM.require (rose pq o.pquote0 o.proto) E.moved
    if (← loadU8 d lMintMode) == 1 then
      SolanaM.require ((← AccountView.readDataU32 a.mint 0) == 1) E.moved
      SolanaM.require (← pubkeyEq (a.mint.dataPtr + 4) (d + lDest)) E.moved
  -- A permanent delegate may have moved tokens since Announce. Refuse to
  -- release proceeds if the remaining claims are already underfunded.
  let needed ← checkedAdd64 (← loadU64 d lPresale) (← loadU64 d lTeamAmt)
  SolanaM.require ((← AccountView.readDataU64 a.vault 64) >= needed) E.badVault
  checkCustody a.vault a.auth
  if q != 0 then checkCustody a.quoteSrc a.auth

@[inline] def openPool (a : FinAccs) (v : AmmV2.Pool) (o : Offer) (bump : UInt8) (extra count : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 1864
  let metas := buf + 40
  let infos := buf + 408
  let data := buf + 1696
  zeroWords data 0 12
  storeU8 data 1 bump
  SolanaM.require (count <= maxExtras) Err.notEnoughAccountKeys
  storeU8 data 6 count.toUInt8
  configure a.launch.dataPtr data
  storeU64 data 64 o.tokens
  storeU64 data 72 o.quote
  put metas infos 0 a.auth 0 1
  put metas infos 1 v.state 1 1
  put metas infos 2 v.auth 0 0
  put metas infos 3 a.mint 0 0
  put metas infos 4 a.quoteMint 0 0
  put metas infos 5 v.vaultA 1 0
  put metas infos 6 v.vaultB 1 0
  put metas infos 7 v.position 1 1
  put metas infos 8 v.nft 1 0
  put metas infos 9 v.receipt 1 0
  put metas infos 10 a.vault 1 0
  put metas infos 11 a.quoteSrc 1 0
  put metas infos 12 a.spl 0 0
  put metas infos 13 a.tokProg 0 0
  put metas infos 14 a.spl 0 0
  putExtras metas infos 15 extra a.launch count
  invokeAuth buf a.venueProg metas infos (15 + count) data 96 (buf + 1792) a.launch.keyPtr (← loadU8 a.launch.dataPtr lBump)

@[inline] def confirmPool (a : FinAccs) (v : AmmV2.Pool) (o : Offer) (liq : UInt64) (locked : Bool) : SolanaM Unit := do
  let d := v.state.dataPtr
  let q := v.position.dataPtr
  requireOwner v.state a.venueProg.keyPtr E.badPool
  requireOwner v.position a.venueProg.keyPtr E.badPool
  SolanaM.require ((← loadU64 d 0) == 0x324d4d414e41454c && (← loadU64 q 0) == 0x32534f504e41454c) E.badPool
  requireKey a.mint (d + 16) E.badPool
  requireKey a.quoteMint (d + 48) E.badPool
  requireKey v.vaultA (d + 80) E.badPool
  requireKey v.vaultB (d + 112) E.badPool
  requireKey v.auth (d + 144) E.badPool
  requireKey a.auth (d + 392) E.badPool
  requireKey v.state (q + 8) E.badPool
  requireKey v.nft (q + 40) E.badPool
  verifyTerms a.launch.dataPtr d
  let received ← AccountView.readDataU64 v.vaultA 64
  SolanaM.require (received > 0 && (← loadU64 d 176) == received && (← loadU64 d 184) == o.quote) E.badPool
  checkCustody v.vaultA v.auth
  checkCustody v.vaultB v.auth
  SolanaM.require ((← gross v.vaultA) == o.tokens &&
    (← AccountView.readDataU64 v.vaultB 64) == o.quote) E.moved
  let perm := if locked then liq else 0
  SolanaM.require (liq >= 1000 && (← loadU64 d 208) == liq && (← loadU64 d 216) == perm &&
    (← loadU64 d 384) == 1 && (← loadU64 q 72) == liq - perm && (← loadU64 q 80) == perm &&
    (← loadU64 q 88) == 0) E.notLocked

@[noinline] def settlePool (launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
    venueProg pool ammAuth vaultA vaultB position nft receipt lpDest lpOut pd clock pprog pdata pdest ptok pquote : AccountView)
    (progId ix extra nPool nProto : Ptr) (dev : Bool) : SolanaM Unit := do
  let a : FinAccs := ⟨launch,finalizer,auth,vault,mint,tokProg,quoteSrc,quoteMint,spl,sysProg,treasury,buyback,venueProg⟩
  let v : AmmV2.Pool := ⟨pool,ammAuth,vaultA,vaultB,position,nft,receipt⟩
  let l : LpAccs := ⟨lpDest,lpOut⟩
  let p : ProtoAccs := ⟨pprog,pdata,pdest,ptok,pquote⟩
  requireSigner finalizer
  AmmV2.checkDeployment venueProg pd clock dev
  let k ← if dev then finalizeKeys (devnet AmmV2.venue AmmV2.devProgram) quoteMint treasury buyback venueProg pool pool
    else finalizeKeys (Scheduled.network AmmV2.venue AmmV2.program) quoteMint treasury buyback venueProg pool pool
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
  let o ← finalizeBegin a p pool k progId
  let gross0 ← if (← declared launch.dataPtr) then gross p.tok else pure 0
  SolanaM.require ((← gross v.vaultA) == 0) E.badVault
  openPool a v o (← loadU8 ix 1) extra nPool
  let liq ← AccountView.readDataU64 pool 208
  let locked := (← lpLock launch.dataPtr) == 0
  if locked then AmmV2.lockAll a v liq
  let bump ← loadU8 launch.dataPtr lBump
  paySigned spl receipt nft lpOut auth 1 0 launch.keyPtr bump
  SolanaM.require ((← AccountView.readDataU64 receipt 64) == 0) E.notLocked
  -- A duplicate hook account can point back across the receipt and wSOL
  -- entries. Resolve all extras before closing either account changes its size.
  if (← declared launch.dataPtr) then
    payToken tokProg vault mint ptok auth launch (← loadU64 launch.dataPtr lProtoTok) (← skipN extra nPool) nProto
  closeSigned spl receipt finalizer auth launch.keyPtr bump
  -- USDC claims still need the quote vault. Venue 4 never uses a CPMM config.
  copyKey (launch.dataPtr + (if k == 0 then lQVault else lConfig)) position.keyPtr
  copyKey (launch.dataPtr + lLpKey) nft.keyPtr
  SolanaM.require ((← measureWsol a) == 0) E.remainder
  finish a p o gross0
  confirmPool a v o liq locked
  SolanaM.require ((← AccountView.readDataU32 nft 0) == 0 && (← AccountView.readDataU64 nft 36) == 1 &&
    (← AccountView.readDataU32 nft 46) == 0 && (← AccountView.lamports receipt) == 0 &&
    (← AccountView.readDataU64 lpOut 64) == 1) E.notLocked
  checkOut a l nft
  checkCustody lpOut lpDest

@[inline] def settleBody (dev : Bool) (a0 : AccountView) (n ix len : UInt64) (id : Ptr) : SolanaM Unit := do
  SolanaM.require (len == 2 || len == 3) Err.invalidInstructionData
  checkLaunch a0 id
  let proto ← declared a0.dataPtr
  let base : UInt64 := if proto then 29 else 24
  SolanaM.require (n >= base) Err.notEnoughAccountKeys
  let nPool ← if len == 3 then loadU8 ix 2 else pure 0
  let poolCount := nPool.toUInt64
  SolanaM.require (poolCount <= maxExtras && n >= base + poolCount &&
    n - base - poolCount <= (if proto then maxExtras else 0) &&
    ((n == base) == (len == 2))) Err.notEnoughAccountKeys
  let extra ← skipN a0 base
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
  let a20 ← lpDestSlot c20 a1
  let a21 ← nextDistinct c20
  let a22 ← nextDistinct a21
  let a23 ← nextDistinct a22
  if proto then
    let (p0,p1,p2,p3,p4) ← protoWalk a23 a20 20
    settlePool a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 p0 p1 p2 p3 p4 id ix extra poolCount (n - base - poolCount) dev
  else
    settlePool a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a0 a0 a0 a0 a0 id ix extra poolCount (n - base - poolCount) dev


@[inline] def dispatch (net : Net) (capped dev : Bool) (input : Ptr) : SolanaM Unit := do
  AmmV2.admission input
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  let op ← loadU8 ix.ptr 0
  let base := accountsOf AmmV2.venue op
  SolanaM.require (base > 0 && n >= base) Err.notEnoughAccountKeys
  AccountView.requireNonDup a0
  if op == 4 then
    Scheduled.onSchedule a0 progId
    settleBody dev a0 n ix.ptr ix.len progId
  else
    let sale := op == 0 || op == 1
    if sale then SolanaM.require (if capped then ix.len == 312 || ix.len == 314 else ix.len == 304) Err.invalidInstructionData
    let core ← if sale then do
        let none ← keyIs (ix.ptr + 100) (0, 0, 0, 0)
        pure (if none then base else base + 2)
      else pure base
    let hooks := sale || op == 5 || op == 6 || op == 9 || op == 10
    SolanaM.require (n >= core && n - core <= (if hooks then maxExtras else 0)) Err.notEnoughAccountKeys
    let extra ← skipN a0 core
    let count := n - core
    let a1 ← nextDistinct a0
    let a2 ← nextDistinct a1
    if op == 7 then
      SolanaM.require (ix.len == 1) Err.invalidInstructionData
      refundSol a0 a1 a2 progId
    else
      let a3 ← nextDistinct a2
      if op == 2 then
        SolanaM.require (ix.len == 9) Err.invalidInstructionData
        if capped then limitedSol a0 a1 a2 a3 progId (← loadU64 ix.ptr 1)
        else contributeSol a0 a1 a2 a3 progId (← loadU64 ix.ptr 1)
      else
        let a4 ← nextDistinct a3
        let a5 ← nextDistinct a4
        if op == 10 then
          SolanaM.require (ix.len == 1) Err.invalidInstructionData
          customTeamClaim a0 a1 a2 a3 a4 a5 progId extra count
        else
          let a6 ← nextDistinct a5
          if op == 3 then
            SolanaM.require (ix.len == 9) Err.invalidInstructionData
            requireKeyIs a5 net.usdc E.wrongQuote
            if capped then limitedUsdc a0 a1 a2 a3 a4 a5 a6 progId (← loadU64 ix.ptr 1)
            else contributeUsdc a0 a1 a2 a3 a4 a5 a6 progId (← loadU64 ix.ptr 1)
          else if op == 9 then
            SolanaM.require (ix.len == 1) Err.invalidInstructionData
            customReclaim a0 a1 a2 a3 a4 a5 a6 progId extra count
          else
            let c7 ← AccountView.nextCursor a6
            let a7 ← programSlot c7 (if sale then a1 else c7) (if sale then 1 else 255)
            if sale then
              let a8 ← if op == 1 then nextDistinct c7 else pure a0
              let a9 ← if op == 1 then nextDistinct a8 else pure a0
              if op == 1 then
                SolanaM.require net.usdcOn E.wrongQuote
                requireKeyIs a9 net.usdc E.wrongQuote
              let (pp, pd) ← announceProto core base a0 (if op == 1 then a9 else c7) ix.ptr
              createSale a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 pp pd op net.notice net.window progId ix.ptr extra count
              if capped then
                setLimit a0.dataPtr ix.ptr ix.len (if op == 1 then minUsdc else minSol)
            else if op == 5 then
              SolanaM.require (ix.len == 1) Err.invalidInstructionData
              customClaimSol a0 a1 a2 a3 a4 a5 a6 a7 progId extra count
            else if op == 8 then
              SolanaM.require (ix.len == 1) Err.invalidInstructionData
              requireKeyIs a5 net.usdc E.wrongQuote
              refundUsdc a0 a1 a2 a3 a4 a5 a6 a7 progId
            else
              let a8 ← nextDistinct c7
              let a9 ← nextDistinct a8
              let a10 ← nextDistinct a9
              let c11 ← AccountView.nextCursor a10
              let a11 ← programSlot c11 a7 7
              SolanaM.require (ix.len == 1) Err.invalidInstructionData
              requireKeyIs a10 net.usdc E.wrongQuote
              customClaimUsdc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 progId extra count

def entrypoint (input : Ptr) : SolanaM Unit :=
  dispatch (Scheduled.network AmmV2.venue AmmV2.program) false false input

def entrypointCapped (input : Ptr) : SolanaM Unit :=
  dispatch (Scheduled.network AmmV2.venue AmmV2.program) true false input

def entrypointDevnet (input : Ptr) : SolanaM Unit :=
  dispatch { devnet AmmV2.venue AmmV2.devProgram with usdcOn := false } false true input

def entrypointCappedDevnet (input : Ptr) : SolanaM Unit :=
  dispatch { devnet AmmV2.venue AmmV2.devProgram with usdcOn := false } true true input

end LeanLaunch.Creator
