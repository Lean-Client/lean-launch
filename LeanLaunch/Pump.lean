import LeanLaunch.PumpCpi
import LeanLaunch.PumpMath

/-!
Venue 6. A SOL Fair Launch first escrows contributions. At the announced close,
a permissionless finalizer pays account creation costs and makes one atomic Pump
launch and purchase. No party can supply the price, mint configuration, amount
to purchase, or recipient during settlement. Missed targets and expired sales
use the same full refund path as the original SOL launches.
-/
open LeanSVM Kit LeanSVM.CPI LeanSVM.Math
namespace LeanLaunch.Pump

abbrev fees : Keys.W := (0x568e5a05a9ff350c, 0x27155607bcf7a88d, 0x401fa42cc9f14c, 0x707cc214a46a519c)

-- Bind the announced token vault to the exact Token-2022 ATA of auth.
@[noinline] def verifyVault (auth mint vault : AccountView) (bump : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 160
  copyKey buf auth.keyPtr
  storeU64 buf 32 0xde8f75eee1f6dd06
  storeU64 buf 40 0xdacd6ce4bc5d4218
  storeU64 buf 48 0x270db9834dfc1ab6
  storeU64 buf 56 0xfc8ba1d828f9bdfe
  copyKey (buf + 64) mint.keyPtr
  storeU64 buf 96 0xf189244e8f25978c
  storeU64 buf 104 0x830d8e1429103dbb
  storeU64 buf 112 0x8410ffda99135a0b
  storeU64 buf 120 0x59f8e9dbd87b8e04
  derive buf 96 bump (buf + 96) (buf + 128)
  requireKey vault (buf + 128) E.badVault

-- Read the initial tier from Pump Fees. A new curve must still be in that
-- tier and all six values must be identical to the signed announcement.
@[noinline] def checkTerms (g cfg : AccountView) (d : Ptr) : SolanaM Unit := do
  PumpCpi.checkGlobal g
  requireKeyIs cfg PumpCpi.feeConfig E.badPool
  SolanaM.require ((← keyIs cfg.ownerPtr fees) && (← AccountView.dataLen cfg) >= 109) E.badPool
  let f := cfg.dataPtr
  let tiers := (← loadU32 f 65).toUInt64
  SolanaM.require ((← loadU64 f 0) == 0x9b4c7bdbbb92348f && tiers > 0 &&
    (← AccountView.dataLen cfg) >= 69 + tiers * 40) E.badPool
  let vt ← loadU64 d params
  let vs ← loadU64 d (params + 8)
  let real ← loadU64 d (params + 16)
  let supply ← loadU64 d (params + 24)
  let p ← loadU64 d (params + 32)
  let c ← loadU64 d (params + 40)
  SolanaM.require (vt > real && real > 0 && vs > 0 && real < supply && p <= 10000 && c <= 10000) E.badPool
  SolanaM.require ((← loadU64 g.dataPtr 73) == vt && (← loadU64 g.dataPtr 81) == vs &&
    (← loadU64 g.dataPtr 89) == real && (← loadU64 g.dataPtr 97) == supply &&
    (← checkedAdd64 (← loadU64 f 93) (← loadU64 g.dataPtr 1096)) == p && (← loadU64 f 101) == c) E.badPool
  if tiers > 1 then
    let mcap ← mulDiv64 vs supply vt
    SolanaM.require ((← loadU64 f 117) != 0 || mcap < (← loadU64 f 109)) E.badPool

@[noinline] def dates (d ix : Ptr) : SolanaM Unit := do
  let now ← clockNow
  let start ← loadU64 ix 2
  let stop ← loadU64 ix 10
  let opens := if start == 0 then now else start
  let close ← if start == 0 then checkedAdd64 now stop else pure stop
  SolanaM.require (opens >= now && opens - now <= maxDelay && close > opens &&
    close - opens >= 86400 && close - opens <= maxLen) E.badParams
  storeU64 d lAnnounced now
  storeU64 d lStart opens
  storeU64 d lEnd close
  storeU64 d lDeadline (← checkedAdd64 close 172800)

@[noinline] def limits (d ix : Ptr) : SolanaM Unit := do
  let fill ← loadU8 ix 35
  let soft ← loadU64 ix 18
  let hard ← loadU64 ix 26
  let full ← quoteCost d (← loadU64 d (params + 16))
  SolanaM.require (fill <= 1 && soft >= minSol && soft <= hard && hard <= (← grossLimit full)) E.badParams
  storeU64 d lSoft soft
  storeU64 d lHard hard
  storeU8 d lFill fill
  let cap ← loadU64 ix 36
  let bps ← loadU16 ix 44
  if bps == 0 then
    SolanaM.require (cap == 0 || Capped.validLimit minSol hard cap) E.badParams
    Capped.writeCap d cap
  else
    SolanaM.require (cap == 0 && bps <= 10000) E.badParams
    let opening ← mulDiv64 soft bps.toUInt64 10000
    SolanaM.require (opening > 0) E.badParams
    Capped.writeCap d opening
    storeU16 d Creator.lWalletBps bps

@[noinline] def announce (launch : AccountView) (ix id : Ptr) : SolanaM Unit := do
  let launcher ← nextDistinct launch
  let auth ← nextDistinct launcher
  let mint ← nextDistinct auth
  let vault ← nextDistinct mint
  let sys ← nextDistinct vault
  let pump ← nextDistinct sys
  let pd ← nextDistinct pump
  let g ← nextDistinct pd
  let cfg ← nextDistinct g
  requireSigner launch
  requireWritable launch
  requireSigner launcher
  requireOwner launch id Err.illegalOwner
  checkSystemProg sys
  SolanaM.require ((← AccountView.dataLen launch) == launchSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 launch 0) == 0) Err.accountAlreadyInitialized
  SolanaM.require (!(← AccountView.isSigner auth) && (← AccountView.dataLen auth) == 0) E.authSigned
  let bump ← loadU8 ix 1
  let mb ← loadU8 ix 34
  PumpCpi.checkRelease pump pd
  PumpCpi.checkMint launch mint id mb
  verifyVault auth mint vault (ix + 318)
  -- Authenticate the PDA before deposits open. A wallet cannot stand in for it.
  PumpCpi.proveInitial sys auth launcher launch mint bump mb
  let d := launch.dataPtr
  zeroWords d 0 93
  copyKey (d + params) (ix + 270)
  copy16 (d + params + 32) (ix + 302)
  checkTerms g cfg d
  dates d ix
  limits d ix
  storeU64 d 0 launchMagic
  storeU8 d lBump bump
  storeU8 d lVenue venue
  storeU8 d lState ANNOUNCED
  storeU8 d lDec 6
  storeU8 d lQDec 9
  storeU8 d PumpCpi.mintBump mb
  copyKey (d + lMint) mint.keyPtr
  copyKey (d + lVault) vault.keyPtr
  copyKey (d + lQVault) auth.keyPtr
  copyKey (d + lLauncher) launcher.keyPtr
  storeU64 d lBase (← AccountView.lamports launch)
  PumpCpi.saveMetadata d (ix + 46)

-- There is one deterministic exact-out quote. Any amount that cannot buy
-- another base unit (including rounding at a fee boundary) stays refundable.
@[noinline] def book (d : Ptr) : SolanaM UInt64 := do
  requireState d ANNOUNCED
  let now ← clockNow
  let raised ← loadU64 d lRaised
  let hard ← loadU64 d lHard
  SolanaM.require (now >= (← loadU64 d lEnd) && now < (← loadU64 d lDeadline) &&
    raised >= (← loadU64 d lSoft) && (← loadU64 d lPaidBack) == 0) E.notNow
  let budget := if raised < hard then raised else hard
  let spend ← purchase d budget
  let gross ← grossLimit spend
  let used := if budget < gross then budget else gross
  SolanaM.require (used >= spend && used - spend == feeOf used) E.counters
  storeU64 d lUsed used
  storeU64 d lOpened now
  storeU8 d lState FINALIZED
  return spend

@[noinline] def settleCurve (launch : AccountView) (id : Ptr) : SolanaM Unit := do
  checkLaunch launch id
  let payer ← nextDistinct launch
  let auth ← nextDistinct payer
  let mint ← nextDistinct auth
  let vault ← nextDistinct mint
  let curve ← nextDistinct vault
  let pump ← nextDistinct curve
  let ma ← nextDistinct pump
  let ca ← nextDistinct ma
  let g ← nextDistinct ca
  let treasury ← nextDistinct g
  let buyback ← nextDistinct treasury
  let sys ← nextDistinct buyback
  let tp ← nextDistinct sys
  let ata ← nextDistinct tp
  let mayhem ← nextDistinct ata
  let gp ← nextDistinct mayhem
  let sv ← nextDistinct gp
  let ms ← nextDistinct sv
  let mv ← nextDistinct ms
  let event ← nextDistinct mv
  let wsol ← nextDistinct event
  let spl ← nextDistinct wsol
  let cq ← nextDistinct spl
  let aq ← nextDistinct cq
  let volume ← nextDistinct aq
  let cfg ← nextDistinct volume
  let recipient ← nextDistinct cfg
  let pd ← nextDistinct recipient
  let d := launch.dataPtr
  requireSigner payer
  checkSystemProg sys
  requireKey auth (d + lQVault) E.badLaunch
  requireKey mint (d + lMint) E.badMint
  requireKey vault (d + lVault) E.badVault
  requireKeyIs treasury Keys.treasuryMain E.wrongDest
  requireKeyIs buyback Keys.buybackMain E.wrongDest
  requireWritable treasury
  requireWritable buyback
  SolanaM.require (!(← AccountView.isSigner auth) && (← tokenKind tp.keyPtr) == 2) E.authSigned
  PumpCpi.checkRelease pump pd
  checkTerms g cfg d
  let spend ← book d
  let tokens ← loadU64 d lPresale
  let used ← loadU64 d lUsed
  let base ← AccountView.lamports launch
  let held ← AccountView.lamports auth
  let toTreasury ← checkedAdd64 (← AccountView.lamports treasury) (treasuryCut used)
  let toBuyback ← checkedAdd64 (← AccountView.lamports buyback) (buybackCut used)
  copyKey (d + lPoolKey) curve.keyPtr
  moveLamports launch auth spend
  transferSigned sys auth payer launch 0 (← loadU8 d lBump)
  PumpCpi.run launch payer auth mint vault curve id tokens spend
  requireLamports auth held
  requireOwner vault tp.keyPtr E.badVault
  SolanaM.require ((← AccountView.dataLen vault) >= 165 && (← AccountView.readDataU8 vault 108) == 1) E.badVault
  checkSealed vault auth mint tokens
  moveLamports launch treasury (treasuryCut used)
  moveLamports launch buyback (buybackCut used)
  requireLamports treasury toTreasury
  requireLamports buyback toBuyback
  requireLamports launch (← checkedSub64 base used E.moved)

/-- Only SOL Announce, Contribute, Finalize, Claim and Refund are recognized. -/
def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, id) ← Input.parseIxOnly input
  SolanaM.require (ix.len > 0 && n > 0) Err.invalidInstructionData
  AccountView.requireNonDup a0
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    SolanaM.require (n == 10 && ix.len == 319) Err.invalidInstructionData
    announce a0 ix.ptr id
  else if op == 4 then
    SolanaM.require (n == 29 && ix.len == 1) Err.invalidInstructionData
    settleCurve a0 id
  else
    SolanaM.require (n >= 3) Err.notEnoughAccountKeys
    let a1 ← nextDistinct a0
    let a2 ← nextDistinct a1
    if op == 2 then
      SolanaM.require (n == 4 && ix.len == 9) Err.invalidInstructionData
      checkLaunch a0 id
      let a3 ← nextDistinct a2
      let amount ← loadU64 ix.ptr 1
      if (← Capped.readCap a0.dataPtr) != 0 then Creator.limitedSol a0 a1 a2 a3 id amount
      else contributeSol a0 a1 a2 a3 id amount
    else if op == 7 then
      SolanaM.require (n == 3 && ix.len == 1) Err.invalidInstructionData
      refundSol a0 a1 a2 id
    else
      SolanaM.require (op == 5 && n == 8 && ix.len == 1) Err.invalidInstructionData
      let a3 ← nextDistinct a2
      let a4 ← nextDistinct a3
      let a5 ← nextDistinct a4
      let a6 ← nextDistinct a5
      let a7 ← nextDistinct a6
      checkLaunch a0 id
      requireKey a6 (a0.dataPtr + lQVault) E.badVault
      claimSol a0 a1 a2 a3 a4 a5 a6 a7 id

end LeanLaunch.Pump
