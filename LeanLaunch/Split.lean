import LeanLaunch.Creator
import LeanLaunch.Dlmm

/-!
# Independent token allocations

Separate mainnet entrypoints. On Announce the allocation table partitions the
spendable supply. The pool's basis points apply only to the accepted quote.
The pool and contribution prices can differ. No new instruction bytes, accounts,
program-chosen prices or changes to existing releases.

Both receipt policies fit in the same program. The absence of a cap suffix on
Announce leaves both cap words zero. A present suffix must yield a positive
allowance. Contribute selects its policy from the checked launch record.
-/

open LeanSVM Kit LeanSVM.CPI LeanSVM.Math
namespace LeanLaunch.Split

/-- As in announceTerms and creatorTerms, with the equality between the two
token amounts removed. Keep checked sums and venue-specific authority limits. -/
@[noinline] def terms (d ix : Ptr) (now notice window supply : UInt64) (native : Bool) : SolanaM UInt64 := do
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
  SolanaM.require (bps > 0 && bps <= 9500) E.badParams
  let held ← loadU8 ix 42
  if ← keyIs (ix + 100) (0, 0, 0, 0) then
    SolanaM.require (tProto == 0 && bps == 9500 && held != 1) E.badTable
    if !native then SolanaM.require (held == 0 && (← loadU8 ix 43) == 0) E.badTable
  else
    SolanaM.require ((← loadU8 ix 44) <= 32) E.badParams
    if !native then SolanaM.require (held <= 1 && (← loadU8 ix 43) == 0) E.badParams
  return deadline

/-- Only the instant entrypoints interpret a zero start as a duration.
Use the original terms checker in relative coordinates for that encoding
and in absolute coordinates for scheduled starts. It enforces ordered
timestamps, a maximum delay and duration of 30 days, and all token rules.
Resolve relative dates against the chain clock using checked additions. -/
@[noinline] def instantDates (d ix : Ptr) (now window supply : UInt64) (native : Bool) :
    SolanaM (UInt64 × UInt64 × UInt64) := do
  let start ← loadU64 ix 2
  let stop ← loadU64 ix 10
  let deadline ← terms d ix (if start == 0 then 0 else now) 0 window supply native
  SolanaM.require (stop - start >= 86400) E.badParams
  if start == 0 then
    let close ← checkedAdd64 now stop
    let expiry ← checkedAdd64 now deadline
    return (now, close, expiry)
  else return (start, stop, deadline)

/-- Common record and custody checks. The native release measures the spendable
deposit before allocating. Other venues still require the entire mint supply. -/
@[inline] def begin (native instant : Bool) (a : AnnounceAccs) (quoteVault quoteMint pprog pdata cfg : AccountView)
    (quote : UInt8) (notice window : UInt64) (venue : UInt8) (progId ix extra count : Ptr)
    (checked2022 : Bool := false) (extended2022 : Bool := false) : SolanaM Unit := do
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
  if native then
    Creator.validatePool ix
    Creator.mintPolicy a.tokProg a.mint a.auth held custom
  else
    poolTerms ix venue
    if venue == 2 then configShape cfg (ix + 272)
    checkMint a.tokProg a.mint a.auth held
  if native && custom != 0 then
    requireOwner a.vault a.tokProg.keyPtr E.badVault
    SolanaM.require ((← AccountView.dataLen a.vault) >= 165 &&
      (← AccountView.readDataU8 a.vault 108) == 1 && (← AccountView.readDataU32 a.vault 109) == 0) E.badVault
    checkSealed a.vault a.auth a.mint 0
    SolanaM.require ((← Creator.gross a.vault) == 0) E.badVault
  else
    checkHeld a.vault a.auth a.tokProg.keyPtr a.mint.keyPtr
  if quote != 0 then
    -- Token-2022 callers validate the mint and account TLV before this block.
    if checked2022 then SolanaM.require ((← tokenKind quoteMint.ownerPtr) == 2) E.wrongQuote
    else SolanaM.require ((← tokenKind quoteMint.ownerPtr) == 1) E.wrongQuote
    if extended2022 then
      checkSealed quoteVault a.auth quoteMint 0
      SolanaM.require ((← Creator.gross quoteVault) == 0) E.badVault
    else checkHeld quoteVault a.auth quoteMint.ownerPtr quoteMint.keyPtr
  if !(← keyIs (ix + 100) (0, 0, 0, 0)) then
    requireKey pprog (ix + 100) E.notFrozen
    checkFrozen pprog pdata (ix + 132)
  let now ← clockNow
  let supply ← AccountView.readDataU64 a.mint 36
  let dec ← AccountView.readDataU8 a.mint 44
  let qdec ← if quote == 0 then pure 9 else AccountView.readDataU8 quoteMint 44
  let bump ← loadU8 ix 1
  let deposited ← if native then do
      Creator.provePda a.tokProg a.mint a.auth a.launch bump
      Creator.transferX a.tokProg a.launcherTok a.mint a.vault a.launcher supply dec extra a.launch count 0 0
      let net ← AccountView.readDataU64 a.vault 64
      SolanaM.require ((← Creator.gross a.vault) == supply && net <= supply) E.supply
      pure net
    else pure supply
  let d := a.launch.dataPtr
  zeroWords d 0 93
  allocate d ix 0
  allocate d ix 1
  allocate d ix 2
  allocate d ix 3
  allocate d ix 4
  allocate d ix 5
  let deadline ← if instant then do
      let (opens, closes, expires) ← instantDates d ix now window deposited native
      storeU64 d lStart opens
      storeU64 d lEnd closes
      pure expires
    else terms d ix now notice window deposited native
  storeU64 d lPoolBps (← loadU64 ix 34)
  storeU8 d lMintMode held
  storeU8 d lLpMode custom
  storeU8 d lSeedLen (← loadU8 ix 44)
  storeU8 d lDestBump (← loadU8 ix 45)
  copyKey (d + lProto) (ix + 100)
  copyKey (d + lElfHash) (ix + 132)
  copyKey (d + lSeeds) (ix + 164)
  if native then Creator.recordPool d ix else copyPoolTerms d ix
  if !(← keyIs (ix + 100) (0, 0, 0, 0)) then derive (ix + 164) (← loadU8 ix 44).toUInt64 (ix + 45) (ix + 100) (d + lDest)
  storeU64 d 0 launchMagic
  storeU8 d lBump bump
  storeU8 d lQuote quote
  storeU8 d lVenue venue
  storeU8 d lState ANNOUNCED
  storeU8 d lDec dec
  storeU8 d lQDec qdec
  copyKey (d + lMint) a.mint.keyPtr
  copyKey (d + lVault) a.vault.keyPtr
  if quote == 0 then zeroWords d lQVault 4 else copyKey (d + lQVault) quoteVault.keyPtr
  copyKey (d + lLauncher) a.launcher.keyPtr
  copyKey (d + lTeam) a.team.keyPtr
  storeU64 d lAnnounced now
  if !instant then
    storeU64 d lStart (← loadU64 ix 2)
    storeU64 d lEnd (← loadU64 ix 10)
  storeU64 d lDeadline deadline
  storeU64 d lSoft (← loadU64 ix 18)
  storeU64 d lHard (← loadU64 ix 26)
  storeU64 d lVest vestLen
  let base ← AccountView.lamports a.launch
  storeU64 d lBase (if quote == 0 then base else 0)
  if native then
    Creator.mintPolicy a.tokProg a.mint a.auth held custom
  else
    tokenTransferChecked a.tokProg a.launcherTok a.mint a.vault a.launcher supply dec
    tokenTransferCheckedSigned a.tokProg a.vault a.mint a.launcherTok a.auth 0 dec tagAuth a.launch.keyPtr bump
    checkMint a.tokProg a.mint a.auth held
  SolanaM.require ((← AccountView.readDataU64 a.mint 36) == supply) E.supply
  checkSealed a.vault a.auth a.mint deposited
  if quote != 0 then checkCustody quoteVault a.auth

@[noinline] def nativeSale (launch launcher src vault mint auth tp team qv qm pp pd : AccountView)
    (q : UInt8) (notice window : UInt64) (id ix extra count : Ptr) : SolanaM Unit :=
  begin true false ⟨launch, launcher, src, vault, mint, auth, tp, team⟩ qv qm pp pd launch
    q notice window AmmV2.venue id ix extra count

@[noinline] def standardSale (launch launcher src vault mint auth tp team qv qm pp pd cfg : AccountView)
    (q : UInt8) (notice window : UInt64) (venue : UInt8) (id ix : Ptr) : SolanaM Unit :=
  begin false false ⟨launch, launcher, src, vault, mint, auth, tp, team⟩ qv qm pp pd cfg
    q notice window venue id ix 0 0

@[noinline] def nativeInstant (launch launcher src vault mint auth tp team qv qm pp pd : AccountView)
    (q : UInt8) (notice window : UInt64) (id ix extra count : Ptr) : SolanaM Unit :=
  begin true true ⟨launch, launcher, src, vault, mint, auth, tp, team⟩ qv qm pp pd launch
    q notice window AmmV2.venue id ix extra count

@[noinline] def standardInstant (launch launcher src vault mint auth tp team qv qm pp pd cfg : AccountView)
    (q : UInt8) (notice window : UInt64) (venue : UInt8) (id ix : Ptr) : SolanaM Unit :=
  begin false true ⟨launch, launcher, src, vault, mint, auth, tp, team⟩ qv qm pp pd cfg
    q notice window venue id ix 0 0

/-- DLMM appends its four existing pool bytes. CPMM includes its fee config.
Only the native venue accepts transfer hook accounts after protocol accounts. -/
@[inline] def start (net : Net) (native dlmm instant : Bool) (a0 : AccountView)
    (n ix len : UInt64) (q : UInt8) (id : Ptr) : SolanaM Unit := do
  let size := if dlmm then len - 4 else len
  SolanaM.require (size == 304 || size == 312 || ((native || dlmm) && size == 314)) Err.invalidInstructionData
  let base := accountsOf net.venue q + (if dlmm then 1 else 0)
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
  let a8 ← if q == 1 then nextDistinct c7 else pure a0
  let a9 ← if q == 1 then nextDistinct a8 else pure a0
  if q == 1 then
    SolanaM.require net.usdcOn E.wrongQuote
    requireKeyIs a9 net.usdc E.wrongQuote
  let last := if q == 1 then a9 else c7
  let cfg ← if net.venue == 2 || dlmm then nextDistinct last else pure last
  if net.venue == 2 then SolanaM.require (← keyIs cfg.ownerPtr net.venueProg) E.badPool
  if dlmm then Dlmm.checkRelease cfg
  let (pp, pd) ← announceProto core base a0 cfg ix
  if native then
    if instant then
      nativeInstant a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 pp pd q net.notice net.window id ix (← Creator.skipN a0 core) (n - core)
    else
      nativeSale a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 pp pd q net.notice net.window id ix (← Creator.skipN a0 core) (n - core)
  else
    if instant then
      standardInstant a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 pp pd cfg q net.notice net.window net.venue id ix
    else
      standardSale a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 pp pd cfg q net.notice net.window net.venue id ix
  let d := a0.dataPtr
  if size != 304 then Creator.setLimit d ix size (if q == 1 then minUsdc else minSol)
  if dlmm then
    let step ← loadU16 ix (len - 4)
    let fee ← loadU16 ix (len - 2)
    SolanaM.require (Dlmm.validTerms step.toUInt64 fee.toUInt64) E.badPool
    let minQuote ← mulDiv64 (← loadU64 d lSoft) (← loadU64 d lPoolBps) 10000
    SolanaM.require ((← loadU64 d lPool) >= 1000000 && minQuote >= 900000) E.badPool
    storeU16 d Dlmm.stepOffset step
    storeU16 d Dlmm.feeOffset fee

@[noinline] def nativeFinish (a0 : AccountView) (n ix len : UInt64) (id : Ptr) : SolanaM Unit := do
  Scheduled.onSchedule a0 id
  Creator.settleBody false a0 n ix len id

/-- The venue and its capabilities are compile-time constants. All settlement
and payment handlers come from the corresponding earlier release. -/
@[inline] def dispatch (net : Net) (native dlmm instant : Bool)
    (finish lock : AccountView → UInt64 → UInt64 → UInt64 → Ptr → SolanaM Unit) (input : Ptr) : SolanaM Unit := do
  if native then AmmV2.admission input
  let (n, a0, ix, id) ← Input.parseIxOnly input
  SolanaM.require (ix.len > 0 && n > 0) Err.invalidInstructionData
  AccountView.requireNonDup a0
  let op ← loadU8 ix.ptr 0
  let base := accountsOf net.venue op
  if op <= 1 then start net native dlmm instant a0 n ix.ptr ix.len op id
  else if op == 4 then
    if !native && !dlmm then SolanaM.require (n == base || n == base + 5) Err.notEnoughAccountKeys
    finish a0 n ix.ptr ix.len id
  else if dlmm && (op == 12 || op == 13) then
    SolanaM.require (ix.len == 1 && n == 18) Err.invalidInstructionData
    Dlmm.manage a0 id (op == 13)
  else
    let hooks := native && (op == 5 || op == 6 || op == 9 || op == 10)
    SolanaM.require (base > 0 && n >= base && n - base <= (if hooks then Creator.maxExtras else 0)) Err.notEnoughAccountKeys
    if op == 11 then lock a0 n ix.ptr ix.len id
    else
      let a1 ← nextDistinct a0
      let a2 ← nextDistinct a1
      if op == 2 || op == 3 then
        SolanaM.require (ix.len == 9) Err.invalidInstructionData
        checkLaunch a0 id
        let limited := (← Capped.readCap a0.dataPtr) != 0
        let amount ← loadU64 ix.ptr 1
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
      else
        SolanaM.require (ix.len == 1) Err.invalidInstructionData
        let extra ← if native then Creator.skipN a0 base else pure 0
        let count := n - base
        if op == 7 then refundSol a0 a1 a2 id
        else
          let a3 ← nextDistinct a2
          let a4 ← nextDistinct a3
          let a5 ← nextDistinct a4
          if op == 10 then
            if native then Creator.customTeamClaim a0 a1 a2 a3 a4 a5 id extra count
            else teamClaim a0 a1 a2 a3 a4 a5 id
          else
            let a6 ← nextDistinct a5
            if op == 9 then
              if native then Creator.customReclaim a0 a1 a2 a3 a4 a5 a6 id extra count
              else reclaim a0 a1 a2 a3 a4 a5 a6 id
            else
              let a7 ← nextDistinct a6
              if op == 5 then
                if native then Creator.customClaimSol a0 a1 a2 a3 a4 a5 a6 a7 id extra count
                else claimSol a0 a1 a2 a3 a4 a5 a6 a7 id
              else if op == 8 then
                requireKeyIs a5 net.usdc E.wrongQuote
                refundUsdc a0 a1 a2 a3 a4 a5 a6 a7 id
              else
                SolanaM.require (op == 6) Err.invalidInstructionData
                let a8 ← nextDistinct a7
                let a9 ← nextDistinct a8
                let a10 ← nextDistinct a9
                let c11 ← AccountView.nextCursor a10
                let a11 ← programSlot c11 a7 7
                requireKeyIs a10 net.usdc E.wrongQuote
                if native then Creator.customClaimUsdc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 id extra count
                else claimUsdc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 id

def entrypointCreator (input : Ptr) : SolanaM Unit :=
  dispatch (Scheduled.network AmmV2.venue AmmV2.program) true false false nativeFinish noLockLp input
def entrypointCpmm (input : Ptr) : SolanaM Unit :=
  dispatch (Scheduled.network 2 Keys.cpmmMain) false false false Scheduled.finCpmm Scheduled.lockCpmm input
def entrypointDamm (input : Ptr) : SolanaM Unit :=
  dispatch (Scheduled.network 3 Keys.damm) false false false Scheduled.finDamm noLockLp input
def entrypointDlmm (input : Ptr) : SolanaM Unit :=
  dispatch Dlmm.net false true false Dlmm.settle noLockLp input

end LeanLaunch.Split
