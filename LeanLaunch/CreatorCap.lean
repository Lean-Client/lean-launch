import LeanLaunch.Capped

/-!
Optional percentage cap on one wallet's cumulative gross deposits. The basis is the
larger of the soft cap and the amount already raised BEFORE this instruction. This gives
no credit for the wallet's own pending deposit. Mode zero retains the original fixed
amount ABI. The wallet receipt identity and clipping at a global hard cap are unchanged.
-/

open LeanSVM Kit LeanSVM.CPI LeanSVM.Math
namespace LeanLaunch.Creator

abbrev lWalletBps : UInt64 := 14

@[inline] def capBasis (soft raised : UInt64) : UInt64 := if raised > soft then raised else soft

@[noinline] def setLimit (d ix len minimum : UInt64) : SolanaM Unit := do
  if len == 312 then
    let limit ← Capped.checkLimit ix minimum
    Capped.writeCap d limit
  else
    SolanaM.require (len == 314 && (← loadU64 ix 304) == 0) E.badParams
    let bps ← loadU16 ix 312
    SolanaM.require (bps > 0 && bps <= 10000) E.badParams
    let opening ← mulDiv64 (← loadU64 d lSoft) bps.toUInt64 10000
    SolanaM.require (opening > 0) E.badParams
    storeU16 d lWalletBps bps
    Capped.writeCap d opening

/-- Record the actual gross deposit before any later pro-rata refunds. The same
writable account serializes a wallet's deposits, even within one transaction. -/
@[noinline] def recordLimited (launch receipt contributor : AccountView) (progId : Ptr)
    (q : UInt8) (requested minimum : UInt64) : SolanaM UInt64 := do
  checkLaunch launch progId
  checkReceiptAccount receipt progId
  requireSigner contributor
  Capped.requireReceiptAddress launch.keyPtr contributor.keyPtr progId receipt.keyPtr
  let d := launch.dataPtr
  let opening ← Capped.readCap d
  let bps := (← loadU16 d lWalletBps).toUInt64
  let limit ← if bps == 0 then do
      SolanaM.require (Capped.validLimit minimum (← loadU64 d lHard) opening) E.badLaunch
      pure opening
    else do
      SolanaM.require (bps <= 10000 && opening > 0) E.badLaunch
      mulDiv64 (capBasis (← loadU64 d lSoft) (← loadU64 d lRaised)) bps 10000
  let floor := if opening < minimum then opening else minimum
  let isNew := (← AccountView.readDataU64 receipt 0) == 0
  if !isNew then checkReceipt receipt launch contributor progId
  let old ← if isNew then pure 0 else AccountView.readDataU64 receipt rAmount
  SolanaM.require (old < limit) Capped.walletFull
  let taken ← contributeChecks launch progId q requested (Capped.requestMinimum floor (limit - old) requested)
  SolanaM.require (Capped.allowed limit old taken) Capped.walletFull
  let amount' ← checkedAdd64 old taken
  let raised' ← checkedAdd64 (← loadU64 d lRaised) taken
  let open' ← checkedAdd64 (← loadU64 d lOpen) (if isNew then 1 else 0)
  storeU64 d lRaised raised'
  storeU64 d lOpen open'
  let r := receipt.dataPtr
  storeU64 r 0 receiptMagic
  copyKey (r + rLaunch) launch.keyPtr
  copyKey (r + rOwner) contributor.keyPtr
  storeU64 r rAmount amount'
  return taken

@[noinline] def limitedSol (launch receipt contributor sysProg : AccountView) (progId : Ptr) (amount : UInt64) :
    SolanaM Unit := do
  let amount ← recordLimited launch receipt contributor progId 0 amount minSol
  checkSystemProg sysProg
  notVault contributor launch.dataPtr
  notVault sysProg launch.dataPtr
  let before ← AccountView.lamports launch
  systemTransfer sysProg contributor launch amount
  SolanaM.require ((← AccountView.lamports launch) == (← checkedAdd64 before amount)) E.moved

@[noinline] def limitedUsdc (launch receipt contributor src quoteVault usdc tokProg : AccountView) (progId : Ptr)
    (amount : UInt64) : SolanaM Unit := do
  let amount ← recordLimited launch receipt contributor progId 1 amount minUsdc
  let d := launch.dataPtr
  requireKey quoteVault (d + lQVault) E.badLaunch
  SolanaM.require ((← tokenKind tokProg.keyPtr) == 1) Err.incorrectProgramId
  checkOwnedBy src contributor.keyPtr E.wrongDest
  notVault src d
  notVault contributor d
  notVault usdc d
  notVault tokProg d
  let holder ← AccountView.readDataU64 quoteVault 32
  let h1 ← AccountView.readDataU64 quoteVault 40
  let h2 ← AccountView.readDataU64 quoteVault 48
  let h3 ← AccountView.readDataU64 quoteVault 56
  take tokProg src usdc quoteVault contributor amount (← loadU8 d lQDec)
  -- the quote vault keeps its holder, with no delegate and no close authority
  SolanaM.require (← keyIs (quoteVault.dataPtr + 32) (holder, h1, h2, h3)) E.badVault
  SolanaM.require ((← AccountView.readDataU32 quoteVault 72) == 0 && (← AccountView.readDataU32 quoteVault 129) == 0)
    E.badVault

end LeanLaunch.Creator
