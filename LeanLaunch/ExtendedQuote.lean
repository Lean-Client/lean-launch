import LeanLaunch.Quote

/-!
# Token-2022 quote hooks and transfer fees for Lean AMM v2

Separate entrypoint. The instant clock, 744-byte launch record, receipt
layout, sold token options, quote vault binding and fee recipients are
unchanged. Only spendable units are credited. Outgoing obligations are
gross debits, including any withheld fee at the destination. An issuer
may change a fee or freeze an account, and a hook can reject transfers.
Neither extension liveness nor the hook's own policy is guaranteed.
-/

open LeanSVM Kit LeanSVM.CPI LeanSVM.Math
namespace LeanLaunch.ExtendedQuote

/-- No permanent delegate, close authority or other balance-changing
extension. The standard mint authority and freeze authority can be retained. -/
@[inline] def mintTag (tag : UInt16) (size : UInt64) : Bool :=
  (tag == 1 && size == 108) || (tag == 14 && size == 64) ||
  (tag == 18 && size == 64) || (tag == 19 && size >= 80)

@[inline] def accountTag (tag : UInt16) (size : UInt64) : Bool :=
  (tag == 2 && size == 8) || (tag == 7 && size == 0) || (tag == 15 && size == 1)

/-- Lengths and spacing are checked before reading any TLV body. Each tag
appears at most once. The mint metadata must refer to this mint. -/
def extensions (a : AccountView) (isMint : UInt8) (len off seen fuel : UInt64) : SolanaM Unit := do
  let d := a.dataPtr
  if ← Quote2022.complete d len off then return ()
  if h : fuel = 0 then
    SolanaM.fail E.wrongQuote
  else
    SolanaM.require (off <= len && len - off >= 4) E.wrongQuote
    let tag ← loadU16 d off
    let size := (← loadU16 d (off + 2)).toUInt64
    SolanaM.require (size <= len - off - 4 &&
      (if isMint != 0 then mintTag tag size else accountTag tag size)) E.wrongQuote
    let bit := (1 : UInt64) <<< tag.toUInt64
    SolanaM.require (seen &&& bit == 0) E.wrongQuote
    if tag == 19 then requireKey a (d + off + 36) E.wrongQuote
    if tag == 15 then SolanaM.require ((← loadU8 d (off + 4)) == 0) E.wrongQuote
    extensions a isMint len (off + 4 + size) (seen ||| bit) (fuel - 1)
termination_by fuel.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < fuel.toNat := by
    have hne : fuel.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (fuel - 1).toNat < fuel.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

@[noinline] def mint (m : AccountView) : SolanaM Unit := do
  let len ← AccountView.dataLen m
  SolanaM.require ((← tokenKind m.ownerPtr) == 2 && len >= 82) E.wrongQuote
  SolanaM.require ((← AccountView.readDataU8 m 45) == 1 &&
    (← AccountView.readDataU32 m 0) <= 1 && (← AccountView.readDataU32 m 46) <= 1 &&
    !(← keyIs m.keyPtr Keys.nativeMint) && !(← keyIs m.keyPtr Quote2022.nativeMint)) E.wrongQuote
  if len != 82 then
    SolanaM.require (len >= 170 && len != 355) E.wrongQuote
    let d := m.dataPtr
    SolanaM.require ((← loadU8 d 165) == 1 && (← keyIs (d+82) (0,0,0,0)) &&
      (← keyIs (d+114) (0,0,0,0)) && (← keyIs (d+133) (0,0,0,0))) E.wrongQuote
    extensions m 1 len 166 0 4

@[noinline] def token (a m : AccountView) : SolanaM Unit := do
  requireOwner a m.ownerPtr E.wrongQuote
  let len ← AccountView.dataLen a
  if len != 165 then
    SolanaM.require (len >= 166 && len <= 187) E.wrongQuote
    SolanaM.require ((← AccountView.readDataU8 a 165) == 2) E.wrongQuote
    extensions a 0 len 166 0 3
  requireKey m a.dataPtr E.wrongQuote
  SolanaM.require ((← AccountView.readDataU8 a 108) == 1 &&
    (← AccountView.readDataU32 a 109) == 0) E.wrongQuote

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
  Quote2022.exclusive vault
  SolanaM.require (!(← pubkeyEq m.keyPtr (d + lMint)) &&
    (← AccountView.readDataU8 m 44) == (← loadU8 d lQDec)) E.wrongQuote
  let b ← stackAlloc 72
  storeU32 b 4 tagAuth
  copyKey (b+8) launch.keyPtr
  derive (b+4) 36 (d+lBump) id (b+40)
  SolanaM.require (← pubkeyEq (vault.dataPtr+32) (b+40)) E.badVault

@[noinline] def recipients (treasury buyback m : AccountView) : SolanaM Unit := do
  token treasury m
  token buyback m
  Quote2022.exclusive treasury
  Quote2022.exclusive buyback
  SolanaM.require ((← keyIs (treasury.dataPtr+32) Keys.treasuryMain) &&
    (← keyIs (buyback.dataPtr+32) Keys.buybackMain)) E.venue

/-- Resolve hook accounts before the first CPI. A hook can resize one
of its accounts, invalidating a subsequent walk of serialized lengths.
Only duplicates of earlier extras are allowed. Core accounts never
become writable hook extras, and an extra never receives signer rights. -/
def snapshot (cur base out i n : UInt64) : SolanaM Unit := do
  if h : n = 0 then
    return ()
  else
    let dup ← rawLoadU8 cur
    let a ← if dup == ABI.nonDupMarker then pure cur else do
        SolanaM.require (dup.toUInt64 >= base && dup.toUInt64 < base + i) Err.invalidAccountData
        loadU64 out (8 * (dup.toUInt64 - base))
    storeU64 out (8 * i) a
    snapshot (← AccountView.nextCursor cur) base out (i + 1) (n - 1)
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

def appendExtras (metas infos i src n : UInt64) : SolanaM Unit := do
  if h : n = 0 then
    return ()
  else
    let acc ← loadU64 src 0
    put metas infos i acc (← rawLoadU8 (acc + ABI.accIsWritableOffset)) 0
    appendExtras metas infos (i + 1) (src + 8) (n - 1)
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

/-- Destination must increase by the gross amount when counting withheld
fees. The spendable increase must meet the caller's minimum. -/
@[noinline] def received (before after total0 total1 amount floor : UInt64) : SolanaM UInt64 := do
  SolanaM.require (rose total1 total0 amount && before <= after) E.moved
  let net := after - before
  SolanaM.require (floor <= net && net <= amount) E.moved
  return net

/-- Signed TransferChecked. Skip zero legs so hooks need not support them.
Destination amounts and the source debit are checked per transfer. -/
@[noinline] def pay (prog src m dst auth launch : AccountView) (amount : UInt64) (dec : UInt8)
    (extra count floor : UInt64) : SolanaM Unit := do
  SolanaM.require (count <= Creator.maxExtras) Err.notEnoughAccountKeys
  if amount == 0 then
    SolanaM.require (count == 0) Err.notEnoughAccountKeys
  else
    let src0 ← AccountView.readDataU64 src 64
    let dst0 ← AccountView.readDataU64 dst 64
    let total ← Creator.gross dst
    let buf ← stackAlloc 992
    let metas := buf + 40
    let infos := buf + 232
    let data := buf + 904
    storeU8 data 0 12
    storeU64 data 1 amount
    storeU8 data 9 dec
    put metas infos 0 src 1 0
    put metas infos 1 m 0 0
    put metas infos 2 dst 1 0
    put metas infos 3 auth 0 1
    appendExtras metas infos 4 extra count
    invokeAuth buf prog metas infos (4 + count) data 10 (buf + 920) launch.keyPtr (← loadU8 launch.dataPtr lBump)
    requireBalance src (← checkedSub64 src0 amount E.moved)
    let _ ← received dst0 (← AccountView.readDataU64 dst 64) total (← Creator.gross dst) amount floor

/-- Contributions are gross requests with a minimum spendable credit.
Do not silently debit a full transfer while recording a clipped amount. -/
@[noinline] def contribute (launch receipt contributor src vault m spl : AccountView)
    (id amount floor extra count : UInt64) : SolanaM Unit := do
  bound launch vault m id
  Quote2022.program m spl
  token src m
  requireSigner contributor
  checkOwnedBy src contributor.keyPtr E.wrongDest
  let d := launch.dataPtr
  notVault src d
  notVault contributor d
  notVault m d
  notVault spl d
  SolanaM.require (floor > 0 && amount >= floor) E.tooSmall
  let src0 ← AccountView.readDataU64 src 64
  let vault0 ← AccountView.readDataU64 vault 64
  let total ← Creator.gross vault
  Creator.transferX spl src m vault contributor amount (← loadU8 d lQDec) extra launch count 0 0
  requireBalance src (← checkedSub64 src0 amount E.moved)
  let net ← received vault0 (← AccountView.readDataU64 vault 64) total (← Creator.gross vault) amount floor
  let taken ← if (← Capped.readCap d) != 0 then
      Creator.recordLimited launch receipt contributor id 1 net 1
    else do
      let taken ← contributeChecks launch id 1 net 1
      record launch receipt contributor id taken
      pure taken
  SolanaM.require (taken == net) E.full
  bound launch vault m id

/-- Byte 1 of Claim reserves bit 7 for an explicit opt-in. The
remaining seven bits are the actual sold hook count, still bounded by 8. -/
@[inline] def claimCount (flags : UInt8) : UInt64 := (flags &&& 0x7f).toUInt64

/-- A signing wallet alone does not opt in to a fully withheld excess. -/
@[inline] def excessFloor (flags : UInt8) (signed : Bool) (old new : UInt64) : UInt64 :=
  if (flags &&& 0x80) != 0 && signed && new > old then 0 else 1

@[noinline] def claim (launch receipt owner dest vault sold auth tp qDest qVault qMint qp : AccountView)
    (id extra soldCount quoteCount : Ptr) (flags : UInt8) : SolanaM Unit := do
  let (amount, back) ← claimChecks launch receipt owner dest vault sold tp id 1
  let d := launch.dataPtr
  requireKey qVault (d + lQVault) E.badVault
  Quote2022.program qMint qp
  if back == 0 then
    -- Quote issuer cannot block a settled sold-only claim. Only verify
    -- the recorded vault, mint and program, as in the quote family.
    SolanaM.require (quoteCount == 0) Err.notEnoughAccountKeys
    requireOwner qVault qp.keyPtr E.wrongQuote
    SolanaM.require ((← AccountView.dataLen qVault) >= 165) E.badVault
    requireKey qMint qVault.dataPtr E.wrongQuote
  else
    bound launch qVault qMint id
    token qDest qMint
    checkCustody qVault auth
    checkOwnedBy qDest owner.keyPtr E.wrongDest
  checkCustody vault auth
  let ow ← checkedAdd64 (← AccountView.lamports owner) (← AccountView.lamports receipt)
  settle d receipt amount back
  let dest0 ← AccountView.readDataU64 dest 64
  pay tp vault sold dest auth launch amount (← loadU8 d lDec) extra soldCount 0
  if back != 0 then
    -- A one-unit excess can be entirely withheld by the mint. Allow
    -- that outcome only for the signing owner receiving spendable tokens.
    let floor := excessFloor flags (← AccountView.isSigner owner) dest0 (← AccountView.readDataU64 dest 64)
    pay qp qVault qMint qDest auth launch back (← loadU8 d lQDec) (extra + 8 * soldCount) quoteCount floor
    checkCustody qVault auth
    bound launch qVault qMint id
  moveLamports receipt owner (← AccountView.lamports receipt)
  requireLamports owner ow
  checkCustody vault auth

@[noinline] def refund (launch receipt owner qDest vault m auth spl : AccountView)
    (id extra count : Ptr) : SolanaM Unit := do
  let amount ← refundChecks launch receipt owner id 1
  bound launch vault m id
  token qDest m
  Quote2022.program m spl
  let d := launch.dataPtr
  checkCustody vault auth
  checkOwnedBy qDest owner.keyPtr E.wrongDest
  notVault qDest d
  notVault owner d
  notVault m d
  notVault auth d
  notVault spl d
  let ow ← checkedAdd64 (← AccountView.lamports owner) (← AccountView.lamports receipt)
  settle d receipt 0 amount
  pay spl vault m qDest auth launch amount (← loadU8 d lQDec) extra count 1
  moveLamports receipt owner (← AccountView.lamports receipt)
  requireLamports owner ow
  checkCustody vault auth
  bound launch vault m id

@[noinline] def start (a0 : AccountView) (n ix len id : UInt64) : SolanaM Unit := do
  let net := Scheduled.network AmmV2.venue AmmV2.program
  SolanaM.require (len == 304 || len == 312 || len == 314) Err.invalidInstructionData
  let none ← keyIs (ix + 100) (0, 0, 0, 0)
  let core : UInt64 := if none then 10 else 12
  SolanaM.require (n >= core && n - core <= Creator.maxExtras) Err.notEnoughAccountKeys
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
  mint a9
  token a8 a9
  requireDistinct a4 a9 E.wrongQuote
  let (pp, pd) ← announceProto core 10 a0 a9 ix
  let extra ← Creator.skipN a0 core
  let checked ← stackAlloc 64
  snapshot extra core checked 0 (n - core)
  Split.begin true true ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩ a8 a9 pp pd a0
    1 net.notice net.window AmmV2.venue id ix extra (n - core) true true
  bound a0 a8 a9 id
  requireBalance a8 0
  Quote.liquidity a0.dataPtr AmmV2.venue false
  if len != 304 then Creator.setLimit a0.dataPtr ix len 1

/- AMM slot 12 handles the SPL position NFT. Slot 14 is the quote
program. The two can differ without changing the AMM configuration. -/
open Creator in
@[inline] def openPool (quoteProgram : AccountView) (a : FinAccs) (v : AmmV2.Pool) (o : Offer) (bump : UInt8) (extra countA countB : UInt64) : SolanaM Unit := do
  -- 40 header, 31 metas, 31 infos, 96 data and 72 signer bytes.
  let count := countA + countB
  let buf ← stackAlloc 2440
  let metas := buf + 40
  let infos := buf + 536
  let data := buf + 2272
  zeroWords data 0 12
  storeU8 data 1 bump
  SolanaM.require (countA <= maxExtras && countB <= maxExtras) Err.notEnoughAccountKeys
  storeU8 data 6 countA.toUInt8
  storeU8 data 7 countB.toUInt8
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
  put metas infos 14 quoteProgram 0 0
  appendExtras metas infos 15 extra count
  invokeAuth buf a.venueProg metas infos (15 + count) data 96 (buf + 2368) a.launch.keyPtr (← loadU8 a.launch.dataPtr lBump)

/- AMM reserves are spendable vault balances. Both vaults must
also account for their entire gross allocations, including withheld fees. -/
open Creator in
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
  let net ← AccountView.readDataU64 v.vaultB 64
  SolanaM.require (received > 0 && net > 0 && (← loadU64 d 176) == received && (← loadU64 d 184) == net) E.badPool
  checkCustody v.vaultA v.auth
  checkCustody v.vaultB v.auth
  SolanaM.require ((← gross v.vaultA) == o.tokens &&
    (← gross v.vaultB) == o.quote) E.moved
  let perm := if locked then liq else 0
  SolanaM.require (liq >= 1000 && (← loadU64 d 208) == liq && (← loadU64 d 216) == perm &&
    (← loadU64 d 384) == 1 && (← loadU64 q 72) == liq - perm && (← loadU64 q 80) == perm &&
    (← loadU64 q 88) == 0) E.notLocked

/-- The six ordered lists are sold-to-pool, quote-to-pool, sold-to-protocol,
quote-to-protocol, treasury and buyback. Counts are bytes 2 through 7. -/
@[noinline] def leg (ix i : UInt64) : SolanaM UInt64 := do
  let n := (← loadU8 ix i).toUInt64
  SolanaM.require (n <= Creator.maxExtras) Err.notEnoughAccountKeys
  return n

@[inline] def finish (a : FinAccs) (p : ProtoAccs) (o : Offer) (qp : AccountView)
    (ix afterPool gross0 pquote0 treasury0 buyback0 : UInt64) : SolanaM Unit := do
  let d := a.launch.dataPtr
  let bump ← loadU8 d lBump
  let used ← loadU64 d lUsed
  let dec ← declared d
  let ptoks ← loadU64 d lProtoTok
  let qdec ← loadU8 d lQDec
  let nS ← leg ix 4
  let nQ ← leg ix 5
  let nT ← leg ix 6
  let nB ← leg ix 7
  if dec then
    token p.quote a.quoteMint
    pay a.tokProg a.vault a.mint p.tok a.auth a.launch ptoks (← loadU8 d lDec) afterPool nS 0
    pay qp a.quoteSrc a.quoteMint p.quote a.auth a.launch o.proto qdec (afterPool + 8 * nS) nQ 0
    if (← loadU8 d lMintMode) == 1 then
      setMintAuthoritySigned a.tokProg a.mint a.auth (d + lDest) a.launch.keyPtr bump
  let fees := afterPool + 8 * (nS + nQ)
  -- Small fee allocations can be fully withheld by Token-2022.
  pay qp a.quoteSrc a.quoteMint a.treasury a.auth a.launch (treasuryCut used) qdec fees nT 0
  pay qp a.quoteSrc a.quoteMint a.buyback a.auth a.launch (buybackCut used) qdec (fees + 8 * nT) nB 0
  let rest ← AccountView.lamports a.auth
  if rest != 0 then transferSigned a.sysProg a.auth a.finalizer a.launch rest bump
  let vTaken ← checkedSub64 o.vault0 (← AccountView.readDataU64 a.vault 64) E.remainder
  let protoTaken := if dec then ptoks else 0
  SolanaM.require (protoTaken <= vTaken && vTaken - protoTaken == o.tokens) E.remainder
  let pPaid ← checkedSub64 o.purse0 (← AccountView.readDataU64 a.quoteSrc 64) E.remainder
  SolanaM.require (pPaid == used) E.remainder
  SolanaM.require (rose (← Creator.gross a.treasury) treasury0 (treasuryCut used) &&
    rose (← Creator.gross a.buyback) buyback0 (buybackCut used)) E.moved
  if dec then
    SolanaM.require (rose (← Creator.gross p.tok) gross0 ptoks &&
      rose (← Creator.gross p.quote) pquote0 o.proto) E.moved
    if (← loadU8 d lMintMode) == 1 then
      SolanaM.require ((← AccountView.readDataU32 a.mint 0) == 1) E.moved
      SolanaM.require (← pubkeyEq (a.mint.dataPtr + 4) (d + lDest)) E.moved
  let needed ← checkedAdd64 (← loadU64 d lPresale) (← loadU64 d lTeamAmt)
  let remaining ← checkedSub64 (← loadU64 d lRaised) used E.remainder
  SolanaM.require ((← AccountView.readDataU64 a.vault 64) >= needed &&
    (← AccountView.readDataU64 a.quoteSrc 64) >= remaining) E.badVault
  checkCustody a.vault a.auth
  checkCustody a.quoteSrc a.auth

open Creator in
@[noinline] def nativePool (launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
    venueProg pool ammAuth vaultA vaultB position nft receipt lpDest lpOut pd clock quoteProgram pprog pdata pdest ptok pquote : AccountView)
    (progId ix extra : Ptr) : SolanaM Unit := do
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
  let treasury0 ← gross a.treasury
  let buyback0 ← gross a.buyback
  let pquote0 ← if (← declared launch.dataPtr) then gross p.quote else pure 0
  SolanaM.require ((← gross v.vaultB) == 0) E.badVault
  let soldPool ← leg ix 2
  let quotePool ← leg ix 3
  openPool quoteProgram a v o (← loadU8 ix 1) extra soldPool quotePool
  let liq ← AccountView.readDataU64 pool 208
  let locked := (← lpLock launch.dataPtr) == 0
  if locked then AmmV2.lockAll a v liq
  let bump ← loadU8 launch.dataPtr lBump
  paySigned spl receipt nft lpOut auth 1 0 launch.keyPtr bump
  SolanaM.require ((← AccountView.readDataU64 receipt 64) == 0) E.notLocked
  closeSigned spl receipt finalizer auth launch.keyPtr bump
  copyKey (launch.dataPtr + lConfig) position.keyPtr
  copyKey (launch.dataPtr + lLpKey) nft.keyPtr
  finish a p o quoteProgram ix (extra + 8 * (soldPool + quotePool)) gross0 pquote0 treasury0 buyback0
  confirmPool a v o liq locked
  token vaultB quoteMint
  SolanaM.require ((← AccountView.readDataU32 nft 0) == 0 && (← AccountView.readDataU64 nft 36) == 1 &&
    (← AccountView.readDataU32 nft 46) == 0 && (← AccountView.lamports receipt) == 0 &&
    (← AccountView.readDataU64 lpOut 64) == 1) E.notLocked
  checkOut a l nft
  checkCustody lpOut lpDest

@[noinline] def settleVenue (a0 : AccountView) (n ix len id extra : UInt64) : SolanaM Unit := do
  Scheduled.onSchedule a0 id
  SolanaM.require (len == 8) Err.invalidInstructionData
  let proto ← declared a0.dataPtr
  let base : UInt64 := if proto then 30 else 25
  let np := (← leg ix 4) + (← leg ix 5)
  let total := (← leg ix 2) + (← leg ix 3) + np + (← leg ix 6) + (← leg ix 7)
  SolanaM.require ((proto || np == 0) && n == base + total) Err.notEnoughAccountKeys
  snapshot (← Creator.skipN a0 base) base extra 0 total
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
  requireKeyIs a12 AmmV2.program E.venue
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
  let a20 ← lpDestSlot c20 a1
  let a21 ← nextDistinct c20
  let a22 ← nextDistinct a21
  let a23 ← nextDistinct a22
  let tail ← AccountView.nextCursor a23
  let qp ← programSlot tail a5 5
  Quote2022.program a7 qp
  if proto then
    let (p0,p1,p2,p3,p4) ← protoWalk tail a20 20
    nativePool a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 qp p0 p1 p2 p3 p4 id ix extra
  else
    nativePool a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 qp a0 a0 a0 a0 a0 id ix extra
  bound a0 a6 a7 id
  recipients a10 a11 a7

/-- Only the token-denominated operations are available. The extension
family has its own program id and never accepts prior release records. -/
def entrypointCreator (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, id) ← Input.parseIxOnly input
  SolanaM.require (ix.len > 0 && n > 0) Err.invalidInstructionData
  AccountView.requireNonDup a0
  let op ← loadU8 ix.ptr 0
  if op == 1 then start a0 n ix.ptr ix.len id
  else if op == 4 then settleVenue a0 n ix.ptr ix.len id (← stackAlloc 384)
  else
    SolanaM.require (op == 3 || op == 6 || op == 8 || op == 9 || op == 10) Err.invalidInstructionData
    let base := accountsOf AmmV2.venue op
    SolanaM.require (ix.len == (if op == 3 then 17 else if op == 6 then 2 else 1)) Err.invalidInstructionData
    let flags ← if op == 6 then loadU8 ix.ptr 1 else pure 0
    let sold := claimCount flags
    SolanaM.require (sold <= Creator.maxExtras) Err.notEnoughAccountKeys
    SolanaM.require (n >= base + sold && n - base - sold <= Creator.maxExtras) Err.notEnoughAccountKeys
    let count := n - base
    let cur ← Creator.skipN a0 base
    let extra ← stackAlloc 128
    snapshot cur base extra 0 count
    let a1 ← nextDistinct a0
    let a2 ← nextDistinct a1
    let a3 ← nextDistinct a2
    let a4 ← nextDistinct a3
    let a5 ← nextDistinct a4
    if op == 10 then Creator.customTeamClaim a0 a1 a2 a3 a4 a5 id cur count
    else
      let a6 ← nextDistinct a5
      if op == 3 then
        contribute a0 a1 a2 a3 a4 a5 a6 id (← loadU64 ix.ptr 1) (← loadU64 ix.ptr 9) cur count
      else if op == 9 then Creator.customReclaim a0 a1 a2 a3 a4 a5 a6 id cur count
      else
        let a7 ← nextDistinct a6
        if op == 8 then refund a0 a1 a2 a3 a4 a5 a6 a7 id extra count
        else
          let a8 ← nextDistinct a7
          let a9 ← nextDistinct a8
          let a10 ← nextDistinct a9
          let a11 ← programSlot (← AccountView.nextCursor a10) a7 7
          claim a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 id extra sold (count - sold) flags

end LeanLaunch.ExtendedQuote
