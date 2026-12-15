import LeanLaunch.Instant

/-!
# Lean AMM v2 quote transfers through Token-2022

Only the creator entrypoint may select this path. Transfer behavior must
be ordinary. Allow the two display-only mint extensions and no account
extension except ImmutableOwner. Require exact source and destination
deltas. SPL Token remains responsible for the liquidity position NFT.
-/

open LeanSVM Kit LeanSVM.CPI LeanSVM.Math
namespace LeanLaunch.Quote2022

/-- Token-2022's wrapped native mint, 9pan9bMn5HatX4EJdBwg9VgCa7Uz5HL8N1m5D3NdXejP. -/
abbrev nativeMint : Keys.W := (0xb8e65fde9ffc0d83, 0x8a1ee976a4047caa, 0x19fa90ad4a26bbc6, 0x5e5b3e5cd849dfc9)

/-- Read one complete TLV entry. The only callers start at byte 166 or
immediately after a bounds-checked u16 length. Metadata must name this mint. -/
@[noinline] def entry (m : AccountView) (len off : UInt64) : SolanaM (UInt64 × UInt16) := do
  SolanaM.require (off <= len && len - off >= 4) E.wrongQuote
  let tag ← loadU16 m.dataPtr off
  let size := (← loadU16 m.dataPtr (off + 2)).toUInt64
  SolanaM.require (size <= len - off - 4 &&
    ((tag == 18 && size == 64) || (tag == 19 && size >= 80))) E.wrongQuote
  if tag == 19 then requireKey m (m.dataPtr + off + 36) E.wrongQuote
  return (off + 4 + size, tag)

/-- Token-2022 pads a 355-byte account by two bytes to avoid the multisig
layout. Reject any other trailing bytes, including unused extension space. -/
@[noinline] def complete (d len off : UInt64) : SolanaM Bool := do
  if len == off then return true
  if off == 355 && len == 357 then return (← loadU16 d off) == 0
  return false

@[noinline] def mint (m : AccountView) : SolanaM Unit := do
  let len ← AccountView.dataLen m
  SolanaM.require ((← tokenKind m.ownerPtr) == 2 && len >= 82) E.wrongQuote
  SolanaM.require ((← AccountView.readDataU8 m 45) == 1 &&
    (← AccountView.readDataU32 m 0) <= 1 && (← AccountView.readDataU32 m 46) <= 1 &&
    !(← keyIs m.keyPtr Keys.nativeMint) && !(← keyIs m.keyPtr nativeMint)) E.wrongQuote
  if len != 82 then
    SolanaM.require (len >= 170 && len != 355) E.wrongQuote
    let d := m.dataPtr
    SolanaM.require ((← loadU8 d 165) == 1 && (← keyIs (d+82) (0,0,0,0)) &&
      (← keyIs (d+114) (0,0,0,0)) && (← keyIs (d+133) (0,0,0,0))) E.wrongQuote
    let (next, first) ← entry m len 166
    if !(← complete d len next) then
      let (stop, second) ← entry m len next
      SolanaM.require (first != second && (← complete d len stop)) E.wrongQuote

@[noinline] def token (a m : AccountView) : SolanaM Unit := do
  requireOwner a m.ownerPtr E.wrongQuote
  let len ← AccountView.dataLen a
  if len != 165 then
    SolanaM.require (len == 170) E.wrongQuote
    SolanaM.require ((← AccountView.readDataU8 a 165) == 2 &&
      (← AccountView.readDataU32 a 166) == 7) E.wrongQuote
  requireKey m a.dataPtr E.wrongQuote
  SolanaM.require ((← AccountView.readDataU8 a 108) == 1 &&
    (← AccountView.readDataU32 a 109) == 0) E.wrongQuote

@[noinline] def nativeInstant (launch launcher src vault saleMint auth tp team qv qm pp pd : AccountView)
    (notice window : UInt64) (id ix extra count : Ptr) : SolanaM Unit := do
  mint qm
  token qv qm
  Split.begin true true ⟨launch, launcher, src, vault, saleMint, auth, tp, team⟩ qv qm pp pd launch
    1 notice window AmmV2.venue id ix extra count true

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

/-- The account slot must resolve to the program that actually owns
the already-validated Token-2022 mint. -/
@[inline] def program (m tp : AccountView) : SolanaM Unit := do
  requireOwner m tp.keyPtr Err.incorrectProgramId
  SolanaM.require ((← tokenKind tp.keyPtr) == 2) Err.incorrectProgramId

@[noinline] def recipients (treasury buyback m : AccountView) : SolanaM Unit := do
  token treasury m
  token buyback m
  exclusive treasury
  exclusive buyback
  SolanaM.require ((← keyIs (treasury.dataPtr+32) Keys.treasuryMain) &&
    (← keyIs (buyback.dataPtr+32) Keys.buybackMain)) E.venue

@[noinline] def contribute (launch receipt contributor src vault m spl : AccountView) (id amount : UInt64) :
    SolanaM Unit := do
  bound launch vault m id
  program m spl
  token src m
  checkOwnedBy src contributor.keyPtr E.wrongDest
  let d := launch.dataPtr
  notVault src d
  notVault contributor d
  notVault m d
  notVault spl d
  let taken ← if (← Capped.readCap d) != 0 then
      Creator.recordLimited launch receipt contributor id 1 amount 1
    else do
      let taken ← contributeChecks launch id 1 amount 1
      record launch receipt contributor id taken
      pure taken
  take spl src m vault contributor taken (← loadU8 d lQDec)
  bound launch vault m id

@[noinline] def claim (launch receipt owner dest vault mint auth tokProg qDest quoteVault quoteMint spl : AccountView)
    (progId extra count : Ptr) : SolanaM Unit := do
  let (tok, back) ← claimChecks launch receipt owner dest vault mint tokProg progId 1
  bound launch quoteVault quoteMint progId
  token qDest quoteMint
  program quoteMint spl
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
  Creator.payToken tokProg vault mint dest auth launch tok extra count
  paySigned spl quoteVault quoteMint qDest auth back (← loadU8 d lQDec) launch.keyPtr (← loadU8 d lBump)
  moveLamports receipt owner (← AccountView.lamports receipt)
  requireBalance vault vw
  requireBalance quoteVault qw
  requireBalance qDest qdw
  requireLamports owner ow
  checkCustody vault auth
  checkCustody quoteVault auth
  bound launch quoteVault quoteMint progId

@[noinline] def refund (launch receipt owner qDest quoteVault quoteMint auth spl : AccountView) (progId : Ptr) :
    SolanaM Unit := do
  let amount ← refundChecks launch receipt owner progId 1
  bound launch quoteVault quoteMint progId
  token qDest quoteMint
  program quoteMint spl
  let d := launch.dataPtr
  requireKey quoteVault (d + lQVault) E.badLaunch
  checkCustody quoteVault auth
  checkOwnedBy qDest owner.keyPtr E.wrongDest
  notVault qDest d
  notVault owner d
  notVault quoteMint d
  notVault auth d
  notVault spl d
  let qw ← checkedSub64 (← AccountView.readDataU64 quoteVault 64) amount E.moved
  let qdw ← checkedAdd64 (← AccountView.readDataU64 qDest 64) amount
  let ow ← checkedAdd64 (← AccountView.lamports owner) (← AccountView.lamports receipt)
  settle d receipt 0 amount
  paySigned spl quoteVault quoteMint qDest auth amount (← loadU8 d lQDec) launch.keyPtr (← loadU8 d lBump)
  moveLamports receipt owner (← AccountView.lamports receipt)
  requireBalance quoteVault qw
  requireBalance qDest qdw
  requireLamports owner ow
  checkCustody quoteVault auth
  bound launch quoteVault quoteMint progId

/- AMM slot 12 handles the SPL position NFT. Slot 14 is the quote
program. The two can differ without changing the AMM configuration. -/
open Creator in
@[inline] def openPool (quoteProgram : AccountView) (a : FinAccs) (v : AmmV2.Pool) (o : Offer) (bump : UInt8) (extra count : UInt64) : SolanaM Unit := do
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
  put metas infos 14 quoteProgram 0 0
  putExtras metas infos 15 extra a.launch count
  invokeAuth buf a.venueProg metas infos (15 + count) data 96 (buf + 1792) a.launch.keyPtr (← loadU8 a.launch.dataPtr lBump)

end LeanLaunch.Quote2022
