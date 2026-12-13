import LeanLaunch.Program

/-!
# Lean Launch capped presales

A distinct set of entry points for capped raises. The frozen v5 programs, their entry points,
and their open receipts are unchanged. This version requires a positive limit on every sale.

Announce appends the maximum gross contribution of one wallet as a little-endian UInt64.
The record keeps both halves in reserved allocation-table padding. All existing field offsets,
the launch and receipt sizes, and settlement instructions stay the same.

Each contributor has one program-owned receipt at a deterministic System Program seeded address.
The contributor signs each contribution. Anyone may settle after the sale, as in v5. Neither
a new signer account nor a caller-chosen seed can start a second counter for the same wallet.
-/

open LeanSVM Kit LeanSVM.CPI LeanSVM.Math

namespace LeanLaunch.Capped

abbrev capLo : UInt64 := 356
abbrev capHi : UInt64 := 372
abbrev walletFull : UInt64 := 23

@[inline] def validLimit (minimum hard limit : UInt64) : Bool :=
  minimum <= limit && limit <= hard

@[inline] def capFromWords (lo hi : UInt32) : UInt64 :=
  lo.toUInt64 ||| (hi.toUInt64 <<< 32)

@[inline] def readCap (d : Ptr) : SolanaM UInt64 := do
  return capFromWords (← loadU32 d capLo) (← loadU32 d capHi)

@[inline] def checkLimit (ix : Ptr) (minimum : UInt64) : SolanaM UInt64 := do
  let limit ← loadU64 ix 304
  SolanaM.require (validLimit minimum (← loadU64 ix 26) limit) E.badParams
  return limit

@[inline] def writeCap (d : Ptr) (limit : UInt64) : SolanaM Unit := do
  storeU32 d capLo limit.toUInt32
  storeU32 d capHi (limit >>> 32).toUInt32

/-- The low six bits of each launch byte plus ASCII '0'. Each byte is between 48 and 111,
so the addition cannot carry between bytes. The resulting 32-byte UTF-8 seed is reproduced
by the client. The receipt itself also records and checks the full launch and wallet keys. -/
@[inline] def seedWord (word : UInt64) : UInt64 :=
  (word &&& 0x3f3f3f3f3f3f3f3f) + 0x3030303030303030

/-- System create_with_seed hashes base, seed and owner. The base is the signer and the
owner is this program. Check the derived address on initial funding and every top-up. -/
@[noinline] def requireReceiptAddress (launchKey walletKey progId actual : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 96
  copyKey buf walletKey
  storeU64 buf 32 (seedWord (← loadU64 launchKey 0))
  storeU64 buf 40 (seedWord (← loadU64 launchKey 8))
  storeU64 buf 48 (seedWord (← loadU64 launchKey 16))
  storeU64 buf 56 (seedWord (← loadU64 launchKey 24))
  copyKey (buf + 64) progId
  SolanaM.require (← hashIs buf 96 actual) E.badReceipt

/-- Only a request for exactly the unused wallet allowance can be below the usual minimum.
The inherited strict-fill check may take less if the global hard cap intervenes. -/
@[inline] def requestMinimum (minimum remaining request : UInt64) : UInt64 :=
  if request == remaining && remaining < minimum then remaining else minimum

/-- Check against the space left before adding, so the limit also rules out wrapping. -/
@[inline] def allowed (limit old taken : UInt64) : Bool :=
  old < limit && 0 < taken && taken <= limit - old

/-- Record the actual gross deposit before any later pro-rata refunds. The same
writable account serializes a wallet's deposits, even within one transaction. -/
@[noinline] def recordCapped (launch receipt contributor : AccountView) (progId : Ptr)
    (q : UInt8) (requested minimum : UInt64) : SolanaM UInt64 := do
  checkLaunch launch progId
  checkReceiptAccount receipt progId
  requireSigner contributor
  requireReceiptAddress launch.keyPtr contributor.keyPtr progId receipt.keyPtr
  let d := launch.dataPtr
  let limit ← readCap d
  SolanaM.require (validLimit minimum (← loadU64 d lHard) limit) E.badLaunch
  let isNew := (← AccountView.readDataU64 receipt 0) == 0
  if !isNew then checkReceipt receipt launch contributor progId
  let old ← if isNew then pure 0 else AccountView.readDataU64 receipt rAmount
  SolanaM.require (old < limit) walletFull
  let taken ← contributeChecks launch progId q requested (requestMinimum minimum (limit - old) requested)
  SolanaM.require (allowed limit old taken) walletFull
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

@[noinline] def creditSol (launch receipt contributor sysProg : AccountView) (progId : Ptr) (amount : UInt64) :
    SolanaM Unit := do
  let amount ← recordCapped launch receipt contributor progId 0 amount minSol
  checkSystemProg sysProg
  notVault contributor launch.dataPtr
  notVault sysProg launch.dataPtr
  let before ← AccountView.lamports launch
  systemTransfer sysProg contributor launch amount
  SolanaM.require ((← AccountView.lamports launch) == (← checkedAdd64 before amount)) E.moved

@[noinline] def creditUsdc (launch receipt contributor src quoteVault usdc tokProg : AccountView) (progId : Ptr)
    (amount : UInt64) : SolanaM Unit := do
  let amount ← recordCapped launch receipt contributor progId 1 amount minUsdc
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

/-- Every route is selected here. Only Announce and Contribute differ from the v5 dispatcher.
Finalize, LockLp, claims, refunds and reclaim use the same checked handlers and fee split. -/
@[inline] def runCapped (net : Net) (fin lp : AccountView → UInt64 → UInt64 → UInt64 → Ptr → SolanaM Unit) (input : Ptr) :
    SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  SolanaM.require ((n == accountsOf net.venue op || (op == 4 && n == accountsOf net.venue op + 5) ||
    ((op == 0 || op == 1) && n == accountsOf net.venue op + 2)) && n != 0) Err.notEnoughAccountKeys
  AccountView.requireNonDup a0
  if op == 4 then
    fin a0 n ix.ptr ix.len progId
  else if op == 11 then
    lp a0 n ix.ptr ix.len progId
  else
  let a1 ← nextDistinct a0
  let a2 ← nextDistinct a1
  if op == 7 then
    SolanaM.require (ix.len == 1) Err.invalidInstructionData
    refundSol a0 a1 a2 progId
  else
    let a3 ← nextDistinct a2
    if op == 2 then
      SolanaM.require (ix.len == 9) Err.invalidInstructionData
      creditSol a0 a1 a2 a3 progId (← loadU64 ix.ptr 1)
    else
      let a4 ← nextDistinct a3
      let a5 ← nextDistinct a4
      if op == 10 then
        SolanaM.require (ix.len == 1) Err.invalidInstructionData
        teamClaim a0 a1 a2 a3 a4 a5 progId
      else
        let a6 ← nextDistinct a5
        if op == 3 then
          SolanaM.require (ix.len == 9) Err.invalidInstructionData
          requireKeyIs a5 net.usdc E.wrongQuote
          creditUsdc a0 a1 a2 a3 a4 a5 a6 progId (← loadU64 ix.ptr 1)
        else if op == 9 then
          SolanaM.require (ix.len == 1) Err.invalidInstructionData
          reclaim a0 a1 a2 a3 a4 a5 a6 progId
        else
          -- Announce's team recipient may be the launcher (a launch with no team share names it)
          let c7 ← AccountView.nextCursor a6
          let a7 ← programSlot c7 (if op == 0 || op == 1 then a1 else c7) (if op == 0 || op == 1 then 1 else 255)
          if op == 0 then
            SolanaM.require (ix.len == 312) Err.invalidInstructionData
            -- CPMM: the fee tier (the AmmConfig the terms name) after the team, checked now as Finalize checks it
            let cfg ← if net.venue == 2 then nextDistinct c7 else pure a0
            if net.venue == 2 then SolanaM.require (← keyIs cfg.ownerPtr net.venueProg) E.badPool
            let (pp, pd) ← announceProto n (accountsOf net.venue 0) a0 (if net.venue == 2 then cfg else c7) ix.ptr
            let limit ← checkLimit ix.ptr minSol
            announce a0 a1 a2 a3 a4 a5 a6 a7 a0 a0 pp pd cfg 0 net.notice net.window net.venue progId ix.ptr
            writeCap a0.dataPtr limit
          else if op == 5 then
            SolanaM.require (ix.len == 1) Err.invalidInstructionData
            claimSol a0 a1 a2 a3 a4 a5 a6 a7 progId
          else if op == 8 then
            SolanaM.require (ix.len == 1) Err.invalidInstructionData
            requireKeyIs a5 net.usdc E.wrongQuote
            refundUsdc a0 a1 a2 a3 a4 a5 a6 a7 progId
          else
            let a8 ← nextDistinct c7
            let a9 ← nextDistinct a8
            if op == 1 then
              SolanaM.require (ix.len == 312) Err.invalidInstructionData
              SolanaM.require net.usdcOn E.wrongQuote
              requireKeyIs a9 net.usdc E.wrongQuote
              let cfg ← if net.venue == 2 then nextDistinct a9 else pure a0
              if net.venue == 2 then SolanaM.require (← keyIs cfg.ownerPtr net.venueProg) E.badPool
              let (pp, pd) ← announceProto n (accountsOf net.venue 1) a0 (if net.venue == 2 then cfg else a9) ix.ptr
              let limit ← checkLimit ix.ptr minUsdc
              announce a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 pp pd cfg 1 net.notice net.window net.venue progId ix.ptr
              writeCap a0.dataPtr limit
            else
              let a10 ← nextDistinct a9
              let c11 ← AccountView.nextCursor a10
              let a11 ← programSlot c11 a7 7
              SolanaM.require (ix.len == 1) Err.invalidInstructionData
              requireKeyIs a10 net.usdc E.wrongQuote
              claimUsdc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 progId

def entrypointAmm (input : Ptr) : SolanaM Unit := runCapped (mainnet 1 Keys.ammMain) finAmmMain noLockLp input
def entrypointCpmm (input : Ptr) : SolanaM Unit := runCapped (mainnet 2 Keys.cpmmMain) finCpmmMain lpCpmmMain input
def entrypointDamm (input : Ptr) : SolanaM Unit := runCapped (mainnet 3 Keys.damm) finDammMain noLockLp input
def entrypointAmmDevnet (input : Ptr) : SolanaM Unit := runCapped (devnet 1 Keys.ammDev) finAmmDev noLockLp input
def entrypointCpmmDevnet (input : Ptr) : SolanaM Unit := runCapped (devnet 2 Keys.cpmmDev) finCpmmDev lpCpmmDev input
def entrypointDammDevnet (input : Ptr) : SolanaM Unit := runCapped (devnet 3 Keys.damm) finDammDev noLockLp input

def entrypointAmmTest (input : Ptr) : SolanaM Unit := runCapped (testnet 1 Keys.ammMain) finAmmTest noLockLp input
def entrypointCpmmTest (input : Ptr) : SolanaM Unit := runCapped (testnet 2 Keys.cpmmMain) finCpmmTest lpCpmmTest input
def entrypointDammTest (input : Ptr) : SolanaM Unit := runCapped (testnet 3 Keys.damm) finDammTest noLockLp input

end LeanLaunch.Capped
