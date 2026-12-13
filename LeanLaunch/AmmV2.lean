import LeanLaunch.Scheduled

/-!
Separate network candidates for Lean AMM v2. Venue 4 uses the existing SOL and USDC
presale accounting. Its two-sided pool gets the sale's actual pool allocation
and wrapped SOL or USDC, with no virtual balances and no adjustable price. The position
NFT conveys fees and, only if explicitly announced unlocked, principal.
-/

open LeanSVM Kit LeanSVM.CPI LeanSVM.Math

namespace LeanLaunch.AmmV2

abbrev program : Keys.W :=
  (0x66ff2f90e637ebc2, 0xc75182373f509181, 0x3377b53e8fdaebd6, 0x842e4232a7b1de85)
abbrev programData : Keys.W :=
  (0x51cbbdb13c1d1c1c, 0x811e496e1e4fc494, 0xc4bdb69e3b7f1b67, 0x63cca098c37c59e6)
abbrev devProgram : Keys.W :=
  (0x90cc3cd7f84efcc2, 0x429bfa41e0fe57b0, 0xf7816aed8e492b41, 0x97b3411686a17639)
abbrev devData : Keys.W :=
  (0xa075e2d30e6ca0df, 0xfb8bd51890592120, 0x8cc4e4db98bf89bd, 0x4c6c1e23d7fed1c8)
abbrev clockKey : Keys.W :=
  (0xc974c71817d5a706, 0xb65e1d6998635628, 0x5c6d4b9ba3b85e8b, 0x215b5573)
abbrev venue : UInt8 := 4
abbrev fee : UInt64 := 10000000  -- 1% fixed, in parts per billion

/-- The earlier devnet upgrade may leave a differently sized zero tail. -/
def zeroTail (ptr : Ptr) (words : UInt64) : SolanaM Unit := do
  if h : words = 0 then
    return ()
  else
    SolanaM.require ((← loadU64 ptr 0) == 0) E.wrongHash
    zeroTail (ptr + 8) (words - 1)
termination_by words.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < words.toNat := by
    have hne : words.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (words - 1).toNat < words.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

/-- The AMM is upgradeable. Mainnet pins the entire 89,232-byte payload
including its zero padding. Reject the deployment slot, in which the loader
may still execute previous code. The cluster is fixed by each entrypoint. -/
@[noinline] def checkDeployment (prog pd clock : AccountView) (dev : Bool) : SolanaM Unit := do
  if dev then
    requireKeyIs prog devProgram E.venue
    requireKeyIs pd devData E.venue
  else
    requireKeyIs prog program E.venue
    requireKeyIs pd programData E.venue
  requireKeyIs clock clockKey E.venue
  SolanaM.require (← keyIs prog.ownerPtr Keys.loaderUpg) E.venue
  SolanaM.require (← keyIs pd.ownerPtr Keys.loaderUpg) E.venue
  SolanaM.require ((← AccountView.dataLen prog) == 36 && (← AccountView.readDataU32 prog 0) == 2) E.venue
  requireKey pd (prog.dataPtr + 4) E.venue
  let n ← AccountView.dataLen pd
  SolanaM.require (n >= 44661 && n <= 110197 && (← AccountView.readDataU32 pd 0) == 3) E.venue
  SolanaM.require ((← AccountView.readDataU64 pd 4) < (← AccountView.readDataU64 clock 0)) E.venue
  let hash ← stackAlloc 32
  if dev then
    storeU64 hash 0 0xdd93703323a24327
    storeU64 hash 8 0x446056b74c4076d0
    storeU64 hash 16 0x978994c58e357784
    storeU64 hash 24 0x194730e5741ba888
    SolanaM.require (← hashIs (pd.dataPtr + 45) 44616 hash) E.wrongHash
    SolanaM.require ((n - 44661) % 8 == 0) E.wrongHash
    zeroTail (pd.dataPtr + 44661) ((n - 44661) / 8)
  else
    SolanaM.require (n == 89277) E.venue
    storeU64 hash 0 0x2e05464d05913ba6
    storeU64 hash 8 0xd20499cf841c0287
    storeU64 hash 16 0x9aa5a65c38b868f3
    storeU64 hash 24 0x1d18a41fd2c6913b
    SolanaM.require (← hashIs (pd.dataPtr + 45) 89232 hash) E.wrongHash

structure Pool where
  state : AccountView
  auth : AccountView
  vaultA : AccountView
  vaultB : AccountView
  position : AccountView
  nft : AccountView
  receipt : AccountView

/-- The two externally signed fresh state accounts are distinct from the
launch authority. The only signer added by this CPI is the launch PDA. -/
@[inline] def create (a : FinAccs) (v : Pool) (o : Offer) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 1288
  let metas := buf + 40
  let infos := buf + 280
  let data := buf + 1120
  zeroWords data 0 12
  storeU8 data 1 bump
  storeU64 data 8 fee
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
  invokeAuth buf a.venueProg metas infos 15 data 96 (buf + 1216) a.launch.keyPtr (← loadU8 a.launch.dataPtr lBump)

@[inline] def lockAll (a : FinAccs) (v : Pool) (liq : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 456
  let metas := buf + 40
  let infos := buf + 104
  let data := buf + 328
  zeroWords data 0 7
  storeU8 data 0 5
  storeU64 data 1 liq
  put metas infos 0 a.auth 0 1
  put metas infos 1 v.state 1 0
  put metas infos 2 v.position 1 0
  put metas infos 3 v.receipt 0 0
  invokeAuth buf a.venueProg metas infos 4 data 49 (buf + 384) a.launch.keyPtr (← loadU8 a.launch.dataPtr lBump)

/-- Both real vault balances must equal the offer. The position is the only
one and all the initial liquidity has the promised lock state. -/
@[inline] def verifyPool (a : FinAccs) (v : Pool) (o : Offer) (liq : UInt64) (locked : Bool) : SolanaM Unit := do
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
  SolanaM.require ((← loadU8 d 11) == 0 && (← loadU32 d 12) == 0 && (← loadU64 d 288) == fee) E.badPool
  SolanaM.require ((← loadU64 d 176) == o.tokens && (← loadU64 d 184) == o.quote &&
    (← loadU64 d 192) == 0 && (← loadU64 d 200) == 0) E.badPool
  checkCustody v.vaultA v.auth
  checkCustody v.vaultB v.auth
  SolanaM.require ((← AccountView.readDataU64 v.vaultA 64) == o.tokens &&
    (← AccountView.readDataU64 v.vaultB 64) == o.quote) E.moved
  let perm := if locked then liq else 0
  SolanaM.require (liq >= 1000 && (← loadU64 d 208) == liq && (← loadU64 d 216) == perm &&
    (← loadU64 d 384) == 1 && (← loadU64 q 72) == liq - perm && (← loadU64 q 80) == perm &&
    (← loadU64 q 88) == 0) E.notLocked

@[noinline] def finalize (launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
    venueProg pool ammAuth vaultA vaultB position nft receipt lpDest lpOut pd clock pprog pdata pdest ptok pquote : AccountView)
    (progId ix : Ptr) (dev : Bool) : SolanaM Unit := do
  let a : FinAccs := ⟨launch,finalizer,auth,vault,mint,tokProg,quoteSrc,quoteMint,spl,sysProg,treasury,buyback,venueProg⟩
  let v : Pool := ⟨pool,ammAuth,vaultA,vaultB,position,nft,receipt⟩
  let l : LpAccs := ⟨lpDest,lpOut⟩
  let p : ProtoAccs := ⟨pprog,pdata,pdest,ptok,pquote⟩
  requireSigner finalizer
  checkDeployment venueProg pd clock dev
  let k ← if dev then finalizeKeys (devnet venue devProgram) quoteMint treasury buyback venueProg pool pool
    else finalizeKeys (Scheduled.network venue program) quoteMint treasury buyback venueProg pool pool
  checkLaunch launch progId
  SolanaM.require ((← AccountView.readDataU8 launch lVenue) == venue && (← lpLock launch.dataPtr) <= 1) E.badLaunch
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
  create a v o (← loadU8 ix 1)
  let liq ← AccountView.readDataU64 pool 208
  let locked := (← lpLock launch.dataPtr) == 0
  if locked then lockAll a v liq
  let bump ← loadU8 launch.dataPtr lBump
  paySigned spl receipt nft lpOut auth 1 0 launch.keyPtr bump
  SolanaM.require ((← AccountView.readDataU64 receipt 64) == 0) E.notLocked
  closeSigned spl receipt finalizer auth launch.keyPtr bump
  -- USDC claims still need the quote vault. Venue 4 never uses a CPMM config.
  copyKey (launch.dataPtr + (if k == 0 then lQVault else lConfig)) position.keyPtr
  copyKey (launch.dataPtr + lLpKey) nft.keyPtr
  SolanaM.require ((← measureWsol a) == 0) E.remainder
  finalizeEnd a p o 0
  verifyPool a v o liq locked
  SolanaM.require ((← AccountView.readDataU32 nft 0) == 0 && (← AccountView.readDataU64 nft 36) == 1 &&
    (← AccountView.readDataU32 nft 46) == 0 && (← AccountView.lamports receipt) == 0 &&
    (← AccountView.readDataU64 lpOut 64) == 1) E.notLocked
  checkOut a l nft
  checkCustody lpOut lpDest

/-- Venue 4 has 24 accounts, or 29 with a pinned protocol. -/
@[inline] def finBody (dev : Bool) (a0 : AccountView) (n ix len : UInt64) (id : Ptr) : SolanaM Unit := do
  SolanaM.require (len == 2) Err.invalidInstructionData
  checkLaunch a0 id
  let proto ← declared a0.dataPtr
  SolanaM.require (n == (if proto then 29 else 24)) Err.notEnoughAccountKeys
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
    finalize a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 p0 p1 p2 p3 p4 id ix dev
  else
    finalize a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a0 a0 a0 a0 a0 id ix dev

/-- With one basis point going to the pool, the minimum raise supplies
at least 100 quote units. The pool token floor is 10,000 units, so even
the smallest opening reaches the AMM minimum liquidity of 1,000. -/
@[noinline] def admission (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op <= 1 then
    SolanaM.require (ix.len >= 26) Err.invalidInstructionData
    SolanaM.require ((← loadU64 ix.ptr 18) >= (if op == 0 then minSol else minUsdc)) E.badParams

@[noinline] def fin (a : AccountView) (n ix len : UInt64) (id : Ptr) : SolanaM Unit := do
  Scheduled.onSchedule a id
  finBody false a n ix len id
@[noinline] def finDev (a : AccountView) (n ix len : UInt64) (id : Ptr) := finBody true a n ix len id

def entrypoint (input : Ptr) : SolanaM Unit := do
  admission input
  run (Scheduled.network venue program) fin noLockLp input

def entrypointCapped (input : Ptr) : SolanaM Unit := do
  admission input
  Capped.runCapped (Scheduled.network venue program) fin noLockLp input

def entrypointDevnet (input : Ptr) : SolanaM Unit := do
  admission input
  run { devnet venue devProgram with usdcOn := false } finDev noLockLp input

def entrypointCappedDevnet (input : Ptr) : SolanaM Unit := do
  admission input
  Capped.runCapped { devnet venue devProgram with usdcOn := false } finDev noLockLp input

end LeanLaunch.AmmV2
