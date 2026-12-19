import LeanLaunch.Program

/-!
Pump's native SOL create_v2 and buy_v3 interfaces. The finalizer pays for
creation, the token vault and the volume account. Only the buy CPI passes
the sale authority's signature to Pump.

Account order and wire formats follow pump-fun/pump-public-docs, idl/pump.json
and docs/instructions/{COIN_CREATION,TRADE_V3}.md.
-/
open LeanSVM Kit LeanSVM.CPI LeanSVM.Math
namespace LeanLaunch.PumpCpi

abbrev program : Keys.W := (0xcf5a6693f6e05601, 0xaa5b17bf6815db44, 0x3bffd2f597cb8951, 0xb0186dfdb62b5d65)
abbrev programData : Keys.W := (0xec1253aa64d9b295, 0x2ff0d6c97162b1ab, 0xe578d48ada0a1037, 0xba0bbf9309bd2c83)
abbrev globalKey : Keys.W := (0x80540fee695e863a, 0x2fdce45763f6bcca, 0x8974eac1458dd518, 0xa6723c79d92337fb)
abbrev feeConfig : Keys.W := (0xc08d95f1a4b49a6f, 0x99072cb73f4cc9a9, 0x4fa2e385a4ed4358, 0x0f9419f89993c610)
abbrev mintAuthority : Keys.W := (0x67258d63cec1c506, 0xd151b95eb06864d2, 0xb58234126ecc8da2, 0xf22be670971475c6)
abbrev eventAuthority : Keys.W := (0x4e1cfc01eb36f1ac, 0xb54a84b5c8233d88, 0xe9c557dd6af6379a, 0x645cd359e0533bac)
abbrev mayhemProgram : Keys.W := (0x24a7daa7d7e52a05, 0x85915429a7b0eaa6, 0x4c67601667a0d45a, 0xa3653d805945034e)
abbrev globalParams : Keys.W := (0xf3c6b37da2aead00, 0x039f02a2f05c4ed0, 0xefef9553088f39e3, 0x4117f84ac61f17ef)
abbrev solVault : Keys.W := (0xa679b46ad25f8ba2, 0xeb230b6bbf6ccca9, 0xac20011e375a8861, 0x788a133defbe13a9)
-- Mainnet loader-v3 account observed at slot 483337056.
abbrev deployment : UInt64 := 477469970
abbrev programDataLen : UInt64 := 10485760
abbrev mintBump : UInt64 := 601
abbrev metadata : UInt64 := 376
abbrev tagMint : UInt32 := 0x746e696d

-- Both the executable and the canonical loader-v3 ProgramData are required.
-- Changing the deployment slot disables new sales and settlement by this build.
@[noinline] def checkRelease (pump pd : AccountView) : SolanaM Unit := do
  requireKeyIs pump program E.venue
  requireKeyIs pd programData E.venue
  SolanaM.require ((← keyIs pump.ownerPtr Keys.loaderUpg) && (← AccountView.isExecutable pump) &&
    (← keyIs pd.ownerPtr Keys.loaderUpg) && (← AccountView.dataLen pump) == 36 &&
    (← AccountView.dataLen pd) == programDataLen) E.venue
  requireKey pd (pump.dataPtr + 4) E.venue
  SolanaM.require ((← AccountView.readDataU32 pump 0) == 2 && (← AccountView.readDataU32 pd 0) == 3 &&
    (← AccountView.readDataU64 pd 4) == deployment) E.venue

-- The creator on the curve is the launcher. The buyer is a different key
-- and pays the same-slot tax. Pump.checkTerms binds the resulting fee rate
-- to the signed announcement and checks it again before settlement.
@[noinline] def checkGlobal (g : AccountView) : SolanaM Unit := do
  requireKeyIs g globalKey E.venue
  SolanaM.require ((← keyIs g.ownerPtr program) && (← AccountView.dataLen g) >= 1104) E.venue
  SolanaM.require ((← AccountView.readDataU64 g 0) == 0x7f726cc8b1e8e8a7 &&
    (← AccountView.readDataU8 g 450) == 1 && (← AccountView.readDataU64 g 1096) <= 10000) E.venue

@[noinline] def checkBuyback (g dest : AccountView) : SolanaM Unit := do
  let p := g.dataPtr + 741
  let k := dest.keyPtr
  SolanaM.require ((← pubkeyEq k p) || (← pubkeyEq k (p + 32)) ||
    (← pubkeyEq k (p + 64)) || (← pubkeyEq k (p + 96)) ||
    (← pubkeyEq k (p + 128)) || (← pubkeyEq k (p + 160)) ||
    (← pubkeyEq k (p + 192)) || (← pubkeyEq k (p + 224))) E.wrongDest

-- SHA-256 binding at announce and settle. The System CPI at announce also
-- requires Solana to derive the off-curve signers from these seeds.
@[noinline] def checkMint (launch mint : AccountView) (id : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 72
  storeU8 buf 0 bump
  storeU32 buf 4 tagMint
  copyKey (buf + 8) launch.keyPtr
  derive (buf + 4) 36 buf id (buf + 40)
  requireKey mint (buf + 40) E.badMint
  SolanaM.require (!(← AccountView.isSigner mint) && (← AccountView.dataLen mint) == 0 &&
    (← keyIs mint.ownerPtr (0,0,0,0))) E.badMint

-- A zero transfer authenticates both PDAs before deposits open. The mint is
-- a read-only signer added after the source and destination. Only the System
-- program receives both signatures, with a fixed opcode and zero amount.
@[noinline] def proveInitial (sys auth launcher launch mint : AccountView) (bump mb : UInt8) :
    SolanaM Unit := do
  checkSystemProg sys
  let buf ← stackAlloc 448
  let metas := buf + 40
  let infos := buf + 88
  let data := buf + 256
  let authBuf := buf + 272
  let mintBuf := buf + 344
  let signers := buf + 416
  storeU32 data 0 2
  storeU64 data 4 0
  put metas infos 0 auth 1 1
  put metas infos 1 launcher 1 0
  put metas infos 2 mint 0 1
  writeInstruction buf sys.keyPtr metas 3 data 12
  let a ← authSeeds authBuf launch.keyPtr bump
  let m ← authSeeds mintBuf launch.keyPtr mb
  storeU32 mintBuf 0 tagMint
  copy16 signers a
  copy16 (signers + 16) m
  let rc ← sysInvokeSignedC buf infos 3 signers 2
  SolanaM.require (rc == 0) rc

-- Read up to four characters per frame so even a maximum-length URI fits
-- the sBPF call-depth limit. Only a coin name may include spaces.
@[inline] def printable (p off : Ptr) (lo : UInt8) : SolanaM Unit := do
  let c ← loadU8 p off
  SolanaM.require (c >= lo && c < 127) E.badParams

@[noinline] def checkText (p n : Ptr) (lo : UInt8) : SolanaM Unit := do
  if h : n < 4 then
    if n > 0 then printable p 0 lo
    if n > 1 then printable p 1 lo
    if n > 2 then printable p 2 lo
  else
    printable p 0 lo
    printable p 1 lo
    printable p 2 lo
    printable p 3 lo
    checkText (p + 4) (n - 4) lo
termination_by n.toNat
decreasing_by
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have hpos : ¬n.toNat < (4 : UInt64).toNat := fun hlt => h (UInt64.lt_iff_toNat_lt.mpr hlt)
  change (n - 4).toNat < n.toNat
  rw [UInt64.toNat_sub_of_le, h4]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt hpos)

@[inline] def checkLengths (n s u : UInt8) : SolanaM Unit := do
  SolanaM.require (n > 0 && n <= 32 && s > 0 && s <= 10 && u > 0 && u <= 179) E.badParams

-- A 224-byte field consisting of three byte lengths and three padded slices.
-- Canonicalize the padding on write. Never pass it to the metadata program.
@[noinline] def saveMetadata (d ix : Ptr) : SolanaM Unit := do
  let n ← loadU8 ix 0
  let s ← loadU8 ix 1
  let u ← loadU8 ix 2
  checkLengths n s u
  checkText (ix + 3) n.toUInt64 32
  checkText (ix + 35) s.toUInt64 33
  checkText (ix + 45) u.toUInt64 33
  let dst := d + metadata
  memset dst 0 224
  memcpy dst ix (3 + n.toUInt64)
  memcpy (dst + 35) (ix + 35) s.toUInt64
  memcpy (dst + 45) (ix + 45) u.toUInt64

-- Borsh strings have little-endian u32 byte lengths. The four optional
-- settings are all off (mayhem, cashback, custom fee, holder rewards).
@[noinline] def createData (data d : Ptr) : SolanaM UInt64 := do
  let p := d + metadata
  let n ← loadU8 p 0
  let s ← loadU8 p 1
  let u ← loadU8 p 2
  checkLengths n s u
  storeU64 data 0 0xb4318b5fec4c90d6
  storeU32 data 8 n.toUInt32
  memcpy (data + 12) (p + 3) n.toUInt64
  let sym := data + 12 + n.toUInt64
  storeU32 sym 0 s.toUInt32
  memcpy (sym + 4) (p + 35) s.toUInt64
  let uri := sym + 4 + s.toUInt64
  storeU32 uri 0 u.toUInt32
  memcpy (uri + 4) (p + 45) u.toUInt64
  let creator := uri + 4 + u.toUInt64
  copyKey creator (d + lLauncher)
  memset (creator + 32) 0 11
  return 63 + n.toUInt64 + s.toUInt64 + u.toUInt64

-- Same [tag, launch, bump] seed layout as auth, with the mint tag.
@[noinline] def invokeMint (buf infos n seed : Ptr) (launch : AccountView) : SolanaM Unit := do
  let signer ← authSeeds seed launch.keyPtr (← loadU8 launch.dataPtr mintBump)
  storeU32 seed 0 tagMint
  let rc ← sysInvokeSignedC buf infos n signer 1
  SolanaM.require (rc == 0) rc

-- Anyone can send SOL to the published mint PDA before it exists. Clear
-- those lamports to the creation payer so System::CreateAccount can succeed.
@[noinline] def clearMint (launch payer mint sys : AccountView) : SolanaM Unit := do
  let n ← AccountView.lamports mint
  if n == 0 then return ()
  let buf ← stackAlloc 272
  let metas := buf + 40
  let infos := buf + 72
  let data := buf + 184
  storeU32 data 0 2
  storeU64 data 4 n
  put metas infos 0 mint 1 1
  put metas infos 1 payer 1 0
  writeInstruction buf sys.keyPtr metas 2 data 12
  invokeMint buf infos 2 (buf + 200) launch
  requireLamports mint 0

-- create_v2 has no quote remaining accounts for a native SOL curve. The
-- mayhem accounts are required even with its flag off. This call has no
-- access to the buyer authority, receipt accounts or launch SOL.
@[noinline] def create (launch payer mint curve pump mintAuth curveAta g sys tp ata
    mayhem params sol state tokenVault event : AccountView) : SolanaM Unit := do
  requireKeyIs mintAuth mintAuthority E.venue
  requireKeyIs mayhem mayhemProgram E.venue
  requireKeyIs params globalParams E.venue
  requireKeyIs sol solVault E.venue
  requireKeyIs event eventAuthority E.venue
  -- 40-byte instruction, 16 metas, 16 infos, at most 284 data bytes, 72 seeds
  let buf ← stackAlloc 1552
  let metas := buf + 40
  let infos := buf + 296
  let data := buf + 1192
  let len ← createData data launch.dataPtr
  put metas infos 0 mint 1 1
  put metas infos 1 mintAuth 0 0
  put metas infos 2 curve 1 0
  put metas infos 3 curveAta 1 0
  put metas infos 4 g 0 0
  put metas infos 5 payer 1 1
  put metas infos 6 sys 0 0
  put metas infos 7 tp 0 0
  put metas infos 8 ata 0 0
  put metas infos 9 mayhem 1 0
  put metas infos 10 params 0 0
  put metas infos 11 sol 1 0
  put metas infos 12 state 1 0
  put metas infos 13 tokenVault 1 0
  put metas infos 14 event 0 0
  put metas infos 15 pump 0 0
  writeInstruction buf pump.keyPtr metas 16 data len
  invokeMint buf infos 16 (buf + 1480) launch

-- CreateIdempotent checks the canonical ATA. The volume account can already
-- exist because anyone can pay for init_user_volume_accumulator.
@[noinline] def prepareBuyer (payer auth mint vault pump sys tp ata event volume : AccountView) :
    SolanaM Unit := do
  let buf ← stackAlloc 480
  let metas := buf + 40
  let infos := buf + 136
  let data := buf + 472
  put metas infos 0 payer 1 1
  put metas infos 1 vault 1 0
  put metas infos 2 auth 0 0
  put metas infos 3 mint 0 0
  put metas infos 4 sys 0 0
  put metas infos 5 tp 0 0
  storeU8 data 0 1
  writeInstruction buf ata.keyPtr metas 6 data 1
  let rc ← sysInvokeSignedC buf infos 6 0 0
  SolanaM.require (rc == 0) rc
  checkHeld vault auth tp.keyPtr mint.keyPtr
  if (← AccountView.dataLen volume) == 0 then
    put metas infos 0 payer 1 1
    put metas infos 1 auth 0 0
    put metas infos 2 volume 1 0
    put metas infos 3 sys 0 0
    put metas infos 4 event 0 0
    put metas infos 5 pump 0 0
    storeU64 data 0 0xb7e860ff73ca065e
    writeInstruction buf pump.keyPtr metas 6 data 8
    let initRc ← sysInvokeSignedC buf infos 6 0 0
    SolanaM.require (initRc == 0) initRc
  requireOwner volume pump.keyPtr E.venue
  SolanaM.require ((← AccountView.dataLen volume) >= 40) E.venue
  SolanaM.require ((← AccountView.readDataU64 volume 0) == 0xfa9a35660e70ff56) E.venue
  requireKey auth (volume.dataPtr + 8) E.venue

-- buy_v3 exact tokens with partial_fill=false. Both wSOL ATAs are required
-- by the interface, even though the actual payment is in native SOL.
@[noinline] def buy (launch auth mint vault curve pump curveAta g sys tp event wsol spl
    curveQuote userQuote volume config recipient : AccountView) (amount maxCost : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 1368
  let metas := buf + 40
  let infos := buf + 312
  let data := buf + 1264
  storeU64 data 0 0x506517f5c41d0507
  storeU64 data 8 amount
  storeU64 data 16 maxCost
  storeU8 data 24 0
  put metas infos 0 g 0 0
  put metas infos 1 mint 0 0
  put metas infos 2 wsol 0 0
  put metas infos 3 tp 0 0
  put metas infos 4 spl 0 0
  put metas infos 5 curve 1 0
  put metas infos 6 curveAta 1 0
  put metas infos 7 curveQuote 1 0
  put metas infos 8 auth 1 1
  put metas infos 9 vault 1 0
  put metas infos 10 userQuote 1 0
  put metas infos 11 volume 1 0
  put metas infos 12 config 0 0
  put metas infos 13 recipient 1 0
  put metas infos 14 sys 0 0
  put metas infos 15 event 0 0
  put metas infos 16 pump 0 0
  invokeAuth buf pump metas infos 17 data 25 (buf + 1296) launch.keyPtr (← loadU8 launch.dataPtr lBump)

-- Compare the fresh curve and the account holding the entire token supply,
-- then repeat after the buy with the observed reserve decrement. Filling the
-- last token is allowed. Crossing into a synthetic migration is excluded.
@[noinline] def checkCurve (launch mint curve curveAta g tp : AccountView) (bought : UInt64) :
    SolanaM Unit := do
  let supply ← AccountView.readDataU64 g 97
  let real ← AccountView.readDataU64 g 89
  let virtual ← AccountView.readDataU64 g 73
  SolanaM.require (real > 0 && real <= supply && real < virtual && bought <= real) E.badPool
  SolanaM.require ((← keyIs curve.ownerPtr program) && (← AccountView.dataLen curve) >= 206) E.badPool
  let c := curve.dataPtr
  let creator := launch.dataPtr + lLauncher
  SolanaM.require ((← loadU64 c 0) == 0x60acd86037f8b717 && (← loadU64 c 8) == virtual - bought &&
    (← loadU64 c 24) == real - bought && ((← loadU64 c 32) == 0) == (bought == 0) &&
    (← loadU64 c 40) == supply && (← loadU8 c 48) == (if bought == real then 1 else 0)) E.badPool
  SolanaM.require ((← pubkeyEq (c + 49) creator) && (← loadU16 c 81) == 0 &&
    (← keyIs (c + 83) (0,0,0,0)) && (← loadU64 c 115) == 0 && (← loadU8 c 124) == 0 &&
    (← loadU8 c 141) == 0 && (← loadU64 c 150) == 0 && (← loadU64 c 158) == 0 &&
    (← pubkeyEq (c + 174) creator)) E.badPool
  requireOwner curveAta tp.keyPtr E.badVault
  SolanaM.require ((← AccountView.dataLen curveAta) >= 165) E.badVault
  requireKey mint curveAta.dataPtr E.badVault
  checkCustody curveAta curve
  requireBalance curveAta (supply - bought)

-- The caller checks the account count before walking the first six keys.
-- Walk all remaining keys before a CPI changes the serialized account lengths.
@[noinline] def run (launch payer auth mint vault curve : AccountView) (id : Ptr)
    (amount maxCost : UInt64) : SolanaM Unit := do
  let pump ← nextDistinct curve
  let mintAuth ← nextDistinct pump
  let curveAta ← nextDistinct mintAuth
  let g ← nextDistinct curveAta
  let treasury ← nextDistinct g
  let buyback ← nextDistinct treasury
  let sys ← nextDistinct buyback
  let tp ← nextDistinct sys
  let ata ← nextDistinct tp
  let mayhem ← nextDistinct ata
  let params ← nextDistinct mayhem
  let sol ← nextDistinct params
  let state ← nextDistinct sol
  let tokenVault ← nextDistinct state
  let event ← nextDistinct tokenVault
  let wsol ← nextDistinct event
  let spl ← nextDistinct wsol
  let curveQuote ← nextDistinct spl
  let userQuote ← nextDistinct curveQuote
  let volume ← nextDistinct userQuote
  let config ← nextDistinct volume
  let recipient ← nextDistinct config
  let pd ← nextDistinct recipient
  checkRelease pump pd
  checkGlobal g
  checkBuyback g recipient
  requireSigner payer
  requireWritable payer
  checkSystemProg sys
  checkSpl spl
  SolanaM.require ((← tokenKind tp.keyPtr) == 2) Err.incorrectProgramId
  requireKeyIs ata Keys.ataProg Err.incorrectProgramId
  requireKeyIs config feeConfig E.venue
  requireKeyIs wsol Keys.nativeMint E.wrongQuote
  requireOwner auth sys.keyPtr E.badVault
  SolanaM.require (!(← AccountView.isSigner auth) && (← AccountView.dataLen auth) == 0) E.authSigned
  checkMint launch mint id (← loadU8 launch.dataPtr mintBump)
  SolanaM.require ((← AccountView.dataLen curve) == 0 && (← AccountView.dataLen vault) == 0 &&
    (← AccountView.dataLen curveAta) == 0) E.badPool
  SolanaM.require (amount > 0 && amount <= (← AccountView.readDataU64 g 89) && maxCost > 0) E.badParams
  clearMint launch payer mint sys
  create launch payer mint curve pump mintAuth curveAta g sys tp ata mayhem params sol state tokenVault event
  LeanLaunch.checkMint tp mint auth 0
  SolanaM.require ((← AccountView.readDataU8 mint 44) == 6 &&
    (← AccountView.readDataU64 mint 36) == (← AccountView.readDataU64 g 97)) E.supply
  checkCurve launch mint curve curveAta g tp 0
  prepareBuyer payer auth mint vault pump sys tp ata event volume
  let balance ← AccountView.lamports auth
  let reserve ← AccountView.lamports curve
  let recipient0 ← AccountView.lamports recipient
  buy launch auth mint vault curve pump curveAta g sys tp event wsol spl curveQuote userQuote
    volume config recipient amount maxCost
  let spent ← checkedSub64 balance (← AccountView.lamports auth) E.moved
  let deposit ← checkedSub64 (← AccountView.lamports curve) reserve E.moved
  let reward ← checkedSub64 (← AccountView.lamports recipient) recipient0 E.moved
  SolanaM.require (spent > 0 && spent <= maxCost && spent == (← checkedAdd64 deposit reward)) E.moved
  checkCurve launch mint curve curveAta g tp amount
  requireOwner vault tp.keyPtr E.badVault
  SolanaM.require ((← AccountView.dataLen vault) >= 165) E.badVault
  checkSealed vault auth mint amount

end LeanLaunch.PumpCpi
