import LeanLaunch.Calls

/-!
# Lean Launch: the fair-presale program

A launch is announced with every parameter fixed and the token's whole supply in the program's vault. After a
notice period it takes contributions in SOL or in USDC for a window. When the window is over, if the soft cap is
met, anyone can finalize it before its deadline: in one instruction the program takes exactly 5% of what it uses
(2.5% to the treasury, 2.5% to the buyback pot), puts all the rest with the pool's tokens into a new pool on the
venue this build calls, and burns the LP tokens (Lean AMM, Raydium CPMM) or locks the position for ever (Meteora
DAMM v2). Every contributor then gets tokens at one price, and the part of their contribution above the hard cap
back, pro rata. If the soft cap is missed, or nobody finalizes before the deadline, anyone can refund anyone,
exactly. There is no admin, no pause, no parameter setter, and no instruction that moves the raise or the LP
otherwise. DESIGN.md has the design; README.md what is proven and what is not.

## Builds

One source, six builds (`Net`): one per venue, each for mainnet and for devnet. The two builds of a venue differ
in the notice period (one day on mainnet, sixty seconds on devnet), the finalize window, and the cluster's
addresses (USDC, the venue's ids, the fee destinations).

## Accounts and instructions

web/INTERFACE.md has every byte: the launch (600 bytes: its terms at 8–256, its counters at 256–352, its allocation
table and protocol at 352–600; the offsets are the `l…` constants below), the receipt (80 bytes: launch, contributor,
amount), and the 11 instructions with their data and accounts (tag = first byte; every account distinct but a token
program's slot that repeats the token's program, and Announce's team recipient, which may be the launcher):

    0 AnnounceSol (196 bytes)  1 AnnounceUsdc  2 ContributeSol  3 ContributeUsdc  4 Finalize (`finalizeRun`)
    5 ClaimSol  6 ClaimUsdc  7 RefundSol  8 RefundUsdc  9 Reclaim  10 TeamClaim

The authority is the address of the seeds `["auth", launch, bump]` with this program's id; it is the token owner
of the vault, the quote vault, and the temporary accounts of a Finalize, and only this program can sign for it.

Claim, Refund and TeamClaim are anyone's to send: they pay only the receipt's contributor (or the team recipient
fixed at Announce).
-/

open LeanSVM Kit LeanSVM.CPI LeanSVM.Math

namespace LeanLaunch

/-! ## Constants -/

abbrev launchMagic  : UInt64 := 0x3148434e55414c4c  -- "LLAUNCH1"
abbrev receiptMagic : UInt64 := 0x3130545043524c4c  -- "LLRCPT01"
abbrev launchSize   : UInt64 := 600
abbrev receiptSize  : UInt64 := 80

abbrev ANNOUNCED : UInt8 := 1
abbrev FINALIZED : UInt8 := 2
abbrev RECLAIMED : UInt8 := 3

abbrev lBump     : UInt64 := 8
abbrev lQuote    : UInt64 := 9
abbrev lVenue    : UInt64 := 10
abbrev lState    : UInt64 := 11
abbrev lDec      : UInt64 := 12
abbrev lQDec     : UInt64 := 13
abbrev lMint     : UInt64 := 16
abbrev lVault    : UInt64 := 48
abbrev lQVault   : UInt64 := 80
abbrev lLauncher : UInt64 := 112
abbrev lTeam     : UInt64 := 144
abbrev lAnnounced : UInt64 := 176
abbrev lStart    : UInt64 := 184
abbrev lEnd      : UInt64 := 192
abbrev lDeadline : UInt64 := 200
abbrev lSoft     : UInt64 := 208
abbrev lHard     : UInt64 := 216
abbrev lPresale  : UInt64 := 224
abbrev lPool     : UInt64 := 232
abbrev lTeamAmt  : UInt64 := 240
abbrev lVest     : UInt64 := 248
abbrev lRaised   : UInt64 := 256
abbrev lOpen     : UInt64 := 264
abbrev lUsed     : UInt64 := 272
abbrev lOpened   : UInt64 := 280
abbrev lPaidBack : UInt64 := 288
abbrev lClaimed  : UInt64 := 296
abbrev lTeamClaimed : UInt64 := 304
abbrev lBase     : UInt64 := 312
abbrev lPoolKey  : UInt64 := 320
abbrev lTable    : UInt64 := 352
abbrev lPoolBps  : UInt64 := 448
abbrev lProtoTok : UInt64 := 456
abbrev lMintMode : UInt64 := 464
abbrev lLpMode   : UInt64 := 465
abbrev lSeedLen  : UInt64 := 466
abbrev lDestBump : UInt64 := 467
abbrev lProto    : UInt64 := 472
abbrev lElfHash  : UInt64 := 504
abbrev lDest     : UInt64 := 536
abbrev lSeeds    : UInt64 := 568

-- The kinds of an allocation
abbrev kPresale  : UInt8 := 1
abbrev kPool     : UInt8 := 2
abbrev kTeam     : UInt8 := 3
abbrev kProtocol : UInt8 := 4

abbrev rLaunch : UInt64 := 8
abbrev rOwner  : UInt64 := 40
abbrev rAmount : UInt64 := 72

/-- The team's tokens vest linearly over half a year (182.5 days) from the pool's opening. -/
abbrev vestLen : UInt64 := 15768000
/-- Smallest contribution: 0.01 SOL, 1 USDC. -/
abbrev minSol  : UInt64 := 10000000
abbrev minUsdc : UInt64 := 1000000

/-- What a venue may leave of what it was offered: at most one part in 100,000 (tokens; the quote of a USDC launch,
which stays in the quote vault). -/
@[inline] def dust (x : UInt64) : UInt64 := x / 100000
/-- What a SOL Finalize lets the venue leave of the pool's share: a few lamports of rounding (DAMM v2); they go to the
buyback destination. -/
abbrev solDust : UInt64 := 16
/-- Announce's least token amounts: 10^6 base units for the contributors, 10^4 for the pool. -/
abbrev minPresale : UInt64 := 1000000
abbrev minPool : UInt64 := 10000
/-- The window opens within 30 days of Announce and lasts at most 30 days. -/
abbrev maxDelay : UInt64 := 2592000
abbrev maxLen : UInt64 := 2592000
/-- The largest protocol a launch pins: its data account's bytes after the 45-byte header, which Finalize hashes
again (about 0.5 compute units a byte): 1 MiB, about 525k units, so that the hash and the heaviest venue's Finalize
stay well within the 1.4M a transaction may use. -/
abbrev maxProto : UInt64 := 1048576

/-- The fee, from what the pool takes: 5% of it, half (rounded down) to the treasury, the rest to the buyback pot. -/
@[inline] def feeOf (used : UInt64) : UInt64 := used / 20
@[inline] def treasuryCut (used : UInt64) : UInt64 := feeOf used / 2
@[inline] def buybackCut (used : UInt64) : UInt64 := feeOf used - treasuryCut used

-- The program's own errors
namespace E
abbrev badLaunch   : UInt64 := 1   -- not this launch's account (vault, quote vault, mint, receipt's launch)
abbrev badReceipt  : UInt64 := 2   -- the receipt is another contributor's, or not open
abbrev badParams   : UInt64 := 3   -- Announce: times, caps, or token amounts out of the rules
abbrev badMint     : UInt64 := 4   -- a mint authority, a freeze authority, or an extension that is not metadata
abbrev badVault    : UInt64 := 5   -- a token account the authority must hold is not plain, empty, or its own; or,
                                   -- after the calls, a vault has a delegate or a close authority
abbrev authSigned  : UInt64 := 6   -- the authority signed the transaction
abbrev notNow      : UInt64 := 7   -- the instruction is not open at this time or in this state
abbrev tooSmall    : UInt64 := 8   -- a contribution under the minimum
abbrev wrongQuote  : UInt64 := 9   -- a SOL instruction on a USDC launch, or the reverse; USDC where the build has none
abbrev wrongDest   : UInt64 := 10  -- a payment to a token account that is not the payee's
abbrev venue       : UInt64 := 11  -- a venue account is not the pinned one, or the pool is not fresh
abbrev remainder   : UInt64 := 12  -- the venue took less than it was offered, beyond the dust
abbrev notLocked   : UInt64 := 13  -- the LP is not burned, or the position not locked, after the call
abbrev supply      : UInt64 := 14  -- the vault does not hold the whole supply after Announce
abbrev moved       : UInt64 := 15  -- a call did not move exactly what it was asked to
abbrev badTable    : UInt64 := 16  -- Announce: an allocation of an unknown kind, or the table not the supply
abbrev notFrozen   : UInt64 := 17  -- Announce, Finalize: the protocol program is not the upgradeable loader's, can be
                                   -- upgraded, or is not the pinned one
abbrev wrongHash   : UInt64 := 18  -- Announce, Finalize: the protocol program's bytes are not the pinned ones
abbrev badDest     : UInt64 := 19  -- Finalize: a protocol account is not its destination's
abbrev counters    : UInt64 := 20  -- the launch's counters would pay back more than it holds
end E

/-! ## The build's constants -/

/-- What differs between builds. Keys are four little-endian words (`LeanLaunch.Keys`). -/
structure Net where
  /-- Seconds from Announce to the window's opening, at least. -/
  notice : UInt64
  /-- Seconds from the window's end to the finalize deadline. -/
  window : UInt64
  usdc : Keys.W
  /-- Where the fee goes: SOL launches pay lamports to these two addresses (direct moves from the launch; the buyback
  one also gets what the venue left of the pool's share), USDC launches to these two token accounts. On mainnet, two
  addresses the owner controls (`scripts/keys.mjs`). -/
  treasury : Keys.W
  buyback : Keys.W
  treasuryUsdc : Keys.W
  buybackUsdc : Keys.W
  /-- Does the build take USDC launches? (Mainnet: off until the owner's two addresses have USDC accounts.) -/
  usdcOn : Bool
  /-- The venue: 1 Lean AMM, 2 Raydium CPMM, 3 Meteora DAMM v2; its program id; and per venue, the accounts and
  terms this build pins. -/
  venue : UInt8
  venueProg : Keys.W
  cpmmConfig : Keys.W
  cpmmAuth : Keys.W
  cpmmFee : Keys.W

/-! ## Checks -/

/-- The clock's unix time. -/
@[inline] def clockNow : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let _ ← getClock buf
  loadU64 buf 32

/-- Which token program the 32 bytes at `p` name: 1 for SPL Token, 2 for Token-2022, 0 for neither. -/
@[noinline] def tokenKind (p : Ptr) : SolanaM UInt64 := do
  let w0 ← loadU64 p 0
  let w1 ← loadU64 p 8
  let w2 ← loadU64 p 16
  let w3 ← loadU64 p 24
  if w0 == TOKEN_PROG_W0 && w1 == TOKEN_PROG_W1 && w2 == TOKEN_PROG_W2 && w3 == TOKEN_PROG_W3 then return 1
  else if w0 == TOKEN_2022_W0 && w1 == TOKEN_2022_W1 && w2 == TOKEN_2022_W2 && w3 == TOKEN_2022_W3 then return 2
  else return 0

/-- `tokProg` is SPL Token or Token-2022, and the owner of `mint`. -/
@[noinline] def checkTokProg (tokProg mint : AccountView) : SolanaM Unit := do
  SolanaM.require ((← tokenKind tokProg.keyPtr) != 0) Err.incorrectProgramId
  requireOwner mint tokProg.keyPtr Err.incorrectProgramId

/-- `spl` is SPL Token. -/
@[inline] def checkSpl (spl : AccountView) : SolanaM Unit := do
  SolanaM.require ((← tokenKind spl.keyPtr) == 1) Err.incorrectProgramId

/-- After the calls of an instruction that signs for the authority: `acc` (the vault, the quote vault) is still the
authority's, with no delegate and no close authority. -/
@[noinline] def checkCustody (acc auth : AccountView) : SolanaM Unit := do
  requireKey auth (acc.dataPtr + 32) E.badVault
  SolanaM.require ((← AccountView.readDataU32 acc 72) == 0 && (← AccountView.readDataU32 acc 129) == 0) E.badVault

/-- `acc` is neither of the launch's vaults (the record at `d`). An instruction that does not name a vault requires
it of each of its accounts that is not the program's, so that no vault can stand in another account's place. -/
@[noinline] def notVault (acc : AccountView) (d : Ptr) : SolanaM Unit := do
  SolanaM.require (!(← pubkeyEq acc.keyPtr (d + lVault)) &&
    ((← loadU8 d lQuote) == 0 || !(← pubkeyEq acc.keyPtr (d + lQVault)))) E.badVault

/-- The extension entries of a Token-2022 mint from data offset `off`: every type is metadata pointer (18) or
token metadata (19), the two that all three venues accept and that have no part in a transfer. At most `fuel`
entries. -/
def mintExts (d : Ptr) (len off fuel : UInt64) : SolanaM Unit := do
  if h : fuel = 0 then
    SolanaM.fail E.badMint
  else if len < off + 4 then
    return ()
  else
    let t ← loadU16 d off
    if t == 0 then
      return ()
    else
      SolanaM.require (t == 18 || t == 19) E.badMint
      let l ← loadU16 d (off + 2)
      mintExts d len (off + 4 + l.toUInt64) (fuel - 1)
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

/-- The launched token: a mint of SPL Token or Token-2022 owned by `tokProg`, initialized, with no freeze authority,
(Token-2022) no extension but metadata, and no mint authority — or, when the launch hands the mint authority to its
protocol (`held` ≠ 0), the launch's authority as its mint authority. -/
@[noinline] def checkMint (tokProg mint auth : AccountView) (held : UInt8) : SolanaM Unit := do
  SolanaM.require ((← tokenKind tokProg.keyPtr) != 0) Err.incorrectProgramId
  requireOwner mint tokProg.keyPtr E.badMint
  SolanaM.require ((← AccountView.dataLen mint) >= 82) E.badMint
  SolanaM.require ((← AccountView.readDataU8 mint 45) == 1) E.badMint
  if held == 0 then
    SolanaM.require ((← AccountView.readDataU32 mint 0) == 0) E.badMint
  else
    SolanaM.require ((← AccountView.readDataU32 mint 0) == 1) E.badMint
    requireKey auth (mint.dataPtr + 4) E.badMint
  SolanaM.require ((← AccountView.readDataU32 mint 46) == 0) E.badMint
  mintExts mint.dataPtr (← AccountView.dataLen mint) 166 8

/-- A token account the authority holds, of `tokProg` and of the mint whose key is at `mint`: 165 bytes, or 170
with the immutable-owner extension alone; initialized and not frozen, not native, no delegate, no close authority,
empty. Nobody but the authority can ever take from it, close it or give it away. -/
@[noinline] def checkHeld (acc auth : AccountView) (prog mint : Ptr) : SolanaM Unit := do
  requireOwner acc prog E.badVault
  if (← AccountView.dataLen acc) != 165 then
    SolanaM.require ((← AccountView.dataLen acc) == 170) E.badVault
    SolanaM.require ((← AccountView.readDataU8 acc 165) == 2) E.badVault
    SolanaM.require ((← AccountView.readDataU32 acc 166) == 7) E.badVault
  SolanaM.require (← pubkeyEq acc.dataPtr mint) E.badVault
  requireKey auth (acc.dataPtr + 32) E.badVault
  SolanaM.require ((← AccountView.readDataU32 acc 72) == 0) E.badVault
  SolanaM.require ((← AccountView.readDataU8 acc 108) == 1) E.badVault
  SolanaM.require ((← AccountView.readDataU32 acc 109) == 0) E.badVault
  SolanaM.require ((← AccountView.readDataU32 acc 129) == 0) E.badVault
  SolanaM.require ((← AccountView.readDataU64 acc 64) == 0) E.badVault

/-- The temporary account a SOL Finalize wraps the raise into: an SPL Token native (wSOL) account of the
authority, 165 bytes, initialized, no delegate, no close authority, empty. -/
@[noinline] def checkWsol (acc auth spl : AccountView) : SolanaM Unit := do
  requireOwner acc spl.keyPtr E.badVault
  SolanaM.require ((← AccountView.dataLen acc) == 165) E.badVault
  SolanaM.require (← keyIs acc.dataPtr Keys.nativeMint) E.badVault
  requireKey auth (acc.dataPtr + 32) E.badVault
  SolanaM.require ((← AccountView.readDataU32 acc 72) == 0 && (← AccountView.readDataU8 acc 108) == 1 &&
    (← AccountView.readDataU32 acc 109) == 1 && (← AccountView.readDataU32 acc 129) == 0 &&
    (← AccountView.readDataU64 acc 64) == 0) E.badVault

/-- A token account (at least 165 bytes: none of this program's records) whose token owner is the key at
`owner`: where a payment to that owner may go, or a transfer from them may come from. -/
@[noinline] def checkOwnedBy (acc : AccountView) (owner : Ptr) (err : UInt64) : SolanaM Unit := do
  SolanaM.require ((← AccountView.dataLen acc) >= 165) err
  SolanaM.require (← pubkeyEq (acc.dataPtr + 32) owner) err

/-- What the token account `acc` holds; 0 if it is not one yet (under 72 bytes), as the protocol's LP account a
Finalize itself makes (CPMM): a read past an account's data faults. -/
@[noinline] def heldOr0 (acc : AccountView) : SolanaM UInt64 := do
  if (← AccountView.dataLen acc) >= 72 then AccountView.readDataU64 acc 64 else pure 0

/-- A writable, announced launch of this program. -/
@[noinline] def checkLaunch (launch : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireWritable launch
  requireOwner launch progId Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen launch) == launchSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 launch 0) == launchMagic) Err.uninitializedAccount

/-- A writable account of this program of a receipt's size. -/
@[noinline] def checkReceiptAccount (receipt : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireWritable receipt
  requireOwner receipt progId Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen receipt) == receiptSize) Err.invalidAccountData

/-- An open receipt of this launch, whose contributor is `owner`. -/
@[noinline] def checkReceipt (receipt launch owner : AccountView) (progId : Ptr) : SolanaM Unit := do
  checkReceiptAccount receipt progId
  SolanaM.require ((← AccountView.readDataU64 receipt 0) == receiptMagic) E.badReceipt
  requireKey launch (receipt.dataPtr + rLaunch) E.badLaunch
  requireKey owner (receipt.dataPtr + rOwner) E.badReceipt

/-- The launch's state and quote, as a check. -/
@[inline] def requireState (d : Ptr) (st : UInt8) : SolanaM Unit := do
  SolanaM.require ((← loadU8 d lState) == st) E.notNow

@[inline] def requireQuote (d : Ptr) (q : UInt8) : SolanaM Unit := do
  SolanaM.require ((← loadU8 d lQuote) == q) E.wrongQuote

/-- May the receipts be refunded at `now`: the window is over and the soft cap was missed, or the deadline has
passed; and the launch was not finalized. -/
@[noinline] def refundable (d : Ptr) (now : UInt64) : SolanaM Bool := do
  let st ← loadU8 d lState
  let fin := st == FINALIZED
  let missed := now >= (← loadU64 d lEnd) && (← loadU64 d lRaised) < (← loadU64 d lSoft)
  let late := now >= (← loadU64 d lDeadline)
  return (!fin && (missed || late))

/-! ## Movements, measured

The program does not take another program's word for what it moved. Each instruction reads, before any call, the
balances it will move; makes its calls; and ends by reading them again and requiring that exactly what it asked
for moved: nothing else, whatever the called programs did. -/

/-- `acc` holds `want` tokens. -/
@[noinline] def requireBalance (acc : AccountView) (want : UInt64) : SolanaM Unit := do
  SolanaM.require ((← AccountView.readDataU64 acc 64) == want) E.moved

/-- `acc` holds `want` lamports. -/
@[noinline] def requireLamports (acc : AccountView) (want : UInt64) : SolanaM Unit := do
  SolanaM.require ((← AccountView.lamports acc) == want) E.moved

/-- A transfer of `amt` tokens from an account of the authority, signed for it (measured by the caller). -/
@[inline] def paySigned (tokProg src mint dst auth : AccountView) (amt : UInt64) (dec : UInt8) (launchKey : Ptr)
    (bump : UInt8) : SolanaM Unit :=
  tokenTransferCheckedSigned tokProg src mint dst auth amt dec tagAuth launchKey bump

/-- A transfer of `amt` tokens from a signer's account, measured. -/
@[inline] def take (tokProg src mint dst owner : AccountView) (amt : UInt64) (dec : UInt8) : SolanaM Unit := do
  let sw ← checkedSub64 (← AccountView.readDataU64 src 64) amt E.moved
  let dw ← checkedAdd64 (← AccountView.readDataU64 dst 64) amt
  tokenTransferChecked tokProg src mint dst owner amt dec
  requireBalance src sw
  requireBalance dst dw

/-- The vault after Announce: the authority's, no delegate, no close authority, holding `want`. -/
@[noinline] def checkSealed (acc auth mint : AccountView) (want : UInt64) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq acc.dataPtr mint.keyPtr) E.supply
  requireKey auth (acc.dataPtr + 32) E.supply
  SolanaM.require ((← AccountView.readDataU32 acc 72) == 0 && (← AccountView.readDataU32 acc 129) == 0 &&
    (← AccountView.readDataU64 acc 64) == want) E.supply

/-- The pinned protocol program, checked on chain: of the upgradeable loader, with no upgrade authority (its data
account's option byte 0), at most `maxProto` bytes after the data account's 45-byte header, and the SHA-256 of those
bytes is the pinned one. Checked at Announce and again at Finalize. -/
@[noinline] def checkFrozen (prog pdata : AccountView) (hash : Ptr) : SolanaM Unit := do
  SolanaM.require (← keyIs prog.ownerPtr Keys.loaderUpg) E.notFrozen
  SolanaM.require ((← AccountView.dataLen prog) >= 36 && (← AccountView.readDataU32 prog 0) == 2) E.notFrozen
  requireKey pdata (prog.dataPtr + 4) E.notFrozen
  SolanaM.require (← keyIs pdata.ownerPtr Keys.loaderUpg) E.notFrozen
  let n ← AccountView.dataLen pdata
  SolanaM.require (n >= 45 && n - 45 <= maxProto && (← AccountView.readDataU32 pdata 0) == 3 &&
    (← AccountView.readDataU8 pdata 12) == 0) E.notFrozen
  SolanaM.require (← hashIs (pdata.dataPtr + 45) (n - 45) hash) E.wrongHash

/-! ## Announce -/

/-- The accounts of Announce. -/
structure AnnounceAccs where
  launch : AccountView
  launcher : AccountView
  launcherTok : AccountView
  vault : AccountView
  mint : AccountView
  auth : AccountView
  tokProg : AccountView
  team : AccountView

/-- One entry `i` of the allocation table (instruction data `46 + 9i`: kind, amount), copied into the record
(`lTable + 16i`) and added to its kind's total: presale buyers, pool, team, protocol. An empty entry (kind 0) has
no amount; any other kind is refused. -/
@[noinline] def allocate (d ix : Ptr) (i : UInt64) : SolanaM Unit := do
  let k ← loadU8 ix (46 + 9 * i)
  let n ← loadU64 ix (47 + 9 * i)
  storeU8 d (lTable + 16 * i) k
  storeU64 d (lTable + 16 * i + 8) n
  if k == 0 then
    SolanaM.require (n == 0) E.badTable
  else
    SolanaM.require (k <= kProtocol) E.badTable
    let f := if k == kPresale then lPresale else if k == kPool then lPool else if k == kTeam then lTeamAmt
      else lProtoTok
    storeU64 d f (← checkedAdd64 (← loadU64 d f) n)

/-- Everything Announce checks of its terms, read back from the record: the window opens at least `notice` after
now (and within `maxDelay`) and closes after it opens (within `maxLen`); `0 < soft ≤ hard`; contributors get at least
`minPresale` tokens and the pool `minPool`; the four totals are the whole
supply; the team gets at most a tenth of it; the pool's share of what is used is at most 95% (the rest of the
raise after the 5% fee goes to the protocol), all of it without a protocol; the pool's tokens are that share of
the contributors', so that it opens at their price; without a protocol, nothing is handed over. Answers the
deadline. -/
@[noinline] def announceTerms (d ix : Ptr) (now notice window supply : UInt64) : SolanaM UInt64 := do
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
    SolanaM.require (tProto == 0 && bps == 9500 && (← loadU8 ix 42) == 0 && (← loadU8 ix 43) == 0) E.badTable
  else
    SolanaM.require ((← loadU8 ix 42) <= 1 && (← loadU8 ix 43) <= 1 && (← loadU8 ix 44) <= 32) E.badParams
  return deadline

/-- Announce: the launch's record, written once — its terms, its allocation table, and the protocol it pins (its
program id, the SHA-256 of its bytes, and the address derived from it with the stated seeds, where its allocation
will go); then the whole supply from the launcher into the vault, and a signed transfer of nothing back, which
succeeds only if the authority is the address of this launch's seeds.

Data (196 bytes): `[op, bump, start u64, end u64, soft u64, hard u64, pool share of the raise in basis points
u64, mint mode u8 (0: revoked; 1: held by the authority, handed to the protocol), LP mode u8 (0: burned or locked;
1: handed to the protocol), seed length u8, bump of the destination u8, six allocations (kind u8, amount u64),
protocol program id (32; zero: none), SHA-256 of its bytes (32), seeds (32)]`. -/
@[noinline] def announce (launch launcher launcherTok vault mint auth tokProg team quoteVault quoteMint pprog pdata : AccountView)
    (quote : UInt8) (notice window : UInt64) (venue : UInt8) (progId ix : Ptr) : SolanaM Unit := do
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
  -- the DAMM v2 build does not yet hand a position over (its NFT's account cannot be made before the pool)
  SolanaM.require (venue != 3 || (← loadU8 ix 43) == 0) E.badParams
  checkMint a.tokProg a.mint a.auth held
  checkHeld a.vault a.auth a.tokProg.keyPtr a.mint.keyPtr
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
  let d := a.launch.dataPtr
  zeroWords d 0 75
  allocate d ix 0
  allocate d ix 1
  allocate d ix 2
  allocate d ix 3
  allocate d ix 4
  allocate d ix 5
  let deadline ← announceTerms d ix now notice window supply
  storeU64 d lPoolBps (← loadU64 ix 34)
  storeU8 d lMintMode held
  storeU8 d lLpMode (← loadU8 ix 43)
  storeU8 d lSeedLen (← loadU8 ix 44)
  storeU8 d lDestBump (← loadU8 ix 45)
  copyKey (d + lProto) (ix + 100)
  copyKey (d + lElfHash) (ix + 132)
  copyKey (d + lSeeds) (ix + 164)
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
  storeU64 d lStart (← loadU64 ix 2)
  storeU64 d lEnd (← loadU64 ix 10)
  storeU64 d lDeadline deadline
  storeU64 d lSoft (← loadU64 ix 18)
  storeU64 d lHard (← loadU64 ix 26)
  storeU64 d lVest vestLen
  let base ← AccountView.lamports a.launch
  storeU64 d lBase (if quote == 0 then base else 0)
  tokenTransferChecked a.tokProg a.launcherTok a.mint a.vault a.launcher supply dec
  tokenTransferCheckedSigned a.tokProg a.vault a.mint a.launcherTok a.auth 0 dec tagAuth a.launch.keyPtr bump
  -- what the calls left: the mint as it was checked, of the same supply; the whole supply in the vault, sealed
  checkMint a.tokProg a.mint a.auth held
  SolanaM.require ((← AccountView.readDataU64 a.mint 36) == supply) E.supply
  checkSealed a.vault a.auth a.mint supply
  if quote != 0 then checkCustody quoteVault a.auth

/-! ## Contribute -/

/-- The receipt of a contribution: a new one (magic 0) must sign; an existing one must be this launch's and this
contributor's. Writes the receipt's keys and new amount and the launch's raised and open count. -/
@[noinline] def record (launch receipt contributor : AccountView) (progId : Ptr) (amount : UInt64) : SolanaM Unit := do
  checkReceiptAccount receipt progId
  requireSigner contributor
  let d := launch.dataPtr
  let isNew := (← AccountView.readDataU64 receipt 0) == 0
  if isNew then
    requireSigner receipt
  else
    checkReceipt receipt launch contributor progId
  let old ← if isNew then pure 0 else AccountView.readDataU64 receipt rAmount
  let amount' ← checkedAdd64 old amount
  let raised' ← checkedAdd64 (← loadU64 d lRaised) amount
  let open' ← checkedAdd64 (← loadU64 d lOpen) (if isNew then 1 else 0)
  storeU64 d lRaised raised'
  storeU64 d lOpen open'
  let r := receipt.dataPtr
  storeU64 r 0 receiptMagic
  copyKey (r + rLaunch) launch.keyPtr
  copyKey (r + rOwner) contributor.keyPtr
  storeU64 r rAmount amount'

/-- The window is open and the contribution is at least the minimum. -/
@[noinline] def contributeChecks (launch : AccountView) (progId : Ptr) (q : UInt8) (amount min : UInt64) :
    SolanaM Unit := do
  checkLaunch launch progId
  let d := launch.dataPtr
  requireState d ANNOUNCED
  requireQuote d q
  SolanaM.require ((← loadU64 d lPaidBack) == 0) E.counters
  let now ← clockNow
  SolanaM.require (now >= (← loadU64 d lStart) && now < (← loadU64 d lEnd)) E.notNow
  SolanaM.require (amount >= min) E.tooSmall

@[noinline] def contributeSol (launch receipt contributor sysProg : AccountView) (progId : Ptr) (amount : UInt64) :
    SolanaM Unit := do
  contributeChecks launch progId 0 amount minSol
  checkSystemProg sysProg
  notVault contributor launch.dataPtr
  notVault sysProg launch.dataPtr
  record launch receipt contributor progId amount
  let before ← AccountView.lamports launch
  systemTransfer sysProg contributor launch amount
  SolanaM.require ((← AccountView.lamports launch) == (← checkedAdd64 before amount)) E.moved

@[noinline] def contributeUsdc (launch receipt contributor src quoteVault usdc tokProg : AccountView) (progId : Ptr)
    (amount : UInt64) : SolanaM Unit := do
  contributeChecks launch progId 1 amount minUsdc
  let d := launch.dataPtr
  requireKey quoteVault (d + lQVault) E.badLaunch
  SolanaM.require ((← tokenKind tokProg.keyPtr) == 1) Err.incorrectProgramId
  checkOwnedBy src contributor.keyPtr E.wrongDest
  notVault src d
  notVault contributor d
  notVault usdc d
  notVault tokProg d
  record launch receipt contributor progId amount
  let holder ← AccountView.readDataU64 quoteVault 32
  let h1 ← AccountView.readDataU64 quoteVault 40
  let h2 ← AccountView.readDataU64 quoteVault 48
  let h3 ← AccountView.readDataU64 quoteVault 56
  take tokProg src usdc quoteVault contributor amount (← loadU8 d lQDec)
  -- the quote vault keeps its holder, with no delegate and no close authority
  SolanaM.require (← keyIs (quoteVault.dataPtr + 32) (holder, h1, h2, h3)) E.badVault
  SolanaM.require ((← AccountView.readDataU32 quoteVault 72) == 0 && (← AccountView.readDataU32 quoteVault 129) == 0)
    E.badVault

/-! ## Claim, Refund -/

/-- A contributor's share after Finalize: tokens `⌊amount · t_presale / raised⌋` and quote back
`⌊amount · (raised − used) / raised⌋`. Both round down, so all receipts together never take more than the
contributors' tokens, nor more than the excess. -/
@[noinline] def shares (d : Ptr) (amount : UInt64) : SolanaM (UInt64 × UInt64) := do
  let raised ← loadU64 d lRaised
  let used ← loadU64 d lUsed
  SolanaM.require (used <= raised) E.counters
  let tok ← mulDiv64 amount (← loadU64 d lPresale) raised
  let back ← mulDiv64 amount (raised - used) raised
  return (tok, back)

/-- The receipt settled: its counters added to the launch's, its record zeroed. -/
@[noinline] def settle (d : Ptr) (receipt : AccountView) (tok back : UInt64) : SolanaM Unit := do
  let paid ← checkedAdd64 (← loadU64 d lPaidBack) back
  let raised ← loadU64 d lRaised
  let used ← loadU64 d lUsed
  let fin := (← loadU8 d lState) == FINALIZED
  let cap ← checkedSub64 raised (if fin then used else 0) E.counters
  SolanaM.require (paid <= cap) E.counters
  let claimed ← checkedAdd64 (← loadU64 d lClaimed) tok
  SolanaM.require (tok == 0 || claimed <= (← loadU64 d lPresale)) E.counters
  storeU64 d lClaimed claimed
  storeU64 d lPaidBack paid
  storeU64 d lOpen (← checkedSub64 (← loadU64 d lOpen) 1 Err.arithmeticOverflow)
  zeroWords receipt.dataPtr 0 10

/-- What a claim checks of its launch, receipt and token accounts (the tokens go to an account of the contributor's of
the launch's mint); answers the receipt's tokens and quote back. -/
@[noinline] def claimChecks (launch receipt owner dest vault mint tokProg : AccountView) (progId : Ptr) (q : UInt8) :
    SolanaM (UInt64 × UInt64) := do
  checkLaunch launch progId
  checkTokProg tokProg mint
  let d := launch.dataPtr
  requireState d FINALIZED
  requireQuote d q
  checkReceipt receipt launch owner progId
  requireKey vault (d + lVault) E.badLaunch
  requireKey mint (d + lMint) E.badLaunch
  checkOwnedBy dest owner.keyPtr E.wrongDest
  SolanaM.require (← pubkeyEq dest.dataPtr mint.keyPtr) E.wrongDest
  shares d (← AccountView.readDataU64 receipt rAmount)

@[noinline] def claimSol (launch receipt owner dest vault mint auth tokProg : AccountView) (progId : Ptr) :
    SolanaM Unit := do
  let (tok, back) ← claimChecks launch receipt owner dest vault mint tokProg progId 0
  checkCustody vault auth
  let d := launch.dataPtr
  let vw ← checkedSub64 (← AccountView.readDataU64 vault 64) tok E.moved
  let dw ← checkedAdd64 (← AccountView.readDataU64 dest 64) tok
  let ow ← checkedAdd64 (← checkedAdd64 (← AccountView.lamports owner) back) (← AccountView.lamports receipt)
  settle d receipt tok back
  paySigned tokProg vault mint dest auth tok (← loadU8 d lDec) launch.keyPtr (← loadU8 d lBump)
  moveLamports launch owner back
  moveLamports receipt owner (← AccountView.lamports receipt)
  requireBalance vault vw
  requireBalance dest dw
  requireLamports owner ow
  checkCustody vault auth

@[noinline] def claimUsdc (launch receipt owner dest vault mint auth tokProg qDest quoteVault usdc spl : AccountView)
    (progId : Ptr) : SolanaM Unit := do
  let (tok, back) ← claimChecks launch receipt owner dest vault mint tokProg progId 1
  checkSpl spl
  let d := launch.dataPtr
  requireKey quoteVault (d + lQVault) E.badLaunch
  checkCustody vault auth
  checkCustody quoteVault auth
  checkOwnedBy qDest owner.keyPtr E.wrongDest
  SolanaM.require (← pubkeyEq qDest.dataPtr quoteVault.dataPtr) E.wrongDest
  let vw ← checkedSub64 (← AccountView.readDataU64 vault 64) tok E.moved
  let dw ← checkedAdd64 (← AccountView.readDataU64 dest 64) tok
  let qw ← checkedSub64 (← AccountView.readDataU64 quoteVault 64) back E.moved
  let qdw ← checkedAdd64 (← AccountView.readDataU64 qDest 64) back
  let ow ← checkedAdd64 (← AccountView.lamports owner) (← AccountView.lamports receipt)
  settle d receipt tok back
  paySigned tokProg vault mint dest auth tok (← loadU8 d lDec) launch.keyPtr (← loadU8 d lBump)
  paySigned spl quoteVault usdc qDest auth back (← loadU8 d lQDec) launch.keyPtr (← loadU8 d lBump)
  moveLamports receipt owner (← AccountView.lamports receipt)
  requireBalance vault vw
  requireBalance dest dw
  requireBalance quoteVault qw
  requireBalance qDest qdw
  requireLamports owner ow
  checkCustody vault auth
  checkCustody quoteVault auth

/-- What a refund checks and records; answers the amount to pay back. -/
@[noinline] def refundChecks (launch receipt owner : AccountView) (progId : Ptr) (q : UInt8) : SolanaM UInt64 := do
  checkLaunch launch progId
  let d := launch.dataPtr
  requireQuote d q
  checkReceipt receipt launch owner progId
  SolanaM.require (← refundable d (← clockNow)) E.notNow
  AccountView.readDataU64 receipt rAmount

@[noinline] def refundSol (launch receipt owner : AccountView) (progId : Ptr) : SolanaM Unit := do
  let amount ← refundChecks launch receipt owner progId 0
  settle launch.dataPtr receipt 0 amount
  moveLamports launch owner amount
  moveLamports receipt owner (← AccountView.lamports receipt)

@[noinline] def refundUsdc (launch receipt owner qDest quoteVault usdc auth spl : AccountView) (progId : Ptr) :
    SolanaM Unit := do
  let amount ← refundChecks launch receipt owner progId 1
  checkSpl spl
  let d := launch.dataPtr
  requireKey quoteVault (d + lQVault) E.badLaunch
  checkCustody quoteVault auth
  checkOwnedBy qDest owner.keyPtr E.wrongDest
  notVault qDest d
  notVault owner d
  notVault usdc d
  notVault auth d
  notVault spl d
  let qw ← checkedSub64 (← AccountView.readDataU64 quoteVault 64) amount E.moved
  let qdw ← checkedAdd64 (← AccountView.readDataU64 qDest 64) amount
  let ow ← checkedAdd64 (← AccountView.lamports owner) (← AccountView.lamports receipt)
  settle d receipt 0 amount
  paySigned spl quoteVault usdc qDest auth amount (← loadU8 d lQDec) launch.keyPtr (← loadU8 d lBump)
  moveLamports receipt owner (← AccountView.lamports receipt)
  requireBalance quoteVault qw
  requireBalance qDest qdw
  requireLamports owner ow
  checkCustody quoteVault auth

/-! ## Reclaim, TeamClaim -/

/-- The launcher takes the supply back: before the window opens (a cancel: there are no receipts yet), or once the
receipts are refundable. Signed by the launcher; the launch is then RECLAIMED and takes nothing more. -/
@[noinline] def reclaim (launch launcher launcherTok vault mint auth tokProg : AccountView) (progId : Ptr) :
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
  let lw ← checkedAdd64 (← AccountView.readDataU64 launcherTok 64) all
  storeU8 d lState RECLAIMED
  paySigned tokProg vault mint launcherTok auth all (← loadU8 d lDec) launch.keyPtr (← loadU8 d lBump)
  requireBalance vault 0
  requireBalance launcherTok lw
  checkCustody vault auth

/-- The team's tokens vested at `now`: `⌊t_team · min(now − opened, vestLen) / vestLen⌋`. -/
@[noinline] def vested (d : Ptr) (now : UInt64) : SolanaM UInt64 := do
  let opened ← loadU64 d lOpened
  let len ← loadU64 d lVest
  let el := if now <= opened then 0 else now - opened
  mulDiv64 (← loadU64 d lTeamAmt) (if el < len then el else len) len

/-- Pays the team what has vested and not been paid, to a token account of the team recipient fixed at
Announce. Anyone may send it. -/
@[noinline] def teamClaim (launch teamTok vault mint auth tokProg : AccountView) (progId : Ptr) : SolanaM Unit := do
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
  let tw ← checkedAdd64 (← AccountView.readDataU64 teamTok 64) due
  storeU64 d lTeamClaimed v
  paySigned tokProg vault mint teamTok auth due (← loadU8 d lDec) launch.keyPtr (← loadU8 d lBump)
  requireBalance vault vw
  requireBalance teamTok tw
  checkCustody vault auth

/-! ## Finalize: what every venue shares -/

/-- The accounts of a Finalize before the venue's own. -/
structure FinAccs where
  launch : AccountView
  /-- Anyone; receives what is left of what it lent the authority for the venue's rent, and the temporary wSOL
  account's rent. -/
  finalizer : AccountView
  auth : AccountView
  vault : AccountView
  mint : AccountView
  tokProg : AccountView
  /-- SOL: a native token account of the authority, empty (the raise is wrapped into it); USDC: the quote vault. -/
  quoteSrc : AccountView
  quoteMint : AccountView
  spl : AccountView
  sysProg : AccountView
  treasury : AccountView
  buyback : AccountView
  venueProg : AccountView

/-- The protocol a launch pins, and where its allocation goes: its program, that program's data account (the
upgradeable loader's), the destination (the address derived from it), and the destination's token accounts for
the launched token, the quote (USDC launches) and the LP (when the LP is handed over). An account a launch does
not use may be any account. -/
structure ProtoAccs where
  prog : AccountView
  pdata : AccountView
  dest : AccountView
  tok : AccountView
  quote : AccountView
  lp : AccountView

/-- Does the launch pin a protocol? -/
@[inline] def declared (d : Ptr) : SolanaM Bool := do return !(← keyIs (d + lProto) (0, 0, 0, 0))

/-- What a Finalize offers the venue (the pool's share of the raise, and the pool's tokens), the protocol's share
of the raise, and the balances the end of the instruction is measured against: the vault, the purse (SOL: the
launch's lamports; USDC: the quote vault), the two fee accounts (SOL: lamports; USDC: tokens), and the protocol's
three accounts (SOL: the destination's lamports for the quote). -/
structure Offer where
  quote : UInt64
  tokens : UInt64
  proto : UInt64
  vault0 : UInt64
  purse0 : UInt64
  treasury0 : UInt64
  buyback0 : UInt64
  ptok0 : UInt64
  pquote0 : UInt64
  plp0 : UInt64

/-- Everything a Finalize checks before it moves anything, and the record it writes: state FINALIZED, `used =
min(raised, hard)`, the time it opened, the pool. With a protocol: its program is frozen and is the pinned build,
and its accounts are its destination's. Then (SOL) the pool's share is wrapped into the temporary account. -/
@[inline] def finalizeBegin (a : FinAccs) (p : ProtoAccs) (pool : AccountView) (feeKind : UInt8) (progId : Ptr) :
    SolanaM Offer := do
  checkLaunch a.launch progId
  let d := a.launch.dataPtr
  requireState d ANNOUNCED
  let now ← clockNow
  let raised ← loadU64 d lRaised
  SolanaM.require (now >= (← loadU64 d lEnd) && now < (← loadU64 d lDeadline) && raised >= (← loadU64 d lSoft) &&
    (← loadU64 d lPaidBack) == 0) E.notNow
  requireKey a.vault (d + lVault) E.badLaunch
  requireKey a.mint (d + lMint) E.badLaunch
  checkTokProg a.tokProg a.mint
  SolanaM.require ((← tokenKind a.spl.keyPtr) == 1) Err.incorrectProgramId
  checkSystemProg a.sysProg
  SolanaM.require (!(← AccountView.isSigner a.auth)) E.authSigned
  let hard ← loadU64 d lHard
  let used := if raised < hard then raised else hard
  let q ← loadU8 d lQuote
  -- the fee destinations and the quote mint are the build's, for this launch's quote (`finalizeKeys`)
  SolanaM.require (q == feeKind) E.wrongQuote
  checkCustody a.vault a.auth
  if q == 0 then
    checkWsol a.quoteSrc a.auth a.spl
  else
    requireKey a.quoteSrc (d + lQVault) E.badLaunch
    checkCustody a.quoteSrc a.auth
  let dec ← declared d
  if dec then
    requireKey p.prog (d + lProto) E.notFrozen
    checkFrozen p.prog p.pdata (d + lElfHash)
    requireKey p.dest (d + lDest) E.badDest
    checkOwnedBy p.tok (d + lDest) E.badDest
    if q != 0 then checkOwnedBy p.quote (d + lDest) E.badDest
  SolanaM.require ((← loadU64 d lPoolBps) <= 9500) E.badParams
  let poolQ ← if dec then mulDiv64 used (← loadU64 d lPoolBps) 10000 else pure (used - feeOf used)
  let vault0 ← AccountView.readDataU64 a.vault 64
  let purse0 ← if q == 0 then AccountView.lamports a.launch else AccountView.readDataU64 a.quoteSrc 64
  let treasury0 ← if q == 0 then AccountView.lamports a.treasury else AccountView.readDataU64 a.treasury 64
  let buyback0 ← if q == 0 then AccountView.lamports a.buyback else AccountView.readDataU64 a.buyback 64
  let ptok0 ← AccountView.readDataU64 p.tok 64
  let pquote0 ← if q == 0 then AccountView.lamports p.dest else AccountView.readDataU64 p.quote 64
  let plp0 ← heldOr0 p.lp
  let tokens ← loadU64 d lPool
  storeU8 d lState FINALIZED
  storeU64 d lUsed used
  storeU64 d lOpened now
  copyKey (d + lPoolKey) pool.keyPtr
  if q == 0 then
    moveLamports a.launch a.auth poolQ
    transferSigned a.sysProg a.auth a.quoteSrc a.launch poolQ (← loadU8 d lBump)
    syncNative a.spl a.quoteSrc
  return { quote := poolQ, tokens := tokens, proto := used - feeOf used - poolQ, vault0 := vault0, purse0 := purse0,
           treasury0 := treasury0, buyback0 := buyback0, ptok0 := ptok0, pquote0 := pquote0, plp0 := plp0 }

/-- Right after the venue call (SOL): the venue took the offer from the wrapped account, but for at most `solDust`
lamports. Answers what it left (0 for USDC). -/
@[inline] def measureWsol (a : FinAccs) : SolanaM UInt64 := do
  if (← loadU8 a.launch.dataPtr lQuote) == 0 then
    let left ← AccountView.readDataU64 a.quoteSrc 64
    SolanaM.require (left <= solDust) E.remainder
    return left
  else
    return 0

/-- `x` rose from `x0` by exactly `n` (no wraparound). -/
@[inline] def rose (x x0 n : UInt64) : Bool := x0 <= x && x - x0 == n

/-- The end of every Finalize: (SOL) the temporary wSOL account closed to the authority, with what the venue left
of it (`left`); with a protocol, its tokens and (USDC) its share of the raise, and the mint authority if the launch
holds it; (SOL) `left` back from the authority to the launch; (USDC) the fee, two token transfers from the quote
vault; what is left of the authority's lamports back to the finalizer; then, after the last call, (SOL) the fee and
the protocol's share, direct lamport moves from the launch: `⌊used/20⌋/2` to the treasury, the rest of `⌊used/20⌋`
and `left` to the buyback destination (credited even if executable, which a System transfer's write-back is not);
then the measurements: the vault gave the pool its tokens but for at most the dust, and the protocol
exactly its tokens; the purse paid exactly `used` (SOL), or `used` but for at most the venue's dust (USDC); each fee
destination got exactly its part (and the buyback destination `left`), the protocol exactly its share, and the mint
authority is the protocol's destination. -/
@[inline] def finalizeEnd (a : FinAccs) (p : ProtoAccs) (o : Offer) (left : UInt64) : SolanaM Unit := do
  let d := a.launch.dataPtr
  let bump ← loadU8 d lBump
  let used ← loadU64 d lUsed
  let q ← loadU8 d lQuote
  let dec ← declared d
  let ptoks ← loadU64 d lProtoTok
  if q == 0 then
    closeSigned a.spl a.quoteSrc a.auth a.auth a.launch.keyPtr bump
  if dec then
    paySigned a.tokProg a.vault a.mint p.tok a.auth ptoks (← loadU8 d lDec) a.launch.keyPtr bump
    if q != 0 then
      paySigned a.spl a.quoteSrc a.quoteMint p.quote a.auth o.proto (← loadU8 d lQDec) a.launch.keyPtr bump
    if (← loadU8 d lMintMode) != 0 then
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
  SolanaM.require (poolTaken <= o.tokens && o.tokens - poolTaken <= dust o.tokens) E.remainder
  let pPaid ← checkedSub64 o.purse0
    (← if q == 0 then AccountView.lamports a.launch else AccountView.readDataU64 a.quoteSrc 64) E.remainder
  SolanaM.require (pPaid <= used && used - pPaid <= (if q == 0 then 0 else dust o.quote)) E.remainder
  let t1 ← if q == 0 then AccountView.lamports a.treasury else AccountView.readDataU64 a.treasury 64
  let b1 ← if q == 0 then AccountView.lamports a.buyback else AccountView.readDataU64 a.buyback 64
  SolanaM.require (rose t1 o.treasury0 (treasuryCut used) && rose b1 o.buyback0 (buybackCut used + if q == 0 then left else 0))
    E.moved
  if dec then
    SolanaM.require (rose (← AccountView.readDataU64 p.tok 64) o.ptok0 ptoks) E.moved
    let pq ← if q == 0 then AccountView.lamports p.dest else AccountView.readDataU64 p.quote 64
    SolanaM.require (rose pq o.pquote0 o.proto) E.moved
    if (← loadU8 d lMintMode) != 0 then
      SolanaM.require ((← AccountView.readDataU32 a.mint 0) == 1) E.moved
      SolanaM.require (← pubkeyEq (a.mint.dataPtr + 4) (d + lDest)) E.moved
  checkCustody a.vault a.auth
  if q != 0 then checkCustody a.quoteSrc a.auth

/-- After the calls: the pool is the venue's, its record names `qv` (at `off`) as its vault, a token account of the
quote mint (SOL: the native mint; USDC: the quote vault's), and `qv` rose from `got0` (what it held before the
venue's call, `heldOr0`) by the pool's share of the raise (`want`) but for at most `solDust` (SOL) or the dust
(USDC): the raise reached the pool. (SOL: the wSOL quote source is closed by now, its data gone; it is not read.) -/
@[inline] def poolGot (a : FinAccs) (pool qv : AccountView) (off want got0 : UInt64) : SolanaM Unit := do
  requireOwner pool a.venueProg.keyPtr E.venue
  requireKey qv (pool.dataPtr + off) E.venue
  let q ← loadU8 a.launch.dataPtr lQuote
  let mintOk ← (if q == 0 then keyIs qv.dataPtr Keys.nativeMint else pubkeyEq qv.dataPtr a.quoteSrc.dataPtr)
  let got ← checkedSub64 (← AccountView.readDataU64 qv 64) got0 E.remainder
  SolanaM.require mintOk E.venue
  SolanaM.require (want <= got || want - got <= (if q == 0 then solDust else dust want)) E.remainder

/-- Does the launch hand its LP to its protocol (rather than burn or lock it)? -/
@[inline] def lpHanded (d : Ptr) : SolanaM Bool := do
  if (← declared d) then return (← loadU8 d lLpMode) != 0 else return false

/-- The LP the venue minted to `lp` (a token account of SPL Token, of `lpMint`, the authority's), burned whole. -/
@[inline] def burnLp (a : FinAccs) (lp lpMint : AccountView) : SolanaM Unit := do
  requireOwner lp a.spl.keyPtr E.notLocked
  SolanaM.require ((← AccountView.dataLen lp) >= 165) E.notLocked
  requireKey lpMint lp.dataPtr E.notLocked
  requireKey a.auth (lp.dataPtr + 32) E.notLocked
  let n ← AccountView.readDataU64 lp 64
  SolanaM.require (n > 0) E.notLocked
  burnSigned a.spl lp lpMint a.auth n a.launch.keyPtr (← loadU8 a.launch.dataPtr lBump)

/-- The LP the venue minted to `lp`, handed whole to the protocol's LP account `to`, measured. Answers the amount. -/
@[inline] def handLp (a : FinAccs) (lp lpMint to : AccountView) (prog : AccountView) (dec : UInt8) : SolanaM UInt64 := do
  requireKey a.auth (lp.dataPtr + 32) E.notLocked
  let n ← AccountView.readDataU64 lp 64
  SolanaM.require (n > 0) E.notLocked
  paySigned prog lp lpMint to a.auth n dec a.launch.keyPtr (← loadU8 a.launch.dataPtr lBump)
  return n

/-- The end of the instruction: the pool is the venue's and its record names the LP mint (at `lpOff`); the LP account
the venue minted to holds nothing, is still the authority's and of the LP mint; burned, no LP exists any more (the
mint's supply is 0); handed over, the protocol's LP account, of the LP mint, holds it all (`n` more than before, and
the whole supply). -/
@[inline] def lpBurned (a : FinAccs) (p : ProtoAccs) (o : Offer) (pool : AccountView) (lpOff : UInt64)
    (lp lpMint : AccountView) (n : UInt64) : SolanaM Unit := do
  requireOwner pool a.venueProg.keyPtr E.notLocked
  requireKey lpMint (pool.dataPtr + lpOff) E.notLocked
  requireKey a.auth (lp.dataPtr + 32) E.notLocked
  requireKey lpMint lp.dataPtr E.notLocked
  SolanaM.require ((← AccountView.readDataU64 lp 64) == 0) E.notLocked
  SolanaM.require ((← AccountView.dataLen lpMint) >= 82) E.notLocked
  let supply ← AccountView.readDataU64 lpMint 36
  if (← lpHanded a.launch.dataPtr) then
    checkOwnedBy p.lp (a.launch.dataPtr + lDest) E.badDest
    requireKey lpMint p.lp.dataPtr E.notLocked
    let held ← AccountView.readDataU64 p.lp 64
    SolanaM.require (n > 0 && rose held o.plp0 n && held == supply) E.notLocked
  else
    SolanaM.require (supply == 0) E.notLocked

/-- Burn the LP, or hand it to the protocol: answers the amount handed (0 when burned). -/
@[inline] def lpOut (a : FinAccs) (p : ProtoAccs) (lp lpMint : AccountView) : SolanaM UInt64 := do
  if (← lpHanded a.launch.dataPtr) then
    handLp a lp lpMint p.lp a.spl 9
  else
    burnLp a lp lpMint
    return 0

/-- The two sides of a pool in the venue's order: the quote first when `qFirst`. -/
@[inline] def side (qFirst : Bool) (q t : AccountView) : AccountView × AccountView := if qFirst then (q, t) else (t, q)
@[inline] def sideN (qFirst : Bool) (q t : UInt64) : UInt64 × UInt64 := if qFirst then (q, t) else (t, q)

/-! ## Finalize on the Lean AMM -/

/-- The fee of the pools this build opens on the Lean AMM, hundredths of a percent: 1%. -/
abbrev ammFee : UInt16 := 100
abbrev ammMagic : UInt64 := 0x314d4d414e41454c  -- "LEANAMM1"

/-- The Lean AMM's accounts: a pool its OpenPool made (fresh, of this build's fee, of the two mints), its
authority, its two vaults in its order, its LP mint, and the authority's LP account. -/
structure AmmAccs where
  pool : AccountView
  ammAuth : AccountView
  vaultA : AccountView
  vaultB : AccountView
  lpMint : AccountView
  lpAcct : AccountView

/-- The AMM's `Deposit` of both sides, signed for the authority: a fresh pool's first deposit takes exactly
`maxA` and `maxB`. -/
@[inline] def ammDeposit (a : FinAccs) (v : AmmAccs) (qFirst : Bool) (o : Offer) : SolanaM Unit := do
  let buf ← stackAlloc 1160
  let metas := buf + 40
  let infos := buf + 264
  let data := buf + 1048
  let (mA, mB) := side qFirst a.quoteMint a.mint
  let (uA, uB) := side qFirst a.quoteSrc a.vault
  let (pA, pB) := side qFirst a.spl a.tokProg
  let (xA, xB) := sideN qFirst o.quote o.tokens
  storeU8 data 0 1
  storeU64 data 1 xA
  storeU64 data 9 xB
  storeU64 data 17 0
  put metas infos 0 a.auth 0 1
  put metas infos 1 v.pool 1 0
  put metas infos 2 v.ammAuth 0 0
  put metas infos 3 mA 0 0
  put metas infos 4 mB 0 0
  put metas infos 5 v.vaultA 1 0
  put metas infos 6 v.vaultB 1 0
  put metas infos 7 uA 1 0
  put metas infos 8 uB 1 0
  put metas infos 9 v.lpMint 1 0
  put metas infos 10 v.lpAcct 1 0
  put metas infos 11 a.spl 0 0
  put metas infos 12 pA 0 0
  put metas infos 13 pB 0 0
  invokeAuth buf a.venueProg metas infos 14 data 25 (data + 32) a.launch.keyPtr (← loadU8 a.launch.dataPtr lBump)

/-- The pool: the pinned AMM's, fresh (no reserves, no shares, not a curve), of this build's fee and the two mints in
the order the instruction says (`ix[1]`: the quote first). Answers that order. -/
@[inline] def ammPool (a : FinAccs) (v : AmmAccs) (ix : Ptr) : SolanaM Bool := do
  requireOwner v.pool a.venueProg.keyPtr E.venue
  SolanaM.require ((← AccountView.dataLen v.pool) == 256) E.venue
  let pd := v.pool.dataPtr
  let qFirst := (← loadU8 ix 1) != 0
  let (mA, mB) := side qFirst a.quoteMint a.mint
  SolanaM.require ((← loadU64 pd 0) == ammMagic && (← loadU16 pd 12) == ammFee) E.venue
  SolanaM.require ((← loadU64 pd 208) == 0 && (← loadU64 pd 216) == 0 && (← loadU64 pd 224) == 0 &&
    (← loadU64 pd 232) == 0 && (← loadU64 pd 240) == 0) E.venue
  requireKey mA (pd + 16) E.venue
  requireKey mB (pd + 48) E.venue
  return qFirst

@[noinline] def finalizeAmm (launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
    venueProg pool ammAuth vaultA vaultB lpMint lpAcct pprog pdata pdest ptok pquote plp : AccountView) (feeKind : UInt8) (progId ix : Ptr) :
    SolanaM Unit := do
  let p : ProtoAccs := ⟨pprog, pdata, pdest, ptok, pquote, plp⟩
  let a : FinAccs := ⟨launch, finalizer, auth, vault, mint, tokProg, quoteSrc, quoteMint, spl, sysProg, treasury,
    buyback, venueProg⟩
  let v : AmmAccs := ⟨pool, ammAuth, vaultA, vaultB, lpMint, lpAcct⟩
  let qFirst ← ammPool a v ix
  let got0 ← heldOr0 (if qFirst then v.vaultA else v.vaultB)
  let o ← finalizeBegin a p v.pool feeKind progId
  ammDeposit a v qFirst o
  let left ← measureWsol a
  let n ← lpOut a p v.lpAcct v.lpMint
  finalizeEnd a p o left
  lpBurned a p o v.pool 144 v.lpAcct v.lpMint n
  poolGot a v.pool (if qFirst then v.vaultA else v.vaultB) (if qFirst then 80 else 112) o.quote got0

/-! ## Finalize on Raydium CPMM -/

/-- Raydium CPMM's accounts: the pinned config, its authority, the pool state, LP mint, the authority's LP
account (made by the call), the pool's two vaults in its order, the pinned pool-fee receiver, the observation
account, the associated token program and the Rent sysvar. -/
structure CpmmAccs where
  config : AccountView
  cpmmAuth : AccountView
  pool : AccountView
  lpMint : AccountView
  lpAcct : AccountView
  vault0 : AccountView
  vault1 : AccountView
  feeRecv : AccountView
  observation : AccountView
  ataProg : AccountView
  rent : AccountView

/-- CPMM `initialize(init_amount_0, init_amount_1, open_time = 0)`: the pool made and both sides deposited,
exactly, the LP minted to the authority's account; the authority pays the accounts' rent and the pool fee from
what the finalizer lent it. -/
@[inline] def cpmmInit (a : FinAccs) (v : CpmmAccs) (qFirst : Bool) (o : Offer) : SolanaM Unit := do
  let buf ← stackAlloc 1600
  let metas := buf + 40
  let infos := buf + 360
  let data := buf + 1480
  let (m0, m1) := side qFirst a.quoteMint a.mint
  let (u0, u1) := side qFirst a.quoteSrc a.vault
  let (p0, p1) := side qFirst a.spl a.tokProg
  let (x0, x1) := sideN qFirst o.quote o.tokens
  storeU64 data 0 0xed9b980d1f6dafaf
  storeU64 data 8 x0
  storeU64 data 16 x1
  storeU64 data 24 0
  put metas infos 0 a.auth 1 1
  put metas infos 1 v.config 0 0
  put metas infos 2 v.cpmmAuth 0 0
  put metas infos 3 v.pool 1 0
  put metas infos 4 m0 0 0
  put metas infos 5 m1 0 0
  put metas infos 6 v.lpMint 1 0
  put metas infos 7 u0 1 0
  put metas infos 8 u1 1 0
  put metas infos 9 v.lpAcct 1 0
  put metas infos 10 v.vault0 1 0
  put metas infos 11 v.vault1 1 0
  put metas infos 12 v.feeRecv 1 0
  put metas infos 13 v.observation 1 0
  put metas infos 14 a.spl 0 0
  put metas infos 15 p0 0 0
  put metas infos 16 p1 0 0
  put metas infos 17 v.ataProg 0 0
  put metas infos 18 a.sysProg 0 0
  put metas infos 19 v.rent 0 0
  invokeAuth buf a.venueProg metas infos 20 data 32 (data + 40) a.launch.keyPtr (← loadU8 a.launch.dataPtr lBump)

/-- The ATA program and the Rent sysvar are the real ones; answers the order of the mints (`ix[1]`: the quote first). -/
@[inline] def cpmmPre (v : CpmmAccs) (ix : Ptr) : SolanaM Bool := do
  requireKeyIs v.ataProg Keys.ataProg E.venue
  requireKeyIs v.rent Keys.rentSysvar E.venue
  return (← loadU8 ix 1) != 0

/-- When the launch hands its LP over: the destination's associated LP account, made through the ATA program (the LP
mint is made by the same instruction). -/
@[inline] def cpmmLpAcct (a : FinAccs) (p : ProtoAccs) (v : CpmmAccs) : SolanaM Unit := do
  if (← lpHanded a.launch.dataPtr) then
    ataCreateSigned v.ataProg a.auth p.lp p.dest v.lpMint a.sysProg a.spl a.launch.keyPtr
      (← loadU8 a.launch.dataPtr lBump)

@[noinline] def finalizeCpmm (launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
    venueProg config cpmmAuth pool lpMint lpAcct vault0 vault1 feeRecv observation ataProg rent pprog pdata pdest ptok pquote plp : AccountView) (feeKind : UInt8) (progId ix : Ptr) :
    SolanaM Unit := do
  let p : ProtoAccs := ⟨pprog, pdata, pdest, ptok, pquote, plp⟩
  let a : FinAccs := ⟨launch, finalizer, auth, vault, mint, tokProg, quoteSrc, quoteMint, spl, sysProg, treasury,
    buyback, venueProg⟩
  let v : CpmmAccs := ⟨config, cpmmAuth, pool, lpMint, lpAcct, vault0, vault1, feeRecv, observation, ataProg, rent⟩
  let qFirst ← cpmmPre v ix
  let got0 ← heldOr0 (if qFirst then v.vault0 else v.vault1)
  let o ← finalizeBegin a p v.pool feeKind progId
  cpmmInit a v qFirst o
  let left ← measureWsol a
  cpmmLpAcct a p v
  let n ← lpOut a p v.lpAcct v.lpMint
  finalizeEnd a p o left
  lpBurned a p o v.pool 136 v.lpAcct v.lpMint n
  poolGot a v.pool (if qFirst then v.vault0 else v.vault1) (if qFirst then 72 else 104) o.quote got0

/-! ## Finalize on Meteora DAMM v2 -/

/-- Meteora DAMM v2's accounts: the position NFT's mint (a new keypair that signed), its token account, the pool
authority, the pool, the position, the pool's two vaults in its order, Token-2022, the event authority. -/
structure DammAccs where
  nftMint : AccountView
  nftAcct : AccountView
  dammAuth : AccountView
  pool : AccountView
  position : AccountView
  vaultA : AccountView
  vaultB : AccountView
  t22 : AccountView
  event : AccountView

/-- The pool's fee terms this build pins: a flat 1% base fee (`cliff_fee_numerator` 10,000,000 of 10^9, no
scheduler), no dynamic fee, the whole price range, no alpha vault, activation by time, now, fees in both
tokens. Written as Borsh with the two u128 arguments `liquidity` and `sqrt_price` copied from the instruction. -/
@[inline] def dammParams (data ix : Ptr) : SolanaM Unit := do
  storeU64 data 0 0x02b4ddbd18f1a114    -- initialize_customizable_pool
  storeU64 data 8 10000000              -- base fee: cliff_fee_numerator
  storeU64 data 16 0                    -- number_of_period (2), period_frequency (8) ...
  storeU64 data 24 0                    -- ... reduction_factor (8) ...
  storeU64 data 32 0                    -- ... mode 0 (26 of 27); compounding bps, padding, no dynamic fee
  storeU8 data 38 0
  storeU64 data 39 0x00000000100013b50  -- sqrt_min_price, low word
  storeU64 data 47 0
  storeU64 data 55 0x845c1aa94e69579b   -- sqrt_max_price
  storeU64 data 63 0x00000000fffec4b1
  storeU8 data 71 0                     -- has_alpha_vault
  copy16 (data + 72) (ix + 2)           -- liquidity
  copy16 (data + 88) (ix + 18)          -- sqrt_price
  storeU8 data 104 1                    -- activation_type: timestamp
  storeU8 data 105 0                    -- collect_fee_mode: both tokens
  storeU8 data 106 0                    -- activation_point: none (now)

@[inline] def dammInit (a : FinAccs) (v : DammAccs) (qFirst : Bool) (ix : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 1600
  let metas := buf + 40
  let infos := buf + 344
  let data := buf + 1408
  let (mA, mB) := side qFirst a.quoteMint a.mint
  let (uA, uB) := side qFirst a.quoteSrc a.vault
  let (pA, pB) := side qFirst a.spl a.tokProg
  dammParams data ix
  put metas infos 0 a.auth 0 0
  put metas infos 1 v.nftMint 1 1
  put metas infos 2 v.nftAcct 1 0
  put metas infos 3 a.auth 1 1
  put metas infos 4 v.dammAuth 0 0
  put metas infos 5 v.pool 1 0
  put metas infos 6 v.position 1 0
  put metas infos 7 mA 0 0
  put metas infos 8 mB 0 0
  put metas infos 9 v.vaultA 1 0
  put metas infos 10 v.vaultB 1 0
  put metas infos 11 uA 1 0
  put metas infos 12 uB 1 0
  put metas infos 13 pA 0 0
  put metas infos 14 pB 0 0
  put metas infos 15 v.t22 0 0
  put metas infos 16 a.sysProg 0 0
  put metas infos 17 v.event 0 0
  put metas infos 18 a.venueProg 0 0
  invokeAuth buf a.venueProg metas infos 19 data 107 (data + 112) a.launch.keyPtr (← loadU8 a.launch.dataPtr lBump)

/-- `permanent_lock_position(liquidity)`: the whole position locked for ever, signed for the authority, the NFT's
owner. -/
@[inline] def dammLock (a : FinAccs) (v : DammAccs) (ix : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 600
  let metas := buf + 40
  let infos := buf + 136
  let data := buf + 472
  storeU64 data 0 0xd5baabe7067db0a5   -- permanent_lock_position
  copy16 (data + 8) (ix + 2)
  put metas infos 0 v.pool 1 0
  put metas infos 1 v.position 1 0
  put metas infos 2 v.nftAcct 0 0
  put metas infos 3 a.auth 0 1
  put metas infos 4 v.event 0 0
  put metas infos 5 a.venueProg 0 0
  invokeAuth buf a.venueProg metas infos 6 data 24 (data + 32) a.launch.keyPtr (← loadU8 a.launch.dataPtr lBump)

/-- The position at the end, read from its own record: the venue's, of this pool (the venue's too), with no liquidity
unlocked or vesting and some locked for ever, its NFT alone in a token account the authority holds. -/
@[inline] def checkLocked (a : FinAccs) (v : DammAccs) : SolanaM Unit := do
  requireOwner v.pool a.venueProg.keyPtr E.notLocked
  requireOwner v.position a.venueProg.keyPtr E.notLocked
  SolanaM.require ((← AccountView.dataLen v.position) >= 200) E.notLocked
  let q := v.position.dataPtr
  requireKey v.pool (q + 8) E.notLocked
  requireKey v.nftMint (q + 40) E.notLocked
  requireOwner v.nftAcct v.t22.keyPtr E.notLocked
  requireKey v.nftMint v.nftAcct.dataPtr E.notLocked
  SolanaM.require ((← AccountView.dataLen v.nftAcct) >= 165) E.notLocked
  requireKey a.auth (v.nftAcct.dataPtr + 32) E.notLocked
  SolanaM.require ((← loadU64 q 152) == 0 && (← loadU64 q 160) == 0 && (← loadU64 q 168) == 0 &&
    (← loadU64 q 176) == 0 && ((← loadU64 q 184) != 0 || (← loadU64 q 192) != 0)) E.notLocked
  SolanaM.require ((← AccountView.readDataU64 v.nftAcct 64) == 1) E.notLocked

/-- The pinned pool and event authorities, Token-2022, and no LP handover (the position's is staged); answers the
order of the mints (`ix[1]`: the quote first). -/
@[inline] def dammPre (a : FinAccs) (v : DammAccs) (ix : Ptr) : SolanaM Bool := do
  requireKeyIs v.dammAuth Keys.dammAuth E.venue
  requireKeyIs v.event Keys.dammEvent E.venue
  SolanaM.require ((← tokenKind v.t22.keyPtr) == 2) Err.incorrectProgramId
  SolanaM.require (!(← lpHanded a.launch.dataPtr)) E.badParams
  return (← loadU8 ix 1) != 0

@[noinline] def finalizeDamm (launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
    venueProg nftMint nftAcct dammAuth pool position vaultA vaultB t22 event pprog pdata pdest ptok pquote plp : AccountView) (feeKind : UInt8) (progId ix : Ptr) :
    SolanaM Unit := do
  let p : ProtoAccs := ⟨pprog, pdata, pdest, ptok, pquote, plp⟩
  let a : FinAccs := ⟨launch, finalizer, auth, vault, mint, tokProg, quoteSrc, quoteMint, spl, sysProg, treasury,
    buyback, venueProg⟩
  let v : DammAccs := ⟨nftMint, nftAcct, dammAuth, pool, position, vaultA, vaultB, t22, event⟩
  let qFirst ← dammPre a v ix
  let got0 ← heldOr0 (if qFirst then v.vaultA else v.vaultB)
  let o ← finalizeBegin a p v.pool feeKind progId
  dammInit a v qFirst ix
  dammLock a v ix
  let left ← measureWsol a
  finalizeEnd a p o left
  checkLocked a v
  poolGot a v.pool (if qFirst then v.vaultA else v.vaultB) (if qFirst then 232 else 264) o.quote got0

/-! ## Entrypoint -/

@[noinline] def nextDistinct (acc : AccountView) : SolanaM AccountView := do
  let next ← AccountView.nextCursor acc
  AccountView.requireNonDup next
  return next

/-- A token program's slot at the cursor `cur`: a full entry, or a repeat of the program account at index `i`
(`prev`), as when the launched token and the quote are both SPL Token's. -/
@[noinline] def programSlot (cur prev : AccountView) (i : UInt8) : SolanaM AccountView :=
  AccountView.resolveDup cur i prev

/-- Announce's last two accounts when the launch pins a protocol (its program and program-data accounts, after
`last`); otherwise there are none, and the launch's account stands in. -/
@[inline] def announceProto (n want : UInt64) (a0 last : AccountView) (ix : Ptr) :
    SolanaM (AccountView × AccountView) := do
  if !(← keyIs (ix + 100) (0, 0, 0, 0)) then
    SolanaM.require (n == want + 2) Err.notEnoughAccountKeys
    let p0 ← nextDistinct last
    let p1 ← nextDistinct p0
    return (p0, p1)
  else
    SolanaM.require (n == want) Err.notEnoughAccountKeys
    return (a0, a0)

/-- The build's addresses a Finalize must name: the venue's program (and CPMM's config, authority and fee
receiver), and for the launch's quote the quote mint and the two fee destinations. Answers the quote they are
for; the Finalize then refuses a launch of the other quote. -/
@[inline] def finalizeKeys (net : Net) (quoteMint treasury buyback venueProg v0 v1 v7 : AccountView) :
    SolanaM UInt8 := do
  requireKeyIs venueProg net.venueProg E.venue
  if net.venue == 2 then
    requireKeyIs v0 net.cpmmConfig E.venue
    requireKeyIs v1 net.cpmmAuth E.venue
    requireKeyIs v7 net.cpmmFee E.venue
  if (← keyIs quoteMint.keyPtr Keys.nativeMint) then
    requireKeyIs treasury net.treasury E.venue
    requireKeyIs buyback net.buyback E.venue
    return 0
  else
    requireKeyIs quoteMint net.usdc E.wrongQuote
    requireKeyIs treasury net.treasuryUsdc E.venue
    requireKeyIs buyback net.buybackUsdc E.venue
    return 1

/-- How many accounts each instruction takes (0 for an unknown tag). -/
@[inline] def accountsOf (venue op : UInt8) : UInt64 :=
  if op == 7 then 3 else if op == 2 then 4 else if op == 10 then 6 else if op == 3 || op == 9 then 7
  else if op == 0 || op == 5 || op == 8 then 8 else if op == 1 then 10 else if op == 6 then 12
  else if op == 4 then (if venue == 1 then 19 else if venue == 3 then 22 else 24) else 0

/-- A Finalize's accounts walked (each a full entry) and its instruction, for the build's constants. Outlined per
build (`finAmmMain` …): its 19 to 24 accounts are walked in a frame of their own. -/
@[inline] def finalizeRun (net : Net) (a0 : AccountView) (n ixPtr ixLen : UInt64) (progId : Ptr) : SolanaM Unit := do
  -- with a protocol (pinned in the launch, account 0), six more accounts follow the venue's
  let proto ← declared a0.dataPtr
  SolanaM.require (n == accountsOf net.venue 4 + (if proto then 6 else 0)) Err.notEnoughAccountKeys
  let a1 ← nextDistinct a0
  let a2 ← nextDistinct a1
  let a3 ← nextDistinct a2
  let a4 ← nextDistinct a3
  let a5 ← nextDistinct a4
  let a6 ← nextDistinct a5
  let a7 ← nextDistinct a6
  -- SPL Token's slot may repeat the token's program (an SPL Token mint)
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
  if net.venue == 1 then
    SolanaM.require (ixLen == 2) Err.invalidInstructionData
    let k ← finalizeKeys net a7 a10 a11 a12 a13 a14 a13
    if proto then
      let p0 ← nextDistinct a18
      let p1 ← nextDistinct p0
      let p2 ← nextDistinct p1
      let p3 ← nextDistinct p2
      let p4 ← nextDistinct p3
      let p5 ← nextDistinct p4
      finalizeAmm a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 p0 p1 p2 p3 p4 p5 k progId ixPtr
    else
      finalizeAmm a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a0 a0 a0 a0 a0 a0 k progId ixPtr
  else
    let a19 ← nextDistinct a18
    -- DAMM v2: Token-2022's slot may repeat the token's program (a Token-2022 mint)
    let c20 ← AccountView.nextCursor a19
    let a20 ← programSlot c20 (if net.venue == 3 then a5 else c20) (if net.venue == 3 then 5 else 255)
    let a21 ← nextDistinct c20
    if net.venue == 3 then
      SolanaM.require (ixLen == 34) Err.invalidInstructionData
      let k ← finalizeKeys net a7 a10 a11 a12 a13 a14 a13
      if proto then
        let p0 ← nextDistinct a21
        let p1 ← nextDistinct p0
        let p2 ← nextDistinct p1
        let p3 ← nextDistinct p2
        let p4 ← nextDistinct p3
        let p5 ← nextDistinct p4
        finalizeDamm a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 p0 p1 p2 p3 p4 p5 k
          progId ixPtr
      else
        finalizeDamm a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a0 a0 a0 a0 a0 a0 k
          progId ixPtr
    else
      let a22 ← nextDistinct a21
      let a23 ← nextDistinct a22
      SolanaM.require (ixLen == 2) Err.invalidInstructionData
      let k ← finalizeKeys net a7 a10 a11 a12 a13 a14 a20
      if proto then
        let p0 ← nextDistinct a23
        let p1 ← nextDistinct p0
        let p2 ← nextDistinct p1
        let p3 ← nextDistinct p2
        let p4 ← nextDistinct p3
        let p5 ← nextDistinct p4
        finalizeCpmm a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 p0 p1 p2 p3
          p4 p5 k progId ixPtr
      else
        finalizeCpmm a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a0 a0 a0 a0 a0
          a0 k progId ixPtr

/-- The program, for the build's constants and its Finalize (`fin`, the build's `finalizeRun`): the number of
accounts checked against the instruction's, the accounts walked (each a full entry: no account repeats), then the
instruction. -/
@[inline] def run (net : Net) (fin : AccountView → UInt64 → UInt64 → UInt64 → Ptr → SolanaM Unit) (input : Ptr) :
    SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  SolanaM.require ((n == accountsOf net.venue op || (op == 4 && n == accountsOf net.venue op + 6) ||
    ((op == 0 || op == 1) && n == accountsOf net.venue op + 2)) && n != 0) Err.notEnoughAccountKeys
  AccountView.requireNonDup a0
  if op == 4 then
    fin a0 n ix.ptr ix.len progId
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
      contributeSol a0 a1 a2 a3 progId (← loadU64 ix.ptr 1)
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
          contributeUsdc a0 a1 a2 a3 a4 a5 a6 progId (← loadU64 ix.ptr 1)
        else if op == 9 then
          SolanaM.require (ix.len == 1) Err.invalidInstructionData
          reclaim a0 a1 a2 a3 a4 a5 a6 progId
        else
          -- Announce's team recipient may be the launcher (a launch with no team share names it)
          let c7 ← AccountView.nextCursor a6
          let a7 ← programSlot c7 (if op == 0 || op == 1 then a1 else c7) (if op == 0 || op == 1 then 1 else 255)
          if op == 0 then
            SolanaM.require (ix.len == 196) Err.invalidInstructionData
            let (pp, pd) ← announceProto n (accountsOf net.venue 0) a0 c7 ix.ptr
            announce a0 a1 a2 a3 a4 a5 a6 a7 a0 a0 pp pd 0 net.notice net.window net.venue progId ix.ptr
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
              SolanaM.require (ix.len == 196) Err.invalidInstructionData
              SolanaM.require net.usdcOn E.wrongQuote
              requireKeyIs a9 net.usdc E.wrongQuote
              let (pp, pd) ← announceProto n (accountsOf net.venue 1) a0 a9 ix.ptr
              announce a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 pp pd 1 net.notice net.window net.venue progId ix.ptr
            else
              let a10 ← nextDistinct a9
              let c11 ← AccountView.nextCursor a10
              let a11 ← programSlot c11 a7 7
              SolanaM.require (ix.len == 1) Err.invalidInstructionData
              requireKeyIs a10 net.usdc E.wrongQuote
              claimUsdc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 progId

/-! ## The six builds -/

@[inline] def mainnet (venue : UInt8) (prog : Keys.W) : Net :=
  { notice := 86400, window := 172800, usdc := Keys.usdcMain, treasury := Keys.treasuryMain,
    buyback := Keys.buybackMain, treasuryUsdc := Keys.treasuryUsdcMain, buybackUsdc := Keys.buybackUsdcMain,
    usdcOn := Keys.usdcOnMain, venue := venue, venueProg := prog, cpmmConfig := Keys.cpmmConfigMain, cpmmAuth := Keys.cpmmAuthMain,
    cpmmFee := Keys.cpmmFeeMain }

@[inline] def devnet (venue : UInt8) (prog : Keys.W) : Net :=
  { notice := 60, window := 600, usdc := Keys.usdcDev, treasury := Keys.treasuryDev,
    buyback := Keys.buybackDev, treasuryUsdc := Keys.treasuryUsdcDev, buybackUsdc := Keys.buybackUsdcDev,
    usdcOn := true, venue := venue, venueProg := prog, cpmmConfig := Keys.cpmmConfigDev, cpmmAuth := Keys.cpmmAuthDev,
    cpmmFee := Keys.cpmmFeeDev }

/-- The test builds (LiteSVM only, never deployed): the mainnet builds with USDC launches on, their USDC fees to two
test accounts, so that the tests run every path of the mainnet code. -/
@[inline] def testnet (venue : UInt8) (prog : Keys.W) : Net :=
  { mainnet venue prog with usdcOn := true, treasuryUsdc := Keys.treasuryUsdcTest, buybackUsdc := Keys.buybackUsdcTest }

@[noinline] def finAmmMain (a0 : AccountView) (n p l : UInt64) (id : Ptr) := finalizeRun (mainnet 1 Keys.ammMain) a0 n p l id
@[noinline] def finCpmmMain (a0 : AccountView) (n p l : UInt64) (id : Ptr) := finalizeRun (mainnet 2 Keys.cpmmMain) a0 n p l id
@[noinline] def finDammMain (a0 : AccountView) (n p l : UInt64) (id : Ptr) := finalizeRun (mainnet 3 Keys.damm) a0 n p l id
@[noinline] def finAmmDev (a0 : AccountView) (n p l : UInt64) (id : Ptr) := finalizeRun (devnet 1 Keys.ammDev) a0 n p l id
@[noinline] def finCpmmDev (a0 : AccountView) (n p l : UInt64) (id : Ptr) := finalizeRun (devnet 2 Keys.cpmmDev) a0 n p l id
@[noinline] def finDammDev (a0 : AccountView) (n p l : UInt64) (id : Ptr) := finalizeRun (devnet 3 Keys.damm) a0 n p l id

@[noinline] def finAmmTest (a0 : AccountView) (n p l : UInt64) (id : Ptr) := finalizeRun (testnet 1 Keys.ammMain) a0 n p l id
@[noinline] def finCpmmTest (a0 : AccountView) (n p l : UInt64) (id : Ptr) := finalizeRun (testnet 2 Keys.cpmmMain) a0 n p l id
@[noinline] def finDammTest (a0 : AccountView) (n p l : UInt64) (id : Ptr) := finalizeRun (testnet 3 Keys.damm) a0 n p l id

def entrypointAmm (input : Ptr) : SolanaM Unit := run (mainnet 1 Keys.ammMain) finAmmMain input
def entrypointCpmm (input : Ptr) : SolanaM Unit := run (mainnet 2 Keys.cpmmMain) finCpmmMain input
def entrypointDamm (input : Ptr) : SolanaM Unit := run (mainnet 3 Keys.damm) finDammMain input
def entrypointAmmDevnet (input : Ptr) : SolanaM Unit := run (devnet 1 Keys.ammDev) finAmmDev input
def entrypointCpmmDevnet (input : Ptr) : SolanaM Unit := run (devnet 2 Keys.cpmmDev) finCpmmDev input
def entrypointDammDevnet (input : Ptr) : SolanaM Unit := run (devnet 3 Keys.damm) finDammDev input

def entrypointAmmTest (input : Ptr) : SolanaM Unit := run (testnet 1 Keys.ammMain) finAmmTest input
def entrypointCpmmTest (input : Ptr) : SolanaM Unit := run (testnet 2 Keys.cpmmMain) finCpmmTest input
def entrypointDammTest (input : Ptr) : SolanaM Unit := run (testnet 3 Keys.damm) finDammTest input

end LeanLaunch
