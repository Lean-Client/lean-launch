import LeanLaunch.Program
import FairPresale

/-!
# The program as the standard sees it

`dispatch net fin` is what `run net fin` does after its account walk: the same checks of the data and of the number
of accounts, then the instruction, on the parsed accounts `as` (each the address of an entry; a token program's
slot that repeats an earlier one is that earlier entry). The walk itself (`Input.parseIxOnly`, `nextDistinct`,
`programSlot`) is tested, not proven: the slots are stated for all parsed inputs.

`adapter` says where the records keep what the slots read; `consts` are the build's constants.
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch

namespace LeanLaunch.Proofs

/-- The `i`-th parsed account. -/
abbrev acc (as : List AccountView) (i : Nat) : AccountView := as.getD i 0

/-- A Finalize after its walk: the build's addresses checked (`finalizeKeys`), then the venue's Finalize; the five
protocol accounts follow the venue's when the launch pins a protocol (`finalizeRun` passes the launch otherwise). The
LP's destination (Lean AMM: account 19; DAMM v2: 22) may repeat the finalizer, and the protocol's destination the LP's:
in the list, the same entry. -/
@[inline] def finalizeParsed (net : Net) (as : List AccountView) (ix len pidp : UInt64) : SolanaM Unit := do
  let a := acc as
  let proto ← declared (a 0).dataPtr
  let base := if net.venue == 1 then 21 else if net.venue == 3 then 25 else 24
  let p := fun i => if proto then a (base + i) else a 0
  if net.venue == 1 then
    SolanaM.require (len == 2) Err.invalidInstructionData
    let k ← finalizeKeys net (a 7) (a 10) (a 11) (a 12) (a 14) (a 13)
    finalizeAmm (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14)
      (a 15) (a 16) (a 17) (a 18) (a 19) (a 20) (p 0) (p 1) (p 2) (p 3) (p 4) k pidp ix
  else if net.venue == 3 then
    SolanaM.require (len == 34) Err.invalidInstructionData
    let k ← finalizeKeys net (a 7) (a 10) (a 11) (a 12) (a 14) (a 13)
    finalizeDamm (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14)
      (a 15) (a 16) (a 17) (a 18) (a 19) (a 20) (a 21) (a 22) (a 23) (a 24) (p 0) (p 1) (p 2) (p 3) (p 4) k pidp ix
  else
    SolanaM.require (len == 2) Err.invalidInstructionData
    let k ← finalizeKeys net (a 7) (a 10) (a 11) (a 12) (a 14) (a 20)
    finalizeCpmm (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14)
      (a 15) (a 16) (a 17) (a 18) (a 19) (a 20) (a 21) (a 22) (a 23) (p 0) (p 1) (p 2) (p 3) (p 4) k pidp ix

/-- LockLp after its walk (`lockLpRun`): 22 accounts (the destination, account 13, may repeat the sender), the
build's addresses checked, then `lockLp`. Only the CPMM builds run it (`noLockLp` otherwise). -/
@[inline] def lockLpParsed (net : Net) (as : List AccountView) (ix len pidp : UInt64) : SolanaM Unit := do
  let a := acc as
  if net.venue == 2 then
    SolanaM.require (as.length.toUInt64 == 22 && len == 1) Err.invalidInstructionData
    requireKeyIs (a 3) net.venueProg E.venue
    requireKeyIs (a 15) net.lockProg E.venue
    requireKeyIs (a 16) net.lockAuth E.venue
    requireKeyIs (a 21) Keys.metaplex E.venue
    lockLp (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15)
      (a 16) (a 17) (a 18) (a 19) (a 20) (a 21) pidp
  else
    SolanaM.fail E.notNow

/-- Announce's protocol accounts after its walk (`announceProto`): when the data pins a protocol, the two accounts
after Announce's `want`; otherwise none, and the launch stands in. -/
@[inline] def announceParsed (as : List AccountView) (n want : UInt64) (ix : UInt64) :
    SolanaM (AccountView × AccountView) := do
  if !(← keyIs (ix + 100) (0, 0, 0, 0)) then
    SolanaM.require (n == want + 2) Err.notEnoughAccountKeys
    return (acc as want.toNat, acc as (want.toNat + 1))
  else
    SolanaM.require (n == want) Err.notEnoughAccountKeys
    return (acc as 0, acc as 0)

/-- The program after its account walk (`run`, the accounts given as a list). The team recipient of Announce
(account 7) may repeat the launcher (account 1). On the CPMM builds Announce takes the recorded fee tier (the
AmmConfig) after the team (Announce SOL, account 8) or the USDC accounts (Announce USDC, account 10), checked to be
CPMM's. -/
def dispatch (net : Net) : FairPresale.Prog := fun as ix len pidp => do
  let a := acc as
  SolanaM.require (len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix 0
  let n := as.length.toUInt64
  SolanaM.require ((n == accountsOf net.venue op || (op == 4 && n == accountsOf net.venue op + 5) ||
    ((op == 0 || op == 1) && n == accountsOf net.venue op + 2)) && n != 0) Err.notEnoughAccountKeys
  if op == 4 then
    let proto ← declared (acc as 0).dataPtr
    SolanaM.require (n == accountsOf net.venue 4 + (if proto then 5 else 0)) Err.notEnoughAccountKeys
    finalizeParsed net as ix len pidp
  else if op == 11 then
    lockLpParsed net as ix len pidp
  else if op == 7 then
    SolanaM.require (len == 1) Err.invalidInstructionData
    refundSol (a 0) (a 1) (a 2) pidp
  else if op == 2 then
    SolanaM.require (len == 9) Err.invalidInstructionData
    contributeSol (a 0) (a 1) (a 2) (a 3) pidp (← loadU64 ix 1)
  else if op == 10 then
    SolanaM.require (len == 1) Err.invalidInstructionData
    teamClaim (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) pidp
  else if op == 3 then
    SolanaM.require (len == 9) Err.invalidInstructionData
    requireKeyIs (a 5) net.usdc E.wrongQuote
    contributeUsdc (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) pidp (← loadU64 ix 1)
  else if op == 9 then
    SolanaM.require (len == 1) Err.invalidInstructionData
    reclaim (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) pidp
  else if op == 0 then
    SolanaM.require (len == 304) Err.invalidInstructionData
    let cfg := if net.venue == 2 then a 8 else a 0
    if net.venue == 2 then SolanaM.require (← keyIs cfg.ownerPtr net.venueProg) E.badPool
    let (pp, pd) ← announceParsed as n (accountsOf net.venue 0) ix
    announce (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 0) (a 0) pp pd cfg 0 net.notice net.window net.venue pidp ix
  else if op == 5 then
    SolanaM.require (len == 1) Err.invalidInstructionData
    claimSol (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) pidp
  else if op == 8 then
    SolanaM.require (len == 1) Err.invalidInstructionData
    requireKeyIs (a 5) net.usdc E.wrongQuote
    refundUsdc (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) pidp
  else if op == 1 then
    SolanaM.require (len == 304) Err.invalidInstructionData
    SolanaM.require net.usdcOn E.wrongQuote
    requireKeyIs (a 9) net.usdc E.wrongQuote
    let cfg := if net.venue == 2 then a 10 else a 0
    if net.venue == 2 then SolanaM.require (← keyIs cfg.ownerPtr net.venueProg) E.badPool
    let (pp, pd) ← announceParsed as n (accountsOf net.venue 1) ix
    announce (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) pp pd cfg 1 net.notice net.window net.venue pidp ix
  else
    SolanaM.require (len == 1) Err.invalidInstructionData
    requireKeyIs (a 10) net.usdc E.wrongQuote
    claimUsdc (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) pidp

/-- Does the first account, read as a launch, pin a protocol (what `declared` reads)? -/
def protoOf (s : SvmState) (as : List AccountView) : Bool :=
  !(decide (Kit.key s ((acc as 0).dataPtr + lProto) = (0, 0, 0, 0)))

/-- Four little-endian words as the 32 bytes of a key. -/
def keyBytes (w : Keys.W) : ByteArray :=
  ⟨#[w.1.toUInt8, (w.1 >>> 8).toUInt8, (w.1 >>> 16).toUInt8, (w.1 >>> 24).toUInt8, (w.1 >>> 32).toUInt8,
    (w.1 >>> 40).toUInt8, (w.1 >>> 48).toUInt8, (w.1 >>> 56).toUInt8,
    w.2.1.toUInt8, (w.2.1 >>> 8).toUInt8, (w.2.1 >>> 16).toUInt8, (w.2.1 >>> 24).toUInt8, (w.2.1 >>> 32).toUInt8,
    (w.2.1 >>> 40).toUInt8, (w.2.1 >>> 48).toUInt8, (w.2.1 >>> 56).toUInt8,
    w.2.2.1.toUInt8, (w.2.2.1 >>> 8).toUInt8, (w.2.2.1 >>> 16).toUInt8, (w.2.2.1 >>> 24).toUInt8,
    (w.2.2.1 >>> 32).toUInt8, (w.2.2.1 >>> 40).toUInt8, (w.2.2.1 >>> 48).toUInt8, (w.2.2.1 >>> 56).toUInt8,
    w.2.2.2.toUInt8, (w.2.2.2 >>> 8).toUInt8, (w.2.2.2 >>> 16).toUInt8, (w.2.2.2 >>> 24).toUInt8,
    (w.2.2.2 >>> 32).toUInt8, (w.2.2.2 >>> 40).toUInt8, (w.2.2.2 >>> 48).toUInt8, (w.2.2.2 >>> 56).toUInt8]⟩

/-- Where the launch and receipt records keep what the slots read (LeanLaunch/Program.lean, "Accounts"). The
parameters: bytes 8–10 (bump, quote, venue), 12–255 (decimals, keys, times, caps, token amounts, vesting length),
312–319 (the base) and 352–599 (the allocation table, the pool's share, the protocol's tokens, modes, program,
hash, destination, seeds) and 600–707 (v5: the pool and LP terms: fill mode, LP lock, DAMM v2's fees, the LP's
destination, CPMM's config); byte 11 is the state, 708 the LP out flag (LockLp), 712–743 where the LP's fee rights
went. -/
def adapter : FairPresale.Adapter where
  launchTag := launchMagic
  launchLen := launchSize
  receiptTag := receiptMagic
  receiptLen := receiptSize
  params := [(8, 3), (12, 244), (312, 8), (352, 248), (600, 108)]
  quoteAt := lQuote
  stateAt := lState
  announcedState := ANNOUNCED
  finalizedState := FINALIZED
  reclaimedState := RECLAIMED
  mintAt := lMint
  vaultAt := lVault
  quoteVaultAt := lQVault
  launcherAt := lLauncher
  teamAt := lTeam
  announcedAt := lAnnounced
  startAt := lStart
  endAt := lEnd
  deadlineAt := lDeadline
  softAt := lSoft
  hardAt := lHard
  presaleAt := lPresale
  poolTokensAt := lPool
  teamTokensAt := lTeamAmt
  vestAt := lVest
  raisedAt := lRaised
  usedAt := lUsed
  openedAt := lOpened
  openAt := lOpen
  paidBackAt := lPaidBack
  claimedAt := lClaimed
  teamClaimedAt := lTeamClaimed
  baseAt := lBase
  poolAt := lPoolKey
  tableAt := lTable
  bpsAt := lPoolBps
  protoTokensAt := lProtoTok
  mintModeAt := lMintMode
  lpModeAt := lLpMode
  protoAt := lProto
  hashAt := lElfHash
  destAt := lDest
  seedsAt := lSeeds
  seedLenAt := lSeedLen
  destBumpAt := lDestBump
  fillAt := lFill
  lpLockAt := lLpLock
  lpDestAt := lLpDest
  lpDoneAt := lLpDone
  rLaunchAt := rLaunch
  rOwnerAt := rOwner
  rAmountAt := rAmount

/-- The constants of a build: its notice and finalize window, the team's vesting length, the dust, and its four fee
destinations. -/
def consts (net : Net) : FairPresale.Consts where
  notice := net.notice.toNat
  window := net.window.toNat
  vestLen := vestLen.toNat
  dustDen := 100000
  solDust := solDust.toNat
  treasury := keyBytes net.treasury
  buyback := keyBytes net.buyback
  treasuryUsdc := keyBytes net.treasuryUsdc
  buybackUsdc := keyBytes net.buybackUsdc

/-- Where a venue's pool record keeps its two vaults and its LP mint (data offsets): the Lean AMM 80, 112, 144;
Raydium CPMM 72, 104, 136; Meteora DAMM v2 232, 264 (its LP is a position, F7damm). -/
def vaOf (v : UInt8) : UInt64 := if v == 1 then 80 else if v == 2 then 72 else 232
def vbOf (v : UInt8) : UInt64 := vaOf v + 32
def lpOf (v : UInt8) : UInt64 := if v == 1 then 144 else 136

/-- The six builds' programs, as the standard sees them. -/
abbrev ammMain : Net := mainnet 1 Keys.ammMain
abbrev cpmmMain : Net := mainnet 2 Keys.cpmmMain
abbrev dammMain : Net := mainnet 3 Keys.damm
abbrev ammDev : Net := devnet 1 Keys.ammDev
abbrev cpmmDev : Net := devnet 2 Keys.cpmmDev
abbrev dammDev : Net := devnet 3 Keys.damm

end LeanLaunch.Proofs
