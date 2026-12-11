import Kit

/-!
# Fair Presale Standard v1: the slots, at source level

Each slot `Fn K A P` is a statement about a program `P` (its Lean source, after its account walk), the constants of
its build `K`, and an adapter `A` that says where its records keep what the slots read. The formulas (the fee, the
pro-rata shares, the vesting curve, the dust) are the standard's: an adapter only gives offsets.

## What a step is

The slots speak of EVERY successful run of the program (`Run`): any instruction data, any accounts, any signers,
on a machine the runtime could have set up for those accounts (`Laid`), under one rule of Agave's about the calls
the program makes (`OwnedKept`). The program is given as a dispatcher `P as ix len pidp`, run on the parsed
accounts `as` (the addresses of their entries in the input, as the runtime serializes them), the instruction
data (at `ix`, `len` bytes) and the address of the program's id: it is what the entrypoint runs after its walk.
The walk itself is not part of the statement (it is tested): "parsed inputs".

A slot reads an account of a run from the memory of the machine, before (`s`) and after (`s'`) the run. Nothing is
assumed of the programs the program calls but `OwnedKept`; where a slot says a balance moved by exactly an amount,
it is because the program measured it before and after its calls (LeanLaunch/Program.lean, "Movements, measured").

Kinds, as in DESIGN.md §2.2: I (every step), L (a run exists and succeeds), C (a fact read from the chain, no Lean
statement: F2). The sequence slot F8s is stated per step here (`F8a`, `F8b`): what every step does to a launch's
purse and to the sum of its receipts; that the purse then always covers the receipts follows by induction over any
sequence of steps in which accounts not in a step do not change (the runtime's rule), as `F8.covers` shows.
-/

namespace FairPresale

open LeanSVM Kit LeanSVM.CPI

abbrev Key := ByteArray

/-! ## Reading a parsed account -/

section
variable (s : SvmState) (a : AccountView)
/-- The account's address, its owner, its lamports, its data length, as the entry at `a` holds them. -/
def keyOf : Key := bytesAt s.mem (a + 8) 32
def ownerOf : Key := bytesAt s.mem (a + 40) 32
def lamports : Nat := (s.readU64 (a + 72)).toNat
def dataLen : Nat := (s.readU64 (a + 80)).toNat
/-- Data byte, 32-bit word, 64-bit word and 32-byte key at offset `o` of the account's data. -/
def byte (o : UInt64) : UInt8 := s.mem (a + 88 + o)
def word32 (o : UInt64) : Nat := (s.readU32 (a + 88 + o)).toNat
def word (o : UInt64) : Nat := (s.readU64 (a + 88 + o)).toNat
def keyAt (o : UInt64) : Key := bytesAt s.mem (a + 88 + o) 32
/-- The account signed the transaction; it was given writable. -/
def Signed : Prop := s.mem (a + 1) ≠ 0
/-- A token account's amount, token owner and mint (SPL Token and Token-2022 lay these out alike). -/
def tokenAmount : Nat := word s a 64
def tokenOwner : Key := keyAt s a 32
def tokenMint : Key := keyAt s a 0
/-- What a token account holds; 0 if it is not one yet (under 72 bytes). -/
def held : Nat := if 72 ≤ dataLen s a then tokenAmount s a else 0
end

/-- SPL Token (`Tokenkeg…`) and Token-2022 (`TokenzQd…`). -/
def tokenProgramId : Key := ⟨#[6, 221, 246, 225, 215, 101, 161, 147, 217, 203, 225, 70, 206, 235, 121, 172, 28, 180,
  133, 237, 95, 91, 55, 145, 58, 140, 245, 133, 126, 255, 0, 169]⟩
def token2022ProgramId : Key := ⟨#[6, 221, 246, 225, 238, 117, 143, 222, 24, 66, 93, 188, 228, 108, 205, 218, 182, 26,
  252, 77, 131, 185, 13, 39, 254, 189, 249, 40, 216, 161, 139, 252]⟩

/-- The upgradeable BPF loader (`BPFLoaderUpgradeab1e11111111111111111111111`) and the non-upgradeable one
(`BPFLoader2111111111111111111111111111111111`). -/
def loaderUpgradeableId : Key := ⟨#[2, 168, 246, 145, 78, 136, 161, 176, 226, 16, 21, 62, 247, 99, 174, 43, 0, 194, 185, 61,
  22, 193, 36, 210, 192, 83, 122, 16, 4, 128, 0, 0]⟩
def loaderV2Id : Key := ⟨#[2, 168, 246, 145, 78, 136, 161, 110, 57, 90, 225, 40, 148, 143, 250, 105, 86, 147, 55, 104,
  24, 221, 71, 67, 82, 33, 243, 198, 0, 0, 0, 0]⟩
/-- The native mint, wrapped SOL (`So11111111111111111111111111111111111111112`). -/
def nativeMintId : Key := ⟨#[6, 155, 136, 87, 254, 171, 129, 132, 251, 104, 127, 99, 70, 24, 192, 53, 218, 196, 57, 220,
  26, 235, 59, 85, 152, 160, 240, 0, 0, 0, 0, 1]⟩

/-! ## The launched token's mint

A mint (SPL Token's layout; Token-2022's is the same up to byte 82): the mint authority's tag at 0, the supply at
36, the freeze authority's tag at 46. Token-2022 lists its extensions from byte 166: type (2 bytes), length (2
bytes), value. The standard allows two, the ones every venue of v1 accepts and that have no part in a transfer:
metadata pointer (18) and token metadata (19). -/

def u16At (data : UInt64 → UInt8) (o : UInt64) : UInt16 := ({ mem := data } : SvmState).readU16 o

/-- The extension list from `off` has only allowed types, within `fuel` entries. -/
def extsAllowed (data : UInt64 → UInt8) (len : UInt64) : Nat → UInt64 → Bool
  | 0, _ => false
  | fuel + 1, off =>
    if len < off + 4 then true
    else if u16At data off = 0 then true
    else (u16At data off == 18 || u16At data off == 19) &&
      extsAllowed data len fuel (off + 4 + (u16At data (off + 2)).toUInt64)

/-- The mint at `m` (in state `s`): of SPL Token or Token-2022, initialized, with no freeze authority and no
extension but metadata. No account of it can then be frozen: neither token program lets an authority that is
none be set again. -/
def MintBase (s : SvmState) (m : AccountView) : Prop :=
  (ownerOf s m = tokenProgramId ∨ ownerOf s m = token2022ProgramId) ∧ 82 ≤ dataLen s m ∧ byte s m 45 = 1 ∧
  word32 s m 46 = 0 ∧ extsAllowed (fun i => s.mem (m + 88 + i)) (s.readU64 (m + 80)) 8 166 = true

/-- The mint's authority: none (its supply can never rise), or the account whose key is `k`. -/
def MintAuthority (s : SvmState) (m : AccountView) : Option Key → Prop
  | none => word32 s m 0 = 0
  | some k => word32 s m 0 = 1 ∧ keyAt s m 4 = k

def supplyOf (s : SvmState) (m : AccountView) : Nat := word s m 36

/-! ## The standard's formulas -/

/-- What the pool takes: the raise, up to the hard cap. -/
def usedOf (raised hard : Nat) : Nat := min raised hard
/-- The fee: exactly 5% of what is used, rounded down; half of it (rounded down) to the treasury, the rest to the
buyback pot. -/
def fee (used : Nat) : Nat := used / 20
def treasuryCut (used : Nat) : Nat := fee used / 2
def buybackCut (used : Nat) : Nat := fee used - fee used / 2
/-- A contribution's share after Finalize: tokens at the one price `t_presale / raised`, and the part above the
hard cap back, both rounded down. -/
def tokensFor (amount tPresale raised : Nat) : Nat := amount * tPresale / raised
def backFor (amount raised used : Nat) : Nat := amount * (raised - used) / raised
/-- The pool's tokens: its share of the contributors' (95% without a protocol), so that the pool opens at the price
contributors paid: the pool gets that share of what is used. -/
def poolTokensFor (tPresale bps : Nat) : Nat := tPresale * bps / 10000
/-- The pool's share of the raise (a protocol is pinned: `bps` of what is used; none: all of it after the fee), and
the protocol's: the rest after the fee. -/
def poolQuote (used bps : Nat) (protocol : Bool) : Nat := if protocol then used * bps / 10000 else used - fee used
def protoQuote (used bps : Nat) (protocol : Bool) : Nat := used - fee used - poolQuote used bps protocol
/-- The address Solana derives from a program id and seeds (without the runtime's test that it is off the ed25519
curve, which only refuses some addresses): SHA-256 of the seeds, the bump, the program id and
"ProgramDerivedAddress". -/
def derived (seeds : List UInt8) (bump : UInt8) (prog : Key) : Key :=
  ⟨(Sha256.hash (seeds ++ [bump] ++ prog.data.toList ++ "ProgramDerivedAddress".toUTF8.data.toList)).toArray⟩
/-- The team's tokens vested at `now`: linear over `len` seconds from the pool's opening. -/
def vestedAt (tTeam opened len now : Nat) : Nat := tTeam * min (now - opened) len / len

/-! ## Build constants and the adapter -/

/-- The build's constants, shown on its page. -/
structure Consts where
  /-- Least seconds between Announce and the window's opening. -/
  notice : Nat
  /-- Seconds from the window's end to the finalize deadline. -/
  window : Nat
  /-- The team's vesting length (seconds). -/
  vestLen : Nat
  /-- What a venue may leave of what it is offered: `x / dustDen` (tokens; the quote of a USDC launch). -/
  dustDen : Nat
  /-- What a SOL Finalize lets the venue leave of the pool's share, in lamports; it goes to the buyback destination. -/
  solDust : Nat
  /-- Where the fee goes: two accounts for SOL launches (lamports), two token accounts for USDC launches. -/
  treasury : Key
  buyback : Key
  treasuryUsdc : Key
  buybackUsdc : Key

def Consts.dust (K : Consts) (x : Nat) : Nat := x / K.dustDen

/-- Where a program's records keep what the slots read. Offsets are into an account's data. -/
structure Adapter where
  launchTag : UInt64
  launchLen : UInt64
  receiptTag : UInt64
  receiptLen : UInt64
  /-- Byte ranges (offset, length) of a launch written once, at Announce: its parameters. -/
  params : List (UInt64 × UInt64)
  /-- A launch's quote (0: SOL, its purse is the launch account's lamports; else USDC, its purse is the quote
  vault) and state (the value `finalized` once Finalize ran, `reclaimed` once Reclaim ran). -/
  quoteAt : UInt64
  stateAt : UInt64
  announcedState : UInt8
  finalizedState : UInt8
  reclaimedState : UInt8
  mintAt : UInt64
  vaultAt : UInt64
  quoteVaultAt : UInt64
  launcherAt : UInt64
  teamAt : UInt64
  announcedAt : UInt64
  startAt : UInt64
  endAt : UInt64
  deadlineAt : UInt64
  softAt : UInt64
  hardAt : UInt64
  presaleAt : UInt64
  poolTokensAt : UInt64
  teamTokensAt : UInt64
  vestAt : UInt64
  raisedAt : UInt64
  usedAt : UInt64
  openedAt : UInt64
  openAt : UInt64
  paidBackAt : UInt64
  claimedAt : UInt64
  teamClaimedAt : UInt64
  baseAt : UInt64
  poolAt : UInt64
  /-- The allocation table (six entries of 16 bytes: kind, amount at +8), the pool's share of what is used (basis
  points), the protocol's tokens, how the mint authority and the LP go (0: revoked, burned or locked; 1: to the
  protocol), and the protocol: its program id, the SHA-256 of its bytes, the destination derived from it, its seeds
  (their length and the bump). -/
  tableAt : UInt64
  bpsAt : UInt64
  protoTokensAt : UInt64
  mintModeAt : UInt64
  lpModeAt : UInt64
  protoAt : UInt64
  hashAt : UInt64
  destAt : UInt64
  seedsAt : UInt64
  seedLenAt : UInt64
  destBumpAt : UInt64
  /-- (v5) The pool and LP terms, parameters recorded at Announce: the fill mode (0: contributions above the hard
  cap are taken and paid back pro rata after Finalize; otherwise the raise stops at the hard cap), how the LP leaves
  (0: locked for ever, its fee rights at the LP's destination; 1: sent unlocked to the destination; 2: burned), the
  LP's destination; and the byte a launch whose Finalize left the LP with its authority (Raydium CPMM) sets once the
  LP is out (LockLp). -/
  fillAt : UInt64
  lpLockAt : UInt64
  lpDestAt : UInt64
  lpDoneAt : UInt64
  /-- A receipt's launch, contributor and amount. -/
  rLaunchAt : UInt64
  rOwnerAt : UInt64
  rAmountAt : UInt64

section
variable (A : Adapter) (pid : Key) (s : SvmState)

abbrev IsLaunch (a : AccountView) : Prop :=
  ownerOf s a = pid ∧ s.readU64 (a + 80) = A.launchLen ∧ s.readU64 (a + 88) = A.launchTag
abbrev IsReceipt (r : AccountView) : Prop :=
  ownerOf s r = pid ∧ s.readU64 (r + 80) = A.receiptLen ∧ s.readU64 (r + 88) = A.receiptTag
/-- `r` is a receipt of the launch `l`. -/
abbrev ReceiptOf (l r : AccountView) : Prop := IsReceipt A pid s r ∧ keyAt s r A.rLaunchAt = keyOf s l

abbrev isSol (l : AccountView) : Prop := byte s l A.quoteAt = 0
/-- The launch pins a protocol (its program id is not all zero). -/
abbrev Declared (l : AccountView) : Prop := keyAt s l A.protoAt ≠ ⟨(List.replicate 32 (0 : UInt8)).toArray⟩
/-- The total of the table's entries of kind `k` (six entries of 16 bytes: kind, amount at +8). -/
def tableTotal (l : AccountView) (k : UInt8) : Nat :=
  ((List.range 6).map fun i =>
    if byte s l (A.tableAt + (16 * i).toUInt64) = k then word s l (A.tableAt + (16 * i).toUInt64 + 8) else 0).sum
abbrev Finalized (l : AccountView) : Prop := byte s l A.stateAt = A.finalizedState
def raisedOf (l : AccountView) : Nat := word s l A.raisedAt
def hardOf (l : AccountView) : Nat := word s l A.hardAt
def usedRec (l : AccountView) : Nat := word s l A.usedAt
def paidBackOf (l : AccountView) : Nat := word s l A.paidBackAt
/-- What a launch still owes its receipts, by its counters: what was raised less what was paid back, and after
Finalize less what the pool used. -/
def owedOf (l : AccountView) : Nat :=
  raisedOf A s l - paidBackOf A s l - (if Finalized A s l then usedRec A s l else 0)
/-- What one open receipt is owed: its amount before Finalize; its part above the hard cap after. -/
def owedTo (l r : AccountView) : Nat :=
  if Finalized A s l then backFor (word s r A.rAmountAt) (raisedOf A s l) (usedRec A s l) else word s r A.rAmountAt
/-- The launch's purse: SOL, the launch account's lamports; USDC, the quote vault's balance (`q` is the quote vault). -/
def purse (l q : AccountView) : Nat := if isSol A s l then lamports s l else tokenAmount s q
end

/-! ## Programs, machines, steps -/

/-- A program after its account walk: run on the parsed accounts `as`, the instruction data at `ix` (`len`
bytes) and the address of the program's id `pidp`. -/
abbrev Prog := List AccountView → Ptr → UInt64 → Ptr → SolanaM Unit

/-- A machine the runtime could have set up for a run on the parsed accounts `as`: the stack where the loader puts
it; each account's entry in the input region, the entries apart, each with its data and the 10 KiB the runtime
leaves after it; two different entries hold two different accounts; the instruction data and the program id after
the accounts; as many accounts as a u64 counts. -/
structure Laid (s : SvmState) (pid : Key) (as : List AccountView) (ix len pidp : UInt64) : Prop where
  stack : s.stackSp = 0x200001000
  region : ∀ a ∈ as, 0x400000000 ≤ a.toNat ∧ dataLen s a ≤ 10485760 ∧ a.toNat + 88 + dataLen s a + 10240 ≤ ix.toNat
  apart : ∀ a ∈ as, ∀ b ∈ as, a ≠ b →
    a.toNat + 88 + dataLen s a + 10240 ≤ b.toNat ∨ b.toNat + 88 + dataLen s b + 10240 ≤ a.toNat
  distinct : ∀ a ∈ as, ∀ b ∈ as, keyOf s a = keyOf s b → a = b
  data : ix.toNat + len.toNat ≤ pidp.toNat ∧ pidp.toNat + 32 + 2 ^ 24 < 2 ^ 64
  program : bytesAt s.mem pidp 32 = pid
  /-- The number of accounts is the input's u64 count. -/
  count : as.length < 2 ^ 64

/-- What a successful call leaves in memory, as lean-svm commits it: the callee's proposal on the regions of the
accounts it was given writable, the caller's memory elsewhere. -/
def committed (mem : Mem) (inv : CpiInvocation) (m' : Mem) : Mem :=
  fun x => if cpiAddrWritable m' inv.infos x then m' x else mem x

/-- **Assumed of the runtime (Agave's rules):** a call the program makes never changes the owner, the data length
or a data byte of an account the program owns, nor lowers its lamports (only an account's owner may change its data
or debit it, and the program never calls itself); and an account that a call makes the program's has all its data
zero (the runtime lets an account change owner only so); and no call changes the first 40 bytes of an account's
entry, its flags and its address (the runtime never rewrites them). Stated of the accounts of the run, at any
memory. -/
def OwnedKept (h : Mem → CpiInvocation → UInt64 × Mem) (pid : Key) (as : List AccountView) : Prop :=
  ∀ mem inv, (h mem inv).1 = 0 → ∀ a ∈ as,
    let m := committed mem inv (h mem inv).2
    (bytesAt mem (a + 40) 32 = pid →
      bytesAt m (a + 40) 32 = pid ∧ memReadU64 m (a + 80) = memReadU64 mem (a + 80) ∧
      (∀ i : UInt64, i < memReadU64 mem (a + 80) → m (a + 88 + i) = mem (a + 88 + i)) ∧
      (memReadU64 mem (a + 72)).toNat ≤ (memReadU64 m (a + 72)).toNat) ∧
    (bytesAt mem (a + 40) 32 ≠ pid → bytesAt m (a + 40) 32 = pid →
      ∀ i : UInt64, i < memReadU64 m (a + 80) → m (a + 88 + i) = 0) ∧
    (∀ i : UInt64, i < 40 → m (a + i) = mem (a + i))

/-- One successful run of the program on the parsed accounts `as`, from `s` to `s'`. -/
def Run (P : Prog) (pid : Key) (s s' : SvmState) (as : List AccountView) : Prop :=
  ∃ ix len pidp, Laid s pid as ix len pidp ∧ OwnedKept s.cpiHandler pid as ∧ P as ix len pidp s = .ok () s'

/-! ## The slots

In each, `s` is the machine before the run and `s'` after; `now` is the clock's unix time of the run
(`s.unixTimestamp`). -/

section
variable (K : Consts) (A : Adapter) (P : Prog)

/-- **F1, announced with notice, parameters fixed.** The step that makes an account a launch records the time it
ran, a window that opens at least `notice` later and closes after it opens, and a deadline `window` after the
close. In every step, a launch stays a launch and none of its parameter bytes changes. -/
def F1.Body (pid : Key) (s s' : SvmState) (as : List AccountView) : Prop :=
    (∀ l ∈ as, ¬ IsLaunch A pid s l → IsLaunch A pid s' l →
      word s' l A.announcedAt = s.unixTimestamp.toNat ∧ word s' l A.announcedAt + K.notice ≤ word s' l A.startAt ∧
      word s' l A.startAt < word s' l A.endAt ∧ word s' l A.deadlineAt = word s' l A.endAt + K.window) ∧
    (∀ l ∈ as, IsLaunch A pid s l → IsLaunch A pid s' l ∧
      ∀ r ∈ A.params, ∀ i : UInt64, i < r.2 → byte s' l (r.1 + i) = byte s l (r.1 + i))

def F1 : Prop := ∀ pid s s' as, Run P pid s s' as → F1.Body K A pid s s' as

/-- **F3, one price.** In every step that closes an open receipt of a finalized launch, the receipt's contributor
gets, in a token account of their own of the launch's mint, exactly `⌊amount · t_presale / raised⌋` tokens, which
leave the launch's vault; and exactly `⌊amount · (raised − used) / raised⌋` of the quote back (SOL: to their account,
with the receipt's lamports; USDC: to a token account of their own of the quote vault's mint). The same formula for
every contributor: everyone pays `used / t_presale` a token, to within one base unit. -/
def F3.Body (pid : Key) (s s' : SvmState) (as : List AccountView) : Prop := ∀ l ∈ as, ∀ r ∈ as,
    IsLaunch A pid s l → Finalized A s l → ReceiptOf A pid s l r → ¬ IsReceipt A pid s' r →
    let n := word s r A.rAmountAt
    let tok := tokensFor n (word s l A.presaleAt) (raisedOf A s l)
    let back := backFor n (raisedOf A s l) (usedRec A s l)
    (∃ d ∈ as, tokenOwner s d = keyAt s r A.rOwnerAt ∧ tokenMint s d = keyAt s l A.mintAt ∧
      tokenAmount s' d = tokenAmount s d + tok) ∧
    (∃ v ∈ as, keyOf s v = keyAt s l A.vaultAt ∧ tokenAmount s' v + tok = tokenAmount s v) ∧
    (isSol A s l → ∃ o ∈ as, keyOf s o = keyAt s r A.rOwnerAt ∧ lamports s' o = lamports s o + back + lamports s r) ∧
    (¬ isSol A s l → ∃ q ∈ as, tokenOwner s q = keyAt s r A.rOwnerAt ∧
      (∃ qv ∈ as, keyOf s qv = keyAt s l A.quoteVaultAt ∧ tokenMint s q = tokenMint s qv) ∧
      tokenAmount s' q = tokenAmount s q + back)

def F3 : Prop := ∀ pid s s' as, Run P pid s s' as → F3.Body A pid s s' as

/-- **F4, the fee, exactly.** In every step that finalizes a launch: `used = min(raised, hard)` is recorded, and
the build's treasury gets exactly `⌊used/20⌋/2`, its buyback destination exactly `⌊used/20⌋ − ⌊used/20⌋/2` (SOL
launches: lamports of the two accounts, and the buyback destination also what the venue left of the pool's share,
at most `solDust` lamports; USDC launches: tokens of the two token accounts). -/
def F4.Body (pid : Key) (s s' : SvmState) (as : List AccountView) : Prop := ∀ l ∈ as, IsLaunch A pid s l → ¬ Finalized A s l → Finalized A s' l →
    let used := usedOf (raisedOf A s l) (hardOf A s l)
    usedRec A s' l = used ∧
    (isSol A s l → ∃ t ∈ as, ∃ b ∈ as, keyOf s t = K.treasury ∧ keyOf s b = K.buyback ∧
      lamports s' t = lamports s t + treasuryCut used ∧
      ∃ x, x ≤ K.solDust ∧ lamports s' b = lamports s b + buybackCut used + x) ∧
    (¬ isSol A s l → ∃ t ∈ as, ∃ b ∈ as, keyOf s t = K.treasuryUsdc ∧ keyOf s b = K.buybackUsdc ∧
      tokenAmount s' t = tokenAmount s t + treasuryCut used ∧ tokenAmount s' b = tokenAmount s b + buybackCut used)

def F4 : Prop := ∀ pid s s' as, Run P pid s s' as → F4.Body K A pid s s' as

/-- **F5, the whole supply and its table; the mint path; T1, the team's cap.** The step that makes an account a
launch leaves: its mint with no freeze authority and no extension but metadata (`MintBase`), and with no mint
authority (mode 0) or as mint authority an account of the step that did not sign it, the vault's holder (mode 1:
handed to the protocol at Finalize, H1); its vault, a token account of that mint held by that account, with no
delegate and no close authority, holding the whole supply; its allocation table in its record, every entry of a
known kind (1 presale, 2 pool, 3 team, 4 protocol), the totals by kind its presale, pool, team and protocol
amounts, which together are the whole supply; the pool's part `⌊t_presale · bps / 10000⌋` with `bps ≤ 9500`; the
team's at most a tenth of the supply; without a protocol, a pool share of 95% and nothing for a protocol; with
one, the destination the address derived from it with the stated seeds. -/
def F5.Body (pid : Key) (s s' : SvmState) (as : List AccountView) : Prop :=
  ∀ l ∈ as, ¬ IsLaunch A pid s l → IsLaunch A pid s' l →
    ∃ m ∈ as, ∃ v ∈ as, ∃ au ∈ as,
      keyOf s m = keyAt s' l A.mintAt ∧ keyOf s v = keyAt s' l A.vaultAt ∧ MintBase s' m ∧
      MintAuthority s' m (if byte s' l A.mintModeAt = 0 then none else some (keyOf s au)) ∧
      tokenMint s' v = keyOf s m ∧ tokenOwner s' v = keyOf s au ∧ ¬ Signed s au ∧
      word32 s' v 72 = 0 ∧ word32 s' v 129 = 0 ∧
      tokenAmount s' v = supplyOf s' m ∧
      (∀ i : Nat, i < 6 → byte s' l (A.tableAt + (16 * i).toUInt64) ≤ 4) ∧
      word s' l A.presaleAt = tableTotal A s' l 1 ∧ word s' l A.poolTokensAt = tableTotal A s' l 2 ∧
      word s' l A.teamTokensAt = tableTotal A s' l 3 ∧ word s' l A.protoTokensAt = tableTotal A s' l 4 ∧
      supplyOf s' m = word s' l A.presaleAt + word s' l A.poolTokensAt + word s' l A.teamTokensAt +
        word s' l A.protoTokensAt ∧
      word s' l A.poolTokensAt = poolTokensFor (word s' l A.presaleAt) (word s' l A.bpsAt) ∧
      word s' l A.bpsAt ≤ 9500 ∧
      word s' l A.teamTokensAt ≤ supplyOf s' m / 10 ∧ word s' l A.vestAt = K.vestLen ∧
      (¬ Declared A s' l → word s' l A.bpsAt = 9500 ∧ word s' l A.protoTokensAt = 0 ∧ byte s' l A.mintModeAt = 0 ∧
        byte s' l A.lpModeAt = 0) ∧
      (Declared A s' l → keyAt s' l A.destAt =
        derived ((List.range (byte s' l A.seedLenAt).toNat).map fun i => byte s' l (A.seedsAt + i.toUInt64))
          (byte s' l A.destBumpAt) (keyAt s' l A.protoAt))

def F5 : Prop := ∀ pid s s' as, Run P pid s s' as → F5.Body K A pid s s' as

/-- **F6, the raise to the pool.** In every step that finalizes a launch: the vault gave up its pool tokens, but for
at most the dust, and exactly the protocol's tokens (if one is pinned); the purse paid exactly `used` (SOL: the fee,
the pool's share offered to the venue — what the venue left of it, at most `solDust` lamports, went to the buyback
destination (F4) — and the protocol's share) or, USDC, `used` but for at most the dust of the pool's share, which
stays in the quote vault; and the raise reached the pool: the pool the launch records is the venue's (`venue`), and
its record names (at `vaOff` or `vbOff`) a vault of the quote mint (SOL: the native mint; USDC: the quote vault's)
whose amount rose (from what it held before the step, 0 if it was not a token account yet) by the pool's share but
for at most `solDust` (SOL) or the dust (USDC). -/
def F6.Body (venue : Key) (vaOff vbOff : UInt64) (pid : Key) (s s' : SvmState) (as : List AccountView) : Prop :=
  ∀ l ∈ as, IsLaunch A pid s l → ¬ Finalized A s l → Finalized A s' l →
    let used := usedOf (raisedOf A s l) (hardOf A s l)
    let tp := word s l A.poolTokensAt
    let tq := if Declared A s l then word s l A.protoTokensAt else 0
    let pq := poolQuote used (word s l A.bpsAt) (decide (Declared A s l))
    (∃ v ∈ as, keyOf s v = keyAt s l A.vaultAt ∧ tokenAmount s' v + tq ≤ tokenAmount s v ∧
      tokenAmount s v - tokenAmount s' v - tq ≤ tp ∧ tp - (tokenAmount s v - tokenAmount s' v - tq) ≤ K.dust tp) ∧
    (isSol A s l → lamports s' l + used = lamports s l) ∧
    (¬ isSol A s l → ∃ q ∈ as, keyOf s q = keyAt s l A.quoteVaultAt ∧ tokenAmount s' q ≤ tokenAmount s q ∧
      tokenAmount s q - tokenAmount s' q ≤ used ∧ used - (tokenAmount s q - tokenAmount s' q) ≤ K.dust pq) ∧
    (∃ pl ∈ as, ∃ qv ∈ as, keyOf s pl = keyAt s' l A.poolAt ∧ ownerOf s' pl = venue ∧
      (keyAt s' pl vaOff = keyOf s qv ∨ keyAt s' pl vbOff = keyOf s qv) ∧
      held s qv ≤ tokenAmount s' qv ∧
      (isSol A s l → tokenMint s' qv = nativeMintId ∧ pq ≤ tokenAmount s' qv - held s qv + K.solDust) ∧
      (¬ isSol A s l → (∃ q ∈ as, keyOf s q = keyAt s l A.quoteVaultAt ∧ tokenMint s' qv = tokenMint s' q) ∧
        pq ≤ tokenAmount s' qv - held s qv + K.dust pq))

def F6 (venue : Key) (vaOff vbOff : UInt64) : Prop :=
  ∀ pid s s' as, Run P pid s s' as → F6.Body K A venue vaOff vbOff pid s s' as

/-! **F7, the LP as recorded** (v5; it replaces v1's F7burn and F7lock). Announce records how the LP leaves
(`lpLockAt`: 0 locked for ever with its fee rights at the LP's destination, 1 sent unlocked to the destination, 2
burned) and the destination (`lpDestAt`); F1 keeps both. One statement per kind of venue, as each venue's LP is: -/

/-- **F7 on a venue whose LP is a token, handed out in Finalize** (the Lean AMM, whose builds record 1 or 2): every
step that finalizes a launch ends with the pool the launch records the venue's (`venue`), its record naming (at
`lpOff`) the LP mint; a token account of that LP mint, held by an account of the step that did not sign it and that
holds the launch's vault (the launch's authority), holding none of the LP the venue minted to it; and, burned (2), no
token of that LP mint exists any more (its supply is 0), or, otherwise, a token account of the LP mint held by the
recorded destination holds the mint's whole supply, which is not 0: every LP token there is. -/
def F7amm.Body (venue : Key) (lpOff : UInt64) (pid : Key) (s s' : SvmState) (as : List AccountView) : Prop :=
  ∀ l ∈ as, IsLaunch A pid s l → ¬ Finalized A s l → Finalized A s' l →
    ∃ lp ∈ as, ∃ au ∈ as, ∃ m ∈ as, ∃ v ∈ as, tokenOwner s' lp = keyOf s au ∧ ¬ Signed s au ∧ tokenAmount s' lp = 0 ∧
      keyOf s v = keyAt s l A.vaultAt ∧ tokenOwner s' v = keyOf s au ∧ tokenMint s' lp = keyOf s m ∧
      82 ≤ dataLen s' m ∧
      (∃ pl ∈ as, keyOf s pl = keyAt s' l A.poolAt ∧ ownerOf s' pl = venue ∧ keyAt s' pl lpOff = keyOf s m) ∧
      (byte s l A.lpLockAt = 2 → supplyOf s' m = 0) ∧
      (byte s l A.lpLockAt ≠ 2 → ∃ t ∈ as, tokenOwner s' t = keyAt s l A.lpDestAt ∧ tokenMint s' t = keyOf s m ∧
        0 < tokenAmount s' t ∧ tokenAmount s' t = supplyOf s' m)

def F7amm (venue : Key) (lpOff : UInt64) : Prop :=
  ∀ pid s s' as, Run P pid s s' as → F7amm.Body A venue lpOff pid s s' as

/-- **F7 on Meteora DAMM v2** (whose position record keeps, after its 8-byte tag, its pool at 8, its NFT's mint at
40, its unlocked liquidity at 152, its vesting liquidity at 168, its permanently locked liquidity at 184; the NFT's
holder owns the position: it claims its fees, and withdraws what is unlocked): every step that finalizes a launch
ends with a position of the venue `venue`, of the pool the launch records (the venue's too), with no liquidity
vesting; locked (0): none unlocked and some locked for ever; otherwise: some unlocked and none locked; and its NFT,
alone (an amount of 1), in a token account held by the recorded destination. -/
def F7damm.Body (venue : Key) (pid : Key) (s s' : SvmState) (as : List AccountView) : Prop :=
  ∀ l ∈ as, IsLaunch A pid s l → ¬ Finalized A s l → Finalized A s' l →
    ∃ pos ∈ as, ∃ nft ∈ as, ownerOf s' pos = venue ∧ keyAt s' pos 8 = keyAt s' l A.poolAt ∧
      word s' pos 168 = 0 ∧ word s' pos 176 = 0 ∧
      (byte s l A.lpLockAt = 0 → word s' pos 152 = 0 ∧ word s' pos 160 = 0 ∧ (word s' pos 184 ≠ 0 ∨ word s' pos 192 ≠ 0)) ∧
      (byte s l A.lpLockAt ≠ 0 → (word s' pos 152 ≠ 0 ∨ word s' pos 160 ≠ 0) ∧ word s' pos 184 = 0 ∧ word s' pos 192 = 0) ∧
      keyAt s' pos 40 = tokenMint s' nft ∧ tokenOwner s' nft = keyAt s l A.lpDestAt ∧ tokenAmount s' nft = 1 ∧
      ∃ pl ∈ as, keyOf s pl = keyAt s' l A.poolAt ∧ ownerOf s' pl = venue

def F7damm (venue : Key) : Prop := ∀ pid s s' as, Run P pid s s' as → F7damm.Body A venue pid s s' as

/-- **F7 on Raydium CPMM, completed by a second step** (LockLp; the locking program `lockProg` keeps, in a record of
its own after an 8-byte tag, the amount locked at 8, the pool at 64, the fee key's mint at 96 and the LP mint at 160,
and the locked LP in a token account its authority `lockAuth` holds; the fee key's holder collects the locked LP's
fees). (a) Every step that finalizes a launch leaves the LP out flag 0 and the pool the launch records the venue's,
naming (at `lpOff`) the LP mint, whose whole supply, not 0, is in a token account held by an account of the step that
did not sign it and that holds the launch's vault (the launch's authority). (b) Every step that sets a finalized
launch's LP out flag: the recorded pool, the venue's, names the LP mint (at `lpOff`); the step empties a token
account of it held by an account that did not sign the step; and, locked (0), a record of the locking program shows
for that pool and mint exactly what that account held locked, a token account of the LP mint held by the locking
authority rose by exactly that, and the fee key (an amount of 1 of the mint the record names) is in a token account
held by the recorded destination; otherwise, a token account of the LP mint held by the recorded destination rose by
exactly what that account held. (c) No step changes the flag once set. -/
def F7cpmm.Body (venue lockProg lockAuth : Key) (lpOff : UInt64) (pid : Key) (s s' : SvmState)
    (as : List AccountView) : Prop :=
  (∀ l ∈ as, IsLaunch A pid s l → ¬ Finalized A s l → Finalized A s' l →
    byte s' l A.lpDoneAt = 0 ∧
    ∃ pl ∈ as, ∃ m ∈ as, ∃ lp ∈ as, ∃ au ∈ as, ∃ v ∈ as, keyOf s pl = keyAt s' l A.poolAt ∧ ownerOf s' pl = venue ∧
      keyAt s' pl lpOff = keyOf s m ∧ tokenMint s' lp = keyOf s m ∧ tokenOwner s' lp = keyOf s au ∧ ¬ Signed s au ∧
      keyOf s v = keyAt s l A.vaultAt ∧ tokenOwner s' v = keyOf s au ∧
      0 < tokenAmount s' lp ∧ tokenAmount s' lp = supplyOf s' m) ∧
  (∀ l ∈ as, IsLaunch A pid s l → Finalized A s l → byte s l A.lpDoneAt = 0 → byte s' l A.lpDoneAt ≠ 0 →
    ∃ pl ∈ as, ∃ m ∈ as, ∃ lp ∈ as, ∃ au ∈ as, keyOf s pl = keyAt s l A.poolAt ∧ ownerOf s pl = venue ∧
      keyAt s pl lpOff = keyOf s m ∧ tokenMint s lp = keyOf s m ∧ tokenOwner s lp = keyOf s au ∧ ¬ Signed s au ∧
      0 < tokenAmount s lp ∧ tokenAmount s' lp = 0 ∧
      (byte s l A.lpLockAt = 0 → ∃ lk ∈ as, ∃ lv ∈ as, ∃ fk ∈ as, ownerOf s' lk = lockProg ∧
        word s' lk 8 = tokenAmount s lp ∧ keyAt s' lk 64 = keyOf s pl ∧ keyAt s' lk 160 = keyOf s m ∧
        tokenMint s' lv = keyOf s m ∧ tokenOwner s' lv = lockAuth ∧ tokenAmount s' lv = held s lv + tokenAmount s lp ∧
        tokenOwner s' fk = keyAt s l A.lpDestAt ∧ tokenMint s' fk = keyAt s' lk 96 ∧ tokenAmount s' fk = 1) ∧
      (byte s l A.lpLockAt ≠ 0 → ∃ t ∈ as, tokenOwner s' t = keyAt s l A.lpDestAt ∧ tokenMint s' t = keyOf s m ∧
        tokenAmount s' t = tokenAmount s t + tokenAmount s lp)) ∧
  (∀ l ∈ as, IsLaunch A pid s l → byte s l A.lpDoneAt ≠ 0 → IsLaunch A pid s' l →
    byte s' l A.lpDoneAt = byte s l A.lpDoneAt)

def F7cpmm (venue lockProg lockAuth : Key) (lpOff : UInt64) : Prop :=
  ∀ pid s s' as, Run P pid s s' as → F7cpmm.Body A venue lockProg lockAuth lpOff pid s s' as

/-- **F8a, the purse covers what is owed, step by step.** In every step that keeps a launch a launch: if it is a
SOL launch, its lamports less what it owes (`owedOf`) do not go down; if it is a USDC launch and the step changes
what it owes, its quote vault is in the step, and the vault's balance less what is owed does not go down. With the
base the launch records at Announce (its lamports then, its rent; 0 for USDC, whose quote vault starts empty) this
gives the purse ≥ base + owed for ever, since nothing else lowers it (`OwnedKept`, and a token account the program
holds moves only by its signature). -/
def F8a.Body (pid : Key) (s s' : SvmState) (as : List AccountView) : Prop := ∀ l ∈ as, IsLaunch A pid s l → IsLaunch A pid s' l →
    (isSol A s l → lamports s l + owedOf A s' l ≤ lamports s' l + owedOf A s l) ∧
    (¬ isSol A s l → owedOf A s' l ≠ owedOf A s l →
      ∃ q ∈ as, keyOf s q = keyAt s l A.quoteVaultAt ∧ tokenAmount s q + owedOf A s' l ≤ tokenAmount s' q + owedOf A s l)

def F8a : Prop := ∀ pid s s' as, Run P pid s s' as → F8a.Body A pid s s' as

/-- **F8b, receipts and counters move together.** In every step that does not finalize a launch, for every launch
of the step: what it owes by its counters changes by exactly what its receipts of the step are owed changes (a
receipt that is closed, or not yet made, is owed nothing). Receipts of other steps do not change (they are not in
the step). The step that finalizes a launch changes what every one of its receipts is owed (from its amount to its
part above the hard cap): `F8f` says it is made on counters that cover them (nothing paid back yet, `used ≤
raised`), so that `shares_le` bounds their sum by `raised − used`. -/
def F8b.Body (pid : Key) (s s' : SvmState) (as : List AccountView) : Prop := ∀ l ∈ as, IsLaunch A pid s l → IsLaunch A pid s' l →
    (Finalized A s l ↔ Finalized A s' l) →
    ∀ rs : List AccountView, rs.Nodup → (∀ r ∈ rs, r ∈ as) → (∀ r ∈ as, ReceiptOf A pid s l r ∨ ReceiptOf A pid s' l r → r ∈ rs) →
      owedOf A s' l + (rs.map fun r => if ReceiptOf A pid s l r then owedTo A s l r else 0).sum =
        owedOf A s l + (rs.map fun r => if ReceiptOf A pid s' l r then owedTo A s' l r else 0).sum

def F8b : Prop := ∀ pid s s' as, Run P pid s s' as → F8b.Body A pid s s' as

/-- **F8f, Finalize on covering counters.** A step that finalizes a launch finds nothing paid back yet and records
`used ≤ raised`. -/
def F8f.Body (pid : Key) (s s' : SvmState) (as : List AccountView) : Prop :=
  ∀ l ∈ as, IsLaunch A pid s l → ¬ Finalized A s l → Finalized A s' l →
    paidBackOf A s l = 0 ∧ usedRec A s' l ≤ raisedOf A s l ∧ raisedOf A s' l = raisedOf A s l ∧ paidBackOf A s' l = 0

def F8f : Prop := ∀ pid s s' as, Run P pid s s' as → F8f.Body A pid s s' as

/-- **F8h, the hard cap of a launch that stops at it** (v5). In every step, a launch of fill mode not 0 that was
not over its hard cap (or that the step makes) is not over it after: `raised ≤ hard`. So, by induction over any
sequence of steps, such a launch never takes more than its hard cap, `used = raised`, and its claims pay nothing
back (F3's `backFor` is 0). -/
def F8h.Body (pid : Key) (s s' : SvmState) (as : List AccountView) : Prop :=
  ∀ l ∈ as, IsLaunch A pid s' l → byte s' l A.fillAt ≠ 0 → (IsLaunch A pid s l → raisedOf A s l ≤ hardOf A s l) →
    raisedOf A s' l ≤ hardOf A s' l

def F8h : Prop := ∀ pid s s' as, Run P pid s s' as → F8h.Body A pid s s' as

/-- **H1, the handover: only to the pinned, frozen program, of the pinned bytes.** In every step that finalizes a
launch that pins a protocol: the step holds the pinned program, which (as the step found it) is of the upgradeable
loader with a data account that has no upgrade authority and whose bytes after its 45-byte header hash to the pinned
SHA-256 (no other loader's program can be pinned); and the protocol's allocation reached
accounts of the destination the launch recorded (derived from that program, F5): exactly its tokens, in a token
account the destination holds; exactly its share of the raise (`used − fee − pool's share`: SOL to the destination's
lamports, USDC to a token account it holds); the mint authority, if the launch held it (mode 1); and the LP, if
the launch hands it over (mode 1), into a token account the destination holds of the LP mint that the pool the launch
records (the venue's, `venue`) names at `lpOff`, which then holds more than before (than nothing, if it was not yet a
token account: the step may make it, and the runtime does not let a program read past an account's data) and the
mint's whole supply: every LP token there is. -/
def H1.Body (venue : Key) (lpOff : UInt64) (pid : Key) (s s' : SvmState) (as : List AccountView) : Prop :=
  ∀ l ∈ as, IsLaunch A pid s l → ¬ Finalized A s l → Finalized A s' l → Declared A s l →
    let used := usedOf (raisedOf A s l) (hardOf A s l)
    let dest := keyAt s l A.destAt
    let pq := protoQuote used (word s l A.bpsAt) true
    (∃ g ∈ as, keyOf s g = keyAt s l A.protoAt ∧
      ownerOf s g = loaderUpgradeableId ∧ word32 s g 0 = 2 ∧ ∃ pd ∈ as, keyAt s g 4 = keyOf s pd ∧
        ownerOf s pd = loaderUpgradeableId ∧ word32 s pd 0 = 3 ∧ byte s pd 12 = 0 ∧ 45 ≤ dataLen s pd ∧
        ⟨(Sha256.hash ((List.range (dataLen s pd - 45)).map fun i => byte s pd (45 + i.toUInt64))).toArray⟩ =
          keyAt s l A.hashAt) ∧
    (∃ t ∈ as, tokenOwner s t = dest ∧ tokenAmount s' t = tokenAmount s t + word s l A.protoTokensAt) ∧
    (isSol A s l → ∃ d ∈ as, keyOf s d = dest ∧ lamports s' d = lamports s d + pq) ∧
    (¬ isSol A s l → ∃ q ∈ as, tokenOwner s q = dest ∧ tokenAmount s' q = tokenAmount s q + pq) ∧
    (byte s l A.mintModeAt ≠ 0 → ∃ m ∈ as, keyOf s m = keyAt s l A.mintAt ∧ MintAuthority s' m (some dest)) ∧
    (byte s l A.lpModeAt ≠ 0 → ∃ t ∈ as, ∃ m ∈ as, tokenOwner s' t = dest ∧ tokenMint s' t = keyOf s m ∧
      82 ≤ dataLen s' m ∧ (if 72 ≤ dataLen s t then tokenAmount s t else 0) < tokenAmount s' t ∧
      tokenAmount s' t = supplyOf s' m ∧
      ∃ pl ∈ as, keyOf s pl = keyAt s' l A.poolAt ∧ ownerOf s' pl = venue ∧ keyAt s' pl lpOff = keyOf s m)

def H1 (venue : Key) (lpOff : UInt64) : Prop :=
  ∀ pid s s' as, Run P pid s s' as → H1.Body A venue lpOff pid s s' as

/-- **H2, nothing handed over before Finalize; the rest covered.** What a launch owes in tokens: the whole supply
while it is announced (the protocol's allocation with it), nothing once reclaimed (all back to the launcher), and
after Finalize the contributors' tokens not yet claimed and the team's not yet paid. In every step that changes a
launch's state or its token counters, its vault is in the step, and its balance less what it owes in tokens does
not go down (the step into RECLAIMED, which returns the whole vault to the launcher, is F10's). So no token leaves
the vault for the protocol, or anyone, but as the slots say: Finalize (F6, H1), claims (F3), the team (F12),
Reclaim (F10). -/
def owedTokens (A : Adapter) (s : SvmState) (l : AccountView) : Nat :=
  if byte s l A.stateAt = A.announcedState then
    word s l A.presaleAt + word s l A.poolTokensAt + word s l A.teamTokensAt + word s l A.protoTokensAt
  else if Finalized A s l then
    (word s l A.presaleAt - word s l A.claimedAt) + (word s l A.teamTokensAt - word s l A.teamClaimedAt)
  else 0

def H2.Body (pid : Key) (s s' : SvmState) (as : List AccountView) : Prop :=
  ∀ l ∈ as, IsLaunch A pid s l → IsLaunch A pid s' l →
    byte s' l A.stateAt ≠ A.reclaimedState →
    (byte s' l A.stateAt ≠ byte s l A.stateAt ∨ word s' l A.claimedAt ≠ word s l A.claimedAt ∨
      word s' l A.teamClaimedAt ≠ word s l A.teamClaimedAt) →
    ∃ v ∈ as, keyOf s v = keyAt s l A.vaultAt ∧
      tokenAmount s v + owedTokens A s' l ≤ tokenAmount s' v + owedTokens A s l

def H2 : Prop := ∀ pid s s' as, Run P pid s s' as → H2.Body A pid s s' as

/-- **F8r, nobody's SOL is stuck: refunds always go through.** On any machine that holds a refund of an open
receipt of a SOL launch (the data `refundSol`, the accounts launch, receipt, contributor), when the launch is
refundable (not finalized, and the window closed with the soft cap missed or the deadline passed), whoever sends
it: the run succeeds and the contributor gets exactly the receipt's amount and its lamports. Hypotheses: the
launch is writable and holds the amount, its counters cover the receipt (F8a, F8b give both on every chain the
program reaches), no balance overflows, and its count of open receipts is at least 1 (the counter goes up by one
with each new receipt and down by one with each closed one; that it then counts the open receipts is an invariant
over sequences of steps, not proven here). -/
def F8r (refundSol : UInt8) : Prop :=
  ∀ pid s (l r o : AccountView) ix len pidp, Laid s pid [l, r, o] ix len pidp →
    len = 1 → s.mem ix = refundSol → l ≠ r → r ≠ o → l ≠ o → IsLaunch A pid s l → isSol A s l → ReceiptOf A pid s l r →
    keyOf s o = keyAt s r A.rOwnerAt → s.mem (l + 2) ≠ 0 → s.mem (r + 2) ≠ 0 →
    ¬ Finalized A s l →
    ((word s l A.endAt ≤ s.unixTimestamp.toNat ∧ raisedOf A s l < word s l A.softAt) ∨
      word s l A.deadlineAt ≤ s.unixTimestamp.toNat) →
    word s r A.rAmountAt ≤ lamports s l →
    lamports s o + word s r A.rAmountAt + lamports s r < 2 ^ 64 →
    paidBackOf A s l + word s r A.rAmountAt ≤ raisedOf A s l → 1 ≤ word s l A.openAt →
    ∃ s', P [l, r, o] ix len pidp s = .ok () s' ∧
      lamports s' o = lamports s o + word s r A.rAmountAt + lamports s r ∧ ¬ IsReceipt A pid s' r

/-- A token account with no delegate and no close authority (their option tags at 72 and 129 are 0). -/
def Custodial (s : SvmState) (v : AccountView) : Prop := word32 s v 72 = 0 ∧ word32 s v 129 = 0
/-- The step changed one of the first `n` bytes of the account's data. -/
def Changed (n : Nat) (s s' : SvmState) (v : AccountView) : Prop := ∃ i : Nat, i < n ∧ byte s' v i.toUInt64 ≠ byte s v i.toUInt64

/-- **C1, custody of the vaults.** The launch's vault, and a USDC launch's quote vault: the step that makes the
launch leaves each with no delegate and no close authority, held by an account of the step that did not sign it;
every later step on the launch (one that changes its record) that changes one of them (its first 165 bytes: a
token account; not an account of the program's) leaves it with no delegate and no close authority, held by the same
account as before. What is proven of the holder is that it did not sign the step that made the launch; that it is
the launch's authority, an address only the program can sign for, is the runtime's signing rule (a program signs
only for addresses derived from its own id), assumed and not stated here. Given that rule, nobody but the program can
move the vault's tokens, close it or hand it over (F11). -/
def C1.Body (pid : Key) (s s' : SvmState) (as : List AccountView) : Prop :=
  ∀ l ∈ as, ∀ v ∈ as, (keyOf s v = keyAt s' l A.vaultAt ∨ (¬ isSol A s' l ∧ keyOf s v = keyAt s' l A.quoteVaultAt)) →
    (¬ IsLaunch A pid s l → IsLaunch A pid s' l → Custodial s' v ∧ ∃ au ∈ as, tokenOwner s' v = keyOf s au ∧ ¬ Signed s au) ∧
    (IsLaunch A pid s l → IsLaunch A pid s' l → ownerOf s v ≠ pid → Changed (A.launchLen.toNat) s s' l →
      Changed 165 s s' v → Custodial s' v ∧ tokenOwner s' v = tokenOwner s v)

def C1 : Prop := ∀ pid s s' as, Run P pid s s' as → C1.Body A pid s s' as

/-- **F10, Reclaim's conditions.** In every step: an open receipt that stays open is not lowered; and a step that
takes a launch from announced to reclaimed (its supply back to the launcher) was signed by the launcher the launch
records, at a time before the window opened or when the launch was refundable. (That the launcher has no other
power is not this statement: it follows from the other slots, which hold whoever signs.) -/
def F10.Body (pid : Key) (s s' : SvmState) (as : List AccountView) : Prop :=
    (∀ l ∈ as, ∀ r ∈ as, ReceiptOf A pid s l r → ReceiptOf A pid s' l r → word s r A.rAmountAt ≤ word s' r A.rAmountAt) ∧
    (∀ l ∈ as, IsLaunch A pid s l → byte s l A.stateAt = A.announcedState → byte s' l A.stateAt = A.reclaimedState →
      (∃ k ∈ as, keyOf s k = keyAt s l A.launcherAt ∧ Signed s k) ∧
      (s.unixTimestamp.toNat < word s l A.startAt ∨
        (word s l A.endAt ≤ s.unixTimestamp.toNat ∧ raisedOf A s l < word s l A.softAt) ∨
        word s l A.deadlineAt ≤ s.unixTimestamp.toNat))

def F10 : Prop := ∀ pid s s' as, Run P pid s s' as → F10.Body A pid s s' as

/-- **F12 and T2, the team's schedule.** In every step: what the team has been paid never exceeds what has vested
(`⌊t_team · min(now − opened, len) / len⌋`, so at most `t_team`), it never moves before Finalize, and a step that
raises it pays exactly the difference from the vault to a token account of the team recipient fixed at
Announce. -/
def F12.Body (pid : Key) (s s' : SvmState) (as : List AccountView) : Prop := ∀ l ∈ as, IsLaunch A pid s l → IsLaunch A pid s' l →
    word s l A.teamClaimedAt ≠ word s' l A.teamClaimedAt →
      Finalized A s l ∧
      word s' l A.teamClaimedAt = vestedAt (word s l A.teamTokensAt) (word s l A.openedAt) (word s l A.vestAt)
        s.unixTimestamp.toNat ∧
      word s l A.teamClaimedAt ≤ word s' l A.teamClaimedAt ∧
      (∃ d ∈ as, tokenOwner s d = keyAt s l A.teamAt ∧
        tokenAmount s' d = tokenAmount s d + (word s' l A.teamClaimedAt - word s l A.teamClaimedAt)) ∧
      (∃ v ∈ as, keyOf s v = keyAt s l A.vaultAt ∧
        tokenAmount s' v + (word s' l A.teamClaimedAt - word s l A.teamClaimedAt) = tokenAmount s v)

def F12 : Prop := ∀ pid s s' as, Run P pid s s' as → F12.Body A pid s s' as

end

/-! ## What the per-step slots give over sequences -/

/-- The vesting curve never pays more than the team's tokens. -/
theorem vestedAt_le (T o n now : Nat) : vestedAt T o n now ≤ T := by
  unfold vestedAt
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm n T]; exact Nat.mul_le_mul_left _ (Nat.min_le_right _ _))

/-- The fee's two parts make the whole fee, and the fee is 5% of what is used, rounded down. -/
theorem fee_split (used : Nat) : treasuryCut used + buybackCut used = fee used ∧ 20 * fee used ≤ used ∧
    used < 20 * (fee used + 1) := by
  unfold treasuryCut buybackCut fee; omega

theorem add_div_le (a b c : Nat) : a / c + b / c ≤ (a + b) / c := by
  rcases Nat.eq_zero_or_pos c with h | h
  · subst h; simp
  · exact (Nat.le_div_iff_mul_le h).2 (by
      rw [Nat.add_mul]; exact Nat.add_le_add (Nat.div_mul_le_self a c) (Nat.div_mul_le_self b c))

/-- All contributions' tokens together are at most `t_presale`, and all their quote back at most `raised − used`,
when the contributions make up the raise: every rounding is the vault's. -/
theorem shares_le (tp raised used : Nat) (amounts : List Nat) (hsum : amounts.sum = raised) :
    (amounts.map fun n => tokensFor n tp raised).sum ≤ tp ∧
    (amounts.map fun n => backFor n raised used).sum ≤ raised - used := by
  have key : ∀ (c : Nat) (l : List Nat), (l.map fun n => n * c / raised).sum ≤ l.sum * c / raised := by
    intro c l
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons]
      calc x * c / raised + (l.map fun n => n * c / raised).sum ≤ x * c / raised + l.sum * c / raised :=
            Nat.add_le_add_left ih _
        _ ≤ (x * c + l.sum * c) / raised := add_div_le _ _ _
        _ = (x + l.sum) * c / raised := by rw [Nat.add_mul]
  rcases Nat.eq_zero_or_pos raised with h0 | hpos
  · have hz : ∀ l : List Nat, (l.map fun _ => 0).sum = 0 := by intro l; induction l <;> simp_all
    subst h0; simp only [tokensFor, backFor, Nat.div_zero, hz]; omega
  constructor
  · calc (amounts.map fun n => tokensFor n tp raised).sum ≤ amounts.sum * tp / raised := key tp amounts
      _ = tp := by rw [hsum, Nat.mul_div_cancel_left _ hpos]
  · calc (amounts.map fun n => backFor n raised used).sum ≤ amounts.sum * (raised - used) / raised :=
          key (raised - used) amounts
      _ = raised - used := by rw [hsum, Nat.mul_div_cancel_left _ hpos]

end FairPresale
