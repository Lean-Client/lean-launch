import LeanLaunch.Proofs.Dispatch

/-!
# What a call keeps

The program's calls are blocks that write their buffers on the stack and then call another program. Under Agave's
rule (`FairPresale.OwnedKept`) such a block keeps every account the program owns: its owner, its length, its data,
and its lamports do not go down; an account it makes the program's has all its data zero (`KeptOwned`). Nothing is
said of other accounts: what the program needs of them it measures (LeanLaunch/Program.lean, "Movements,
measured").

`Keeps pid as B m`: the block `m`, run on a machine whose accounts `as` lie in the input region (`Placed`, owned ones
with at most 10 MiB of data, `OwnedLens`) and whose stack has `B` bytes of room above `0x100000000` (`StackOk`), keeps the owned accounts, the call handler and the
clock, and lowers the stack pointer by at most `B`.
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale

namespace LeanLaunch.Proofs

/-- The run's accounts lie in the input region, 16 MiB clear of the end of memory. -/
def Placed (as : List AccountView) : Prop := ∀ a ∈ as, 0x400000000 ≤ a.toNat ∧ a.toNat + 2 ^ 24 < 2 ^ 64

/-- The stack has room for `B` bytes above `0x100000000`, and lies below the input region. -/
def StackOk (B : Nat) (s : SvmState) : Prop := 0x100000000 + B ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ 0x200001000

/-- From `s` to `s'`, every account of `as` the program owns keeps its owner, its length (at most 10 MiB) and its
data, and its lamports do not go down; an account that becomes the program's has all its data zero. -/
def KeptOwned (pid : Key) (as : List AccountView) (s s' : SvmState) : Prop :=
  ∀ a ∈ as,
    (ownerOf s a = pid → ownerOf s' a = pid ∧ s'.readU64 (a + 80) = s.readU64 (a + 80) ∧
      (∀ i : UInt64, i < s.readU64 (a + 80) → s'.mem (a + 88 + i) = s.mem (a + 88 + i)) ∧
      lamports s a ≤ lamports s' a) ∧
    (ownerOf s a ≠ pid → ownerOf s' a = pid → ∀ i : UInt64, i < s'.readU64 (a + 80) → s'.mem (a + 88 + i) = 0)

/-- Every account of `as` the program owns has at most 10 MiB of data (the runtime's limit). -/
def OwnedLens (pid : Key) (as : List AccountView) (s : SvmState) : Prop :=
  ∀ a ∈ as, ownerOf s a = pid → (s.readU64 (a + 80)).toNat ≤ 10485760

/-- A block that writes only the stack and makes calls. -/
def Keeps (pid : Key) (as : List AccountView) (B : Nat) {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a s', Placed as → OwnedLens pid as s → OwnedKept s.cpiHandler pid as → StackOk B s → m s = .ok a s' →
    KeptOwned pid as s s' ∧ s'.cpiHandler = s.cpiHandler ∧ s'.unixTimestamp = s.unixTimestamp ∧
    s'.stackSp ≤ s.stackSp ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + B

theorem Laid.placed {s : SvmState} {pid : Key} {as : List AccountView} {ix len pidp : UInt64}
    (h : Laid s pid as ix len pidp) : Placed as := by
  sorry

theorem Laid.ownedLens {s : SvmState} {pid : Key} {as : List AccountView} {ix len pidp : UInt64}
    (h : Laid s pid as ix len pidp) : OwnedLens pid as s := by
  sorry

theorem KeptOwned.ownedLens {pid : Key} {as : List AccountView} {s s' : SvmState} (h : KeptOwned pid as s s')
    (hl : OwnedLens pid as s) : OwnedLens pid as s' := by
  sorry

theorem KeptOwned.refl (pid : Key) (as : List AccountView) (s : SvmState) : KeptOwned pid as s s := by
  sorry

theorem KeptOwned.trans {pid : Key} {as : List AccountView} {s1 s2 s3 : SvmState} (h1 : KeptOwned pid as s1 s2)
    (h2 : KeptOwned pid as s2 s3) : KeptOwned pid as s1 s3 := by
  sorry

theorem Keeps.bind {pid : Key} {as : List AccountView} {B C : Nat} {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : Keeps pid as B m) (hf : ∀ a, Keeps pid as C (f a)) : Keeps pid as (B + C) (m >>= f) := by
  sorry

/-! ## The program's calls -/

theorem keeps_tokenTransferChecked (pid : Key) (as : List AccountView) (tp src mint dst auth : AccountView)
    (amt : UInt64) (dec : UInt8) : Keeps pid as 376 (tokenTransferChecked tp src mint dst auth amt dec) := by
  sorry

theorem keeps_tokenTransferCheckedSigned (pid : Key) (as : List AccountView) (tp src mint dst auth : AccountView)
    (amt : UInt64) (dec : UInt8) (tag : UInt32) (key : Ptr) (bump : UInt8) :
    Keeps pid as 448 (tokenTransferCheckedSigned tp src mint dst auth amt dec tag key bump) := by
  sorry

theorem keeps_systemTransfer (pid : Key) (as : List AccountView) (sys src dst : AccountView) (amt : UInt64) :
    Keeps pid as 200 (systemTransfer sys src dst amt) := by
  sorry

theorem keeps_syncNative (pid : Key) (as : List AccountView) (tp acct : AccountView) :
    Keeps pid as 120 (syncNative tp acct) := by
  sorry

theorem keeps_burnSigned (pid : Key) (as : List AccountView) (tp acct mint auth : AccountView) (amt : UInt64)
    (key : Ptr) (bump : UInt8) : Keeps pid as 344 (burnSigned tp acct mint auth amt key bump) := by
  sorry

theorem keeps_closeSigned (pid : Key) (as : List AccountView) (tp acct dest auth : AccountView) (key : Ptr)
    (bump : UInt8) : Keeps pid as 344 (closeSigned tp acct dest auth key bump) := by
  sorry

theorem keeps_transferSigned (pid : Key) (as : List AccountView) (sys auth dest launch : AccountView) (amt : UInt64)
    (bump : UInt8) : Keeps pid as 344 (transferSigned sys auth dest launch amt bump) := by
  sorry

theorem keeps_ammDeposit (pid : Key) (as : List AccountView) (a : FinAccs) (v : AmmAccs) (qFirst : Bool)
    (o : Offer) : Keeps pid as 1160 (ammDeposit a v qFirst o) := by
  sorry

theorem keeps_cpmmInit (pid : Key) (as : List AccountView) (a : FinAccs) (v : CpmmAccs) (qFirst : Bool)
    (o : Offer) : Keeps pid as 1600 (cpmmInit a v qFirst o) := by
  sorry

theorem keeps_dammInit (pid : Key) (as : List AccountView) (a : FinAccs) (v : DammAccs) (qFirst : Bool)
    (ix : Ptr) : Keeps pid as 1600 (dammInit a v qFirst ix) := by
  sorry

theorem keeps_dammLock (pid : Key) (as : List AccountView) (a : FinAccs) (v : DammAccs) (ix : Ptr) :
    Keeps pid as 600 (dammLock a v ix) := by
  sorry

/-- The clock's unix time: read into a 40-byte stack buffer. -/
theorem clockNow_ok {s s' : SvmState} {t : UInt64} (hs : StackOk 40 s) (h : clockNow s = .ok t s') :
    t = s.unixTimestamp ∧ (∀ x : UInt64, 0x200001000 ≤ x.toNat → s'.mem x = s.mem x) ∧
    s'.cpiHandler = s.cpiHandler ∧ s'.unixTimestamp = s.unixTimestamp ∧ s'.stackSp ≤ s.stackSp ∧
    s.stackSp.toNat ≤ s'.stackSp.toNat + 40 := by
  sorry

end LeanLaunch.Proofs
