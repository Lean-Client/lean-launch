import LeanLaunch.Proofs.Dispatch

/-!
# What a call keeps

The program's calls are blocks that write their buffers on the stack and then call another program. Under Agave's
rule (`FairPresale.OwnedKept`) such a block keeps every account the program owns: its owner, its length, its data,
and its lamports do not go down; an account it makes the program's has its data zero (`KeptOwned`; data bytes are
spoken of up to 10 MiB, the runtime's limit, which the model does not impose on an account a call hands over); and
no entry's first 40 bytes (flags and key) change. Nothing is
said of other accounts: what the program needs of them it measures (LeanLaunch/Program.lean, "Movements,
measured").

`Keeps pid as B m`: the block `m`, run on a machine whose accounts `as` lie in the input region (`Placed`) and whose
stack has `B` bytes of room above `0x100000000` (`StackOk`), keeps the owned accounts, the call handler and the
clock, and lowers the stack pointer by at most `B`.
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale

namespace LeanLaunch.Proofs

/-- The run's accounts lie in the input region, 16 MiB clear of the end of memory. -/
def Placed (as : List AccountView) : Prop := ∀ a ∈ as, 0x400000000 ≤ a.toNat ∧ a.toNat + 2 ^ 24 < 2 ^ 64

/-- The stack has room for `B` bytes above `0x100000000`, and lies below the input region. -/
def StackOk (B : Nat) (s : SvmState) : Prop := 0x100000000 + B ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ 0x200001000

/-- From `s` to `s'`, every account of `as` the program owns keeps its owner, its length and its data (its first
10 MiB), and its lamports do not go down; an account that becomes the program's has its data zero (its first
10 MiB); no entry's header (duplicate marker, signer, writable and executable flags, key: its first 40 bytes)
changes. -/
def KeptOwned (pid : Key) (as : List AccountView) (s s' : SvmState) : Prop :=
  ∀ a ∈ as,
    (ownerOf s a = pid → ownerOf s' a = pid ∧ s'.readU64 (a + 80) = s.readU64 (a + 80) ∧
      (∀ i : UInt64, i < s.readU64 (a + 80) → i.toNat ≤ 10485760 → s'.mem (a + 88 + i) = s.mem (a + 88 + i)) ∧
      lamports s a ≤ lamports s' a) ∧
    (ownerOf s a ≠ pid → ownerOf s' a = pid →
      ∀ i : UInt64, i < s'.readU64 (a + 80) → i.toNat ≤ 10485760 → s'.mem (a + 88 + i) = 0) ∧
    (∀ i : UInt64, i < 40 → s'.mem (a + i) = s.mem (a + i))

/-- Every account of `as` the program owns has at most 10 MiB of data (the runtime's limit). -/
def OwnedLens (pid : Key) (as : List AccountView) (s : SvmState) : Prop :=
  ∀ a ∈ as, ownerOf s a = pid → (s.readU64 (a + 80)).toNat ≤ 10485760

/-- A block that writes only the stack and makes calls. -/
def Keeps (pid : Key) (as : List AccountView) (B : Nat) {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a s', Placed as → OwnedKept s.cpiHandler pid as → StackOk B s → m s = .ok a s' →
    KeptOwned pid as s s' ∧ s'.cpiHandler = s.cpiHandler ∧ s'.unixTimestamp = s.unixTimestamp ∧
    s'.stackSp ≤ s.stackSp ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + B

theorem Laid.placed {s : SvmState} {pid : Key} {as : List AccountView} {ix len pidp : UInt64}
    (h : Laid s pid as ix len pidp) : Placed as := fun a ha => by
  have := h.region a ha; have := h.data; unfold dataLen at *; omega

theorem Laid.ownedLens {s : SvmState} {pid : Key} {as : List AccountView} {ix len pidp : UInt64}
    (h : Laid s pid as ix len pidp) : OwnedLens pid as s := fun a ha _ => (h.region a ha).2.1

theorem KeptOwned.refl (pid : Key) (as : List AccountView) (s : SvmState) : KeptOwned pid as s s := fun _ _ =>
  ⟨fun h => ⟨h, rfl, fun _ _ _ => rfl, Nat.le_refl _⟩, fun h h' => absurd h' h, fun _ _ => rfl⟩

theorem KeptOwned.trans {pid : Key} {as : List AccountView} {s1 s2 s3 : SvmState} (h1 : KeptOwned pid as s1 s2)
    (h2 : KeptOwned pid as s2 s3) : KeptOwned pid as s1 s3 := by
  intro a ha
  obtain ⟨o1, n1, e1⟩ := h1 a ha
  obtain ⟨o2, n2, e2⟩ := h2 a ha
  refine ⟨fun ho => ?_, fun hn ho3 => ?_, fun i hi => (e2 i hi).trans (e1 i hi)⟩
  · obtain ⟨p1, l1, d1, m1⟩ := o1 ho
    obtain ⟨p2, l2, d2, m2⟩ := o2 p1
    exact ⟨p2, l2.trans l1, fun i hi hb => (d2 i (by rwa [l1]) hb).trans (d1 i hi hb), Nat.le_trans m1 m2⟩
  · by_cases ho2 : ownerOf s2 a = pid
    · obtain ⟨_, l2, d2, _⟩ := o2 ho2
      intro i hi hb
      rw [l2] at hi
      rw [d2 i hi hb]; exact n1 hn ho2 i hi hb
    · exact n2 ho2 ho3

theorem Keeps.bind {pid : Key} {as : List AccountView} {B C : Nat} {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : Keeps pid as B m) (hf : ∀ a, Keeps pid as C (f a)) : Keeps pid as (B + C) (m >>= f) := by
  intro s b s' hp hk hs h
  obtain ⟨a, s1, h1, h2⟩ := bind_ok h
  obtain ⟨k1, c1, t1, l1, b1⟩ := hm s a s1 hp hk ⟨by have := hs.1; omega, hs.2⟩ h1
  have l1' := UInt64.le_iff_toNat_le.mp l1
  obtain ⟨k2, c2, t2, l2, b2⟩ := hf a s1 b s' hp (c1 ▸ hk) ⟨by have := hs.1; omega, by have := hs.2; omega⟩ h2
  have l2' := UInt64.le_iff_toNat_le.mp l2
  exact ⟨k1.trans k2, c2.trans c1, t2.trans t1, UInt64.le_iff_toNat_le.mpr (by omega), by omega⟩

theorem Keeps.mono {pid : Key} {as : List AccountView} {B C : Nat} {α : Type} {m : SolanaM α} (hBC : B ≤ C)
    (hm : Keeps pid as B m) : Keeps pid as C m := fun s a s' hp hk hs h => by
  obtain ⟨k, c, t, l, b⟩ := hm s a s' hp hk ⟨by have := hs.1; omega, hs.2⟩ h
  exact ⟨k, c, t, l, by omega⟩

/-- A step that takes no stack, then a block. -/
theorem Keeps.bind0 {pid : Key} {as : List AccountView} {C : Nat} {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : Keeps pid as 0 m) (hf : ∀ a, Keeps pid as C (f a)) : Keeps pid as C (m >>= f) := by
  simpa using hm.bind hf

/-! ## Primitives

Below `0x400000000` lie the stack and nothing of the run's accounts: a block that changes memory only there
(`High`) keeps them all. -/

/-- No byte at or above `L` changes. -/
def Above (L : Nat) (s s' : SvmState) : Prop := ∀ x : UInt64, L ≤ x.toNat → s'.mem x = s.mem x

/-- No byte of the input region changes. -/
abbrev High : SvmState → SvmState → Prop := Above 0x400000000

theorem Above.trans {L : Nat} {s1 s2 s3 : SvmState} (h1 : Above L s1 s2) (h2 : Above L s2 s3) : Above L s1 s3 :=
  fun x hx => (h2 x hx).trans (h1 x hx)

private theorem above {a k : UInt64} (ha : 0x400000000 ≤ a.toNat ∧ a.toNat + 2 ^ 24 < 2 ^ 64)
    (hk : k.toNat < 2 ^ 24) : 0x400000000 ≤ (a + k).toNat := by
  rw [UInt64.toNat_add]; omega

theorem KeptOwned.of_high {pid : Key} {as : List AccountView} {s s' : SvmState} (hp : Placed as) (h : High s s') :
    KeptOwned pid as s s' := by
  intro a ha
  have hpa := hp a ha
  have ab : ∀ k : UInt64, k.toNat < 2 ^ 24 → s'.mem (a + k) = s.mem (a + k) := fun k hk => h _ (above hpa hk)
  have word : ∀ o : UInt64, o.toNat < 2 ^ 23 → s'.readU64 (a + o) = s.readU64 (a + o) := fun o ho =>
    readU64_congr fun k hk => by
      rw [UInt64.add_assoc]; exact ab _ (by have := UInt64.lt_iff_toNat_lt.mp hk; rw [UInt64.toNat_add]; simp at this; omega)
  have own : ownerOf s' a = ownerOf s a := bytesAt_congr fun i hi => by
    rw [UInt64.add_assoc]; exact ab _ (by rw [UInt64.toNat_add]; simp; omega)
  have len := word 80 (by decide)
  refine ⟨fun ho => ⟨own ▸ ho, len, fun i _ hb => ?_, Nat.le_of_eq (congrArg UInt64.toNat (word 72 (by decide))).symm⟩,
    fun hn ho => absurd (own ▸ ho) hn, fun i hi => ab i (by have := UInt64.lt_iff_toNat_lt.mp hi; simp at this; omega)⟩
  rw [UInt64.add_assoc]; exact ab _ (by rw [UInt64.toNat_add]; simp; omega)

/-- A block that changes memory only below the accounts and the stack pointer not at all. -/
theorem Keeps.of_high {pid : Key} {as : List AccountView} {α : Type} {m : SolanaM α}
    (h : ∀ s a s', m s = .ok a s' → High s s' ∧ s'.cpiHandler = s.cpiHandler ∧ s'.unixTimestamp = s.unixTimestamp ∧
      s'.stackSp = s.stackSp) : Keeps pid as 0 m := fun s a s' hp _ _ hm => by
  obtain ⟨hh, c, t, sp⟩ := h s a s' hm
  exact ⟨KeptOwned.of_high hp hh, c, t, by rw [sp]; exact UInt64.le_refl _, by rw [sp]; omega⟩

theorem above_w8 {L : Nat} {s : SvmState} {p : UInt64} (v : UInt8) (hp : p.toNat < L) : Above L s (s.writeU8 p v) :=
  fun x hx => mem_writeU8_ne s p x v (fun e => by subst e; omega)

theorem above_w16 {L : Nat} {s : SvmState} {p : UInt64} (v : UInt16) (hp : p.toNat + 2 ≤ L) :
    Above L s (s.writeU16 p v) :=
  (above_w8 _ (by omega)).trans (above_w8 _ (by rw [UInt64.toNat_add]; simp; omega))

theorem above_w32 {L : Nat} {s : SvmState} {p : UInt64} (v : UInt32) (hp : p.toNat + 4 ≤ L) :
    Above L s (s.writeU32 p v) :=
  (above_w16 _ (by omega)).trans (above_w16 _ (by rw [UInt64.toNat_add]; simp; omega))

theorem above_w64 {L : Nat} {s : SvmState} {p : UInt64} (v : UInt64) (hp : p.toNat + 8 ≤ L) :
    Above L s (s.writeU64 p v) :=
  (above_w32 _ (by omega)).trans (above_w32 _ (by rw [UInt64.toNat_add]; simp; omega))

theorem keeps_store8 {pid : Key} {as : List AccountView} {p o : UInt64} {v : UInt8}
    (h : (p + o).toNat + 1 ≤ 0x400000000) : Keeps pid as 0 (storeU8 p o v) :=
  Keeps.of_high fun s _ _ e => by cases e; exact ⟨above_w8 _ h, rfl, rfl, rfl⟩
theorem keeps_store16 {pid : Key} {as : List AccountView} {p o : UInt64} {v : UInt16}
    (h : (p + o).toNat + 2 ≤ 0x400000000) : Keeps pid as 0 (storeU16 p o v) :=
  Keeps.of_high fun s _ _ e => by cases e; exact ⟨above_w16 _ h, rfl, rfl, rfl⟩
theorem keeps_store32 {pid : Key} {as : List AccountView} {p o : UInt64} {v : UInt32}
    (h : (p + o).toNat + 4 ≤ 0x400000000) : Keeps pid as 0 (storeU32 p o v) :=
  Keeps.of_high fun s _ _ e => by cases e; exact ⟨above_w32 _ h, rfl, rfl, rfl⟩
theorem keeps_store64 {pid : Key} {as : List AccountView} {p o : UInt64} {v : UInt64}
    (h : (p + o).toNat + 8 ≤ 0x400000000) : Keeps pid as 0 (storeU64 p o v) :=
  Keeps.of_high fun s _ _ e => by cases e; exact ⟨above_w64 _ h, rfl, rfl, rfl⟩

/-- A step that changes nothing when it succeeds (a load, a check). -/
theorem keeps_readOnly {pid : Key} {as : List AccountView} {α : Type} {m : SolanaM α} (h : ReadOnly m) :
    Keeps pid as 0 m :=
  Keeps.of_high fun s a s' e => by cases h s a s' e; exact ⟨fun _ _ => rfl, rfl, rfl, rfl⟩

theorem keeps_pure {pid : Key} {as : List AccountView} {α : Type} (a : α) : Keeps pid as 0 (pure a : SolanaM α) :=
  keeps_readOnly fun _ _ _ e => (pure_ok e).2
theorem keeps_require {pid : Key} {as : List AccountView} (c : Bool) (e : UInt64) :
    Keeps pid as 0 (SolanaM.require c e) := keeps_readOnly (readOnly_require c e)
theorem keeps_load8 {pid : Key} {as : List AccountView} (p o : UInt64) : Keeps pid as 0 (loadU8 p o) :=
  keeps_readOnly fun _ _ _ e => by cases e; rfl
theorem keeps_load16 {pid : Key} {as : List AccountView} (p o : UInt64) : Keeps pid as 0 (loadU16 p o) :=
  keeps_readOnly fun _ _ _ e => by cases e; rfl
theorem keeps_load32 {pid : Key} {as : List AccountView} (p o : UInt64) : Keeps pid as 0 (loadU32 p o) :=
  keeps_readOnly fun _ _ _ e => by cases e; rfl
theorem keeps_load64 {pid : Key} {as : List AccountView} (p o : UInt64) : Keeps pid as 0 (loadU64 p o) :=
  keeps_readOnly fun _ _ _ e => by cases e; rfl
theorem keeps_rawLoad8 {pid : Key} {as : List AccountView} (p : UInt64) : Keeps pid as 0 (rawLoadU8 p) :=
  keeps_readOnly fun _ _ _ e => by cases e; rfl
theorem keeps_rawLoad64 {pid : Key} {as : List AccountView} (p : UInt64) : Keeps pid as 0 (rawLoadU64 p) :=
  keeps_readOnly fun _ _ _ e => by cases e; rfl

theorem keeps_dataLen {pid : Key} {as : List AccountView} (a : AccountView) : Keeps pid as 0 (AccountView.dataLen a) :=
  keeps_readOnly fun _ _ _ e => by cases e; rfl
theorem keeps_lamports {pid : Key} {as : List AccountView} (a : AccountView) :
    Keeps pid as 0 (AccountView.lamports a) :=
  keeps_readOnly fun _ _ _ e => by cases e; rfl
theorem keeps_readDataU8 {pid : Key} {as : List AccountView} (a o : UInt64) :
    Keeps pid as 0 (AccountView.readDataU8 a o) :=
  keeps_readOnly fun _ _ _ e => by cases e; rfl
theorem keeps_readDataU32 {pid : Key} {as : List AccountView} (a o : UInt64) :
    Keeps pid as 0 (AccountView.readDataU32 a o) :=
  keeps_readOnly fun _ _ _ e => by cases e; rfl
theorem keeps_readDataU64 {pid : Key} {as : List AccountView} (a o : UInt64) :
    Keeps pid as 0 (AccountView.readDataU64 a o) :=
  keeps_readOnly fun _ _ _ e => by cases e; rfl

/-- `stackAlloc n` (`n` a multiple of 8, at most the budget) gives the rest of the block a buffer of `n` bytes ending
at most at `0x200001000`, and the budget less `n`. -/
theorem keeps_alloc {pid : Key} {as : List AccountView} {B : Nat} {β : Type} {n : UInt64} {f : Ptr → SolanaM β}
    (ha : (n + 7) &&& 0xFFFFFFFFFFFFFFF8 = n) (hB : n.toNat ≤ B)
    (hf : ∀ buf : Ptr, buf.toNat + n.toNat ≤ 0x200001000 → Keeps pid as (B - n.toNat) (f buf)) :
    Keeps pid as B (stackAlloc n >>= f) := by
  intro s b s' hp hk hs h
  obtain ⟨buf, s1, h1, h2⟩ := bind_ok h
  simp only [stackAlloc, rawStackAlloc, ha] at h1
  injection h1 with e1 e2; subst e1 e2
  have hs1 := hs.1; have hs2 := hs.2
  have e : (s.stackSp - n).toNat = s.stackSp.toNat - n.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  obtain ⟨k, c, t, l, b⟩ := hf (s.stackSp - n) (by rw [e]; omega) { s with stackSp := s.stackSp - n } b s' hp hk
    (show 0x100000000 + (B - n.toNat) ≤ (s.stackSp - n).toNat ∧ (s.stackSp - n).toNat ≤ 0x200001000 by
      rw [e]; omega) h2
  have l' := UInt64.le_iff_toNat_le.mp l
  simp only [e] at l' b
  exact ⟨k, c, t, UInt64.le_iff_toNat_le.mpr (by omega), by omega⟩

/-- A call followed by the check that it succeeded keeps the owned accounts (Agave's rule, `OwnedKept`). -/
theorem keeps_call {pid : Key} {as : List AccountView} (ix infos n seeds ns : UInt64) :
    Keeps pid as 0 (sysInvokeSignedC ix infos n seeds ns >>= fun rc => SolanaM.require (rc == 0) rc) := by
  intro s b s' hp hk hs h
  obtain ⟨rc, s1, h1, h2⟩ := bind_ok h
  obtain ⟨hr, rfl⟩ := require_ok h2
  have hr : rc = 0 := by simpa using hr
  subst hr
  unfold sysInvokeSignedC at h1
  split at h1
  · injection h1 with e; exact absurd e (by decide)
  · dsimp only at h1
    split at h1
    · rename_i hne; injection h1 with e; rw [e] at hne; simp at hne
    · rename_i hz; injection h1 with _ e; subst e
      have h0 : (s.cpiHandler s.mem (decodeCpiInvocation s.mem ix infos n seeds ns)).1 = 0 := by simpa using hz
      refine ⟨fun a ha => ?_, rfl, rfl, UInt64.le_refl _, Nat.le_add_right _ _⟩
      obtain ⟨o, nw, hd⟩ := hk s.mem _ h0 a ha
      exact ⟨fun ho => let ⟨p, l, d, m⟩ := o ho; ⟨p, l, fun i hi _ => d i hi, m⟩, fun h1 h2 i hi _ => nw h1 h2 i hi, hd⟩

/-! ## Blocks of calls -/

/-- The address arithmetic of stack buffers, by `omega` on the numbers the words stand for. -/
private theorem widen8 (x : UInt8) : x.toUInt64.toNat = x.toNat % 256 := by
  rw [UInt8.toNat_toUInt64, Nat.mod_eq_of_lt x.toNat_lt]

macro "addr" : tactic => `(tactic| ((try simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceMul,
  UInt64.reduceAdd, UInt64.reduceToNat, widen8, Nat.reducePow, ABI.accDataOffset] at *) <;> omega))

theorem keeps_rawStore64 {pid : Key} {as : List AccountView} {p v : UInt64}
    (h : p.toNat + 8 ≤ 0x400000000) : Keeps pid as 0 (rawStoreU64 p v) :=
  Keeps.of_high fun s _ _ e => by cases e; exact ⟨above_w64 _ h, rfl, rfl, rfl⟩

theorem writeBytes_fields (s : SvmState) (a : UInt64) (bs : List UInt8) :
    (s.writeBytes a bs).cpiHandler = s.cpiHandler ∧ (s.writeBytes a bs).unixTimestamp = s.unixTimestamp ∧
    (s.writeBytes a bs).stackSp = s.stackSp := by
  induction bs generalizing s a with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons b bs ih => exact ih (s.writeU8 a b) (a + 1)

/-- `sol_sha256` writes its 32 bytes at `r` only. -/
theorem keeps_sha256 {pid : Key} {as : List AccountView} {v n r : UInt64} (h : r.toNat + 32 ≤ 0x400000000) :
    Keeps pid as 0 (sysSha256 v n r) :=
  Keeps.of_high fun s _ _ e => by
    unfold sysSha256 at e
    split at e
    · cases e; exact ⟨fun _ _ => rfl, rfl, rfl, rfl⟩
    · cases e
      exact ⟨fun x hx => SvmState.writeBytes_mem_outside _ _ _ _ (by rw [Sha256.hash_length]; omega)
        (Or.inr (by rw [Sha256.hash_length]; omega)), writeBytes_fields _ _ _⟩

theorem keeps_pubkeyEq {pid : Key} {as : List AccountView} (p q : Ptr) : Keeps pid as 0 (pubkeyEq p q) :=
  keeps_readOnly fun _ _ _ e => by rw [pubkeyEq_eq] at e; cases e; rfl

theorem keeps_keyIs {pid : Key} {as : List AccountView} (p : Ptr) (w : Keys.W) : Keeps pid as 0 (keyIs p w) :=
  keeps_readOnly fun _ _ _ e => by
    simp only [keyIs, keyIs4, bind_apply, loadU64, rawLoadU64_apply, pure_apply] at e; cases e; rfl

theorem keeps_ite {pid : Key} {as : List AccountView} {B : Nat} {α : Type} {c : Prop} [Decidable c]
    {m n : SolanaM α} (hm : Keeps pid as B m) (hn : Keeps pid as B n) : Keeps pid as B (if c then m else n) := by
  split <;> assumption

/-- A block of budget `B` inside a block of budget `D`. -/
theorem Keeps.bind_le {pid : Key} {as : List AccountView} {B D : Nat} {α β : Type} {m : SolanaM α}
    {f : α → SolanaM β} (hm : Keeps pid as B m) (hf : ∀ a, Keeps pid as (D - B) (f a)) (h : B ≤ D) :
    Keeps pid as D (m >>= f) :=
  Keeps.mono (by omega) (hm.bind hf)

/-- One step of a block that takes no stack: extended below (and by any file) with `macro_rules`. -/
syntax "keeps_leaf" : tactic
macro_rules | `(tactic| keeps_leaf) => `(tactic| first
  | exact keeps_call _ _ _ _ _ | exact keeps_pure _ | exact keeps_require _ _
  | exact keeps_load8 _ _ | exact keeps_load16 _ _ | exact keeps_load32 _ _ | exact keeps_load64 _ _
  | exact keeps_rawLoad8 _ | exact keeps_rawLoad64 _
  | exact keeps_readOnly (requireKey_readOnly _ _ _) | exact keeps_readOnly (requireOwner_readOnly _ _ _)
  | exact keeps_readOnly (requireSigner_readOnly _ _) | exact keeps_readOnly (requireWritable_readOnly _ _)
  | exact keeps_dataLen _ | exact keeps_lamports _ | exact keeps_readDataU8 _ _ | exact keeps_readDataU32 _ _
  | exact keeps_readDataU64 _ _
  | exact keeps_pubkeyEq _ _ | exact keeps_keyIs _ _
  | exact keeps_store8 (by addr) | exact keeps_store16 (by addr) | exact keeps_store32 (by addr)
  | exact keeps_store64 (by addr) | exact keeps_rawStore64 (by addr) | exact keeps_sha256 (by addr))

/-- A step that is a block with its own budget (`Keeps.bind_le` with that block's lemma, or `Keeps.mono` at the
end): extended below (and by any file) with `macro_rules`. Name the block (`(m := hashIs _ _ _)`): unifying a
block's lemma with an unrelated step is slow. -/
syntax "keeps_block" : tactic
macro_rules | `(tactic| keeps_block) => `(tactic| fail)

/-- Prove `Keeps pid as B m` of a block `m` of stack buffers, stores, loads and calls (each `stackAlloc` takes its
size from the budget). -/
macro "keeps" : tactic => `(tactic| repeat any_goals (first
  | (with_reducible refine Keeps.mono (Nat.zero_le _) ?_; with_reducible keeps_leaf)
  | with_reducible keeps_block
  | with_reducible refine keeps_alloc (by decide) (by decide) fun _ _ => ?_
  | with_reducible refine keeps_ite ?_ ?_
  | with_reducible refine Keeps.bind0 ?_ fun _ => ?_))

theorem keeps_writeMeta {pid : Key} {as : List AccountView} {p : Ptr} (acc : AccountView) (w sg : UInt8)
    (h : p.toNat + 16 ≤ 0x400000000) : Keeps pid as 0 (writeMeta p acc w sg) := by
  unfold writeMeta; keeps

theorem keeps_writeAccountInfo {pid : Key} {as : List AccountView} {p : Ptr} (acc : AccountView)
    (h : p.toNat + 56 ≤ 0x400000000) : Keeps pid as 0 (writeAccountInfo p acc) := by
  unfold writeAccountInfo AccountView.dataLen; keeps

theorem keeps_writeInstruction {pid : Key} {as : List AccountView} {p : Ptr} (prog metas n data len : UInt64)
    (h : p.toNat + 40 ≤ 0x400000000) : Keeps pid as 0 (writeInstruction p prog metas n data len) := by
  unfold writeInstruction; keeps

theorem keeps_put {pid : Key} {as : List AccountView} {metas infos : Ptr} (i : UInt64) (acc : AccountView)
    (w sg : UInt8) (h1 : (metas + 16 * i).toNat + 16 ≤ 0x400000000) (h2 : (infos + 56 * i).toNat + 56 ≤ 0x400000000) :
    Keeps pid as 0 (put metas infos i acc w sg) :=
  Keeps.bind0 (keeps_writeMeta acc w sg h1) fun _ => keeps_writeAccountInfo acc h2

theorem keeps_copy16 {pid : Key} {as : List AccountView} {dst : Ptr} (src : Ptr) (h : dst.toNat + 16 ≤ 0x400000000) :
    Keeps pid as 0 (copy16 dst src) := by
  unfold copy16; keeps

macro_rules | `(tactic| keeps_leaf) => `(tactic| first
  | exact keeps_put _ _ _ _ (by addr) (by addr) | exact keeps_writeMeta _ _ _ (by addr)
  | exact keeps_writeAccountInfo _ (by addr) | exact keeps_writeInstruction _ _ _ _ _ (by addr)
  | exact keeps_copy16 _ (by addr))

theorem keeps_invokeAuth {pid : Key} {as : List AccountView} {buf sbuf : Ptr} (prog : AccountView)
    (metas infos n data len : UInt64) (key : Ptr) (bump : UInt8) (h1 : buf.toNat + 40 ≤ 0x400000000)
    (h2 : sbuf.toNat + 72 ≤ 0x400000000) : Keeps pid as 0 (invokeAuth buf prog metas infos n data len sbuf key bump) := by
  unfold invokeAuth authSeeds; keeps

theorem keeps_copyKey {pid : Key} {as : List AccountView} {dst : Ptr} (src : Ptr) (h : dst.toNat + 32 ≤ 0x400000000) :
    Keeps pid as 0 (copyKey dst src) := by
  unfold copyKey; keeps

macro_rules | `(tactic| keeps_leaf) => `(tactic| first
  | exact keeps_copyKey _ (by addr) | exact keeps_invokeAuth _ _ _ _ _ _ _ _ (by addr) (by addr))

/-- lean-svm's `TransferChecked` executor (the kit's copy). -/
theorem keeps_cpiExecTC {pid : Key} {as : List AccountView} (tp : AccountView) (accs amt : UInt64) (dec : UInt8)
    (sig : Ptr) : Keeps pid as 344 (cpiExecTC tp accs amt dec sig) := by
  unfold cpiExecTC; keeps

/-- Is the SHA-256 of the bytes at `p` the key at `want`? -/
theorem keeps_hashIs {pid : Key} {as : List AccountView} (p len want : Ptr) : Keeps pid as 48 (hashIs p len want) := by
  unfold hashIs; keeps

macro_rules | `(tactic| keeps_block) => `(tactic| first
  | refine Keeps.bind_le (m := hashIs _ _ _) (keeps_hashIs _ _ _) (fun _ => ?_) (by decide)
  | exact Keeps.mono (m := hashIs _ _ _) (by decide) (keeps_hashIs _ _ _))

/-! ## The program's calls -/

theorem keeps_setMintAuthoritySigned (pid : Key) (as : List AccountView) (tp mint auth : AccountView)
    (newKey key : Ptr) (bump : UInt8) : Keeps pid as 344 (setMintAuthoritySigned tp mint auth newKey key bump) := by
  unfold setMintAuthoritySigned; keeps

theorem keeps_ataCreateSigned (pid : Key) (as : List AccountView) (ataProg auth ata owner mint sysProg tp : AccountView)
    (key : Ptr) (bump : UInt8) : Keeps pid as 600 (ataCreateSigned ataProg auth ata owner mint sysProg tp key bump) := by
  unfold ataCreateSigned; keeps

theorem keeps_checkFrozen (pid : Key) (as : List AccountView) (prog pdata : AccountView) (hash : Ptr) :
    Keeps pid as 48 (checkFrozen prog pdata hash) := by
  unfold checkFrozen; keeps

theorem keeps_tokenTransferChecked (pid : Key) (as : List AccountView) (tp src mint dst auth : AccountView)
    (amt : UInt64) (dec : UInt8) : Keeps pid as 376 (tokenTransferChecked tp src mint dst auth amt dec) := by
  rw [tokenTransferChecked_eq]; keeps
  exact keeps_cpiExecTC _ _ _ _ _

theorem keeps_tokenTransferCheckedSigned (pid : Key) (as : List AccountView) (tp src mint dst auth : AccountView)
    (amt : UInt64) (dec : UInt8) (tag : UInt32) (key : Ptr) (bump : UInt8) :
    Keeps pid as 448 (tokenTransferCheckedSigned tp src mint dst auth amt dec tag key bump) := by
  rw [tokenTransferCheckedSigned_eq]; keeps
  exact keeps_cpiExecTC _ _ _ _ _

theorem keeps_systemTransfer (pid : Key) (as : List AccountView) (sys src dst : AccountView) (amt : UInt64) :
    Keeps pid as 200 (systemTransfer sys src dst amt) := by
  unfold systemTransfer; keeps

theorem keeps_syncNative (pid : Key) (as : List AccountView) (tp acct : AccountView) :
    Keeps pid as 120 (syncNative tp acct) := by
  unfold syncNative; keeps

theorem keeps_burnSigned (pid : Key) (as : List AccountView) (tp acct mint auth : AccountView) (amt : UInt64)
    (key : Ptr) (bump : UInt8) : Keeps pid as 344 (burnSigned tp acct mint auth amt key bump) := by
  unfold burnSigned; keeps

theorem keeps_closeSigned (pid : Key) (as : List AccountView) (tp acct dest auth : AccountView) (key : Ptr)
    (bump : UInt8) : Keeps pid as 344 (closeSigned tp acct dest auth key bump) := by
  unfold closeSigned; keeps

theorem keeps_transferSigned (pid : Key) (as : List AccountView) (sys auth dest launch : AccountView) (amt : UInt64)
    (bump : UInt8) : Keeps pid as 344 (transferSigned sys auth dest launch amt bump) := by
  unfold transferSigned; keeps

theorem keeps_ammDeposit (pid : Key) (as : List AccountView) (a : FinAccs) (v : AmmAccs) (qFirst : Bool)
    (o : Offer) : Keeps pid as 1160 (ammDeposit a v qFirst o) := by
  unfold ammDeposit; cases qFirst <;> simp only [side, sideN] <;> keeps

theorem keeps_cpmmInit (pid : Key) (as : List AccountView) (a : FinAccs) (v : CpmmAccs) (qFirst : Bool)
    (o : Offer) : Keeps pid as 1600 (cpmmInit a v qFirst o) := by
  unfold cpmmInit cpmmInitCall; cases qFirst <;> simp only [side, sideN] <;> keeps

set_option maxHeartbeats 1200000 in
theorem keeps_dammParams {pid : Key} {as : List AccountView} {data : Ptr} (d ix : Ptr)
    (h : data.toNat + 8267 ≤ 0x400000000) : Keeps pid as 0 (dammParams data d ix) := by
  unfold dammParams
  keeps

macro_rules | `(tactic| keeps_leaf) => `(tactic| exact keeps_dammParams _ _ (by addr))

set_option maxHeartbeats 1200000 in
theorem keeps_dammInit (pid : Key) (as : List AccountView) (a : FinAccs) (v : DammAccs) (qFirst : Bool)
    (ix : Ptr) : Keeps pid as 1704 (dammInit a v qFirst ix) := by
  unfold dammInit; rw [show stackAlloc 1700 = stackAlloc 1704 by rfl]; cases qFirst <;> simp only [side] <;> keeps

theorem keeps_dammLock (pid : Key) (as : List AccountView) (a : FinAccs) (v : DammAccs) (ix : Ptr) :
    Keeps pid as 600 (dammLock a v ix) := by
  unfold dammLock dammLockCall; keeps

/-! ## Derived addresses -/

/-- The 8 bytes of a word, low first. -/
theorem mem_of_word {s : SvmState} {p v : UInt64} (h : s.readU64 p = v) :
    s.mem p = v.toUInt8 ∧ s.mem (p + 1) = (v >>> 8).toUInt8 ∧ s.mem (p + 2) = (v >>> 16).toUInt8 ∧
    s.mem (p + 3) = (v >>> 24).toUInt8 ∧ s.mem (p + 4) = (v >>> 32).toUInt8 ∧ s.mem (p + 5) = (v >>> 40).toUInt8 ∧
    s.mem (p + 6) = (v >>> 48).toUInt8 ∧ s.mem (p + 7) = (v >>> 56).toUInt8 := by
  have hN := congrArg UInt64.toNat h
  rw [readU64_toNat, readU32_toNat, readU32_toNat] at hN
  simp only [UInt64.add_assoc, UInt64.reduceAdd] at hN
  have a0 := (s.mem p).toNat_lt; have a1 := (s.mem (p + 1)).toNat_lt; have a2 := (s.mem (p + 2)).toNat_lt
  have a3 := (s.mem (p + 3)).toNat_lt; have a4 := (s.mem (p + 4)).toNat_lt; have a5 := (s.mem (p + 5)).toNat_lt
  have a6 := (s.mem (p + 6)).toNat_lt; have a7 := (s.mem (p + 7)).toNat_lt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, UInt64.reduceToNat,
      Nat.reduceMod, Nat.reducePow] <;> omega

theorem readBytes_eq (s : SvmState) (a : UInt64) (n : Nat) :
    s.readBytes a n = (List.range n).map fun i => s.mem (a + i.toUInt64) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [SvmState.readBytes, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp [SvmState.readU8]
    · apply List.map_congr_left; intro i _
      simp only [Function.comp, UInt64.add_assoc]
      congr 2
      apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_add, Nat.toUInt64]; omega

/-- Address arithmetic on the goal alone (as `UInt64` order or `toNat`), by `omega`. -/
macro "wr_omega" : tactic => `(tactic| (simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add,
  UInt64.reduceToNat, Nat.reducePow] <;> omega))

/-- A word read back from a buffer of word stores. -/
macro "rd64" : tactic => `(tactic| simp (disch := wr_omega) only [readU64_writeU64_same, readU64_writeU64_disjoint])

set_option linter.unusedSimpArgs false in
/-- `derive` writes at `out` the address derived from the seeds, the bump byte and the program id (as they were
before; they lie above the stack), and changes nothing else but its 88-byte stack buffer. -/
theorem derive_ok {seeds seedLen bump prog out : Ptr} {s s' : SvmState} {u : Unit} (hs : StackOk 88 s)
    (hseeds : s.stackSp.toNat ≤ seeds.toNat ∧ seeds.toNat + seedLen.toNat ≤ 2 ^ 64) (hbump : s.stackSp.toNat ≤ bump.toNat)
    (hprog : s.stackSp.toNat ≤ prog.toNat ∧ prog.toNat + 32 ≤ 2 ^ 64) (hout : out.toNat + 32 ≤ 2 ^ 64)
    (h : derive seeds seedLen bump prog out s = .ok u s') :
    bytesAt s'.mem out 32 = derived (s.readBytes seeds seedLen.toNat) (s.mem bump) (bytesAt s.mem prog 32) ∧
    (∀ x : UInt64, (x.toNat < out.toNat ∨ out.toNat + 32 ≤ x.toNat) →
      (x.toNat + 88 < s.stackSp.toNat ∨ s.stackSp.toNat ≤ x.toNat) → s'.mem x = s.mem x) ∧
    s'.cpiHandler = s.cpiHandler ∧ s'.unixTimestamp = s.unixTimestamp ∧ s'.stackSp.toNat + 88 = s.stackSp.toNat := by
  have hs1 := hs.1; have hs2 := hs.2
  have e : (s.stackSp - 88).toNat = s.stackSp.toNat - 88 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
  simp only [derive, bind_apply, stackAlloc, rawStackAlloc, storeU64, rawStoreU64, UInt64.add_zero,
    show ((88 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 88 by decide] at h
  generalize s.stackSp - 88 = buf at h e
  split at h
  case h_2 => simp at h
  rename_i rc s2 h1
  obtain ⟨hr, rfl⟩ := require_ok h
  generalize hS : (_ : SvmState).writeU64 (buf + 56) 21 = S1 at h1
  have frame : ∀ x : UInt64, x.toNat < buf.toNat ∨ buf.toNat + 88 ≤ x.toNat → S1.mem x = s.mem x := fun x hx => by
    subst hS
    simp (disch := wr_omega) only [mem_writeU64_outside]
  have r0 : S1.readU64 buf = seeds := by
    subst hS; rd64
  have r8 : S1.readU64 (buf + 8) = seedLen := by
    subst hS; rd64
  have r16 : S1.readU64 (buf + 16) = bump := by
    subst hS; rd64
  have r24 : S1.readU64 (buf + 24) = 1 := by
    subst hS; rd64
  have r32 : S1.readU64 (buf + 32) = prog := by
    subst hS; rd64
  have r40 : S1.readU64 (buf + 40) = 32 := by
    subst hS; rd64
  have r48 : S1.readU64 (buf + 48) = buf + 64 := by
    subst hS; rd64
  have r56 : S1.readU64 (buf + 56) = 21 := by
    subst hS; rd64
  have r64 : S1.readU64 (buf + 64) = 4930704311030084176 := by
    subst hS; rd64
  have r72 : S1.readU64 (buf + 72) = 7224165664220082789 := by
    subst hS; rd64
  have r80 : S1.readU64 (buf + 80) = 495857267300 := by
    subst hS; rd64
  unfold sysSha256 at h1
  split at h1
  · injection h1 with e1; subst e1; simp at hr
  injection h1 with _ e2; subst e2
  have pda : S1.readBytes (buf + 64) 21 = "ProgramDerivedAddress".toUTF8.data.toList := by
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := mem_of_word r64
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := mem_of_word r72
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := mem_of_word r80
    simp only [UInt64.add_assoc, UInt64.reduceAdd] at a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6 c7
    simp only [SvmState.readBytes, SvmState.readU8, UInt64.add_assoc, UInt64.reduceAdd, a0, a1, a2, a3, a4, a5, a6,
      a7, b0, b1, b2, b3, b4, b5, b6, b7, c0, c1, c2, c3, c4]
    decide
  have same : ∀ (a : UInt64) (n : Nat), s.stackSp.toNat ≤ a.toNat → a.toNat + n ≤ 2 ^ 64 →
      S1.readBytes a n = s.readBytes a n := fun a n h1 h2 => by
    rw [readBytes_eq, readBytes_eq]
    exact List.map_congr_left fun i hi => frame _ (by
      have := List.mem_range.mp hi; right; rw [UInt64.toNat_add]; simp [Nat.toUInt64]; omega)
  have hash : S1.readSliceVec buf 4 = s.readBytes seeds seedLen.toNat ++ [s.mem bump] ++
      (bytesAt s.mem prog 32).data.toList ++ "ProgramDerivedAddress".toUTF8.data.toList := by
    simp only [SvmState.readSliceVec, UInt64.add_assoc, UInt64.reduceAdd, r0, r8, r16, r24, r32, r40, r48, r56,
      UInt64.reduceToNat, pda, List.append_nil, List.append_assoc]
    rw [same _ _ hseeds.1 hseeds.2, same _ _ hprog.1 hprog.2, same _ 1 hbump (by have := bump.toNat_lt; omega)]
    rw [readBytes_eq s prog]
    simp [bytesAt, SvmState.readBytes, SvmState.readU8]
  have hl := Sha256.hash_length (S1.readSliceVec buf 4)
  simp only [UInt64.reduceToNat]
  refine ⟨?_, fun x hx hy => ?_, ?_, ?_, ?_⟩
  · have := SvmState.readBytes_writeBytes_same S1 out _ (by rw [hl]; omega)
    rw [hl, readBytes_eq] at this
    simp only [derived, bytesAt] at this ⊢
    rw [this, hash]
    simp [bytesAt]
  · rw [SvmState.writeBytes_mem_outside _ _ _ _ (by rw [hl]; omega) (by rw [hl]; omega)]
    exact frame x (by omega)
  · rw [(writeBytes_fields _ _ _).1]; subst hS; rfl
  · rw [(writeBytes_fields _ _ _).2.1]; subst hS; rfl
  · rw [(writeBytes_fields _ _ _).2.2]; subst hS; show buf.toNat + 88 = _; omega

/-- The clock's unix time: read into a 40-byte stack buffer. -/
theorem clockNow_ok {s s' : SvmState} {t : UInt64} (hs : StackOk 40 s) (h : clockNow s = .ok t s') :
    t = s.unixTimestamp ∧ (∀ x : UInt64, 0x200001000 ≤ x.toNat → s'.mem x = s.mem x) ∧
    s'.cpiHandler = s.cpiHandler ∧ s'.unixTimestamp = s.unixTimestamp ∧ s'.stackSp ≤ s.stackSp ∧
    s.stackSp.toNat ≤ s'.stackSp.toNat + 40 := by
  obtain ⟨buf, s1, h1, h2⟩ := bind_ok h
  simp only [stackAlloc, rawStackAlloc, show ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 by decide] at h1
  injection h1 with e1 e2; subst e1 e2
  obtain ⟨c, s2, h3, h4⟩ := bind_ok h2
  have hs1 := hs.1; have hs2 := hs.2
  have e : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
  have nz : (s.stackSp - 40 == 0) = false := by
    rw [beq_eq_false_iff_ne, ne_eq, ← UInt64.toNat_inj, e]; simp; omega
  simp only [getClock, sysGetClock, nz, Bool.false_eq_true, ite_false] at h3
  injection h3 with _ e3; subst e3
  cases h4
  have w : ∀ k : UInt64, k.toNat ≤ 32 → (s.stackSp - 40 + k).toNat + 8 ≤ 0x200001000 := fun k hk => by
    rw [UInt64.toNat_add, e]; omega
  refine ⟨readU64_writeU64_same _ _ _, fun x hx => ?_, rfl, rfl, ?_, ?_⟩
  · exact ((((above_w64 (s := { s with stackSp := s.stackSp - 40 }) s.slot (by simpa using w 0 (by decide))).trans
      (above_w64 s.epochStartTimestamp (w 8 (by decide)))).trans (above_w64 s.epoch (w 16 (by decide)))).trans
      (above_w64 s.leaderScheduleEpoch (w 24 (by decide)))).trans (above_w64 s.unixTimestamp (w 32 (by decide))) x hx
  · exact UInt64.le_iff_toNat_le.mpr (by simp only [stackSp_writeU64]; omega)
  · simp only [stackSp_writeU64]; omega

end LeanLaunch.Proofs
