import LeanLaunch.Proofs.Dispatch

/-!
# What a call keeps

The program's calls are blocks that write their buffers on the stack and then call another program. Under Agave's
rule (`FairPresale.OwnedKept`) such a block keeps every account the program owns: its owner, its length, its data,
and its lamports do not go down; an account it makes the program's has its data zero (`KeptOwned`; data bytes are
spoken of up to 10 MiB, the runtime's limit, which the model does not impose on an account a call hands over). Nothing is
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
macro "addr" : tactic => `(tactic| ((try simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceMul,
  UInt64.reduceAdd, UInt64.reduceToNat, Nat.reducePow, ABI.accDataOffset] at *) <;> omega))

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
end): extended below (and by any file) with `macro_rules`. -/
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

theorem keeps_dammParams {pid : Key} {as : List AccountView} {data : Ptr} (ix : Ptr)
    (h : data.toNat + 107 ≤ 0x400000000) : Keeps pid as 0 (dammParams data ix) := by
  unfold dammParams; keeps

theorem keeps_copyKey {pid : Key} {as : List AccountView} {dst : Ptr} (src : Ptr) (h : dst.toNat + 32 ≤ 0x400000000) :
    Keeps pid as 0 (copyKey dst src) := by
  unfold copyKey; keeps

macro_rules | `(tactic| keeps_leaf) => `(tactic| first
  | exact keeps_copyKey _ (by addr) | exact keeps_invokeAuth _ _ _ _ _ _ _ _ (by addr) (by addr) | exact keeps_dammParams _ (by addr))

/-- lean-svm's `TransferChecked` executor (the kit's copy). -/
theorem keeps_cpiExecTC {pid : Key} {as : List AccountView} (tp : AccountView) (accs amt : UInt64) (dec : UInt8)
    (sig : Ptr) : Keeps pid as 344 (cpiExecTC tp accs amt dec sig) := by
  unfold cpiExecTC; keeps

/-- Is the SHA-256 of the bytes at `p` the key at `want`? -/
theorem keeps_hashIs {pid : Key} {as : List AccountView} (p len want : Ptr) : Keeps pid as 48 (hashIs p len want) := by
  unfold hashIs; keeps

macro_rules | `(tactic| keeps_block) => `(tactic| first
  | refine Keeps.bind_le (keeps_hashIs _ _ _) (fun _ => ?_) (by decide)
  | exact Keeps.mono (by decide) (keeps_hashIs _ _ _))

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
  unfold cpmmInit; cases qFirst <;> simp only [side, sideN] <;> keeps

theorem keeps_dammInit (pid : Key) (as : List AccountView) (a : FinAccs) (v : DammAccs) (qFirst : Bool)
    (ix : Ptr) : Keeps pid as 1600 (dammInit a v qFirst ix) := by
  unfold dammInit; cases qFirst <;> simp only [side] <;> keeps

theorem keeps_dammLock (pid : Key) (as : List AccountView) (a : FinAccs) (v : DammAccs) (ix : Ptr) :
    Keeps pid as 600 (dammLock a v ix) := by
  unfold dammLock; keeps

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
