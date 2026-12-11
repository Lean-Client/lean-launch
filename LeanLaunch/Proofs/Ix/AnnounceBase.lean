import LeanLaunch.Proofs.AllSlots

/-!
# How an instruction leaves the accounts of its run

An instruction of `Announce.lean` writes some data bytes of its records (`Only`, `Allowed`), then makes its calls
(`KeptOwned`). Put together, every account of the run is left as a call would leave it, but for the data bytes the
instruction wrote (`KeptX`); the slots are read from that.
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale

namespace LeanLaunch.Proofs.Ann

/-! ## Writes -/

/-- From `t` to `t'`, only addresses satisfying `P` changed. -/
def Only (P : UInt64 → Prop) (t t' : SvmState) : Prop := ∀ x, ¬ P x → t'.mem x = t.mem x

theorem Only.refl (P : UInt64 → Prop) (t : SvmState) : Only P t t := fun _ _ => rfl

theorem Only.trans {P : UInt64 → Prop} {t1 t2 t3 : SvmState} (h1 : Only P t1 t2) (h2 : Only P t2 t3) :
    Only P t1 t3 := fun x hx => (h2 x hx).trans (h1 x hx)

theorem Only.mono {P Q : UInt64 → Prop} {t t' : SvmState} (h : Only P t t') (hPQ : ∀ x, P x → Q x) : Only Q t t' :=
  fun x hx => h x (fun hp => hx (hPQ x hp))

theorem Only.of_eq {P : UInt64 → Prop} {t t' : SvmState} (h : t' = t) : Only P t t' := by subst h; exact Only.refl _ _

theorem Only.w64 {P : UInt64 → Prop} {t : SvmState} {p v : UInt64} (h : ∀ k : UInt64, k.toNat < 8 → P (p + k)) :
    Only P t (t.writeU64 p v) :=
  fun x hx => mem_writeU64_outside' t p x v (fun k hk e => hx (e ▸ h k hk))

theorem Only.w8 {P : UInt64 → Prop} {t : SvmState} {p : UInt64} {v : UInt8} (h : P p) : Only P t (t.writeU8 p v) :=
  fun x hx => mem_writeU8_ne t p x v (fun e => hx (e ▸ h))

/-- A word none of whose bytes may change reads the same. -/
theorem Only.read64 {P : UInt64 → Prop} {t t' : SvmState} {p : UInt64} (h : Only P t t')
    (hp : ∀ k : UInt64, k < 8 → ¬ P (p + k)) : t'.readU64 p = t.readU64 p :=
  readU64_congr fun k hk => h _ (hp k hk)

/-- An address an instruction may write before its calls: below the input region (the stack), or a data byte of an
account of the run at an offset `X` allows. -/
def Allowed (s : SvmState) (as : List AccountView) (X : AccountView → Nat → Prop) (x : UInt64) : Prop :=
  x.toNat < 0x400000000 ∨ ∃ a ∈ as, ∃ i : Nat, x.toNat = a.toNat + 88 + i ∧ i < dataLen s a ∧ X a i

theorem allowed_low {s : SvmState} {as : List AccountView} {X : AccountView → Nat → Prop} {x : UInt64}
    (h : x.toNat < 0x400000000) : Allowed s as X x := Or.inl h

/-- A write of `n` bytes at offset `o` of an account's data, where `X` allows them. -/
theorem allowed_data {s : SvmState} {as : List AccountView} {X : AccountView → Nat → Prop} {a : AccountView}
    {o k : UInt64} (ha : a ∈ as) (hw : a.toNat + 88 + dataLen s a < 2 ^ 64) (ho : o.toNat + k.toNat < dataLen s a)
    (hX : X a (o.toNat + k.toNat)) : Allowed s as X (a + 88 + o + k) :=
  Or.inr ⟨a, ha, o.toNat + k.toNat, by simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega, ho, hX⟩

theorem _root_.FairPresale.Laid.annFits {s : SvmState} {pid : Key} {as : List AccountView} {ix len pidp : UInt64}
    (hl : Laid s pid as ix len pidp) {a : AccountView} (ha : a ∈ as) :
    0x400000000 ≤ a.toNat ∧ dataLen s a ≤ 10485760 ∧ a.toNat + 88 + dataLen s a + 10240 < 2 ^ 64 := by
  have := hl.region a ha; have := hl.data; have := ix.toNat_lt; have := pidp.toNat_lt; omega

/-- A byte of an entry (at offset `k` from it, its header or its data) that `X` does not allow is not written. -/
theorem Only.entry {s s1 : SvmState} {pid : Key} {as : List AccountView} {ix len pidp : UInt64}
    {X : AccountView → Nat → Prop} (hl : Laid s pid as ix len pidp) (h : Only (Allowed s as X) s s1)
    {a : AccountView} (ha : a ∈ as) {k : UInt64} (hk : k.toNat < 88 + dataLen s a + 10240)
    (hX : 88 ≤ k.toNat → ¬ X a (k.toNat - 88)) : s1.mem (a + k) = s.mem (a + k) := by
  apply h
  have fa := hl.annFits ha
  have e : (a + k).toNat = a.toNat + k.toNat := by rw [UInt64.toNat_add]; omega
  rintro (h1 | ⟨b, hb, i, h1, h2, h3⟩)
  · omega
  · by_cases hab : b = a
    · subst hab
      have e2 : k.toNat - 88 = i := by omega
      exact hX (by omega) (e2 ▸ h3)
    · have fb := hl.annFits hb
      rcases hl.apart a ha b hb (Ne.symm hab) with h4 | h4 <;> omega

/-- The 32 bytes at data offset `o` of an account none of whose data the instruction may write. -/
theorem Only.key32 {s t : SvmState} {pid : Key} {as : List AccountView} {ix len pidp : UInt64}
    {X : AccountView → Nat → Prop} (hl : Laid s pid as ix len pidp) (h : Only (Allowed s as X) s t)
    {a : AccountView} (ha : a ∈ as) (hX : ∀ i, ¬ X a i) {o : UInt64} (ho : o.toNat + 32 ≤ 10240) :
    bytesAt t.mem (a + 88 + o) 32 = bytesAt s.mem (a + 88 + o) 32 :=
  bytesAt_congr fun i hi => by
    rw [show a + 88 + o + i.toUInt64 = a + (88 + o + i.toUInt64) by simp only [UInt64.add_assoc]]
    have e : (88 + o + i.toUInt64).toNat = 88 + o.toNat + i := by
      rw [UInt64.toNat_add, UInt64.toNat_add]
      simp [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]; omega
    exact h.entry hl ha (by rw [e]; omega) (fun _ => hX _)

/-! ## How an instruction leaves an account -/

/-- How an instruction leaves the account `a`: as a call would (`KeptOwned`), but for the data bytes at the
offsets `X` (the instruction's own writes). -/
def KeptX (pid : Key) (s s' : SvmState) (a : AccountView) (X : Nat → Prop) : Prop :=
  (ownerOf s a = pid → ownerOf s' a = pid ∧ s'.readU64 (a + 80) = s.readU64 (a + 80) ∧
    (∀ i : UInt64, i < s.readU64 (a + 80) → ¬ X i.toNat → s'.mem (a + 88 + i) = s.mem (a + 88 + i)) ∧
    lamports s a ≤ lamports s' a) ∧
  (ownerOf s a ≠ pid → ownerOf s' a = pid →
    ∀ i : UInt64, i < s'.readU64 (a + 80) → i.toNat ≤ 10485760 → s'.mem (a + 88 + i) = 0) ∧
  (∀ i : UInt64, i < 40 → s'.mem (a + i) = s.mem (a + i))

theorem toNat_add_small {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add]; omega

/-- The writes before the calls (`Only`), then the calls (`KeptOwned`). -/
theorem keptX_of {s s1 s' : SvmState} {pid : Key} {as : List AccountView} {ix len pidp : UInt64}
    {X : AccountView → Nat → Prop} (hl : Laid s pid as ix len pidp) (h1 : Only (Allowed s as X) s s1)
    (h2 : KeptOwned pid as s1 s') : ∀ a ∈ as, KeptX pid s s' a (X a) := by
  intro a ha
  have fa := hl.annFits ha
  have E := fun (k : UInt64) hk hX => h1.entry hl ha (k := k) hk hX
  -- the header and the fields before the data are not written
  have hd : ∀ k : UInt64, k.toNat < 88 → s1.mem (a + k) = s.mem (a + k) := fun k hk =>
    E k (by omega) (fun h => absurd h (by omega))
  have sh : ∀ (o k : UInt64), o.toNat + 8 ≤ 88 → k < 8 → s1.mem (a + o + k) = s.mem (a + o + k) := fun o k ho hk => by
    rw [UInt64.add_assoc]; exact hd _ (by have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
                                          rw [toNat_add_small (by omega)]; omega)
  have own : ownerOf s1 a = ownerOf s a := by
    unfold ownerOf
    exact bytesAt_congr fun i hi => by
      rw [UInt64.add_assoc]
      exact hd _ (by rw [toNat_add_small] <;> simp <;> omega)
  have hlen : s1.readU64 (a + 80) = s.readU64 (a + 80) := readU64_congr fun k hk => sh 80 k (by decide) hk
  have hlam : s1.readU64 (a + 72) = s.readU64 (a + 72) := readU64_congr fun k hk => sh 72 k (by decide) hk
  obtain ⟨o2, n2, e2⟩ := h2 a ha
  have lenS : (s.readU64 (a + 80)).toNat = dataLen s a := rfl
  refine ⟨fun ho => ?_, fun hn ho' => ?_, fun i hi => ?_⟩
  · obtain ⟨p, l, d, m⟩ := o2 (own ▸ ho)
    refine ⟨p, l.trans hlen, fun i hi hX => ?_, ?_⟩
    · have hi' := UInt64.lt_iff_toNat_lt.mp hi
      rw [d i (by rw [hlen]; exact hi) (by omega), UInt64.add_assoc]
      exact E _ (by rw [toNat_add_small (by simp; omega)]; simp; omega)
        (fun _ => by rw [toNat_add_small (by simp; omega)]; simpa using hX)
    · unfold lamports at m ⊢; rw [hlam] at m; exact m
  · exact n2 (own ▸ hn) ho'
  · rw [e2 i hi]; exact hd i (by have := UInt64.lt_iff_toNat_lt.mp hi; simp at this; omega)

theorem readU64_zero {t : SvmState} {p : UInt64} (h : ∀ k : UInt64, k < 8 → t.mem (p + k) = 0) : t.readU64 p = 0 := by
  unfold SvmState.readU64 SvmState.readU32
  have e0 := h 0 (by decide); rw [UInt64.add_zero] at e0
  simp only [UInt64.add_assoc, UInt64.reduceAdd, e0, h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]
  rfl

section
variable {pid : Key} {s s' : SvmState} {a : AccountView} {X : Nat → Prop}

theorem KeptX.keyOf (h : KeptX pid s s' a X) : FairPresale.keyOf s' a = FairPresale.keyOf s a :=
  bytesAt_congr fun i hi => by
    rw [UInt64.add_assoc]
    exact h.2.2 _ (UInt64.lt_iff_toNat_lt.mpr (by rw [toNat_add_small] <;> simp <;> omega))

theorem KeptX.signed (h : KeptX pid s s' a X) : Signed s' a ↔ Signed s a := by
  unfold Signed; rw [h.2.2 1 (by decide)]

/-- A data byte the instruction did not write. -/
theorem KeptX.mem (h : KeptX pid s s' a X) (ho : ownerOf s a = pid) {o : UInt64}
    (hlen : o.toNat < (s.readU64 (a + 80)).toNat) (hX : ¬ X o.toNat) : s'.mem (a + 88 + o) = s.mem (a + 88 + o) :=
  (h.1 ho).2.2.1 o (UInt64.lt_iff_toNat_lt.mpr hlen) hX

theorem KeptX.byte (h : KeptX pid s s' a X) (ho : ownerOf s a = pid) {o : UInt64}
    (hlen : o.toNat < (s.readU64 (a + 80)).toNat) (hX : ¬ X o.toNat) : FairPresale.byte s' a o = FairPresale.byte s a o :=
  h.mem ho hlen hX

theorem KeptX.read64 (h : KeptX pid s s' a X) (ho : ownerOf s a = pid) {o : UInt64}
    (hlen : o.toNat + 8 ≤ (s.readU64 (a + 80)).toNat) (hX : ∀ j < 8, ¬ X (o.toNat + j)) :
    s'.readU64 (a + 88 + o) = s.readU64 (a + 88 + o) :=
  readU64_congr fun k hk => by
    have hk' := UInt64.lt_iff_toNat_lt.mp hk; simp at hk'
    have := (s.readU64 (a + 80)).toNat_lt
    rw [show a + 88 + o + k = a + 88 + (o + k) from UInt64.add_assoc _ _ _]
    exact h.mem ho (by rw [toNat_add_small (by omega)]; omega) (by rw [toNat_add_small (by omega)]; exact hX _ hk')

theorem KeptX.word (h : KeptX pid s s' a X) (ho : ownerOf s a = pid) {o : UInt64}
    (hlen : o.toNat + 8 ≤ (s.readU64 (a + 80)).toNat) (hX : ∀ j < 8, ¬ X (o.toNat + j)) : word s' a o = word s a o := by
  unfold FairPresale.word; rw [h.read64 ho hlen hX]

theorem KeptX.keyAt (h : KeptX pid s s' a X) (ho : ownerOf s a = pid) {o : UInt64}
    (hlen : o.toNat + 32 ≤ (s.readU64 (a + 80)).toNat) (hX : ∀ j < 32, ¬ X (o.toNat + j)) : FairPresale.keyAt s' a o = FairPresale.keyAt s a o :=
  bytesAt_congr fun i hi => by
    rw [show a + 88 + o + i.toUInt64 = a + 88 + (o + i.toUInt64) from UInt64.add_assoc _ _ _]
    have := (s.readU64 (a + 80)).toNat_lt
    have e : (o + i.toUInt64).toNat = o.toNat + i := by
      rw [toNat_add_small] <;> simp [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)] <;> omega
    exact h.mem ho (by rw [e]; omega) (by rw [e]; exact hX _ hi)

theorem KeptX.lamports (h : KeptX pid s s' a X) (ho : ownerOf s a = pid) :
    FairPresale.lamports s a ≤ FairPresale.lamports s' a :=
  (h.1 ho).2.2.2

theorem KeptX.owner (h : KeptX pid s s' a X) (ho : ownerOf s a = pid) : ownerOf s' a = pid := (h.1 ho).1

theorem KeptX.len (h : KeptX pid s s' a X) (ho : ownerOf s a = pid) : s'.readU64 (a + 80) = s.readU64 (a + 80) :=
  (h.1 ho).2.1

/-- The first word of the data (a record's tag), when not written. -/
theorem KeptX.tag_back (h : KeptX pid s s' a X) (hX : ∀ i < 8, ¬ X i) {n tag : UInt64} (hn : 8 ≤ n.toNat)
    (hn' : n.toNat ≤ 10485760) (ht : tag ≠ 0) (h' : ownerOf s' a = pid ∧ s'.readU64 (a + 80) = n ∧
      s'.readU64 (a + 88) = tag) : ownerOf s a = pid ∧ s.readU64 (a + 80) = n ∧ s.readU64 (a + 88) = tag := by
  obtain ⟨p, l, t⟩ := h'
  by_cases ho : ownerOf s a = pid
  · refine ⟨ho, (h.len ho) ▸ l, ?_⟩
    rw [← t]; symm
    have := h.read64 ho (o := 0) (by rw [← h.len ho, l]; simp; omega) (by simpa using hX)
    simpa using this
  · exfalso; apply ht; rw [← t]
    exact readU64_zero fun k hk => h.2.1 ho p k (by rw [l]; exact UInt64.lt_iff_toNat_lt.mpr (by
      have := UInt64.lt_iff_toNat_lt.mp hk; simp at this; omega)) (by have := UInt64.lt_iff_toNat_lt.mp hk; simp at this; omega)

theorem KeptX.tag_fwd (h : KeptX pid s s' a X) (hX : ∀ i < 8, ¬ X i) {n tag : UInt64} (hn : 8 ≤ n.toNat)
    (h' : ownerOf s a = pid ∧ s.readU64 (a + 80) = n ∧ s.readU64 (a + 88) = tag) :
    ownerOf s' a = pid ∧ s'.readU64 (a + 80) = n ∧ s'.readU64 (a + 88) = tag := by
  obtain ⟨p, l, t⟩ := h'
  refine ⟨h.owner p, (h.len p).trans l, ?_⟩
  rw [← t]
  have := h.read64 p (o := 0) (by rw [l]; simp; omega) (by simpa using hX)
  simpa using this

theorem KeptX.launch_back (h : KeptX pid s s' a X) (hX : ∀ i < 8, ¬ X i) :
    IsLaunch adapter pid s' a → IsLaunch adapter pid s a :=
  h.tag_back hX (n := adapter.launchLen) (tag := adapter.launchTag) (by decide) (by decide) (by decide)

theorem KeptX.launch_fwd (h : KeptX pid s s' a X) (hX : ∀ i < 8, ¬ X i) :
    IsLaunch adapter pid s a → IsLaunch adapter pid s' a :=
  h.tag_fwd hX (n := adapter.launchLen) (tag := adapter.launchTag) (by decide)

theorem KeptX.receipt_back (h : KeptX pid s s' a X) (hX : ∀ i < 8, ¬ X i) :
    IsReceipt adapter pid s' a → IsReceipt adapter pid s a :=
  h.tag_back hX (n := adapter.receiptLen) (tag := adapter.receiptTag) (by decide) (by decide) (by decide)

theorem KeptX.receipt_fwd (h : KeptX pid s s' a X) (hX : ∀ i < 8, ¬ X i) :
    IsReceipt adapter pid s a → IsReceipt adapter pid s' a :=
  h.tag_fwd hX (n := adapter.receiptLen) (tag := adapter.receiptTag) (by decide)

/-- A launch's parameters, when the instruction wrote none of them (it writes only its counters, at 256–311, and
its state, at 11). -/
theorem KeptX.params (h : KeptX pid s s' a X) (hl : IsLaunch adapter pid s a)
    (hX : ∀ i, X i → (256 ≤ i ∧ i < 312) ∨ i = 11) :
    ∀ r ∈ adapter.params, ∀ i : UInt64, i < r.2 → FairPresale.byte s' a (r.1 + i) = FairPresale.byte s a (r.1 + i) := by
  intro r hr i hi
  have hi' := UInt64.lt_iff_toNat_lt.mp hi
  have hlen : (s.readU64 (a + 80)).toNat = 744 := by rw [hl.2.1]; rfl
  simp only [adapter, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp at hi' <;>
    exact h.byte hl.1 (by rw [hlen, toNat_add_small] <;> simp <;> omega)
      (fun hx => by have := hX _ hx; rw [toNat_add_small] at this <;> simp at this ⊢ <;> omega)

end

/-! ## Bytes outside the writes -/

/-- An entry's first 88 bytes (header, owner, lamports, length) are never written before the calls. -/
theorem Only.head {s t : SvmState} {pid : Key} {as : List AccountView} {ix len pidp : UInt64}
    {X : AccountView → Nat → Prop} (hl : Laid s pid as ix len pidp) (h : Only (Allowed s as X) s t)
    {a : AccountView} (ha : a ∈ as) {k : UInt64} (hk : k.toNat < 88) : t.mem (a + k) = s.mem (a + k) :=
  h.entry hl ha (by omega) (fun h => absurd h (by omega))

theorem Only.read64h {s t : SvmState} {pid : Key} {as : List AccountView} {ix len pidp : UInt64}
    {X : AccountView → Nat → Prop} (hl : Laid s pid as ix len pidp) (h : Only (Allowed s as X) s t)
    {a : AccountView} (ha : a ∈ as) {o : UInt64} (ho : o.toNat + 8 ≤ 88) : t.readU64 (a + o) = s.readU64 (a + o) :=
  readU64_congr fun k hk => by
    have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
    rw [UInt64.add_assoc]; exact h.head hl ha (by rw [toNat_add_small (by omega)]; omega)

theorem Only.ownerOf {s t : SvmState} {pid : Key} {as : List AccountView} {ix len pidp : UInt64}
    {X : AccountView → Nat → Prop} (hl : Laid s pid as ix len pidp) (h : Only (Allowed s as X) s t)
    {a : AccountView} (ha : a ∈ as) : FairPresale.ownerOf t a = FairPresale.ownerOf s a :=
  bytesAt_congr fun i hi => by
    rw [UInt64.add_assoc]
    exact h.head hl ha (by rw [toNat_add_small] <;> simp <;> omega)

/-- A data word of an account the writes did not touch. -/
theorem Only.read64d {s t : SvmState} {pid : Key} {as : List AccountView} {ix len pidp : UInt64}
    {X : AccountView → Nat → Prop} (hl : Laid s pid as ix len pidp) (h : Only (Allowed s as X) s t)
    {a : AccountView} (ha : a ∈ as) {o : UInt64} (ho : o.toNat + 8 ≤ dataLen s a + 10240)
    (hX : ∀ j < 8, ¬ X a (o.toNat + j)) : t.readU64 (a + 88 + o) = s.readU64 (a + 88 + o) :=
  readU64_congr fun k hk => by
    have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
    have f := hl.annFits ha
    rw [show a + 88 + o + k = a + (88 + o + k) by simp only [UInt64.add_assoc]]
    have e : (88 + o + k).toNat = 88 + o.toNat + k.toNat := by
      rw [toNat_add_small, toNat_add_small] <;> simp <;> omega
    exact h.entry hl ha (by rw [e]; omega) (fun _ => by
      rw [e, show 88 + o.toNat + k.toNat - 88 = o.toNat + k.toNat by omega]; exact hX _ this)

/-- Memory unchanged from `L` up. -/
theorem _root_.LeanLaunch.Proofs.Above.annRead64 {L : Nat} {s t : SvmState} (h : Above L s t) {p : UInt64} (hp : L ≤ p.toNat)
    (hp' : p.toNat + 8 ≤ 2 ^ 64) : t.readU64 p = s.readU64 p :=
  readU64_congr fun k hk => h _ (by have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
                                    rw [toNat_add_small (by omega)]; omega)

theorem _root_.LeanLaunch.Proofs.Above.annOnly {s t : SvmState} {as : List AccountView} {X : AccountView → Nat → Prop} (h : High s t) :
    Only (Allowed s as X) s t := fun x hx => h x (by
      have : ¬ x.toNat < 0x400000000 := fun h' => hx (Or.inl h')
      omega)

/-- A store at offset `o` of `a`'s data, which `X` allows. -/
theorem Only.store64 {s t : SvmState} {pid : Key} {as : List AccountView} {ix len pidp : UInt64}
    {X : AccountView → Nat → Prop} (hl : Laid s pid as ix len pidp) {a : AccountView} (ha : a ∈ as) {o v : UInt64}
    (ho : o.toNat + 8 ≤ dataLen s a) (hX : ∀ j < 8, X a (o.toNat + j)) :
    Only (Allowed s as X) t (t.writeU64 (a + 88 + o) v) :=
  Only.w64 fun k hk => allowed_data ha (by have := hl.annFits ha; omega) (by omega) (hX _ hk)

/-! ## Reads and checks -/

theorem ok_inj {α : Type} {a b : α} {s t : SvmState} (h : (SvmStep.ok a s : SvmStep α) = .ok b t) : a = b ∧ s = t := by
  cases h; exact ⟨rfl, rfl⟩

theorem checkLaunch_ok {L : AccountView} {pidp : Ptr} {s s1 : SvmState} {u : Unit} {pid : Key}
    (hp : bytesAt s.mem pidp 32 = pid) (h : checkLaunch L pidp s = .ok u s1) :
    s1 = s ∧ IsLaunch adapter pid s L := by
  unfold checkLaunch at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨-, e⟩ := requireWritable_ok h2; rw [e] at h
  obtain ⟨_, s3, h3, h⟩ := bind_ok h; obtain ⟨e, ho⟩ := requireOwner_pid h3 hp; rw [e] at h
  obtain ⟨_, s4, h4, h⟩ := bind_ok h; obtain ⟨rfl, rfl⟩ := ok_inj h4
  obtain ⟨_, s5, h5, h⟩ := bind_ok h; obtain ⟨c1, e⟩ := require_ok h5; rw [e] at h
  obtain ⟨_, s6, h6, h⟩ := bind_ok h; obtain ⟨rfl, rfl⟩ := ok_inj h6
  obtain ⟨c2, e⟩ := require_ok h
  have c1' : s.readU64 (L + ABI.accDataLenOffset) = launchSize := by simpa using c1
  have c2' : s.readU64 (L + ABI.accDataOffset) = launchMagic := by simpa using c2
  exact ⟨e, ho, c1', c2'⟩

theorem requireState_ok {L : AccountView} {st : UInt8} {s s1 : SvmState} {u : Unit}
    (h : requireState (AccountView.dataPtr L) st s = .ok u s1) : s1 = s ∧ byte s L lState = st := by
  unfold requireState at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨rfl, rfl⟩ := ok_inj h2
  obtain ⟨c, e⟩ := require_ok h
  have c' : s.readU8 (L.dataPtr + lState) = st := by simpa using c
  exact ⟨e, c'⟩

theorem requireQuote_ok {L : AccountView} {q : UInt8} {s s1 : SvmState} {u : Unit}
    (h : requireQuote (AccountView.dataPtr L) q s = .ok u s1) : s1 = s ∧ byte s L lQuote = q := by
  unfold requireQuote at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨rfl, rfl⟩ := ok_inj h2
  obtain ⟨c, e⟩ := require_ok h
  have c' : s.readU8 (L.dataPtr + lQuote) = q := by simpa using c
  exact ⟨e, c'⟩

theorem requireKeyAt_ok {a L : AccountView} {o err : UInt64} {s s1 : SvmState} {u : Unit}
    (h : requireKey a (AccountView.dataPtr L + o) err s = .ok u s1) : s1 = s ∧ keyOf s a = keyAt s L o :=
  requireKey_keyOf h

theorem checkOwnedBy_ok {a : AccountView} {owner : Ptr} {err : UInt64} {s s1 : SvmState} {u : Unit}
    (h : checkOwnedBy a owner err s = .ok u s1) :
    s1 = s ∧ 165 ≤ dataLen s a ∧ tokenOwner s a = bytesAt s.mem owner 32 := by
  unfold checkOwnedBy at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨rfl, rfl⟩ := ok_inj h2
  obtain ⟨_, s3, h3, h⟩ := bind_ok h; obtain ⟨c1, e⟩ := require_ok h3; rw [e] at h
  obtain ⟨_, s4, h4, h⟩ := bind_ok h; rw [pubkeyEq_eq] at h4; obtain ⟨rfl, rfl⟩ := ok_inj h4
  obtain ⟨c2, e⟩ := require_ok h
  have c1' : (165 : UInt64) ≤ s.readU64 (a + ABI.accDataLenOffset) := by simpa using c1
  have c2' : key s (a.dataPtr + 32) = key s owner := by simpa using c2
  exact ⟨e, UInt64.le_iff_toNat_le.mp c1', key_eq_iff.mp c2'⟩

theorem requireBalance_ok {a : AccountView} {want : UInt64} {s s1 : SvmState} {u : Unit}
    (h : requireBalance a want s = .ok u s1) : s1 = s ∧ s.readU64 (a + 88 + 64) = want := by
  unfold requireBalance at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; rw [readDataU64_apply] at h2; obtain ⟨rfl, rfl⟩ := ok_inj h2
  obtain ⟨c, e⟩ := require_ok h
  exact ⟨e, by simpa using c⟩

theorem mulDiv64_fields {a b d q : UInt64} {s s' : SvmState} (h : LeanSVM.Math.mulDiv64 a b d s = .ok q s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.unixTimestamp = s.unixTimestamp := by
  rw [MD.slow_eq] at h
  unfold MD.mulDiv64 at h
  simp only [bind_apply, require_apply] at h
  split at h
  · rename_i hm
    split at hm
    · rename_i hd
      obtain ⟨-, rfl⟩ := ok_inj hm
      split at h
      · obtain ⟨-, rfl⟩ := ok_inj h; exact ⟨rfl, rfl⟩
      · split at h
        · obtain ⟨-, rfl⟩ := ok_inj h; exact ⟨rfl, rfl⟩
        · obtain ⟨buf, s2, h2, h⟩ := bind_ok h
          obtain ⟨rfl, rfl⟩ := ok_inj h2
          obtain ⟨_, s3, h3, h⟩ := bind_ok h
          obtain ⟨v, rfl, -⟩ := MD.mulDiv128Slow_ok _ _ _ _ _ _ _ (by simpa using hd) h3
          cases h; exact ⟨rfl, rfl⟩
    · cases hm
  · cases h

theorem _root_.LeanLaunch.Proofs.Above.annWord {L : Nat} {s t : SvmState} (h : Above L s t) {a o : UInt64} (hL : L ≤ a.toNat)
    (hf : a.toNat + 2 ^ 24 < 2 ^ 64) (ho : o.toNat < 2 ^ 23) : word t a o = word s a o := by
  unfold FairPresale.word
  rw [h.annRead64 (by rw [toNat_add_small, toNat_add_small] <;> (try simp) <;> omega)
    (by rw [toNat_add_small, toNat_add_small] <;> (try simp) <;> omega)]

theorem vest_min (now o n : UInt64) :
    (if (if now ≤ o then 0 else now - o) < n then (if now ≤ o then 0 else now - o) else n).toNat =
      min (now.toNat - o.toNat) n.toNat := by
  by_cases h1 : now ≤ o
  · have h1' := UInt64.le_iff_toNat_le.mp h1
    simp only [h1, ite_true]
    split
    · simp; omega
    · rename_i h2; have := mt UInt64.lt_iff_toNat_lt.mpr h2; simp at this; omega
  · have h1' : o.toNat < now.toNat := by have := mt UInt64.le_iff_toNat_le.mpr h1; omega
    have e : (now - o).toNat = now.toNat - o.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    simp only [h1, ite_false]
    split
    · rename_i h2; have := UInt64.lt_iff_toNat_lt.mp h2; rw [e] at this ⊢; omega
    · rename_i h2; have := mt UInt64.lt_iff_toNat_lt.mpr h2; rw [e] at this; omega

theorem vested_ok {L : AccountView} {now v : UInt64} {s s' : SvmState} (hsp : 8 ≤ s.stackSp.toNat)
    (h : vested (AccountView.dataPtr L) now s = .ok v s') :
    v.toNat = vestedAt (word s L lTeamAmt) (word s L lOpened) (word s L lVest) now.toNat ∧
    (∀ x : UInt64, s.stackSp ≤ x → s'.mem x = s.mem x) ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.unixTimestamp = s.unixTimestamp ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 8 ∧ s'.stackSp ≤ s.stackSp := by
  unfold vested at h
  simp only [loadU64] at h
  have h := load64_ok h
  have h := load64_ok h
  have h := load64_ok h
  have hf := mulDiv64_fields h
  obtain ⟨-, hq, -, hm⟩ := mulDiv64_ok (n := s.stackSp.toNat) (Nat.le_refl _) hsp h
  obtain ⟨-, -, hst, -⟩ := MD.mulDiv64_ok_spec _ _ _ _ _ _ hsp (MD.slow_eq ▸ h)
  refine ⟨?_, fun x hx => hm x (Or.inr hx), hf.1, hf.2, ?_, ?_⟩
  · rw [hq, vest_min]; rfl
  · rcases hst with e | e <;> rw [e]
    · omega
    · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  · rcases hst with e | e <;> rw [e]
    · exact UInt64.le_refl _
    · exact UInt64.le_iff_toNat_le.mpr (by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; omega)

theorem acc_mem' {as : List AccountView} {i : Nat} (h : i < as.length) : acc as i ∈ as := by
  unfold acc; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h

theorem Only.store8 {s t : SvmState} {pid : Key} {as : List AccountView} {ix len pidp : UInt64}
    {X : AccountView → Nat → Prop} (hl : Laid s pid as ix len pidp) {a : AccountView} (ha : a ∈ as) {o : UInt64}
    {v : UInt8} (ho : o.toNat < dataLen s a) (hX : X a o.toNat) :
    Only (Allowed s as X) t (t.writeU8 (a + 88 + o) v) :=
  Only.w8 (Or.inr ⟨a, ha, o.toNat, by have := hl.annFits ha; rw [toNat_add_small, toNat_add_small] <;> simp <;> omega,
    ho, hX⟩)

theorem refundable_ok {L : AccountView} {now : UInt64} {s s' : SvmState} {b : Bool}
    (h : refundable (AccountView.dataPtr L) now s = .ok b s') :
    s' = s ∧ (b = true → byte s L lState ≠ FINALIZED ∧
      ((word s L lEnd ≤ now.toNat ∧ word s L lRaised < word s L lSoft) ∨ word s L lDeadline ≤ now.toNat)) := by
  unfold refundable at h
  simp only [loadU8, loadU64] at h
  have h := load8_ok h
  have h := load64_ok h
  have h := load64_ok h
  have h := load64_ok h
  have h := load64_ok h
  obtain ⟨hb, e⟩ := pure_ok h
  refine ⟨e, fun hbt => ?_⟩
  rw [← hb] at hbt
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq, beq_eq_false_iff_ne,
    ge_iff_le, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at hbt
  exact hbt

/-! ## Ranges of addresses -/

/-- `x` lies in the `n` bytes from address `a` (counted in `Nat`). -/
def InR (a n : Nat) (x : UInt64) : Prop := a ≤ x.toNat ∧ x.toNat < a + n

theorem Only.w64r {P : UInt64 → Prop} {t : SvmState} {p v : UInt64} (hp : p.toNat + 8 ≤ 2 ^ 64)
    (h : ∀ x, InR p.toNat 8 x → P x) : Only P t (t.writeU64 p v) :=
  Only.w64 fun k hk => h _ (by unfold InR; rw [toNat_add_small (by omega)]; omega)

theorem Only.copyKey {P : UInt64 → Prop} {t t' : SvmState} {dst src : UInt64} {u : Unit}
    (hp : dst.toNat + 32 < 2 ^ 64) (h : ∀ x, InR dst.toNat 32 x → P x) (hc : copyKey dst src t = .ok u t') :
    Only P t t' ∧ Kit.key t' dst = Kit.key t src ∧ t'.cpiHandler = t.cpiHandler ∧
      t'.unixTimestamp = t.unixTimestamp ∧ t'.stackSp = t.stackSp := by
  obtain ⟨hk, hm, hr⟩ := copyKey_ok (UInt64.le_iff_toNat_le.mpr (by
    have e : (0xFFFFFFFFFFFFFFDF : UInt64).toNat = 18446744073709551583 := rfl
    rw [e]; omega)) hc
  refine ⟨fun x hx => hm x ?_, hk, by rw [← hr], by rw [← hr], by rw [← hr]⟩
  unfold Outside32
  by_cases h1 : x.toNat < dst.toNat
  · exact Or.inl (UInt64.lt_iff_toNat_lt.mpr h1)
  · refine Or.inr (UInt64.le_iff_toNat_le.mpr ?_)
    have e32 : (32 : UInt64).toNat = 32 := rfl
    rw [toNat_add_small (by omega)]
    rcases Nat.lt_or_ge x.toNat (dst.toNat + 32) with h2 | h2
    · exact absurd (h _ ⟨by omega, h2⟩) hx
    · omega

theorem Only.read64r {P : UInt64 → Prop} {t t' : SvmState} {p : UInt64} (h : Only P t t') (hp : p.toNat + 8 ≤ 2 ^ 64)
    (hn : ∀ x, InR p.toNat 8 x → ¬ P x) : t'.readU64 p = t.readU64 p :=
  readU64_congr fun k hk => h _ (hn _ (by
    have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
    unfold InR; rw [toNat_add_small (by omega)]; omega))

theorem Only.bytes32 {P : UInt64 → Prop} {t t' : SvmState} {p : UInt64} (h : Only P t t') (hp : p.toNat + 32 ≤ 2 ^ 64)
    (hn : ∀ x, InR p.toNat 32 x → ¬ P x) : bytesAt t'.mem p 32 = bytesAt t.mem p 32 :=
  bytesAt_congr fun i hi => h _ (hn _ (by
    unfold InR; rw [toNat_add_small] <;> simp [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)] <;> omega))

theorem checkReceiptAccount_ok {R : AccountView} {pidp : Ptr} {s s1 : SvmState} {u : Unit} {pid : Key}
    (hp : bytesAt s.mem pidp 32 = pid) (h : checkReceiptAccount R pidp s = .ok u s1) :
    s1 = s ∧ ownerOf s R = pid ∧ s.readU64 (R + 80) = receiptSize := by
  unfold checkReceiptAccount at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨-, e⟩ := requireWritable_ok h2; rw [e] at h
  obtain ⟨_, s3, h3, h⟩ := bind_ok h; obtain ⟨e, ho⟩ := requireOwner_pid h3 hp; rw [e] at h
  obtain ⟨_, s4, h4, h⟩ := bind_ok h; obtain ⟨rfl, rfl⟩ := ok_inj h4
  obtain ⟨c1, e⟩ := require_ok h
  have c1' : s.readU64 (R + ABI.accDataLenOffset) = receiptSize := by simpa using c1
  exact ⟨e, ho, c1'⟩

theorem checkReceipt_ok {R L C : AccountView} {pidp : Ptr} {s s1 : SvmState} {u : Unit} {pid : Key}
    (hp : bytesAt s.mem pidp 32 = pid) (h : checkReceipt R L C pidp s = .ok u s1) :
    s1 = s ∧ ownerOf s R = pid ∧ s.readU64 (R + 80) = receiptSize ∧ s.readU64 (R + 88) = receiptMagic ∧
      keyOf s L = keyAt s R rLaunch := by
  unfold checkReceipt at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨e, ho, hn⟩ := checkReceiptAccount_ok hp h2; rw [e] at h
  obtain ⟨_, s3, h3, h⟩ := bind_ok h; rw [readDataU64_apply] at h3; obtain ⟨rfl, rfl⟩ := ok_inj h3
  obtain ⟨_, s4, h4, h⟩ := bind_ok h; obtain ⟨c, e⟩ := require_ok h4; rw [e] at h
  obtain ⟨_, s5, h5, h⟩ := bind_ok h; obtain ⟨e, hk⟩ := requireKeyAt_ok h5; rw [e] at h
  obtain ⟨e, -⟩ := requireKeyAt_ok h
  have c' : s.readU64 (R + 88 + 0) = receiptMagic := by simpa using c
  exact ⟨e, ho, hn, by simpa using c', hk⟩

theorem checkSystemProg_same {a : AccountView} {s s1 : SvmState} {u : Unit} (h : checkSystemProg a s = .ok u s1) :
    s1 = s := by
  unfold checkSystemProg at h
  simp only [loadU64] at h
  have h := load64_ok h; have h := load64_ok h; have h := load64_ok h; have h := load64_ok h
  exact (require_ok h).2

theorem tokenKind_same {p : Ptr} {s s1 : SvmState} {k : UInt64} (h : tokenKind p s = .ok k s1) : s1 = s := by
  unfold tokenKind at h
  simp only [loadU64] at h
  have h := load64_ok h; have h := load64_ok h; have h := load64_ok h; have h := load64_ok h
  split at h
  · exact (pure_ok h).2
  · split at h <;> exact (pure_ok h).2

/-- `x` is neither of the launch `L`'s vaults (what `notVault` checks). -/
def NotVault (s : SvmState) (L x : AccountView) : Prop :=
  keyOf s x ≠ keyAt s L lVault ∧ (byte s L lQuote ≠ 0 → keyOf s x ≠ keyAt s L lQVault)

/-- `v`'s key is the launch `L`'s vault's, or (a USDC launch) its quote vault's. -/
def VaultKey (s : SvmState) (L v : AccountView) : Prop :=
  keyOf s v = keyAt s L lVault ∨ (byte s L lQuote ≠ 0 ∧ keyOf s v = keyAt s L lQVault)

theorem NotVault.not {s : SvmState} {L x : AccountView} (n : NotVault s L x) (h : VaultKey s L x) : False := by
  rcases h with k | ⟨q, k⟩
  · exact n.1 k
  · exact n.2 q k

theorem notVault_nv {x L : AccountView} {s s' : SvmState} {u : Unit} (h : notVault x L.dataPtr s = .ok u s') :
    s' = s ∧ NotVault s L x := let ⟨e, a, b⟩ := notVault_ok h; ⟨e, a, b⟩

/-- An account of the run is one of its first `as.length` entries. -/
theorem acc_of_mem {as : List AccountView} {v : AccountView} (h : v ∈ as) : ∃ i < as.length, v = acc as i := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp h
  exact ⟨i, hi, by unfold acc; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact e.symm⟩

end LeanLaunch.Proofs.Ann
