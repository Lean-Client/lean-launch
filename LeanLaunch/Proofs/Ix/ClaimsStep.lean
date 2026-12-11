import LeanLaunch.Proofs.Ix.ClaimsSlots
import Spec.ZeroWords

/-!
# Stepping through a settle

The blocks Refund and Claim share: the checks (reads), `settle` (writes to the launch's counters and the receipt's
record), the calls (`KeptOwned`), the lamport moves (writes to lamport fields), the measurements (reads). `done_of`
puts them together into `Done`.
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale

namespace LeanLaunch.Proofs.Claims

variable {s : SvmState} {pid : Key} {as : List AccountView} {ix len pidp : UInt64}

/-! ## Addresses -/

theorem toNat_add_small {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add]; omega

theorem fits (hl : Laid s pid as ix len pidp) {a : AccountView} (ha : a ∈ as) :
    0x400000000 ≤ a.toNat ∧ dataLen s a ≤ 10485760 ∧ a.toNat + 88 + dataLen s a + 10240 + 2 ^ 24 < 2 ^ 64 := by
  have := hl.region a ha; have := hl.data; have := ix.toNat_lt; have := pidp.toNat_lt; omega

/-- An address inside two entries (with their 10 KiB of room) is at the same offset of the same entry. -/
theorem off_ne (hl : Laid s pid as ix len pidp) {a b : AccountView} (ha : a ∈ as) (hb : b ∈ as) {k j : UInt64}
    (hk : k.toNat < 88 + dataLen s a + 10240) (hj : j.toNat < 88 + dataLen s b + 10240) (h : a + k = b + j) :
    a = b ∧ k = j := by
  have fa := fits hl ha; have fb := fits hl hb
  have e := congrArg UInt64.toNat h
  rw [toNat_add_small (by omega), toNat_add_small (by omega)] at e
  by_cases hab : a = b
  · subst hab; exact ⟨rfl, UInt64.toNat_inj.mp (by omega)⟩
  · rcases hl.apart a ha b hb hab with h' | h' <;> omega

theorem ok_inj {α : Type} {a b : α} {s t : SvmState} (h : (SvmStep.ok a s : SvmStep α) = .ok b t) : a = b ∧ s = t := by
  cases h; exact ⟨rfl, rfl⟩

/-! ## Writes -/

/-- From `t` to `t'`, only addresses satisfying `P` changed. -/
def Only (P : UInt64 → Prop) (t t' : SvmState) : Prop := ∀ x, ¬ P x → t'.mem x = t.mem x

theorem Only.trans {P : UInt64 → Prop} {t1 t2 t3 : SvmState} (h1 : Only P t1 t2) (h2 : Only P t2 t3) :
    Only P t1 t3 := fun x hx => (h2 x hx).trans (h1 x hx)

theorem Only.mono {P Q : UInt64 → Prop} {t t' : SvmState} (h : Only P t t') (hPQ : ∀ x, P x → Q x) : Only Q t t' :=
  fun x hx => h x (fun hp => hx (hPQ x hp))

theorem Only.w64 {P : UInt64 → Prop} {t : SvmState} {p v : UInt64} (h : ∀ k : UInt64, k.toNat < 8 → P (p + k)) :
    Only P t (t.writeU64 p v) :=
  fun x hx => mem_writeU64_outside' t p x v (fun k hk e => hx (e ▸ h k hk))

theorem Only.read64 {P : UInt64 → Prop} {t t' : SvmState} {p : UInt64} (h : Only P t t')
    (hp : ∀ k : UInt64, k < 8 → ¬ P (p + k)) : t'.readU64 p = t.readU64 p :=
  readU64_congr fun k hk => h _ (hp k hk)

/-- An address the run may write before its calls: the stack, or a data byte of an account at an offset `X`
allows. -/
def Allowed (s : SvmState) (as : List AccountView) (X : AccountView → Nat → Prop) (x : UInt64) : Prop :=
  x.toNat < 0x400000000 ∨ ∃ a ∈ as, ∃ i : Nat, x.toNat = a.toNat + 88 + i ∧ i < dataLen s a ∧ X a i

theorem Only.high {s t t' : SvmState} {X : AccountView → Nat → Prop} (h : ∀ x : UInt64, 0x400000000 ≤ x.toNat →
    t'.mem x = t.mem x) : Only (Allowed s as X) t t' := fun x hx => h x (by
  have : ¬ x.toNat < 0x400000000 := fun h' => hx (Or.inl h')
  omega)

/-- A byte of an entry that `X` does not allow is not written. -/
theorem Only.entry {s s1 : SvmState} {X : AccountView → Nat → Prop} (hl : Laid s pid as ix len pidp)
    (h : Only (Allowed s as X) s s1) {a : AccountView} (ha : a ∈ as) {k : UInt64} (hk : k.toNat < 88 + dataLen s a)
    (hX : 88 ≤ k.toNat → ¬ X a (k.toNat - 88)) : s1.mem (a + k) = s.mem (a + k) := by
  apply h
  have fa := fits hl ha
  have e : (a + k).toNat = a.toNat + k.toNat := by rw [UInt64.toNat_add]; omega
  rintro (h1 | ⟨b, hb, i, h1, h2, h3⟩)
  · omega
  · by_cases hab : b = a
    · subst hab
      exact hX (by omega) (by rw [show k.toNat - 88 = i by omega]; exact h3)
    · have fb := fits hl hb
      rcases hl.apart a ha b hb (Ne.symm hab) with h4 | h4 <;> omega

/-- What a settle writes: the launch's counters, the receipt's record. -/
def W (L R : AccountView) (a : AccountView) (i : Nat) : Prop :=
  (a = L ∧ ((264 ≤ i ∧ i < 272) ∨ (288 ≤ i ∧ i < 304))) ∨ (a = R ∧ i < 80)

/-- How the run leaves `a` up to its calls: as a call would, but for the bytes `X` allows. -/
def KeptX (pid : Key) (s s' : SvmState) (a : AccountView) (X : Nat → Prop) : Prop :=
  (ownerOf s a = pid → ownerOf s' a = pid ∧ s'.readU64 (a + 80) = s.readU64 (a + 80) ∧
    (∀ i : UInt64, i < s.readU64 (a + 80) → ¬ X i.toNat → s'.mem (a + 88 + i) = s.mem (a + 88 + i)) ∧
    lamports s a ≤ lamports s' a) ∧
  (ownerOf s a ≠ pid → ownerOf s' a = pid →
    ∀ i : UInt64, i < s'.readU64 (a + 80) → i.toNat ≤ 10485760 → s'.mem (a + 88 + i) = 0) ∧
  (∀ i : UInt64, i < 40 → s'.mem (a + i) = s.mem (a + i))

theorem keptX_of {s1 s' : SvmState} {X : AccountView → Nat → Prop} (hl : Laid s pid as ix len pidp)
    (h1 : Only (Allowed s as X) s s1) (h2 : KeptOwned pid as s1 s') : ∀ a ∈ as, KeptX pid s s' a (X a) := by
  intro a ha
  have fa := fits hl ha
  have E := fun (k : UInt64) hk hX => h1.entry hl ha (k := k) hk hX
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

/-! ## Zero words -/

theorem zw_only (b : UInt64) : ∀ (n : Nat) (o : UInt64) (t : SvmState), o.toNat + 8 * n < 2 ^ 32 →
    Only (fun x => ∃ k : UInt64, o.toNat ≤ k.toNat ∧ k.toNat < o.toNat + 8 * n ∧ x = b + k) t (Spec.zw t b o n) := by
  intro n
  induction n with
  | zero => intro o t _; exact fun _ _ => rfl
  | succ n ih =>
    intro o t hn
    have e8 : (o + 8).toNat = o.toNat + 8 := toNat_add_small (by simp; omega)
    refine Only.trans (Only.w64 fun k hk => ⟨o + k, ?_, ?_, ?_⟩) ((ih (o + 8) _ (by omega)).mono fun x ⟨k, h1, h2, e⟩ =>
      ⟨k, by omega, by omega, e⟩)
    · rw [toNat_add_small (by omega)]; omega
    · rw [toNat_add_small (by omega)]; omega
    · rw [UInt64.add_assoc]

theorem zw_first (b : UInt64) (n : Nat) (o : UInt64) (t : SvmState) (hn : o.toNat + 8 * (n + 1) < 2 ^ 32) :
    (Spec.zw t b o (n + 1)).readU64 (b + o) = 0 := by
  show (Spec.zw (t.writeU64 (b + o) 0) b (o + 8) n).readU64 (b + o) = 0
  have e8 : (o + 8).toNat = o.toNat + 8 := toNat_add_small (by simp; omega)
  rw [(zw_only b n (o + 8) _ (by omega)).read64 fun j hj => ?_, readU64_writeU64_same]
  rintro ⟨k, h1, h2, e⟩
  rw [UInt64.add_assoc] at e
  have e' := (UInt64.add_right_inj b).mp e
  have hj' := UInt64.lt_iff_toNat_lt.mp hj; simp at hj'
  have := congrArg UInt64.toNat e'
  rw [toNat_add_small (by omega)] at this
  omega

theorem zw_fields (b : UInt64) : ∀ (n : Nat) (o : UInt64) (t : SvmState),
    (Spec.zw t b o n).cpiHandler = t.cpiHandler ∧ (Spec.zw t b o n).stackSp = t.stackSp ∧
    (Spec.zw t b o n).unixTimestamp = t.unixTimestamp := by
  intro n
  induction n with
  | zero => intro o t; exact ⟨rfl, rfl, rfl⟩
  | succ n ih => intro o t; exact ih (o + 8) _

/-! ## Settle -/

theorem w64_word {t : SvmState} {a o q v : UInt64} (h : ∀ j k : UInt64, j < 8 → k.toNat < 8 → a + 88 + o + j ≠ q + k) :
    word (t.writeU64 q v) a o = word t a o :=
  congrArg UInt64.toNat (readU64_congr fun j hj => mem_writeU64_outside' t q _ v (fun k hk => h j k hj hk))

/-- Offsets `o`, `p` of the launch's data, 8 bytes each, apart. -/
theorem w64_word_L {t : SvmState} {L o p v : UInt64} (ho : o.toNat + 8 ≤ p.toNat ∨ p.toNat + 8 ≤ o.toNat)
    (hp : p.toNat < 2 ^ 32) (ho' : o.toNat < 2 ^ 32) : word (t.writeU64 (L + 88 + p) v) L o = word t L o :=
  w64_word fun j k hj hk e => by
    rw [UInt64.add_assoc, UInt64.add_assoc, UInt64.add_assoc, UInt64.add_assoc] at e
    have e' := (UInt64.add_right_inj L).mp e
    have hj' := UInt64.lt_iff_toNat_lt.mp hj; simp at hj'
    have := congrArg UInt64.toNat e'
    rw [toNat_add_small (by simp; omega), toNat_add_small (by simp; omega), toNat_add_small (by simp; omega),
      toNat_add_small (by simp; omega)] at this
    simp at this; omega

theorem word_w64_same (t : SvmState) (L o v : UInt64) : word (t.writeU64 (L + 88 + o) v) L o = v.toNat := by
  unfold FairPresale.word; rw [readU64_writeU64_same]

structure Settled (s : SvmState) (as : List AccountView) (L R : AccountView) (t t2 : SvmState) (tok back : UInt64) :
    Prop where
  only : Only (Allowed s as (W L R)) t t2
  handler : t2.cpiHandler = t.cpiHandler
  sp : t2.stackSp = t.stackSp
  time : t2.unixTimestamp = t.unixTimestamp
  claimed : word t2 L lClaimed = word t L lClaimed + tok.toNat
  paid : word t2 L lPaidBack = word t L lPaidBack + back.toNat
  cap : word t L lPaidBack + back.toNat ≤ word t L lRaised - (if byte t L lState = FINALIZED then word t L lUsed else 0)
  capTok : tok ≠ 0 → word t L lClaimed + tok.toNat ≤ word t L lPresale
  closed : t2.readU64 (R + 88) = 0

theorem settle_ok (hl : Laid s pid as ix len pidp) {L R : AccountView} (hL : L ∈ as) (hR : R ∈ as) (hLR : L ≠ R)
    (lL : dataLen s L = 744) (lR : dataLen s R = 80) {tok back : UInt64} {t t2 : SvmState} {u : Unit}
    (h : settle (AccountView.dataPtr L) R tok back t = .ok u t2) : Settled s as L R t t2 tok back := by
  unfold settle at h
  obtain ⟨p0, u1, g1, k1⟩ := bind_ok h; obtain ⟨rfl, e1⟩ := ok_inj g1; subst u1
  obtain ⟨paid, u2, g2, k2⟩ := bind_ok k1; obtain ⟨hpv, -, e2⟩ := checkedAdd64_ok g2; subst u2
  obtain ⟨raised, u3, g3, k3⟩ := bind_ok k2; obtain ⟨rfl, e3⟩ := ok_inj g3; subst u3
  obtain ⟨used, u4, g4, k4⟩ := bind_ok k3; obtain ⟨rfl, e4⟩ := ok_inj g4; subst u4
  obtain ⟨st, u5, g5, k5⟩ := bind_ok k4; obtain ⟨rfl, e5⟩ := ok_inj g5; subst u5
  obtain ⟨cap, u6, g6, k6⟩ := bind_ok k5; obtain ⟨hcv, hcle, e6⟩ := checkedSub64_ok g6; subst u6
  obtain ⟨_, u7, g7, k7⟩ := bind_ok k6; obtain ⟨c1, e7⟩ := require_ok g7; subst u7
  obtain ⟨c0, u8, g8, k8⟩ := bind_ok k7; obtain ⟨rfl, e8⟩ := ok_inj g8; subst u8
  obtain ⟨claimed, u9, g9, k9⟩ := bind_ok k8; obtain ⟨hcl, -, e9⟩ := checkedAdd64_ok g9; subst u9
  obtain ⟨pr, u10, g10, k10⟩ := bind_ok k9; obtain ⟨rfl, e10⟩ := ok_inj g10; subst u10
  obtain ⟨_, u11, g11, k11⟩ := bind_ok k10; obtain ⟨c2, e11⟩ := require_ok g11; subst u11
  obtain ⟨_, t5, g12, k12⟩ := bind_ok k11; obtain ⟨-, rfl⟩ := ok_inj g12
  obtain ⟨_, t6, g13, k13⟩ := bind_ok k12; obtain ⟨-, rfl⟩ := ok_inj g13
  obtain ⟨o0, u14, g14, k14⟩ := bind_ok k13; obtain ⟨rfl, e14⟩ := ok_inj g14; subst u14
  obtain ⟨o1, u15, g15, k15⟩ := bind_ok k14; obtain ⟨-, -, e15⟩ := checkedSub64_ok g15; subst u15
  obtain ⟨_, t7, g16, k16⟩ := bind_ok k15; obtain ⟨-, rfl⟩ := ok_inj g16
  rw [Spec.zeroWords_apply] at k16; obtain ⟨-, rfl⟩ := ok_inj k16
  simp only [AccountView.dataPtr, ABI.accDataOffset, lPaidBack, lRaised, lUsed, lState, lClaimed, lPresale,
    lOpen] at *
  have fL := fits hl hL; have fR := fits hl hR
  -- the receipt's record is apart from the launch's counters
  have zr := zw_only (R + 88) 10 0 (((t.writeU64 (L + 88 + 296) claimed).writeU64 (L + 88 + 288)
    paid).writeU64 (L + 88 + 264) o1) (by decide)
  have zR : ∀ o : UInt64, o.toNat + 8 ≤ 744 → ∀ k : UInt64, k < 8 →
      ¬ ∃ j : UInt64, (0 : UInt64).toNat ≤ j.toNat ∧ j.toNat < (0 : UInt64).toNat + 8 * 10 ∧ L + 88 + o + k = R + 88 + j :=
    fun o ho k hk ⟨j, _, hj, e⟩ => by
      have hk' := UInt64.lt_iff_toNat_lt.mp hk; simp at hk' hj
      rw [UInt64.add_assoc, UInt64.add_assoc, UInt64.add_assoc] at e
      exact hLR (off_ne hl hL hR (by rw [toNat_add_small (by simp; omega), toNat_add_small (by simp; omega)]; simp; omega)
        (by rw [toNat_add_small (by simp; omega)]; simp; omega) e).1
  have wz : ∀ o : UInt64, o.toNat + 8 ≤ 744 → word (Spec.zw (((t.writeU64 (L + 88 + 296) claimed).writeU64
      (L + 88 + 288) paid).writeU64 (L + 88 + 264) o1) (R + 88) 0 10) L o = word (((t.writeU64 (L + 88 + 296)
      claimed).writeU64 (L + 88 + 288) paid).writeU64 (L + 88 + 264) o1) L o := fun o ho =>
    congrArg UInt64.toNat (zr.read64 (zR o ho))
  rw [show (10 : UInt64).toNat = 10 from rfl]
  have e88 : (R + 88).toNat = R.toNat + 88 := toNat_add_small (by simp; omega)
  refine ⟨?_, (zw_fields _ _ _ _).1, (zw_fields _ _ _ _).2.1, (zw_fields _ _ _ _).2.2, ?_, ?_, ?_, ?_, ?_⟩
  · -- only the counters and the record
    have st : ∀ (o : UInt64) (v : UInt64) (t' : SvmState), ((264 ≤ o.toNat ∧ o.toNat + 8 ≤ 272) ∨
        (288 ≤ o.toNat ∧ o.toNat + 8 ≤ 304)) → Only (Allowed s as (W L R)) t' (t'.writeU64 (L + 88 + o) v) :=
      fun o v t' ho => Only.w64 fun k hk => Or.inr ⟨L, hL, o.toNat + k.toNat, by
        rw [toNat_add_small (by simp; omega), toNat_add_small (by simp; omega)]; simp; omega, by omega,
        Or.inl ⟨rfl, by omega⟩⟩
    refine (((st 296 claimed t (by decide)).trans (st 288 paid _ (by decide))).trans (st 264 o1 _ (by decide))).trans
      (zr.mono fun x ⟨j, _, hj, e⟩ => Or.inr ⟨R, hR, j.toNat, ?_, by simp at hj; omega, Or.inr ⟨rfl, by simp at hj; omega⟩⟩)
    simp at hj; rw [e, toNat_add_small (by rw [e88]; omega), e88]
  · show word _ L 296 = word t L 296 + tok.toNat
    rw [wz 296 (by decide), w64_word_L (by decide) (by decide) (by decide), w64_word_L (by decide) (by decide)
      (by decide), word_w64_same]
    exact hcl
  · show word _ L 288 = word t L 288 + back.toNat
    rw [wz 288 (by decide), w64_word_L (by decide) (by decide) (by decide), word_w64_same]
    rw [hpv]; rfl
  · have c1' := UInt64.le_iff_toNat_le.mp (by simpa using c1)
    show (t.readU64 (L + 88 + 288)).toNat + back.toNat ≤ (t.readU64 (L + 88 + 256)).toNat -
      (if t.mem (L + 88 + 11) = FINALIZED then (t.readU64 (L + 88 + 272)).toNat else 0)
    rw [hpv, hcv] at c1'
    by_cases hf : t.mem (L + 88 + 11) = FINALIZED
    · have : (t.readU8 (L + 88 + 11) == FINALIZED) = true := by simp [SvmState.readU8, hf]
      simp only [hf, this, ite_true] at c1' hcle ⊢; omega
    · have : (t.readU8 (L + 88 + 11) == FINALIZED) = false := by simpa [SvmState.readU8] using hf
      simp only [hf, this, ite_false, Bool.false_eq_true] at c1' hcle ⊢; simp at c1' ⊢; omega
  · intro ht
    have h0 : (tok == 0) = false := by simpa using ht
    rw [h0, Bool.false_or] at c2
    have c2' : claimed ≤ t.readU64 (L + 88 + 224) := of_decide_eq_true c2
    have := UInt64.le_iff_toNat_le.mp c2'
    show (t.readU64 (L + 88 + 296)).toNat + tok.toNat ≤ (t.readU64 (L + 88 + 224)).toNat
    omega
  · have := zw_first (R + 88) 9 0 (((t.writeU64 (L + 88 + 296) claimed).writeU64 (L + 88 + 288) paid).writeU64
      (L + 88 + 264) o1) (by decide)
    rwa [UInt64.add_zero] at this

/-! ## Lamport moves -/

/-- Not a byte of any account's lamports. -/
def Lams (as : List AccountView) (x : UInt64) : Prop := ∀ b ∈ as, ∀ j : UInt64, j.toNat < 8 → x ≠ b + 72 + j

theorem lam_ne (hl : Laid s pid as ix len pidp) {a b : AccountView} (ha : a ∈ as) (hb : b ∈ as) (hab : a ≠ b)
    {k j : UInt64} (hk : k.toNat < 8) (hj : j.toNat < 8) : a + 72 + k ≠ b + 72 + j := fun e => by
  rw [UInt64.add_assoc, UInt64.add_assoc] at e
  exact hab (off_ne hl ha hb (by rw [toNat_add_small (by simp; omega)]; simp; omega)
    (by rw [toNat_add_small (by simp; omega)]; simp; omega) e).1

theorem move_ok (hl : Laid s pid as ix len pidp) {src dst : AccountView} (hs : src ∈ as) (hd : dst ∈ as)
    {amt : UInt64} {t t' : SvmState} {u : Unit} (h : moveLamports src dst amt t = .ok u t') :
    (∀ x, Lams as x → t'.mem x = t.mem x) ∧ (∀ a ∈ as, a ≠ src → lamports t a ≤ lamports t' a) ∧
    lamports t src ≤ lamports t' src + amt.toNat ∧ t'.cpiHandler = t.cpiHandler ∧ t'.stackSp = t.stackSp := by
  rw [moveLamports_eq] at h
  split at h
  · split at h
    · obtain ⟨-, rfl⟩ := ok_inj h
      rename_i h1 h2
      simp only [bal, ABI.accLamportsOffset] at *
      have fr : ∀ x, (∀ j : UInt64, j.toNat < 8 → x ≠ src + 72 + j) → (∀ j : UInt64, j.toNat < 8 → x ≠ dst + 72 + j) →
          ((t.writeU64 (src + 72) (t.readU64 (src + 72) - amt)).writeU64 (dst + 72) (t.readU64 (dst + 72) + amt)).mem x =
            t.mem x := fun x e1 e2 => by
        rw [mem_writeU64_outside' _ _ _ _ e2, mem_writeU64_outside' _ _ _ _ e1]
      have rd : ∀ a ∈ as, ∀ b ∈ as, a ≠ b → ∀ k : UInt64, k < 8 → ∀ j : UInt64, j.toNat < 8 →
          a + 72 + k ≠ b + 72 + j := fun a ha b hb hab k hk j hj =>
        lam_ne hl ha hb hab (by have := UInt64.lt_iff_toNat_lt.mp hk; simpa using this) hj
      refine ⟨fun x hx => fr x (hx src hs) (hx dst hd), fun a ha has => ?_, ?_, rfl, rfl⟩
      · unfold lamports
        by_cases had : a = dst
        · subst had; rw [readU64_writeU64_same, add_toNat h2]; omega
        · rw [readU64_congr fun k hk => fr _ (rd a ha src hs has k hk) (rd a ha dst hd had k hk)]; exact Nat.le_refl _
      · unfold lamports
        by_cases hsd : src = dst
        · subst hsd; rw [readU64_writeU64_same, add_toNat h2]; omega
        · rw [readU64_congr (p := src + 72) fun k hk => mem_writeU64_outside' _ _ _ _ (rd src hs dst hd hsd k hk),
            readU64_writeU64_same, sub_toNat h1]; omega
    · cases h
  · cases h

/-! ## The run, put together -/

theorem done_of (hl : Laid s pid as ix len pidp) {L R : AccountView} (hL : L ∈ as) (hR : R ∈ as)
    (launch : IsLaunch adapter pid s L) (receipt : ReceiptOf adapter pid s L R)
    {s2 s3 s' : SvmState} {tok back outL : Nat}
    (h1 : Only (Allowed s as (W L R)) s s2)
    (claimed : word s2 L lClaimed = word s L lClaimed + tok) (paid : word s2 L lPaidBack = word s L lPaidBack + back)
    (closed : s2.readU64 (R + 88) = 0)
    (cap : word s L lPaidBack + back ≤ raisedOf adapter s L - (if Finalized adapter s L then usedRec adapter s L else 0))
    (capTok : tok ≠ 0 → word s L lClaimed + tok ≤ word s L lPresale) (owed : back = owedTo adapter s L R)
    (h2 : KeptOwned pid as s2 s3) (h3 : ∀ x, Lams as x → s'.mem x = s3.mem x)
    (lam : ∀ a ∈ as, a ≠ L → a ≠ R → lamports s3 a ≤ lamports s' a)
    (lamL : lamports s3 L ≤ lamports s' L + outL) : Done pid as s s' L R tok back outL := by
  have kx := keptX_of hl h1 h2
  have kx2 := keptX_of hl h1 (KeptOwned.refl pid as s2)
  have hLR : L ≠ R := fun e => by
    have h1 := launch.2.1; have h2 := receipt.1.2.1; rw [e] at h1; rw [h1] at h2; exact absurd h2 (by decide)
  have fr : ∀ a ∈ as, ∀ k : UInt64, k.toNat < 88 + dataLen s a + 10240 → (k.toNat < 72 ∨ 80 ≤ k.toNat) →
      s'.mem (a + k) = s3.mem (a + k) := by
    intro a ha k hk hk2; apply h3; intro b hb j hj e
    rw [UInt64.add_assoc] at e
    have e2 := (off_ne hl ha hb hk (by rw [toNat_add_small (by simp; omega)]; simp; omega) e).2
    have := congrArg UInt64.toNat e2; rw [toNat_add_small (by simp; omega)] at this; simp at this; omega
  have frd : ∀ a ∈ as, ∀ i : UInt64, i.toNat < dataLen s a + 10240 → s'.mem (a + 88 + i) = s3.mem (a + 88 + i) :=
    fun a ha i hi => by
      have := fits hl ha
      rw [UInt64.add_assoc]
      exact fr a ha _ (by rw [toNat_add_small (by simp; omega)]; simp; omega)
        (Or.inr (by rw [toNat_add_small (by simp; omega)]; simp <;> omega))
  have frw : ∀ a ∈ as, ∀ o : UInt64, o.toNat + 8 ≤ 72 ∨ (80 ≤ o.toNat ∧ o.toNat + 8 ≤ 88) →
      s'.readU64 (a + o) = s3.readU64 (a + o) := fun a ha o ho => readU64_congr fun k hk => by
    have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
    rw [UInt64.add_assoc]
    exact fr a ha _ (by rw [toNat_add_small (by omega)]; omega) (by rw [toNat_add_small (by omega)]; omega)
  have own : ∀ a ∈ as, ownerOf s' a = ownerOf s3 a := fun a ha => bytesAt_congr fun i hi => by
    rw [UInt64.add_assoc]
    exact fr a ha _ (by rw [toNat_add_small] <;> simp <;> omega) (Or.inl (by rw [toNat_add_small] <;> simp <;> omega))
  have lenEq : ∀ a ∈ as, s'.readU64 (a + 80) = s3.readU64 (a + 80) := fun a ha => frw a ha 80 (Or.inr (by decide))
  -- an account owned after the settle keeps its data through the calls and the moves
  have kept2 : ∀ a ∈ as, ownerOf s2 a = pid → ∀ i : UInt64, i < s2.readU64 (a + 80) →
      i.toNat < dataLen s a → s'.mem (a + 88 + i) = s2.mem (a + 88 + i) := fun a ha ho i hi hb => by
    have := fits hl ha
    rw [frd a ha i (by omega), ((h2 a ha).1 ho).2.2.1 i hi (by omega)]
  have LL : adapter.launchLen.toNat = 744 := rfl
  have RR : adapter.receiptLen.toNat = 80 := rfl
  have oL2 := (kx2 L hL).1 launch.1
  have oR2 := (kx2 R hR).1 receipt.1.1
  have wL : ∀ o : UInt64, o.toNat + 8 ≤ 744 → word s' L o = word s2 L o := fun o ho =>
    congrArg UInt64.toNat (readU64_congr fun k hk => by
      have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
      rw [UInt64.add_assoc]
      have e : (o + k).toNat = o.toNat + k.toNat := toNat_add_small (by omega)
      have lL : dataLen s L = 744 := congrArg UInt64.toNat launch.2.1
      exact kept2 L hL oL2.1 _ (by rw [oL2.2.1, launch.2.1]; exact UInt64.lt_iff_toNat_lt.mpr (by rw [e, LL]; omega))
        (by rw [e]; omega))
  refine ⟨hL, hR, launch, receipt, hl.distinct, fun a ha i hi => ?_, fun a ha haL haR => ?_, ?_, ?_, ?_, ?_, ?_,
    cap, capTok, ?_, ?_, owed⟩
  · have := UInt64.lt_iff_toNat_lt.mp hi; simp at this
    rw [fr a ha i (by omega) (Or.inl (by omega)), (kx a ha).2.2 i hi]
  · have hW : ∀ i, ¬ W L R a i := by rintro i (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> contradiction
    refine ⟨fun ho => ?_, fun hn ho' i hi hi8 => ?_⟩
    · obtain ⟨p, l, d, m⟩ := (kx a ha).1 ho
      refine ⟨(own a ha).trans p, (lenEq a ha).trans l, fun i hi hb => ?_, Nat.le_trans m (lam a ha haL haR)⟩
      rw [frd a ha i (by have := UInt64.lt_iff_toNat_lt.mp hi; unfold dataLen; omega), d i hi (hW _)]
    · have ho3 : ownerOf s3 a = pid := (own a ha).symm.trans ho'
      rw [frd a ha i (by omega)]
      exact (kx a ha).2.1 hn ho3 i (by rw [← lenEq a ha]; exact hi) (by omega)
  · exact (own L hL).trans ((kx L hL).1 launch.1).1
  · exact (lenEq L hL).trans ((((kx L hL).1 launch.1).2.1).trans launch.2.1)
  · intro i hi
    have lL : dataLen s L = 744 := congrArg UInt64.toNat launch.2.1
    rw [frd L hL i (by omega)]
    refine ((kx L hL).1 launch.1).2.2.1 i (by rw [launch.2.1]; exact UInt64.lt_iff_toNat_lt.mpr (by rw [LL]; omega)) ?_
    rintro (⟨-, h | h⟩ | ⟨e, _⟩)
    · exact hi.2.1 h
    · exact hi.2.2 h
    · exact hLR e
  · rw [wL _ (by decide)]; exact claimed
  · rw [wL _ (by decide)]; exact paid
  · exact Nat.le_trans ((kx L hL).1 launch.1).2.2.2 lamL
  · rw [show s'.readU64 (R + 88) = s2.readU64 (R + 88) from readU64_congr fun k hk => by
      have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
      have lR : dataLen s R = 80 := congrArg UInt64.toNat receipt.1.2.1
      exact kept2 R hR oR2.1 k (by rw [oR2.2.1, receipt.1.2.1]; exact UInt64.lt_iff_toNat_lt.mpr (by rw [RR]; omega))
        (by omega)]
    exact closed

end LeanLaunch.Proofs.Claims
