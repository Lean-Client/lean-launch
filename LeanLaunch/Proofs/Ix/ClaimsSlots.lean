import LeanLaunch.Proofs.AllSlots

/-!
# What a settled receipt does to the slots

Refund and Claim (SOL, USDC) all end the same way: the receipt `R` of the launch `L` is closed (its tag zeroed),
the launch's counters move (`paidBack` by what is paid back, `claimed` by the tokens), and every other account of
the run is kept as Agave keeps an owned account. `Done` says this of one run; the slots' bodies follow from it and
from what each instruction measures (`Done.f3` … `Done.h2`).
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale

namespace LeanLaunch.Proofs.Claims

/-! ## Bytes kept -/

/-- The data bytes at the offsets `P` holds of are kept. -/
def Kd (s s' : SvmState) (a : AccountView) (P : Nat → Prop) : Prop :=
  ∀ i : UInt64, P i.toNat → s'.mem (a + 88 + i) = s.mem (a + 88 + i)

private theorem off_add {o k : UInt64} (h : o.toNat + k.toNat < 2 ^ 64) : (o + k).toNat = o.toNat + k.toNat := by
  rw [UInt64.toNat_add]; omega

theorem Kd.word {s s' : SvmState} {a : AccountView} {P : Nat → Prop} (h : Kd s s' a P) {o : UInt64}
    (ho : ∀ k < 8, P (o.toNat + k)) (hs : o.toNat < 2 ^ 32) : word s' a o = word s a o := by
  unfold FairPresale.word
  rw [readU64_congr fun k hk => ?_]
  have hk' := UInt64.lt_iff_toNat_lt.mp hk
  rw [UInt64.add_assoc]
  exact h _ (by rw [off_add (by simp at hk'; omega)]; exact ho _ (by simpa using hk'))

theorem Kd.byte {s s' : SvmState} {a : AccountView} {P : Nat → Prop} (h : Kd s s' a P) {o : UInt64}
    (ho : P o.toNat) : byte s' a o = byte s a o := h o ho

theorem Kd.keyAt {s s' : SvmState} {a : AccountView} {P : Nat → Prop} (h : Kd s s' a P) {o : UInt64}
    (ho : ∀ k < 32, P (o.toNat + k)) (hs : o.toNat < 2 ^ 32) : keyAt s' a o = keyAt s a o := by
  unfold FairPresale.keyAt
  refine bytesAt_congr fun i hi => ?_
  rw [UInt64.add_assoc]
  have e : (o + i.toUInt64).toNat = o.toNat + i := by
    simp only [UInt64.toNat_add, Nat.toUInt64, UInt64.toNat_ofNat']; omega
  exact h _ (by rw [e]; exact ho _ hi)

theorem readU64_zero {t : SvmState} {p : UInt64} (h : ∀ k : UInt64, k < 8 → t.mem (p + k) = 0) : t.readU64 p = 0 := by
  unfold SvmState.readU64 SvmState.readU32
  have e0 := h 0 (by decide); rw [UInt64.add_zero] at e0
  simp only [UInt64.add_assoc, UInt64.reduceAdd, e0, h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]
  decide

/-- KeptOwned's clauses for one account, its header aside (of an account that becomes the program's, the first data
word). -/
def KeptAcc (pid : Key) (s s' : SvmState) (a : AccountView) : Prop :=
  (ownerOf s a = pid → ownerOf s' a = pid ∧ s'.readU64 (a + 80) = s.readU64 (a + 80) ∧
      (∀ i : UInt64, i < s.readU64 (a + 80) → i.toNat ≤ 10485760 → s'.mem (a + 88 + i) = s.mem (a + 88 + i)) ∧
      lamports s a ≤ lamports s' a) ∧
  (ownerOf s a ≠ pid → ownerOf s' a = pid →
    ∀ i : UInt64, i < s'.readU64 (a + 80) → i.toNat < 8 → s'.mem (a + 88 + i) = 0)

/-- The launch's bytes a settle leaves: all but `open` (264) and `paidBack`, `claimed` (288, 296). -/
abbrev NotCtr (i : Nat) : Prop := i < 744 ∧ ¬ (264 ≤ i ∧ i < 272) ∧ ¬ (288 ≤ i ∧ i < 304)

/-- Offsets of a kept range, by `omega`. -/
macro "kdt" : tactic => `(tactic| (simp [NotCtr, lHard, lState, lTeamClaimed, lRaised, lUsed, lPresale, lPaidBack, lClaimed,
  lQuote, lVault, lQVault, lMint, lOpen, lTeamAmt, rLaunch, rOwner, rAmount, adapter] <;> omega))


/-- One run that settles the receipt `R` of the launch `L`: `tok` tokens claimed, `back` of the quote paid back, the
launch's lamports down by at most `outL`. -/
structure Done (pid : Key) (as : List AccountView) (s s' : SvmState) (L R : AccountView) (tok back outL : Nat) :
    Prop where
  memL : L ∈ as
  memR : R ∈ as
  launch : IsLaunch adapter pid s L
  receipt : ReceiptOf adapter pid s L R
  distinct : ∀ a ∈ as, ∀ b ∈ as, keyOf s a = keyOf s b → a = b
  head : ∀ a ∈ as, ∀ i : UInt64, i < 40 → s'.mem (a + i) = s.mem (a + i)
  others : ∀ a ∈ as, a ≠ L → a ≠ R → KeptAcc pid s s' a
  ownL : ownerOf s' L = pid
  lenL : s'.readU64 (L + 80) = launchSize
  dataL : Kd s s' L NotCtr
  claimed : word s' L lClaimed = word s L lClaimed + tok
  paid : word s' L lPaidBack = word s L lPaidBack + back
  cap : word s L lPaidBack + back ≤ raisedOf adapter s L - (if Finalized adapter s L then usedRec adapter s L else 0)
  capTok : tok ≠ 0 → word s L lClaimed + tok ≤ word s L lPresale
  lamL : lamports s L ≤ lamports s' L + outL
  closed : s'.readU64 (R + 88) = 0
  owed : back = owedTo adapter s L R

section
variable {pid : Key} {as : List AccountView} {s s' : SvmState} {L R : AccountView} {tok back outL : Nat}

theorem Done.keyOf (hd : Done pid as s s' L R tok back outL) {a : AccountView} (ha : a ∈ as) :
    FairPresale.keyOf s' a = FairPresale.keyOf s a := by
  unfold FairPresale.keyOf
  refine bytesAt_congr fun i hi => ?_
  rw [UInt64.add_assoc]
  exact hd.head a ha _ (UInt64.lt_iff_toNat_lt.mpr (by
    simp only [UInt64.toNat_add, Nat.toUInt64, UInt64.toNat_ofNat']; simp; omega))

theorem Done.L_ne_R (hd : Done pid as s s' L R tok back outL) : L ≠ R := fun e => by
  have h1 := hd.launch.2.1; have h2 := hd.receipt.1.2.1
  rw [e] at h1; rw [h1] at h2; exact absurd h2 (by decide)

/-- An owned account other than `L` and `R` keeps its data bytes. -/
theorem Done.kd (hd : Done pid as s s' L R tok back outL) {a : AccountView} (ha : a ∈ as) (hL : a ≠ L) (hR : a ≠ R)
    (ho : ownerOf s a = pid) : ownerOf s' a = pid ∧ s'.readU64 (a + 80) = s.readU64 (a + 80) ∧
      Kd s s' a (fun i => i < (s.readU64 (a + 80)).toNat ∧ i ≤ 10485760) ∧ lamports s a ≤ lamports s' a := by
  obtain ⟨o, l, d, m⟩ := (hd.others a ha hL hR).1 ho
  exact ⟨o, l, fun i hi => d i (UInt64.lt_iff_toNat_lt.mpr hi.1) hi.2, m⟩

/-- An account that becomes the program's has zero data. -/
theorem Done.fresh (hd : Done pid as s s' L R tok back outL) {a : AccountView} (ha : a ∈ as) (hL : a ≠ L)
    (hR : a ≠ R) (hn : ownerOf s a ≠ pid) (ho : ownerOf s' a = pid) (hlen : 8 ≤ (s'.readU64 (a + 80)).toNat) :
    s'.readU64 (a + 88) = 0 :=
  readU64_zero fun k hk => (hd.others a ha hL hR).2 hn ho k
    (UInt64.lt_of_lt_of_le hk (UInt64.le_iff_toNat_le.mpr (by simpa using hlen)))
    (by have := UInt64.lt_iff_toNat_lt.mp hk; simpa using this)

theorem Done.isLaunchL (hd : Done pid as s s' L R tok back outL) : IsLaunch adapter pid s' L :=
  ⟨hd.ownL, hd.lenL, by
    rw [show s'.readU64 (L + 88) = s.readU64 (L + 88) from by
      have := hd.dataL.word (o := 0) (fun k hk => by kdt) (by decide)
      simpa [FairPresale.word, UInt64.toNat_inj] using this]
    exact hd.launch.2.2⟩

/-- Every launch after the run was one before, and every launch before is one after, with its data. -/
theorem Done.launch_of (hd : Done pid as s s' L R tok back outL) {l : AccountView} (hl : l ∈ as)
    (h : IsLaunch adapter pid s' l) : IsLaunch adapter pid s l := by
  by_cases hL : l = L
  · subst hL; exact hd.launch
  by_cases hR : l = R
  · subst hR; have := h.2.2; rw [hd.closed] at this; exact absurd this (by decide)
  by_cases ho : ownerOf s l = pid
  · obtain ⟨_, hlen, hk, _⟩ := hd.kd hl hL hR ho
    have e : s.readU64 (l + 80) = 744 := hlen ▸ h.2.1
    have w := hk.word (o := 0) (fun k hk => by simp [e] <;> omega) (by decide)
    simp only [FairPresale.word, UInt64.add_zero, UInt64.toNat_inj] at w
    exact ⟨ho, e, w ▸ h.2.2⟩
  · have := hd.fresh hl hL hR ho h.1 (by rw [h.2.1]; decide)
    rw [h.2.2] at this; exact absurd this (by decide)

/-- A launch other than `L` keeps its data (and is still a launch). -/
theorem Done.other (hd : Done pid as s s' L R tok back outL) {l : AccountView} (hl : l ∈ as)
    (h : IsLaunch adapter pid s l) (hL : l ≠ L) :
    l ≠ R ∧ IsLaunch adapter pid s' l ∧ Kd s s' l (fun i => i < 744) ∧ lamports s l ≤ lamports s' l := by
  have hR : l ≠ R := fun e => by
    have h1 := h.2.1; have h2 := hd.receipt.1.2.1; rw [e] at h1; rw [h1] at h2; exact absurd h2 (by decide)
  obtain ⟨o, hlen, hk, m⟩ := hd.kd hl hL hR h.1
  have e : s.readU64 (l + 80) = 744 := h.2.1
  have hk' : Kd s s' l (fun i => i < 744) := fun i hi => hk i ⟨by rw [e]; exact hi, by omega⟩
  have w := hk'.word (o := 0) (fun k hk => by kdt) (by decide)
  simp only [FairPresale.word, UInt64.add_zero, UInt64.toNat_inj] at w
  exact ⟨hR, ⟨o, hlen.trans e, w.trans h.2.2⟩, hk', m⟩

/-- Every launch of the run keeps its bytes outside the counters. -/
theorem Done.kdLaunch (hd : Done pid as s s' L R tok back outL) {l : AccountView} (hl : l ∈ as)
    (h : IsLaunch adapter pid s l) : Kd s s' l NotCtr := by
  by_cases hL : l = L
  · subst hL; exact hd.dataL
  · exact fun i hi => (hd.other hl h hL).2.2.1 i hi.1

theorem Done.state (hd : Done pid as s s' L R tok back outL) {l : AccountView} (hl : l ∈ as)
    (h : IsLaunch adapter pid s l) : byte s' l lState = byte s l lState :=
  (hd.kdLaunch hl h).byte (by decide)

theorem Done.teamClaimed (hd : Done pid as s s' L R tok back outL) {l : AccountView} (hl : l ∈ as)
    (h : IsLaunch adapter pid s l) : word s' l lTeamClaimed = word s l lTeamClaimed :=
  (hd.kdLaunch hl h).word (fun k hk => by kdt) (by decide)

theorem Done.word (hd : Done pid as s s' L R tok back outL) {l : AccountView} (hl : l ∈ as)
    (h : IsLaunch adapter pid s l) {o : UInt64} (ho : ∀ k < 8, NotCtr (o.toNat + k)) (hs : o.toNat < 2 ^ 32) :
    FairPresale.word s' l o = FairPresale.word s l o :=
  (hd.kdLaunch hl h).word ho hs

/-! ## Receipts -/

theorem Done.notReceiptR (hd : Done pid as s s' L R tok back outL) : ¬ IsReceipt adapter pid s' R := fun h => by
  have := h.2.2; rw [hd.closed] at this; exact absurd this (by decide)

/-- A receipt other than `R` is a receipt after the run exactly when it was one before, with the same data. -/
theorem Done.receipt_iff (hd : Done pid as s s' L R tok back outL) {r : AccountView} (hr : r ∈ as) (hR : r ≠ R) :
    (IsReceipt adapter pid s r ↔ IsReceipt adapter pid s' r) ∧
    (IsReceipt adapter pid s r → Kd s s' r (fun i => i < 80)) := by
  by_cases hL : r = L
  · subst hL
    have h1 : ¬ IsReceipt adapter pid s r := fun h => absurd (h.2.1.symm.trans hd.launch.2.1) (by decide)
    have h2 : ¬ IsReceipt adapter pid s' r := fun h => absurd (h.2.1.symm.trans hd.lenL) (by decide)
    exact ⟨iff_of_false h1 h2, fun h => absurd h h1⟩
  by_cases ho : ownerOf s r = pid
  · obtain ⟨o, hlen, hk, _⟩ := hd.kd hr hL hR ho
    have kd : s.readU64 (r + 80) = 80 → Kd s s' r (fun i => i < 80) := fun e i hi =>
      hk i ⟨by rw [e]; exact hi, by omega⟩
    have mag : s.readU64 (r + 80) = 80 → s'.readU64 (r + 88) = s.readU64 (r + 88) := fun e => by
      have w := (kd e).word (o := 0) (fun k hk => by kdt) (by decide)
      simpa [FairPresale.word, UInt64.toNat_inj] using w
    refine ⟨⟨fun h => ⟨o, hlen.trans h.2.1, (mag h.2.1).trans h.2.2⟩, fun h => ?_⟩, fun h => kd h.2.1⟩
    have e : s.readU64 (r + 80) = 80 := hlen ▸ h.2.1
    exact ⟨ho, e, (mag e).symm.trans h.2.2⟩
  · refine ⟨iff_of_false (fun h => ho h.1) (fun h => ?_), fun h => absurd h.1 ho⟩
    have := hd.fresh hr hL hR ho h.1 (by rw [h.2.1]; decide)
    rw [h.2.2] at this; exact absurd this (by decide)

/-! ## Counters -/

theorem Done.fin_iff (hd : Done pid as s s' L R tok back outL) {l : AccountView} (hl : l ∈ as)
    (h : IsLaunch adapter pid s l) : Finalized adapter s' l ↔ Finalized adapter s l := by
  have e : byte s' l adapter.stateAt = byte s l adapter.stateAt := hd.state hl h
  exact ⟨fun h' => e.symm.trans h', fun h' => e.trans h'⟩

theorem Done.raised (hd : Done pid as s s' L R tok back outL) {l : AccountView} (hl : l ∈ as)
    (h : IsLaunch adapter pid s l) : raisedOf adapter s' l = raisedOf adapter s l :=
  hd.word hl h (o := lRaised) (fun k hk => by kdt) (by decide)

theorem Done.used (hd : Done pid as s s' L R tok back outL) {l : AccountView} (hl : l ∈ as)
    (h : IsLaunch adapter pid s l) : usedRec adapter s' l = usedRec adapter s l :=
  hd.word hl h (o := lUsed) (fun k hk => by kdt) (by decide)

theorem ite_fin {s s' : SvmState} {l : AccountView} {a b : Nat} (hF : Finalized adapter s' l ↔ Finalized adapter s l)
    (e : a = b) : (if Finalized adapter s' l then a else 0) = (if Finalized adapter s l then b else 0) := by
  by_cases hf : Finalized adapter s l
  · rw [ite_eq_left (hF.mpr hf), ite_eq_left hf, e]
  · rw [ite_eq_right (mt hF.mp hf), ite_eq_right hf]

theorem Done.owedOf_L (hd : Done pid as s s' L R tok back outL) :
    owedOf adapter s' L + back = owedOf adapter s L := by
  have hp : paidBackOf adapter s' L = paidBackOf adapter s L + back := hd.paid
  have hi := ite_fin (hd.fin_iff hd.memL hd.launch) (hd.used hd.memL hd.launch)
  have cap : FairPresale.word s L adapter.paidBackAt + back ≤
      raisedOf adapter s L - (if Finalized adapter s L then usedRec adapter s L else 0) := hd.cap
  unfold owedOf
  rw [hd.raised hd.memL hd.launch, hp, hi]
  unfold paidBackOf at *
  omega

theorem Done.owedOf_other (hd : Done pid as s s' L R tok back outL) {l : AccountView} (hl : l ∈ as)
    (h : IsLaunch adapter pid s l) (hL : l ≠ L) : owedOf adapter s' l = owedOf adapter s l := by
  have kd := (hd.other hl h hL).2.2.1
  have hp : paidBackOf adapter s' l = paidBackOf adapter s l := kd.word (o := lPaidBack) (fun k hk => by kdt) (by decide)
  unfold owedOf
  rw [hd.raised hl h, hp, ite_fin (hd.fin_iff hl h) (hd.used hl h)]

theorem owedTo_congr {s s' : SvmState} {l r : AccountView} (hF : Finalized adapter s' l ↔ Finalized adapter s l)
    (h1 : raisedOf adapter s' l = raisedOf adapter s l) (h2 : usedRec adapter s' l = usedRec adapter s l)
    (h3 : FairPresale.word s' r adapter.rAmountAt = FairPresale.word s r adapter.rAmountAt) :
    owedTo adapter s' l r = owedTo adapter s l r := by
  unfold owedTo
  rw [h1, h2, h3]
  by_cases hf : Finalized adapter s l
  · rw [ite_eq_left (hF.mpr hf), ite_eq_left hf]
  · rw [ite_eq_right (mt hF.mp hf), ite_eq_right hf]

/-! ## The slots -/

theorem Done.f1 (hd : Done pid as s s' L R tok back outL) (K : Consts) : F1.Body K adapter pid s s' as := by
  refine ⟨fun l hl h1 h2 => absurd (hd.launch_of hl h2) h1, fun l hl h => ⟨?_, ?_⟩⟩
  · by_cases hL : l = L
    · subst hL; exact hd.isLaunchL
    · exact (hd.other hl h hL).2.1
  · have kd := hd.kdLaunch hl h
    intro r hr i hi
    have hi' := UInt64.lt_iff_toNat_lt.mp hi
    simp only [adapter, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact kd.byte (by simp only [UInt64.toNat_add] at hi' ⊢; simp at hi' ⊢; omega)

/-- The receipt a run closes is `R`, of `L`. -/
theorem Done.closes (hd : Done pid as s s' L R tok back outL) {l r : AccountView} (hl : l ∈ as) (hr : r ∈ as)
    (hrec : ReceiptOf adapter pid s l r) (hc : ¬ IsReceipt adapter pid s' r) : l = L ∧ r = R := by
  have hrR : r = R := Classical.byContradiction fun hR => hc ((hd.receipt_iff hr hR).1.mp hrec.1)
  subst hrR
  exact ⟨hd.distinct l hl L hd.memL (hrec.2.symm.trans hd.receipt.2), rfl⟩

/-- F3's conclusion for the launch `l` and its receipt `r`. -/
def F3At (s s' : SvmState) (as : List AccountView) (l r : AccountView) : Prop :=
    let n := FairPresale.word s r adapter.rAmountAt
    let tok := tokensFor n (FairPresale.word s l adapter.presaleAt) (raisedOf adapter s l)
    let back := backFor n (raisedOf adapter s l) (usedRec adapter s l)
    (∃ d ∈ as, tokenOwner s d = FairPresale.keyAt s r adapter.rOwnerAt ∧ tokenMint s d = FairPresale.keyAt s l adapter.mintAt ∧
      tokenAmount s' d = tokenAmount s d + tok) ∧
    (∃ v ∈ as, FairPresale.keyOf s v = FairPresale.keyAt s l adapter.vaultAt ∧ tokenAmount s' v + tok = tokenAmount s v) ∧
    (isSol adapter s l → ∃ o ∈ as, FairPresale.keyOf s o = FairPresale.keyAt s r adapter.rOwnerAt ∧
      lamports s' o = lamports s o + back + lamports s r) ∧
    (¬ isSol adapter s l → ∃ q ∈ as, tokenOwner s q = FairPresale.keyAt s r adapter.rOwnerAt ∧
      (∃ qv ∈ as, FairPresale.keyOf s qv = FairPresale.keyAt s l adapter.quoteVaultAt ∧ tokenMint s q = tokenMint s qv) ∧
      tokenAmount s' q = tokenAmount s q + back)

theorem Done.f3 (hd : Done pid as s s' L R tok back outL) (h3 : Finalized adapter s L → F3At s s' as L R) :
    F3.Body adapter pid s s' as := by
  intro l hl r hr _ hf hrec hc
  obtain ⟨rfl, rfl⟩ := hd.closes hl hr hrec hc
  exact h3 hf

theorem Done.noFinalize (hd : Done pid as s s' L R tok back outL) {l : AccountView} (hl : l ∈ as)
    (h : IsLaunch adapter pid s l) (hn : ¬ Finalized adapter s l) (hf : Finalized adapter s' l) : False :=
  hn ((hd.fin_iff hl h).mp hf)

theorem Done.f4 (hd : Done pid as s s' L R tok back outL) (K : Consts) : F4.Body K adapter pid s s' as :=
  fun _ hl h hn hf => (hd.noFinalize hl h hn hf).elim

theorem Done.f5 (hd : Done pid as s s' L R tok back outL) (K : Consts) : F5.Body K adapter pid s s' as :=
  fun _ hl h1 h2 => absurd (hd.launch_of hl h2) h1

theorem Done.f6 (hd : Done pid as s s' L R tok back outL) (K : Consts) (v : Key) (a b : UInt64) :
    F6.Body K adapter v a b pid s s' as :=
  fun _ hl h hn hf => (hd.noFinalize hl h hn hf).elim

theorem Done.f7amm (hd : Done pid as s s' L R tok back outL) (v : Key) (o : UInt64) : F7amm.Body adapter v o pid s s' as :=
  fun _ hl h hn hf => (hd.noFinalize hl h hn hf).elim

theorem Done.f7damm (hd : Done pid as s s' L R tok back outL) (v : Key) : F7damm.Body adapter v pid s s' as :=
  fun _ hl h hn hf => (hd.noFinalize hl h hn hf).elim

theorem Done.lpDone (hd : Done pid as s s' L R tok back outL) {l : AccountView} (hl : l ∈ as)
    (h : IsLaunch adapter pid s l) : byte s' l lLpDone = byte s l lLpDone :=
  (hd.kdLaunch hl h).byte (by decide)

theorem Done.f7cpmm (hd : Done pid as s s' L R tok back outL) (v a b : Key) (o : UInt64) :
    F7cpmm.Body adapter v a b o pid s s' as :=
  ⟨fun _ hl h hn hf => (hd.noFinalize hl h hn hf).elim,
   fun _ hl h _ h0 h1 => absurd ((hd.lpDone hl h).trans h0) h1,
   fun _ hl h _ _ => hd.lpDone hl h⟩

theorem Done.f8h (hd : Done pid as s s' L R tok back outL) : F8h.Body adapter pid s s' as := by
  intro l hl hy _ hpre
  have h := hd.launch_of hl hy
  have e1 : FairPresale.word s' l lRaised = FairPresale.word s l lRaised := hd.raised hl h
  have e2 : FairPresale.word s' l lHard = FairPresale.word s l lHard :=
    hd.word hl h (o := lHard) (fun k hk => by kdt) (by decide)
  have e3 : FairPresale.word s l lRaised ≤ FairPresale.word s l lHard := hpre h
  show FairPresale.word s' l lRaised ≤ FairPresale.word s' l lHard
  omega

theorem Done.f8f (hd : Done pid as s s' L R tok back outL) : F8f.Body adapter pid s s' as :=
  fun _ hl h hn hf => (hd.noFinalize hl h hn hf).elim

theorem Done.h1 (hd : Done pid as s s' L R tok back outL) (v : Key) (o : UInt64) : H1.Body adapter v o pid s s' as :=
  fun _ hl h hn hf => (hd.noFinalize hl h hn hf).elim

theorem Done.f8a (hd : Done pid as s s' L R tok back outL) (hs : isSol adapter s L → outL ≤ back)
    (hu : ¬ isSol adapter s L → back ≠ 0 → ∃ q ∈ as, FairPresale.keyOf s q = FairPresale.keyAt s L adapter.quoteVaultAt ∧
      tokenAmount s q ≤ tokenAmount s' q + back) : F8a.Body adapter pid s s' as := by
  intro l hl h _
  by_cases hL : l = L
  · subst hL
    have e := hd.owedOf_L
    refine ⟨fun hsol => by have := hd.lamL; have := hs hsol; omega, fun hsol hne => ?_⟩
    obtain ⟨q, hq, hk, hb⟩ := hu hsol (by omega)
    exact ⟨q, hq, hk, by omega⟩
  · have e := hd.owedOf_other hl h hL
    have m := (hd.other hl h hL).2.2.2
    exact ⟨fun _ => by omega, fun _ hne => absurd e hne⟩

theorem sum_split {α : Type} (rs : List α) (hn : rs.Nodup) (x : α) (hx : x ∈ rs) (f g : α → Nat)
    (hfg : ∀ r ∈ rs, r ≠ x → f r = g r) : (rs.map f).sum + g x = (rs.map g).sum + f x := by
  induction rs with
  | nil => exact absurd hx (List.not_mem_nil)
  | cons y ys ih =>
    rw [List.nodup_cons] at hn
    simp only [List.map_cons, List.sum_cons]
    by_cases hy : y = x
    · subst hy
      have : ys.map f = ys.map g := List.map_congr_left fun r hr =>
        hfg r (List.mem_cons_of_mem _ hr) (fun e => hn.1 (e ▸ hr))
      rw [this]; omega
    · have hx' : x ∈ ys := by
        rcases List.mem_cons.mp hx with e | e
        · exact absurd e.symm hy
        · exact e
      have := ih hn.2 hx' fun r hr => hfg r (List.mem_cons_of_mem _ hr)
      rw [hfg y List.mem_cons_self hy]; omega

/-- A receipt other than `R` is owed the same before and after. -/
theorem Done.term (hd : Done pid as s s' L R tok back outL) {l r : AccountView} (hl : l ∈ as)
    (h : IsLaunch adapter pid s l) (hr : r ∈ as) (hR : r ≠ R) :
    (if ReceiptOf adapter pid s l r then owedTo adapter s l r else 0) =
      (if ReceiptOf adapter pid s' l r then owedTo adapter s' l r else 0) := by
  obtain ⟨hiff, hkd⟩ := hd.receipt_iff hr hR
  by_cases hrc : IsReceipt adapter pid s r
  · have kd := hkd hrc
    have hk : FairPresale.keyAt s' r adapter.rLaunchAt = FairPresale.keyAt s r adapter.rLaunchAt :=
      kd.keyAt (fun k hk => by kdt) (by decide)
    have hiff' : ReceiptOf adapter pid s' l r ↔ ReceiptOf adapter pid s l r := by
      simp only [ReceiptOf]; rw [hk, hd.keyOf hl]; exact and_congr_left fun _ => hiff.symm
    by_cases h1 : ReceiptOf adapter pid s l r
    · rw [ite_eq_left h1, ite_eq_left (hiff'.mpr h1)]
      exact (owedTo_congr (hd.fin_iff hl h) (hd.raised hl h) (hd.used hl h)
        (kd.word (fun k hk => by kdt) (by decide))).symm
    · rw [ite_eq_right h1, ite_eq_right (mt hiff'.mp h1)]
  · rw [ite_eq_right (fun h1 => hrc h1.1), ite_eq_right (fun h1 => hrc (hiff.mpr h1.1))]

theorem Done.f8b (hd : Done pid as s s' L R tok back outL) : F8b.Body adapter pid s s' as := by
  intro l hl h _ _ rs hn hsub hall
  have hg : (if ReceiptOf adapter pid s' l R then owedTo adapter s' l R else 0) = 0 :=
    ite_eq_right fun h1 => hd.notReceiptR h1.1
  have hfg : ∀ r ∈ rs, r ≠ R → (if ReceiptOf adapter pid s l r then owedTo adapter s l r else 0) =
      (if ReceiptOf adapter pid s' l r then owedTo adapter s' l r else 0) := fun r hr hR =>
    hd.term hl h (hsub r hr) hR
  by_cases hL : l = L
  · subst hL
    have hR : R ∈ rs := hall R hd.memR (Or.inl hd.receipt)
    have hf : (if ReceiptOf adapter pid s l R then owedTo adapter s l R else 0) = back := by
      rw [ite_eq_left hd.receipt, hd.owed]
    have := sum_split rs hn R hR _ _ hfg
    rw [hg, hf] at this
    have e := hd.owedOf_L
    omega
  · have hf : (if ReceiptOf adapter pid s l R then owedTo adapter s l R else 0) = 0 :=
      ite_eq_right fun h1 => hL (hd.distinct l hl L hd.memL (h1.2.symm.trans hd.receipt.2))
    rw [hd.owedOf_other hl h hL, List.map_congr_left fun r hr => ?_]
    by_cases hR : r = R
    · subst hR; rw [hf, hg]
    · exact hfg r hr hR

theorem Done.f10 (hd : Done pid as s s' L R tok back outL) : F10.Body adapter pid s s' as := by
  refine ⟨fun l hl r hr h1 h2 => ?_, fun l hl h ha hr => ?_⟩
  · have hR : r ≠ R := fun e => hd.notReceiptR (e ▸ h2.1)
    have kd := (hd.receipt_iff hr hR).2 h1.1
    exact Nat.le_of_eq (kd.word (fun k hk => by kdt) (by decide)).symm
  · have e : byte s' l adapter.stateAt = byte s l adapter.stateAt := hd.state hl h
    rw [e, ha] at hr; exact absurd hr (by decide)

theorem Done.f12 (hd : Done pid as s s' L R tok back outL) : F12.Body adapter pid s s' as := by
  intro l hl h _ hne
  exact absurd (hd.teamClaimed hl h).symm hne

theorem Done.h2 (hd : Done pid as s s' L R tok back outL)
    (hv : tok ≠ 0 → Finalized adapter s L ∧ ∃ v ∈ as, FairPresale.keyOf s v = FairPresale.keyAt s L adapter.vaultAt ∧
      tokenAmount s' v + tok = tokenAmount s v) : H2.Body adapter pid s s' as := by
  intro l hl h _ _ hch
  have es : byte s' l adapter.stateAt = byte s l adapter.stateAt := hd.state hl h
  have et : FairPresale.word s' l adapter.teamClaimedAt = FairPresale.word s l adapter.teamClaimedAt :=
    hd.teamClaimed hl h
  by_cases hL : l = L
  · subst hL
    have ec : FairPresale.word s' l adapter.claimedAt = FairPresale.word s l adapter.claimedAt + tok := hd.claimed
    have ht : tok ≠ 0 := fun e => by rw [es, et, ec, e] at hch; simp at hch
    obtain ⟨hf, v, hv, hk, hb⟩ := hv ht
    refine ⟨v, hv, hk, ?_⟩
    have cap := hd.capTok ht
    have ep : FairPresale.word s' l adapter.presaleAt = FairPresale.word s l adapter.presaleAt :=
      hd.word hl h (fun k hk => by kdt) (by decide)
    have eT : FairPresale.word s' l adapter.teamTokensAt = FairPresale.word s l adapter.teamTokensAt :=
      hd.word hl h (fun k hk => by kdt) (by decide)
    have hf' : Finalized adapter s' l := (hd.fin_iff hl h).mpr hf
    have hna : ¬ byte s l adapter.stateAt = adapter.announcedState := fun e => absurd (e.symm.trans hf) (by decide)
    unfold owedTokens
    rw [ite_eq_right hna, ite_eq_left hf, ite_eq_right (es ▸ hna), ite_eq_left hf', ep, eT, et, ec]
    have : FairPresale.word s l adapter.claimedAt + tok ≤ FairPresale.word s l adapter.presaleAt := cap
    omega
  · have kd := (hd.other hl h hL).2.2.1
    have ec : FairPresale.word s' l adapter.claimedAt = FairPresale.word s l adapter.claimedAt :=
      kd.word (fun k hk => by kdt) (by decide)
    rw [es, ec, et] at hch; simp at hch


/-! ## C1 -/

/-- C1's body, given that the run leaves a vault of `L` it changes (an account not the program's: `L`'s vault, or a
USDC launch's quote vault) custodial and with the same holder. -/
theorem Done.c1 (hd : Done pid as s s' L R tok back outL)
    (hc : ∀ v ∈ as, ownerOf s v ≠ pid → (FairPresale.keyOf s v = FairPresale.keyAt s L lVault ∨
      (byte s L lQuote ≠ 0 ∧ FairPresale.keyOf s v = FairPresale.keyAt s L lQVault)) → Changed 165 s s' v →
      Custodial s' v ∧ tokenOwner s' v = tokenOwner s v) : C1.Body adapter pid s s' as := by
  intro l hl v hv hk
  refine ⟨fun h1 h2 => absurd (hd.launch_of hl h2) h1, fun h1 _ ho hch hcv => ?_⟩
  by_cases hL : l = L
  · rw [hL] at hk
    have ev : FairPresale.keyAt s' L lVault = FairPresale.keyAt s L lVault := hd.dataL.keyAt (fun k hk => by kdt) (by decide)
    have eq : FairPresale.keyAt s' L lQVault = FairPresale.keyAt s L lQVault :=
      hd.dataL.keyAt (fun k hk => by kdt) (by decide)
    have eb : byte s' L lQuote = byte s L lQuote := hd.dataL.byte (by kdt)
    refine hc v hv ho ?_ hcv
    rcases hk with k | ⟨q, k⟩
    · exact Or.inl (k.trans ev)
    · exact Or.inr ⟨fun e => q (eb.trans e), k.trans eq⟩
  · obtain ⟨i, hi, hne⟩ := hch
    have hi' : i < 744 := hi
    exact absurd ((hd.other hl h1 hL).2.2.1.byte (o := i.toUInt64) (by simp; omega)) hne

end

end LeanLaunch.Proofs.Claims
