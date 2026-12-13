import LeanLaunch.Proofs.Ix.V5Dispatch
import LeanLaunch.Proofs.Ix.ClaimsSlots

/-!
# What a Finalize does to the slots: the frame

`FD` says, in the standard's words, what every Finalize run does to the accounts of the run: the launch `L` goes
from announced to finalized, records `used`, and keeps the frozen terms of its record; every other account the
program owns keeps its data, and no account becomes a launch or a receipt. The slots that speak of other accounts
follow (`Shared.f1` …); the ones that speak of `L` reduce to `L` (`FD.only`).
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale
open LeanLaunch.Proofs.Claims (Kd Kd.word Kd.byte Kd.keyAt readU64_zero ite_fin owedTo_congr)

namespace LeanLaunch.Proofs.Fin

/-- The launch's record bytes a Finalize leaves: all but the state (11), `used` and `opened` (272–287), the pool
(320–351) and LP fields (708–743). -/
abbrev NotW (i : Nat) : Prop := i < 708 ∧ i ≠ 11 ∧ ¬ (272 ≤ i ∧ i < 288) ∧ ¬ (320 ≤ i ∧ i < 352)

macro "nwt" : tactic => `(tactic| (simp [NotW, lState, lTeamClaimed, lRaised, lUsed, lPresale, lPaidBack, lClaimed,
  lQuote, lVault, lQVault, lMint, lOpen, lTeamAmt, lPool, lProtoTok, lPoolBps, lProto, lDest, lElfHash, lMintMode,
  lLpMode, lHard, lSoft, lEnd, lStart, lDeadline, lLauncher, lTeam, lOpened, rLaunch, rOwner, rAmount, adapter] <;>
  omega))

structure Shared (pid : Key) (as : List AccountView) (s s' : SvmState) (L : AccountView) : Prop where
  memL : L ∈ as
  placedL : L.toNat + 2 ^ 24 < 2 ^ 64
  launch : IsLaunch adapter pid s L
  distinct : ∀ a ∈ as, ∀ b ∈ as, keyOf s a = keyOf s b → a = b
  glob : Glob pid as L s s'
  fin' : byte s' L lState = FINALIZED

structure FD (pid : Key) (as : List AccountView) (s s' : SvmState) (L : AccountView) : Prop
    extends Shared pid as s s' L where
  ann : byte s L lState = ANNOUNCED
  used' : word s' L lUsed = usedOf (raisedOf adapter s L) (hardOf adapter s L)
  paid0 : paidBackOf adapter s L = 0

section
variable {pid : Key} {as : List AccountView} {s s' : SvmState} {L : AccountView}

theorem Shared.kdL (D : Shared pid as s s' L) : Kd s s' L NotW := fun i hi => by
  have := D.glob.ldata i hi.1 (by
    unfold WrAt
    rw [Kit.add_toNat (by rw [Kit.add_toNat (by have := D.placedL; simp; omega)]; simp; have := D.placedL; omega),
      Kit.add_toNat (by have := D.placedL; simp; omega)]
    simp only [UInt64.reduceToNat]; omega)
  exact this

theorem Shared.kd (D : Shared pid as s s' L) {a : AccountView} (ha : a ∈ as) (hL : a ≠ L) (ho : ownerOf s a = pid) :
    ownerOf s' a = pid ∧ s'.readU64 (a + 80) = s.readU64 (a + 80) ∧ Kd s s' a (fun i => i < dataLen s a) ∧
    lamports s a ≤ lamports s' a := by
  obtain ⟨o, l, d, m⟩ := D.glob.other a ha hL ho
  refine ⟨o, UInt64.toNat_inj.mp l, fun i hi => d i hi, m⟩

theorem Shared.fresh (D : Shared pid as s s' L) {a : AccountView} (ha : a ∈ as) (hL : a ≠ L) (hn : ownerOf s a ≠ pid)
    (ho : ownerOf s' a = pid) (hlen : 8 ≤ (s'.readU64 (a + 80)).toNat) : s'.readU64 (a + 88) = 0 :=
  readU64_zero fun k hk => by
    have hk' := UInt64.lt_iff_toNat_lt.mp hk
    have := D.glob.fresh a ha hL hn ho k (UInt64.lt_iff_toNat_lt.mpr (by simp at hk'; omega)) (by simp at hk'; omega)
    exact this

theorem Shared.keyOf (D : Shared pid as s s' L) {a : AccountView} (ha : a ∈ as) : FairPresale.keyOf s' a = FairPresale.keyOf s a :=
  D.glob.keys a ha

theorem Shared.isLaunchL (D : Shared pid as s s' L) : IsLaunch adapter pid s' L :=
  ⟨D.glob.lown, D.glob.llen, by
    have w := D.kdL.word (o := 0) (fun k hk => by nwt) (by decide)
    simp only [FairPresale.word, UInt64.toNat_inj] at w
    rw [show s'.readU64 (L + 88) = s.readU64 (L + 88) by simpa using w]; exact D.launch.2.2⟩

theorem Shared.launch_of (D : Shared pid as s s' L) {l : AccountView} (hl : l ∈ as) (h : IsLaunch adapter pid s' l) :
    IsLaunch adapter pid s l := by
  by_cases hL : l = L
  · subst hL; exact D.launch
  by_cases ho : ownerOf s l = pid
  · obtain ⟨_, hlen, hk, _⟩ := D.kd hl hL ho
    have e : s.readU64 (l + 80) = 744 := hlen ▸ h.2.1
    have w := hk.word (o := 0) (fun k _ => by simp [dataLen, e]; omega) (by decide)
    simp only [FairPresale.word, UInt64.add_zero, UInt64.toNat_inj] at w
    exact ⟨ho, e, w ▸ h.2.2⟩
  · have := D.fresh hl hL ho h.1 (by rw [h.2.1]; decide)
    rw [h.2.2] at this; exact absurd this (by decide)

theorem Shared.other (D : Shared pid as s s' L) {l : AccountView} (hl : l ∈ as) (h : IsLaunch adapter pid s l) (hL : l ≠ L) :
    IsLaunch adapter pid s' l ∧ Kd s s' l (fun i => i < 744) ∧ lamports s l ≤ lamports s' l := by
  obtain ⟨o, hlen, hk, m⟩ := D.kd hl hL h.1
  have e : s.readU64 (l + 80) = 744 := h.2.1
  have hk' : Kd s s' l (fun i => i < 744) := fun i hi => hk i (by unfold dataLen; rw [e]; exact hi)
  have w := hk'.word (o := 0) (fun k _ => by simp; omega) (by decide)
  simp only [FairPresale.word, UInt64.add_zero, UInt64.toNat_inj] at w
  exact ⟨⟨o, hlen.trans e, w.trans h.2.2⟩, hk', m⟩

/-- Every launch of the run keeps its record outside the bytes Finalize writes. -/
theorem Shared.kdLaunch (D : Shared pid as s s' L) {l : AccountView} (hl : l ∈ as) (h : IsLaunch adapter pid s l) :
    Kd s s' l NotW := by
  by_cases hL : l = L
  · subst hL; exact D.kdL
  · exact fun i hi => (D.other hl h hL).2.1 i (by have := hi.1; omega)

theorem Shared.word (D : Shared pid as s s' L) {l : AccountView} (hl : l ∈ as) (h : IsLaunch adapter pid s l) {o : UInt64}
    (ho : ∀ k < 8, NotW (o.toNat + k)) (hs : o.toNat < 2 ^ 32) : FairPresale.word s' l o = FairPresale.word s l o :=
  (D.kdLaunch hl h).word ho hs

/-- A launch other than `L` keeps its whole record. -/
theorem Shared.wordO (D : Shared pid as s s' L) {l : AccountView} (hl : l ∈ as) (h : IsLaunch adapter pid s l) (hL : l ≠ L)
    {o : UInt64} (ho : o.toNat + 8 ≤ 744) : FairPresale.word s' l o = FairPresale.word s l o :=
  (D.other hl h hL).2.1.word (fun k hk => by omega) (by omega)

theorem Shared.stateO (D : Shared pid as s s' L) {l : AccountView} (hl : l ∈ as) (h : IsLaunch adapter pid s l) (hL : l ≠ L) :
    byte s' l lState = byte s l lState := (D.other hl h hL).2.1.byte (by decide)

theorem Shared.finIffO (D : Shared pid as s s' L) {l : AccountView} (hl : l ∈ as) (h : IsLaunch adapter pid s l)
    (hL : l ≠ L) : Finalized adapter s' l ↔ Finalized adapter s l := by
  have e : byte s' l adapter.stateAt = byte s l adapter.stateAt := D.stateO hl h hL
  simp only [Finalized]; rw [e]

theorem FD.notFin (D : FD pid as s s' L) : ¬ Finalized adapter s L := fun h => by
  have := D.ann; simp only [Finalized, adapter] at h; rw [this] at h; exact absurd h (by decide)

theorem Shared.fin'L (D : Shared pid as s s' L) : Finalized adapter s' L := D.fin'

/-- The only launch a Finalize finalizes is `L`. -/
theorem FD.only (D : FD pid as s s' L) {P : AccountView → Prop} (hP : P L) :
    ∀ l ∈ as, IsLaunch adapter pid s l → ¬ Finalized adapter s l → Finalized adapter s' l → P l := by
  intro l hl h hn hf
  by_cases hL : l = L
  · subst hL; exact hP
  · exact absurd ((D.finIffO hl h hL).mp hf) hn

theorem Shared.receipt_iff (D : Shared pid as s s' L) {r : AccountView} (hr : r ∈ as) :
    (IsReceipt adapter pid s r ↔ IsReceipt adapter pid s' r) ∧
    (IsReceipt adapter pid s r → Kd s s' r (fun i => i < 80)) := by
  by_cases hL : r = L
  · subst hL
    have h1 : ¬ IsReceipt adapter pid s r := fun h => absurd (h.2.1.symm.trans D.launch.2.1) (by decide)
    have h2 : ¬ IsReceipt adapter pid s' r := fun h => absurd (h.2.1.symm.trans D.glob.llen) (by decide)
    exact ⟨iff_of_false h1 h2, fun h => absurd h h1⟩
  by_cases ho : ownerOf s r = pid
  · obtain ⟨o, hlen, hk, _⟩ := D.kd hr hL ho
    have kd : s.readU64 (r + 80) = 80 → Kd s s' r (fun i => i < 80) := fun e i hi =>
      hk i (by unfold dataLen; rw [e]; exact hi)
    have mag : s.readU64 (r + 80) = 80 → s'.readU64 (r + 88) = s.readU64 (r + 88) := fun e => by
      have w := (kd e).word (o := 0) (fun k _ => by simp; omega) (by decide)
      simpa [FairPresale.word, UInt64.toNat_inj] using w
    refine ⟨⟨fun h => ⟨o, hlen.trans h.2.1, (mag h.2.1).trans h.2.2⟩, fun h => ?_⟩, fun h => kd h.2.1⟩
    have e : s.readU64 (r + 80) = 80 := hlen ▸ h.2.1
    exact ⟨ho, e, (mag e).symm.trans h.2.2⟩
  · refine ⟨iff_of_false (fun h => ho h.1) (fun h => ?_), fun h => absurd h.1 ho⟩
    have := D.fresh hr hL ho h.1 (by rw [h.2.1]; decide)
    rw [h.2.2] at this; exact absurd this (by decide)

/-! ## The slots that speak of the frame -/

theorem Shared.f1 (D : Shared pid as s s' L) (K : Consts) : F1.Body K adapter pid s s' as := by
  refine ⟨fun l hl h1 h2 => absurd (D.launch_of hl h2) h1, fun l hl h => ⟨?_, ?_⟩⟩
  · by_cases hL : l = L
    · subst hL; exact D.isLaunchL
    · exact (D.other hl h hL).1
  · have kd := D.kdLaunch hl h
    intro r hr i hi
    have hi' := UInt64.lt_iff_toNat_lt.mp hi
    simp only [adapter, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact kd.byte (by simp only [UInt64.toNat_add] at hi' ⊢; simp at hi' ⊢; omega)

theorem Shared.f3 (D : Shared pid as s s' L) : F3.Body adapter pid s s' as := by
  intro l hl r hr _ _ hrec hc
  exact absurd ((D.receipt_iff hr).1.mp hrec.1) hc

theorem Shared.f5 (D : Shared pid as s s' L) (K : Consts) : F5.Body K adapter pid s s' as :=
  fun _ hl h1 h2 => absurd (D.launch_of hl h2) h1

theorem Shared.raisedO (D : Shared pid as s s' L) {l : AccountView} (hl : l ∈ as) (h : IsLaunch adapter pid s l) :
    raisedOf adapter s' l = raisedOf adapter s l := D.word hl h (o := lRaised) (fun k hk => by nwt) (by decide)

theorem Shared.paidO (D : Shared pid as s s' L) {l : AccountView} (hl : l ∈ as) (h : IsLaunch adapter pid s l) :
    paidBackOf adapter s' l = paidBackOf adapter s l := D.word hl h (o := lPaidBack) (fun k hk => by nwt) (by decide)

theorem Shared.owedO (D : Shared pid as s s' L) {l : AccountView} (hl : l ∈ as) (h : IsLaunch adapter pid s l) (hL : l ≠ L) :
    owedOf adapter s' l = owedOf adapter s l := by
  have hF := D.finIffO hl h hL
  unfold owedOf
  rw [D.raisedO hl h, D.paidO hl h, ite_fin hF (show usedRec adapter s' l = usedRec adapter s l from
    D.wordO hl h hL (o := lUsed) (by decide))]

theorem Shared.f8b_of (D : Shared pid as s s' L)
    (must : ∀ l ∈ as, IsLaunch adapter pid s l → (Finalized adapter s l ↔ Finalized adapter s' l) →
      usedRec adapter s' l = usedRec adapter s l) : F8b.Body adapter pid s s' as := by
  intro l hl h _ hF rs _ hsub _
  have hF' : Finalized adapter s' l ↔ Finalized adapter s l := hF.symm
  have used := must l hl h hF
  have owed : owedOf adapter s' l = owedOf adapter s l := by
    unfold owedOf; rw [D.raisedO hl h, D.paidO hl h, ite_fin hF' used]
  rw [owed, List.map_congr_left fun r hr => ?_]
  obtain ⟨hiff, hkd⟩ := D.receipt_iff (hsub r hr)
  by_cases hrc : IsReceipt adapter pid s r
  · have kd := hkd hrc
    have hk : FairPresale.keyAt s' r adapter.rLaunchAt = FairPresale.keyAt s r adapter.rLaunchAt :=
      kd.keyAt (fun k hk => by nwt) (by decide)
    have hiff' : ReceiptOf adapter pid s' l r ↔ ReceiptOf adapter pid s l r := by
      simp only [ReceiptOf]; rw [hk, D.keyOf hl]; exact and_congr_left fun _ => hiff.symm
    by_cases h1 : ReceiptOf adapter pid s l r
    · rw [ite_eq_left h1, ite_eq_left (hiff'.mpr h1)]
      exact (owedTo_congr hF' (D.raisedO hl h) used
        (kd.word (fun k hk => by nwt) (by decide))).symm
    · rw [ite_eq_right h1, ite_eq_right (mt hiff'.mp h1)]
  · rw [ite_eq_right (fun h1 => hrc h1.1), ite_eq_right (fun h1 => hrc (hiff.mpr h1.1))]

theorem FD.f8b (D : FD pid as s s' L) : F8b.Body adapter pid s s' as := by
  refine D.f8b_of ?_
  intro l hl h hF
  by_cases hL : l = L
  · subst hL; exact absurd (hF.mpr D.fin') D.notFin
  exact D.wordO hl h hL (o := lUsed) (by decide)

theorem Shared.f10 (D : Shared pid as s s' L) : F10.Body adapter pid s s' as := by
  refine ⟨fun l hl r hr h1 h2 => ?_, fun l hl h ha hr => ?_⟩
  · have kd := (D.receipt_iff hr).2 h1.1
    exact Nat.le_of_eq (kd.word (fun k hk => by nwt) (by decide)).symm
  · by_cases hL : l = L
    · subst hL; have := D.fin'; simp only [adapter] at hr; rw [this] at hr; exact absurd hr (by decide)
    · rw [show byte s' l adapter.stateAt = byte s l adapter.stateAt from D.stateO hl h hL, ha] at hr
      exact absurd hr (by decide)

theorem Shared.f12 (D : Shared pid as s s' L) : F12.Body adapter pid s s' as := by
  intro l hl h _ hne
  exact absurd (D.word hl h (o := lTeamClaimed) (fun k hk => by nwt) (by decide)).symm hne

/-- F8a, from what Finalize measured of `L`'s purse (F6's second and third parts). -/
theorem FD.f8a (D : FD pid as s s' L)
    (hs : isSol adapter s L → lamports s' L + usedOf (raisedOf adapter s L) (hardOf adapter s L) = lamports s L)
    (hu : ¬ isSol adapter s L → ∃ q ∈ as, FairPresale.keyOf s q = FairPresale.keyAt s L adapter.quoteVaultAt ∧
      tokenAmount s' q ≤ tokenAmount s q ∧
      tokenAmount s q - tokenAmount s' q ≤ usedOf (raisedOf adapter s L) (hardOf adapter s L)) :
    F8a.Body adapter pid s s' as := by
  intro l hl h _
  by_cases hL : l = L
  · subst hL
    have e1 : owedOf adapter s' l = raisedOf adapter s l - usedOf (raisedOf adapter s l) (hardOf adapter s l) := by
      unfold owedOf; rw [ite_eq_left D.fin'L, D.raisedO hl h, D.paidO hl h, D.paid0]
      unfold usedRec; rw [show FairPresale.word s' l adapter.usedAt = _ from D.used']; simp
    have e2 : owedOf adapter s l = raisedOf adapter s l := by
      unfold owedOf; rw [ite_eq_right D.notFin, D.paid0]; simp
    have hle : usedOf (raisedOf adapter s l) (hardOf adapter s l) ≤ raisedOf adapter s l := Nat.min_le_left _ _
    rw [e1, e2]
    refine ⟨fun hsol => by have := hs hsol; omega, fun hsol _ => ?_⟩
    obtain ⟨q, hq, hk, h1, h2⟩ := hu hsol
    exact ⟨q, hq, hk, by omega⟩
  · have e := D.owedO hl h hL
    have m := (D.other hl h hL).2.2
    exact ⟨fun _ => by omega, fun _ hne => absurd e hne⟩

/-- H2, from what Finalize measured of `L`'s vault (F6's first part). -/
theorem FD.h2 (D : FD pid as s s' L)
    (hv : ∃ v ∈ as, FairPresale.keyOf s v = FairPresale.keyAt s L adapter.vaultAt ∧
      tokenAmount s' v + (if Declared adapter s L then FairPresale.word s L adapter.protoTokensAt else 0) ≤
        tokenAmount s v ∧
      tokenAmount s v - tokenAmount s' v - (if Declared adapter s L then FairPresale.word s L adapter.protoTokensAt
        else 0) ≤ FairPresale.word s L adapter.poolTokensAt) : H2.Body adapter pid s s' as := by
  intro l hl h _ _ hch
  by_cases hL : l = L
  · subst hL
    obtain ⟨v, hvm, hk, h1, h2⟩ := hv
    refine ⟨v, hvm, hk, ?_⟩
    have ep : FairPresale.word s' l adapter.presaleAt = FairPresale.word s l adapter.presaleAt :=
      D.word hl h (fun k hk => by nwt) (by decide)
    have eT : FairPresale.word s' l adapter.teamTokensAt = FairPresale.word s l adapter.teamTokensAt :=
      D.word hl h (fun k hk => by nwt) (by decide)
    have hna : ¬ byte s' l adapter.stateAt = adapter.announcedState := fun e => by
      have := D.fin'; simp only [adapter] at e; rw [this] at e; exact absurd e (by decide)
    have ha : byte s l adapter.stateAt = adapter.announcedState := D.ann
    unfold owedTokens
    rw [ite_eq_right hna, ite_eq_left D.fin'L, ite_eq_left ha, ep, eT]
    have : (if Declared adapter s l then FairPresale.word s l adapter.protoTokensAt else 0) ≤
        FairPresale.word s l adapter.protoTokensAt := by split <;> omega
    omega
  · have es : byte s' l adapter.stateAt = byte s l adapter.stateAt := D.stateO hl h hL
    have ec : FairPresale.word s' l adapter.claimedAt = FairPresale.word s l adapter.claimedAt :=
      D.wordO hl h hL (o := lClaimed) (by decide)
    have et : FairPresale.word s' l adapter.teamClaimedAt = FairPresale.word s l adapter.teamClaimedAt :=
      D.wordO hl h hL (o := lTeamClaimed) (by decide)
    rw [es, ec, et] at hch; simp at hch

end

end LeanLaunch.Proofs.Fin
