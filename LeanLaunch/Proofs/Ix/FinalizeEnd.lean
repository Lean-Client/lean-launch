import LeanLaunch.Proofs.Ix.FinalizeFrame

/-! The end of every Finalize (`finalizeEnd`): its frame, and what its measurements found, in numbers. -/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale

namespace LeanLaunch.Proofs.Fin

/-! ## The measurements, in numbers -/

theorem m_vault {v0 v1 pt tok vT : UInt64} (e : vT.toNat = v0.toNat - v1.toNat) (le : v1.toNat ≤ v0.toNat)
    (h1 : decide (pt ≤ vT) = true) (h2 : (decide (vT - pt ≤ tok) && decide (tok - (vT - pt) ≤ dust tok)) = true) :
    v1.toNat ≤ v0.toNat ∧ pt.toNat ≤ v0.toNat - v1.toNat ∧ v0.toNat - v1.toNat - pt.toNat ≤ tok.toNat ∧
      tok.toNat - (v0.toNat - v1.toNat - pt.toNat) ≤ tok.toNat / 100000 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  obtain ⟨h2, h3⟩ := h2
  have a1 := UInt64.le_iff_toNat_le.mp h1
  have e2 : (vT - pt).toNat = vT.toNat - pt.toNat := UInt64.toNat_sub_of_le _ _ h1
  have a2 := UInt64.le_iff_toNat_le.mp h2
  have a3 := UInt64.le_iff_toNat_le.mp h3
  have e3 : (tok - (vT - pt)).toNat = tok.toNat - (vT - pt).toNat := UInt64.toNat_sub_of_le _ _ h2
  simp only [dust, UInt64.toNat_div, e3, e2, UInt64.reduceToNat] at a2 a3
  omega

theorem m_purse {p0 p1 used pPaid cap : UInt64} (e : pPaid.toNat = p0.toNat - p1.toNat) (le : p1.toNat ≤ p0.toNat)
    (h : (decide (pPaid ≤ used) && decide (used - pPaid ≤ cap)) = true) :
    p1.toNat ≤ p0.toNat ∧ p0.toNat - p1.toNat ≤ used.toNat ∧ used.toNat - (p0.toNat - p1.toNat) ≤ cap.toNat := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have a1 := UInt64.le_iff_toNat_le.mp h1
  have a2 := UInt64.le_iff_toNat_le.mp h2
  rw [UInt64.toNat_sub_of_le _ _ h1] at a2
  omega

theorem m_rose {x x0 n : UInt64} (h : rose x x0 n = true) : x.toNat = x0.toNat + n.toNat := by
  simp only [rose, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  have := congrArg UInt64.toNat h2
  rw [UInt64.toNat_sub_of_le _ _ h1] at this
  have := UInt64.le_iff_toNat_le.mp h1
  omega

theorem m_rose2 {x x0 n y y0 m : UInt64} (h : (rose x x0 n && rose y y0 m) = true) :
    x.toNat = x0.toNat + n.toNat ∧ y.toNat = y0.toNat + m.toNat := by
  simp only [Bool.and_eq_true] at h
  exact ⟨m_rose h.1, m_rose h.2⟩

/-- What the end of a Finalize measured: started at `t` (the record written), ended at `t'`; `left` is what the venue
left of a SOL offer (0 for USDC). -/
def EndFacts (a : FinAccs) (p : ProtoAccs) (o : Offer) (left : UInt64) (t t' : SvmState) : Prop :=
  let d := a.launch.dataPtr
  let used := t.readU64 (d + lUsed)
  let dec := !decide (Kit.key t (d + lProto) = (0, 0, 0, 0))
  let pt : UInt64 := if dec = true then t.readU64 (d + lProtoTok) else 0
  let q0 := t.readU8 (d + lQuote) == 0
  let v1 := t'.readU64 (a.vault + 88 + 64)
  let p1 := if q0 = true then t'.readU64 (a.launch + 72) else t'.readU64 (a.quoteSrc + 88 + 64)
  let cap : UInt64 := if q0 = true then 0 else dust o.quote
  ((tokenOwner t' a.vault = keyOf t' a.auth ∧ Custodial t' a.vault) ∧
    (q0 = false → tokenOwner t' a.quoteSrc = keyOf t' a.auth ∧ Custodial t' a.quoteSrc)) ∧
  (v1.toNat ≤ o.vault0.toNat ∧ pt.toNat ≤ o.vault0.toNat - v1.toNat ∧
    o.vault0.toNat - v1.toNat - pt.toNat ≤ o.tokens.toNat ∧
    o.tokens.toNat - (o.vault0.toNat - v1.toNat - pt.toNat) ≤ o.tokens.toNat / 100000) ∧
  (p1.toNat ≤ o.purse0.toNat ∧ o.purse0.toNat - p1.toNat ≤ used.toNat ∧
    used.toNat - (o.purse0.toNat - p1.toNat) ≤ cap.toNat) ∧
  (if q0 = true then t'.readU64 (a.treasury + 72) else t'.readU64 (a.treasury + 88 + 64)).toNat =
    o.treasury0.toNat + (treasuryCut used).toNat ∧
  (if q0 = true then t'.readU64 (a.buyback + 72) else t'.readU64 (a.buyback + 88 + 64)).toNat =
    o.buyback0.toNat + (buybackCut used + if q0 = true then left else 0).toNat ∧
  (dec = true → (t'.readU64 (p.tok + 88 + 64)).toNat = o.ptok0.toNat + (t.readU64 (d + lProtoTok)).toNat ∧
    (if q0 = true then t'.readU64 (p.dest + 72) else t'.readU64 (p.quote + 88 + 64)).toNat =
      o.pquote0.toNat + o.proto.toNat ∧
    ((!t'.readU8 (d + lMintMode) == 0) = true →
      t'.readU32 (a.mint + 88 + 0) = 1 ∧ Kit.key t' (a.mint.dataPtr + 4) = Kit.key t' (d + lDest)))

variable {pid : Key} {as : List AccountView} {s0 : SvmState}

set_option maxHeartbeats 2000000 in
theorem finalizeEnd_ok {a : FinAccs} {p : ProtoAccs} {o : Offer} {left : UInt64} {t0 t t' : SvmState} {R : Nat}
    (hc : Ctx as s0) (hI : Inv pid as a.launch s0 t0 R t) (hR : 100000 ≤ R)
    (hL : a.launch ∈ as) (hD : p.dest ∈ as) (hT : a.treasury ∈ as) (hB : a.buyback ∈ as)
    (h : finalizeEnd a p o left t = .ok () t') :
    Inv pid as a.launch s0 t0 (R - 100000) t' ∧ EndFacts a p o left t t' := by
  unfold finalizeEnd at h
  iterate 5 fstep
  unfold EndFacts
  cases hq : (t.readU8 (a.launch.dataPtr + lQuote) == 0) <;>
    cases hd : (!decide (Kit.key t (a.launch.dataPtr + lProto) = (0, 0, 0, 0))) <;>
    simp only [hq, hd, bne, Bool.not_false, Bool.not_true, ite_true, ite_false, Bool.false_eq_true, jp_unit]
      at h ⊢ <;>
    (repeat (any_goals fstep))
  all_goals refine ⟨Inv.weaken (by omega) hI, ⟨by assumption, fun hx => by first | exact absurd hx (by decide) | assumption⟩, m_vault ‹_› ‹_› ‹_› ‹_›, m_purse ‹_› ‹_› ‹_›, (m_rose2 ‹_›).1,
    (m_rose2 ‹_›).2, ?_⟩
  all_goals first
    | exact fun h => h.elim
    | exact fun _ => ⟨m_rose ‹_›, m_rose ‹_›, fun _ => ⟨beq_iff_eq.mp ‹_›, of_decide_eq_true ‹_›⟩⟩
    | exact fun _ => ⟨m_rose ‹_›, m_rose ‹_›, fun hm => absurd hm ‹_›⟩

end LeanLaunch.Proofs.Fin
