import LeanLaunch.Proofs.Ix.AnnounceSlots

/-! Announce, Contribute (SOL, USDC), Reclaim, TeamClaim: every slot's body of every run (`AllSlots`). -/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale

namespace LeanLaunch.Proofs

section
variable {net : Net} {pid : Key} {s s' : SvmState} {as : List AccountView} {ix len pidp : UInt64}

/-- Announce, of either quote (`q`, with the quote vault and mint the USDC Announce takes as accounts 8 and 9). -/
theorem announce_all (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as) (hn : 8 ≤ as.length)
    (qv qm : AccountView) (hq : qv ∈ as ∧ qm ∈ as) (q : UInt8)
    (h : announce (acc as 0) (acc as 1) (acc as 2) (acc as 3) (acc as 4) (acc as 5) (acc as 6) (acc as 7) qv qm q
      net.notice net.window net.venue pidp ix s = .ok () s') :
    AllSlots net pid s s' as := by
  sorry

theorem contributeSol_all (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as) (hn : 4 ≤ as.length)
    (amount : UInt64) (h : contributeSol (acc as 0) (acc as 1) (acc as 2) (acc as 3) pidp amount s = .ok () s') :
    AllSlots net pid s s' as := by
  have hL := acc_mem' (as := as) (i := 0) (by omega)
  have hR := acc_mem' (as := as) (i := 1) (by omega)
  obtain ⟨hLl, hst, hq, hpb, amp, hRo, hRn, -, ⟨old, hold, hw⟩, htag, hkey, hra, hlam, hK⟩ :=
    contributeSol_eff hl hk hL hR h
  exact contribute_slots net hl.distinct hL hR hLl hst hpb amp hRo hRn hold hw htag hkey hra
    ⟨fun _ => hlam, fun hs => absurd hq hs⟩ hK

theorem contributeUsdc_all (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as)
    (hn : 7 ≤ as.length) (amount : UInt64)
    (h : contributeUsdc (acc as 0) (acc as 1) (acc as 2) (acc as 3) (acc as 4) (acc as 5) (acc as 6) pidp amount s =
      .ok () s') : AllSlots net pid s s' as := by
  have hL := acc_mem' (as := as) (i := 0) (by omega)
  have hR := acc_mem' (as := as) (i := 1) (by omega)
  have hQ := acc_mem' (as := as) (i := 4) (by omega)
  obtain ⟨hLl, hst, hq, hpb, amp, hRo, hRn, -, ⟨old, hold, hw⟩, htag, hkey, hra, hkq, htq, hK⟩ :=
    contributeUsdc_eff hl hk hL hR hQ h
  exact contribute_slots net hl.distinct hL hR hLl hst hpb amp hRo hRn hold hw htag hkey hra
    ⟨fun hs => absurd (hq.symm.trans hs) (by decide), fun _ => ⟨_, hQ, hkq, htq⟩⟩ hK

theorem reclaim_all (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as) (hn : 7 ≤ as.length)
    (h : reclaim (acc as 0) (acc as 1) (acc as 2) (acc as 3) (acc as 4) (acc as 5) (acc as 6) pidp s = .ok () s') :
    AllSlots net pid s s' as := by
  have hL := acc_mem' (as := as) (i := 0) (by omega)
  have hKm := acc_mem' (as := as) (i := 1) (by omega)
  obtain ⟨hLl, hst, hsg, hkk, htime, b7, hK⟩ := reclaim_eff hl hk hL h
  generalize acc as 0 = L at *
  have h8 : ∀ a, ∀ i < 8, ¬ (a = L ∧ i = 11) := fun _ _ _ h => by omega
  have st : ∀ l ∈ as, IsLaunch adapter pid s l → l ≠ L → byte s' l lState = byte s l lState := fun l hl hL e =>
    (hK l hl).byteL hL (by decide) (fun h => e h.1)
  have wd : ∀ l ∈ as, IsLaunch adapter pid s l → ∀ o : UInt64, 16 ≤ o.toNat → o.toNat + 8 ≤ 600 →
      word s' l o = word s l o := fun l hl hL o ho ho' =>
    (hK l hl).wordL hL ho' (fun j hj h => by omega)
  have nf : ∀ l ∈ as, IsLaunch adapter pid s l → (Finalized adapter s' l ↔ Finalized adapter s l) := by
    intro l hl hL
    by_cases e : l = L
    · subst e
      show byte s' l lState = FINALIZED ↔ byte s l lState = FINALIZED
      rw [b7, hst]; decide
    · show byte s' l lState = FINALIZED ↔ byte s l lState = FINALIZED
      rw [st l hl hL e]
  have q : ∀ l ∈ as, IsLaunch adapter pid s l → Quiet s s' l := fun l hl hL =>
    (hK l hl).quiet' hL (nf l hl hL) (fun i h => by omega)
  have still : ∀ r ∈ as, Still (pid := pid) s s' r := by
    intro r hr
    by_cases e : r = L
    · subst e; exact still_of_launch hLl ((hK r hr).len hLl.1)
    · exact (hK r hr).still (fun i hi h => e h.1)
  apply allSlots_of net
  · exact fun l hl hy => (hK l hl).launch_back (h8 l) hy
  · exact fun l hl hL hf => (nf l hl hL).mp hf
  · exact fun r hr hR => (hK r hr).receipt_fwd (h8 r) hR
  · exact fun l hl hL => ⟨(hK l hl).launch_fwd (h8 l) hL, (hK l hl).params hL (fun i h => Or.inr h.2)⟩
  · intro l hl hL _
    exact ⟨fun _ => by rw [(q l hl hL).owedOf]; have := (hK l hl).lamports hL.1; omega,
      fun _ hne => absurd (q l hl hL).owedOf hne⟩
  · intro l hl hL _ _ rs hnd hrs _
    exact f8b_quiet (q l hl hL) still rs hnd hrs
  · refine ⟨fun l _ r hr h1 _ => Nat.le_of_eq ((still r hr).2 h1.1).2.symm,
      fun l hl hL ha hr => ?_⟩
    by_cases e : l = L
    · subst e; exact ⟨⟨_, hKm, hkk, hsg⟩, htime⟩
    · exact absurd (ha.symm.trans ((st l hl hL e).symm.trans hr)) (by decide)
  · intro l hl hL _ hne
    exact absurd (wd l hl hL lTeamClaimed (by decide) (by decide)).symm hne
  · intro l hlm hla _ hnr hch
    by_cases e : l = L
    · subst e; exact absurd b7 hnr
    · exfalso
      rcases hch with c | c | c
      · exact c (st l hlm hla e)
      · exact c (wd l hlm hla lClaimed (by decide) (by decide))
      · exact c (wd l hlm hla lTeamClaimed (by decide) (by decide))

theorem teamClaim_all (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as) (hn : 6 ≤ as.length)
    (h : teamClaim (acc as 0) (acc as 1) (acc as 2) (acc as 3) (acc as 4) (acc as 5) pidp s = .ok () s') :
    AllSlots net pid s s' as := by
  have hL := acc_mem' (as := as) (i := 0) (by omega)
  have hT := acc_mem' (as := as) (i := 1) (by omega)
  have hV := acc_mem' (as := as) (i := 2) (by omega)
  obtain ⟨hLl, hst, hkv, hto, hle, hw, hV', hT', hK⟩ := teamClaim_eff hl hk hL hT hV h
  generalize acc as 0 = L at *
  have hX : ∀ a i, (a = L ∧ 304 ≤ i ∧ i < 312) → 304 ≤ i ∧ i < 312 := fun _ _ h => h.2
  have h8 : ∀ a, ∀ i < 8, ¬ (a = L ∧ 304 ≤ i ∧ i < 312) := fun _ _ _ h => by omega
  -- every launch's state, claimed and team-claimed counters but `L`'s
  have st : ∀ l ∈ as, IsLaunch adapter pid s l → byte s' l lState = byte s l lState := fun l hl hL =>
    (hK l hl).byteL hL (by decide) (fun h => by have := hX _ _ h; have e : lState.toNat = 11 := rfl; omega)
  have wd : ∀ l ∈ as, IsLaunch adapter pid s l → ∀ o : UInt64, o.toNat + 8 ≤ 304 →
      word s' l o = word s l o := fun l hl hL o ho =>
    (hK l hl).wordL hL (by omega) (fun j hj h => by have := hX _ _ h; omega)
  have tc : ∀ l ∈ as, IsLaunch adapter pid s l → l ≠ L → word s' l lTeamClaimed = word s l lTeamClaimed :=
    fun l hl hL e => (hK l hl).wordL hL (by decide) (fun j hj h => e h.1)
  apply allSlots_of net
  · exact fun l hl hy => (hK l hl).launch_back (h8 l) hy
  · intro l hl hL hf
    show byte s l lState = FINALIZED; rw [← st l hl hL]; exact hf
  · exact fun r hr hR => (hK r hr).receipt_fwd (h8 r) hR
  · exact fun l hl hL => ⟨(hK l hl).launch_fwd (h8 l) hL, (hK l hl).params hL (fun i h => Or.inl (by omega))⟩
  · intro l hl hL _
    have q := (hK l hl).quiet hL (fun i h => by omega)
    exact ⟨fun _ => by rw [q.owedOf]; have := (hK l hl).lamports hL.1; omega, fun _ hne => absurd q.owedOf hne⟩
  · intro l hl hL _ _ rs hnd hrs _
    exact f8b_quiet ((hK l hl).quiet hL (fun i h => by omega)) (fun r hr => (hK r hr).still (fun i hi h => by omega))
      rs hnd hrs
  · refine ⟨fun l _ r hr h1 _ => Nat.le_of_eq ((hK r hr).still (fun i hi h => by omega) |>.2 h1.1).2.symm,
      fun l hl hL ha hr => ?_⟩
    have e := st l hl hL
    exact absurd (ha.symm.trans (e.symm.trans hr)) (by decide)
  · intro l hl hL _ hne
    by_cases e : l = L
    · subst e
      exact ⟨hst, hw, hw ▸ hle, ⟨_, hT, hto, hT'⟩, ⟨_, hV, hkv, hV'⟩⟩
    · exact absurd (tc l hl hL e).symm hne
  · have H2L : ∃ v ∈ as, keyOf s v = keyAt s L adapter.vaultAt ∧
        tokenAmount s v + owedTokens adapter s' L ≤ tokenAmount s' v + owedTokens adapter s L := by
      refine ⟨_, hV, hkv, ?_⟩
      have hs1 : byte s' L lState = FINALIZED := (st L hL hLl).trans hst
      have hP := wd L hL hLl lPresale (by decide)
      have hTm := wd L hL hLl lTeamAmt (by decide)
      have hC := wd L hL hLl lClaimed (by decide)
      have hv := vestedAt_le (word s L lTeamAmt) (word s L lOpened) (word s L lVest) s.unixTimestamp.toNat
      unfold owedTokens Finalized
      show _ + (if byte s' L lState = ANNOUNCED then _ else if byte s' L lState = FINALIZED then
        (word s' L lPresale - word s' L lClaimed) + (word s' L lTeamAmt - word s' L lTeamClaimed) else 0) ≤
        _ + (if byte s L lState = ANNOUNCED then _ else if byte s L lState = FINALIZED then
        (word s L lPresale - word s L lClaimed) + (word s L lTeamAmt - word s L lTeamClaimed) else 0)
      rw [hs1, hst, hP, hTm, hC]
      simp only [show (FINALIZED : UInt8) ≠ ANNOUNCED by decide, ite_false, ite_true]
      omega
    intro l hlm hla _ _ hch
    by_cases e : l = L
    · subst e; exact H2L
    · exfalso
      rcases hch with c | c | c
      · exact c (st l hlm hla)
      · exact c (wd l hlm hla lClaimed (by decide))
      · exact c (tc l hlm hla e)

end

end LeanLaunch.Proofs
