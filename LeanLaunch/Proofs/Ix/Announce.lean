import LeanLaunch.Proofs.Ix.AnnounceA

/-! Announce, Contribute (SOL, USDC), Reclaim, TeamClaim: every slot's body of every run (`AllSlots`). -/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale

namespace LeanLaunch.Proofs

open LeanLaunch.Proofs.Ann

section
variable {net : Net} {pid : Key} {s s' : SvmState} {as : List AccountView} {ix len pidp : UInt64}

/-- Announce, of either quote (`q`, with the quote vault and mint the USDC Announce takes as accounts 8 and 9), and
the pinned protocol's program and data accounts `pp pd` (the launch's account when it pins none). The team recipient
(account 7) may be the launcher (account 1). -/
theorem announce_records (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as) (hn : 8 ≤ as.length)
    (qv qm pp pd cf : AccountView) (hq : qv ∈ as ∧ qm ∈ as) (hp : pp ∈ as ∧ pd ∈ as) (q : UInt8)
    (h : announce (acc as 0) (acc as 1) (acc as 2) (acc as 3) (acc as 4) (acc as 5) (acc as 6) (acc as 7) qv qm pp pd cf q
      net.notice net.window net.venue pidp ix s = .ok () s') :
    NFSlots net pid s s' as := by
  have hL := acc_mem' (as := as) (i := 0) (by omega)
  have hV := acc_mem' (as := as) (i := 3) (by omega)
  have hM := acc_mem' (as := as) (i := 4) (by omega)
  have hA := acc_mem' (as := as) (i := 5) (by omega)
  obtain ⟨hL0, hLs', hQb, hR0, -, hQV, F1L, F5L, init, hK⟩ := announce_eff hl hk hL hM hV hA hq.1 hp.1 hp.2 h
  generalize acc as 0 = L at *
  have hnL : ¬ IsLaunch adapter pid s L := fun h' => by
    have := h'.2.2; rw [hL0] at this; exact absurd this (by decide)
  have hnR : ¬ IsReceipt adapter pid s L := fun h' => by
    have := h'.2.2; rw [hL0] at this; exact absurd this (by decide)
  have hnR' : ¬ IsReceipt adapter pid s' L := fun h' => by
    have := h'.2.2; rw [hLs'.2.2] at this; exact absurd this (by decide)
  have kp : ∀ a ∈ as, a ≠ L → KeptX pid s s' a (fun _ => False) := fun a ha e =>
    (hK a ha).mono fun i hi => e hi.1
  have nl : ∀ l ∈ as, IsLaunch adapter pid s l → l ≠ L := fun l _ hl e => hnL (e ▸ hl)
  have st : ∀ l ∈ as, IsLaunch adapter pid s l → byte s' l lState = byte s l lState := fun l hl hL =>
    (kp l hl (nl l hl hL)).byteL hL (by decide) id
  have wd : ∀ l ∈ as, IsLaunch adapter pid s l → ∀ o : UInt64, o.toNat + 8 ≤ 744 → word s' l o = word s l o :=
    fun l hl hL o ho => (kp l hl (nl l hl hL)).wordL hL ho (fun _ _ h => h)
  have nf : ∀ l ∈ as, IsLaunch adapter pid s l → (Finalized adapter s' l ↔ Finalized adapter s l) := fun l hl hL => by
    show byte s' l lState = FINALIZED ↔ byte s l lState = FINALIZED
    rw [st l hl hL]
  have q : ∀ l ∈ as, IsLaunch adapter pid s l → Quiet s s' l := fun l hl hL =>
    (kp l hl (nl l hl hL)).quiet hL (fun _ h => absurd h id)
  have still : ∀ r ∈ as, Still (pid := pid) s s' r := fun r hr => by
    by_cases e : r = L
    · subst e; exact ⟨⟨fun h => absurd h hnR', fun h => absurd h hnR⟩, fun h => absurd h hnR⟩
    · exact (kp r hr e).still (fun _ _ h => h)
  refine ⟨?_, ?fresh, fun l hl hL => ⟨(kp l hl (nl l hl hL)).byteL hL (by decide) id, nf l hl hL⟩⟩
  case fresh =>
    intro l hl hn hy
    by_cases e : l = L
    · subst e; exact init
    · exact absurd ((kp l hl e).launch_back (fun _ _ h => h) hy) hn
  refine ⟨⟨fun l hl hn hy => ?_, fun l hl hL => ?_⟩, fun _ _ r hr _ _ hro hn => ?_, fun l hl hL hn hf => ?_,
    fun l hl hn hy => ?_, fun l hl hL hn hf => ?_, fun _ l hl hL hn hf => ?_,
    fun _ => ⟨fun l hl hL hn hf => ?_, fun l hl hL _ h0 h1 => ?_, fun l hl hL _ _ => ?_⟩, fun _ l hl hL hn hf => ?_,
    fun l hl hL _ => ?_, fun l hl hL _ _ rs hnd hrs _ => ?_, ⟨fun l _ r hr h1 _ => ?_, fun l hl hL ha hr => ?_⟩,
    fun l hl hL _ hne => ?_, fun l hl hL hn hf => ?_, fun l hl hL hn hf => ?_, fun l hl hL _ _ hch => ?_,
    fun l hlm v hv hkv => ⟨fun hn hy => ?_, fun hy _ _ hch _ => ?_⟩, fun l hl hy hf hpre => ?_⟩
  -- F1
  · by_cases e : l = L
    · subst e; exact F1L
    · exact absurd ((kp l hl e).launch_back (fun _ _ h => h) hy) hn
  · exact ⟨(kp l hl (nl l hl hL)).launch_fwd (fun _ _ h => h) hL,
      (kp l hl (nl l hl hL)).params hL (fun _ h => absurd h id)⟩
  -- F3
  · by_cases e : r = L
    · subst e; exact absurd hro.1 hnR
    · exact absurd ((kp r hr e).receipt_fwd (fun _ _ h => h) hro.1) hn
  -- F4
  · exact absurd ((nf l hl hL).mp hf) hn
  -- F5
  · by_cases e : l = L
    · subst e; exact ⟨_, hM, _, hV, _, hA, F5L⟩
    · exact absurd ((kp l hl e).launch_back (fun _ _ h => h) hy) hn
  -- F6, F7
  · exact absurd ((nf l hl hL).mp hf) hn
  · exact absurd ((nf l hl hL).mp hf) hn
  · exact absurd ((nf l hl hL).mp hf) hn
  · exact absurd (((kp l hl (nl l hl hL)).byteL hL (by decide) id).trans h0) h1
  · exact (kp l hl (nl l hl hL)).byteL hL (by decide) id
  · exact absurd ((nf l hl hL).mp hf) hn
  -- F8a, F8b
  · exact ⟨fun _ => by rw [(q l hl hL).owedOf]; have := (kp l hl (nl l hl hL)).lamports hL.1; omega,
      fun _ hne => absurd (q l hl hL).owedOf hne⟩
  · exact f8b_quiet (q l hl hL) still rs hnd hrs
  -- F10
  · exact Nat.le_of_eq ((still r hr).2 h1.1).2.symm
  · exact absurd (ha.symm.trans ((st l hl hL).symm.trans hr)) (by decide)
  -- F12
  · exact absurd (wd l hl hL lTeamClaimed (by decide)).symm hne
  -- F8f, H1
  · exact absurd ((nf l hl hL).mp hf) hn
  · exact absurd ((nf l hl hL).mp hf) hn
  -- H2
  · exfalso
    rcases hch with c | c | c
    · exact c (st l hl hL)
    · exact c (wd l hl hL lClaimed (by decide))
    · exact c (wd l hl hL lTeamClaimed (by decide))
  -- C1: the new launch's vaults, by their keys
  · by_cases e : l = L
    · rw [e] at hkv
      have hKA : keyOf s' (acc as 5) = keyOf s (acc as 5) := (hK _ hA).keyOf
      rcases hkv with k | ⟨nq, k⟩
      · rw [hl.distinct v hv _ hV (k.trans F5L.2.1.symm)]
        exact ⟨⟨F5L.2.2.2.2.2.2.2.1, F5L.2.2.2.2.2.2.2.2.1⟩, _, hA, F5L.2.2.2.2.2.1, F5L.2.2.2.2.2.2.1⟩
      · obtain ⟨k', o', c'⟩ := hQV (fun h0 => nq (hQb.trans h0))
        rw [hl.distinct v hv qv hq.1 (k.trans k'.symm)]
        exact ⟨c', _, hA, o'.trans hKA, F5L.2.2.2.2.2.2.1⟩
    · exact absurd ((kp l hlm e).launch_back (fun _ _ h => h) hy) hn
  · obtain ⟨i, hi, hne⟩ := hch
    have e6 : adapter.launchLen.toNat = 744 := rfl
    exact absurd ((kp l hlm (nl l hlm hy)).byteL hy (o := i.toUInt64) (by rw [tnu i (by omega)]; omega) id) hne
  -- F8h
  · by_cases e : l = L
    · subst e; show word s' l lRaised ≤ word s' l lHard; rw [hR0]; exact Nat.zero_le _
    · have hLl := (kp l hl e).launch_back (fun _ _ h => h) hy
      have e1 : word s' l lRaised = word s l lRaised := wd l hl hLl lRaised (by decide)
      have e2 : word s' l lHard = word s l lHard := wd l hl hLl lHard (by decide)
      have := hpre hLl
      show word s' l lRaised ≤ word s' l lHard; rw [e1, e2]; exact this

/-- Announce records its pool and LP terms (its data 196–304: the fill mode, how the LP leaves, DAMM v2's fee terms,
the LP's destination, CPMM's config) in the launch at 600–708, as they are (thirteen words and a 32-bit word). F1
(`adapter.params` holds 600–708) keeps them for ever after. -/
theorem announce_terms (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as) (hn : 8 ≤ as.length)
    (qv qm pp pd cf : AccountView) (hq : qv ∈ as ∧ qm ∈ as) (hp : pp ∈ as ∧ pd ∈ as) (q : UInt8)
    (h : announce (acc as 0) (acc as 1) (acc as 2) (acc as 3) (acc as 4) (acc as 5) (acc as 6) (acc as 7) qv qm pp pd cf q
      net.notice net.window net.venue pidp ix s = .ok () s') :
    (∀ o ∈ termWords, s'.readU64 (acc as 0 + 88 + (600 + o)) = s.readU64 (ix + (196 + o))) ∧
    s'.readU32 (acc as 0 + 88 + 704) = s.readU32 (ix + 300) :=
  (announce_eff hl hk (acc_mem' (by omega)) (acc_mem' (by omega)) (acc_mem' (by omega)) (acc_mem' (by omega)) hq.1
    hp.1 hp.2 h).2.2.2.2.1

/-- C1 of a step on the existing launch `acc as 0`: every account of the run that is not the program's is the named
vault (custodial before and after, its holder's key kept) or not a vault of the launch (`notVault`). -/
theorem vaults_of {s s' : SvmState} {as : List AccountView} {k : Nat} (hn : as.length = k)
    (hv : ∀ i < k, ownerOf s (acc as i) ≠ pid → VaultKey s (acc as 0) (acc as i) →
      Custodial s' (acc as i) ∧ tokenOwner s' (acc as i) = tokenOwner s (acc as i)) :
    ∀ v ∈ as, ownerOf s v ≠ pid → VaultKey s (acc as 0) v → Custodial s' v ∧ tokenOwner s' v = tokenOwner s v :=
  fun v hv' => by obtain ⟨i, hi, rfl⟩ := acc_of_mem hv'; exact hv i (hn ▸ hi)

theorem contributeSol_records (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as) (hn : as.length = 4)
    (amount : UInt64) (h : contributeSol (acc as 0) (acc as 1) (acc as 2) (acc as 3) pidp amount s = .ok () s') :
    NFSlots net pid s s' as := by
  have hL := acc_mem' (as := as) (i := 0) (by omega)
  have hR := acc_mem' (as := as) (i := 1) (by omega)
  have hC := acc_mem' (as := as) (i := 2) (by omega)
  have hS := acc_mem' (as := as) (i := 3) (by omega)
  obtain ⟨a, hLl, hst, hq, hpb, amp, hfill, hRo, hRn, -, ⟨old, hold, hw⟩, htag, hkey, hra, hlam, nC, nS, hK⟩ :=
    contributeSol_eff hl hk hL hR hC hS h
  exact contribute_slots net hl.distinct hL hR hLl hst hpb amp hRo hRn hold hw htag hkey hra
    ⟨fun _ => hlam, fun hs => absurd hq hs⟩ hK (vaults_of hn fun i hi ho hv => by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · exact absurd hLl.1 ho
      · exact absurd hRo ho
      · exact (nC.not hv).elim
      · exact (nS.not hv).elim) hfill

theorem contributeUsdc_records (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as)
    (hn : as.length = 7) (amount : UInt64)
    (h : contributeUsdc (acc as 0) (acc as 1) (acc as 2) (acc as 3) (acc as 4) (acc as 5) (acc as 6) pidp amount s =
      .ok () s') : NFSlots net pid s s' as := by
  have hL := acc_mem' (as := as) (i := 0) (by omega)
  have hR := acc_mem' (as := as) (i := 1) (by omega)
  have hQ := acc_mem' (as := as) (i := 4) (by omega)
  obtain ⟨a, hLl, hst, hq, hpb, amp, hfill, hRo, hRn, -, ⟨old, hold, hw⟩, htag, hkey, hra, hkq, htq, hown, hcus, nSr, nC,
    nU, nP, hK⟩ := contributeUsdc_eff hl hk hL hR hQ (acc_mem' (by omega)) (acc_mem' (by omega)) (acc_mem' (by omega))
      (acc_mem' (by omega)) h
  exact contribute_slots net hl.distinct hL hR hLl hst hpb amp hRo hRn hold hw htag hkey hra
    ⟨fun hs => absurd (hq.symm.trans hs) (by decide), fun _ => ⟨_, hQ, hkq, htq⟩⟩ hK (vaults_of hn fun i hi ho hv => by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hLl.1 ho
      · exact absurd hRo ho
      · exact (nC.not hv).elim
      · exact (nSr.not hv).elim
      · exact ⟨hcus, hown ho⟩
      · exact (nU.not hv).elim
      · exact (nP.not hv).elim) hfill

theorem reclaim_records (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as) (hn : as.length = 7)
    (h : reclaim (acc as 0) (acc as 1) (acc as 2) (acc as 3) (acc as 4) (acc as 5) (acc as 6) pidp s = .ok () s') :
    NFSlots net pid s s' as := by
  have hL := acc_mem' (as := as) (i := 0) (by omega)
  have hKm := acc_mem' (as := as) (i := 1) (by omega)
  have hA := acc_mem' (as := as) (i := 5) (by omega)
  obtain ⟨hLl, hst, hsg, hkk, htime, b7, -, hcv0, hcv1, hcc1, nKT, nK, nM, nA, nP, hK⟩ := reclaim_eff hl hk hL h
  have hv := vaults_of (pid := pid) (s := s) (s' := s') hn fun i hi ho hv => by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hLl.1 ho
    · exact (nK.not hv).elim
    · exact (nKT.not hv).elim
    · exact ⟨hcc1, by rw [hcv1, hcv0, (hK _ hA).keyOf]⟩
    · exact (nM.not hv).elim
    · exact (nA.not hv).elim
    · exact (nP.not hv).elim
  generalize acc as 0 = L at *
  have h8 : ∀ a, ∀ i < 8, ¬ (a = L ∧ i = 11) := fun _ _ _ h => by omega
  have st : ∀ l ∈ as, IsLaunch adapter pid s l → l ≠ L → byte s' l lState = byte s l lState := fun l hl hL e =>
    (hK l hl).byteL hL (by decide) (fun h => e h.1)
  have wd : ∀ l ∈ as, IsLaunch adapter pid s l → ∀ o : UInt64, 16 ≤ o.toNat → o.toNat + 8 ≤ 744 →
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
  · exact nf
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
  · obtain ⟨kv, kq, kb⟩ := (hK L hL).recordKeys hLl (fun i h => Or.inl h.2)
    exact c1_of (fun l hl hy => (hK l hl).launch_back (h8 l) hy)
      (fun l hl hL e o ho => (hK l hl).byteL hL ho (fun h => e h.1)) kv kq kb hv
  · intro l hl hL'; exact (hK l hl).byteL hL' (by decide) (fun h => absurd h.2 (by decide))
  · intro l hl hy hf hpre
    have hL' := (hK l hl).launch_back (h8 l) hy
    show word s' l lRaised ≤ word s' l lHard
    rw [wd l hl hL' lRaised (by decide) (by decide), wd l hl hL' lHard (by decide) (by decide)]
    exact hpre hL'

theorem teamClaim_records (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as) (hn : as.length = 6)
    (h : teamClaim (acc as 0) (acc as 1) (acc as 2) (acc as 3) (acc as 4) (acc as 5) pidp s = .ok () s') :
    NFSlots net pid s s' as := by
  have hL := acc_mem' (as := as) (i := 0) (by omega)
  have hT := acc_mem' (as := as) (i := 1) (by omega)
  have hV := acc_mem' (as := as) (i := 2) (by omega)
  have hA := acc_mem' (as := as) (i := 4) (by omega)
  obtain ⟨hLl, hst, hkv, hto, hle, hw, hV', hT', hcv0, hcv1, hcc1, nT, nM, nA, nP, hK⟩ := teamClaim_eff hl hk hL hT hV h
  have hv := vaults_of (pid := pid) (s := s) (s' := s') hn fun i hi ho hv => by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hLl.1 ho
    · exact (nT.not hv).elim
    · exact ⟨hcc1, by rw [hcv1, hcv0, (hK _ hA).keyOf]⟩
    · exact (nM.not hv).elim
    · exact (nA.not hv).elim
    · exact (nP.not hv).elim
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
  · intro l hl hL
    show byte s' l lState = FINALIZED ↔ byte s l lState = FINALIZED
    rw [st l hl hL]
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
  · obtain ⟨kv, kq, kb⟩ := (hK L hL).recordKeys hLl (fun i h => Or.inr (by omega))
    exact c1_of (fun l hl hy => (hK l hl).launch_back (h8 l) hy)
      (fun l hl hL e o ho => (hK l hl).byteL hL ho (fun h => e h.1)) kv kq kb hv
  · intro l hl hL'
    exact (hK l hl).byteL hL' (by decide) (fun h => by have := hX _ _ h; have e : lLpDone.toNat = 708 := rfl; omega)
  · intro l hl hy hf hpre
    have hL' := (hK l hl).launch_back (h8 l) hy
    show word s' l lRaised ≤ word s' l lHard
    rw [wd l hl hL' lRaised (by decide), wd l hl hL' lHard (by decide)]
    exact hpre hL'

/-! ## Standard slot projections -/

theorem announce_all (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as) (hn : 8 ≤ as.length)
    (qv qm pp pd cf : AccountView) (hq : qv ∈ as ∧ qm ∈ as) (hp : pp ∈ as ∧ pd ∈ as) (q : UInt8)
    (h : announce (acc as 0) (acc as 1) (acc as 2) (acc as 3) (acc as 4) (acc as 5) (acc as 6) (acc as 7) qv qm pp pd cf q
      net.notice net.window net.venue pidp ix s = .ok () s') :
    AllSlots net pid s s' as :=
  (announce_records (net := net) hl hk hn qv qm pp pd cf hq hp q h).slots

theorem contributeSol_all (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as) (hn : as.length = 4)
    (amount : UInt64) (h : contributeSol (acc as 0) (acc as 1) (acc as 2) (acc as 3) pidp amount s = .ok () s') :
    AllSlots net pid s s' as :=
  (contributeSol_records (net := net) hl hk hn amount h).slots

theorem contributeUsdc_all (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as)
    (hn : as.length = 7) (amount : UInt64)
    (h : contributeUsdc (acc as 0) (acc as 1) (acc as 2) (acc as 3) (acc as 4) (acc as 5) (acc as 6) pidp amount s =
      .ok () s') : AllSlots net pid s s' as :=
  (contributeUsdc_records (net := net) hl hk hn amount h).slots

theorem reclaim_all (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as) (hn : as.length = 7)
    (h : reclaim (acc as 0) (acc as 1) (acc as 2) (acc as 3) (acc as 4) (acc as 5) (acc as 6) pidp s = .ok () s') :
    AllSlots net pid s s' as :=
  (reclaim_records (net := net) hl hk hn h).slots

theorem teamClaim_all (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as) (hn : as.length = 6)
    (h : teamClaim (acc as 0) (acc as 1) (acc as 2) (acc as 3) (acc as 4) (acc as 5) pidp s = .ok () s') :
    AllSlots net pid s s' as :=
  (teamClaim_records (net := net) hl hk hn h).slots

end

end LeanLaunch.Proofs
