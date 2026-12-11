import LeanLaunch.Proofs.Ix.AnnounceBase

/-!
# Contribute, Reclaim, TeamClaim, step by step

Each lemma steps through one instruction and says, in the standard's words, what the slots need: its checks (on the
machine before), what it wrote, what it measured, and how it left every account of the run (`KeptX`).
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale

namespace LeanLaunch.Proofs.Ann

theorem _root_.FairPresale.Laid.annFit {s : SvmState} {pid : Key} {as : List AccountView} {ix len pidp : UInt64}
    (hl : Laid s pid as ix len pidp) {a : AccountView} (ha : a ∈ as) :
    0x400000000 ≤ a.toNat ∧ a.toNat + 2 ^ 24 < 2 ^ 64 := Laid.placed hl a ha

theorem stack0 {s : SvmState} (h : s.stackSp = 0x200001000) : s.stackSp.toNat = 0x200001000 := by rw [h]; rfl

/-- TeamClaim. -/
theorem teamClaim_eff {pid : Key} {s s' : SvmState} {as : List AccountView} {ix len pidp : UInt64}
    {L T V M A P : AccountView} (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as)
    (hL : L ∈ as) (hT : T ∈ as) (hV : V ∈ as)
    (h : teamClaim L T V M A P pidp s = .ok () s') :
    IsLaunch adapter pid s L ∧ byte s L lState = FINALIZED ∧ keyOf s V = keyAt s L lVault ∧
    tokenOwner s T = keyAt s L lTeam ∧
    word s L lTeamClaimed ≤ vestedAt (word s L lTeamAmt) (word s L lOpened) (word s L lVest) s.unixTimestamp.toNat ∧
    word s' L lTeamClaimed = vestedAt (word s L lTeamAmt) (word s L lOpened) (word s L lVest) s.unixTimestamp.toNat ∧
    tokenAmount s' V + (word s' L lTeamClaimed - word s L lTeamClaimed) = tokenAmount s V ∧
    tokenAmount s' T = tokenAmount s T + (word s' L lTeamClaimed - word s L lTeamClaimed) ∧
    tokenOwner s V = keyOf s A ∧ tokenOwner s' V = keyOf s' A ∧ Custodial s' V ∧
    NotVault s L T ∧ NotVault s L M ∧ NotVault s L A ∧ NotVault s L P ∧
    ∀ a ∈ as, KeptX pid s s' a (fun i => a = L ∧ 304 ≤ i ∧ i < 312) := by
  have sp0 := stack0 hl.stack
  have fL := hl.annFit hL; have fV := hl.annFit hV; have fT := hl.annFit hT
  unfold teamClaim paySigned at h
  dsimp only at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨e, hLl⟩ := checkLaunch_ok hl.program h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨e, hst⟩ := requireState_ok h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨e, hkv⟩ := requireKeyAt_ok h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨e, -⟩ := requireKeyAt_ok h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨e, -⟩ := checkTokProg_ok h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨e, hcv0, -⟩ := checkCustody_ok h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨e, -, hto⟩ := checkOwnedBy_ok h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨e, nT⟩ := notVault_nv h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨e, nM⟩ := notVault_nv h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨e, nA⟩ := notVault_nv h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨e, nP⟩ := notVault_nv h1; rw [e] at h
  obtain ⟨now, s2, h2, h⟩ := bind_ok h
  obtain ⟨hnow, hm2, hc2, ht2, hsp2, hsp2'⟩ := clockNow_ok ⟨by omega, by omega⟩ h2
  have hsp2a := UInt64.le_iff_toNat_le.mp hsp2
  obtain ⟨v, s3, h3, h⟩ := bind_ok h
  obtain ⟨hv, hm3, hc3, ht3, hsp3, hsp3'⟩ := vested_ok (by omega) h3
  have hsp3a := UInt64.le_iff_toNat_le.mp hsp3'
  have H3 : High s s3 := fun x hx => (hm3 x (UInt64.le_iff_toNat_le.mpr (by omega))).trans (hm2 x (by omega))
  have H2 : High s s2 := fun x hx => hm2 x (by omega)
  simp only [loadU64, loadU8, storeU64] at h
  have h := load64_ok h
  obtain ⟨due, s4, h4, h⟩ := bind_ok h; obtain ⟨hdue, hle, e⟩ := checkedSub64_ok h4; rw [e] at h
  obtain ⟨x, s4, h4, h⟩ := bind_ok h; rw [readDataU64_apply] at h4; obtain ⟨rfl, rfl⟩ := ok_inj h4
  obtain ⟨vw, s4, h4, h⟩ := bind_ok h; obtain ⟨hvw, hvle, e⟩ := checkedSub64_ok h4; rw [e] at h
  obtain ⟨y, s4, h4, h⟩ := bind_ok h; rw [readDataU64_apply] at h4; obtain ⟨rfl, rfl⟩ := ok_inj h4
  obtain ⟨tw, s4, h4, h⟩ := bind_ok h; obtain ⟨htw, -, e⟩ := checkedAdd64_ok h4; rw [e] at h
  obtain ⟨_, s6, h6, h⟩ := bind_ok h; unfold rawStoreU64 at h6; obtain ⟨-, rfl⟩ := ok_inj h6
  have h := load8_ok h
  have h := load8_ok h
  obtain ⟨_, s7, h7, h⟩ := bind_ok h
  obtain ⟨ko, hc7, -, -, -⟩ := keeps_tokenTransferCheckedSigned pid as _ _ _ _ _ _ _ _ _ _ _ _ _ (Laid.placed hl)
    (by simp only [cpiHandler_writeU64]; rw [hc3, hc2]; exact hk) ⟨by simp; omega, by simp; omega⟩ h7
  obtain ⟨_, s8, h8, h⟩ := bind_ok h; obtain ⟨e, hb1⟩ := requireBalance_ok h8; rw [e] at h
  obtain ⟨_, s9, h9, h⟩ := bind_ok h; obtain ⟨e, hb2⟩ := requireBalance_ok h9; rw [e] at h
  obtain ⟨e, hcv1, hcc1⟩ := checkCustody_ok h; subst e
  -- what the writes before the call changed
  have dl : dataLen s L = 744 := by unfold dataLen; rw [hLl.2.1]; rfl
  have hO : Only (Allowed s as fun a i => a = L ∧ 304 ≤ i ∧ i < 312) s
      (s3.writeU64 (L + 88 + 304) v) :=
    (Above.annOnly H3).trans (Only.store64 hl hL (o := 304) (by rw [dl]; decide)
      fun j hj => ⟨rfl, by simp <;> omega, by simp <;> omega⟩)
  have hKX := keptX_of hl hO ko
  -- the launch's word, written then kept by the call
  have own6 := (hO.ownerOf hl hL).trans hLl.1
  have len6 : (s3.writeU64 (L + 88 + 304) v).readU64 (L + 80) = 744 := (hO.read64h hl hL (o := 80) (by decide)).trans hLl.2.1
  obtain ⟨-, -, d7, -⟩ := (ko L hL).1 own6
  have d7' : ∀ i : UInt64, i < (s3.writeU64 (L + 88 + 304) v).readU64 (L + 80) → i.toNat ≤ 10485760 →
      s'.mem (L + 88 + i) = (s3.writeU64 (L + 88 + 304) v).mem (L + 88 + i) := d7
  have w7 : s'.readU64 (L + 88 + 304) = v := by
    rw [readU64_congr (s := s3.writeU64 (L + 88 + 304) v) fun k hk => ?_]
    · exact readU64_writeU64_same _ _ _
    · have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
      rw [show L + 88 + 304 + k = L + 88 + (304 + k) by simp only [UInt64.add_assoc]]
      exact d7' _ (by rw [len6]; exact UInt64.lt_iff_toNat_lt.mpr (by rw [toNat_add_small] <;> simp <;> omega))
        (by rw [toNat_add_small] <;> simp <;> omega)
  -- reads before the store are the machine's before
  have eTA : word s2 L lTeamAmt = word s L lTeamAmt := H2.annWord fL.1 fL.2 (by decide)
  have eOp : word s2 L lOpened = word s L lOpened := H2.annWord fL.1 fL.2 (by decide)
  have eVe : word s2 L lVest = word s L lVest := H2.annWord fL.1 fL.2 (by decide)
  have eTC : word s3 L lTeamClaimed = word s L lTeamClaimed := H3.annWord fL.1 fL.2 (by decide)
  have eV : word s3 V 64 = tokenAmount s V := H3.annWord fV.1 fV.2 (by decide)
  have eT : word s3 T 64 = tokenAmount s T := H3.annWord fT.1 fT.2 (by decide)
  rw [eTA, eOp, eVe, hnow] at hv
  have wL : word s' L lTeamClaimed = v.toNat := by unfold FairPresale.word; rw [← w7]
  have hle' : word s3 L lTeamClaimed ≤ v.toNat := hle
  have hdue' : due.toNat = v.toNat - word s3 L lTeamClaimed := hdue
  have hvw' : vw.toNat = word s3 V 64 - due.toNat := hvw
  have hvle' : due.toNat ≤ word s3 V 64 := hvle
  have htw' : tw.toNat = word s3 T 64 + due.toNat := htw
  have hb1' : tokenAmount s' V = vw.toNat := by unfold tokenAmount FairPresale.word; rw [hb1]
  have hb2' : tokenAmount s' T = tw.toNat := by unfold tokenAmount FairPresale.word; rw [hb2]
  rw [eTC] at hle' hdue'
  rw [eV] at hvw' hvle'
  rw [eT] at htw'
  refine ⟨hLl, hst, hkv, hto, hv ▸ hle', wL.trans hv, ?_, ?_, hcv0, hcv1, hcc1, nT, nM, nA, nP, hKX⟩
  · rw [hb1', hvw', wL]; omega
  · rw [hb2', htw', wL]; omega

/-- Reclaim. -/
theorem reclaim_eff {pid : Key} {s s' : SvmState} {as : List AccountView} {ix len pidp : UInt64}
    {L K KT V M A P : AccountView} (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as)
    (hL : L ∈ as) (h : reclaim L K KT V M A P pidp s = .ok () s') :
    IsLaunch adapter pid s L ∧ byte s L lState = ANNOUNCED ∧ Signed s K ∧ keyOf s K = keyAt s L lLauncher ∧
    (s.unixTimestamp.toNat < word s L lStart ∨
      (word s L lEnd ≤ s.unixTimestamp.toNat ∧ word s L lRaised < word s L lSoft) ∨
      word s L lDeadline ≤ s.unixTimestamp.toNat) ∧
    byte s' L lState = RECLAIMED ∧ keyOf s V = keyAt s L lVault ∧
    tokenOwner s V = keyOf s A ∧ tokenOwner s' V = keyOf s' A ∧ Custodial s' V ∧
    NotVault s L KT ∧ NotVault s L K ∧ NotVault s L M ∧ NotVault s L A ∧ NotVault s L P ∧
    ∀ a ∈ as, KeptX pid s s' a (fun i => a = L ∧ i = 11) := by
  have sp0 := stack0 hl.stack
  have fL := hl.annFit hL
  unfold reclaim paySigned at h
  dsimp only at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨e, hLl⟩ := checkLaunch_ok hl.program h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨e, hst⟩ := requireState_ok h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hsg, e⟩ := requireSigner_ok h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨e, hkk⟩ := requireKeyAt_ok h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨e, hkv⟩ := requireKeyAt_ok h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨e, -⟩ := requireKeyAt_ok h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨e, -⟩ := checkTokProg_ok h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨e, hcv0, -⟩ := checkCustody_ok h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨e, -, -⟩ := checkOwnedBy_ok h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨e, nKT⟩ := notVault_nv h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨e, nK⟩ := notVault_nv h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨e, nM⟩ := notVault_nv h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨e, nA⟩ := notVault_nv h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨e, nP⟩ := notVault_nv h1; rw [e] at h
  obtain ⟨now, s2, h2, h⟩ := bind_ok h
  obtain ⟨hnow, hm2, hc2, ht2, hsp2, hsp2'⟩ := clockNow_ok ⟨by omega, by omega⟩ h2
  have hsp2a := UInt64.le_iff_toNat_le.mp hsp2
  have H2 : High s s2 := fun x hx => hm2 x (by omega)
  simp only [loadU64, loadU8, storeU8] at h
  have h := load64_ok h
  obtain ⟨b, s3, h3, h⟩ := bind_ok h; obtain ⟨e, hb⟩ := refundable_ok h3; rw [e] at h
  obtain ⟨_, s3, h3, h⟩ := bind_ok h; obtain ⟨hc, e⟩ := require_ok h3; rw [e] at h
  obtain ⟨x, s4, h4, h⟩ := bind_ok h; rw [readDataU64_apply] at h4; obtain ⟨rfl, rfl⟩ := ok_inj h4
  obtain ⟨y, s4, h4, h⟩ := bind_ok h; rw [readDataU64_apply] at h4; obtain ⟨rfl, rfl⟩ := ok_inj h4
  obtain ⟨lw, s4, h4, h⟩ := bind_ok h; obtain ⟨-, -, e⟩ := checkedAdd64_ok h4; rw [e] at h
  obtain ⟨_, s6, h6, h⟩ := bind_ok h; unfold rawStoreU8 at h6; obtain ⟨-, rfl⟩ := ok_inj h6
  have h := load8_ok h
  have h := load8_ok h
  obtain ⟨_, s7, h7, h⟩ := bind_ok h
  obtain ⟨ko, hc7, -, -, -⟩ := keeps_tokenTransferCheckedSigned pid as _ _ _ _ _ _ _ _ _ _ _ _ _ (Laid.placed hl)
    (by simp only [cpiHandler_writeU8]; rw [hc2]; exact hk) ⟨by simp; omega, by simp; omega⟩ h7
  obtain ⟨_, s8, h8, h⟩ := bind_ok h; obtain ⟨e, -⟩ := requireBalance_ok h8; rw [e] at h
  obtain ⟨_, s9, h9, h⟩ := bind_ok h; obtain ⟨e, -⟩ := requireBalance_ok h9; rw [e] at h
  obtain ⟨e, hcv1, hcc1⟩ := checkCustody_ok h; subst e
  have dl : dataLen s L = 744 := by unfold dataLen; rw [hLl.2.1]; rfl
  have hO : Only (Allowed s as fun a i => a = L ∧ i = 11) s (s2.writeU8 (L + 88 + 11) RECLAIMED) :=
    (Above.annOnly H2).trans (Only.store8 hl hL (o := 11) (by rw [dl]; decide) ⟨rfl, rfl⟩)
  have hKX := keptX_of hl hO ko
  have own6 := (hO.ownerOf hl hL).trans hLl.1
  have len6 : (s2.writeU8 (L + 88 + 11) RECLAIMED).readU64 (L + 80) = 744 :=
    (hO.read64h hl hL (o := 80) (by decide)).trans hLl.2.1
  obtain ⟨-, -, d7, -⟩ := (ko L hL).1 own6
  have d7' : ∀ i : UInt64, i < (s2.writeU8 (L + 88 + 11) RECLAIMED).readU64 (L + 80) → i.toNat ≤ 10485760 →
      s'.mem (L + 88 + i) = (s2.writeU8 (L + 88 + 11) RECLAIMED).mem (L + 88 + i) := d7
  have b7 : byte s' L lState = RECLAIMED := by
    show s'.mem (L + 88 + 11) = _
    rw [d7' 11 (by rw [len6]; decide) (by decide)]; exact mem_writeU8_self _ _ _
  have eSt : word s2 L lStart = word s L lStart := H2.annWord fL.1 fL.2 (by decide)
  have eEn : word s2 L lEnd = word s L lEnd := H2.annWord fL.1 fL.2 (by decide)
  have eRa : word s2 L lRaised = word s L lRaised := H2.annWord fL.1 fL.2 (by decide)
  have eSo : word s2 L lSoft = word s L lSoft := H2.annWord fL.1 fL.2 (by decide)
  have eDe : word s2 L lDeadline = word s L lDeadline := H2.annWord fL.1 fL.2 (by decide)
  have hc' : now < s2.readU64 (L.dataPtr + lStart) ∨ b = true := by simpa using hc
  rw [hnow] at hc' hb
  refine ⟨hLl, hst, hsg, hkk, ?_, b7, hkv, hcv0, hcv1, hcc1, nKT, nK, nM, nA, nP, hKX⟩
  rcases hc' with c | c
  · left; rw [← eSt]; exact UInt64.lt_iff_toNat_lt.mp c
  · right; have := (hb c).2; rw [eEn, eRa, eSo, eDe] at this; exact this

/-- Address arithmetic of account fields: `omega` on the numbers, after the words' sums are opened. -/
macro "ann_tn" : tactic => `(tactic| ((try simp only [InR, toNat_add_small, UInt64.reduceToNat] at *) <;>
  (repeat rw [toNat_add_small (by simp; omega)]) <;> (try simp) <;> omega))

theorem tnat {a o : UInt64} {k : Nat} (ha : a.toNat + 2 ^ 24 < 2 ^ 64) (ho : o.toNat = k) (hk : k < 2 ^ 23) :
    (a + 88 + o).toNat = a.toNat + 88 + k := by
  have e88 : (88 : UInt64).toNat = 88 := rfl
  have e1 : (a + 88).toNat = a.toNat + 88 := toNat_add_small (by omega)
  rw [toNat_add_small (by rw [e1, ho]; omega), e1, ho]

/-- The writes of a contribution's record. -/
theorem record_tail_ok {t t' : SvmState} {L R C : AccountView} {amount old n : UInt64}
    (fL : 0x400000000 ≤ L.toNat ∧ L.toNat + 2 ^ 24 < 2 ^ 64) (fR : 0x400000000 ≤ R.toNat ∧ R.toNat + 2 ^ 24 < 2 ^ 64)
    (ap : L.toNat + 88 + 744 + 10240 ≤ R.toNat ∨ R.toNat + 88 + 80 ≤ L.toNat)
    (h : (do
      let amount' ← checkedAdd64 old amount
      let x ← rawLoadU64 (L + 88 + 256)
      let raised' ← checkedAdd64 x amount
      let y ← rawLoadU64 (L + 88 + 264)
      let open' ← checkedAdd64 y n
      rawStoreU64 (L + 88 + 256) raised'
      rawStoreU64 (L + 88 + 264) open'
      rawStoreU64 (R + 88 + 0) receiptMagic
      copyKey (R + 88 + 8) (L + 8)
      copyKey (R + 88 + 40) (C + 8)
      rawStoreU64 (R + 88 + 72) amount' : SolanaM Unit) t = .ok () t') :
    word t' R rAmount = old.toNat + amount.toNat ∧
    t'.readU64 (R + 88) = receiptMagic ∧ keyAt t' R rLaunch = keyOf t L ∧
    word t' L lRaised = word t L lRaised + amount.toNat ∧
    Only (fun x => InR (L.toNat + 88 + 256) 16 x ∨ InR (R.toNat + 88) 80 x) t t' ∧
    t'.cpiHandler = t.cpiHandler ∧ t'.unixTimestamp = t.unixTimestamp ∧ t'.stackSp = t.stackSp := by
  obtain ⟨am', t3, h3, h⟩ := bind_ok h; obtain ⟨ham, -, e⟩ := checkedAdd64_ok h3; rw [e] at h
  have h := load64_ok h
  obtain ⟨ra', t3, h3, h⟩ := bind_ok h; obtain ⟨hra, -, e⟩ := checkedAdd64_ok h3; rw [e] at h
  have h := load64_ok h
  obtain ⟨op', t3, h3, h⟩ := bind_ok h; obtain ⟨-, -, e⟩ := checkedAdd64_ok h3; rw [e] at h
  obtain ⟨_, u1, h1, h⟩ := bind_ok h; unfold rawStoreU64 at h1; obtain ⟨-, e1⟩ := ok_inj h1
  obtain ⟨_, u2, h2, h⟩ := bind_ok h; unfold rawStoreU64 at h2; obtain ⟨-, e2⟩ := ok_inj h2
  obtain ⟨_, u3, h3, h⟩ := bind_ok h; unfold rawStoreU64 at h3; obtain ⟨-, e3⟩ := ok_inj h3
  obtain ⟨_, u4, h4, h⟩ := bind_ok h
  obtain ⟨_, u5, h5, h⟩ := bind_ok h
  unfold rawStoreU64 at h; obtain ⟨-, e6⟩ := ok_inj h
  subst e6
  have a1 := tnat (o := 256) (k := 256) fL.2 rfl (by decide)
  have a2 := tnat (o := 264) (k := 264) fL.2 rfl (by decide)
  have a3 := tnat (o := 0) (k := 0) fR.2 rfl (by decide)
  have a4 := tnat (o := 8) (k := 8) fR.2 rfl (by decide)
  have a5 := tnat (o := 40) (k := 40) fR.2 rfl (by decide)
  have a6 := tnat (o := 72) (k := 72) fR.2 rfl (by decide)
  have aK : (L + 8).toNat = L.toNat + 8 := toNat_add_small (by simp; omega)
  have o1 : Only (InR (L.toNat + 88 + 256) 8) t u1 := by
    rw [← e1]; exact Only.w64r (by omega) (fun x hx => by rw [a1] at hx; exact hx)
  have o2 : Only (InR (L.toNat + 88 + 264) 8) u1 u2 := by
    rw [← e2]; exact Only.w64r (by omega) (fun x hx => by rw [a2] at hx; exact hx)
  have o3 : Only (InR (R.toNat + 88 + 0) 8) u2 u3 := by
    rw [← e3]; exact Only.w64r (by omega) (fun x hx => by rw [a3] at hx; exact hx)
  obtain ⟨o4, k4, c4, t4, p4⟩ := Only.copyKey (P := InR (R.toNat + 88 + 8) 32) (by omega)
    (fun x hx => by rw [a4] at hx; exact hx) h4
  obtain ⟨o5, -, c5, t5, p5⟩ := Only.copyKey (P := InR (R.toNat + 88 + 40) 32) (by omega)
    (fun x hx => by rw [a5] at hx; exact hx) h5
  have o6 : Only (InR (R.toNat + 88 + 72) 8) u5 (u5.writeU64 (R + 88 + 72) am') :=
    Only.w64r (by omega) (fun x hx => by rw [a6] at hx; exact hx)
  -- from each write on, what the later ones may touch
  have c3 : Only (fun x => R.toNat + 96 ≤ x.toNat ∧ x.toNat < R.toNat + 168) u3 (u5.writeU64 (R + 88 + 72) am') :=
    ((o4.mono fun x hx => by unfold InR at hx; omega).trans (o5.mono fun x hx => by unfold InR at hx; omega)).trans
      (o6.mono fun x hx => by unfold InR at hx; omega)
  have c4' : Only (fun x => R.toNat + 128 ≤ x.toNat ∧ x.toNat < R.toNat + 168) u4 (u5.writeU64 (R + 88 + 72) am') :=
    (o5.mono fun x hx => by unfold InR at hx; omega).trans (o6.mono fun x hx => by unfold InR at hx; omega)
  have c1 : Only (fun x => (L.toNat + 352 ≤ x.toNat ∧ x.toNat < L.toNat + 360) ∨
      (R.toNat + 88 ≤ x.toNat ∧ x.toNat < R.toNat + 168)) u1 (u5.writeU64 (R + 88 + 72) am') :=
    ((o2.mono fun x hx => by unfold InR at hx; omega).trans (o3.mono fun x hx => by unfold InR at hx; omega)).trans
      (c3.mono fun x hx => by omega)
  have c0 : Only (fun x => (L.toNat + 344 ≤ x.toNat ∧ x.toNat < L.toNat + 360) ∨
      (R.toNat + 88 ≤ x.toNat ∧ x.toNat < R.toNat + 96)) t u3 :=
    ((o1.mono fun x hx => by unfold InR at hx; omega).trans (o2.mono fun x hx => by unfold InR at hx; omega)).trans
      (o3.mono fun x hx => by unfold InR at hx; omega)
  have call : Only (fun x => InR (L.toNat + 88 + 256) 16 x ∨ InR (R.toNat + 88) 80 x) t
      (u5.writeU64 (R + 88 + 72) am') :=
    (c0.mono fun x hx => by unfold InR; omega).trans (c3.mono fun x hx => by unfold InR; omega)
  refine ⟨?_, ?_, ?_, ?_, call, ?_, ?_, ?_⟩
  · show (_ : UInt64).toNat = _
    rw [readU64_writeU64_same]; exact ham
  · have k : (u5.writeU64 (R + 88 + 72) am').readU64 (R + 88 + 0) = receiptMagic := by
      rw [c3.read64r (p := R + 88 + 0) (by rw [a3]; omega) (fun x hx => by unfold InR at hx; rw [a3] at hx; omega), ← e3]
      exact readU64_writeU64_same _ _ _
    simpa using k
  · show bytesAt _ (R + 88 + 8) 32 = bytesAt t.mem (L + 8) 32
    rw [c4'.bytes32 (p := R + 88 + 8) (by rw [a4]; omega) (fun x hx => by unfold InR at hx; rw [a4] at hx; omega),
      key_eq_iff₂.mp k4,
      c0.bytes32 (p := L + 8) (by rw [aK]; omega) (fun x hx => by unfold InR at hx; rw [aK] at hx; omega)]
  · show (_ : UInt64).toNat = (t.readU64 (L + 88 + 256)).toNat + _
    rw [c1.read64r (p := L + 88 + 256) (by rw [a1]; omega) (fun x hx => by unfold InR at hx; rw [a1] at hx; omega),
      ← e1, readU64_writeU64_same]
    exact hra
  · simp only [cpiHandler_writeU64] at c4 c5 ⊢; rw [c5, c4, ← e3, ← e2, ← e1]; rfl
  · show u5.unixTimestamp = _; rw [t5, t4, ← e3, ← e2, ← e1]; rfl
  · simp only [stackSp_writeU64] at p4 p5 ⊢; rw [p5, p4, ← e3, ← e2, ← e1]; rfl

/-- The receipt of a contribution: its checks, the record written (the launch's raised and open count, the
receipt's tag, launch, contributor and amount), and nothing else. -/
theorem record_ok {pid : Key} {s t t' : SvmState} {as : List AccountView} {ix len pidp : UInt64}
    {L R C : AccountView} {amount : UInt64} (hl : Laid s pid as ix len pidp) (hL : L ∈ as) (hR : R ∈ as)
    (hp : bytesAt t.mem pidp 32 = pid) (hLl : IsLaunch adapter pid t L) (hLlen : dataLen s L = 744)
    (h : record L R C pidp amount t = .ok () t') :
    ownerOf t R = pid ∧ t.readU64 (R + 80) = receiptSize ∧ L ≠ R ∧
    (∃ old : Nat, ((t.readU64 (R + 88) = 0 ∧ old = 0) ∨
        (t.readU64 (R + 88) = receiptMagic ∧ keyOf t L = keyAt t R rLaunch ∧ old = word t R rAmount)) ∧
      word t' R rAmount = old + amount.toNat) ∧
    t'.readU64 (R + 88) = receiptMagic ∧ keyAt t' R rLaunch = keyOf t L ∧
    word t' L lRaised = word t L lRaised + amount.toNat ∧
    Only (fun x => InR (L.toNat + 88 + 256) 16 x ∨ InR (R.toNat + 88) 80 x) t t' ∧
    t'.cpiHandler = t.cpiHandler ∧ t'.unixTimestamp = t.unixTimestamp ∧ t'.stackSp = t.stackSp := by
  have fL := hl.annFit hL; have fR := hl.annFit hR
  unfold record at h
  simp only [loadU64, storeU64, AccountView.dataPtr, AccountView.keyPtr, ABI.accDataOffset, ABI.accKeyOffset,
    lRaised, lOpen, rLaunch, rOwner, rAmount] at h
  obtain ⟨_, t1, h1, h⟩ := bind_ok h; obtain ⟨e, hRo, hRn⟩ := checkReceiptAccount_ok hp h1; rw [e] at h
  obtain ⟨_, t1, h1, h⟩ := bind_ok h; obtain ⟨-, e⟩ := requireSigner_ok h1; rw [e] at h
  obtain ⟨tag, t1, h1, h⟩ := bind_ok h; rw [readDataU64_apply] at h1; obtain ⟨rfl, rfl⟩ := ok_inj h1
  have hLR : L ≠ R := fun e => by
    have h1 := hLl.2.1; rw [e, hRn] at h1; exact absurd h1 (by decide)
  have ap : L.toNat + 88 + 744 + 10240 ≤ R.toNat ∨ R.toNat + 88 + 80 ≤ L.toNat := by
    have := hl.apart L hL R hR hLR; rw [hLlen] at this; omega
  refine ⟨hRo, hRn, hLR, ?_⟩
  split at h
  · rename_i hc
    obtain ⟨_, t1, h1, h⟩ := bind_ok h; obtain ⟨-, e⟩ := requireSigner_ok h1; rw [e] at h
    obtain ⟨old, t2, h2, h⟩ := bind_ok h; obtain ⟨e1, e2⟩ := pure_ok h2; rw [e2, ← e1] at h
    obtain ⟨w1, w2, w3, w4, w5⟩ := record_tail_ok fL fR ap h
    exact ⟨⟨0, Or.inl ⟨by simpa using hc, rfl⟩, by rw [w1]; rfl⟩, w2, w3, w4, w5⟩
  · rename_i hc
    obtain ⟨_, t1, h1, h⟩ := bind_ok h; obtain ⟨e, -, -, hm, hk⟩ := checkReceipt_ok hp h1; rw [e] at h
    obtain ⟨old, t2, h2, h⟩ := bind_ok h; rw [readDataU64_apply] at h2; obtain ⟨rfl, rfl⟩ := ok_inj h2
    obtain ⟨w1, w2, w3, w4, w5⟩ := record_tail_ok fL fR ap h
    exact ⟨⟨_, Or.inr ⟨hm, hk, rfl⟩, w1⟩, w2, w3, w4, w5⟩

/-- A data word of an owned account a call kept. -/
theorem _root_.LeanLaunch.Proofs.KeptOwned.annRead64 {pid : Key} {as : List AccountView} {t t' : SvmState} (k : KeptOwned pid as t t')
    {a : AccountView} (ha : a ∈ as) (ho : ownerOf t a = pid) {o : UInt64}
    (hlen : o.toNat + 8 ≤ (t.readU64 (a + 80)).toNat) (hb : (t.readU64 (a + 80)).toNat ≤ 10485760) :
    t'.readU64 (a + 88 + o) = t.readU64 (a + 88 + o) :=
  readU64_congr fun j hj => by
    have hj' := UInt64.lt_iff_toNat_lt.mp hj; simp at hj'
    have := (t.readU64 (a + 80)).toNat_lt
    rw [show a + 88 + o + j = a + 88 + (o + j) from UInt64.add_assoc _ _ _]
    exact ((k a ha).1 ho).2.2.1 _ (UInt64.lt_iff_toNat_lt.mpr (by rw [toNat_add_small (by omega)]; omega))
      (by rw [toNat_add_small (by omega)]; omega)

theorem _root_.LeanLaunch.Proofs.KeptOwned.annBytes32 {pid : Key} {as : List AccountView} {t t' : SvmState} (k : KeptOwned pid as t t')
    {a : AccountView} (ha : a ∈ as) (ho : ownerOf t a = pid) {o : UInt64}
    (hlen : o.toNat + 32 ≤ (t.readU64 (a + 80)).toNat) (hb : (t.readU64 (a + 80)).toNat ≤ 10485760) :
    bytesAt t'.mem (a + 88 + o) 32 = bytesAt t.mem (a + 88 + o) 32 :=
  bytesAt_congr fun i hi => by
    have := (t.readU64 (a + 80)).toNat_lt
    have e : (o + i.toUInt64).toNat = o.toNat + i := by
      rw [toNat_add_small] <;> simp [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)] <;> omega
    rw [show a + 88 + o + i.toUInt64 = a + 88 + (o + i.toUInt64) from UInt64.add_assoc _ _ _]
    exact ((k a ha).1 ho).2.2.1 _ (UInt64.lt_iff_toNat_lt.mpr (by rw [e]; omega)) (by rw [e]; omega)

/-- What a contribution checks: an announced launch of this program, of the quote `q`, nothing paid back, in its
window, at least the minimum asked for. It answers what is taken: all of it, or (fill mode not 0) at most what is
left under the hard cap, which it was under. Only the stack is written. -/
theorem contributeChecks_ok {pid : Key} {L : AccountView} {pidp : Ptr} {q : UInt8} {amount min : UInt64}
    {s s1 : SvmState} {a : UInt64} (fL : 0x400000000 ≤ L.toNat ∧ L.toNat + 2 ^ 24 < 2 ^ 64)
    (hs : s.stackSp = 0x200001000) (hp : bytesAt s.mem pidp 32 = pid)
    (h : contributeChecks L pidp q amount min s = .ok a s1) :
    IsLaunch adapter pid s L ∧ byte s L lState = ANNOUNCED ∧ byte s L lQuote = q ∧ word s L lPaidBack = 0 ∧
    min.toNat ≤ amount.toNat ∧ (byte s L lFill = 0 → a = amount) ∧
    (byte s L lFill ≠ 0 → word s L lRaised < word s L lHard ∧ word s L lRaised + a.toNat ≤ word s L lHard ∧
      (a = amount ∨ word s L lRaised + a.toNat = word s L lHard)) ∧
    High s s1 ∧ s1.cpiHandler = s.cpiHandler ∧ s1.unixTimestamp = s.unixTimestamp ∧
    0x200001000 ≤ s1.stackSp.toNat + 40 ∧ s1.stackSp.toNat ≤ 0x200001000 := by
  have sp0 := stack0 hs
  unfold contributeChecks at h
  dsimp only at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨e, hLl⟩ := checkLaunch_ok hp h2; rw [e] at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨e, hst⟩ := requireState_ok h2; rw [e] at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨e, hq⟩ := requireQuote_ok h2; rw [e] at h
  simp only [loadU64, loadU8] at h
  have h := load64_ok h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨c, e⟩ := require_ok h2; rw [e] at h
  obtain ⟨now, s3, h3, h⟩ := bind_ok h
  obtain ⟨-, hm3, hc3, ht3, hsp3, hsp3'⟩ := clockNow_ok ⟨by omega, by omega⟩ h3
  have H3 : High s s3 := fun x hx => hm3 x (by omega)
  have h := load64_ok h
  have h := load64_ok h
  obtain ⟨_, s4, h4, h⟩ := bind_ok h; obtain ⟨-, e⟩ := require_ok h4; rw [e] at h
  obtain ⟨_, s5, h5, h⟩ := bind_ok h; obtain ⟨c2, e⟩ := require_ok h5; rw [e] at h
  have h := load8_ok h
  have hsp := UInt64.le_iff_toNat_le.mp hsp3
  have c' : s.readU64 (L.dataPtr + lPaidBack) = 0 := by simpa using c
  have hmin : min.toNat ≤ amount.toNat := UInt64.le_iff_toNat_le.mp (by simpa using c2 : min ≤ amount)
  have eF : s3.readU8 (L.dataPtr + lFill) = byte s L lFill := by
    show s3.mem _ = s.mem _
    exact H3 _ (by simp only [AccountView.dataPtr, ABI.accDataOffset, lFill]; rw [toNat_add_small, toNat_add_small] <;>
      (try simp) <;> omega)
  have eR : (s3.readU64 (L.dataPtr + lRaised)).toNat = word s L lRaised := by
    rw [H3.annRead64 (by simp only [AccountView.dataPtr, ABI.accDataOffset, lRaised]; rw [toNat_add_small, toNat_add_small] <;>
      (try simp) <;> omega) (by simp only [AccountView.dataPtr, ABI.accDataOffset, lRaised]; rw [toNat_add_small, toNat_add_small] <;>
      (try simp) <;> omega)]; rfl
  have eH : (s3.readU64 (L.dataPtr + lHard)).toNat = word s L lHard := by
    rw [H3.annRead64 (by simp only [AccountView.dataPtr, ABI.accDataOffset, lHard]; rw [toNat_add_small, toNat_add_small] <;>
      (try simp) <;> omega) (by simp only [AccountView.dataPtr, ABI.accDataOffset, lHard]; rw [toNat_add_small, toNat_add_small] <;>
      (try simp) <;> omega)]; rfl
  split at h
  · rename_i hf
    obtain ⟨e1, e2⟩ := pure_ok h; subst e1 e2
    have hf' : byte s L lFill = 0 := by rw [← eF]; simpa using hf
    exact ⟨hLl, hst, hq, by unfold FairPresale.word; exact congrArg UInt64.toNat c', hmin, fun _ => rfl,
      fun h0 => absurd hf' h0, fun x hx => hm3 x (by omega), hc3, ht3, by omega, by omega⟩
  · rename_i hf
    have hf' : byte s L lFill ≠ 0 := by rw [← eF]; simpa using hf
    have h := load64_ok h
    have h := load64_ok h
    obtain ⟨_, s6, h6, h⟩ := bind_ok h; obtain ⟨c3, e⟩ := require_ok h6; rw [e] at h
    obtain ⟨e1, e2⟩ := pure_ok h; subst e1 e2
    have c3' := UInt64.lt_iff_toNat_lt.mp (by simpa using c3)
    rw [eR, eH] at c3'
    refine ⟨hLl, hst, hq, by unfold FairPresale.word; exact congrArg UInt64.toNat c', hmin, fun h0 => absurd h0 hf',
      fun _ => ?_, fun x hx => hm3 x (by omega), hc3, ht3, by omega, by omega⟩
    have hs : (s1.readU64 (L.dataPtr + lHard) - s1.readU64 (L.dataPtr + lRaised)).toNat = word s L lHard - word s L lRaised := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), eR, eH]
    refine ⟨c3', ?_⟩
    split <;> rename_i hlt
    · have := UInt64.lt_iff_toNat_lt.mp hlt; rw [hs] at this; exact ⟨by omega, Or.inl rfl⟩
    · have := Nat.not_lt.mp (fun h' => hlt (UInt64.lt_iff_toNat_lt.mpr h')); rw [hs] at this ⊢; exact ⟨by omega, Or.inr (by omega)⟩

theorem _root_.LeanLaunch.Proofs.High.annBytes {s t : SvmState} (h : High s t) {p : UInt64} (hp : 0x400000000 ≤ p.toNat) (hp' : p.toNat + 32 < 2 ^ 64) :
    bytesAt t.mem p 32 = bytesAt s.mem p 32 :=
  bytesAt_congr fun i hi => h _ (by rw [toNat_add_small] <;> simp [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)] <;> omega)

theorem _root_.LeanLaunch.Proofs.High.annIsLaunch {pid : Key} {s t : SvmState} (h : High s t) {a : AccountView}
    (fa : 0x400000000 ≤ a.toNat ∧ a.toNat + 2 ^ 24 < 2 ^ 64) (hl : IsLaunch adapter pid s a) : IsLaunch adapter pid t a := by
  refine ⟨?_, ?_, ?_⟩
  · unfold ownerOf; rw [h.annBytes (by rw [toNat_add_small] <;> simp <;> omega) (by rw [toNat_add_small] <;> simp <;> omega)]
    exact hl.1
  · rw [h.annRead64 (by rw [toNat_add_small] <;> simp <;> omega) (by rw [toNat_add_small] <;> simp <;> omega)]; exact hl.2.1
  · rw [h.annRead64 (by rw [toNat_add_small] <;> simp <;> omega) (by rw [toNat_add_small] <;> simp <;> omega)]; exact hl.2.2

theorem _root_.LeanLaunch.Proofs.Ann.NotVault.of_high {s t : SvmState} {L x : AccountView} (h : High s t)
    (fL : 0x400000000 ≤ L.toNat ∧ L.toNat + 2 ^ 24 < 2 ^ 64) (fx : 0x400000000 ≤ x.toNat ∧ x.toNat + 2 ^ 24 < 2 ^ 64)
    (hn : NotVault t L x) : NotVault s L x := by
  have : lVault.toNat = 48 := rfl
  have : lQVault.toNat = 80 := rfl
  have : lQuote.toNat = 9 := rfl
  have k : keyOf t x = keyOf s x := by
    unfold keyOf; exact h.annBytes (by rw [toNat_add_small] <;> simp <;> omega) (by rw [toNat_add_small] <;> simp <;> omega)
  have kv : keyAt t L lVault = keyAt s L lVault := by
    unfold keyAt
    exact h.annBytes (by rw [toNat_add_small, toNat_add_small] <;> (try simp) <;> omega)
      (by rw [toNat_add_small, toNat_add_small] <;> (try simp) <;> omega)
  have kq : keyAt t L lQVault = keyAt s L lQVault := by
    unfold keyAt
    exact h.annBytes (by rw [toNat_add_small, toNat_add_small] <;> (try simp) <;> omega)
      (by rw [toNat_add_small, toNat_add_small] <;> (try simp) <;> omega)
  have b : byte t L lQuote = byte s L lQuote := h _ (by rw [toNat_add_small, toNat_add_small] <;> (try simp) <;> omega)
  unfold NotVault at hn ⊢
  rw [k, kv, kq, b] at hn; exact hn

/-- What a contribution writes: the record. -/
abbrev CX (L R : AccountView) (a : AccountView) (i : Nat) : Prop := (a = L ∧ 256 ≤ i ∧ i < 272) ∨ (a = R ∧ i < 80)

/-- What is taken is not 0 (the minimum is not), and in fill mode stays under the hard cap. -/
theorem taken_pos {s : SvmState} {L : AccountView} {a amount min : UInt64} (hm : 0 < min.toNat)
    (hmin : min.toNat ≤ amount.toNat) (h0 : byte s L lFill = 0 → a = amount)
    (h1 : byte s L lFill ≠ 0 → word s L lRaised < word s L lHard ∧ word s L lRaised + a.toNat ≤ word s L lHard ∧
      (a = amount ∨ word s L lRaised + a.toNat = word s L lHard)) :
    0 < a.toNat ∧ (byte s L lFill ≠ 0 → word s L lRaised + a.toNat ≤ word s L lHard) := by
  by_cases hf : byte s L lFill = 0
  · rw [h0 hf]; exact ⟨by omega, fun h => absurd hf h⟩
  · obtain ⟨c, d, e⟩ := h1 hf
    refine ⟨?_, fun _ => d⟩
    rcases e with e | e
    · rw [e]; omega
    · omega

/-- A contribution's checks and record, before its call. -/
theorem contrib_core {pid : Key} {s s1 t : SvmState} {as : List AccountView} {ix len pidp : UInt64}
    {L R C : AccountView} {q : UInt8} {amount min a : UInt64} (hl : Laid s pid as ix len pidp)
    (hL : L ∈ as) (hR : R ∈ as) (hc : contributeChecks L pidp q amount min s = .ok a s1)
    (hr : record L R C pidp a s1 = .ok () t) :
    IsLaunch adapter pid s L ∧ byte s L lState = ANNOUNCED ∧ byte s L lQuote = q ∧ word s L lPaidBack = 0 ∧
    min.toNat ≤ amount.toNat ∧ (byte s L lFill = 0 → a = amount) ∧
    (byte s L lFill ≠ 0 → word s L lRaised < word s L lHard ∧ word s L lRaised + a.toNat ≤ word s L lHard ∧
      (a = amount ∨ word s L lRaised + a.toNat = word s L lHard)) ∧
    ownerOf s R = pid ∧ s.readU64 (R + 80) = receiptSize ∧ L ≠ R ∧
    (∃ old : Nat, ((s.readU64 (R + 88) = 0 ∧ old = 0) ∨
        (s.readU64 (R + 88) = receiptMagic ∧ keyOf s L = keyAt s R rLaunch ∧ old = word s R rAmount)) ∧
      word t R rAmount = old + a.toNat) ∧
    t.readU64 (R + 88) = receiptMagic ∧ keyAt t R rLaunch = keyOf s L ∧
    word t L lRaised = word s L lRaised + a.toNat ∧
    Only (Allowed s as (CX L R)) s t ∧ High s s1 ∧
    t.cpiHandler = s.cpiHandler ∧ t.unixTimestamp = s.unixTimestamp ∧
    0x200001000 ≤ t.stackSp.toNat + 40 ∧ t.stackSp.toNat ≤ 0x200001000 := by
  have fL := hl.annFit hL; have fR := hl.annFit hR
  have eRL : rLaunch.toNat = 8 := rfl; have eLR : lRaised.toNat = 256 := rfl; have eRA : rAmount.toNat = 72 := rfl
  obtain ⟨hLl, hst, hq, hpb, hmin, hf0, hf1, H1, hc1, ht1, hsp1, hsp1'⟩ := contributeChecks_ok fL hl.stack hl.program hc
  have hpp : 0x400000000 ≤ pidp.toNat := by have := hl.region L hL; have := hl.data; omega
  have hp1 : bytesAt s1.mem pidp 32 = pid := by
    rw [H1.annBytes hpp (by have := hl.data; omega)]; exact hl.program
  have dl : dataLen s L = 744 := by unfold dataLen; rw [hLl.2.1]; rfl
  obtain ⟨hRo, hRn, hLR, ⟨old, hold, hw⟩, htag, hkey, hra, hO, hct, htt, hsp⟩ :=
    record_ok hl hL hR hp1 (H1.annIsLaunch fL hLl) dl hr
  -- the record's reads were the machine's before
  have eR : ∀ o : UInt64, o.toNat < 2 ^ 23 → s1.readU64 (R + 88 + o) = s.readU64 (R + 88 + o) := fun o ho =>
    H1.annRead64 (by rw [toNat_add_small, toNat_add_small] <;> (try simp) <;> omega)
      (by rw [toNat_add_small, toNat_add_small] <;> (try simp) <;> omega)
  have hRo' : ownerOf s R = pid := by
    unfold ownerOf at hRo ⊢
    rw [← H1.annBytes (by rw [toNat_add_small] <;> simp <;> omega) (by rw [toNat_add_small] <;> simp <;> omega)]; exact hRo
  have hRn' : s.readU64 (R + 80) = receiptSize := by
    rw [← H1.annRead64 (by rw [toNat_add_small] <;> simp <;> omega) (by rw [toNat_add_small] <;> simp <;> omega)]; exact hRn
  have hkL : keyOf s1 L = keyOf s L := by
    unfold keyOf; exact H1.annBytes (by rw [toNat_add_small] <;> simp <;> omega) (by rw [toNat_add_small] <;> simp <;> omega)
  have hkR : keyAt s1 R rLaunch = keyAt s R rLaunch := by
    unfold keyAt
    exact H1.annBytes (by rw [toNat_add_small, toNat_add_small] <;> (try simp) <;> omega)
      (by rw [toNat_add_small, toNat_add_small] <;> (try simp) <;> omega)
  have dR : dataLen s R = 80 := by unfold dataLen; rw [hRn']; rfl
  refine ⟨hLl, hst, hq, hpb, hmin, hf0, hf1, hRo', hRn', hLR, ⟨old, ?_, hw⟩, htag, hkey.trans hkL, ?_, ?_, H1, hct.trans hc1,
    htt.trans ht1, by rw [hsp]; exact hsp1, by rw [hsp]; exact hsp1'⟩
  · rcases hold with ⟨a, b⟩ | ⟨a, b, c⟩
    · left; exact ⟨by rw [← a, show R + 88 = R + 88 + 0 from (UInt64.add_zero _).symm, eR 0 (by decide)], b⟩
    · right
      refine ⟨by rw [← a, show R + 88 = R + 88 + 0 from (UInt64.add_zero _).symm, eR 0 (by decide)],
        by rw [← hkL, b, hkR], ?_⟩
      rw [c]; unfold FairPresale.word; rw [eR _ (by decide)]
  · rw [hra]; unfold FairPresale.word; rw [H1.annRead64 (by rw [toNat_add_small, toNat_add_small] <;> (try simp) <;> omega)
      (by rw [toNat_add_small, toNat_add_small] <;> (try simp) <;> omega)]
  · refine (Above.annOnly H1).trans (hO.mono fun x hx => Or.inr ?_)
    rcases hx with hx | hx <;> unfold InR at hx
    · exact ⟨L, hL, x.toNat - L.toNat - 88, by omega, by rw [dl]; omega, Or.inl ⟨rfl, by omega, by omega⟩⟩
    · exact ⟨R, hR, x.toNat - R.toNat - 88, by omega, by rw [dR]; omega, Or.inr ⟨rfl, by omega⟩⟩

/-- After the record, the call: the written words of the launch and the receipt are kept. -/
theorem contrib_after {pid : Key} {s t s' : SvmState} {as : List AccountView} {ix len pidp : UInt64}
    {L R : AccountView} (hl : Laid s pid as ix len pidp) (hL : L ∈ as) (hR : R ∈ as)
    (hLl : IsLaunch adapter pid s L) (hRo : ownerOf s R = pid) (hRn : s.readU64 (R + 80) = receiptSize)
    (hO : Only (Allowed s as (CX L R)) s t) (ko : KeptOwned pid as t s') :
    s'.readU64 (R + 88) = t.readU64 (R + 88) ∧ keyAt s' R rLaunch = keyAt t R rLaunch ∧
    word s' R rAmount = word t R rAmount ∧ word s' L lRaised = word t L lRaised ∧
    (∀ a ∈ as, KeptX pid s s' a (CX L R a)) := by
  have oL := (hO.ownerOf hl hL).trans hLl.1
  have oR := (hO.ownerOf hl hR).trans hRo
  have nL : t.readU64 (L + 80) = 744 := (hO.read64h hl hL (o := 80) (by decide)).trans hLl.2.1
  have nR : t.readU64 (R + 80) = 80 := (hO.read64h hl hR (o := 80) (by decide)).trans hRn
  refine ⟨?_, ko.annBytes32 hR oR (o := 8) (by rw [nR]; decide) (by rw [nR]; decide), ?_, ?_, keptX_of hl hO ko⟩
  · have := ko.annRead64 hR oR (o := 0) (by rw [nR]; decide) (by rw [nR]; decide); simpa using this
  · unfold FairPresale.word; rw [ko.annRead64 hR oR (o := 72) (by rw [nR]; decide) (by rw [nR]; decide)]
  · unfold FairPresale.word; rw [ko.annRead64 hL oL (o := 256) (by rw [nL]; decide) (by rw [nL]; decide)]

/-- ContributeSol. -/
theorem contributeSol_eff {pid : Key} {s s' : SvmState} {as : List AccountView} {ix len pidp : UInt64}
    {L R C S : AccountView} {amount : UInt64} (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as)
    (hL : L ∈ as) (hR : R ∈ as) (hC : C ∈ as) (hS : S ∈ as) (h : contributeSol L R C S pidp amount s = .ok () s') :
    ∃ a : UInt64, IsLaunch adapter pid s L ∧ byte s L lState = ANNOUNCED ∧ byte s L lQuote = 0 ∧ word s L lPaidBack = 0 ∧
    0 < a.toNat ∧ (byte s L lFill ≠ 0 → word s L lRaised + a.toNat ≤ word s L lHard) ∧ ownerOf s R = pid ∧ s.readU64 (R + 80) = receiptSize ∧ L ≠ R ∧
    (∃ old : Nat, ((s.readU64 (R + 88) = 0 ∧ old = 0) ∨
        (s.readU64 (R + 88) = receiptMagic ∧ keyOf s L = keyAt s R rLaunch ∧ old = word s R rAmount)) ∧
      word s' R rAmount = old + a.toNat) ∧
    s'.readU64 (R + 88) = receiptMagic ∧ keyAt s' R rLaunch = keyOf s L ∧
    word s' L lRaised = word s L lRaised + a.toNat ∧
    lamports s' L = lamports s L + a.toNat ∧ NotVault s L C ∧ NotVault s L S ∧
    ∀ a ∈ as, KeptX pid s s' a (CX L R a) := by
  unfold contributeSol at h
  obtain ⟨a, s1, h1, h⟩ := bind_ok h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; rw [checkSystemProg_same h2] at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨e, nC⟩ := notVault_nv h2; rw [e] at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨e, nS⟩ := notVault_nv h2; rw [e] at h
  obtain ⟨_, t, h3, h⟩ := bind_ok h
  obtain ⟨hLl, hst, hq, hpb, hmin, hf0, hf1, hRo, hRn, hLR, ⟨old, hold, hw⟩, htag, hkey, hra, hO, H1, hct, -, hsp, hsp'⟩ :=
    contrib_core hl hL hR h1 h3
  obtain ⟨b, t1, h4, h⟩ := bind_ok h; rw [lamports_apply] at h4; obtain ⟨rfl, rfl⟩ := ok_inj h4
  obtain ⟨_, t2, h5, h⟩ := bind_ok h
  obtain ⟨ko, -, -, -, -⟩ := keeps_systemTransfer pid as _ _ _ _ _ _ _ (Laid.placed hl) (by rw [hct]; exact hk)
    ⟨by omega, hsp'⟩ h5
  obtain ⟨x, t3, h6, h⟩ := bind_ok h; rw [lamports_apply] at h6; obtain ⟨hx, e6⟩ := ok_inj h6; rw [← e6] at h
  obtain ⟨y, t4, h7, h⟩ := bind_ok h; obtain ⟨hy, -, e⟩ := checkedAdd64_ok h7; rw [e] at h
  obtain ⟨c, e⟩ := require_ok h; subst e
  obtain ⟨a1, a2, a3, a4, hK⟩ := contrib_after hl hL hR hLl hRo hRn hO ko
  have hb : t.readU64 (L + 72) = s.readU64 (L + 72) := hO.read64h hl hL (o := 72) (by decide)
  have c' : x = y := by simpa using c
  obtain ⟨amp, hfill⟩ := taken_pos (by decide) hmin hf0 hf1
  refine ⟨a, hLl, hst, hq, hpb, amp, hfill, hRo, hRn, hLR,
    ⟨old, hold, a3.trans hw⟩, a1.trans htag, a2.trans hkey, a4.trans hra, ?_,
    nC.of_high H1 (hl.annFit hL) (hl.annFit hC), nS.of_high H1 (hl.annFit hL) (hl.annFit hS), hK⟩
  unfold FairPresale.lamports; rw [hx, c', hy, hb]

/-- ContributeUsdc. -/
theorem contributeUsdc_eff {pid : Key} {s s' : SvmState} {as : List AccountView} {ix len pidp : UInt64}
    {L R C Src Q U P : AccountView} {amount : UInt64} (hl : Laid s pid as ix len pidp)
    (hk : OwnedKept s.cpiHandler pid as) (hL : L ∈ as) (hR : R ∈ as) (hQ : Q ∈ as) (hC : C ∈ as) (hSr : Src ∈ as)
    (hU : U ∈ as) (hP : P ∈ as) (h : contributeUsdc L R C Src Q U P pidp amount s = .ok () s') :
    ∃ a : UInt64, IsLaunch adapter pid s L ∧ byte s L lState = ANNOUNCED ∧ byte s L lQuote = 1 ∧ word s L lPaidBack = 0 ∧
    0 < a.toNat ∧ (byte s L lFill ≠ 0 → word s L lRaised + a.toNat ≤ word s L lHard) ∧ ownerOf s R = pid ∧ s.readU64 (R + 80) = receiptSize ∧ L ≠ R ∧
    (∃ old : Nat, ((s.readU64 (R + 88) = 0 ∧ old = 0) ∨
        (s.readU64 (R + 88) = receiptMagic ∧ keyOf s L = keyAt s R rLaunch ∧ old = word s R rAmount)) ∧
      word s' R rAmount = old + a.toNat) ∧
    s'.readU64 (R + 88) = receiptMagic ∧ keyAt s' R rLaunch = keyOf s L ∧
    word s' L lRaised = word s L lRaised + a.toNat ∧
    keyOf s Q = keyAt s L lQVault ∧ tokenAmount s' Q = tokenAmount s Q + a.toNat ∧
    (ownerOf s Q ≠ pid → tokenOwner s' Q = tokenOwner s Q) ∧ Custodial s' Q ∧
    NotVault s L Src ∧ NotVault s L C ∧ NotVault s L U ∧ NotVault s L P ∧
    ∀ a ∈ as, KeptX pid s s' a (CX L R a) := by
  have fL := hl.annFit hL; have fQ := hl.annFit hQ
  unfold contributeUsdc take at h
  dsimp only at h
  obtain ⟨a, s1, h1, h⟩ := bind_ok h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨e, hkq⟩ := requireKeyAt_ok h2; rw [e] at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; rw [tokenKind_same h2] at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; rw [(require_ok h2).2] at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; rw [(checkOwnedBy_ok h2).1] at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨e, nSr⟩ := notVault_nv h2; rw [e] at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨e, nC⟩ := notVault_nv h2; rw [e] at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨e, nU⟩ := notVault_nv h2; rw [e] at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨e, nP⟩ := notVault_nv h2; rw [e] at h
  obtain ⟨_, t, h3, h⟩ := bind_ok h
  obtain ⟨hLl, hst, hq, hpb, hmin, hf0, hf1, hRo, hRn, hLR, ⟨old, hold, hw⟩, htag, hkey, hra, hO, H1, hct, -, hsp, hsp'⟩ :=
    contrib_core hl hL hR h1 h3
  obtain ⟨_, t1, h4, h⟩ := bind_ok h; rw [readDataU64_apply] at h4; obtain ⟨rfl, rfl⟩ := ok_inj h4
  obtain ⟨_, t1, h4, h⟩ := bind_ok h; rw [readDataU64_apply] at h4; obtain ⟨rfl, rfl⟩ := ok_inj h4
  obtain ⟨_, t1, h4, h⟩ := bind_ok h; rw [readDataU64_apply] at h4; obtain ⟨rfl, rfl⟩ := ok_inj h4
  obtain ⟨_, t1, h4, h⟩ := bind_ok h; rw [readDataU64_apply] at h4; obtain ⟨rfl, rfl⟩ := ok_inj h4
  simp only [loadU8] at h
  have h := load8_ok h
  obtain ⟨_, t5, h5', hr⟩ := bind_ok h
  have h := h5'
  obtain ⟨x, t1, h4, h⟩ := bind_ok h; rw [readDataU64_apply] at h4; obtain ⟨rfl, rfl⟩ := ok_inj h4
  obtain ⟨sw, t1, h4, h⟩ := bind_ok h; obtain ⟨-, -, e⟩ := checkedSub64_ok h4; rw [e] at h
  obtain ⟨y, t1, h4, h⟩ := bind_ok h; rw [readDataU64_apply] at h4; obtain ⟨hy, e4⟩ := ok_inj h4; rw [← e4] at h
  obtain ⟨dw, t1, h4, h⟩ := bind_ok h; obtain ⟨hdw, hnof, e⟩ := checkedAdd64_ok h4; rw [e] at h
  obtain ⟨_, t2, h5, h⟩ := bind_ok h
  obtain ⟨ko, -, -, -, -⟩ := keeps_tokenTransferChecked pid as _ _ _ _ _ _ _ _ _ _ (Laid.placed hl)
    (by rw [hct]; exact hk) ⟨by omega, hsp'⟩ h5
  obtain ⟨_, t3, h6, h⟩ := bind_ok h; obtain ⟨e, -⟩ := requireBalance_ok h6; rw [e] at h
  obtain ⟨e, hb⟩ := requireBalance_ok h; subst e
  obtain ⟨b, t6, h6, hr⟩ := bind_ok hr; obtain ⟨e, hb6⟩ := keyIs_ok h6; rw [e] at hr
  obtain ⟨_, t6, h6, hr⟩ := bind_ok hr; obtain ⟨c6, e⟩ := require_ok h6; rw [e] at hr
  obtain ⟨x7, t6, h6, hr⟩ := bind_ok hr; obtain ⟨e, hx7⟩ := readDataU32_word32 h6; rw [e] at hr
  obtain ⟨x8, t6, h6, hr⟩ := bind_ok hr; obtain ⟨e, hx8⟩ := readDataU32_word32 h6; rw [e] at hr
  obtain ⟨c8, e⟩ := require_ok hr; subst e
  obtain ⟨a1, a2, a3, a4, hK⟩ := contrib_after hl hL hR hLl hRo hRn hO ko
  obtain ⟨amp, hfill⟩ := taken_pos (by decide) hmin hf0 hf1
  -- the quote vault is not the receipt: the receipt's bytes the call kept
  have hQR : Q ≠ R := by
    intro e; subst e
    have oR := (hO.ownerOf hl hQ).trans hRo
    have nR : t.readU64 (Q + 80) = 80 := (hO.read64h hl hQ (o := 80) (by decide)).trans hRn
    have k := ko.annRead64 hQ oR (o := 64) (by rw [nR]; decide) (by rw [nR]; decide)
    rw [hb, hy] at k
    have := congrArg UInt64.toNat k; omega
  have hy' : t.readU64 (Q + 88 + 64) = s.readU64 (Q + 88 + 64) :=
    hO.read64d hl hQ (o := 64) (by have : (64 : UInt64).toNat = 64 := rfl; omega)
      (fun j hj hx => by rcases hx with ⟨-, h1, -⟩ | ⟨e, -⟩
                         · have : (64 : UInt64).toNat = 64 := rfl; omega
                         · exact hQR e)
  have hkq' : keyOf s Q = keyAt s L lQVault := by
    have : lQVault.toNat = 80 := rfl
    have e1 : keyOf s1 Q = keyOf s Q := by
      unfold keyOf; exact H1.annBytes (by rw [toNat_add_small] <;> simp <;> omega) (by rw [toNat_add_small] <;> simp <;> omega)
    have e2 : keyAt s1 L lQVault = keyAt s L lQVault := by
      unfold keyAt
      exact H1.annBytes (by rw [toNat_add_small, toNat_add_small] <;> (try simp) <;> omega)
        (by rw [toNat_add_small, toNat_add_small] <;> (try simp) <;> omega)
    rw [← e1, ← e2]; exact hkq
  -- the quote vault's holder: as the record left it, and the record did not touch it
  have hown : ownerOf s Q ≠ pid → tokenOwner s' Q = tokenOwner s Q := fun ho => by
    have hQL : Q ≠ L := fun e => ho (e ▸ hLl.1)
    have kk : Kit.key s' (Q.dataPtr + 32) = Kit.key t (Q.dataPtr + 32) := by
      rw [hb6.mp c6]; simp only [Kit.key, AccountView.dataPtr, ABI.accDataOffset, UInt64.add_assoc, UInt64.reduceAdd]
    have e1 := key_eq_iff₂.mp kk
    have e2 := hO.key32 hl hQ (o := 32) (fun i hx => by
      rcases hx with ⟨e, -⟩ | ⟨e, -⟩
      · exact hQL e
      · exact hQR e) (by decide)
    exact e1.trans e2
  have c8' : x7 = 0 ∧ x8 = 0 := by simpa using c8
  refine ⟨a, hLl, hst, hq, hpb, amp, hfill, hRo, hRn, hLR, ⟨old, hold, a3.trans hw⟩, a1.trans htag, a2.trans hkey, a4.trans hra,
    hkq', ?_, hown, ⟨by rw [← hx7, c8'.1]; rfl, by rw [← hx8, c8'.2]; rfl⟩,
    nSr.of_high H1 fL (hl.annFit hSr), nC.of_high H1 fL (hl.annFit hC), nU.of_high H1 fL (hl.annFit hU),
    nP.of_high H1 fL (hl.annFit hP), hK⟩
  unfold tokenAmount FairPresale.word; rw [hb, hdw, ← hy, hy']

end LeanLaunch.Proofs.Ann
