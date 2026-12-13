import LeanLaunch.Proofs.Ix.Claims
open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale
namespace LeanLaunch.Proofs
open Claims
variable {s t : SvmState} {pidp : Ptr}

theorem finalizeBegin_state {a : FinAccs} {p : ProtoAccs} {pool : AccountView} {kind : UInt8} {o : Offer}
    (h : finalizeBegin a p pool kind pidp s = .ok o t) :
    IsLaunch adapter (bytesAt s.mem pidp 32) s a.launch ∧ byte s a.launch lState = ANNOUNCED := by
  unfold finalizeBegin at h
  obtain ⟨_, t1, g1, k1⟩ := bind_ok h
  obtain ⟨e1, hl⟩ := checkLaunch_ok rfl g1
  subst t1
  obtain ⟨_, _, g2, _⟩ := bind_ok k1
  exact ⟨hl, (requireState_ok g2).2⟩

theorem lockLp_state {launch payer auth venueProg pool lpMint lpAcct vault0 vault1 spl sysProg ataProg rent lpDest lpOut
    lockProg lockAuth nftMint locked lockVault metadata metaProg : AccountView}
    (h : lockLp launch payer auth venueProg pool lpMint lpAcct vault0 vault1 spl sysProg ataProg rent lpDest lpOut
      lockProg lockAuth nftMint locked lockVault metadata metaProg pidp s = .ok () t) :
    IsLaunch adapter (bytesAt s.mem pidp 32) s launch ∧ byte s launch lState = FINALIZED ∧
    byte s launch lVenue = 2 ∧ byte s launch lLpDone = 0 := by
  unfold lockLp at h
  obtain ⟨_, t1, g1, k1⟩ := bind_ok h
  obtain ⟨e1, hl⟩ := checkLaunch_ok rfl g1
  subst t1
  obtain ⟨_, t2, g2, k2⟩ := bind_ok k1
  obtain ⟨e2, hs⟩ := requireState_ok g2
  subst t2
  obtain ⟨_, _, g3, k3⟩ := bind_ok k2
  cases g3
  obtain ⟨_, _, g4, k4⟩ := bind_ok k3
  cases g4
  obtain ⟨_, _, g5, _⟩ := bind_ok k4
  have hc := (require_ok g5).1
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  exact ⟨hl, hs, hc⟩

end LeanLaunch.Proofs
