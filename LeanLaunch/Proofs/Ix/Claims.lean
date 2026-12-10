import LeanLaunch.Proofs.AllSlots

/-! Refund and Claim (SOL, USDC): every slot's body of every run (`AllSlots`). -/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale

namespace LeanLaunch.Proofs

section
variable {net : Net} {pid : Key} {s s' : SvmState} {as : List AccountView} {ix len pidp : UInt64}

theorem refundSol_all (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as) (hn : 3 ≤ as.length)
    (h : refundSol (acc as 0) (acc as 1) (acc as 2) pidp s = .ok () s') : AllSlots net pid s s' as := by
  sorry

theorem refundUsdc_all (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as) (hn : 8 ≤ as.length)
    (h : refundUsdc (acc as 0) (acc as 1) (acc as 2) (acc as 3) (acc as 4) (acc as 5) (acc as 6) (acc as 7) pidp s =
      .ok () s') : AllSlots net pid s s' as := by
  sorry

theorem claimSol_all (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as) (hn : 8 ≤ as.length)
    (h : claimSol (acc as 0) (acc as 1) (acc as 2) (acc as 3) (acc as 4) (acc as 5) (acc as 6) (acc as 7) pidp s =
      .ok () s') : AllSlots net pid s s' as := by
  sorry

theorem claimUsdc_all (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as) (hn : 12 ≤ as.length)
    (h : claimUsdc (acc as 0) (acc as 1) (acc as 2) (acc as 3) (acc as 4) (acc as 5) (acc as 6) (acc as 7) (acc as 8)
      (acc as 9) (acc as 10) (acc as 11) pidp s = .ok () s') : AllSlots net pid s s' as := by
  sorry

end

end LeanLaunch.Proofs
