import LeanLaunch.Proofs.AllSlots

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
  sorry

theorem contributeUsdc_all (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as)
    (hn : 7 ≤ as.length) (amount : UInt64)
    (h : contributeUsdc (acc as 0) (acc as 1) (acc as 2) (acc as 3) (acc as 4) (acc as 5) (acc as 6) pidp amount s =
      .ok () s') : AllSlots net pid s s' as := by
  sorry

theorem reclaim_all (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as) (hn : 7 ≤ as.length)
    (h : reclaim (acc as 0) (acc as 1) (acc as 2) (acc as 3) (acc as 4) (acc as 5) (acc as 6) pidp s = .ok () s') :
    AllSlots net pid s s' as := by
  sorry

theorem teamClaim_all (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as) (hn : 6 ≤ as.length)
    (h : teamClaim (acc as 0) (acc as 1) (acc as 2) (acc as 3) (acc as 4) (acc as 5) pidp s = .ok () s') :
    AllSlots net pid s s' as := by
  sorry

end

end LeanLaunch.Proofs
