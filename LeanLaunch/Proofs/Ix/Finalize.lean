import LeanLaunch.Proofs.AllSlots

/-! Finalize, on each venue: every slot's body of every run (`AllSlots`). -/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale

namespace LeanLaunch.Proofs

section
variable {net : Net} {pid : Key} {s s' : SvmState} {as : List AccountView} {ix len pidp : UInt64}

/-- Finalize, on the build's venue, with the six protocol accounts after the venue's when the launch pins one. -/
theorem finalize_all (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as)
    (hn : (accountsOf net.venue 4).toNat ≤ as.length)
    (hp : protoOf s as = true → (accountsOf net.venue 4).toNat + 6 ≤ as.length)
    (hv : net.venue = 1 ∨ net.venue = 2 ∨ net.venue = 3)
    (h : finalizeParsed net as ix len pidp s = .ok () s') : AllSlots net pid s s' as := by
  sorry

end

end LeanLaunch.Proofs
