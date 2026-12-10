import LeanLaunch.Proofs.AllSlots

/-! Finalize, on each venue: every slot's body of every run (`AllSlots`). -/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale

namespace LeanLaunch.Proofs

section
variable {net : Net} {pid : Key} {s s' : SvmState} {as : List AccountView} {ix len pidp : UInt64}

/-- Finalize, on the build's venue. -/
theorem finalize_all (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as)
    (hn : (if net.venue == 1 then 19 else if net.venue == 3 then 22 else 24) ≤ as.length)
    (hv : net.venue = 1 ∨ net.venue = 2 ∨ net.venue = 3)
    (h : finalizeParsed net as ix len pidp s = .ok () s') : AllSlots net pid s s' as := by
  sorry

end

end LeanLaunch.Proofs
