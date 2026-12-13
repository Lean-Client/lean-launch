import LeanLaunch.Proofs.AllSlots

/-!
# LP fields on instructions other than Finalize and LockLp

Only Announce may create a launch. It records LP terms with a clear completion
flag. The other handlers leave that flag and the finalized status unchanged.
-/

open LeanSVM Kit LeanLaunch FairPresale

namespace LeanLaunch.Proofs

structure NFSlots (net : Net) (pid : Key) (s t : SvmState) (as : List AccountView) : Prop where
  slots : AllSlots net pid s t as
  fresh : ∀ l ∈ as, ¬ IsLaunch adapter pid s l → IsLaunch adapter pid t l →
    byte t l lLpMode = 0 ∧ (net.venue = 2 → byte t l lLpLock ≠ 2) ∧ byte t l lLpDone = 0
  kept : ∀ l ∈ as, IsLaunch adapter pid s l →
    byte t l lLpDone = byte s l lLpDone ∧ (Finalized adapter t l ↔ Finalized adapter s l)

end LeanLaunch.Proofs
