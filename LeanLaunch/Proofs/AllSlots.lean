import LeanLaunch.Proofs.Read

/-! The conjunction of every per-step slot's body: what each instruction's theorem (LeanLaunch/Proofs/Ix/) proves
of its runs. -/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale

namespace LeanLaunch.Proofs

/-- Every per-step slot's body, for the build `net`. -/
def AllSlots (net : Net) (pid : Key) (s s' : SvmState) (as : List AccountView) : Prop :=
  F1.Body (consts net) adapter pid s s' as ∧ F3.Body adapter pid s s' as ∧ F4.Body (consts net) adapter pid s s' as ∧
  F5.Body (consts net) adapter pid s s' as ∧
  F6.Body (consts net) adapter (keyBytes net.venueProg) (vaOf net.venue) (vbOf net.venue) pid s s' as ∧
  (net.venue = 1 → F7amm.Body adapter (keyBytes net.venueProg) (lpOf net.venue) pid s s' as) ∧
  (net.venue = 2 → F7cpmm.Body adapter (keyBytes net.venueProg) (keyBytes net.lockProg) (keyBytes net.lockAuth)
    (lpOf net.venue) pid s s' as) ∧
  (net.venue = 3 → F7damm.Body adapter (keyBytes net.venueProg) pid s s' as) ∧ F8a.Body adapter pid s s' as ∧
  F8b.Body adapter pid s s' as ∧ F10.Body adapter pid s s' as ∧ F12.Body adapter pid s s' as ∧
  F8f.Body adapter pid s s' as ∧ H1.Body adapter (keyBytes net.venueProg) (lpOf net.venue) pid s s' as ∧ H2.Body adapter pid s s' as ∧
  C1.Body adapter pid s s' as ∧ F8h.Body adapter pid s s' as

end LeanLaunch.Proofs
