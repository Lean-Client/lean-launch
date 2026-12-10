import LeanLaunch.Proofs.AllSlots

/-!
# F8r: a refund of SOL always goes through

On any machine that holds a RefundSol (data `[7]`) of an open receipt of a refundable SOL launch, sent by anyone,
the program's run succeeds and pays the contributor the receipt's amount and its lamports (`FairPresale.F8r`).
No call is made: nothing is assumed of any other program.
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale

namespace LeanLaunch.Proofs

theorem f8r (net : Net) : F8r adapter (dispatch net) 7 := by
  sorry

end LeanLaunch.Proofs
