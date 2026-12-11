import LeanLaunch

/-! `make proofs`: the slots as the standard states them, for the mainnet CPMM build (`cpmmMain`; the others are the
same theorems at another `Net`), and what each rests on. Lean's three standard axioms are `propext`,
`Classical.choice`, `Quot.sound`; anything else (`sorryAx` for an unfinished proof) would be printed here. -/

open LeanLaunch LeanLaunch.Proofs FairPresale

#check (f1 cpmmMain (by decide) : F1 (consts cpmmMain) adapter (dispatch cpmmMain))
#check (h1 cpmmMain (by decide) : H1 adapter (dispatch cpmmMain))
#print axioms dispatch_all
#print axioms f1
#print axioms f3
#print axioms f4
#print axioms f5
#print axioms f6
#print axioms f7burn
#print axioms f7lock
#print axioms f8a
#print axioms f8b
#print axioms f8f
#print axioms f8r
#print axioms f10
#print axioms f12
#print axioms h1
#print axioms h2
#print axioms vestedAt_le
#print axioms fee_split
#print axioms shares_le
#print axioms LeanLaunch.Proofs.finalize_all
-- the witnesses: a RefundSol run and Finalize's checks, evaluated by the kernel on machines the runtime could lay out
#print axioms LeanLaunch.Proofs.run
#print axioms LeanLaunch.Proofs.run_of_f8r
#print axioms LeanLaunch.Proofs.WF.begin
