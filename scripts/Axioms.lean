import LeanLaunch

/-! `make proofs`: the slots as the standard states them, for the mainnet CPMM build (`cpmmMain`; the others are the
same theorems at another `Net`), and what each rests on. Lean's three standard axioms are `propext`,
`Classical.choice`, `Quot.sound`; anything else (`sorryAx` for an unfinished proof) would be printed here.

v5: the slots are proven of every run of the program but Finalize and LockLp (`dispatchNF`; LeanLaunch/Proofs/Slots.lean
says why); F8r of the program itself (`dispatch`). -/

open LeanLaunch LeanLaunch.Proofs FairPresale

#check (f1 cpmmMain : F1 (consts cpmmMain) adapter (dispatchNF cpmmMain))
#check (h1 cpmmMain : H1 adapter (dispatchNF cpmmMain) (keyBytes Keys.cpmmMain) 136)
#check (f7cpmm cpmmMain rfl : F7cpmm adapter (dispatchNF cpmmMain) (keyBytes Keys.cpmmMain) (keyBytes Keys.lockMain)
  (keyBytes Keys.lockAuthMain) 136)
#print axioms dispatch_all
#print axioms f1
#print axioms f3
#print axioms f4
#print axioms f5
#print axioms f6
#print axioms f7amm
#print axioms f7cpmm
#print axioms f7damm
#print axioms f8a
#print axioms f8b
#print axioms f8f
#print axioms f8h
#print axioms f8r
#print axioms LeanLaunch.Proofs.announce_terms
#print axioms f10
#print axioms f12
#print axioms h1
#print axioms h2
#print axioms c1
#print axioms vestedAt_le
#print axioms fee_split
#print axioms shares_le
-- the witness: a RefundSol run evaluated by the kernel on a machine the runtime could lay out
#print axioms LeanLaunch.Proofs.run
#print axioms LeanLaunch.Proofs.run_of_f8r
