import LeanLaunch

/-! `make proofs`: the slots as the standard states them, for the mainnet CPMM build (`cpmmMain`; the others are the
same theorems at another `Net`), and what each rests on. Lean's three standard axioms are `propext`,
`Classical.choice`, `Quot.sound`; anything else (`sorryAx` for an unfinished proof) would be printed here.

The first group concerns the restricted dispatcher. The full dispatch results, including
Finalize and LockLp, are checked below. -/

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
#print axioms LeanLaunch.Proofs.RefundHistory.unique
#print axioms LeanLaunch.Proofs.RefundHistory.conserved
#print axioms LeanLaunch.Proofs.RefundHistory.refund_of_history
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

-- Handler postconditions used by the full v5 dispatcher.
#print axioms LeanLaunch.Proofs.finalizeBegin_state
#print axioms LeanLaunch.Proofs.lockLp_state
#print axioms LeanLaunch.Proofs.Fin.finalizeBegin_ok
#print axioms LeanLaunch.Proofs.Fin.finalizeEnd_ok
#print axioms LeanLaunch.Proofs.Fin.cpmmLocked_ok
#print axioms LeanLaunch.Proofs.Fin.lpEnd_ok
#print axioms LeanLaunch.Proofs.Fin.checkPosition_ok
#print axioms LeanLaunch.Proofs.Fin.V5.lockLp_result
#print axioms LeanLaunch.Proofs.Fin.V5.lockLp_mode
#print axioms LeanLaunch.Proofs.Fin.V5.finalizeCpmm_result
#print axioms LeanLaunch.Proofs.Fin.V5.finalizeAmm_result
#print axioms LeanLaunch.Proofs.Fin.V5.finalizeDamm_result


-- The actual dispatcher, including both LP instructions.
#print axioms LeanLaunch.Proofs.Fin.V5.dispatch_result
#print axioms LeanLaunch.Proofs.Fin.V5.finalize_slots
#print axioms LeanLaunch.Proofs.Fin.V5.dispatch_lock
#print axioms LeanLaunch.Proofs.Fin.V5.Locked.flag
#print axioms LeanLaunch.Proofs.Fin.V5.Locked.no_repeat
#print axioms LeanLaunch.Proofs.Fin.V5.dispatch_verified
#print axioms LeanLaunch.Proofs.Fin.V5.ammMain_verified
#print axioms LeanLaunch.Proofs.Fin.V5.cpmmMain_verified
#print axioms LeanLaunch.Proofs.Fin.V5.dammMain_verified
#print axioms LeanLaunch.Proofs.Fin.V5.ammDev_verified
#print axioms LeanLaunch.Proofs.Fin.V5.cpmmDev_verified
#print axioms LeanLaunch.Proofs.Fin.V5.dammDev_verified
#print axioms LeanLaunch.Proofs.Fin.V5.dispatch_amm_lp
#print axioms LeanLaunch.Proofs.Fin.V5.dispatch_damm_lp
#print axioms LeanLaunch.Proofs.Fin.V5.dispatch_cpmm_lp
#print axioms LeanLaunch.Proofs.Fin.V5.dispatch_handover
#print axioms LeanLaunch.Proofs.Fin.V5.dispatch_custody
#print axioms LeanLaunch.Proofs.Fin.V5.dispatch_slots

-- The actual v5 dispatcher over histories of full address-indexed launch records.
#print axioms LeanLaunch.Proofs.announce_records
#print axioms LeanLaunch.Proofs.dispatch_nf_records
#print axioms LeanLaunch.Proofs.Fin.V5.dispatch_preserves
#print axioms LeanLaunch.Proofs.Fin.V5.reachable_valid
#print axioms LeanLaunch.Proofs.Fin.V5.reachable_terms
#print axioms LeanLaunch.Proofs.Fin.V5.reachable_handover
#print axioms LeanLaunch.Proofs.Fin.V5.reachable_cpmm_lp
#print axioms LeanLaunch.Proofs.Fin.V5.reachable_slots
#print axioms LeanLaunch.Proofs.Fin.V5.reachable_single_step
#print axioms LeanLaunch.Proofs.Fin.V5.completed_persists
#print axioms LeanLaunch.Proofs.Fin.V5.lock_once
