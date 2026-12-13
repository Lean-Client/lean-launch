#!/bin/sh
# Build the source proof modules and inspect each theorem's transitive axioms,
# including private and generated theorems. No executable program is built here.
set -eu
cd "$(dirname "$0")/.."
scripts/run.sh lake --no-cache build +LeanLaunch.Proofs.CappedHistory:olean +LeanLaunch.Proofs.Witness:olean
scripts/run.sh lake --no-cache env lean -DwarningAsError=true --stdin <<'LEAN'
import Lean.Util.CollectAxioms
import LeanLaunch.Proofs.CappedHistory
import LeanLaunch.Proofs.Witness

open Lean LeanLaunch LeanLaunch.Proofs LeanLaunch.Proofs.Capped FairPresale LeanSVM

#print axioms entrypoints_eq
#print axioms dispatch_outcome
#print axioms announced_limit
#print axioms trace_slots
#print axioms trace_lock_once
#print axioms refundSol_live

-- Check exact opcode boundaries and reject legacy Announce lengths in both currencies.
example : Settlement 4 ∧ Settlement 5 ∧ Settlement 6 ∧ Settlement 7 ∧ Settlement 8 ∧
    Settlement 9 ∧ Settlement 10 ∧ Settlement 11 ∧ ¬ Settlement 0 ∧ ¬ Settlement 1 ∧
    ¬ Settlement 2 ∧ ¬ Settlement 3 ∧ ¬ Settlement 12 ∧ ¬ Settlement 255 := by
  simp [Settlement]

example {net : Net} {pid : Key} {s t : SvmState} {as : List AccountView} {ix progId : UInt64}
    (hl : Laid s pid as ix 304 progId) (hk : OwnedKept s.cpiHandler pid as)
    (ann : s.readU8 (ix + 0) = 0 ∨ s.readU8 (ix + 0) = 1) :
    dispatchCapped net as ix 304 progId s ≠ .ok () t := by
  intro call
  have out := dispatch_outcome hl hk call
  unfold Outcome at out
  rcases ann with e | e <;> rw [e] at out <;> simp at out <;> exact absurd out.length (by decide)

-- Exercise the actual capped parsed refund branch on the standard's concrete SOL witness.
-- This tests a single step, without assuming a reachable capped history for the fixture.
open LeanLaunch.Proofs.W in
example : outcome (dispatchCapped cpmmMain [l, r, o] ix 1 pidp s0) = true := by
  have tag : Settlement (s0.readU8 (ix + 0)) := by
    have h := f8r_hyps.1
    simp [Settlement, SvmState.readU8, h]
  rw [dispatchCapped_eq _ tag]
  exact outcome_ok

run_cmd do
  let env ← getEnv
  let groups := #[
    (`LeanLaunch.Proofs.Capped, #[
      ``validLimit_iff, ``checkLimit_iff, ``capFromWords_toNat, ``capFromWords_roundtrip,
      ``readCap_eq, ``writeCap_ok, ``requestMinimum_iff, ``allowed_iff,
      ``accepted_total, ``deposits_total, ``seedWord_digit, ``seedWord_ascii,
      ``receiptAddress_ok, ``seeded_unique, ``recordCapped_ok, ``one_receipt,
      ``creditSol_frame, ``creditSol_ok, ``creditUsdc_frame, ``creditUsdc_ok]),
    (`LeanLaunch.Proofs.CappedSettlement, #[
      ``runCapped_eq, ``entrypoints_eq, ``dispatchCapped_eq, ``Settled.v5,
      ``Settled.result, ``Settled.verified, ``Settled.slots, ``limit_fixed,
      ``Settled.keeps_limit, ``refundSol_live, ``writeCap_table]),
    (`LeanLaunch.Proofs.CappedFunding, #[
      ``CreditFrame.funding, ``dispatch_outcome, ``classify]),
    (`LeanLaunch.Proofs.CappedHistory, #[
      ``capped_preserves, ``trace_valid, ``valid_input, ``trace_terms,
      ``trace_handover, ``trace_cpmm_lp, ``trace_slots, ``trace_single_step,
      ``Trace.append, ``recordLimit_eq, ``trace_limit, ``trace_completed,
      ``trace_lock_once, ``announced_limit])]
  let mut count := 0
  let mut named := 0
  for (mod, expected) in groups do
    let some idx := env.getModuleIdx? mod
      | throwError "Missing proof module {mod}"
    for name in expected do
      let some (.thmInfo _) := env.find? name
        | throwError "Missing theorem {name}"
      unless env.getModuleIdxFor? name == some idx do
        throwError "Unexpected module for {name}"
      named := named + 1
    for c in env.header.moduleData[idx]!.constants do
      if c matches .axiomInfo _ then
        throwError "Unexpected axiom declaration {c.name}"
      if c.isTheorem then
        count := count + 1
        for ax in ← collectAxioms c.name do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "Unexpected axiom {ax} in {c.name}"
  unless count ≥ named do
    throwError "Incomplete wallet-cap theorem inventory"
  logInfo m!"Wallet caps passed. Checked {count} theorem declarations, including {named} named results, with standard axioms only."
LEAN
