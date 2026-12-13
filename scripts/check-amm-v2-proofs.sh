#!/bin/sh
# Build the source proof module and inspect each theorem's transitive axioms,
# including private and generated theorems. No executable program is built here.
set -eu
cd "$(dirname "$0")/.."
scripts/run.sh lake --no-cache build +LeanLaunch.Proofs.AmmV2Finalize:olean +LeanLaunch.Proofs.AmmV2Time:olean
scripts/run.sh lake --no-cache env lean -DwarningAsError=true --stdin <<'LEAN'
import Lean.Util.CollectAxioms
import LeanLaunch.Proofs.AmmV2Finalize
import LeanLaunch.Proofs.AmmV2Time

open Lean LeanLaunch.Proofs.Venue4

run_cmd do
  let env ← getEnv
  let inventory : Array (Name × Array Name) := #[
    (`LeanLaunch.Proofs.AmmV2Settlement, #[``verifyPool_ok, ``finalize_ok]),
    (`LeanLaunch.Proofs.AmmV2Time, #[``native_time, ``admission_keeps, ``entrypoints_time]),
    (`LeanLaunch.Proofs.AmmV2Finalize, #[``trace_ok, ``Trace.settled, ``Trace.result, ``finalize_settlement])]
  for (mod, expected) in inventory do
    let some idx := env.getModuleIdx? mod
      | throwError "Missing venue-4 proof module {mod}"
    for name in expected do
      let some (.thmInfo _) := env.find? name
        | throwError "Missing theorem {name}"
      unless env.getModuleIdxFor? name == some idx do
        throwError "Unexpected module for {name}"
    let mut count := 0
    for c in env.header.moduleData[idx]!.constants do
      if c matches .axiomInfo _ then
        throwError "Unexpected axiom declaration {c.name}"
      if c.isTheorem then
        count := count + 1
        for ax in ← collectAxioms c.name do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "Unexpected axiom {ax} in {c.name}"
    unless count ≥ expected.size do
      throwError "Incomplete venue-4 theorem inventory"
    logInfo m!"{mod} passed. Checked {count} theorem declarations, including {expected.size} named results, with standard axioms only."
LEAN
