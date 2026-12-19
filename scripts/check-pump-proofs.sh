#!/bin/sh
# Build the source proof module and inspect each theorem's transitive axioms,
# including private and generated theorems. No executable program is built here.
set -eu
cd "$(dirname "$0")/.."
scripts/run.sh lake --no-cache build +LeanLaunch.Proofs.Pump:olean
scripts/run.sh lake --no-cache env lean -DwarningAsError=true --stdin <<'LEAN'
import Lean.Util.CollectAxioms
import LeanLaunch.Proofs.Pump

open Lean LeanLaunch.Proofs.Pump

run_cmd do
  let env ← getEnv
  let inventory : Array (Name × Array Name) := #[
    (`LeanLaunch.Proofs.Pump, #[``gross_limit_iff, ``grossLimit_ok, ``booking, ``fee_split,
      ``prorata_le, ``settlement, ``quote_inverse, ``correction,
      ``quoteCost_ok, ``purchase_ok, ``shares_ok, ``book_ok,
      ``claims_le_of_book])]
  for (mod, expected) in inventory do
    let some idx := env.getModuleIdx? mod
      | throwError "Missing Pump proof module {mod}"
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
      throwError "Incomplete Pump theorem inventory"
    logInfo m!"{mod} passed. Checked {count} theorem declarations, including {expected.size} named results, with standard axioms only."
LEAN
