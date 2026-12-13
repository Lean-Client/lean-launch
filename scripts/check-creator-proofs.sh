#!/bin/sh
# Build the source proof module and inspect each theorem's transitive axioms,
# including private and generated theorems. No executable program is built here.
set -eu
cd "$(dirname "$0")/.."
scripts/run.sh lake --no-cache build +LeanLaunch.Proofs.CreatorCap:olean
scripts/run.sh lake --no-cache env lean -DwarningAsError=true --stdin <<'LEAN'
import Lean.Util.CollectAxioms
import LeanLaunch.Proofs.CreatorCap

open Lean LeanLaunch.Proofs.CreatorCap

run_cmd do
  let env ← getEnv
  let inventory : Array (Name × Array Name) := #[
    (`LeanLaunch.Proofs.CreatorCap, #[``capBasis_eq, ``quotient, ``opening, ``rounding, ``bounded, ``growth, ``allowed_iff, ``accepted, ``minimum_iff, ``two_percent, ``funded_wallets])]
  for (mod, expected) in inventory do
    let some idx := env.getModuleIdx? mod
      | throwError "Missing creator proof module {mod}"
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
      throwError "Incomplete creator theorem inventory"
    logInfo m!"{mod} passed. Checked {count} theorem declarations, including {expected.size} named results, with standard axioms only."
LEAN
