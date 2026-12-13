#!/bin/sh
# Check the additional scheduled-release source theorems, including private lemmas.
set -eu
cd "$(dirname "$0")/.."
scripts/run.sh lake --no-cache build +LeanLaunch.Proofs.Scheduled:olean
scripts/run.sh lake --no-cache env lean -DwarningAsError=true --stdin <<'LEAN'
import Lean.Util.CollectAxioms
import LeanLaunch.Proofs.Scheduled

open Lean LeanLaunch.Proofs.Scheduled

run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `LeanLaunch.Proofs.Scheduled
    | throwError "Missing schedule proofs"
  let required := #[``clock_keeps_close, ``gate, ``before_close, ``at_close, ``finalize_time,
    ``deposit_window, ``full_waits, ``entrypoints_time]
  for name in required do
    let some (.thmInfo _) := env.find? name | throwError "Missing theorem {name}"
    unless env.getModuleIdxFor? name == some idx do throwError "Wrong module for {name}"
  let mut count := 0
  for c in env.header.moduleData[idx]!.constants do
    if c matches .axiomInfo _ then throwError "Unexpected axiom {c.name}"
    if c.isTheorem then
      count := count + 1
      for ax in ← collectAxioms c.name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {c.name}"
  unless count ≥ required.size do throwError "Incomplete inventory"
  logInfo m!"Checked {count} schedule theorems using standard axioms."
LEAN
