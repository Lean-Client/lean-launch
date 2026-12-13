#!/bin/sh
# Build the source proof module and inspect each theorem's transitive axioms,
# including private and generated theorems. No executable program is built here.
set -eu
cd "$(dirname "$0")/.."
scripts/run.sh lake --no-cache build +LeanLaunch.Proofs.Capped:olean
scripts/run.sh lake --no-cache env lean -DwarningAsError=true --stdin <<'LEAN'
import Lean.Util.CollectAxioms
import LeanLaunch.Proofs.Capped

open Lean LeanLaunch.Proofs.Capped

run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `LeanLaunch.Proofs.Capped
    | throwError "Missing wallet-cap proof module"
  let expected := #[``validLimit_iff, ``checkLimit_iff, ``capFromWords_toNat, ``capFromWords_roundtrip,
    ``readCap_eq, ``writeCap_ok, ``requestMinimum_iff, ``allowed_iff, ``accepted_total, ``deposits_total,
    ``seedWord_digit, ``seedWord_ascii, ``receiptAddress_ok, ``seeded_unique, ``recordCapped_ok,
    ``one_receipt, ``creditSol_ok, ``creditUsdc_ok]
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
    throwError "Incomplete wallet-cap theorem inventory"
  logInfo m!"Wallet caps passed. Checked {count} theorem declarations, including {expected.size} named results, with standard axioms only."
LEAN
