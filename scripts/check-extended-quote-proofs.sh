#!/bin/sh
# Build the source proof module and inspect each theorem's transitive axioms,
# including private and generated theorems. No executable program is built here.
set -eu
cd "$(dirname "$0")/.."
scripts/run.sh lake --no-cache build +LeanLaunch.Proofs.ExtendedQuote:olean
scripts/run.sh lake --no-cache env lean -DwarningAsError=true --stdin <<'LEAN'
import Lean.Util.CollectAxioms
import LeanLaunch.Proofs.ExtendedQuote

open Lean LeanLaunch.Proofs.ExtendedQuote

run_cmd do
  let env ← getEnv
  let inventory : Array (Name × Array Name) := #[
    (`LeanLaunch.Proofs.ExtendedQuote, #[``received_ok, ``positive_credit, ``fee_conservation, ``mintTag_ok,
      ``accountTag_ok, ``no_mint_close_or_delegate, ``leg_ok, ``mint_ok, ``token_ok,
      ``recipients_ok, ``bound_ok, ``no_substitution, ``excessFloor_zero_iff, ``zero_net_requires_opt_in])]
  for (mod, expected) in inventory do
    let some idx := env.getModuleIdx? mod
      | throwError "Missing quote proof module {mod}"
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
      throwError "Incomplete quote theorem inventory"
    logInfo m!"{mod} passed. Checked {count} theorem declarations, including {expected.size} named results, with standard axioms only."
LEAN
