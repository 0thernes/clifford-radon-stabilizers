-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

module

meta import Lean
import PalomarSolution
import CliffordRadon.NonVacuity
import CliffordRadon.AdversarialTests

/-!
# Exhaustive Metaprogrammatic Axiom Audit (`VerifyAllDecls.lean`)

Sweeps **EVERY single declaration** in the Lean 4 environment under the project
namespaces (`CliffordRadon.*`, `Challenge.*`, `Solution.*`) using `Lean.collectAxioms`,
and aborts with a hard compiler error if ANY declaration (theorem, lemma, def, or
auxiliary helper) depends on `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`,
or any axiom outside `{propext, Classical.choice, Quot.sound}`.
-/

open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let prefixes : List String := ["CliffordRadon.", "Challenge.", "Solution."]
  let mut checked : Nat := 0
  let mut bad : List (Name × List Name) := []
  for (name, _) in env.constants.map₁.toList do
    let s := name.toString
    if prefixes.any (fun p => s.startsWith p) then
      checked := checked + 1
      let axioms ← collectAxioms name
      let extra := axioms.toList.filter (fun ax => !allowed.contains ax)
      if !extra.isEmpty then
        bad := (name, extra) :: bad
  if !bad.isEmpty then
    let msg := String.intercalate "\n" (bad.map (fun (n, axs) => s!"FORBIDDEN AXIOMS in {n}: {axs}"))
    throwError "VerifyAllDecls FAILED:\n{msg}"
  if checked < 100 then
    throwError "VerifyAllDecls sanity check FAILED: expected >= 100 project declarations, found only {checked}"
  IO.println s!"VerifyAllDecls PASS: audited ALL {checked} project declarations — 0 sorryAx, 0 custom axioms, strictly within [propext, Classical.choice, Quot.sound]"
