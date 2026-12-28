import FDBLean.Flagship

/-!
# FDBLean.FlagshipAxiomAudit

A build-time gate for the numbered results.

`#assert_standard_axioms` collects every axiom a theorem depends on and
fails the build if any of them is not one of Lean's three standard axioms
`propext`, `Classical.choice` and `Quot.sound`. A proof resting on `sorry`
would report `sorryAx`; a proof using `native_decide` would report
`Lean.ofReduceBool`. Either stops the build here.

`FDBLean.AxiomAudit` prints the axioms of selected theorems for a reader.
This file enforces them.
-/

open Lean Elab Command in
/--
`#assert_standard_axioms t₁ t₂ …` fails unless each named theorem depends
only on `propext`, `Classical.choice` and `Quot.sound`.
-/
elab "#assert_standard_axioms " ids:ident+ : command => do
  for id in ids do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let axioms ← collectAxioms name
    for a in axioms do
      unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
        throwErrorAt id "{name} depends on the non-standard axiom {a}"
    logInfoAt id m!"{name}: standard axioms only ({axioms.toList})"

#assert_standard_axioms
  FDBLean.Flagship.proposition_1
  FDBLean.Flagship.proposition_2
  FDBLean.Flagship.theorem_3
  FDBLean.Flagship.theorem_4
  FDBLean.Flagship.theorem_5
  FDBLean.Flagship.proposition_6
  FDBLean.Flagship.theorem_7
  FDBLean.Flagship.corollary_8
  FDBLean.Flagship.corollary_9
  FDBLean.Flagship.proposition_10
  FDBLean.Flagship.proposition_11
  FDBLean.steric_gauge_summary
  FDBLean.theorem7_for_sequences
  FDBLean.nonempty_admissible_edit_cases
  FDBLean.generic_codons_seven_by_six
