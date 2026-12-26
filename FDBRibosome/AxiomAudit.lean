import FDBRibosome.InferenceBounds
import FDBRibosome.KineticBlock

/-!
# FDBRibosome.AxiomAudit

A build-time gate. Each `#guard_msgs` block below fails the build if the
axioms of the named theorem differ from the list written above it. A proof
that used `sorry` would report `sorryAx`; a proof that used `native_decide`
would report a compiler-trust axiom. Either would break this file.

No theorem in this target depends on anything beyond Lean's three standard
axioms, and several depend on none.
-/

/-- info: 'FDBRibosome.prop9_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FDBRibosome.prop9_lower_bound

/-- info: 'FDBRibosome.prop9_equality_iff_exhaustive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FDBRibosome.prop9_equality_iff_exhaustive

/-- info: 'FDBRibosome.coarsen_surjective' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms FDBRibosome.coarsen_surjective

/-- info: 'FDBRibosome.prop10_coarsening_cannot_add_classes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FDBRibosome.prop10_coarsening_cannot_add_classes

/-- info: 'FDBRibosome.Machine.lemma16_F1' does not depend on any axioms -/
#guard_msgs in
#print axioms FDBRibosome.Machine.lemma16_F1

/-- info: 'FDBRibosome.Machine.lemma16_F2_corrected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FDBRibosome.Machine.lemma16_F2_corrected

/-- info: 'FDBRibosome.Machine.lemma16_F2_clause_as_worded_fails' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FDBRibosome.Machine.lemma16_F2_clause_as_worded_fails

/-- info: 'FDBRibosome.Machine.lemma16_trivial_automorphisms' does not depend on any axioms -/
#guard_msgs in
#print axioms FDBRibosome.Machine.lemma16_trivial_automorphisms

/-- info: 'FDBRibosome.Machine.lemma16_relabeling_is_free' does not depend on any axioms -/
#guard_msgs in
#print axioms FDBRibosome.Machine.lemma16_relabeling_is_free

/-- info: 'FDBRibosome.Machine.lemma16_F2_alternation_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FDBRibosome.Machine.lemma16_F2_alternation_bound

/-- info: 'FDBRibosome.Machine.lemma16_F2_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FDBRibosome.Machine.lemma16_F2_dichotomy

/-- info: 'FDBRibosome.Machine.lemma16_orbit_listing_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FDBRibosome.Machine.lemma16_orbit_listing_nodup

/-- info: 'FDBRibosome.KineticBlock.star_left_steps' does not depend on any axioms -/
#guard_msgs in
#print axioms FDBRibosome.KineticBlock.star_left_steps

/-- info: 'FDBRibosome.KineticBlock.star_right_steps' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FDBRibosome.KineticBlock.star_right_steps

/-- info: 'FDBRibosome.KineticBlock.star_not_associative' does not depend on any axioms -/
#guard_msgs in
#print axioms FDBRibosome.KineticBlock.star_not_associative

/-- info: 'FDBRibosome.KineticBlock.proposition_III' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FDBRibosome.KineticBlock.proposition_III
