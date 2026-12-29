import FDBRibosome.InferenceBounds
import FDBRibosome.KineticBlock
import FDBRibosome.ReturningSlots
import FDBRibosome.Task
import FDBRibosome.ProductionBudget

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

/-! ## V3 task, returning-slot and production-budget results -/

/-- info: 'FDBRibosome.OutputTask.scan_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FDBRibosome.OutputTask.scan_append

/-- info: 'FDBRibosome.OutputTask.scan_balance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FDBRibosome.OutputTask.scan_balance

/-- info: 'FDBRibosome.OutputTask.closed_balance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FDBRibosome.OutputTask.closed_balance

/-- info: 'FDBRibosome.OutputTask.oneGroup_effect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FDBRibosome.OutputTask.oneGroup_effect

/-- info: 'FDBRibosome.OutputTask.no_commit_of_both_phases' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FDBRibosome.OutputTask.no_commit_of_both_phases

/-- info: 'FDBRibosome.Machine.CouplingCertificate.scan_run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FDBRibosome.Machine.CouplingCertificate.scan_run

/-- info: 'FDBRibosome.Machine.CouplingCertificate.strictCoupling' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FDBRibosome.Machine.CouplingCertificate.strictCoupling

/-- info: 'FDBRibosome.Machine.StrictCoupling.prefix_balance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FDBRibosome.Machine.StrictCoupling.prefix_balance

/-- info: 'FDBRibosome.Machine.StrictCoupling.reset_clear' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FDBRibosome.Machine.StrictCoupling.reset_clear

/-- info: 'FDBRibosome.Machine.StrictCoupling.reset_balance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FDBRibosome.Machine.StrictCoupling.reset_balance

/-- info: 'FDBRibosome.Machine.StrictCoupling.not_subsingleton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FDBRibosome.Machine.StrictCoupling.not_subsingleton

/-- info: 'FDBRibosome.Machine.orderedControl_productive_and_coupled' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FDBRibosome.Machine.orderedControl_productive_and_coupled

/-- info: 'FDBRibosome.Machine.productive_filters_do_not_imply_strictCoupling' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FDBRibosome.Machine.productive_filters_do_not_imply_strictCoupling

/-- info: 'FDBRibosome.Machine.returningSlot_iff_closed_walk' does not depend on any axioms -/
#guard_msgs in
#print axioms FDBRibosome.Machine.returningSlot_iff_closed_walk

/-- info: 'FDBRibosome.Machine.returningSlot_of_mem_trace' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FDBRibosome.Machine.returningSlot_of_mem_trace

/-- info: 'FDBRibosome.Machine.closed_trace_of_returningSlot' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FDBRibosome.Machine.closed_trace_of_returningSlot

/-- info: 'FDBRibosome.Machine.F2_iff_returning_slots' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FDBRibosome.Machine.F2_iff_returning_slots

/-- info: 'FDBRibosome.Machine.withOutputs_run' does not depend on any axioms -/
#guard_msgs in
#print axioms FDBRibosome.Machine.withOutputs_run

/-- info: 'FDBRibosome.Machine.withOutputs_F1' does not depend on any axioms -/
#guard_msgs in
#print axioms FDBRibosome.Machine.withOutputs_F1

/-- info: 'FDBRibosome.Machine.withOutputs_returningSlot' does not depend on any axioms -/
#guard_msgs in
#print axioms FDBRibosome.Machine.withOutputs_returningSlot

/-- info: 'FDBRibosome.Machine.F2_iff_of_agree_on_returning_slots' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FDBRibosome.Machine.F2_iff_of_agree_on_returning_slots

/-- info: 'FDBRibosome.ProductionBudget.budget_of_demand_capacity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FDBRibosome.ProductionBudget.budget_of_demand_capacity

/-- info: 'FDBRibosome.ProductionBudget.budget_iff_cost_le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FDBRibosome.ProductionBudget.budget_iff_cost_le

/-- info: 'FDBRibosome.ProductionBudget.cost_le_of_demand_capacity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FDBRibosome.ProductionBudget.cost_le_of_demand_capacity

/-- info: 'FDBRibosome.ProductionBudget.demand_mono_cost' does not depend on any axioms -/
#guard_msgs in
#print axioms FDBRibosome.ProductionBudget.demand_mono_cost

/-- info: 'FDBRibosome.ProductionBudget.demand_mono_growth' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FDBRibosome.ProductionBudget.demand_mono_growth

/-- info: 'FDBRibosome.ProductionBudget.demand_of_zero_growth' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FDBRibosome.ProductionBudget.demand_of_zero_growth

/-- info: 'FDBRibosome.ProductionBudget.budget_of_zero_growth' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FDBRibosome.ProductionBudget.budget_of_zero_growth

/-- info: 'FDBRibosome.ProductionBudget.zero_growth_cost_unbounded' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FDBRibosome.ProductionBudget.zero_growth_cost_unbounded
