# V3 papers and APS V16b: formal alignment

Date: 28 December 2026. Starting revision:
`640d5cd9ad5f45ca61579aba3a29aa2c7cdf6b47`.

This pass follows the Ribosome V3 main paper and SI, the accepted
physical-editing/canonical-readout correction to the flagship paper, and the
APS Atlanta V16b deck. The organizing question concerns information-directed
construction. Reproduction is one use of that capacity. Ordered execution
and production cost are therefore separate formal layers.

## Physical editing and canonical readout

The four-base `Base` type and its algebraic theorems are retained.
`PhysicalEditing.EditedBase` adds inosine as a distinct physical value.
The physical edit sends A to I and C to U. The declared mRNA readout sends
I to G and fixes canonical values.

| Updated claim | Declaration in `FDBLean.PhysicalEditing` |
|---|---|
| Canonical recoding is the readout of physical editing | `readout_edit` |
| Equal readouts do not identify the physical molecules | `readout_not_injective` |
| Physical fixed set is I, G, U | `physical_fixed_iff`, `full_edit_fixed_iff` |
| Physical and readout fixed-point conditions correspond | `readout_fixed_iff`, `full_edit_closure` |
| Readout preserves R and M; the reference-contact label changes at I | `readout_trait_boundary` |
| Physical ring is preserved; reference-contact S changes only for C→U | `physical_edit_traits`, `physical_and_readout_editing` |
| Canonical parity does not extend unchanged to physical inosine | `physical_parity_iff_inosine`, `physical_edit_parity` |
| Physical M recovers the admissible mask | `physical_M_recovers_mask` |
| Masks and edit sequences commute with readout | `readout_editCodon`, `readout_editSeq` |
| Complement transport is a canonical-readout statement | `readout_complement_transport` |

The physical tables, selected channels and readout map are declared inputs;
the theorems establish their consequences. The contact table uses specified
reference pairs, including I·C. It is not a context-independent bond count
for an isolated base. No four-element torsor is assigned to the five-state
physical alphabet. Existing canonical S-mask recovery, parity, G/U
absorption and completed-matching theorems retain their canonical scope.

## General ordered execution

`FDBRibosome.Task` implements the output-contract portion of Definition 1
and the strict all-runs coupling screen in SI S9. It uses no growth demand,
construction cost, biological anatomy or empirical translation table.

| Requirement or consequence | Declaration |
|---|---|
| Monitor one pending commitment until its matching advance | `OutputTask.step`, `OutputTask.scan` |
| One accepted group gives one extension and one pointer movement | `OutputTask.OneGroup`, `OutputTask.oneGroup_effect` |
| Every finite run obeys the strict ordering screen | `Machine.StrictCoupling` |
| A state-phase assignment suffices to certify the screen | `Machine.CouplingCertificate`, `CouplingCertificate.strictCoupling` |
| A legal prefix has zero or one unmatched commitment | `StrictCoupling.prefix_balance` |
| Under F2, every return to reset clears pending commitment | `StrictCoupling.reset_clear`, `StrictCoupling.reset_balance` |
| Strict productive execution requires distinguishable states | `StrictCoupling.not_subsingleton` |
| Reachability and cyclic productivity alone do not imply ordering | `productive_filters_do_not_imply_strictCoupling` |
| A concrete retained-phase machine satisfies both requirements | `orderedControl_productive_and_coupled` |

The state-necessity result follows from the strict all-runs task. It is not
the kinetic proofreading bound or a three-register necessity result. It
constrains the total state space S; it does not independently bound the
control factor Q or the register factor R. The
phase certificate is sufficient; its completeness is not assumed.
Strict coupling is a zero-violation structural condition. A candidate that
fails it remains eligible for a finite-error kinetic test. No kinetic
exclusion follows from this screen alone.

## Returning slots and larger counts

`FDBRibosome.ReturningSlots` defines a returning slot as one whose
destination has a path to reset. Under F1, every such slot has a reachable
source. `F2_iff_returning_slots` proves that F2 holds exactly when returning
slots include a commit and an advance. The proof constructs closed words
through those slots. `F2_iff_of_agree_on_returning_slots` proves that labels
on all other slots can vary without changing F2.

This formalizes the SI S6 paper proof behind counting without listing.
F2 still permits either output order and intermediate reset visits.
The finite inclusion–exclusion cardinality formula, graph-generator
completeness and numeric six-state count are not yet kernel-certified by
this module. Their computational verification record remains in the paper.

## Production as an additional constraint

`FDBRibosome.ProductionBudget` formalizes the aggregate implication in
Eqs. 5–6 using exact nonnegative rational rates and integer cost/path depth
in declared units:

`g*c ≤ v` and `L*v ≤ k` imply `g*L*c ≤ k`.

`budget_of_demand_capacity` proves the implication, cancelling only a
positive denominator. `budget_iff_cost_le` gives the exact floor cost
ceiling when growth and depth are positive. The module also proves
monotonicity in demand/cost and `zero_growth_cost_unbounded`.

The cost map, allocation fraction absorbed into growth demand, physical
realization and capacity premise remain inputs. Cost is not inferred from
abstract state count. The reference 7,495-residue protein component is not
embedded as a universal construction cost. Conjecture 22 remains a claim
about the admissible family near maximal feasible growth; the budget
implication does not prove it.

## Trust boundaries and inventory

- `Traits` and `Involutions` still import only `Base`.
- The Flagship closure remains free of the empirical translation table.
- `FDBLean` imports neither `KTBridge` nor `FDBRibosome`.
- `FDBRibosome` imports only its own modules; the budget module has no imports.
- Every new theorem is included in a build-time axiom check: a standard-axiom
  allowlist for the Flagship and exact dependency gates for FDBRibosome.
- Compiler and dependency pins are unchanged.
- The default build checks both proof libraries and the bridge. The
  demonstration executable is opt-in, avoiding unnecessary native compilation
  during proof checking.

Generate the source inventory with `python3 scripts/proof_inventory.py`.
Current named declarations: Flagship closure 305; full FDBLean 422;
FDBRibosome 82; KTBridge 19. These are declaration counts, not counts of
independent scientific findings.

## Next obligations, in dependency order

1. **Complete input semantics:** finite competing pool, binding descriptors
   and integer/rational presentation weights μ. Connect these to observations
   without exposing competitor identity to a coarse-observation machine.
2. **Declare register representation:** relate physical register count r,
   occupancy configurations R and control states Q. A six-state reference
   choice is not a universal bound, and r is not the cardinality of R.
3. **Define kinetic realization:** the continuous-time process, reverse
   transitions, physical driving, rate ceilings and observables ε, v, E, F.
   This enables lifting word-level results to kinetic admissibility.
4. **Implement sound certificate checking:** exact or rigorously bounded
   rate/flux witnesses, distinguishing certified feasible, certified
   infeasible and unresolved candidates.
5. **Connect enumeration to proofs:** output-assignment count, completeness
   of graph/canonical enumeration, and archived source/output provenance.
6. **Run the declared tests:** freeze cost map, thresholds, equivalence and
   controls; test kinetic conjectures, closure window and order-ten forecast,
   including the strict-screen coverage assumption.

The additions establish ordered-action and production requirements as
distinct mathematical objects. Broader adaptive-regulation and intelligent-
action claims need their own operational premises and consequences; they
are not introduced as new axioms in this pass.
