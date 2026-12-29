# FDBLean — Formal Deductive Biology in Lean 4

FDBLean makes the structural premises and consequences of biological models
inspectable. The genetic-code development studies canonical nucleotide geometry
and directed editing. The independent translation-machine development studies
the requirements of ordered construction, cyclic operation and production.

The current alignment is with the corrected flagship interpretation, the
**Ribosome V3 main paper and SI**, and the **APS Atlanta V16b talk**.
The code is pinned to **Lean 4.31.0** and Mathlib `v4.31.0`.

## Current formal results

| Development | What the source establishes |
|---|---|
| Canonical nucleotide geometry | Independent trait and relation tables on A, C, G and U; the Klein action; codon profiles; the 22/42 partition and the generic 7 × 6 correspondence. |
| Physical editing and coding readout | A five-state physical alphabet keeps inosine distinct from guanosine. Physical A→I and C→U editing followed by the declared mRNA readout agrees with the existing canonical recoding map, for individual sites, masks and edit sequences. |
| Physical/readout boundaries | Physical full-edit fixed points are I, G and U; their canonical readouts are G and U. The reference-contact trait and canonical readout trait behave differently at inosine. |
| Coarse machine filters | Reachability, cyclic productivity, corrected productive-core results, search lower bounds and free reset-preserving relabeling. |
| Returning slots | Under reachability, a productive reset-to-reset word exists exactly when returning slots include both required output classes. Labels on other slots do not affect this test. |
| Ordered execution | An all-runs monitor enforces commitment before advance and rejects repeated commitment. Productive reset cycles balance extensions and movements. A strictly coupled, cyclically productive machine requires distinguishable states. |
| Gated composition | The declared composition rule has distinct bracketings; the established defect is an uncoupled shift. |
| Optional production budget | Exact rational rates and integer cost/depth in declared units: production demand plus a rate ceiling implies the architectural budget and its positive-growth cost ceiling. |

Ordered execution is a task requirement in its own right. Self-production adds
one further requirement; it is not used as the definition of intelligent action.

## Scope and inputs

The canonical alphabet, chemical trait tables, selected editing channels and
mRNA readout convention are explicit model inputs. The kernel checks their
mathematical consequences. The physical alphabet is not given a four-element
group action. The completed matching containing G↔U and A↔C is an algebraic
operation; physical pairing depends on context.

`FDBRibosome` uses abstract states, observations and outputs. It imports only
its own modules and does not import the genetic-code or KT developments.
The task-order results are separate from rate realizations and measured
kinetic errors. Failing the strict ordering screen alone does not certify
exclusion at a finite error threshold.

The production model requires a declared cost map and positive-denominator
rational rates. Its inequality is a necessary aggregate bound. The
closure-window conjecture and the predicted range of 1–100 admissible
architecture classes remain computational research targets.

The [paper/talk alignment map](docs/PAPER_TALK_ALIGNMENT.md) lists the exact
new theorem names and the next unresolved implementation obligations.

## Reproduce the build

```bash
lake exe cache get
lake build
python3 scripts/check_trust_rules.py .
python3 scripts/check_prohibition17.py .
python3 scripts/check_import_firewalls.py .
python3 scripts/proof_inventory.py
```

The default build checks `FDBLean`, `KTBridge`, and `FDBRibosome`.
The `FDBLean` and `FDBRibosome` aggregate imports include their axiom gates.
The demonstration executable remains available through `lake build fdblean`;
it is kept out of the default to avoid compiling native dependency objects
when only proof checking is needed. The equivalent explicit library build is:

```bash
lake build FDBLean KTBridge FDBRibosome
```

The source trust check rejects unfinished proofs, native evaluation in proofs
and new axiom declarations. Build-time checks cover the numbered results and every new theorem: the
Flagship checks a standard-axiom allowlist; FDBRibosome pins exact dependency
lists with `#guard_msgs`. Expected dependencies are limited to Lean's standard
logical axioms.

## Proof inventory

| Scope | Named theorem declarations |
|---|---:|
| Flagship import closure | 305 |
| Complete `FDBLean` target | 422 |
| Independent `FDBRibosome` target | 82 |
| `KTBridge` target | 19 |

These are source declaration counts, not counts of independent scientific
discoveries. Regenerate them with `scripts/proof_inventory.py`; the detailed
snapshot is [PROOF_INVENTORY.json](docs/PROOF_INVENTORY.json).

## Source guide

- `FDBLean/Flagship.lean`: numbered paper results and physical/readout contract.
- `FDBLean/PhysicalEditing.lean`: physical alphabet, editing/readout bridges,
  reference-pair trait behavior and physical fixed points.
- `FDBLean/MainTheoremChain.lean`: broader library capstone, including
  conditional consequences using the standard genetic-code table.
- `FDBRibosome/Machine.lean`, `InferenceBounds.lean`: abstract tables,
  productive filters and inference bounds.
- `FDBRibosome/ReturningSlots.lean`: the semantic argument underlying
  counting output assignments on fixed destination graphs.
- `FDBRibosome/Task.lean`: output contract, strict ordering, phase certificates
  and the distinguishable-state necessity result.
- `FDBRibosome/ProductionBudget.lean`: exact aggregate production inequalities.
- `FDBRibosome/KineticBlock.lean`: the declared gated-composition model.
- `docs/CLAIM_MAP.md`, `docs/CLAIM_STATUS.md`: dated historical audit records
  with links to the current alignment map and inventory.
