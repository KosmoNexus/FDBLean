# Claim map: historical audit and current alignment

**Current alignment (28 December 2026):** see
[PAPER_TALK_ALIGNMENT.md](PAPER_TALK_ALIGNMENT.md) for the corrected physical
editing/readout bridge, ordered execution, returning slots and production
budget, and [PROOF_INVENTORY.json](PROOF_INVENTORY.json) for current counts.
The dated audit below is retained as the record of the earlier manuscript
comparison. Its uses of “now” refer to that audit, before the V3/V16b pass.

## Historical audit: 25 December 2026

Date: 25 December 2026. Audit base: `0b90abc`. The audit was merged into
`forced-alphabet` as `6782431` (pull request 1). Sections 5 and 6 include the
Lemma 16 completion that followed the merge.

This file answers one question for each formal claim in the two manuscripts:
which Lean declaration states it, and does that declaration say what the
manuscript says. Where the answer is no, the gap is named.

Manuscripts read: *Formal Deductive Biology* (Flagship, revised v2) and the
ribosome admissibility draft v1.

## 1. Build record

| Item | Value |
|---|---|
| Lean | 4.31.0 (commit `68218e87`), from the GitHub release |
| Mathlib | `fabf563a` (tag `v4.31.0`), as pinned in `lake-manifest.json` |
| `FDBLean` at `0b90abc`, source unmodified | builds, exit 0, no warnings from `FDBLean` modules |
| `FDBLean`, `KTBridge`, `FDBRibosome` after the audit | build, exit 0 |
| Same three targets, complete Mathlib, GitHub Actions on `19a53c1` | two runs passed (push and pull request), 4 min each |
| Slowest module | `FanoObstruction`, about 190 s on two cores |

**One caveat on the Mathlib side.** The build machine could not reach the
Mathlib cache server. Mathlib was compiled from source, and only the part of
it that `FDBLean` uses: the umbrella file `Mathlib.lean` was replaced by a
list of 16 imports (about 915 files of roughly 8,500). The `FDBLean` sources
still say `import Mathlib`. Every proof was checked by the kernel. What this
does not show is that the same sources compile against the complete Mathlib,
where `simp` has more lemmas available. The CI workflow added by the audit
has since run twice on GitHub against the complete Mathlib and passed. One
thing is still unconfirmed from the log: that the run built `KTBridge` and
`FDBRibosome` as well as `FDBLean`.

The 16 imports: `Tactic.DeriveFintype`, `Tactic.Linarith`, `Tactic.Ring`,
`Tactic.NormNum`, `Algebra.Order.Field.Rat`, `Logic.Equiv.Defs`,
`Data.Fintype.{Perm, Card, Pi, Prod, Powerset, Sum, Option, Sets, Sigma}`,
`Data.Finset.Powerset`.

## 2. Flagship: numbered results

"At `0b90abc`" describes the cited commit. "Now" names the theorem on this
branch that states the result as the manuscript words it. All are in
`FDBLean/Flagship.lean`, namespace `FDBLean.Flagship`.

| Result | At `0b90abc` | Now |
|---|---|---|
| Prop. 1 | Stated across four theorems. Matches. | `proposition_1` |
| Prop. 2 | Matches. | `proposition_2` |
| Thm. 3 | Classification proved. **"Distinct" not stated.** | `theorem_3` (adds `tau_pairwise_distinct`) |
| Thm. 4 | Matches. | `theorem_4` |
| Thm. 5 | Pairwise transversality proved. **"Eight classes of eight codons each" not stated.** | `theorem_5` (adds the three fiber counts) |
| Prop. 6 | 22 and 42 proved. **The theorem named for the decomposition is the arithmetic identity `22 = 7 + 7 + 7 + 1`** and says nothing about the sets. | `proposition_6` (adds `homogeneous_decomposition`) |
| Thm. 7 | Proved for one edit mask. **"Any sequence of edits" not stated.** | `theorem_7` (adds `FDBLean/EditSequences.lean`) |
| Cor. 8 | Matches. | `corollary_8` |
| Cor. 9 | Matches. | `corollary_9` |
| Prop. 10 | Matches. | `proposition_10` |
| Prop. 11 | Counts 8, 7, 4, 168, 6, 24 proved; preserving set equals the frame-point stabilizer. **"Namely the six permutations" proved only by equal count.** | `proposition_11` (adds `preservingGL_eq_permutationMatrices`) |

None of the eleven results was found to be false. Each gap above was a
statement the manuscript makes that the Lean source did not make.

## 3. Flagship: claims outside the numbered results

| Manuscript claim | At `0b90abc` | Now |
|---|---|---|
| Steric gauge `1 - (R₁ + R₂)`: values, purine and pyrimidine classes, Watson–Crick and wobble at 0 | No Lean. The words "steric", "gauge" appear nowhere in the repository. | `FDBLean/StericGauge.lean`, 12 theorems. Also proves the 0 class is *exactly* the Watson–Crick and wobble pairs. |
| "152 codon-edit cases with nonempty E" | Checked by the TypeScript witness only. | `nonempty_admissible_edit_cases` |
| "353 named theorem and lemma declarations" | True by count: 353 `theorem`, 0 `lemma`. | Unchanged in the 25 original modules. 47 more in new `FDBLean` modules. |
| "Zero `sorry`, zero `native_decide`" | True. A comment-aware scan finds none in proof code. | Still true across all three targets. `scripts/check_trust_rules.py` |
| "An automated audit module confirms that no numbered result depends on axioms beyond the standard three" | `AxiomAudit` *prints* the axioms of 55 selected theorems for a person to read. It does not fail the build, and its list is not the eleven numbered results. | `FlagshipAxiomAudit` fails the build on any other axiom, for all eleven. Tested: it rejects a `sorry` and a `native_decide`. |
| "No codon-to-amino-acid translation table enters any formal or computational result in this paper" | **Contradicted by the capstone the paper cites.** See 4.1. | `Flagship.lean` cannot reach the table; `scripts/check_import_firewalls.py` checks it. |
| "M is encoded from its own table", "τw from its own table" | True of the definitions. **`Profiles.lean` described the three bits as orbits of the Klein subgroups and imported the Klein module**, the opposite of the direction the paper claims. | Tables moved to `FDBLean/Traits.lean`, which imports only the alphabet. Firewall-checked. |
| "3 × 14 = 42 generic codons (Theorem 5 and Proposition 6)" | No statement in the paper or in Lean defines three classes of fourteen. | Decision: cut "3 × 14". The paper will say `64 − 22 = 42`, or `7 × 6`. Proved: `generic_codons_seven_by_six`. See 4.2. |

## 4. Flagship: where the paper and the code disagree

### 4.1 The capstone includes results the paper says it does not use

The manuscript says the 353 declarations "culminate in a single capstone
theorem chain (`MainTheoremChain`)" and also that no translation table enters
any formal result. `MainTheoremChain` has a field `positionalCharge` that is
stated in terms of `standardCode`, and the module imports
`PositionalChargeLaw`. Both sentences cannot stand.

Of the 353 theorems, 234 sit in the Table 1 modules and are free of the
translation table. One (`mainTheoremChain`) is in a Table 1 module and
depends on the table. The other 118 are in modules the paper does not list:

| Modules | Theorems |
|---|---|
| `AminoAcid`, `StandardCode`, `Charge`, `PositionalChargeLaw` (translation table) | 34 |
| `DNAAlphabet`, `RNADNATransport`, `TaggedNucleotide`, `PairClassification`, `ErrorControl` | 82 |
| `Base` | 2 |

Suggested wording for Methods: cite `FDBLean.Flagship` as the capstone, give
the count for the modules the paper uses, and say that the repository also
holds developments the paper does not report.

### 4.2 "3 × 14"

The 22 homogeneous codons split as `1 + 3 × 7`, and that is proved as a
statement about sets. The 42 generic codons have no split into three classes
of 14, and the paper defined none.

Decision (25 December 2026): cut "3 × 14 =" from the manuscript and write
`64 − 22 = 42`, or `7 × 6 = 42` distinct nonzero profile pairs.

Proved in `FDBLean/FlagshipSupplement.lean`: a codon is generic exactly when
its `R` and `S` profiles are nonzero and different
(`mem_genericCodons_iff_profiles`); there are seven nonzero profiles; each
nonzero `R` class holds exactly six generic codons and the zero class none
(`generic_in_rFiber_card`); together, `generic_codons_seven_by_six`.

### 4.3 The cited commit is not on the default branch

`0b90abc` is the head of `forced-alphabet`. `main` is the 1 August snapshot
with 293 theorems. A reader who clones without naming the branch gets the
older code.

## 5. Ribosome manuscript

At `0b90abc` the repository has no `FDBRibosome/` directory, no `enum.c`, no
`experiments/`, no `scripts/`. The only mention of the ribosome is a README
line calling it an open research program. Every row of the manuscript's
Table 5 pointed at a file that did not exist in the public repository.

| Manuscript item | Manuscript status | Now |
|---|---|---|
| Prop. 9 | "Proved (FDBRibosome)" | Proved: `prop9_lower_bound`, `prop9_equality_iff_exhaustive`. The paper's "provably exhaustive" should read "exhaustive". |
| Prop. 10 | "Proved (FDBRibosome)" | Proved: `coarsen_surjective`, `prop10_coarsening_cannot_add_classes`. |
| Lem. 16, F1 clause | "Proved" | Proved for output words: `lemma16_F1`. The sentence about steady-state kinetic observables is not formalized. |
| Lem. 16, F2 clause | "Proved" | **False as worded.** `lemma16_F2_clause_as_worded_fails` is a kernel-checked counterexample. The statement that holds is proved: `lemma16_F2_dichotomy`. See 5.1. |
| Lem. 16, orbit clause | "Proved" | Proved: the automorphism group is trivial, the relabeling action is free, and distinct relabelings give distinct tables, so an orbit has exactly as many tables as there are relabelings (`lemma16_trivial_automorphisms`, `lemma16_relabeling_is_free`, `lemma16_orbit_listing_nodup`). Not formalized: that the relabelings of n states fixing one number `(n − 1)!`. That is the textbook count of permutations. |
| Prop. I | "Analytic bridge" | Proved: `KTBridge.proposition_I`. Not formalized: that the signed units are a triad in the sense of the Kosmoplex axioms. `KTLean` is not imported. |
| Prop. II | "Analytic bridge" | Not formalized. A cited thermodynamic bound. |
| Prop. III | "Analytic bridge" | Proved, once `⋆` is given a carrier and a definition: `KineticBlock.proposition_III` in `FDBRibosome/KineticBlock.lean`. See 5.3. |
| Def. 2, filters F1 and F2 | `Machine.lean` | Written: `FDBRibosome/Machine.lean`, for deterministic tables as in `enum.c`. |
| Def. 1; Defs. 3, 5, 6; certificates | `Task.lean`, `Admissibility.lean`, `CertificateCheck.lean` | **Absent.** Encoding decided 25 December 2026: integer or rational weights for μ, a cycle-delta predicate for π, Kirchhoff potentials with a stationary flux witness for the rate constraints. Not yet written. See 5.4. |
| Axiom gate | `FDBRibosome/AxiomAudit.lean` | Written. Exact axiom list pinned per theorem with `#guard_msgs`. |
| Prohibition 17 check | `scripts/check_prohibition17.py` | Written. Passes on all four files. |
| `enum.c`, SHA-256 `1f379db4…` | In the repository | **Absent.** The hash cannot be checked against a file that is not there. |
| "Pure Lean 4, about 10 to 30 s cold build" | | True of what exists now: no imports, under two seconds in total. |

### 5.1 Lemma 16, F2 clause

The manuscript: a machine failing F2 "emits at most a finite transient
number of monomers and therefore satisfies v(M) = 0".

Counterexample, two states and two observations. The reset state moves to
the second state on every observation and is never revisited. The second
state loops on itself, emitting `commit` on one observation and `advance` on
the other. Every state is reachable, so F1 passes. No walk returns to the
reset state, so F2 fails. The machine emits N commits and N advances for
every N.

A second machine shows the wording fails even with no productive cycle
anywhere: a reset state that loops on `commit`, then a second state that
loops on `advance`. Commits are unbounded; only one commit-then-advance
alternation ever occurs. The quantity that F2 controls is alternations, not
monomers.

What is true, and now proved as one statement (`lemma16_F2_dichotomy`): a
machine that fails F2 is of one of two kinds.

1. Some reachable state carries a productive cycle
   (`lemma16_F2_corrected`). Re-pinning the reset on that cycle and keeping
   the states reachable from it gives a machine that passes F1 and F2,
   emits the same output words, and does not contain the old reset. The
   deleted machine's productive core is counted at a smaller state count.
2. No reachable state carries a productive cycle
   (`lemma16_F2_alternation_bound`). Every run completes fewer
   commit-then-advance alternations than the machine has states: at most
   |S| − 1. The proof tracks the states at which alternations complete and
   shows none can repeat.

Suggested wording for the lemma: "any machine failing F2 either has a
productive core that passes F1 and F2 on fewer states, or completes at most
|S| − 1 elongation steps on any input."

The enumeration is not invalidated. The lemma's wording and proof are.

### 5.2 A naming collision in Prohibition 17

The prohibition forbids the string "ribosome" in the task and machine files.
The library is named `FDBRibosome`, so every `namespace` line contains it.
The check script removes the library's own name before scanning. Either say
so in the manuscript or rename the target.

### 5.3 Proposition III: what was defined and what follows

The carrier is `KineticBlock X`. An elementary block is a triple
`(cert, gated, driven)`; a general block is a certificate with a list of
gated, driven steps. `A ⋆ B` replaces the barrier of every step of `B` by
the certificate of `A`, and is complete when `B` is.

One modelling choice carries the result: a composite has a single barrier,
so gating a composite lowers every barrier inside it. This follows the
manuscript's own words for the right bracketing, "a single composite
transition". Under the other reading, in which the inner gating survives,
both bracketings are safe and the proposition's claim about the right
bracketing does not hold.

Proved for all blocks: the two bracketings differ only in which certificate
gates the third block. On the left it is the second block's; on the right,
the first block's (`star_left_steps`, `star_right_steps`). If the first two
blocks share a certificate the bracketings are equal
(`star_assoc_of_cert_eq`).

Proved on a four-flag cycle microstate (fit, latched, joined, moved):

* `(V ⋆ P) ⋆ S ≠ V ⋆ (P ⋆ S)`, with no axioms.
* The left bracketing keeps "moved only after joined, joined only after
  latched, latched only if fitting" on every reachable microstate.
* The right bracketing reaches a microstate that has moved without joining.
* The right bracketing still never joins without the latch.

**One claim of the manuscript is not obtained.** The manuscript says the
right bracketing permits "either unproofread incorporation or uncoupled
pointer shift". The model gives the uncoupled shift only. Either narrow the
sentence, or supply the two-stage verification model in which the first
alternative arises.

### 5.4 A constraint on the rate encoding

Plain Lean 4.31 has a `Rat` type, but arithmetic on it does not reduce under
`decide`: `(1/2 : Rat) + 1/3 = 5/6` fails. Kernel-checked certificates
without `native_decide` therefore cannot be stated with `Rat` directly.
Integer numerators and denominators with cross-multiplied equalities do
reduce. Potentials and fluxes should be carried that way.

## 6. Counts on this branch

| Target | Files | Theorems |
|---|---|---|
| `FDBLean`, original 25 modules | 25 | 353 |
| `FDBLean`, new modules (`Traits`, `StericGauge`, `EditSequences`, `FlagshipSupplement`, `Flagship`, `FlagshipAxiomAudit`) | 6 | 51 |
| `KTBridge` | 2 | 19 |
| `FDBRibosome` | 4 | 53 |

## 7. Not done

* Confirmation from the CI log that all three targets were built.
* A kernel-level link between the Lean filters F1 and F2 and the counts
  `enum.c` prints. The Lean definitions follow the C code by reading it.
* The count `(n − 1)!` of relabelings in the orbit clause.
* `Task.lean`, `Admissibility.lean`, `CertificateCheck.lean`.
* Any check of the TypeScript witness. It is not in this repository.
* `KTLean` was cloned and counted (187 files, 90 `native_decide`, 0 `sorry`)
  and not otherwise examined.
