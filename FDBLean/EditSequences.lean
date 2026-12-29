import FDBLean.Recoding

/-!
# FDBLean.EditSequences

Theorem 7 of the manuscript speaks of "any sequence of edits". The earlier
modules prove the trichotomy for a single edit mask. This module closes the
gap: any sequence of canonical readout edit masks equals one edit by the
union of the masks, and the three laws hold along the whole sequence.
`PhysicalEditing.readout_editSeq` relates these sequences to physical
A→I/C→U editing; S tracking here concerns canonical readout labels.

Nothing here assumes admissibility. A mask may select a position that is
already keto; such a selection changes nothing, and the laws below are
stated in terms of the positions that actually changed.

Trust rules: no `sorry`, no `native_decide`.
-/

namespace FDBLean

open Base

/-- Positions selected by either of two masks. -/
def maskUnion (s₁ s₂ : CodonProfile) : CodonProfile :=
  fun i => s₁ i || s₂ i

/-- Two edits in succession equal one edit by the union of their masks. -/
theorem recodeCodon_comp (s₁ s₂ : CodonProfile) (c : Codon) :
    recodeCodon s₂ (recodeCodon s₁ c) = recodeCodon (maskUnion s₁ s₂) c := by
  funext i
  cases h₁ : s₁ i <;> cases h₂ : s₂ i <;> cases hc : c i <;>
    simp [recodeCodon, maskUnion, recodeBase, h₁, h₂, hc]

/-- Apply a list of edit masks in order. -/
def recodeSeq : List CodonProfile → Codon → Codon
  | [], c => c
  | s :: l, c => recodeSeq l (recodeCodon s c)

/-- Positions selected by at least one mask of the list. -/
def maskUnionAll : List CodonProfile → CodonProfile
  | [] => fun _ => false
  | s :: l => maskUnion s (maskUnionAll l)

/--
Any sequence of edits equals a single edit by the union of its masks.
-/
theorem recodeSeq_eq_single (l : List CodonProfile) (c : Codon) :
    recodeSeq l c = recodeCodon (maskUnionAll l) c := by
  induction l generalizing c with
  | nil =>
      funext i
      simp [recodeSeq, maskUnionAll, recodeCodon]
  | cons s l ih =>
      show recodeSeq l (recodeCodon s c) =
        recodeCodon (maskUnion s (maskUnionAll l)) c
      rw [ih, recodeCodon_comp]

/-! ## The three laws for a single mask, at every position -/

theorem rBit_recodeCodon (s : CodonProfile) (c : Codon) (i : Fin 3) :
    rBit (recodeCodon s c i) = rBit (c i) := by
  cases hs : s i <;> cases hc : c i <;>
    simp [recodeCodon, recodeBase, rBit, hs, hc]

theorem mBit_recodeCodon_of_true
    (s : CodonProfile) (c : Codon) (i : Fin 3)
    (h : mBit (c i) = true) :
    mBit (recodeCodon s c i) = true := by
  cases hs : s i <;> cases hc : c i <;>
    simp [recodeCodon, recodeBase, mBit, hs, hc] at h ⊢

theorem sBit_recodeCodon_ne_iff
    (s : CodonProfile) (c : Codon) (i : Fin 3) :
    sBit (recodeCodon s c i) ≠ sBit (c i) ↔ recodeCodon s c i ≠ c i := by
  cases hs : s i <;> cases hc : c i <;>
    simp [recodeCodon, recodeBase, sBit, hs, hc]

theorem mBit_recodeCodon_ne_iff
    (s : CodonProfile) (c : Codon) (i : Fin 3) :
    mBit (recodeCodon s c i) ≠ mBit (c i) ↔ recodeCodon s c i ≠ c i := by
  cases hs : s i <;> cases hc : c i <;>
    simp [recodeCodon, recodeBase, mBit, hs, hc]

/-! ## The three laws along any sequence of edits -/

/-- (i) Ring invariance along any sequence of edits. -/
theorem recodeSeq_preserves_R
    (l : List CodonProfile) (c : Codon) (i : Fin 3) :
    rBit (recodeSeq l c i) = rBit (c i) := by
  rw [recodeSeq_eq_single]
  exact rBit_recodeCodon _ c i

/-- (ii) Amino-to-keto monotonicity along any sequence of edits. -/
theorem recodeSeq_M_monotone
    (l : List CodonProfile) (c : Codon) (i : Fin 3)
    (h : mBit (c i) = true) :
    mBit (recodeSeq l c i) = true := by
  rw [recodeSeq_eq_single]
  exact mBit_recodeCodon_of_true _ c i h

/--
(iii) Exact tracking along any sequence of edits: the `S` bit at a position
differs from its genomic value exactly when the base at that position was
changed.
-/
theorem recodeSeq_S_tracks_edits
    (l : List CodonProfile) (c : Codon) (i : Fin 3) :
    sBit (recodeSeq l c i) ≠ sBit (c i) ↔ recodeSeq l c i ≠ c i := by
  rw [recodeSeq_eq_single]
  exact sBit_recodeCodon_ne_iff _ c i

/-- The `M` bit tracks the changed positions in the same way. -/
theorem recodeSeq_M_tracks_edits
    (l : List CodonProfile) (c : Codon) (i : Fin 3) :
    mBit (recodeSeq l c i) ≠ mBit (c i) ↔ recodeSeq l c i ≠ c i := by
  rw [recodeSeq_eq_single]
  exact mBit_recodeCodon_ne_iff _ c i

/-! ## Termination -/

/-- The mask that selects every position. -/
def fullMask : CodonProfile :=
  fun _ => true

/-- The canonical readout after editing every position contains only `G` and `U`. -/
theorem recodeCodon_fullMask_keto (c : Codon) (i : Fin 3) :
    recodeCodon fullMask c i = G ∨ recodeCodon fullMask c i = U := by
  cases hc : c i <;> simp [recodeCodon, fullMask, recodeBase, hc]

/-- A codon over `{G, U}` is fixed by every sequence of edits. -/
theorem recodeSeq_fixed_of_keto
    (l : List CodonProfile) (c : Codon)
    (h : ∀ i : Fin 3, c i = G ∨ c i = U) :
    recodeSeq l c = c := by
  rw [recodeSeq_eq_single]
  funext i
  cases hs : maskUnionAll l i <;> rcases h i with hc | hc <;>
    simp [recodeCodon, recodeBase, hs, hc]

/--
Whatever edits came before, editing every remaining position ends at the
same codon as editing every position of the genomic codon.
-/
theorem recodeSeq_then_full
    (l : List CodonProfile) (c : Codon) :
    recodeCodon fullMask (recodeSeq l c) = recodeCodon fullMask c := by
  rw [recodeSeq_eq_single, recodeCodon_comp]
  funext i
  cases hs : maskUnionAll l i <;> cases hc : c i <;>
    simp [recodeCodon, maskUnion, fullMask, recodeBase, hs, hc]

/--
**Theorem 7 for sequences of edits.** Along any sequence of edit masks, at
every codon position: the ring bit is unchanged; a keto position stays
keto; and the `S` bit differs from its genomic value exactly where the base
was changed. Completing the edit at every position lands in `{G, U}³`, and
a codon in `{G, U}³` is fixed by all further editing.
-/
theorem theorem7_for_sequences :
    (∀ (l : List CodonProfile) (c : Codon) (i : Fin 3),
      rBit (recodeSeq l c i) = rBit (c i)) ∧
    (∀ (l : List CodonProfile) (c : Codon) (i : Fin 3),
      mBit (c i) = true → mBit (recodeSeq l c i) = true) ∧
    (∀ (l : List CodonProfile) (c : Codon) (i : Fin 3),
      sBit (recodeSeq l c i) ≠ sBit (c i) ↔ recodeSeq l c i ≠ c i) ∧
    (∀ (c : Codon) (i : Fin 3),
      recodeCodon fullMask c i = G ∨ recodeCodon fullMask c i = U) ∧
    (∀ (l : List CodonProfile) (c : Codon),
      (∀ i : Fin 3, c i = G ∨ c i = U) → recodeSeq l c = c) :=
  ⟨recodeSeq_preserves_R,
    recodeSeq_M_monotone,
    recodeSeq_S_tracks_edits,
    recodeCodon_fullMask_keto,
    recodeSeq_fixed_of_keto⟩

end FDBLean
