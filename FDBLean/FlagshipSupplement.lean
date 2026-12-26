import FDBLean.Recoding

/-!
# FDBLean.FlagshipSupplement

Four statements that the manuscript makes and that the earlier modules
leave implicit or state only in part.

* Theorem 3 says the three relations are *distinct*.
* Theorem 5 says each profile map has eight classes of *eight codons each*.
* Proposition 6 says the 22 homogeneous codons decompose as `7 + 7 + 7 + 1`.
  The earlier theorem of that name is the arithmetic identity
  `22 = 7 + 7 + 7 + 1`; the statement here is about the sets.
* Methods cites 152 codon-edit cases with a nonempty edit mask.

Trust rules: no `sorry`, no `native_decide`.
-/

namespace FDBLean

open Base

/-! ## Theorem 3: the three relations are distinct -/

theorem tau_pairwise_distinct :
    tauC ≠ tauT ∧ tauC ≠ tauW ∧ tauT ≠ tauW := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> exact absurd (congrFun h A) (by decide)

/-! ## Theorem 5: every fiber holds exactly eight codons -/

theorem rProfile_fiber_card (origin : Base) (r : CodonProfile) :
    (Finset.univ.filter
      (fun c : Codon => rProfileAt origin c = r)).card = 8 := by
  revert r
  cases origin <;> decide

theorem sProfile_fiber_card (origin : Base) (s : CodonProfile) :
    (Finset.univ.filter
      (fun c : Codon => sProfileAt origin c = s)).card = 8 := by
  revert s
  cases origin <;> decide

theorem mProfile_fiber_card (origin : Base) (m : CodonProfile) :
    (Finset.univ.filter
      (fun c : Codon => mProfileAt origin c = m)).card = 8 := by
  revert m
  cases origin <;> decide

/--
Each of the three profile maps partitions the 64 codons into eight classes
of eight codons.
-/
theorem profile_fibers_eight_by_eight (origin : Base) :
    Fintype.card Codon = 64 ∧
    Fintype.card CodonProfile = 8 ∧
    (∀ r : CodonProfile,
      (Finset.univ.filter
        (fun c : Codon => rProfileAt origin c = r)).card = 8) ∧
    (∀ s : CodonProfile,
      (Finset.univ.filter
        (fun c : Codon => sProfileAt origin c = s)).card = 8) ∧
    (∀ m : CodonProfile,
      (Finset.univ.filter
        (fun c : Codon => mProfileAt origin c = m)).card = 8) :=
  ⟨card_codon, card_codonProfile,
    rProfile_fiber_card origin,
    sProfile_fiber_card origin,
    mProfile_fiber_card origin⟩

/-! ## Proposition 6: the decomposition `7 + 7 + 7 + 1`, as sets -/

/--
Away from the origin codon, each homogeneous class holds seven codons; the
three classes meet only in the origin codon; and together with it they make
up the 22 homogeneous codons. The other 42 codons are generic.
-/
theorem homogeneous_decomposition (origin : Base) :
    ((homogeneousR origin).erase (originCodon origin)).card = 7 ∧
    ((homogeneousS origin).erase (originCodon origin)).card = 7 ∧
    ((homogeneousM origin).erase (originCodon origin)).card = 7 ∧
    homogeneousR origin ∩ homogeneousS origin = {originCodon origin} ∧
    homogeneousR origin ∩ homogeneousM origin = {originCodon origin} ∧
    homogeneousS origin ∩ homogeneousM origin = {originCodon origin} ∧
    (homogeneousUnion origin).card = 7 + 7 + 7 + 1 ∧
    (genericCodons origin).card = 42 := by
  cases origin <;> decide

/-! ## The 152 codon-edit cases -/

/-- Admissibility, spelled out. -/
theorem admissibleEditing_iff (sites : CodonProfile) (c : Codon) :
    AdmissibleEditing sites c ↔
      ∀ i : Fin 3, sites i = true → (c i = A ∨ c i = C) :=
  Iff.rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/--
There are exactly 152 pairs of a codon and a nonempty admissible edit mask.
-/
theorem nonempty_admissible_edit_cases :
    ((Finset.univ : Finset (Codon × CodonProfile)).filter
      (fun p =>
        (∃ i : Fin 3, p.2 i = true) ∧
        ∀ i : Fin 3, p.2 i = true → (p.1 i = A ∨ p.1 i = C))).card = 152 := by
  decide

end FDBLean
