import FDBLean.Profiles

/-!
# FDBLean.StericGauge

The balanced ternary steric gauge of an ordered base pair,

`g(b₁, b₂) = 1 - (R(b₁) + R(b₂))`,

where the ring bit `R` is read as an integer (purine `0`, pyrimidine `1`)
and the two ring bits are added as integers, not modulo 2.

The domain is the canonical four-base alphabet. Here a "wobble pair" is
an edge of the completed algebraic matching `tauW`, including A↔C.
Gauge zero classifies opposite ring bits; it is not by itself a physical
pairing-admissibility or stability criterion.

The manuscript states the following in prose. This module proves each one.

* The gauge takes exactly the values `-1`, `0`, `+1`.
* Purine–purine pairs evaluate to `+1`, pyrimidine–pyrimidine pairs to `-1`,
  and purine–pyrimidine pairs to `0`.
* Every Watson–Crick pair and every wobble pair has gauge `0`.
* The gauge-`0` pairs are exactly the Watson–Crick and wobble pairs.
* Every transition pair has gauge `+1` or `-1`.

Trust rules: no `sorry`, no `native_decide`.
-/

namespace FDBLean

open Base

/-- The ring bit read as an integer: purine `0`, pyrimidine `1`. -/
def ringWidth (b : Base) : ℤ :=
  if rBit b = true then 1 else 0

/-- The balanced ternary steric gauge of an ordered base pair. -/
def stericGauge (b₁ b₂ : Base) : ℤ :=
  1 - (ringWidth b₁ + ringWidth b₂)

/-- The gauge is balanced ternary: its only values are `-1`, `0`, `+1`. -/
theorem stericGauge_range (b₁ b₂ : Base) :
    stericGauge b₁ b₂ = -1 ∨
    stericGauge b₁ b₂ = 0 ∨
    stericGauge b₁ b₂ = 1 := by
  cases b₁ <;> cases b₂ <;> decide

/-- The gauge does not depend on the order of the two strands. -/
theorem stericGauge_symm (b₁ b₂ : Base) :
    stericGauge b₁ b₂ = stericGauge b₂ b₁ := by
  cases b₁ <;> cases b₂ <;> decide

/-- Gauge `+1` is exactly the purine–purine class. -/
theorem stericGauge_eq_one_iff (b₁ b₂ : Base) :
    stericGauge b₁ b₂ = 1 ↔ rBit b₁ = false ∧ rBit b₂ = false := by
  cases b₁ <;> cases b₂ <;> decide

/-- Gauge `-1` is exactly the pyrimidine–pyrimidine class. -/
theorem stericGauge_eq_neg_one_iff (b₁ b₂ : Base) :
    stericGauge b₁ b₂ = -1 ↔ rBit b₁ = true ∧ rBit b₂ = true := by
  cases b₁ <;> cases b₂ <;> decide

/-- Gauge `0` is exactly the purine–pyrimidine class. -/
theorem stericGauge_eq_zero_iff (b₁ b₂ : Base) :
    stericGauge b₁ b₂ = 0 ↔ rBit b₁ ≠ rBit b₂ := by
  cases b₁ <;> cases b₂ <;> decide

/-- Every Watson–Crick pair has gauge `0`. -/
theorem stericGauge_tauC (b : Base) :
    stericGauge b (tauC b) = 0 := by
  cases b <;> decide

/-- Every wobble pair has gauge `0`. -/
theorem stericGauge_tauW (b : Base) :
    stericGauge b (tauW b) = 0 := by
  cases b <;> decide

/-- A transition pair has gauge `+1` on purines and `-1` on pyrimidines. -/
theorem stericGauge_tauT (b : Base) :
    stericGauge b (tauT b) = if rBit b = true then -1 else 1 := by
  cases b <;> decide

/-- No transition pair has gauge `0`. -/
theorem stericGauge_tauT_ne_zero (b : Base) :
    stericGauge b (tauT b) ≠ 0 := by
  cases b <;> decide

/-- A base paired with itself never has gauge `0`. -/
theorem stericGauge_self_ne_zero (b : Base) :
    stericGauge b b ≠ 0 := by
  cases b <;> decide

/--
The gauge-`0` class consists of exactly the Watson–Crick pairs and the
wobble pairs.
-/
theorem stericGauge_eq_zero_iff_complement_or_wobble (b₁ b₂ : Base) :
    stericGauge b₁ b₂ = 0 ↔ b₂ = tauC b₁ ∨ b₂ = tauW b₁ := by
  cases b₁ <;> cases b₂ <;> decide

/--
The steric gauge statement of the manuscript, in one place.
-/
theorem steric_gauge_summary :
    (∀ b₁ b₂ : Base,
      stericGauge b₁ b₂ = -1 ∨
      stericGauge b₁ b₂ = 0 ∨
      stericGauge b₁ b₂ = 1) ∧
    (∀ b₁ b₂ : Base,
      stericGauge b₁ b₂ = 1 ↔ rBit b₁ = false ∧ rBit b₂ = false) ∧
    (∀ b₁ b₂ : Base,
      stericGauge b₁ b₂ = -1 ↔ rBit b₁ = true ∧ rBit b₂ = true) ∧
    (∀ b₁ b₂ : Base,
      stericGauge b₁ b₂ = 0 ↔ b₂ = tauC b₁ ∨ b₂ = tauW b₁) ∧
    (∀ b : Base, stericGauge b (tauT b) ≠ 0) :=
  ⟨stericGauge_range,
    stericGauge_eq_one_iff,
    stericGauge_eq_neg_one_iff,
    stericGauge_eq_zero_iff_complement_or_wobble,
    stericGauge_tauT_ne_zero⟩

end FDBLean
