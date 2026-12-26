import FDBLean.StericGauge

/-!
# KTBridge.SignForgetful

Proposition I of the ribosome manuscript, in three parts.

1. The eight signed units `±1, ±e₁, ±e₂, ±e₃` of one oriented triad form
   the quaternion group: `eᵢ² = -1`, `e₁e₂ = e₃` cyclically, and
   `eⱼeᵢ = -(eᵢeⱼ)`.
2. Forgetting the sign is a surjective homomorphism onto the Klein
   four-group whose fibers are the sign pairs `{x, -x}`. Under it the three
   imaginary axes go to complementation, transition and wobble.
3. The ring bits of two paired bases, added as integers, give the balanced
   ternary steric gauge. That part is `FDBLean.steric_gauge_summary`.

Direction of dependence: this library imports `FDBLean`. Nothing in
`FDBLean` imports this library, so no result of the genetic-code
development depends on anything stated here.

What is not formalized here: that the signed units above are an instance of
a triad in the sense of the Kosmoplex axioms. The group is defined
concretely in this file and does not import `KTLean`.

Trust rules: no `sorry`, no `native_decide`.
-/

namespace KTBridge

open FDBLean

/-- The scalar axis and the three imaginary axes of one triad. -/
inductive Axis
  | one
  | e1
  | e2
  | e3
  deriving DecidableEq, Repr, Fintype

namespace Axis

/-- The axis of a product, ignoring sign. -/
def mul : Axis → Axis → Axis
  | one, x => x
  | x, one => x
  | e1, e1 => one
  | e2, e2 => one
  | e3, e3 => one
  | e1, e2 => e3
  | e2, e1 => e3
  | e2, e3 => e1
  | e3, e2 => e1
  | e3, e1 => e2
  | e1, e3 => e2

/--
The sign picked up by a product of two positive units (`true` means `-`):
squares of imaginary units, and products taken against the cyclic order.
-/
def twist : Axis → Axis → Bool
  | e1, e1 => true
  | e2, e2 => true
  | e3, e3 => true
  | e2, e1 => true
  | e3, e2 => true
  | e1, e3 => true
  | _, _ => false

end Axis

/-- A signed unit `±1, ±e₁, ±e₂, ±e₃`. -/
structure SignedUnit where
  neg : Bool
  axis : Axis
  deriving DecidableEq, Repr, Fintype

namespace SignedUnit

def mul (x y : SignedUnit) : SignedUnit :=
  ⟨Bool.xor (Bool.xor x.neg y.neg) (Axis.twist x.axis y.axis),
    Axis.mul x.axis y.axis⟩

def one : SignedUnit := ⟨false, Axis.one⟩

def negOne : SignedUnit := ⟨true, Axis.one⟩

/-- The positive unit on an axis. -/
def pos (a : Axis) : SignedUnit := ⟨false, a⟩

/-- Reverse the sign. -/
def negate (x : SignedUnit) : SignedUnit := ⟨!x.neg, x.axis⟩

/-! ## The signed units form the quaternion group -/

theorem card : Fintype.card SignedUnit = 8 := by
  decide

theorem mul_assoc :
    ∀ x y z : SignedUnit, mul (mul x y) z = mul x (mul y z) := by
  decide

theorem one_mul : ∀ x : SignedUnit, mul one x = x := by
  decide

theorem mul_one : ∀ x : SignedUnit, mul x one = x := by
  decide

theorem exists_inverse :
    ∀ x : SignedUnit, ∃ y : SignedUnit, mul x y = one ∧ mul y x = one := by
  decide

/-- `eᵢ² = -1` on each imaginary axis. -/
theorem imaginary_sq :
    mul (pos Axis.e1) (pos Axis.e1) = negOne ∧
    mul (pos Axis.e2) (pos Axis.e2) = negOne ∧
    mul (pos Axis.e3) (pos Axis.e3) = negOne := by
  decide

/-- `e₁e₂ = e₃`, `e₂e₃ = e₁`, `e₃e₁ = e₂`. -/
theorem cyclic_products :
    mul (pos Axis.e1) (pos Axis.e2) = pos Axis.e3 ∧
    mul (pos Axis.e2) (pos Axis.e3) = pos Axis.e1 ∧
    mul (pos Axis.e3) (pos Axis.e1) = pos Axis.e2 := by
  decide

/-- Distinct imaginary units anticommute. -/
theorem anticommute :
    ∀ a b : Axis,
      a ≠ Axis.one → b ≠ Axis.one → a ≠ b →
      mul (pos b) (pos a) = negate (mul (pos a) (pos b)) := by
  decide

/-- The group is not commutative. -/
theorem not_commutative :
    ∃ x y : SignedUnit, mul x y ≠ mul y x := by
  decide

/-- The center is the sign subgroup `{+1, -1}`. -/
theorem center_eq_signs :
    ∀ x : SignedUnit,
      (∀ y : SignedUnit, mul x y = mul y x) ↔ (x = one ∨ x = negOne) := by
  decide

/--
`-1` is the only element of order two. Among groups of order eight, only
the quaternion group is non-commutative with a single element of order two.
-/
theorem sq_eq_one_iff :
    ∀ x : SignedUnit, mul x x = one ↔ (x = one ∨ x = negOne) := by
  decide

/-! ## Forgetting the sign -/

/-- Forget the sign: the quotient by `{+1, -1}`. -/
def forgetSign (x : SignedUnit) : Klein :=
  match x.axis with
  | Axis.one => Klein.e
  | Axis.e1 => Klein.c
  | Axis.e2 => Klein.t
  | Axis.e3 => Klein.w

/-- Forgetting the sign respects multiplication. -/
theorem forgetSign_mul :
    ∀ x y : SignedUnit,
      forgetSign (mul x y) = Klein.mul (forgetSign x) (forgetSign y) := by
  decide

/-- Every Klein element is the image of a signed unit. -/
theorem forgetSign_surjective :
    ∀ k : Klein, ∃ x : SignedUnit, forgetSign x = k := by
  decide

/-- Two signed units have the same image exactly when they differ by sign. -/
theorem forgetSign_eq_iff :
    ∀ x y : SignedUnit,
      forgetSign x = forgetSign y ↔ (y = x ∨ y = negate x) := by
  decide

/-- The kernel is the sign subgroup. -/
theorem forgetSign_kernel :
    ∀ x : SignedUnit,
      forgetSign x = Klein.e ↔ (x = one ∨ x = negOne) := by
  decide

/-- In the quotient every element squares to the identity. -/
theorem forgetSign_sq :
    ∀ x : SignedUnit, forgetSign (mul x x) = Klein.e := by
  decide

/--
The sign cannot be restored by a homomorphism: there is no multiplicative
choice of one signed unit over each Klein element. Orientation is extra
structure that the Klein group does not carry.

This statement is not made in the manuscript.
-/
theorem no_multiplicative_section :
    ¬ ∃ s : Klein → SignedUnit,
        (∀ k : Klein, forgetSign (s k) = k) ∧
        (∀ k l : Klein, s (Klein.mul k l) = mul (s k) (s l)) := by
  rintro ⟨s, hsec, hmul⟩
  have h1 : s Klein.e = mul (s Klein.c) (s Klein.c) := hmul Klein.c Klein.c
  have h2 : s Klein.e = mul (s Klein.e) (s Klein.e) := hmul Klein.e Klein.e
  have key :
      ∀ x y : SignedUnit,
        forgetSign x = Klein.c → y = mul x x → y = mul y y → False := by
    decide
  exact key (s Klein.c) (s Klein.e) (hsec Klein.c) h1 h2

end SignedUnit

open SignedUnit

/-! ## The three imaginary axes act as the three base relations -/

/--
Under the sign-forgetting map, the three imaginary axes act on the four
bases as Watson–Crick complementation, transition and wobble, whichever
sign is chosen.
-/
theorem axes_act_as_base_relations :
    ∀ (sign : Bool) (b : Base),
      kleinAct (forgetSign ⟨sign, Axis.e1⟩) b = tauC b ∧
      kleinAct (forgetSign ⟨sign, Axis.e2⟩) b = tauT b ∧
      kleinAct (forgetSign ⟨sign, Axis.e3⟩) b = tauW b := by
  decide

/--
**Proposition I.** The signed units of one oriented triad form the
quaternion group; forgetting the sign is a surjective homomorphism onto the
Klein four-group with kernel `{+1, -1}`; its three nontrivial images act on
the bases as complementation, transition and wobble; and the integer sum of
two ring bits gives a balanced ternary gauge that is `0` exactly on
Watson–Crick and wobble pairs, `+1` on purine–purine pairs and `-1` on
pyrimidine–pyrimidine pairs.
-/
theorem proposition_I :
    (∀ x y z : SignedUnit, mul (mul x y) z = mul x (mul y z)) ∧
    (mul (pos Axis.e1) (pos Axis.e1) = negOne ∧
      mul (pos Axis.e2) (pos Axis.e2) = negOne ∧
      mul (pos Axis.e3) (pos Axis.e3) = negOne) ∧
    (∀ a b : Axis,
      a ≠ Axis.one → b ≠ Axis.one → a ≠ b →
      mul (pos b) (pos a) = negate (mul (pos a) (pos b))) ∧
    (∀ x y : SignedUnit,
      forgetSign (mul x y) = Klein.mul (forgetSign x) (forgetSign y)) ∧
    (∀ k : Klein, ∃ x : SignedUnit, forgetSign x = k) ∧
    (∀ x : SignedUnit,
      forgetSign x = Klein.e ↔ (x = one ∨ x = negOne)) ∧
    (∀ (sign : Bool) (b : Base),
      kleinAct (forgetSign ⟨sign, Axis.e1⟩) b = tauC b ∧
      kleinAct (forgetSign ⟨sign, Axis.e2⟩) b = tauT b ∧
      kleinAct (forgetSign ⟨sign, Axis.e3⟩) b = tauW b) ∧
    (∀ b₁ b₂ : Base,
      stericGauge b₁ b₂ = 0 ↔ b₂ = tauC b₁ ∨ b₂ = tauW b₁) ∧
    (∀ b₁ b₂ : Base,
      stericGauge b₁ b₂ = 1 ↔ rBit b₁ = false ∧ rBit b₂ = false) ∧
    (∀ b₁ b₂ : Base,
      stericGauge b₁ b₂ = -1 ↔ rBit b₁ = true ∧ rBit b₂ = true) :=
  ⟨SignedUnit.mul_assoc,
    imaginary_sq,
    anticommute,
    forgetSign_mul,
    forgetSign_surjective,
    forgetSign_kernel,
    axes_act_as_base_relations,
    stericGauge_eq_zero_iff_complement_or_wobble,
    stericGauge_eq_one_iff,
    stericGauge_eq_neg_one_iff⟩

end KTBridge
