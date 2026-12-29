/-!
# FDBRibosome.ProductionBudget

An optional production constraint, separate from the ordered execution
task. This module formalizes the aggregate demand and rate-cap argument
of the V3 manuscript, Eqs. 5 and 6.

Growth demand `g`, productive throughput `v`, and step-rate ceiling `k`
are nonnegative rational quantities, represented by natural numerators
and strictly positive natural denominators. Inequalities are exact
cross-multiplied comparisons; no floating-point arithmetic or rational
normalization is used.

`growth` is the already normalized demand `g* = λ*/ϕ`. The output share
and the complete construction burden belong to the declared calibration;
this module does not estimate them.

Construction cost `c` and control-path depth `L` are natural numbers in
declared discrete units. A caller must supply the realization and cost
convention. Neither quantity is inferred from the number of states, and
no reference-particle cost is built into the definitions.

The premises `g*c ≤ v` and `L*v ≤ k` imply `g*L*c ≤ k`.
For positive growth and depth this gives an exact integer cost ceiling.
Zero growth removes that ceiling, without removing any other task
requirement. These are aggregate necessary bounds; no claim about the
least architecture, optimal growth, or the closure-window conjecture is
made here.

This module has no imports.
-/

namespace FDBRibosome.ProductionBudget

/-- A nonnegative rational value, with an explicitly positive denominator. -/
structure Ratio where
  num : Nat
  den : Nat
  den_pos : 0 < den

/-- Comparison of represented values, independent of common-factor scaling. -/
def RateLE (a b : Ratio) : Prop :=
  a.num * b.den ≤ b.num * a.den

/-- Aggregate production demand: `growth * cost ≤ throughput`. -/
def Demand (growth throughput : Ratio) (cost : Nat) : Prop :=
  growth.num * cost * throughput.den ≤ throughput.num * growth.den

/-- Rate-cap premise: `depth * throughput ≤ ceiling`. -/
def Capacity (throughput ceiling : Ratio) (depth : Nat) : Prop :=
  depth * throughput.num * ceiling.den ≤ ceiling.num * throughput.den

/-- The combined architectural budget: `growth * depth * cost ≤ ceiling`. -/
def Budget (growth ceiling : Ratio) (depth cost : Nat) : Prop :=
  growth.num * depth * cost * ceiling.den ≤ ceiling.num * growth.den

/--
**Aggregate budget, Eqs. 5–6.** Eliminating throughput from the demand and
capacity inequalities gives the architectural budget. The proof cancels
only a strictly positive denominator.
-/
theorem budget_of_demand_capacity
    (growth throughput ceiling : Ratio) (depth cost : Nat)
    (hdemand : Demand growth throughput cost)
    (hcapacity : Capacity throughput ceiling depth) :
    Budget growth ceiling depth cost := by
  have h₁ := Nat.mul_le_mul_right (depth * ceiling.den) hdemand
  have h₂ := Nat.mul_le_mul_right growth.den hcapacity
  have hscaled :
      (growth.num * depth * cost * ceiling.den) * throughput.den ≤
        (ceiling.num * growth.den) * throughput.den := by
    calc
      _ = (growth.num * cost * throughput.den) * (depth * ceiling.den) := by
        simp only [Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ (throughput.num * growth.den) * (depth * ceiling.den) := h₁
      _ = (depth * throughput.num * ceiling.den) * growth.den := by
        simp only [Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ (ceiling.num * throughput.den) * growth.den := h₂
      _ = _ := by
        simp only [Nat.mul_left_comm, Nat.mul_comm]
  exact Nat.le_of_mul_le_mul_right hscaled throughput.den_pos

/--
The integer cost ceiling in the declared units. Its interpretation as a
bound requires positive growth demand and positive depth.
-/
def costCeiling (growth ceiling : Ratio) (depth : Nat) : Nat :=
  (ceiling.num * growth.den) / (growth.num * depth * ceiling.den)

/-- Positive growth and depth turn the budget into an exact finite cost bound. -/
theorem budget_iff_cost_le
    (growth ceiling : Ratio) (depth cost : Nat)
    (hgrowth : 0 < growth.num) (hdepth : 0 < depth) :
    Budget growth ceiling depth cost ↔ cost ≤ costCeiling growth ceiling depth := by
  have hden : 0 < growth.num * depth * ceiling.den :=
    Nat.mul_pos (Nat.mul_pos hgrowth hdepth) ceiling.den_pos
  unfold Budget costCeiling
  rw [Nat.le_div_iff_mul_le hden]
  simp only [Nat.mul_left_comm, Nat.mul_comm]

/-- Eq. 6 as a cost bound for any throughput satisfying both premises. -/
theorem cost_le_of_demand_capacity
    (growth throughput ceiling : Ratio) (depth cost : Nat)
    (hgrowth : 0 < growth.num) (hdepth : 0 < depth)
    (hdemand : Demand growth throughput cost)
    (hcapacity : Capacity throughput ceiling depth) :
    cost ≤ costCeiling growth ceiling depth :=
  (budget_iff_cost_le growth ceiling depth cost hgrowth hdepth).mp
    (budget_of_demand_capacity growth throughput ceiling depth cost hdemand hcapacity)

/-- Lowering the construction burden cannot invalidate an achieved demand. -/
theorem demand_mono_cost
    (growth throughput : Ratio) {small large : Nat}
    (hcost : small ≤ large) (h : Demand growth throughput large) :
    Demand growth throughput small := by
  exact Nat.le_trans
    (Nat.mul_le_mul_right throughput.den (Nat.mul_le_mul_left growth.num hcost)) h

/--
Lowering the rational growth demand cannot invalidate an achieved demand,
including when the two demands use different denominators.
-/
theorem demand_mono_growth
    (small large throughput : Ratio) (cost : Nat)
    (hgrowth : RateLE small large) (h : Demand large throughput cost) :
    Demand small throughput cost := by
  have h₁ := Nat.mul_le_mul_right (cost * throughput.den) hgrowth
  have h₂ := Nat.mul_le_mul_right small.den h
  have hscaled :
      (small.num * cost * throughput.den) * large.den ≤
        (throughput.num * small.den) * large.den := by
    calc
      _ = (small.num * large.den) * (cost * throughput.den) := by
        simp only [Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ (large.num * small.den) * (cost * throughput.den) := h₁
      _ = (large.num * cost * throughput.den) * small.den := by
        simp only [Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ (throughput.num * large.den) * small.den := h₂
      _ = _ := by
        simp only [Nat.mul_left_comm, Nat.mul_comm]
  exact Nat.le_of_mul_le_mul_right hscaled large.den_pos

/-- Zero growth demand places no lower throughput requirement through Eq. 5. -/
theorem demand_of_zero_growth
    (growth throughput : Ratio) (cost : Nat) (hgrowth : growth.num = 0) :
    Demand growth throughput cost := by
  simp only [Demand, hgrowth, Nat.zero_mul, Nat.zero_le]

/-- At zero growth the combined budget accepts every finite declared cost. -/
theorem budget_of_zero_growth
    (growth ceiling : Ratio) (depth cost : Nat) (hgrowth : growth.num = 0) :
    Budget growth ceiling depth cost := by
  simp only [Budget, hgrowth, Nat.zero_mul, Nat.zero_le]

/--
The growth-derived budget alone supplies no upper construction-cost bound
at zero growth. This does not assert feasibility under the other task
requirements.
-/
theorem zero_growth_cost_unbounded
    (growth ceiling : Ratio) (depth bound : Nat) (hgrowth : growth.num = 0) :
    ∃ cost : Nat, bound < cost ∧ Budget growth ceiling depth cost :=
  ⟨bound + 1, Nat.lt_succ_self bound,
    budget_of_zero_growth growth ceiling depth (bound + 1) hgrowth⟩

end FDBRibosome.ProductionBudget
