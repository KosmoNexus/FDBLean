/-!
# FDBRibosome.Machine

Deterministic finite transducers with a pinned reset state, and the two
structural filters applied by the Stage I scoping enumerator.

This file is pure Lean 4. It has no imports, so it cannot depend on the
upstream genetic-code development or on any other library.

The encoding follows the enumerator's table model: a machine is a total
table `(state, observation) ↦ (next state, output class)` with one of three
coarse output classes.
-/

namespace FDBRibosome

/-- The three coarse output classes at `k = 3`. -/
inductive Out where
  | idle
  | commit
  | advance
  deriving DecidableEq, Repr

/--
A deterministic transducer over a state type `S` and an observation
alphabet `I`: a pinned reset state and a total transition table.

No state is assigned a role. The types `S` and `I` are arbitrary.
-/
structure Machine (S I : Type) where
  reset : S
  next : S → I → S
  out : S → I → Out

namespace Machine

variable {S I : Type}

/-- The state reached from `s` after reading the observation word `w`. -/
def run (M : Machine S I) : S → List I → S
  | s, [] => s
  | s, i :: w => run M (M.next s i) w

/-- The output word emitted from `s` while reading `w`. -/
def trace (M : Machine S I) : S → List I → List Out
  | _, [] => []
  | s, i :: w => M.out s i :: trace M (M.next s i) w

theorem run_append (M : Machine S I) (s : S) (u v : List I) :
    M.run s (u ++ v) = M.run (M.run s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons i u ih => exact ih (M.next s i)

theorem trace_append (M : Machine S I) (s : S) (u v : List I) :
    M.trace s (u ++ v) = M.trace s u ++ M.trace (M.run s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons i u ih =>
      show M.out s i :: M.trace (M.next s i) (u ++ v) =
        (M.out s i :: M.trace (M.next s i) u) ++ M.trace (M.run (M.next s i) u) v
      rw [ih (M.next s i)]
      rfl

/-- Reachability from the reset state. -/
inductive Reach (M : Machine S I) : S → Prop where
  | reset : Reach M M.reset
  | step {s : S} (i : I) : Reach M s → Reach M (M.next s i)

theorem Reach.run {M : Machine S I} {s : S} (h : M.Reach s) (w : List I) :
    M.Reach (M.run s w) := by
  induction w generalizing s with
  | nil => exact h
  | cons i w ih => exact ih (Reach.step i h)

theorem reach_iff_run (M : Machine S I) (s : S) :
    M.Reach s ↔ ∃ w : List I, M.run M.reset w = s := by
  constructor
  · intro h
    induction h with
    | reset => exact ⟨[], rfl⟩
    | step i _ ih =>
        obtain ⟨w, hw⟩ := ih
        refine ⟨w ++ [i], ?_⟩
        rw [run_append, hw]
        rfl
  · rintro ⟨w, rfl⟩
    exact Reach.reset.run w

/--
**Filter F1 (reachability).** Every state is reachable from the reset state.
-/
def F1 (M : Machine S I) : Prop :=
  ∀ s : S, M.Reach s

/--
**Filter F2 (cyclic productivity).** Some observation word returns the
machine from the reset state to the reset state and emits at least one
`commit` and at least one `advance` on the way.

This is the enumerator's test `reach[0][3]`.
-/
def F2 (M : Machine S I) : Prop :=
  ∃ w : List I,
    M.run M.reset w = M.reset ∧
    Out.commit ∈ M.trace M.reset w ∧
    Out.advance ∈ M.trace M.reset w

/-- The same machine with a different pinned reset state. -/
def repin (M : Machine S I) (s : S) : Machine S I :=
  { M with reset := s }

@[simp] theorem repin_run (M : Machine S I) (s t : S) (w : List I) :
    (M.repin s).run t w = M.run t w := by
  induction w generalizing t with
  | nil => rfl
  | cons i w ih => exact ih (M.next t i)

@[simp] theorem repin_trace (M : Machine S I) (s t : S) (w : List I) :
    (M.repin s).trace t w = M.trace t w := by
  induction w generalizing t with
  | nil => rfl
  | cons i w ih =>
      show M.out t i :: (M.repin s).trace (M.next t i) w =
        M.out t i :: M.trace (M.next t i) w
      rw [ih (M.next t i)]

/--
The sub-machine on the states reachable from the reset state.
-/
def restrict (M : Machine S I) : Machine {s : S // M.Reach s} I where
  reset := ⟨M.reset, Reach.reset⟩
  next s i := ⟨M.next s.1 i, Reach.step i s.2⟩
  out s i := M.out s.1 i

end Machine

end FDBRibosome
