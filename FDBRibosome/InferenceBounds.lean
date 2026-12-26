import FDBRibosome.Machine

/-!
# FDBRibosome.InferenceBounds

Kernel-checked statements behind Propositions 9 and 10 and Lemma 16 of the
admissibility manuscript.

Trust rules: no `sorry`, no `native_decide`, no imports beyond
`FDBRibosome.Machine`. `FDBRibosome.AxiomAudit` pins the axioms of every
result below.

What is and is not proved here:

* Proposition 9: proved as stated for finite duplicate-free lists.
* Proposition 10: proved as a surjection between quotients, and as a
  covering bound.
* Lemma 16, F1 clause: proved at the level of output words. The statement
  about steady-state kinetic observables is not formalized.
* Lemma 16, F2 clause: the clause as worded in the manuscript is **false**.
  `lemma16_F2_clause_as_worded_fails` is a kernel-checked counterexample.
  `lemma16_F2_corrected` is the statement that does hold.
* Lemma 16, orbit clause: the automorphism group is proved trivial and the
  relabeling action is proved free. The count `(n - 1)!` of relabelings
  fixing the reset state is standard and is not formalized here.
-/

namespace FDBRibosome

/-! ## Proposition 9: a partial search bounds the admissible set from below -/

section Prop9

variable {α : Type} [DecidableEq α]

/--
A duplicate-free list contained in another list is no longer than it.
-/
theorem nodup_subset_length_le :
    ∀ (found all : List α),
      found.Nodup →
      (∀ a : α, a ∈ found → a ∈ all) →
      found.length ≤ all.length := by
  intro found
  induction found with
  | nil =>
      intro all _ _
      exact Nat.zero_le _
  | cons a t ih =>
      intro all hnd hsub
      have hnd' := List.nodup_cons.mp hnd
      have ha : a ∈ all := hsub a (by simp)
      have hsub' : ∀ b : α, b ∈ t → b ∈ all.erase a := by
        intro b hb
        have hne : b ≠ a := by
          intro h
          subst h
          exact hnd'.1 hb
        exact (List.mem_erase_of_ne hne).mpr (hsub b (List.mem_cons_of_mem _ hb))
      have h1 := ih (all.erase a) hnd'.2 hsub'
      have h2 : (all.erase a).length = all.length - 1 :=
        List.length_erase_of_mem ha
      have h3 : 0 < all.length := List.length_pos_of_mem ha
      simp only [List.length_cons]
      omega

/--
If a duplicate-free sublist is at least as long as the list containing it,
it already contains every element.
-/
theorem subset_of_length_le :
    ∀ (found all : List α),
      found.Nodup →
      (∀ a : α, a ∈ found → a ∈ all) →
      all.length ≤ found.length →
      ∀ a : α, a ∈ all → a ∈ found := by
  intro found
  induction found with
  | nil =>
      intro all _ _ hlen a ha
      have h3 : 0 < all.length := List.length_pos_of_mem ha
      simp only [List.length_nil] at hlen
      omega
  | cons a t ih =>
      intro all hnd hsub hlen b hb
      have hnd' := List.nodup_cons.mp hnd
      have ha : a ∈ all := hsub a (by simp)
      have hsub' : ∀ c : α, c ∈ t → c ∈ all.erase a := by
        intro c hc
        have hne : c ≠ a := by
          intro h
          subst h
          exact hnd'.1 hc
        exact (List.mem_erase_of_ne hne).mpr (hsub c (List.mem_cons_of_mem _ hc))
      have h2 : (all.erase a).length = all.length - 1 :=
        List.length_erase_of_mem ha
      have h3 : 0 < all.length := List.length_pos_of_mem ha
      have hlen' : (all.erase a).length ≤ t.length := by
        simp only [List.length_cons] at hlen
        omega
      by_cases hba : b = a
      · subst hba
        simp
      · have hmem : b ∈ all.erase a := (List.mem_erase_of_ne hba).mpr hb
        exact List.mem_cons_of_mem _ (ih (all.erase a) hnd'.2 hsub' hlen' b hmem)

/--
**Proposition 9, lower bound.** If `found` lists some admissible classes
without repetition, and every class in it is admissible, then the number
found is at most the number admissible.
-/
theorem prop9_lower_bound
    (found all : List α)
    (hfound : found.Nodup)
    (hsub : ∀ a : α, a ∈ found → a ∈ all) :
    found.length ≤ all.length :=
  nodup_subset_length_le found all hfound hsub

/--
**Proposition 9, equality case.** The count found equals the count
admissible exactly when the search was exhaustive.
-/
theorem prop9_equality_iff_exhaustive
    (found all : List α)
    (hfound : found.Nodup)
    (hall : all.Nodup)
    (hsub : ∀ a : α, a ∈ found → a ∈ all) :
    found.length = all.length ↔ ∀ a : α, a ∈ all → a ∈ found := by
  constructor
  · intro hlen
    exact subset_of_length_le found all hfound hsub (Nat.le_of_eq hlen.symm)
  · intro hexh
    have h1 := nodup_subset_length_le found all hfound hsub
    have h2 := nodup_subset_length_le all found hall hexh
    omega

end Prop9

/-! ## Proposition 10: coarsening an equivalence cannot add classes -/

section Prop10

variable {α : Type}

/-- A type is covered by a list of at most `n` elements. -/
def CoveredBy (β : Type) (n : Nat) : Prop :=
  ∃ l : List β, l.length ≤ n ∧ ∀ b : β, b ∈ l

/--
The map from classes of a finer equivalence to classes of a coarser one.
-/
def coarsen
    (r r' : Setoid α)
    (h : ∀ a b : α, r.r a b → r'.r a b) :
    Quotient r → Quotient r' :=
  Quotient.lift
    (fun a : α => Quotient.mk r' a)
    (fun a b hab => Quotient.sound (h a b hab))

/--
**Proposition 10, structural form.** Every class of the coarser equivalence
is the image of a class of the finer one.
-/
theorem coarsen_surjective
    (r r' : Setoid α)
    (h : ∀ a b : α, r.r a b → r'.r a b) :
    ∀ q' : Quotient r', ∃ q : Quotient r, coarsen r r' h q = q' := by
  intro q'
  induction q' using Quotient.inductionOn with
  | _ a => exact ⟨Quotient.mk r a, rfl⟩

/--
**Proposition 10, counting form.** If the classes of the finer equivalence
are covered by `n` elements, so are the classes of the coarser one.
-/
theorem prop10_coarsening_cannot_add_classes
    (r r' : Setoid α)
    (h : ∀ a b : α, r.r a b → r'.r a b)
    (n : Nat) :
    CoveredBy (Quotient r) n → CoveredBy (Quotient r') n := by
  rintro ⟨l, hlen, hcov⟩
  refine ⟨l.map (coarsen r r' h), ?_, ?_⟩
  · rw [List.length_map]
    exact hlen
  · intro q'
    obtain ⟨q, rfl⟩ := coarsen_surjective r r' h q'
    exact List.mem_map.mpr ⟨q, hcov q, rfl⟩

end Prop10

/-! ## Lemma 16 -/

namespace Machine

variable {S I : Type}

/-! ### F1 clause: deleting unreachable states changes no output word -/

theorem restrict_run_val
    (M : Machine S I) (s : {s : S // M.Reach s}) (w : List I) :
    (M.restrict.run s w).1 = M.run s.1 w := by
  induction w generalizing s with
  | nil => rfl
  | cons i w ih => exact ih (M.restrict.next s i)

theorem restrict_trace
    (M : Machine S I) (s : {s : S // M.Reach s}) (w : List I) :
    M.restrict.trace s w = M.trace s.1 w := by
  induction w generalizing s with
  | nil => rfl
  | cons i w ih =>
      show M.out s.1 i :: M.restrict.trace (M.restrict.next s i) w =
        M.out s.1 i :: M.trace (M.next s.1 i) w
      rw [ih (M.restrict.next s i)]
      rfl

theorem restrict_reach
    (M : Machine S I) :
    ∀ (s : S) (h : M.Reach s), M.restrict.Reach ⟨s, h⟩ := by
  intro s h
  induction h with
  | reset => exact Reach.reset
  | step i _ ih => exact Reach.step i ih

/-- The reachable sub-machine passes F1. -/
theorem restrict_F1 (M : Machine S I) : M.restrict.F1 :=
  fun s => restrict_reach M s.1 s.2

/--
**Lemma 16, F1 clause (output-word form).** The reachable sub-machine passes
F1 and emits, from its reset state, exactly the output word the original
machine emits, for every observation word.
-/
theorem lemma16_F1
    (M : Machine S I) :
    M.restrict.F1 ∧
    ∀ w : List I,
      M.restrict.trace M.restrict.reset w = M.trace M.reset w :=
  ⟨restrict_F1 M, fun w => restrict_trace M M.restrict.reset w⟩

/-! ### F2 clause -/

/-- A closed walk at `s` that emits both a `commit` and an `advance`. -/
def ProductiveCycleAt (M : Machine S I) (s : S) : Prop :=
  ∃ w : List I,
    M.run s w = s ∧
    Out.commit ∈ M.trace s w ∧
    Out.advance ∈ M.trace s w

/-- F2 is the existence of a productive cycle at the reset state. -/
theorem F2_iff_productiveCycleAt_reset (M : Machine S I) :
    M.F2 ↔ M.ProductiveCycleAt M.reset :=
  Iff.rfl

theorem restrict_F2 (M : Machine S I) (h : M.F2) : M.restrict.F2 := by
  obtain ⟨w, hrun, hcom, hadv⟩ := h
  refine ⟨w, ?_, ?_, ?_⟩
  · apply Subtype.ext
    rw [restrict_run_val]
    exact hrun
  · rw [restrict_trace]
    exact hcom
  · rw [restrict_trace]
    exact hadv

/--
If a machine fails F2, the reset state cannot be reached from any reachable
state that carries a productive cycle.
-/
theorem reset_unreachable_from_productive_cycle
    (M : Machine S I)
    (hF2 : ¬ M.F2)
    {s : S}
    (hs : M.Reach s)
    (hc : M.ProductiveCycleAt s) :
    ∀ v : List I, M.run s v ≠ M.reset := by
  intro v hv
  obtain ⟨u, hu⟩ := (M.reach_iff_run s).mp hs
  obtain ⟨w, hw, hcom, hadv⟩ := hc
  apply hF2
  refine ⟨u ++ (w ++ v), ?_, ?_, ?_⟩
  · rw [run_append, hu, run_append, hw, hv]
  · rw [trace_append, hu, trace_append]
    exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hcom)))
  · rw [trace_append, hu, trace_append]
    exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hadv)))

/--
**Lemma 16, F2 clause, corrected.** Suppose a machine fails F2 but some
reachable state `s` carries a productive cycle. Re-pin the reset at `s` and
keep only the states reachable from it. The resulting machine

* passes F1,
* passes F2,
* emits from its reset exactly what the original machine emits from `s`,
* and does not contain the original reset state.

So a machine deleted by F2 that still produces without bound is represented
by a machine with fewer states that survives both filters.
-/
theorem lemma16_F2_corrected
    (M : Machine S I)
    (hF2 : ¬ M.F2)
    {s : S}
    (hs : M.Reach s)
    (hc : M.ProductiveCycleAt s) :
    (M.repin s).restrict.F1 ∧
    (M.repin s).restrict.F2 ∧
    (∀ w : List I,
      (M.repin s).restrict.trace (M.repin s).restrict.reset w = M.trace s w) ∧
    ¬ (M.repin s).Reach M.reset := by
  refine ⟨restrict_F1 _, ?_, ?_, ?_⟩
  · apply restrict_F2
    obtain ⟨w, hw, hcom, hadv⟩ := hc
    refine ⟨w, ?_, ?_, ?_⟩
    · show (M.repin s).run s w = s
      rw [repin_run]
      exact hw
    · show Out.commit ∈ (M.repin s).trace s w
      rw [repin_trace]
      exact hcom
    · show Out.advance ∈ (M.repin s).trace s w
      rw [repin_trace]
      exact hadv
  · intro w
    rw [restrict_trace]
    show (M.repin s).trace s w = M.trace s w
    rw [repin_trace]
  · intro hreach
    obtain ⟨v, hv⟩ := ((M.repin s).reach_iff_run M.reset).mp hreach
    have hv' : M.run s v = M.reset := by
      have h0 : (M.repin s).run s v = M.reset := hv
      rw [repin_run] at h0
      exact h0
    exact reset_unreachable_from_productive_cycle M hF2 hs hc v hv'

/-! ### F2 clause as worded: a counterexample -/

/--
Two states, two observations. The reset state moves to the second state on
every observation and is never revisited. The second state loops on itself,
emitting `commit` on one observation and `advance` on the other.
-/
def driftMachine : Machine Bool Bool where
  reset := false
  next _ _ := true
  out s i :=
    match s, i with
    | false, _ => Out.idle
    | true, false => Out.commit
    | true, true => Out.advance

theorem driftMachine_F1 : driftMachine.F1 := by
  intro s
  cases s with
  | false => exact Reach.reset
  | true => exact Reach.step (M := driftMachine) (s := false) true Reach.reset

theorem driftMachine_run_true (w : List Bool) :
    driftMachine.run true w = true := by
  induction w with
  | nil => rfl
  | cons _ w ih => exact ih

theorem driftMachine_not_F2 : ¬ driftMachine.F2 := by
  rintro ⟨w, hrun, hcom, _⟩
  cases w with
  | nil =>
      have hmem : Out.commit ∈ ([] : List Out) := hcom
      simp at hmem
  | cons i w =>
      have h1 : driftMachine.run true w = false := hrun
      rw [driftMachine_run_true] at h1
      exact absurd h1 (by decide)

theorem driftMachine_commits (N : Nat) :
    driftMachine.trace true (List.replicate N false) =
      List.replicate N Out.commit := by
  induction N with
  | zero => rfl
  | succ N ih =>
      show Out.commit :: driftMachine.trace true (List.replicate N false) =
        Out.commit :: List.replicate N Out.commit
      rw [ih]

theorem driftMachine_advances (N : Nat) :
    driftMachine.trace true (List.replicate N true) =
      List.replicate N Out.advance := by
  induction N with
  | zero => rfl
  | succ N ih =>
      show Out.advance :: driftMachine.trace true (List.replicate N true) =
        Out.advance :: List.replicate N Out.advance
      rw [ih]

/--
The drift machine emits `N` commits followed by `N` advances, for every `N`.
-/
theorem driftMachine_unbounded (N : Nat) :
    driftMachine.trace driftMachine.reset
        (true :: (List.replicate N false ++ List.replicate N true)) =
      Out.idle ::
        (List.replicate N Out.commit ++ List.replicate N Out.advance) := by
  show Out.idle ::
      driftMachine.trace true (List.replicate N false ++ List.replicate N true) =
    Out.idle :: (List.replicate N Out.commit ++ List.replicate N Out.advance)
  rw [trace_append, driftMachine_run_true, driftMachine_commits,
    driftMachine_advances]

/--
**The F2 clause of Lemma 16, as worded in the manuscript, is false.**

The manuscript states that any machine failing F2 "emits at most a finite
transient number of monomers". The drift machine passes F1, fails F2, and
emits `N` commits and `N` advances for every `N`.
-/
theorem lemma16_F2_clause_as_worded_fails :
    ∃ M : Machine Bool Bool,
      M.F1 ∧
      ¬ M.F2 ∧
      ∀ N : Nat, ∃ w : List Bool,
        M.trace M.reset w =
          Out.idle ::
            (List.replicate N Out.commit ++ List.replicate N Out.advance) :=
  ⟨driftMachine, driftMachine_F1, driftMachine_not_F2,
    fun N => ⟨_, driftMachine_unbounded N⟩⟩

/-! ### Orbit clause: no nontrivial automorphism, free relabeling action -/

/--
A state map that fixes the reset state and commutes with the transition
table. Bijectivity and output preservation are not assumed, so the result
below is stronger than the manuscript's.
-/
structure IsAut (M : Machine S I) (σ : S → S) : Prop where
  reset : σ M.reset = M.reset
  next : ∀ (s : S) (i : I), σ (M.next s i) = M.next (σ s) i

theorem IsAut.fixes_reachable
    {M : Machine S I} {σ : S → S} (h : M.IsAut σ) :
    ∀ s : S, M.Reach s → σ s = s := by
  intro s hs
  induction hs with
  | reset => exact h.reset
  | step i _ ih => rw [h.next, ih]

/--
**Lemma 16, orbit clause, part 1.** On a machine that passes F1, every
automorphism fixing the reset state is the identity.
-/
theorem lemma16_trivial_automorphisms
    (M : Machine S I) (hF1 : M.F1) (σ : S → S) (h : M.IsAut σ) :
    ∀ s : S, σ s = s :=
  fun s => h.fixes_reachable s (hF1 s)

/-- An invertible relabeling of the state set. -/
structure Relabeling (S : Type) where
  to : S → S
  inv : S → S
  inv_to : ∀ s : S, inv (to s) = s
  to_inv : ∀ s : S, to (inv s) = s

/-- The machine obtained by renaming states. -/
def relabel (M : Machine S I) (σ : Relabeling S) : Machine S I where
  reset := σ.to M.reset
  next s i := σ.to (M.next (σ.inv s) i)
  out s i := M.out (σ.inv s) i

/--
**Lemma 16, orbit clause, part 2.** On a machine that passes F1, two
relabelings that produce the same table are the same relabeling. The
relabeling action is therefore free, and the orbit of the machine has
exactly as many tables as there are relabelings.
-/
theorem lemma16_relabeling_is_free
    (M : Machine S I) (hF1 : M.F1) (σ τ : Relabeling S)
    (h : M.relabel σ = M.relabel τ) :
    ∀ s : S, σ.to s = τ.to s := by
  have hreset : σ.to M.reset = τ.to M.reset :=
    congrArg Machine.reset h
  have hnext :
      ∀ (s : S) (i : I),
        σ.to (M.next (σ.inv s) i) = τ.to (M.next (τ.inv s) i) := by
    intro s i
    exact congrArg (fun N : Machine S I => N.next s i) h
  intro s
  have hs := hF1 s
  induction hs with
  | reset => exact hreset
  | @step s' i _ ih =>
      have h1 := hnext (σ.to s') i
      rw [σ.inv_to, ih, τ.inv_to] at h1
      exact h1

end Machine

end FDBRibosome
