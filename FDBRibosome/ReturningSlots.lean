import FDBRibosome.Machine

/-!
# Returning slots and cyclic productivity

The V3 SI counts output assignments on a fixed reachable
destination graph. A slot `(s, i)` is returning when its destination can
reach the reset state. This module proves the semantic step used by that
count: under F1, F2 holds exactly when a returning slot emits `commit` and
a returning slot emits `advance`.

The proof constructs reset-to-reset words through the two slots and
concatenates them. It permits either output order, idle outputs, and
intermediate visits to reset, as the original definition of F2 does.
No finiteness assumption is needed for this characterization.

The final theorem also proves that changing outputs only on non-returning
slots cannot affect F2. The finite inclusion-exclusion count and the
enumerator's numeric results are not asserted by this module.
-/

namespace FDBRibosome.Machine

variable {S I : Type}

/-- A slot whose destination admits an observation word returning to reset. -/
def ReturningSlot (M : Machine S I) (s : S) (i : I) : Prop :=
  ∃ v : List I, M.run (M.next s i) v = M.reset

/--
At a reachable source, a returning slot lies on a closed walk through that
exact slot. The witnesses retain the prefix reaching `s` and the suffix
after taking input `i`.
-/
theorem returningSlot_iff_closed_walk
    (M : Machine S I) {s : S} (hs : M.Reach s) (i : I) :
    M.ReturningSlot s i ↔
      ∃ u v : List I,
        M.run M.reset u = s ∧ M.run M.reset (u ++ i :: v) = M.reset := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨u, hu⟩ := (M.reach_iff_run s).mp hs
    refine ⟨u, v, hu, ?_⟩
    rw [run_append, hu]
    exact hv
  · rintro ⟨u, v, hu, hclosed⟩
    refine ⟨v, ?_⟩
    rw [run_append, hu] at hclosed
    exact hclosed

/-- Every output on a run ending at reset is emitted by a returning slot. -/
theorem returningSlot_of_mem_trace
    (M : Machine S I) (s : S) (w : List I) (o : Out)
    (hreturn : M.run s w = M.reset) (hout : o ∈ M.trace s w) :
    ∃ t : S, ∃ i : I, M.ReturningSlot t i ∧ M.out t i = o := by
  induction w generalizing s with
  | nil =>
      exact False.elim (List.not_mem_nil hout)
  | cons i w ih =>
      change o ∈ M.out s i :: M.trace (M.next s i) w at hout
      rcases List.mem_cons.mp hout with hhead | htail
      · exact ⟨s, i, ⟨w, hreturn⟩, hhead.symm⟩
      · exact ih (M.next s i) hreturn htail

/-- A reachable returning slot supplies a closed walk containing its output. -/
theorem closed_trace_of_returningSlot
    (M : Machine S I) {s : S} {i : I}
    (hs : M.Reach s) (hreturn : M.ReturningSlot s i) :
    ∃ w : List I,
      M.run M.reset w = M.reset ∧ M.out s i ∈ M.trace M.reset w := by
  obtain ⟨u, v, hu, hclosed⟩ := (M.returningSlot_iff_closed_walk hs i).mp hreturn
  refine ⟨u ++ i :: v, hclosed, ?_⟩
  rw [trace_append, hu]
  exact List.mem_append.mpr (Or.inr (List.mem_cons_self))

/--
**Returning-slot characterization (V3 SI, counting without
listing).** On a reachable destination graph, F2 depends only on whether
returning slots include a commit output and an advance output.
-/
theorem F2_iff_returning_slots (M : Machine S I) (hF1 : M.F1) :
    M.F2 ↔
      (∃ s : S, ∃ i : I, M.ReturningSlot s i ∧ M.out s i = Out.commit) ∧
      (∃ s : S, ∃ i : I, M.ReturningSlot s i ∧ M.out s i = Out.advance) := by
  constructor
  · rintro ⟨w, hclosed, hcommit, hadvance⟩
    exact ⟨M.returningSlot_of_mem_trace M.reset w Out.commit hclosed hcommit,
      M.returningSlot_of_mem_trace M.reset w Out.advance hclosed hadvance⟩
  · rintro ⟨⟨s, i, hsi, hc⟩, ⟨t, j, htj, ha⟩⟩
    obtain ⟨u, hu, hcu⟩ := M.closed_trace_of_returningSlot (hF1 s) hsi
    obtain ⟨v, hv, hav⟩ := M.closed_trace_of_returningSlot (hF1 t) htj
    refine ⟨u ++ v, ?_, ?_, ?_⟩
    · rw [run_append, hu, hv]
    · rw [trace_append]
      exact List.mem_append.mpr (Or.inl (hc ▸ hcu))
    · rw [trace_append, hu]
      exact List.mem_append.mpr (Or.inr (ha ▸ hav))

/-- Change the output assignment while retaining the destination graph. -/
def withOutputs (M : Machine S I) (out : S → I → Out) : Machine S I :=
  { M with out := out }

@[simp] theorem withOutputs_run
    (M : Machine S I) (out : S → I → Out) (s : S) (w : List I) :
    (M.withOutputs out).run s w = M.run s w := by
  induction w generalizing s with
  | nil => rfl
  | cons i w ih => exact ih (M.next s i)

/-- Reachability is a property of the destination graph alone. -/
theorem withOutputs_F1 (M : Machine S I) (out : S → I → Out) :
    (M.withOutputs out).F1 ↔ M.F1 := by
  constructor
  · intro h s
    obtain ⟨w, hw⟩ := ((M.withOutputs out).reach_iff_run s).mp (h s)
    apply (M.reach_iff_run s).mpr
    exact ⟨w, (M.withOutputs_run out M.reset w) ▸ hw⟩
  · intro h s
    obtain ⟨w, hw⟩ := (M.reach_iff_run s).mp (h s)
    apply ((M.withOutputs out).reach_iff_run s).mpr
    exact ⟨w, (M.withOutputs_run out M.reset w).symm ▸ hw⟩

@[simp] theorem withOutputs_returningSlot
    (M : Machine S I) (out : S → I → Out) (s : S) (i : I) :
    (M.withOutputs out).ReturningSlot s i ↔ M.ReturningSlot s i := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, (M.withOutputs_run out (M.next s i) v).symm.trans hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, (M.withOutputs_run out (M.next s i) v).trans hv⟩

/--
**Free non-returning outputs.** Once the destination graph passes F1,
changing any outputs outside its returning slots leaves F2 unchanged.
This is the semantic justification for treating the other output slots as
free choices in the finite counting formula.
-/
theorem F2_iff_of_agree_on_returning_slots
    (M : Machine S I) (hF1 : M.F1) (out : S → I → Out)
    (hagree : ∀ s i, M.ReturningSlot s i → out s i = M.out s i) :
    (M.withOutputs out).F2 ↔ M.F2 := by
  rw [(M.withOutputs out).F2_iff_returning_slots ((M.withOutputs_F1 out).mpr hF1),
    M.F2_iff_returning_slots hF1]
  constructor
  · rintro ⟨⟨s, i, hsi, hc⟩, ⟨t, j, htj, ha⟩⟩
    have hs := (M.withOutputs_returningSlot out s i).mp hsi
    have ht := (M.withOutputs_returningSlot out t j).mp htj
    exact ⟨⟨s, i, hs, (hagree s i hs).symm.trans hc⟩,
      ⟨t, j, ht, (hagree t j ht).symm.trans ha⟩⟩
  · rintro ⟨⟨s, i, hsi, hc⟩, ⟨t, j, htj, ha⟩⟩
    exact ⟨⟨s, i, (M.withOutputs_returningSlot out s i).mpr hsi,
        (hagree s i hsi).trans hc⟩,
      ⟨t, j, (M.withOutputs_returningSlot out t j).mpr htj,
        (hagree t j htj).trans ha⟩⟩

end FDBRibosome.Machine
