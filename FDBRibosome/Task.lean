import FDBRibosome.Machine
import FDBRibosome.ReturningSlots

/-!
# FDBRibosome.Task

The output-order part of a serial construction task. A commitment appends
one unit to a product; an advance moves the reading pointer by one group.
Idle outputs change neither quantity. The group size and the physical
realization are left open.

The strict structural screen accepts every finite run exactly when its
non-idle outputs alternate, commitment first. This is a zero-violation
ordering condition. Its relation to finite-error admissibility belongs
to the kinetic layer. Failure of this screen is not a kinetic exclusion.

These requirements describe ordered execution. They do not assume any
construction-cost or growth-demand condition. Input presentation weights,
rate realizations and measured kinetic observables are separate layers.
-/

namespace FDBRibosome

namespace OutputTask

/-- Number of product extensions represented by an output word. -/
def commits : List Out → Nat
  | [] => 0
  | .commit :: w => commits w + 1
  | _ :: w => commits w

/-- Number of reading-pointer movements represented by an output word. -/
def advances : List Out → Nat
  | [] => 0
  | .advance :: w => advances w + 1
  | _ :: w => advances w

/-- `true` records one commitment awaiting its matching advance. -/
def step : Bool → Out → Option Bool
  | p, .idle => some p
  | false, .commit => some true
  | true, .advance => some false
  | _, _ => none

/-- A deterministic monitor; an illegal output makes the word fail. -/
def scan (pending : Bool) : List Out → Option Bool
  | [] => some pending
  | o :: w => (step pending o).bind (fun p => scan p w)

theorem scan_append (p : Bool) (u v : List Out) :
    scan p (u ++ v) = (scan p u).bind (fun q => scan q v) := by
  induction u generalizing p with
  | nil => rfl
  | cons o u ih =>
      cases p <;> cases o <;> simp [scan, step, ih]

/-- Successful execution preserves the balance of commitments and moves. -/
theorem scan_balance (p q : Bool) (w : List Out)
    (h : scan p w = some q) :
    commits w + (if p then 1 else 0) =
      advances w + (if q then 1 else 0) := by
  induction w generalizing p q with
  | nil =>
      simp only [scan, Option.some.injEq] at h
      subst q
      rfl
  | cons o w ih =>
      cases p <;> cases o <;> simp only [scan, step, Option.bind_some,
        Option.bind_none] at h
      · simpa [commits, advances] using ih false q h
      · have hb := ih true q h
        simp only [commits, advances]
        cases q <;> simp_all
      · cases h
      · simpa [commits, advances] using ih true q h
      · cases h
      · have hb := ih false q h
        simp only [commits, advances]
        cases q <;> simp_all <;> omega

/-- A closed, ordered word has equal numbers of extensions and moves. -/
theorem closed_balance (w : List Out) (h : scan false w = some false) :
    commits w = advances w := by
  simpa using scan_balance false false w h

/-- One accepted group: one extension, with the ordering monitor closed. -/
def OneGroup (w : List Out) : Prop :=
  scan false w = some false ∧ commits w = 1

/-- The one-group output contract entails exactly one pointer movement. -/
theorem oneGroup_effect (w : List Out) (h : OneGroup w) :
    commits w = 1 ∧ advances w = 1 := by
  exact ⟨h.2, (closed_balance w h.1).symm.trans h.2⟩

/-- A word legal from both initial phases cannot contain a commitment. -/
theorem no_commit_of_both_phases (w : List Out) (q r : Bool)
    (h0 : scan false w = some q) (h1 : scan true w = some r) :
    Out.commit ∉ w := by
  induction w with
  | nil => simp
  | cons o w ih =>
      cases o with
      | idle =>
          simp only [scan, step, Option.bind_some] at h0 h1
          have h := ih h0 h1
          simpa using h
      | commit => simp [scan, step] at h1
      | advance => simp [scan, step] at h0

end OutputTask

namespace Machine

variable {S I : Type}

/-- All runs obey the strict commit/advance ordering screen. -/
def StrictCoupling (M : Machine S I) : Prop :=
  ∀ w : List I, ∃ p : Bool, OutputTask.scan false (M.trace M.reset w) = some p

/-- A state-level phase assignment is a sufficient certificate of coupling.
It is not asserted to characterize every machine passing the screen. -/
structure CouplingCertificate (M : Machine S I) where
  phase : S → Bool
  reset_clear : phase M.reset = false
  step_ok : ∀ s i, OutputTask.step (phase s) (M.out s i) = some (phase (M.next s i))

theorem CouplingCertificate.scan_run {M : Machine S I}
    (C : M.CouplingCertificate) (s : S) (w : List I) :
    OutputTask.scan (C.phase s) (M.trace s w) = some (C.phase (M.run s w)) := by
  induction w generalizing s with
  | nil => rfl
  | cons i w ih =>
      simp only [trace, run, OutputTask.scan, C.step_ok, Option.bind_some]
      exact ih (M.next s i)

theorem CouplingCertificate.strictCoupling {M : Machine S I}
    (C : M.CouplingCertificate) : M.StrictCoupling := by
  intro w
  refine ⟨C.phase (M.run M.reset w), ?_⟩
  have h := C.scan_run M.reset w
  simpa only [C.reset_clear] using h

/-- Strict execution can have at most one unmatched commitment. -/
theorem StrictCoupling.prefix_balance {M : Machine S I}
    (h : M.StrictCoupling) (w : List I) :
    OutputTask.commits (M.trace M.reset w) = OutputTask.advances (M.trace M.reset w) ∨
    OutputTask.commits (M.trace M.reset w) = OutputTask.advances (M.trace M.reset w) + 1 := by
  obtain ⟨p, hp⟩ := h w
  have hb := OutputTask.scan_balance false p (M.trace M.reset w) hp
  cases p with
  | false => exact Or.inl (by simpa using hb)
  | true => exact Or.inr (by simpa using hb)

/-- Productivity plus strict ordering forces every return to reset to
clear the pending commitment. Otherwise a productive continuation would
have to be legal from both phases. -/
theorem StrictCoupling.reset_clear {M : Machine S I}
    (h : M.StrictCoupling) (hf2 : M.F2) (w : List I)
    (hw : M.run M.reset w = M.reset) :
    OutputTask.scan false (M.trace M.reset w) = some false := by
  obtain ⟨p, hp⟩ := h w
  cases p with
  | false => exact hp
  | true =>
      obtain ⟨v, _, hc, _⟩ := hf2
      obtain ⟨q, hq⟩ := h v
      obtain ⟨r, hr⟩ := h (w ++ v)
      rw [trace_append, hw, OutputTask.scan_append, hp] at hr
      have hr' : OutputTask.scan true (M.trace M.reset v) = some r := hr
      exact False.elim (OutputTask.no_commit_of_both_phases _ q r hq hr' hc)

theorem StrictCoupling.reset_balance {M : Machine S I}
    (h : M.StrictCoupling) (hf2 : M.F2) (w : List I)
    (hw : M.run M.reset w = M.reset) :
    OutputTask.commits (M.trace M.reset w) = OutputTask.advances (M.trace M.reset w) :=
  OutputTask.closed_balance _ (h.reset_clear hf2 w hw)

/-- Cyclic productive execution with strict ordering needs distinguishable
states. This is a control-memory requirement of the declared task, without
any assumption about the physical realization or construction budget. -/
theorem StrictCoupling.not_subsingleton {M : Machine S I}
    (h : M.StrictCoupling) (hf2 : M.F2) : ¬ Subsingleton S := by
  intro hS
  obtain ⟨w, hw, hc, ha⟩ := hf2
  obtain ⟨s, i, _, hcommit⟩ := M.returningSlot_of_mem_trace M.reset w Out.commit hw hc
  have hs : s = M.reset := hS.elim _ _
  rw [hs] at hcommit
  have hreturn : M.run M.reset [i] = M.reset := hS.elim _ _
  have hclosed := h.reset_clear ⟨w, hw, hc, ha⟩ [i] hreturn
  simp [trace, OutputTask.scan, OutputTask.step, hcommit] at hclosed

/-- A positive control with a retained phase and no assigned anatomy. -/
def orderedControl : Machine Bool Unit where
  reset := false
  next s _ := !s
  out s _ := if s then .advance else .commit

def orderedControlCertificate : orderedControl.CouplingCertificate where
  phase := id
  reset_clear := rfl
  step_ok s _ := by cases s <;> rfl

theorem orderedControl_productive_and_coupled :
    orderedControl.F2 ∧ orderedControl.StrictCoupling := by
  constructor
  · exact ⟨[(), ()], rfl, by simp [trace, orderedControl], by simp [trace, orderedControl]⟩
  · exact orderedControlCertificate.strictCoupling

/-- A negative control: both actions are available, but no phase is kept. -/
def unorderedControl : Machine Unit Bool where
  reset := ()
  next _ _ := ()
  out _ i := if i then .commit else .advance

/-- Reachability and a productive cycle do not imply ordered execution. -/
theorem productive_filters_do_not_imply_strictCoupling :
    unorderedControl.F1 ∧ unorderedControl.F2 ∧ ¬ unorderedControl.StrictCoupling := by
  constructor
  · intro s
    cases s
    exact Reach.reset
  constructor
  · exact ⟨[true, false], rfl, by simp [trace, unorderedControl], by simp [trace, unorderedControl]⟩
  · intro h
    obtain ⟨p, hp⟩ := h [false]
    simp [trace, unorderedControl, OutputTask.scan, OutputTask.step] at hp

end Machine

end FDBRibosome
