/-!
# FDBRibosome.KineticBlock

Gated composition of kinetic blocks, and Proposition III of the
admissibility manuscript.

## The carrier

An elementary kinetic block on a microstate space `X` is a triple
`(cert, gated, driven)`:

* `gated x` says the block's barrier is low in microstate `x`;
* `driven x` is the microstate the block moves to when it fires;
* `cert x` says the block has reached irreversible completion.

A general block is a completion certificate together with a list of gated,
driven steps. Composition keeps the steps of both operands, so composites
need more than one step.

## The operation

`A ⋆ B` is gated composition: `A` completes before the barrier of `B` is
lowered. Formally, every step of `B` has its barrier replaced by the
certificate of `A`, and the composite is complete when `B` is.

The one modelling choice is what "the barrier of `B`" means when `B` is
itself a composite. Here a composite has one barrier: lowering it lowers
every barrier inside it. This is the manuscript's reading, in which a
bracketed pair "links … into a single composite transition".

## What follows

For all blocks, the two bracketings have the same first two groups of steps
and the same certificate. They differ in exactly one place: the steps of
the third block are gated by the certificate of the second block on the
left, and by the certificate of the first block on the right
(`star_left_steps`, `star_right_steps`).

On a four-flag cycle microstate, with a verification latch, a transfer and
a pointer shift:

* the two bracketings are different blocks (`star_not_associative`);
* the left bracketing keeps "moved only after joined, joined only after
  latched, latched only if fitting" on every reachable microstate;
* the right bracketing reaches a microstate that has moved without joining;
* the right bracketing still never joins without the latch. The failure of
  the right bracketing is the uncoupled shift, not an unverified transfer.

Trust rules: no `sorry`, no `native_decide`, no imports.
-/

namespace FDBRibosome

/-- One gated, driven step. -/
structure Step (X : Type) where
  gated : X → Bool
  driven : X → X

/--
A kinetic block: a completion certificate and a list of gated, driven
steps.
-/
structure KineticBlock (X : Type) where
  cert : X → Bool
  steps : List (Step X)

namespace KineticBlock

variable {X : Type}

/-- The elementary block given by a triple `(cert, gated, driven)`. -/
def elementary (cert gated : X → Bool) (driven : X → X) : KineticBlock X :=
  { cert := cert, steps := [{ gated := gated, driven := driven }] }

/-- Replace the barrier of every step by one signal. -/
def regate (g : X → Bool) (l : List (Step X)) : List (Step X) :=
  l.map (fun s => { s with gated := g })

/--
Gated composition. The steps of `B` fire only once `A` is certified
complete; the composite is complete when `B` is.
-/
def star (A B : KineticBlock X) : KineticBlock X :=
  { cert := B.cert, steps := A.steps ++ regate A.cert B.steps }

@[inherit_doc] scoped infixl:70 " ⋆ " => star

/-- The microstates a block can move to from `x`. -/
def enabled (B : KineticBlock X) (x : X) : List X :=
  (B.steps.filter (fun s => s.gated x)).map (fun s => s.driven x)

/-- Microstates reachable from `x₀` by firing enabled steps. -/
inductive Reaches (B : KineticBlock X) (x₀ : X) : X → Prop where
  | start : Reaches B x₀ x₀
  | step {x y : X} : Reaches B x₀ x → y ∈ enabled B x → Reaches B x₀ y

/-! ## The two bracketings, for all blocks -/

theorem regate_append (g : X → Bool) (l₁ l₂ : List (Step X)) :
    regate g (l₁ ++ l₂) = regate g l₁ ++ regate g l₂ := by
  simp [regate]

/-- Lowering a barrier that has already been replaced replaces it again. -/
theorem regate_regate (g h : X → Bool) (l : List (Step X)) :
    regate g (regate h l) = regate g l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
      show ({ gated := g, driven := s.driven } : Step X) ::
          regate g (regate h l) =
        ({ gated := g, driven := s.driven } : Step X) :: regate g l
      rw [ih]

/--
Left bracketing: the third block waits for the certificate of the second.
-/
theorem star_left_steps (A B C : KineticBlock X) :
    ((A ⋆ B) ⋆ C).steps =
      A.steps ++ regate A.cert B.steps ++ regate B.cert C.steps :=
  rfl

/--
Right bracketing: the third block waits for the certificate of the first.
-/
theorem star_right_steps (A B C : KineticBlock X) :
    (A ⋆ (B ⋆ C)).steps =
      A.steps ++ regate A.cert B.steps ++ regate A.cert C.steps := by
  show A.steps ++ regate A.cert (B.steps ++ regate B.cert C.steps) =
    A.steps ++ regate A.cert B.steps ++ regate A.cert C.steps
  rw [regate_append, regate_regate, List.append_assoc]

/-- Both bracketings are complete when the third block is. -/
theorem star_cert (A B C : KineticBlock X) :
    ((A ⋆ B) ⋆ C).cert = C.cert ∧ (A ⋆ (B ⋆ C)).cert = C.cert :=
  ⟨rfl, rfl⟩

/--
The only obstruction to associativity is the certificate that gates the
third block. If the first two blocks share a certificate, the bracketings
agree.
-/
theorem star_assoc_of_cert_eq
    (A B C : KineticBlock X) (h : A.cert = B.cert) :
    (A ⋆ B) ⋆ C = A ⋆ (B ⋆ C) := by
  have hs : ((A ⋆ B) ⋆ C).steps = (A ⋆ (B ⋆ C)).steps := by
    rw [star_left_steps, star_right_steps, h]
  calc (A ⋆ B) ⋆ C
      = { cert := C.cert, steps := ((A ⋆ B) ⋆ C).steps } := rfl
    _ = { cert := C.cert, steps := (A ⋆ (B ⋆ C)).steps } := by rw [hs]
    _ = A ⋆ (B ⋆ C) := rfl

/-- An invariant of the start microstate and of every step holds wherever
the block can reach. -/
theorem Reaches.invariant
    {B : KineticBlock X} {x₀ : X} (Inv : X → Prop)
    (h0 : Inv x₀)
    (hstep : ∀ x y : X, Inv x → y ∈ enabled B x → Inv y) :
    ∀ x : X, Reaches B x₀ x → Inv x := by
  intro x hx
  induction hx with
  | start => exact h0
  | step _ hy ih => exact hstep _ _ ih hy

/-! ## The cycle microstate -/

/--
One cycle, four flags.

* `fit`: the presented candidate is the matching one. No block can change
  this flag.
* `latched`: the verification latch has closed.
* `joined`: the covalent transfer has happened.
* `moved`: the pointer has advanced by one group.
-/
structure Micro where
  fit : Bool
  latched : Bool
  joined : Bool
  moved : Bool
  deriving DecidableEq, Repr

/-- The cycle starts with nothing done. -/
def start (fit : Bool) : Micro :=
  { fit := fit, latched := false, joined := false, moved := false }

/-- The verification latch. It closes only on a fitting candidate. -/
def verify : KineticBlock Micro :=
  elementary
    (fun x => x.latched)
    (fun x => !x.latched)
    (fun x => { x with latched := x.fit })

/-- The covalent transfer. -/
def transfer : KineticBlock Micro :=
  elementary
    (fun x => x.joined)
    (fun x => !x.joined)
    (fun x => { x with joined := true })

/-- The pointer shift. -/
def shift : KineticBlock Micro :=
  elementary
    (fun x => x.moved)
    (fun x => !x.moved)
    (fun x => { x with moved := true })

/--
Moved only after joined, joined only after latched, latched only if
fitting.
-/
def Coupled (x : Micro) : Bool :=
  (!x.moved || x.joined) && (!x.joined || x.latched) && (!x.latched || x.fit)

/-- Joined only after latched, latched only if fitting. -/
def Proofread (x : Micro) : Bool :=
  (!x.joined || x.latched) && (!x.latched || x.fit)

/-! ## Proposition III -/

/--
After the latch has closed and before the transfer, the left bracketing
offers the transfer alone. The right bracketing offers the transfer and the
shift.
-/
theorem enabled_differ :
    enabled ((verify ⋆ transfer) ⋆ shift)
        { fit := true, latched := true, joined := false, moved := false } ≠
      enabled (verify ⋆ (transfer ⋆ shift))
        { fit := true, latched := true, joined := false, moved := false } := by
  decide

/-- **Gated composition is not associative.** -/
theorem star_not_associative :
    (verify ⋆ transfer) ⋆ shift ≠ verify ⋆ (transfer ⋆ shift) := by
  intro h
  exact enabled_differ
    (congrArg
      (fun B =>
        enabled B
          { fit := true, latched := true, joined := false, moved := false })
      h)

theorem left_step_keeps_coupled :
    ∀ x : Micro, Coupled x = true →
      ∀ y : Micro, y ∈ enabled ((verify ⋆ transfer) ⋆ shift) x →
        Coupled y = true := by
  intro ⟨fit, latched, joined, moved⟩
  cases fit <;> cases latched <;> cases joined <;> cases moved <;> decide

/--
**The left bracketing stays coupled.** From either start, every reachable
microstate has moved only after joining, joined only after latching, and
latched only on a fitting candidate.
-/
theorem left_bracketing_coupled (fit : Bool) :
    ∀ x : Micro,
      Reaches ((verify ⋆ transfer) ⋆ shift) (start fit) x →
        Coupled x = true :=
  Reaches.invariant (fun x => Coupled x = true)
    (by cases fit <;> decide)
    (fun x y hx hy => left_step_keeps_coupled x hx y hy)

/--
**The right bracketing uncouples the shift.** From the fitting start it
reaches a microstate in which the pointer has moved and no transfer has
happened.
-/
theorem right_bracketing_uncoupled :
    ∃ x : Micro,
      Reaches (verify ⋆ (transfer ⋆ shift)) (start true) x ∧
      x.moved = true ∧
      x.joined = false := by
  refine
    ⟨{ fit := true, latched := true, joined := false, moved := true },
      ?_, rfl, rfl⟩
  have h1 :
      Reaches (verify ⋆ (transfer ⋆ shift)) (start true)
        { fit := true, latched := true, joined := false, moved := false } :=
    Reaches.step Reaches.start (by decide)
  exact Reaches.step h1 (by decide)

theorem right_step_keeps_proofread :
    ∀ x : Micro, Proofread x = true →
      ∀ y : Micro, y ∈ enabled (verify ⋆ (transfer ⋆ shift)) x →
        Proofread y = true := by
  intro ⟨fit, latched, joined, moved⟩
  cases fit <;> cases latched <;> cases joined <;> cases moved <;> decide

/--
**The right bracketing still verifies before it joins.** Its failure is the
uncoupled shift. It does not permit a transfer without the latch.
-/
theorem right_bracketing_still_proofread (fit : Bool) :
    ∀ x : Micro,
      Reaches (verify ⋆ (transfer ⋆ shift)) (start fit) x →
        Proofread x = true :=
  Reaches.invariant (fun x => Proofread x = true)
    (by cases fit <;> decide)
    (fun x y hx hy => right_step_keeps_proofread x hx y hy)

/--
**Proposition III.** Gated composition of verification, transfer and shift
is not associative. The left bracketing keeps the cycle coupled on every
reachable microstate. The right bracketing reaches a microstate that has
moved without joining, while still never joining without the latch.
-/
theorem proposition_III :
    ((verify ⋆ transfer) ⋆ shift ≠ verify ⋆ (transfer ⋆ shift)) ∧
    (∀ (fit : Bool) (x : Micro),
      Reaches ((verify ⋆ transfer) ⋆ shift) (start fit) x →
        Coupled x = true) ∧
    (∃ x : Micro,
      Reaches (verify ⋆ (transfer ⋆ shift)) (start true) x ∧
      x.moved = true ∧
      x.joined = false) ∧
    (∀ (fit : Bool) (x : Micro),
      Reaches (verify ⋆ (transfer ⋆ shift)) (start fit) x →
        Proofread x = true) :=
  ⟨star_not_associative,
    left_bracketing_coupled,
    right_bracketing_uncoupled,
    right_bracketing_still_proofread⟩

end KineticBlock

end FDBRibosome
