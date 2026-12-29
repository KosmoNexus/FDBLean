import FDBLean.ComplementToWobble
import FDBLean.EditSequences

/-!
# FDBLean.PhysicalEditing

Physical hydrolytic editing and canonical mRNA readout are separate maps.
The physical alphabet contains the four canonical bases and inosine. The
declared edit sends A to I and C to U. The declared mRNA readout identifies
I with G, recovering the existing four-base `recodeBase` exactly.

The readout is a contextual encoding, not chemical identity and not a
universal rule for every inosine pairing or every decoding context. In
particular, the selected reference pair I·C has two contacts, whereas G·C
has three. `referencePairStrong` records only these specified reference
pair classes; it is not a hydrogen-bond count for every molecular context.

This module makes the scope of the canonical results explicit. The physical
fixed set is {I,G,U}; its readout is {G,U}. Physical M records both edit
channels, physical reference-pair S changes only for C→U, and canonical
readout S records both. No new empirical universality claim is an axiom.
-/

namespace FDBLean.PhysicalEditing

open Base

/-- A canonical nucleotide or inosine, kept chemically distinct from G. -/
inductive EditedBase
  | canonical : Base → EditedBase
  | inosine
  deriving DecidableEq, Repr

open EditedBase

/-- Inclusion of the canonical alphabet into the physical edit alphabet. -/
def embed : Base → EditedBase := canonical

/-- The specified hydrolytic channels; product bases are fixed. -/
def physicalEdit : EditedBase → EditedBase
  | canonical A => inosine
  | canonical C => canonical U
  | canonical G => canonical G
  | canonical U => canonical U
  | inosine => inosine

/-- Canonical coding readout for the declared mRNA context. -/
def mrnaReadout : EditedBase → Base
  | canonical b => b
  | inosine => G

@[simp]
theorem readout_embed (b : Base) : mrnaReadout (embed b) = b := rfl

/-- The old recoding map is precisely the readout of the physical edit. -/
theorem readout_edit (x : EditedBase) :
    mrnaReadout (physicalEdit x) = recodeBase (mrnaReadout x) := by
  cases x with
  | canonical b => cases b <;> rfl
  | inosine => rfl

/-- Coding equivalence does not identify the physical molecules. -/
theorem readout_not_injective : ¬ Function.Injective mrnaReadout := by
  intro h
  have impossible : inosine = canonical G := h rfl
  cases impossible

theorem physicalEdit_idempotent (x : EditedBase) :
    physicalEdit (physicalEdit x) = physicalEdit x := by
  cases x with
  | canonical b => cases b <;> rfl
  | inosine => rfl

/-- Physical fixed points include inosine as well as canonical G and U. -/
theorem physical_fixed_iff (x : EditedBase) :
    physicalEdit x = x ↔ x = inosine ∨ x = canonical G ∨ x = canonical U := by
  cases x with
  | canonical b => cases b <;> simp [physicalEdit]
  | inosine => simp [physicalEdit]

/-- The readout of a physical fixed point is a canonical fixed point. -/
theorem readout_fixed_iff (x : EditedBase) :
    recodeBase (mrnaReadout x) = mrnaReadout x ↔ physicalEdit x = x := by
  cases x with
  | canonical b => cases b <;> simp [mrnaReadout, recodeBase, physicalEdit]
  | inosine => simp [mrnaReadout, recodeBase, physicalEdit]

/-! ## Independent physical and readout observables -/

/-- Inosine is a purine; the canonical ring table is unchanged. -/
def physicalR : EditedBase → Bool
  | canonical b => rBit b
  | inosine => false

/-- Inosine has the keto group at the diagnostic pairing position. -/
def physicalM : EditedBase → Bool
  | canonical b => mBit b
  | inosine => true

/--
Three-contact (`true`) versus two-contact (`false`) reference-pair class.
Canonical bases use their Watson–Crick reference pairs; inosine uses I·C.
-/
def referencePairStrong : EditedBase → Bool
  | canonical b => sBit b
  | inosine => false

/-- Parity in the declared physical reference-trait table. -/
def physicalParity (x : EditedBase) : Bool :=
  Bool.xor (Bool.xor (physicalR x) (referencePairStrong x)) (physicalM x)

/-- Readout preserves R and M; only inosine changes the S label. -/
theorem readout_trait_boundary (x : EditedBase) :
    rBit (mrnaReadout x) = physicalR x ∧
    mBit (mrnaReadout x) = physicalM x ∧
    (sBit (mrnaReadout x) ≠ referencePairStrong x ↔ x = inosine) := by
  cases x with
  | canonical b =>
      cases b <;> simp [mrnaReadout, physicalR, physicalM, referencePairStrong]
  | inosine =>
      simp [mrnaReadout, physicalR, physicalM, referencePairStrong, rBit, mBit, sBit]

/--
Physical editing preserves the ring bit and produces a keto base. Its
reference-pair contact class changes exactly for the cytidine channel.
-/
theorem physical_edit_traits (x : EditedBase) :
    physicalR (physicalEdit x) = physicalR x ∧
    physicalM (physicalEdit x) = true ∧
    (referencePairStrong (physicalEdit x) ≠ referencePairStrong x ↔
      x = canonical C) := by
  cases x with
  | canonical b =>
      cases b <;> simp [physicalEdit, physicalR, physicalM, referencePairStrong,
        rBit, mBit, sBit]
  | inosine => simp [physicalEdit, physicalR, physicalM, referencePairStrong]

/-- Canonical parity is even; inosine is the odd member of this five-base table. -/
theorem physical_parity_iff_inosine (x : EditedBase) :
    physicalParity x = true ↔ x = inosine := by
  cases x with
  | canonical b =>
      cases b <;> simp [physicalParity, physicalR, physicalM, referencePairStrong,
        rBit, mBit, sBit]
  | inosine => simp [physicalParity, physicalR, physicalM, referencePairStrong]

/-- Physical A→I leaves the canonical parity class; physical C→U stays in it. -/
theorem physical_edit_parity (b : Base) :
    physicalParity (physicalEdit (embed b)) = true ↔ b = A := by
  cases b <;> simp [physical_parity_iff_inosine, embed, physicalEdit]

/-! ## Codon masks and sequences -/

abbrev PhysicalCodon := Fin 3 → EditedBase

def embedCodon (c : Codon) : PhysicalCodon := fun i => embed (c i)

def readoutCodon (c : PhysicalCodon) : Codon := fun i => mrnaReadout (c i)

def editCodon (sites : CodonProfile) (c : PhysicalCodon) : PhysicalCodon :=
  fun i => if sites i = true then physicalEdit (c i) else c i

def editSeq : List CodonProfile → PhysicalCodon → PhysicalCodon
  | [], c => c
  | sites :: rest, c => editSeq rest (editCodon sites c)

/-- The complete codon diagram commutes for every site mask. -/
theorem readout_editCodon (sites : CodonProfile) (c : PhysicalCodon) :
    readoutCodon (editCodon sites c) = recodeCodon sites (readoutCodon c) := by
  funext i
  cases h : sites i <;>
    simp [readoutCodon, editCodon, recodeCodon, h, readout_edit]

/-- Every physical edit sequence projects to the existing canonical edit sequence. -/
theorem readout_editSeq (sites : List CodonProfile) (c : PhysicalCodon) :
    readoutCodon (editSeq sites c) = recodeSeq sites (readoutCodon c) := by
  induction sites generalizing c with
  | nil => rfl
  | cons s rest ih =>
      simp only [editSeq, recodeSeq, ih, readout_editCodon]

/--
One admissible physical edit has separate physical and coding consequences.
Physical M and readout S recover the whole mask; physical reference-pair S
detects only its C→U sites.
-/
theorem physical_and_readout_editing
    (sites : CodonProfile) (c : Codon) (h : AdmissibleEditing sites c) (i : Fin 3) :
    physicalR (editCodon sites (embedCodon c) i) = rBit (c i) ∧
    physicalM (editCodon sites (embedCodon c) i) = Bool.xor (mBit (c i)) (sites i) ∧
    (referencePairStrong (editCodon sites (embedCodon c) i) ≠ sBit (c i) ↔
      sites i = true ∧ c i = C) ∧
    sBit (mrnaReadout (editCodon sites (embedCodon c) i)) =
      Bool.xor (sBit (c i)) (sites i) := by
  cases hs : sites i with
  | false =>
      simp [editCodon, embedCodon, embed, physicalR, physicalM,
        referencePairStrong, mrnaReadout, hs]
  | true =>
      rcases h i hs with hA | hC
      · simp [editCodon, embedCodon, embed, physicalEdit, physicalR, physicalM,
          referencePairStrong, mrnaReadout, rBit, mBit, sBit, hs, hA]
      · simp [editCodon, embedCodon, embed, physicalEdit, physicalR, physicalM,
          referencePairStrong, mrnaReadout, rBit, mBit, sBit, hs, hC]

/-- The edit mask can be recovered without identifying inosine with guanosine. -/
theorem physical_M_recovers_mask
    (sites : CodonProfile) (c : Codon) (h : AdmissibleEditing sites c) :
    (fun i => Bool.xor (mBit (c i))
      (physicalM (editCodon sites (embedCodon c) i))) = sites := by
  funext i
  rw [(physical_and_readout_editing sites c h i).2.1]
  cases mBit (c i) <;> cases sites i <;> rfl

/-- A physical codon is fixed by full editing exactly on {I,G,U}³. -/
theorem full_edit_fixed_iff (c : PhysicalCodon) :
    editCodon fullMask c = c ↔
      ∀ i : Fin 3, c i = inosine ∨ c i = canonical G ∨ c i = canonical U := by
  constructor
  · intro h i
    apply (physical_fixed_iff (c i)).1
    have hi := congrFun h i
    simpa [editCodon, fullMask] using hi
  · intro h
    funext i
    have hi := (physical_fixed_iff (c i)).2 (h i)
    simpa [editCodon, fullMask] using hi

/-- Full physical editing is fixed, and its canonical readout is absorbing. -/
theorem full_edit_closure (c : PhysicalCodon) :
    editCodon fullMask (editCodon fullMask c) = editCodon fullMask c ∧
    AbsorbingCodon (readoutCodon (editCodon fullMask c)) := by
  constructor
  · funext i
    simpa [editCodon, fullMask] using physicalEdit_idempotent (c i)
  · rw [readout_editCodon]
    exact full_recode_is_absorbing (readoutCodon c)

/--
The complement-to-completed-wobble identity is a readout identity. Its
statement does not equate a physical I-containing pair with a G-containing pair.
-/
theorem readout_complement_transport (b : Base) :
    mrnaReadout (physicalEdit (embed (tauC b))) =
      tauW (mrnaReadout (physicalEdit (embed b))) := by
  simpa only [readout_edit, readout_embed] using
    recodeBase_tauC_eq_tauW_recodeBase b

end FDBLean.PhysicalEditing
