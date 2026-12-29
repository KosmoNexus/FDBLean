import FDBLean.ForcedAlphabet
import FDBLean.TransformationLaws
import FDBLean.ComplementToWobble
import FDBLean.FanoObstruction
import FDBLean.EditSequences
import FDBLean.FlagshipSupplement
import FDBLean.StericGauge
import FDBLean.PhysicalEditing

/-!
# FDBLean.Flagship

One theorem for each numbered result of the genetic-code manuscript, stated
the way the manuscript states it, in the manuscript's order.

Why this file exists.

* A reader can open one file and find `proposition_1` through
  `proposition_11`, instead of assembling each result from several modules.
* The imports above do not include `AminoAcid`, `StandardCode`, `Charge`
  or `PositionalChargeLaw`. No codon-to-amino-acid table can enter any
  result stated here. The import graph enforces that, not a promise.
* `FDBLean.FlagshipAxiomAudit` pins the axioms of every theorem below at
  build time.

Trust rules: no `sorry`, no `native_decide`.
-/

namespace FDBLean

namespace Flagship

open Base

/-! ## Proposition 1 -/

/--
**Proposition 1 (two-bit occupancy and triadic parity rule).**
The pair `(R, S)` maps the four bases one-to-one onto the four two-bit
states. Any two of the three traits identify every base. The third trait is
the sum of the other two modulo 2.
-/
theorem proposition_1 :
    Function.Bijective (fun b : Base => (rBit b, sBit b)) ∧
    Function.Injective (fun b : Base => (rBit b, mBit b)) ∧
    Function.Injective (fun b : Base => (sBit b, mBit b)) ∧
    (∀ b : Base, Bool.xor (rBit b) (sBit b) = mBit b) ∧
    (∀ b : Base, Bool.xor (Bool.xor (rBit b) (sBit b)) (mBit b) = false) :=
  ⟨rs_profile_bijective,
    rm_profile_injective,
    sm_profile_injective,
    profile_xor_law,
    profile_total_xor_zero⟩

/-! ## Proposition 2 -/

/--
**Proposition 2 (each relation conserves exactly one chemical trait).**
Transition preserves `R`, complementation preserves `S`, wobble preserves
`M`, and each flips the other two.
-/
theorem proposition_2 :
    (∀ b : Base,
      rBit (tauT b) = rBit b ∧
      sBit (tauT b) = !(sBit b) ∧
      mBit (tauT b) = !(mBit b)) ∧
    (∀ b : Base,
      rBit (tauC b) = !(rBit b) ∧
      sBit (tauC b) = sBit b ∧
      mBit (tauC b) = !(mBit b)) ∧
    (∀ b : Base,
      rBit (tauW b) = !(rBit b) ∧
      sBit (tauW b) = !(sBit b) ∧
      mBit (tauW b) = mBit b) :=
  ⟨tauT_preserves_exactly_R,
    tauC_preserves_exactly_S,
    tauW_preserves_exactly_M⟩

/-! ## Theorem 3 -/

/--
**Theorem 3 (exhaustive classification of complete pairwise swaps).**
The three relations are fixed-point-free involutions, they are distinct,
and there is no fourth.
-/
theorem theorem_3 :
    (IsFixedPointFreeInvolution tauC ∧
      IsFixedPointFreeInvolution tauT ∧
      IsFixedPointFreeInvolution tauW) ∧
    (tauC ≠ tauT ∧ tauC ≠ tauW ∧ tauT ≠ tauW) ∧
    (∀ f : Base → Base,
      IsFixedPointFreeInvolution f →
        f = tauC ∨ f = tauT ∨ f = tauW) :=
  ⟨named_relations_are_fixed_point_free_involutions,
    tau_pairwise_distinct,
    fixed_point_free_involution_classification⟩

/-! ## Theorem 4 -/

/--
**Theorem 4 (forced Klein four-group symmetry).**
The identity and the three relations are the action of the Klein
four-group; the action respects the group law; the group is associative,
commutative and of exponent two; the action is simply transitive; and
complementation and transition compose, in either order, to wobble.
-/
theorem theorem_4 :
    (kleinAct Klein.e = id ∧
      kleinAct Klein.c = tauC ∧
      kleinAct Klein.t = tauT ∧
      kleinAct Klein.w = tauW) ∧
    (∀ (g h : Klein) (b : Base),
      kleinAct (g.mul h) b = kleinAct g (kleinAct h b)) ∧
    (∀ g h k : Klein, (g.mul h).mul k = g.mul (h.mul k)) ∧
    (∀ g h : Klein, g.mul h = h.mul g) ∧
    (∀ g : Klein, g.mul g = Klein.e) ∧
    (∀ a b : Base, ∃! g : Klein, kleinAct g a = b) ∧
    (tauC ∘ tauT = tauW ∧ tauT ∘ tauC = tauW) :=
  ⟨⟨funext kleinAct_identity, kleinAct_c, kleinAct_t, kleinAct_w⟩,
    kleinAct_mul,
    Klein.mul_assoc,
    Klein.mul_comm,
    Klein.self_inverse,
    nucleotide_alphabet_is_klein_torsor,
    ⟨tauC_comp_tauT_eq_tauW, tauT_comp_tauC_eq_tauW⟩⟩

/-! ## Theorem 5 -/

/--
**Theorem 5 (interlocking 3-net geometry of the 64 codons).**
There are 64 codons and 8 profile values. Each profile map has eight
classes of eight codons. A class of one trait meets a class of another in
exactly one codon. The third profile is the sum of the other two.
-/
theorem theorem_5 (origin : Base) :
    (Fintype.card Codon = 64 ∧ Fintype.card CodonProfile = 8) ∧
    ((∀ r : CodonProfile,
        (Finset.univ.filter
          (fun c : Codon => rProfileAt origin c = r)).card = 8) ∧
      (∀ s : CodonProfile,
        (Finset.univ.filter
          (fun c : Codon => sProfileAt origin c = s)).card = 8) ∧
      (∀ m : CodonProfile,
        (Finset.univ.filter
          (fun c : Codon => mProfileAt origin c = m)).card = 8)) ∧
    ((∀ r s : CodonProfile,
        ∃! c : Codon, rProfileAt origin c = r ∧ sProfileAt origin c = s) ∧
      (∀ r m : CodonProfile,
        ∃! c : Codon, rProfileAt origin c = r ∧ mProfileAt origin c = m) ∧
      (∀ s m : CodonProfile,
        ∃! c : Codon, sProfileAt origin c = s ∧ mProfileAt origin c = m)) ∧
    (∀ (c : Codon) (i : Fin 3),
      Bool.xor (rProfileAt origin c i) (sProfileAt origin c i) =
        mProfileAt origin c i) :=
  ⟨⟨card_codon, card_codonProfile⟩,
    ⟨rProfile_fiber_card origin,
      sProfile_fiber_card origin,
      mProfile_fiber_card origin⟩,
    codon_profiles_pairwise_transverse origin,
    codon_profile_xor_law origin⟩

/-! ## Proposition 6 -/

/--
**Proposition 6 (the 22/42 codon split).**
Relative to any origin, 22 codons are homogeneous and 42 are generic. Away
from the origin codon each homogeneous class holds seven codons, and the
three classes meet only in the origin codon: `22 = 7 + 7 + 7 + 1`.
-/
theorem proposition_6 (origin : Base) :
    (homogeneousUnion origin).card = 22 ∧
    (genericCodons origin).card = 42 ∧
    ((homogeneousR origin).erase (originCodon origin)).card = 7 ∧
    ((homogeneousS origin).erase (originCodon origin)).card = 7 ∧
    ((homogeneousM origin).erase (originCodon origin)).card = 7 ∧
    homogeneousR origin ∩ homogeneousS origin = {originCodon origin} ∧
    homogeneousR origin ∩ homogeneousM origin = {originCodon origin} ∧
    homogeneousS origin ∩ homogeneousM origin = {originCodon origin} :=
  have h := homogeneous_decomposition origin
  ⟨homogeneousUnion_card origin,
    genericCodons_card origin,
    h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-! ## Theorem 7 -/

/--
**Theorem 7 (the canonical readout recoding trichotomy).**
For one admissible edit in the canonical readout: the ring bit is unchanged,
the amino/keto bit moves only from amino to keto, and the canonical S label
flips at exactly the edited positions. Physical A→I preserves its specified
reference-pair contact class; `editing_readout_bridge` and `PhysicalEditing`
state the physical/readout distinction. The same three laws hold along
any sequence of readout edits. Editing every position ends in `{G, U}³`, which is fixed by further
editing and which is the zero class of the `M` profile at origin `G` and at
origin `U`.
-/
theorem theorem_7 :
    (∀ (sites : CodonProfile) (c : Codon),
      AdmissibleEditing sites c →
      ∀ i : Fin 3,
        rBit (recodeCodon sites c i) = rBit (c i) ∧
        mBit (recodeCodon sites c i) = (mBit (c i) || sites i) ∧
        sBit (recodeCodon sites c i) = Bool.xor (sBit (c i)) (sites i)) ∧
    (∀ (l : List CodonProfile) (c : Codon) (i : Fin 3),
      rBit (recodeSeq l c i) = rBit (c i)) ∧
    (∀ (l : List CodonProfile) (c : Codon) (i : Fin 3),
      mBit (c i) = true → mBit (recodeSeq l c i) = true) ∧
    (∀ (l : List CodonProfile) (c : Codon) (i : Fin 3),
      sBit (recodeSeq l c i) ≠ sBit (c i) ↔ recodeSeq l c i ≠ c i) ∧
    (∀ c : Codon, AbsorbingCodon (recodeCodon (fun _ => true) c)) ∧
    (∀ (l : List CodonProfile) (c : Codon),
      (∀ i : Fin 3, c i = G ∨ c i = U) → recodeSeq l c = c) ∧
    (∀ c : Codon,
      mProfileAt G c = (fun _ => false) ↔ AbsorbingCodon c) ∧
    (∀ c : Codon,
      mProfileAt U c = (fun _ => false) ↔ AbsorbingCodon c) :=
  ⟨editing_trichotomy,
    recodeSeq_preserves_R,
    recodeSeq_M_monotone,
    recodeSeq_S_tracks_edits,
    full_recode_is_absorbing,
    recodeSeq_fixed_of_keto,
    mProfileAt_G_zero_iff_absorbing,
    mProfileAt_U_zero_iff_absorbing⟩

/-! ## Corollary 8 -/

/--
**Corollary 8 (canonical readout transformation equations and edit recovery).**
Relative to any canonical origin, an admissible edit with mask `E` leaves the `R`
profile unchanged and adds `E` to the `M` and `S` profiles, so `E` is
recovered from either. At origin `G` or `U` the `M` profile changes by a
bitwise meet with the complement of `E`; at origin `A` or `C`, by a bitwise
join with `E`.
-/
theorem corollary_8 :
    (∀ (origin : Base) (sites : CodonProfile) (c : Codon),
      AdmissibleEditing sites c →
        rProfileAt origin (recodeCodon sites c) = rProfileAt origin c ∧
        (mProfileAt origin (recodeCodon sites c) =
          fun i => Bool.xor (mProfileAt origin c i) (sites i)) ∧
        (sProfileAt origin (recodeCodon sites c) =
          fun i => Bool.xor (sProfileAt origin c i) (sites i))) ∧
    (∀ (origin : Base) (sites : CodonProfile) (c : Codon),
      AdmissibleEditing sites c →
        (fun i =>
          Bool.xor (mProfileAt origin c i)
            (mProfileAt origin (recodeCodon sites c) i)) = sites ∧
        (fun i =>
          Bool.xor (sProfileAt origin c i)
            (sProfileAt origin (recodeCodon sites c) i)) = sites) ∧
    (∀ origin : Base, origin = G ∨ origin = U →
      ∀ (sites : CodonProfile) (c : Codon) (i : Fin 3),
        mBitAt origin (recodeCodon sites c i) =
          (mBitAt origin (c i) && !sites i)) ∧
    (∀ origin : Base, origin = A ∨ origin = C →
      ∀ (sites : CodonProfile) (c : Codon) (i : Fin 3),
        mBitAt origin (recodeCodon sites c i) =
          (mBitAt origin (c i) || sites i)) :=
  ⟨transformation_laws_at,
    edit_mask_recovered_at,
    editing_M_meet_at_admissible,
    editing_M_join_at_excluded⟩

/-! ## Corollary 9 -/

/--
**Corollary 9 (narrowing canonical readout origins to the G/U pair).**
The zero class of the `M` bit relative to an origin is `{G, U}` exactly
when the origin is `G` or `U`, and those two origins are wobble partners.
-/
theorem corollary_9 :
    (∀ origin : Base,
      (∀ b : Base, mBitAt origin b = false ↔ b = G ∨ b = U) ↔
        origin = G ∨ origin = U) ∧
    (tauW G = U ∧ tauW U = G) :=
  ⟨origin_narrowing, narrowed_origins_form_wobble_pair⟩

/-! ## Proposition 10 -/

/--
**Proposition 10 (canonical readout intertwines complement and completed wobble).**
On canonical bases and codons, recoding after complementation equals the
completed wobble matching after recoding. This identity is not a theorem
about the physical pairing geometry of inosine.
-/
theorem proposition_10 :
    recodeBase ∘ tauC = tauW ∘ recodeBase ∧
    fullyRecodeCodon ∘ tauCCodon = tauWCodon ∘ fullyRecodeCodon :=
  ⟨recodeBase_comp_tauC, fullyRecodeCodon_comp_tauCCodon⟩

/-! ## Physical editing and canonical readout -/

open PhysicalEditing in
/--
The physical/readout bridge used to interpret Theorem 7 and Corollaries
8–9. Physical edits commute with the declared canonical readout for any
sequence of masks. Physical M recovers an admissible edit mask. The physical
fixed alphabet contains inosine, and its reference-trait parity differs
from the canonical four-base parity. The S label changed by readout is
identified explicitly, without identifying the underlying molecules.
-/
theorem editing_readout_bridge :
    (∀ x : EditedBase,
      mrnaReadout (physicalEdit x) = recodeBase (mrnaReadout x)) ∧
    (∀ (sites : List CodonProfile) (c : PhysicalCodon),
      readoutCodon (editSeq sites c) = recodeSeq sites (readoutCodon c)) ∧
    (∀ (sites : CodonProfile) (c : Codon), AdmissibleEditing sites c →
      (fun i => Bool.xor (mBit (c i))
        (physicalM (editCodon sites (embedCodon c) i))) = sites) ∧
    (∀ x : EditedBase, physicalEdit x = x ↔
      x = EditedBase.inosine ∨ x = EditedBase.canonical G ∨
        x = EditedBase.canonical U) ∧
    (∀ x : EditedBase, physicalParity x = true ↔ x = EditedBase.inosine) ∧
    (∀ x : EditedBase,
      rBit (mrnaReadout x) = physicalR x ∧
      mBit (mrnaReadout x) = physicalM x ∧
      (sBit (mrnaReadout x) ≠ referencePairStrong x ↔ x = EditedBase.inosine)) :=
  ⟨readout_edit, readout_editSeq, physical_M_recovers_mask,
    physical_fixed_iff, physical_parity_iff_inosine, readout_trait_boundary⟩

/-! ## Proposition 11 -/

open FanoObstruction in
theorem permutationMatrices_subset_preservingGL :
    permutationMatrices ⊆ preservingGL := by
  set_option maxHeartbeats 10000000 in
  set_option maxRecDepth 100000 in
    decide

open FanoObstruction in
/--
The six matrices that preserve the reachable family are the six coordinate
permutations, as sets and not only by count.
-/
theorem preservingGL_eq_permutationMatrices :
    preservingGL = permutationMatrices :=
  (Finset.eq_of_subset_of_card_le
    permutationMatrices_subset_preservingGL
    (le_of_eq (by rw [preservingGL_card, permutationMatrices_card]))).symm

open FanoObstruction in
/--
**Proposition 11 (the edit-reachability boundary).**
Every reachable set of edit vectors is a subspace; the reachable family is
the eight coordinate subspaces; four of the seven planes are not reached;
of the 168 invertible maps exactly six preserve the family; those six are
the coordinate permutations, and they are the stabilizer of the all-ones
point inside the order-24 stabilizer of the projective frame.
-/
theorem proposition_11 :
    (∀ c : Codon, isSubspace (reachable c)) ∧
    reached = coordinateSubspaces ∧
    reached.card = 8 ∧
    (subsOfDim 2).card = 7 ∧
    (subsOfDim 2 \ reachedLines).card = 4 ∧
    glMatrices.card = 168 ∧
    preservingGL.card = 6 ∧
    preservingGL = permutationMatrices ∧
    frameStabilizer.card = 24 ∧
    preservingGL = framePointStabilizer :=
  ⟨reachable_isSubspace,
    reached_eq_coordinateSubspaces,
    reached_card,
    lines_card,
    lines_missed,
    glMatrices_card,
    preservingGL_card,
    preservingGL_eq_permutationMatrices,
    frameStabilizer_card,
    preservingGL_eq_framePointStabilizer⟩

end Flagship

end FDBLean
