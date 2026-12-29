# FDBLean claim status: current index and historical record

**Current status (28 December 2026):** the active theorem and premise map is
[PAPER_TALK_ALIGNMENT.md](PAPER_TALK_ALIGNMENT.md). The generated inventory is
[PROOF_INVENTORY.json](PROOF_INVENTORY.json), reproduced by
`python3 scripts/proof_inventory.py`.

Current named declarations: Flagship import closure **305**; full FDBLean
**422**; FDBRibosome **82**; KTBridge **19**. The canonical readout alphabet
and its physical editing extension are distinct. The new ordered-execution
and optional production-budget results are described in the active map.

## Historical record: forced-alphabet branch, 26 November 2026

The inventory and status statements below describe that dated snapshot.
They are retained for provenance, including its original theorem numbering.
The earlier unqualified editing descriptions have been superseded by the
explicit physical/readout interpretation in the current source.

## Purpose

This document records the epistemic status of the principal claims in
FDBLean. It distinguishes:

- machine-checked theorems;
- explicit definitions and conventions;
- empirical biological inputs;
- formal consequences conditional on those inputs;
- open mathematical and biological questions.

## Repository summary

- Lean toolchain: Lean 4.31.0
- Named theorem and lemma declarations: **353** (293 on `main`, 28 in the earlier `forced-alphabet` extension, and 32 in `TransformationLaws.lean`)
- Theorem-bearing modules: **24** (including `ForcedAlphabet.lean` and `TransformationLaws.lean`)
- `sorry`: **0**
- `native_decide`: **0**
- Capstone theorem object: `FDBLean.mainTheoremChain`
- Negative-result module: `FDBLean.FanoObstruction`
- Current branch: `forced-alphabet` (extends the historical `main` snapshot)
- Verification: the prior branch built cleanly, and `TransformationLaws.lean` compiled locally with six clean `#print axioms` reports; a fresh full build of the published commit should be recorded separately

## Machine-checked formal results

### Forced alphabet (August 6 branch extension)

- The independently encoded `rBit` and `sBit` tables provide a bijection
  between the four named RNA bases and two Boolean coordinates.
- The third independently encoded profile satisfies `M = R XOR S`.
- Every fixed-point-free involution of this particular four-element
  alphabet is one of `tauC`, `tauT`, or `tauW`; there is no fourth.
- The three named operations therefore exhibit Klein composition.
- **Scope:** the result classifies pairings given the four-state alphabet
  and stated involution properties. It does *not* derive the existence
  of four biochemical nucleotides, their chemical identity, or the
  observed genetic code from mathematics alone.

### Nucleotide geometry

- The RNA nucleotide alphabet has four elements.
- The three involutions form a Klein four-group action.
- The action is free and transitive.
- The nucleotide alphabet is a Klein torsor.
- The three relative profiles satisfy the XOR law.
- Any two profiles determine the nucleotide.

### Codon geometry

- RNA codon space has 64 elements.
- Codon profile space has 8 elements.
- The three profile partitions are pairwise transverse.
- The resulting structure is a 3-net of order 8.
- The homogeneous union has 22 codons.
- The generic complement has 42 codons.
- The pairwise homogeneous intersections are the origin codon.

### Recoding dynamics

- Directed recoding is:
  - A → G
  - C → U
  - G → G
  - U → U
- Recoding is idempotent.
- Under admissible editing at every origin:
  - `R' = R` (invariant).
  - `M' = M XOR E` and `S' = S XOR E` (polarity-free form).
  - The edit mask is recovered exactly from either pre/post `M` or `S` profile difference.
- At origin `G` or `U`, `M' = M AND NOT E` (meet / monotone descent to zero).
- At origin `A` or `C`, `M' = M OR E` (join / monotone ascent to one).
- The meet/join formulas apply to every edit mask; XOR recovery requires admissible editing.
- The older unqualified `M' = M OR E` theorem remains valid in its original A-anchored coordinates.
- The absorbing alphabet is exactly `{G,U}`.
- The absorbing codons are exactly `{G,U}^3`.
- The zero-M origin narrows exactly to `G` or `U`.
- Watson-Crick complementation transports to wobble pairing after recoding.

### Fano edit-reachability obstruction

- The ambient three-bit profile space has 7 projective points and 7 projective lines.
- Directed editing reaches exactly the 8 coordinate subspaces of `F₂³`.
- Exactly 3 of the 7 projective points are edit reachable.
- Exactly 3 of the 7 projective lines are edit reachable.
- Four projective lines are missed.
- `GL(3,F₂)` has order 168.
- Exactly 6 invertible linear maps preserve the edit-reachable subspace family.
- The remaining 162 collineations do not preserve biological edit reachability.
- Therefore the recoding dynamics does not generate the full Fano-plane incidence structure.
- The obstruction is the preferred coordinate basis selected by codon position.
- An explicit diagonal projective line is a subspace of `F₂³` but is
  not reachable by the directed-editing coordinate-subspace dynamics.
- The four-point selected-frame stabilizer has **24** matrices; its
  point stabilizer fixing `111` is exactly the **6** edit-preserving matrices.
- The formal finite-set stabilizer chain has sizes **6 ⊆ 24 ⊆ 168**,
  with cardinality ratios **4** and **7**. No full Fano-generation
  theorem follows from these results.

### RNA/DNA transport

- The map `U ↔ T` defines a bijection between RNA and DNA alphabets.
- The transport preserves all three involutions.
- RNA and DNA codon spaces are equivalent.
- The tagged RNA/DNA nucleotide space has 8 states.
- The tagged construction is only a direct product with polymer identity.
- No relation to 84 or 168 is claimed.

### Pair classification and error geometry

- The six unordered distinct DNA-base pairs partition into:
  - two complement pairs;
  - two wobble-class pairs;
  - two transition pairs.
- Complement and wobble classes reverse ring class.
- Transition class preserves ring class.
- Every mismatch lies in exactly one ring-behavior stratum.

### Genetic code and charge

- The standard RNA genetic code is encoded explicitly.
- There are 61 amino-acid codons and 3 stop codons.
- The amino-acid charge convention is encoded exactly.
- Under A→G editing:
  - position 1 gives `Δq ≤ 0`;
  - position 2 gives `Δq ≥ 0`;
  - position 3 gives `Δq = 0`.

## Declared inputs and conventions

The following are not derived from the Klein geometry:

- the four biologically named RNA bases and their chemical identities;
- the independent ring-class, hydrogen-bond-class, and pairing-face
  assignments underlying the three Boolean profiles;

- the biological interpretation of the three involutions;
- the standard genetic code;
- the amino-acid charge convention;
- histidine charge `+1/2`;
- the biological admissibility of selected editing sites;
- polymerase rejection, repair, or tolerance behavior.

Lean verifies consequences of these declarations once encoded.

## Empirical hypotheses represented but not proved

- specific polymerase mismatch behavior;
- mismatch-repair preferences;
- biochemical tolerance of transition-class mismatches;
- organism-specific editing frequencies;
- selective enrichment of particular codon classes;
- functional or therapeutic utility of derived candidates.

## Open formal questions

- generalization beyond the four-base nucleotide alphabet;
- generalization to nonstandard genetic codes;
- formal treatment of context-dependent editing efficiency;
- integration with protein structure and function;
- formalization of multi-codon and transcript-level constraints;
- stronger abstraction of admissible transport and provenance;
- extension from finite enumeration to scalable biological search.

## Trust and proof status

- No theorem in the main development uses `sorry`.
- No theorem uses `native_decide`.
- Ordinary `decide` is used only for kernel-reducible finite propositions.
- The main theorem chain is assembled in `FDBLean/MainTheoremChain.lean`.
- `#print axioms` results are recorded in `FDBLean/AxiomAudit.lean`.

## What FDBLean does not establish

FDBLean does not by itself establish:

- that the formal structures are uniquely biologically privileged;
- that the framework generalizes to all of biology;
- that the empirical hypotheses are true;
- that the framework improves drug discovery;
- that the framework predicts new therapeutic compounds;
- that the formal model is sufficient for autonomous biological science.

Those are separate scientific questions.


## 1. Foundational nucleotide alphabet

### `Base.lean`
- Four RNA nucleotide states
- Finite cardinality
- Decidable equality and enumeration

### `Involutions.lean`
- Watson–Crick complementation
- Transition substitution
- Wobble pairing
- Fixed-point freedom
- Involutivity
- Pairwise commutation
- Closure under composition

## 2. Klein torsor structure

### `KleinAction.lean`
- Explicit Klein four-group
- Associativity and commutativity
- Self-inverse elements
- Group action on RNA bases
- Freeness
- Transitivity
- Unique transporter
- Nucleotide alphabet as a Klein torsor
- Biochemical composition law

## 3. Binary profile geometry

### `Profiles.lean`
- `R`, `S`, and `M` profiles
- XOR law
- Transformation behavior under the three involutions
- Any two profiles determine the nucleotide
- Relative profiles for arbitrary origin
- Origin-independent XOR law

## 4. Codon space

### `Codon.lean`
- 64-element RNA codon space
- 8-element profile space
- Coordinatewise profiles
- Pointwise XOR law
- Any two codon profiles determine the codon
- Coordinatewise biochemical actions

## 5. Three-net structure

### `ThreeNet.lean`
- Reconstruction from profile pairs
- Unique `R/S` intersections
- Unique `R/M` intersections
- Unique `S/M` intersections
- Pairwise transversality
- Codon 3-net of order 8

## 6. Homogeneous and generic codons

### `HomogeneousSplit.lean`
- Three 8-element homogeneous classes
- Singleton pairwise intersections
- Singleton triple intersection
- 22-element homogeneous union
- 42-element generic complement
- Exhaustive and disjoint `22 + 42 = 64` split

## 7. Directed RNA recoding

### `Recoding.lean`
- Directed substitutions `A → G` and `C → U`
- Editable source predicate
- Idempotence
- Absorbing outputs `G` and `U`
- Codon-level edit masks
- Admissible editing

### `EditingTrichotomy.lean`
- `R′ = R`
- `M′ = M ∨ E`
- `S′ = S ⊕ E`
- Monotonicity of `M`
- Exact recovery of the edit mask from `S`

## 8. Absorbing alphabet and origin narrowing

### `OriginNarrowing.lean`
- Absorbing bases exactly `{G,U}`
- Absorbing codons exactly `{G,U}³`
- Full recoding produces an absorbing codon
- Zero-`M` fiber for origins `G` and `U`
- Admissible origins narrow exactly to `G` or `U`
- Surviving origins form a wobble pair

## 9. Complement-to-wobble transport

### `ComplementToWobble.lean`
- Base-level transport:
  `recodeBase ∘ τc = τw ∘ recodeBase`
- Codon-level transport
- Full recoding maps complementary pairs to wobble pairs
- Fully recoded codons lie in the absorbing set

## 10. DNA alphabet and RNA/DNA transport

### `DNAAlphabet.lean`
- Four-state DNA alphabet
- DNA complement, transition, and third involution
- Involutivity
- Commutation
- Klein closure

### `RNADNATransport.lean`
- Canonical `U ↔ T` equivalence
- RNA/DNA bijection
- Preservation of all three involutions
- RNA/DNA codon equivalence
- Preservation of complete finite geometry

### `TaggedNucleotide.lean`
- RNA/DNA polymer tag
- Eight-state tagged nucleotide space
- Lifted involutions
- Polymer-tag exchange
- Commutation with nucleotide operations
- Explicit quarantine from unrelated `84` or `168` structures

## 11. Pair classification

### `PairClassification.lean`
- Six unordered distinct DNA-base pairs
- Two complement pairs
- Two wobble-class pairs
- Two transition pairs
- Pairwise-disjoint exhaustive partition
- Classification symmetry and uniqueness
- Ring-class preservation or reversal

## 12. Error-control interface

### `ErrorControl.lean`
- Formal mismatch predicate
- Ring-preserving mismatches
- Ring-reversing mismatches
- Transition class exactly ring preserving
- Complement and wobble classes exactly ring reversing
- Exhaustive and disjoint mismatch stratification
- Abstract empirical rejection, repair, and tolerance policy
- Conditional consequences under explicit empirical hypotheses

## 13. Amino-acid and genetic-code layer

### `AminoAcid.lean`
- Twenty standard amino acids
- One-letter and three-letter identifiers
- Injectivity of identifiers

### `StandardCode.lean`
- Full 64-codon standard RNA code
- Explicit stop signal
- Three stop codons
- Sixty-one amino-acid codons
- Exhaustive and exclusive translation classification

## 14. Charge convention

### `Charge.lean`
- Rational amino-acid charge convention
- Histidine assigned `+1/2`
- Positive, negative, and neutral residue classes
- Charge-change function
- Reversal and additive-composition laws
- Optional charge for translation products

## 15. Positional charge theorem

### `PositionalChargeLaw.lean`
- Single-position `A → G` edit
- Integer half-charge representation
- Exact bridge to rational charge
- First-position law: `Δq ≤ 0`
- Second-position law: `Δq ≥ 0`
- Third-position law: `Δq = 0`
- Complete positional charge theorem

## 16. Fano edit-reachability obstruction

### `FanoObstruction.lean`
- Concrete kernel-reducible model of `F₂³`
- Seven projective points and seven projective lines
- Exact characterization of the 8 coordinate subspaces reached by editing
- Three reachable projective points
- Three reachable projective lines
- Four missed projective lines
- Verification that `GL(3,F₂)` has order 168
- Six collineations preserving the edit-reachable family
- 162 collineations failing to preserve biological reachability
- Formal rejection of a full Fano-plane correspondence generated by recoding
- Concrete non-coordinate diagonal projective line missed by editing
- Selected four-point frame stabilizer of cardinality 24
- Point stabilizer fixing 111 of cardinality 6, equal to `preservingGL`
- Exact 6–24–168 finite-set stabilizer chain

## 17. Capstone theorem object

### `MainTheoremChain.lean`
- One typed object collecting the principal theorem chain
- Includes the Fano edit-reachability obstruction
- Preserves the distinction among:
  - formal geometry
  - recoding dynamics
  - transported structure
  - empirical interfaces
  - genetic-code consequences

## 18. Trust audit

### `AxiomAudit.lean`
- `#print axioms` results
- No `sorry`
- No `native_decide`
- Explicit record of accepted logical dependencies

# The 293 Theorems of FDBLean

The theorems below are ordered by formal dependency rather than
alphabetically. Line numbers refer to the source file at the time this
document was generated.

---

## 1. Foundational RNA Alphabet

### `Base.lean` — 2 theorems

1. `card_base` — L25
2. `exhaustive` — L29

---

## 2. RNA Involutions

### `Involutions.lean` — 9 theorems

3. `tauC_involutive` — L49
4. `tauT_involutive` — L54
5. `tauW_involutive` — L59
6. `tauC_fixed_point_free` — L64
7. `tauT_fixed_point_free` — L69
8. `tauW_fixed_point_free` — L74
9. `tauC_tauT_commute` — L79
10. `tauC_comp_tauT_eq_tauW` — L84
11. `tauT_comp_tauC_eq_tauW` — L89

---

## 3. Klein Four-Group and Torsor Structure

### `KleinAction.lean` — 23 theorems

12. `Klein.card` — L69
13. `Klein.e_mul` — L75
14. `Klein.mul_e` — L83
15. `Klein.mul_assoc` — L91
16. `Klein.mul_comm` — L99
17. `Klein.self_inverse` — L107
18. `Klein.mul_left_cancel` — L116
19. `Klein.c_ne_t` — L126
20. `Klein.c_ne_w` — L128
21. `Klein.t_ne_w` — L130
22. `Klein.c_mul_t` — L135
23. `kleinAct_identity` — L153
24. `kleinAct_mul` — L161
25. `kleinAct_c` — L171
26. `kleinAct_t` — L178
27. `kleinAct_w` — L185
28. `kleinAct_free` — L192
29. `kleinAct_exists` — L207
30. `kleinAct_transporter_unique` — L226
31. `kleinAct_unique` — L249
32. `kleinAct_transitive` — L263
33. `nucleotide_alphabet_is_klein_torsor` — L272
34. `biochemical_composition_from_action` — L281

---

## 4. Binary Nucleotide Profiles

### `Profiles.lean` — 19 theorems

35. `profile_xor_law` — L70
36. `profile_total_xor_zero` — L78
37. `rBit_tauT` — L90
38. `sBit_tauT` — L98
39. `mBit_tauT` — L106
40. `rBit_tauC` — L114
41. `sBit_tauC` — L122
42. `mBit_tauC` — L130
43. `rBit_tauW` — L138
44. `sBit_tauW` — L146
45. `mBit_tauW` — L154
46. `rs_profile_injective` — L166
47. `rm_profile_injective` — L175
48. `sm_profile_injective` — L184
49. `rBitAt_origin` — L218
50. `sBitAt_origin` — L226
51. `mBitAt_origin` — L234
52. `relative_profile_xor_law` — L242
53. `relative_rs_profile_injective` — L252

---

## 5. Codon Space and Coordinatewise Actions

### `Codon.lean` — 12 theorems

54. `card_codon` — L27
55. `card_codonProfile` — L34
56. `rProfileAt_originCodon` — L80
57. `sProfileAt_originCodon` — L90
58. `mProfileAt_originCodon` — L100
59. `codon_profile_xor_law` — L114
60. `mProfileAt_eq_xor` — L129
61. `rs_codon_profile_injective` — L148
62. `tauCCodon_involutive` — L191
63. `tauTCodon_involutive` — L200
64. `tauWCodon_involutive` — L209
65. `tauCCodon_comp_tauTCodon` — L219

---

## 6. Codon Reconstruction and Three-Net Structure

### `ThreeNet.lean` — 17 theorems

66. `rBitAt_baseFromRSAt` — L37
67. `sBitAt_baseFromRSAt` — L46
68. `baseFromRSAt_profiles` — L56
69. `rProfileAt_codonFromRSAt` — L80
70. `sProfileAt_codonFromRSAt` — L90
71. `rs_fibers_unique_intersection` — L100
72. `relative_rm_profile_injective` — L131
73. `relative_sm_profile_injective` — L143
74. `rm_codon_profile_injective` — L155
75. `sm_codon_profile_injective` — L171
76. `rProfileAt_codonFromRMAt` — L195
77. `mProfileAt_codonFromRMAt` — L204
78. `rm_fibers_unique_intersection` — L234
79. `sProfileAt_codonFromSMAt` — L265
80. `mProfileAt_codonFromSMAt` — L274
81. `sm_fibers_unique_intersection` — L303
82. `codon_profiles_pairwise_transverse` — L324

---

## 7. The 22/42 Codon Decomposition

### `HomogeneousSplit.lean` — 18 theorems

83. `originCodon_mem_homogeneousR` — L71
84. `originCodon_mem_homogeneousS` — L79
85. `originCodon_mem_homogeneousM` — L87
86. `homogeneousR_card` — L102
87. `homogeneousS_card` — L110
88. `homogeneousM_card` — L118
89. `homogeneousR_inter_homogeneousS` — L130
90. `homogeneousR_inter_homogeneousM` — L139
91. `homogeneousS_inter_homogeneousM` — L148
92. `homogeneous_triple_intersection` — L157
93. `homogeneous_pairwise_intersection_card` — L168
94. `homogeneousUnion_card` — L189
95. `homogeneous_twenty_two_decomposition` — L198
96. `genericCodons_card` — L205
97. `codon_twenty_two_forty_two_split` — L213
98. `homogeneous_generic_disjoint` — L222
99. `homogeneous_union_generic` — L232
100. `mem_genericCodons_iff` — L241

---

## 8. Directed RNA Recoding

### `Recoding.lean` — 18 theorems

101. `recodeBase_A` — L53
102. `recodeBase_C` — L58
103. `recodeBase_G` — L63
104. `recodeBase_U` — L68
105. `recodeBase_idempotent` — L75
106. `recodeBase_ne_A` — L83
107. `recodeBase_ne_C` — L91
108. `recodeBase_ne_iff` — L100
109. `recodeBase_eq_self_iff` — L107
110. `recodeBase_eq_G_or_U` — L115
111. `recodeCodon_at_selected` — L143
112. `recodeCodon_at_unselected` — L154
113. `admissible_recode_selected_eq_G_or_U` — L178
114. `admissible_recode_selected_A_eq_G` — L192
115. `admissible_recode_selected_C_eq_U` — L205
116. `admissible_recode_selected_ne` — L219
117. `recodeCodon_idempotent` — L235
118. `recodeCodon_zero` — L251

---

## 9. Editing Trichotomy

### `EditingTrichotomy.lean` — 12 theorems

119. `rBit_recodeBase` — L29
120. `sBit_recodeBase_ne_iff` — L38
121. `mBit_recodeBase_source_true` — L48
122. `mBit_recodeBase_monotone` — L59
123. `mBit_recodeBase_true` — L68
124. `editing_preserves_R` — L80
125. `editing_M_exact` — L97
126. `editing_M_monotone` — L117
127. `editing_S_exact` — L132
128. `editing_S_changes_iff` — L153
129. `editing_mask_recovered_by_S` — L175
130. `editing_trichotomy` — L193

---

## 10. Absorbing Alphabet and Origin Narrowing

### `OriginNarrowing.lean` — 16 theorems

131. `absorbingBase_iff` — L33
132. `absorbingBase_G` — L41
133. `absorbingBase_U` — L48
134. `not_absorbingBase_A` — L55
135. `not_absorbingBase_C` — L62
136. `absorbingCodon_iff` — L77
137. `full_recode_is_absorbing` — L91
138. `absorbingCodon_iff_full_recode_fixed` — L102
139. `mBitAt_G_zero_iff` — L125
140. `mBitAt_U_zero_iff` — L133
141. `mProfileAt_G_zero_iff_absorbing` — L142
142. `mProfileAt_U_zero_iff_absorbing` — L164
143. `origin_narrowing` — L186
144. `tauW_G_eq_U` — L201
145. `tauW_U_eq_G` — L208
146. `narrowed_origins_form_wobble_pair` — L216

---

## 11. Complement-to-Wobble Transport

### `ComplementToWobble.lean` — 9 theorems

147. `recodeBase_tauC_eq_tauW_recodeBase` — L29
148. `recodeBase_comp_tauC` — L38
149. `recoded_complement_pair_absorbing` — L48
150. `recoded_complement_is_wobble_partner` — L60
151. `fullyRecodeCodon_apply` — L81
152. `fullyRecodeCodon_tauC` — L92
153. `fullyRecodeCodon_comp_tauCCodon` — L107
154. `fullyRecodeCodon_absorbing` — L116
155. `complement_becomes_wobble` — L125

---

## 12. DNA Alphabet

### `DNAAlphabet.lean` — 7 theorems

156. `DNABase.tauC_involutive` — L64
157. `DNABase.tauT_involutive` — L72
158. `DNABase.tauW_involutive` — L80
159. `DNABase.tauC_tauT_commute` — L88
160. `DNABase.tauC_comp_tauT_eq_tauW` — L97
161. `DNABase.tauT_comp_tauC_eq_tauW` — L106
162. `DNABase.card` — L114

---

## 13. RNA/DNA Transport

### `RNADNATransport.lean` — 21 theorems

163. `dnaToRNA_rnaToDNA` — L46
164. `rnaToDNA_dnaToRNA` — L52
165. `rnaToDNA_injective` — L69
166. `rnaToDNA_surjective` — L76
167. `rnaToDNA_tauC` — L87
168. `rnaToDNA_tauT` — L96
169. `rnaToDNA_tauW` — L105
170. `dnaToRNA_tauC` — L114
171. `dnaToRNA_tauT` — L123
172. `dnaToRNA_tauW` — L132
173. `rnaToDNA_comp_tauC` — L141
174. `rnaToDNA_comp_tauT` — L150
175. `rnaToDNA_comp_tauW` — L159
176. `dnaCodonToRNA_rnaCodonToDNA` — L191
177. `rnaCodonToDNA_dnaCodonToRNA` — L198
178. `card_dnaCodon` — L216
179. `card_rnaCodon_eq_card_dnaCodon` — L223
180. `rnaCodonToDNA_tauC` — L232
181. `rnaCodonToDNA_tauT` — L244
182. `rnaCodonToDNA_tauW` — L256
183. `rna_dna_geometry_preserved` — L268

---

## 14. Tagged RNA/DNA Nucleotide Space

### `TaggedNucleotide.lean` — 19 theorems

184. `PolymerTag.flip_involutive` — L45
185. `PolymerTag.card` — L53
186. `card_taggedNucleotide` — L75
187. `taggedAsRNA_tagRNA` — L113
188. `taggedAsDNA_tagDNA` — L119
189. `tagRNA_injective` — L127
190. `tagDNA_injective` — L135
191. `tagRNA_ne_tagDNA` — L144
192. `taggedTauC_involutive` — L196
193. `taggedTauT_involutive` — L206
194. `taggedTauW_involutive` — L216
195. `taggedPolymerFlip_involutive` — L226
196. `taggedTauC_preserves_tag` — L237
197. `taggedTauT_preserves_tag` — L242
198. `taggedTauW_preserves_tag` — L247
199. `taggedPolymerFlip_commutes_tauC` — L255
200. `taggedPolymerFlip_commutes_tauT` — L265
201. `taggedPolymerFlip_commutes_tauW` — L275
202. `tagged_nucleotide_is_eight_state_product` — L286

---

## 15. DNA Pair Classification

### `PairClassification.lean` — 21 theorems

203. `classifyPair_eq_none_iff` — L70
204. `classifyPair_eq_complement_iff` — L80
205. `classifyPair_eq_wobble_iff` — L91
206. `classifyPair_eq_transition_iff` — L102
207. `classifyPair_symmetric` — L112
208. `distinct_pair_classified` — L122
209. `distinct_pair_class_unique` — L133
210. `complementPairSet_card` — L194
211. `wobblePairSet_card` — L201
212. `transitionPairSet_card` — L208
213. `pair_sets_pairwise_disjoint` — L215
214. `allDistinctPairSet_card` — L224
215. `allDistinctPairSet_complete` — L232
216. `mismatch_classification` — L243
217. `dnaRBit_tauC` — L276
218. `dnaRBit_tauW` — L285
219. `dnaRBit_tauT` — L294
220. `complement_pair_inverts_ring_class` — L303
221. `wobble_pair_inverts_ring_class` — L318
222. `transition_pair_preserves_ring_class` — L333
223. `pair_classification_with_ring_behavior` — L348

---

## 16. Error-Control Geometry and Empirical Interface

### `ErrorControl.lean` — 14 theorems

224. `transition_pair_is_mismatch` — L82
225. `complement_pair_is_mismatch` — L99
226. `wobble_pair_is_mismatch` — L116
227. `transition_pair_ring_preserving` — L133
228. `complement_pair_ring_reversing` — L147
229. `wobble_pair_ring_reversing` — L160
230. `ring_preserving_iff_transition` — L174
231. `ring_reversing_iff_complement_or_wobble` — L186
232. `mismatch_ring_modes_disjoint` — L199
233. `mismatch_ring_modes_exhaustive` — L211
234. `complement_controlled_of_ring_reversing` — L294
235. `wobble_controlled_of_ring_reversing` — L309
236. `transition_tolerated_of_ring_preserving` — L324
237. `formal_error_control_stratification` — L340

---

## 17. Amino-Acid Alphabet

### `AminoAcid.lean` — 3 theorems

238. `AminoAcid.card` — L47
239. `AminoAcid.abbreviation_injective` — L106
240. `AminoAcid.oneLetter_injective` — L115

---

## 18. Standard Genetic Code

### `StandardCode.lean` — 5 theorems

241. `standardCode_eq_stop_iff` — L135
242. `standard_stop_codon_count` — L146
243. `standard_amino_acid_codon_count` — L155
244. `standardCode_exhaustive` — L165
245. `aminoAcid_ne_stop` — L179

---

## 19. Amino-Acid Charge Convention

### `Charge.lean` — 14 theorems

246. `charge_Arg` — L53
247. `charge_Lys` — L58
248. `charge_His` — L63
249. `charge_Asp` — L68
250. `charge_Glu` — L73
251. `aminoAcidCharge_range` — L81
252. `aminoAcidCharge_pos_iff` — L93
253. `aminoAcidCharge_neg_iff` — L103
254. `aminoAcidCharge_eq_zero_iff` — L113
255. `chargeChange_self` — L138
256. `chargeChange_reverse` — L146
257. `chargeChange_add` — L156
258. `translationProductCharge_aminoAcid` — L175
259. `translationProductCharge_stop` — L183

---

## 20. Positional Charge Law

### `PositionalChargeLaw.lean` — 12 theorems

260. `editAAt_same` — L50
261. `editAAt_other` — L56
262. `editAAt_idempotent` — L66
263. `aminoAcidCharge_eq_chargeUnits_half` — L116
264. `chargeChange_eq_chargeUnitChange_half` — L134
265. `first_position_charge_units_nonpositive` — L154
266. `second_position_charge_units_nonnegative` — L170
267. `third_position_charge_units_zero` — L186
268. `first_position_charge_nonpositive` — L205
269. `second_position_charge_nonnegative` — L232
270. `third_position_charge_zero` — L260
271. `positional_charge_law` — L287

---

## 21. Fano Edit-Reachability Obstruction

### `FanoObstruction.lean` — 21 theorems

272. `Vec.get_zero` — L68
273. `Vec.get_one` — L74
274. `Vec.get_two` — L80
275. `points_card` — L137
276. `lines_card` — L142
277. `editableBool_eq_true_iff` — L164
278. `coordinateSubspace_isSubspace` — L184
279. `reachable_isSubspace` — L207
280. `editableSupport_codonForSupport` — L225
281. `reached_eq_coordinateSubspaces` — L259
282. `reached_card` — L280
283. `reachedPoints_card` — L300
284. `reachedLines_card` — L308
285. `coordinateSubspace_isCoordinate` — L346
286. `reached_all_coordinate` — L354
287. `lines_missed` — L366
288. `glMatrices_card` — L454
289. `permutationMatrices_card` — L483
290. `preservingGL_card` — L500
291. `unrealized_collineations` — L510
292. `fano_obstruction_summary` — L517

---

## 22. Capstone Theorem Chain

### `MainTheoremChain.lean` — 1 theorem

293. `mainTheoremChain` — L204

---

## Forced-alphabet branch extension index (294–321)

The original numbered index above lists the **293** theorems from the
August 1 `main` snapshot. The following **28** theorem declarations
are additional on the August 6 `forced-alphabet` branch. Original
`FanoObstruction.lean` line numbers in that historical index are no
longer current because the source file was extended.

294. `rs_profile_surjective` — `ForcedAlphabet.lean`
295. `rs_profile_bijective` — `ForcedAlphabet.lean`
296. `chemical_profile_rank_two` — `ForcedAlphabet.lean`
297. `tauC_preserves_exactly_S` — `ForcedAlphabet.lean`
298. `tauT_preserves_exactly_R` — `ForcedAlphabet.lean`
299. `tauW_preserves_exactly_M` — `ForcedAlphabet.lean`
300. `named_relations_are_fixed_point_free_involutions` — `ForcedAlphabet.lean`
301. `fixed_point_free_involution_classification` — `ForcedAlphabet.lean`
302. `no_fourth_fixed_point_free_involution` — `ForcedAlphabet.lean`
303. `canonical_alphabet_forces_klein_structure` — `ForcedAlphabet.lean`
304. `diagonal_points_sum_zero` — `FanoObstruction.lean`
305. `frameDiagonal_isSubspace` — `FanoObstruction.lean`
306. `frameDiagonal_card` — `FanoObstruction.lean`
307. `frameDiagonal_isLine` — `FanoObstruction.lean`
308. `frameDiagonal_not_coordinate` — `FanoObstruction.lean`
309. `frameDiagonal_not_reached` — `FanoObstruction.lean`
310. `frameDiagonal_not_reachedLine` — `FanoObstruction.lean`
311. `frameDiagonal_mem_missedLines` — `FanoObstruction.lean`
312. `selectedFrame_card` — `FanoObstruction.lean`
313. `framePoint_eq_sum_basis` — `FanoObstruction.lean`
314. `frameStabilizer_card` — `FanoObstruction.lean`
315. `frameStabilizer_subset_glMatrices` — `FanoObstruction.lean`
316. `framePointStabilizer_card` — `FanoObstruction.lean`
317. `preservingGL_subset_framePointStabilizer` — `FanoObstruction.lean`
318. `framePointStabilizer_subset_preservingGL` — `FanoObstruction.lean`
319. `preservingGL_eq_framePointStabilizer` — `FanoObstruction.lean`
320. `frame_stabilizer_chain` — `FanoObstruction.lean`
321. `frame_stabilizer_cardinality_indices` — `FanoObstruction.lean`

## Corrected transformation-law extension (322–353)

The following 32 additional declarations formalize origin-relative editing
and exact mask recovery, including the distinct G/U and A/C polarities.
Their existence in source and earlier successful local compilation are
recorded separately from a full rebuild of the published Git revision.

322. `mBit_source_false` — `TransformationLaws.lean`
323. `rBitAt_recodeBase` — `TransformationLaws.lean`
324. `sBitAt_recodeBase_source` — `TransformationLaws.lean`
325. `mBitAt_recodeBase_source` — `TransformationLaws.lean`
326. `mBitAt_G_recodeBase` — `TransformationLaws.lean`
327. `mBitAt_U_recodeBase` — `TransformationLaws.lean`
328. `mBitAt_A_recodeBase` — `TransformationLaws.lean`
329. `mBitAt_C_recodeBase` — `TransformationLaws.lean`
330. `mBitAt_G_source_true` — `TransformationLaws.lean`
331. `mBitAt_U_source_true` — `TransformationLaws.lean`
332. `editing_preserves_R_at` — `TransformationLaws.lean`
333. `editing_S_xor_at` — `TransformationLaws.lean`
334. `editing_M_xor` — `TransformationLaws.lean`
335. `editing_M_xor_at` — `TransformationLaws.lean`
336. `editing_M_meet_at_G` — `TransformationLaws.lean`
337. `editing_M_meet_at_U` — `TransformationLaws.lean`
338. `editing_M_meet_at_admissible` — `TransformationLaws.lean`
339. `edit_support_subset_M_support_at_G` — `TransformationLaws.lean`
340. `edit_support_subset_M_support_at_U` — `TransformationLaws.lean`
341. `editing_M_join_at_A` — `TransformationLaws.lean`
342. `editing_M_join_at_C` — `TransformationLaws.lean`
343. `editing_M_join_at_excluded` — `TransformationLaws.lean`
344. `M_meet_form_fails_at_A` — `TransformationLaws.lean`
345. `M_join_form_fails_at_G` — `TransformationLaws.lean`
346. `editing_mask_recovered_by_M` — `TransformationLaws.lean`
347. `editing_mask_recovered_by_M_at` — `TransformationLaws.lean`
348. `editing_mask_recovered_by_S_at` — `TransformationLaws.lean`
349. `transformation_laws_at` — `TransformationLaws.lean`
350. `edit_mask_recovered_at` — `TransformationLaws.lean`
351. `mProfileAt_meet_at_admissible` — `TransformationLaws.lean`
352. `full_recode_mProfileAt_G_zero` — `TransformationLaws.lean`
353. `full_recode_mProfileAt_U_zero` — `TransformationLaws.lean`

### Status of mathematical necessity

These proofs classify consequences of *declared structures*. In
particular, the `ForcedAlphabet` classification assumes a fixed
four-state base type and fixed-point-free involution properties.
It does not prove that chemical evolution had no alternative base
alphabet or that the genetic code is mathematically inevitable.

---

## Summary

| Formal layer | Theorems |
|---|---:|
| Foundational alphabet and involutions | 11 |
| Forced four-base involution classification | 10 |
| Klein torsor | 23 |
| Profiles and codon geometry | 48 |
| 22/42 decomposition | 18 |
| Recoding, trichotomy, narrowing, and transformation laws | 78 |
| Complement transport, RNA/DNA transport, and tagging | 56 |
| Pair classification and error control | 35 |
| Amino acids, code, and charge | 34 |
| Fano edit-reachability obstruction and frame stabilizers | 39 |
| Capstone | 1 |
| **Total** | **353** |
