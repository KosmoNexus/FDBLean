import KTBridge.SignForgetful
import FDBLean.FlagshipAxiomAudit

/-!
# KTBridge.AxiomAudit

Build-time axiom gate for the bridge statements. See
`FDBLean.FlagshipAxiomAudit` for what the gate checks.
-/

#assert_standard_axioms
  KTBridge.proposition_I
  KTBridge.SignedUnit.no_multiplicative_section
  KTBridge.SignedUnit.center_eq_signs
  KTBridge.SignedUnit.sq_eq_one_iff
