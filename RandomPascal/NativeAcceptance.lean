import RandomPascal.RayEnumerationCore
import RandomPascal.FastCheckerCore

/-!
# Concrete finite acceptance using Lean's native decision procedure

This file deliberately uses decide +native, not decide +kernel.
The generated proof trusts the native evaluator; audit its dependencies
before describing any theorem as kernel-only. The native computation is
performed by Lean itself, not inferred from an external PASS log.
-/

namespace RandomPascal

def acceptanceBundle : Bool :=
  let rs3 := raysCertified (planes cert1)
  let rs2 := raysCertified (planes cert3)
  (planes cert1 == planes cert2) &&
  (planes cert1 == planes cert1Extended) &&
  (rs3.size == 2981448) && (rs2.size == 70871) &&
  checkAllFast cert1 rs3 &&
  checkAllFast cert1Extended rs3 &&
  checkAllFast cert2 rs3 &&
  checkAllFast cert3 rs2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem acceptanceBundle_true : acceptanceBundle = true := by
  decide +native

theorem native_acceptance :
    checkAllFast cert1 (raysCertified (planes cert1)) = true ∧
    checkAllFast cert1Extended (raysCertified (planes cert1Extended)) = true ∧
    checkAllFast cert2 (raysCertified (planes cert2)) = true ∧
    checkAllFast cert3 (raysCertified (planes cert3)) = true := by
  have h := acceptanceBundle_true
  unfold acceptanceBundle at h
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  have hp2 : planes cert1 = planes cert2 := by tauto
  have hpe : planes cert1 = planes cert1Extended := by tauto
  have h1 : checkAllFast cert1 (raysCertified (planes cert1)) = true := by tauto
  have he : checkAllFast cert1Extended (raysCertified (planes cert1)) = true := by tauto
  have h2 : checkAllFast cert2 (raysCertified (planes cert1)) = true := by tauto
  have h3 : checkAllFast cert3 (raysCertified (planes cert3)) = true := by tauto
  exact ⟨h1,by rw [← hpe]; exact he,by rw [← hp2]; exact h2,h3⟩

end RandomPascal
