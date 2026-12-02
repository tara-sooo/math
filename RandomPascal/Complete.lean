import RandomPascal.Conditional
import RandomPascal.PlaneCoverage
import RandomPascal.FastChecker

/-! Reduction to concrete Boolean acceptance. No native decision or
additional axioms are used. A kernel-checked acceptance proof must
discharge the remaining Boolean hypotheses. -/

open Filter Topology
noncomputable section
namespace RandomPascal

theorem local_of_acceptance (c : Certificate)
    (hd : 0 < c.den) (hi : lowP c < highP c)
    (hc : checkAllFast c (raysCertified (planes c)) = true)
    (p : ℝ) (hl : lowP c ≤ p) (hu : p ≤ highP c) :
    LocalCertificate c p := by
  apply localCertificate_of_covered c (raysCertified (planes c)) hd hi
  · rw [← checkAllFast_eq]
    exact hc
  · exact extremeCovered_certified c
  · exact hl
  · exact hu

theorem cert1_local (hc : checkAllFast cert1 (raysCertified (planes cert1)) = true)
    (p : ℝ) (hl : 1/5 ≤ p) (hu : p ≤ 203/1000) :
    LocalCertificate cert1 p := by
  apply local_of_acceptance cert1 (by decide) (by norm_num [lowP,highP,cert1])
    hc p
  · change (200 : ℝ)/1000 ≤ p
    linarith
  · exact hu

theorem cert1_extended_local (hc : checkAllFast cert1Extended (raysCertified (planes cert1Extended)) = true)
    (p : ℝ) (hl : 19964/100000 ≤ p)
    (hu : p ≤ 203/1000) : LocalCertificate cert1Extended p := by
  apply local_of_acceptance cert1Extended (by decide)
    (by norm_num [lowP,highP,cert1Extended,cert1]) hc p
  · exact hl
  · change p ≤ (20300 : ℝ)/100000
    linarith

theorem cert2_local (hc : checkAllFast cert2 (raysCertified (planes cert2)) = true)
    (p : ℝ) (hl : 203/1000 ≤ p) (hu : p ≤ 206/1000) :
    LocalCertificate cert2 p := by
  exact local_of_acceptance cert2 (by decide) (by norm_num [lowP,highP,cert2])
    hc p hl hu

theorem cert3_local (hc : checkAllFast cert3 (raysCertified (planes cert3)) = true)
    (p : ℝ) (hl : 206/1000 ≤ p) (hu : p ≤ 1) :
    LocalCertificate cert3 p := by
  apply local_of_acceptance cert3 (by decide) (by norm_num [lowP,highP,cert3])
    hc p
  · change (103 : ℝ)/500 ≤ p
    linarith
  · change p ≤ (500 : ℝ)/500
    linarith

/-- Concrete threshold reduced to three Boolean equalities. -/
theorem mean_diverges_ge_one_fifth_of_acceptance
    (h1 : checkAllFast cert1 (raysCertified (planes cert1)) = true)
    (h2 : checkAllFast cert2 (raysCertified (planes cert2)) = true)
    (h3 : checkAllFast cert3 (raysCertified (planes cert3)) = true)
    (p : ℝ) (hp : 1/5 ≤ p) (hp' : p ≤ 1) :
    Tendsto (RandPascal.meanN p) atTop atTop :=
  mean_diverges_one_fifth (cert1_local h1) (cert2_local h2) (cert3_local h3) p hp hp'

theorem mean_diverges_ge_19964_of_acceptance
    (h1 : checkAllFast cert1Extended (raysCertified (planes cert1Extended)) = true)
    (h2 : checkAllFast cert2 (raysCertified (planes cert2)) = true)
    (h3 : checkAllFast cert3 (raysCertified (planes cert3)) = true)
    (p : ℝ) (hp : 19964/100000 ≤ p) (hp' : p ≤ 1) :
    Tendsto (RandPascal.meanN p) atTop atTop :=
  mean_diverges_extended (cert1_extended_local h1) (cert2_local h2) (cert3_local h3) p hp hp'

end RandomPascal
