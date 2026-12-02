import RandomPascal.Conditional
import RandomPascal.PlaneCoverage
import RandomPascal.FastChecker
import RandomPascal.NativeAcceptance

/-! Candidate final theorems. Their geometric component is intended to
use ordinary Lean proof terms. Concrete finite acceptance uses the
native decision procedure, with the corresponding audited trust boundary. -/

open Filter Topology
noncomputable section
namespace RandomPascal

theorem local_of_native (c : Certificate)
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

theorem cert1_local (p : ℝ) (hl : 1/5 ≤ p) (hu : p ≤ 203/1000) :
    LocalCertificate cert1 p := by
  apply local_of_native cert1 (by decide) (by norm_num [lowP,highP,cert1])
    native_acceptance.1 p
  · change (200 : ℝ)/1000 ≤ p
    linarith
  · exact hu

theorem cert1_extended_local (p : ℝ) (hl : 19964/100000 ≤ p)
    (hu : p ≤ 203/1000) : LocalCertificate cert1Extended p := by
  apply local_of_native cert1Extended (by decide)
    (by norm_num [lowP,highP,cert1Extended,cert1]) native_acceptance.2.1 p
  · exact hl
  · change p ≤ (20300 : ℝ)/100000
    linarith

theorem cert2_local (p : ℝ) (hl : 203/1000 ≤ p) (hu : p ≤ 206/1000) :
    LocalCertificate cert2 p := by
  exact local_of_native cert2 (by decide) (by norm_num [lowP,highP,cert2])
    native_acceptance.2.2.1 p hl hu

theorem cert3_local (p : ℝ) (hl : 206/1000 ≤ p) (hu : p ≤ 1) :
    LocalCertificate cert3 p := by
  apply local_of_native cert3 (by decide) (by norm_num [lowP,highP,cert3])
    native_acceptance.2.2.2 p
  · change (103 : ℝ)/500 ≤ p
    linarith
  · change p ≤ (500 : ℝ)/500
    linarith

/-- No local-certificate hypotheses remain. Native finite acceptance is
explicitly part of the proof's trust boundary. -/
theorem mean_diverges_ge_one_fifth (p : ℝ) (hp : 1/5 ≤ p) (hp' : p ≤ 1) :
    Tendsto (RandPascal.meanN p) atTop atTop :=
  mean_diverges_one_fifth cert1_local cert2_local cert3_local p hp hp'

theorem mean_diverges_ge_19964 (p : ℝ) (hp : 19964/100000 ≤ p) (hp' : p ≤ 1) :
    Tendsto (RandPascal.meanN p) atTop atTop :=
  mean_diverges_extended cert1_extended_local cert2_local cert3_local p hp hp'

end RandomPascal
