import Mathlib

/-!
# Analytic mean-square tools for MO429783

This file proves finite exponential-sum identities and the Schur row-sum
bound for their integrals. These are a component of the classical
zero-density / explicit-formula approach to primes in almost all short
intervals. No zero-density estimate or explicit formula is asserted here.

See e.g. the mean-value method in
https://terrytao.wordpress.com/2015/02/13/254a-notes-6-large-values-of-dirichlet-polynomials-zero-density-estimates-and-primes-in-short-intervals/
-/

noncomputable section
open Finset MeasureTheory
open scoped ComplexConjugate BigOperators Interval

namespace PrimeGapMeanSquare

def phase (d t : ℝ) : ℂ := Complex.exp ((d : ℂ) * Complex.I * (t : ℂ))

theorem continuous_phase (d : ℝ) : Continuous (phase d) := by
  unfold phase
  fun_prop

theorem norm_phase (d t : ℝ) : ‖phase d t‖ = 1 := by
  unfold phase
  rw [show (d : ℂ) * Complex.I * (t : ℂ) = ((d * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem phase_add (d e t : ℝ) :
    phase d t * phase e t = phase (d + e) t := by
  simp only [phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem conj_phase (d t : ℝ) : conj (phase d t) = phase (-d) t := by
  simp only [phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_neg]
  congr 1
  ring

def kernel (a b d : ℝ) : ℂ := ∫ t in a..b, phase d t

theorem kernel_zero (a b : ℝ) : kernel a b 0 = ((b - a : ℝ) : ℂ) := by
  simp [kernel, phase, Algebra.smul_def]

/-- The basic oscillatory estimate for every nonzero difference of ordinates. -/
theorem kernel_norm_le (a b d : ℝ) (hd : d ≠ 0) :
    ‖kernel a b d‖ ≤ 2 / |d| := by
  have hne : (d : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hd) Complex.I_ne_zero
  unfold kernel phase
  rw [integral_exp_mul_complex hne, norm_div, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  apply div_le_div_of_nonneg_right _ (abs_nonneg d)
  calc
    _ ≤ ‖Complex.exp ((d : ℂ) * Complex.I * (b : ℂ))‖ +
        ‖Complex.exp ((d : ℂ) * Complex.I * (a : ℂ))‖ := norm_sub_le _ _
    _ = 2 := by
      change ‖phase d b‖ + ‖phase d a‖ = _
      rw [norm_phase, norm_phase]
      norm_num

theorem kernel_norm_le_length (a b d : ℝ) (hab : a ≤ b) :
    ‖kernel a b d‖ ≤ b - a := by
  unfold kernel
  calc
    _ ≤ 1 * |b - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => (norm_phase d t).le)
    _ = b - a := by rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hab)]

variable {ι : Type*} [DecidableEq ι]

def expSum (s : Finset ι) (c : ι → ℂ) (γ : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ i ∈ s, c i * phase (γ i) t

theorem expSum_mul_conj (s : Finset ι) (c : ι → ℂ) (γ : ι → ℝ) (t : ℝ) :
    expSum s c γ t * conj (expSum s c γ t) =
      ∑ i ∈ s, ∑ j ∈ s, (c i * conj (c j)) * phase (γ i - γ j) t := by
  simp only [expSum, map_sum, map_mul, conj_phase, sum_mul, mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [sub_eq_add_neg, ← phase_add]
  ring

/-- Exact expansion of the continuous second moment, with repetitions of
frequencies allowed (as needed for zeros counted with multiplicity). -/
theorem meanSquare_eq (s : Finset ι) (c : ι → ℂ) (γ : ι → ℝ) (a b : ℝ) :
    ((∫ t in a..b, ‖expSum s c γ t‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, (c i * conj (c j)) * kernel a b (γ i - γ j) := by
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [Complex.ofReal_pow, ← Complex.mul_conj', expSum_mul_conj]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro i hi
    rw [intervalIntegral.integral_finsetSum]
    · apply sum_congr rfl
      intro j hj
      exact intervalIntegral.integral_const_mul _ _
    · intro j hj
      exact (continuous_const.mul (continuous_phase _)).intervalIntegrable _ _
  · intro i hi
    apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ (fun j hj => continuous_const.mul (continuous_phase _))

/-- A weighted row-sum version of the mean-value inequality. The symmetric
matrix W may use min(length, 2/abs(frequency difference)) off the diagonal.
It can also be chosen from a smoother oscillatory kernel. -/
theorem meanSquare_le_of_rowBound
    (s : Finset ι) (c : ι → ℂ) (γ : ι → ℝ) (a b R : ℝ)
    (hab : a ≤ b) (W : ι → ι → ℝ)
    (hW : ∀ i ∈ s, ∀ j ∈ s, ‖kernel a b (γ i - γ j)‖ ≤ W i j)
    (hsym : ∀ i ∈ s, ∀ j ∈ s, W i j = W j i)
    (hrow : ∀ i ∈ s, (∑ j ∈ s, W i j) ≤ R) :
    (∫ t in a..b, ‖expSum s c γ t‖ ^ 2) ≤ R * ∑ i ∈ s, ‖c i‖ ^ 2 := by
  have hpos : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ W i j :=
    fun i hi j hj => (norm_nonneg _).trans (hW i hi j hj)
  have hnorm : (∫ t in a..b, ‖expSum s c γ t‖ ^ 2) =
      ‖((∫ t in a..b, ‖expSum s c γ t‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg _)
  have hfirst : (∫ t in a..b, ‖expSum s c γ t‖ ^ 2) ≤
      ∑ i ∈ s, ∑ j ∈ s, W i j * (‖c i‖ * ‖c j‖) := by
    rw [hnorm, meanSquare_eq]
    calc
      _ ≤ ∑ i ∈ s, ‖∑ j ∈ s, (c i * conj (c j)) * kernel a b (γ i - γ j)‖ :=
        norm_sum_le _ _
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro j hj
        rw [norm_mul, norm_mul, Complex.norm_conj, mul_comm (W i j)]
        exact mul_le_mul_of_nonneg_left (hW i hi j hj) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hterm : ∀ i ∈ s, ∀ j ∈ s,
      2 * (W i j * (‖c i‖ * ‖c j‖)) ≤ W i j * ‖c i‖ ^ 2 + W i j * ‖c j‖ ^ 2 := by
    intro i hi j hj
    have h := mul_le_mul_of_nonneg_left
      (show 2 * (‖c i‖ * ‖c j‖) ≤ ‖c i‖ ^ 2 + ‖c j‖ ^ 2 by
        nlinarith [sq_nonneg (‖c i‖ - ‖c j‖)]) (hpos i hi j hj)
    nlinarith only [h]
  have hsum : 2 * (∑ i ∈ s, ∑ j ∈ s, W i j * (‖c i‖ * ‖c j‖)) ≤
      (∑ i ∈ s, ∑ j ∈ s, W i j * ‖c i‖ ^ 2) +
      (∑ i ∈ s, ∑ j ∈ s, W i j * ‖c j‖ ^ 2) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_le_sum (fun i hi => sum_le_sum (fun j hj => hterm i hi j hj))
  have hdiag : (∑ i ∈ s, ∑ j ∈ s, W i j * ‖c i‖ ^ 2) ≤ R * ∑ i ∈ s, ‖c i‖ ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow i hi) (sq_nonneg _)
  have hswap : (∑ i ∈ s, ∑ j ∈ s, W i j * ‖c j‖ ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, W i j * ‖c i‖ ^ 2 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [hsym j hj i hi]
  rw [hswap] at hsum
  linarith

#print axioms PrimeGapMeanSquare.kernel_norm_le
#print axioms PrimeGapMeanSquare.meanSquare_eq
#print axioms PrimeGapMeanSquare.meanSquare_le_of_rowBound

end PrimeGapMeanSquare
