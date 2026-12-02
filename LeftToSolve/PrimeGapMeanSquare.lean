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


/-! ## Exponential sums with real parts

For a zero rho = beta + i gamma and x = X exp(t), the normalized
factor x^(rho-1) is X^(rho-1) * exp((beta-1+i gamma)t).
The damping factor beta-1 is nonpositive. The estimate below keeps
this real part instead of treating the coefficients as constant in t.
Repeated ordinates and repeated zeros are allowed.
-/

def dampedPhase (u d t : ℝ) : ℂ :=
  Complex.exp (((u : ℂ) + (d : ℂ) * Complex.I) * (t : ℂ))

theorem continuous_dampedPhase (u d : ℝ) :
    Continuous (dampedPhase u d) := by
  unfold dampedPhase
  fun_prop

theorem norm_dampedPhase (u d t : ℝ) :
    ‖dampedPhase u d t‖ = Real.exp (u * t) := by
  rw [dampedPhase, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

theorem dampedPhase_mul (u v d e t : ℝ) :
    dampedPhase u d t * dampedPhase v e t =
      dampedPhase (u + v) (d + e) t := by
  simp only [dampedPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem conj_dampedPhase (u d t : ℝ) :
    conj (dampedPhase u d t) = dampedPhase u (-d) t := by
  simp only [dampedPhase, ← Complex.exp_conj, map_mul, map_add,
    Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  congr 1
  ring

def dampedKernel (L u d : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..L, dampedPhase u d t

theorem dampedKernel_norm_le_length (L u d : ℝ)
    (hL : 0 ≤ L) (hu : u ≤ 0) :
    ‖dampedKernel L u d‖ ≤ L := by
  unfold dampedKernel
  calc
    _ ≤ 1 * |L - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      have ht0 : 0 ≤ t := by
        have hh : t ∈ Set.Ioc (0 : ℝ) L := by
          simpa [Set.uIoc_of_le hL] using ht
        exact hh.1.le
      rw [norm_dampedPhase, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg hu ht0)
    _ = L := by simp [abs_of_nonneg hL]

/-- Uniform off-diagonal estimate, also for negative real parts. -/
theorem dampedKernel_norm_le (L u d : ℝ)
    (hL : 0 ≤ L) (hu : u ≤ 0) (hd : d ≠ 0) :
    ‖dampedKernel L u d‖ ≤ 2 / |d| := by
  let z : ℂ := (u : ℂ) + (d : ℂ) * Complex.I
  have hzIm : z.im = d := by simp [z, Complex.mul_im]
  have hz : z ≠ 0 := by
    intro he
    apply hd
    rw [← hzIm, he, Complex.zero_im]
  have hzNorm : |d| ≤ ‖z‖ := by
    rw [← hzIm]
    exact Complex.abs_im_le_norm z
  have hLnorm : ‖dampedPhase u d L‖ ≤ 1 := by
    rw [norm_dampedPhase, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg hu hL)
  have h0norm : ‖dampedPhase u d 0‖ = 1 := by simp [norm_dampedPhase]
  change ‖∫ t in (0 : ℝ)..L, Complex.exp (z * (t : ℂ))‖ ≤ _
  rw [integral_exp_mul_complex hz, norm_div]
  calc
    _ ≤ (‖dampedPhase u d L‖ + ‖dampedPhase u d 0‖) / ‖z‖ :=
      div_le_div_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
    _ ≤ 2 / ‖z‖ := by
      apply div_le_div_of_nonneg_right _ (norm_nonneg _)
      linarith
    _ ≤ 2 / |d| :=
      div_le_div_of_nonneg_left (by norm_num) (abs_pos.mpr hd) hzNorm

def dampedSum (s : Finset ι) (c : ι → ℂ) (α γ : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ i ∈ s, c i * dampedPhase (α i) (γ i) t

theorem dampedSum_mul_conj (s : Finset ι) (c : ι → ℂ)
    (α γ : ι → ℝ) (t : ℝ) :
    dampedSum s c α γ t * conj (dampedSum s c α γ t) =
      ∑ i ∈ s, ∑ j ∈ s,
        (c i * conj (c j)) *
          dampedPhase (α i + α j) (γ i - γ j) t := by
  simp only [dampedSum, map_sum, map_mul, conj_dampedPhase, sum_mul, mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [sub_eq_add_neg, ← dampedPhase_mul]
  ring

theorem dampedMeanSquare_eq (s : Finset ι) (c : ι → ℂ)
    (α γ : ι → ℝ) (L : ℝ) :
    ((∫ t in (0 : ℝ)..L, ‖dampedSum s c α γ t‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s,
        (c i * conj (c j)) * dampedKernel L (α i + α j) (γ i - γ j) := by
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [Complex.ofReal_pow, ← Complex.mul_conj', dampedSum_mul_conj]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro i hi
    rw [intervalIntegral.integral_finsetSum]
    · apply sum_congr rfl
      intro j hj
      exact intervalIntegral.integral_const_mul _ _
    · intro j hj
      exact (continuous_const.mul (continuous_dampedPhase _ _)).intervalIntegrable _ _
  · intro i hi
    apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ (fun j hj => continuous_const.mul (continuous_dampedPhase _ _))

/-- The same row-sum estimate, now for coefficients with negative real
exponents. This applies to normalized zeta zero terms with alpha = beta - 1. -/
theorem dampedMeanSquare_le_of_rowBound
    (s : Finset ι) (c : ι → ℂ) (α γ : ι → ℝ) (L R : ℝ)
    (hL : 0 ≤ L) (W : ι → ι → ℝ)
    (hW : ∀ i ∈ s, ∀ j ∈ s,
      ‖dampedKernel L (α i + α j) (γ i - γ j)‖ ≤ W i j)
    (hsym : ∀ i ∈ s, ∀ j ∈ s, W i j = W j i)
    (hrow : ∀ i ∈ s, (∑ j ∈ s, W i j) ≤ R) :
    (∫ t in (0 : ℝ)..L, ‖dampedSum s c α γ t‖ ^ 2) ≤ R * ∑ i ∈ s, ‖c i‖ ^ 2 := by
  have hpos : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ W i j :=
    fun i hi j hj => (norm_nonneg _).trans (hW i hi j hj)
  have hnorm : (∫ t in (0 : ℝ)..L, ‖dampedSum s c α γ t‖ ^ 2) =
      ‖((∫ t in (0 : ℝ)..L, ‖dampedSum s c α γ t‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact intervalIntegral.integral_nonneg hL (fun t _ => sq_nonneg _)
  have hfirst : (∫ t in (0 : ℝ)..L, ‖dampedSum s c α γ t‖ ^ 2) ≤
      ∑ i ∈ s, ∑ j ∈ s, W i j * (‖c i‖ * ‖c j‖) := by
    rw [hnorm, dampedMeanSquare_eq]
    calc
      _ ≤ ∑ i ∈ s, ‖∑ j ∈ s, (c i * conj (c j)) *
          dampedKernel L (α i + α j) (γ i - γ j)‖ :=
        norm_sum_le _ _
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro j hj
        rw [norm_mul, norm_mul, Complex.norm_conj, mul_comm (W i j)]
        exact mul_le_mul_of_nonneg_left (hW i hi j hj)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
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

/-- A symmetric weight that is valid uniformly in all nonpositive real parts. -/
def ordinateWeight (L d : ℝ) : ℝ :=
  if d = 0 then L else min L (2 / |d|)

theorem ordinateWeight_neg (L d : ℝ) :
    ordinateWeight L (-d) = ordinateWeight L d := by
  simp [ordinateWeight, abs_neg]

theorem dampedKernel_le_ordinateWeight (L u d : ℝ)
    (hL : 0 ≤ L) (hu : u ≤ 0) :
    ‖dampedKernel L u d‖ ≤ ordinateWeight L d := by
  by_cases hd : d = 0
  · simp only [ordinateWeight, hd, if_true]
    exact dampedKernel_norm_le_length L u 0 hL hu
  · simp only [ordinateWeight, hd, if_false]
    exact le_min (dampedKernel_norm_le_length L u d hL hu)
      (dampedKernel_norm_le L u d hL hu hd)

/-- Specialization to the zero ordinate weight: only local zero counts
and the squared coefficient sum remain to be bounded. -/
theorem dampedMeanSquare_le_ordinateRows
    (s : Finset ι) (c : ι → ℂ) (α γ : ι → ℝ) (L R : ℝ)
    (hL : 0 ≤ L) (hα : ∀ i ∈ s, α i ≤ 0)
    (hrow : ∀ i ∈ s, (∑ j ∈ s, ordinateWeight L (γ i - γ j)) ≤ R) :
    (∫ t in (0 : ℝ)..L, ‖dampedSum s c α γ t‖ ^ 2) ≤ R * ∑ i ∈ s, ‖c i‖ ^ 2 := by
  apply dampedMeanSquare_le_of_rowBound s c α γ L R hL
    (fun i j => ordinateWeight L (γ i - γ j)) _ _ hrow
  · intro i hi j hj
    exact dampedKernel_le_ordinateWeight _ _ _ hL (add_nonpos (hα i hi) (hα j hj))
  · intro i hi j hj
    rw [← ordinateWeight_neg L (γ i - γ j)]
    congr 1
    ring

#print axioms PrimeGapMeanSquare.dampedKernel_norm_le
#print axioms PrimeGapMeanSquare.dampedMeanSquare_eq
#print axioms PrimeGapMeanSquare.dampedMeanSquare_le_ordinateRows


/-- Integer shells for differences of zero ordinates. -/
def ordinateShell (d : ℝ) : ℕ := ⌊|d|⌋₊

def shellWeight (L : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then L else 2 / (k : ℝ)

theorem shellWeight_nonneg (L : ℝ) (hL : 0 ≤ L) (k : ℕ) :
    0 ≤ shellWeight L k := by
  unfold shellWeight
  split <;> positivity

theorem ordinateWeight_le_shellWeight (L d : ℝ) :
    ordinateWeight L d ≤ shellWeight L (ordinateShell d) := by
  by_cases hk : ordinateShell d = 0
  · rw [shellWeight, hk, if_pos rfl]
    unfold ordinateWeight
    split
    · exact le_rfl
    · exact min_le_left _ _
  · have hd : d ≠ 0 := by
      intro hd
      apply hk
      simp [ordinateShell, hd]
    have hfloor : (ordinateShell d : ℝ) ≤ |d| :=
      Nat.floor_le (abs_nonneg d)
    have hpos : 0 < (ordinateShell d : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hk
    rw [ordinateWeight, if_neg hd, shellWeight, if_neg hk]
    exact (min_le_right _ _).trans
      (div_le_div_of_nonneg_left (by norm_num) hpos hfloor)

/-- A uniform bound M on the count in each unit-distance shell gives a
row bound by M times the finite harmonic weight. K is a common bound on
the integer shells; no separation of individual zeros is assumed. -/
theorem ordinateRows_le_of_shellCounts
    (s : Finset ι) (γ : ι → ℝ) (L M : ℝ) (K : ℕ)
    (hL : 0 ≤ L)
    (hheight : ∀ i ∈ s, ∀ j ∈ s, ordinateShell (γ i - γ j) ≤ K)
    (hcount : ∀ i ∈ s, ∀ k ∈ range (K + 1),
      ((s.filter fun j => ordinateShell (γ i - γ j) = k).card : ℝ) ≤ M)
    (i : ι) (hi : i ∈ s) :
    (∑ j ∈ s, ordinateWeight L (γ i - γ j)) ≤
      M * ∑ k ∈ range (K + 1), shellWeight L k := by
  let g : ι → ℕ := fun j => ordinateShell (γ i - γ j)
  have hm : ∀ j ∈ s, g j ∈ range (K + 1) := by
    intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (hheight i hi j hj))
  calc
    _ ≤ ∑ j ∈ s, shellWeight L (g j) :=
      sum_le_sum (fun j _ => ordinateWeight_le_shellWeight L (γ i - γ j))
    _ = ∑ k ∈ range (K + 1), ∑ j ∈ s with g j = k, shellWeight L k :=
      (sum_fiberwise_of_maps_to' hm (shellWeight L)).symm
    _ = ∑ k ∈ range (K + 1),
        ((s.filter fun j => g j = k).card : ℝ) * shellWeight L k := by
      apply sum_congr rfl
      intro k hk
      simp [nsmul_eq_mul]
    _ ≤ ∑ k ∈ range (K + 1), M * shellWeight L k := by
      apply sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_right (hcount i hi k hk) (shellWeight_nonneg L hL k)
    _ = _ := by rw [mul_sum]

/-- Mean-square estimate in terms of the actual unit-shell zero counts
and squared coefficients. The harmonic sum is kept explicit. -/
theorem dampedMeanSquare_le_shellCounts
    (s : Finset ι) (c : ι → ℂ) (α γ : ι → ℝ) (L M : ℝ) (K : ℕ)
    (hL : 0 ≤ L) (hα : ∀ i ∈ s, α i ≤ 0)
    (hheight : ∀ i ∈ s, ∀ j ∈ s, ordinateShell (γ i - γ j) ≤ K)
    (hcount : ∀ i ∈ s, ∀ k ∈ range (K + 1),
      ((s.filter fun j => ordinateShell (γ i - γ j) = k).card : ℝ) ≤ M) :
    (∫ t in (0 : ℝ)..L, ‖dampedSum s c α γ t‖ ^ 2) ≤
      (M * ∑ k ∈ range (K + 1), shellWeight L k) * ∑ i ∈ s, ‖c i‖ ^ 2 := by
  exact dampedMeanSquare_le_ordinateRows s c α γ L _ hL hα
    (ordinateRows_le_of_shellCounts s γ L M K hL hheight hcount)

#print axioms PrimeGapMeanSquare.ordinateRows_le_of_shellCounts
#print axioms PrimeGapMeanSquare.dampedMeanSquare_le_shellCounts


/-- Logarithmic bound on the finite harmonic weight, without asymptotic
notation or an unspecified constant. -/
theorem shellWeight_sum_le_log (L : ℝ) (K : ℕ) :
    (∑ k ∈ range (K + 1), shellWeight L k) ≤ L + 4 * Real.log (K + 1) := by
  rw [Finset.sum_range_succ']
  have h0 : shellWeight L 0 = L := by simp [shellWeight]
  rw [h0]
  have hterm : ∀ k : ℕ, shellWeight L (k + 1) ≤
      4 * (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) := by
    intro k
    let x : ℝ := (k : ℝ) + 1
    have hx : 1 ≤ x := by
      dsimp [x]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hxpos : 0 < x := by linarith
    have hx1 : 0 < x + 1 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hxpos hx1)
    rw [Real.log_div hxpos.ne' hx1.ne'] at hlog
    have he : x / (x + 1) - 1 = -(1 / (x + 1)) := by field_simp; ring
    rw [he] at hlog
    have hdiv : 2 / x ≤ 4 / (x + 1) := by
      apply (div_le_div_iff₀ hxpos hx1).mpr
      linarith
    have h : 2 / x ≤ 4 * (Real.log (x + 1) - Real.log x) := by
      calc
        2 / x ≤ 4 / (x + 1) := hdiv
        _ = 4 * (1 / (x + 1)) := by ring
        _ ≤ 4 * (Real.log (x + 1) - Real.log x) := by linarith only [hlog]
    simp only [shellWeight, Nat.add_one_ne_zero, if_false, Nat.cast_add, Nat.cast_one]
    have he' : (k : ℝ) + 2 = x + 1 := by dsimp [x]; ring
    rw [he']
    exact h
  have hs : (∑ k ∈ range K, shellWeight L (k + 1)) ≤
      ∑ k ∈ range K, 4 * (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) :=
    sum_le_sum (fun k _ => hterm k)
  rw [← mul_sum] at hs
  have ht : (∑ k ∈ range K, (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1))) =
      Real.log ((K : ℝ) + 1) := by
    let F : ℕ → ℝ := fun n => Real.log ((n : ℝ) + 1)
    calc
      _ = ∑ k ∈ range K, (F (k + 1) - F k) := by
        apply sum_congr rfl
        intro k hk
        have he' : (k : ℝ) + 2 = ((k + 1 : ℕ) : ℝ) + 1 := by
          push_cast
          ring
        simp only [F]
        rw [he']
      _ = F K - F 0 := Finset.sum_range_sub F K
      _ = _ := by simp [F]
  rw [ht] at hs
  linarith

/-- Logarithmic local-density mean-value inequality, in a form suitable for
finite sets of zeta zeros with multiplicity. -/
theorem dampedMeanSquare_le_logShellCounts
    (s : Finset ι) (c : ι → ℂ) (α γ : ι → ℝ) (L M : ℝ) (K : ℕ)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hα : ∀ i ∈ s, α i ≤ 0)
    (hheight : ∀ i ∈ s, ∀ j ∈ s, ordinateShell (γ i - γ j) ≤ K)
    (hcount : ∀ i ∈ s, ∀ k ∈ range (K + 1),
      ((s.filter fun j => ordinateShell (γ i - γ j) = k).card : ℝ) ≤ M) :
    (∫ t in (0 : ℝ)..L, ‖dampedSum s c α γ t‖ ^ 2) ≤
      (M * (L + 4 * Real.log (K + 1))) * ∑ i ∈ s, ‖c i‖ ^ 2 := by
  apply (dampedMeanSquare_le_shellCounts s c α γ L M K hL hα hheight hcount).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (shellWeight_sum_le_log L K) hM)
    (sum_nonneg (fun i _ => sq_nonneg _))

#print axioms PrimeGapMeanSquare.shellWeight_sum_le_log
#print axioms PrimeGapMeanSquare.dampedMeanSquare_le_logShellCounts

end PrimeGapMeanSquare
