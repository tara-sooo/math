import LeftToSolve.PrimeGapZetaLocal
import LeftToSolve.PrimeGapMeanSquare

/-!
# Mean square of actual zeta-zero sums in the right half of the strip.

The local Jensen bound controls the two unit-height intervals making up
each absolute-difference shell. This specializes the generic damped
mean-square inequality to actual zeros, without assuming their separation.
Coefficients may include analytic multiplicities.
-/

noncomputable section

open Finset Complex
open scoped BigOperators Interval
open PrimeGapMeanSquare RiemannZeta.GuthMaynard

namespace PrimeGapZetaMeanSquare

def RightZerosWithin (T : ℝ) (s : Finset ℂ) : Prop :=
  ∀ z ∈ s, riemannZeta z = 0 ∧ 1/2 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im| ≤ T

/-- The two unit bins covering a shell of absolute ordinate differences. -/
theorem shell_subset_bins (s : Finset ℂ) (i : ℂ) (k : ℕ) :
    (s.filter fun j => ordinateShell (i.im - j.im) = k) ⊆
      (s.filter fun j => |j.im - (i.im - (k : ℝ) - 1/2)| ≤ 1/2) ∪
      (s.filter fun j => |j.im - (i.im + (k : ℝ) + 1/2)| ≤ 1/2) := by
  classical
  intro j hj
  obtain ⟨hjs, hk⟩ := Finset.mem_filter.mp hj
  have hd : (k : ℝ) ≤ |i.im - j.im| ∧ |i.im - j.im| < (k : ℝ) + 1 :=
    (Nat.floor_eq_iff (abs_nonneg (i.im - j.im))).mp hk
  apply Finset.mem_union.mpr
  by_cases hsign : 0 ≤ i.im - j.im
  · left
    apply Finset.mem_filter.mpr
    rw [abs_of_nonneg hsign] at hd
    exact ⟨hjs, abs_le.mpr ⟨by linarith [hd.2], by linarith [hd.1]⟩⟩
  · right
    have hsign' : i.im - j.im ≤ 0 := le_of_lt (lt_of_not_ge hsign)
    rw [abs_of_nonpos hsign'] at hd
    apply Finset.mem_filter.mpr
    exact ⟨hjs, abs_le.mpr ⟨by linarith [hd.1], by linarith [hd.2]⟩⟩

theorem right_zero_shell_card (T : ℝ) (hT : 0 ≤ T)
    (s : Finset ℂ) (hs : RightZerosWithin T s) (i : ℂ) (k : ℕ) :
    ((s.filter fun j => ordinateShell (i.im - j.im) = k).card : ℝ) ≤
      2 * rightBinBound T := by
  classical
  let a := s.filter fun j => |j.im - (i.im - (k : ℝ) - 1/2)| ≤ 1/2
  let b := s.filter fun j => |j.im - (i.im + (k : ℝ) + 1/2)| ≤ 1/2
  have ha : (a.card : ℝ) ≤ rightBinBound T := by
    apply right_bin_card_uniform T (i.im - (k : ℝ) - 1/2) hT a
    intro j hj
    have hh := Finset.mem_filter.mp (show j ∈ s.filter
      (fun j => |j.im - (i.im - (k : ℝ) - 1/2)| ≤ 1/2) from hj)
    obtain ⟨hz, hr1, hr2, ht⟩ := hs j hh.1
    exact ⟨hz, hr1, hr2, ht, hh.2⟩
  have hb : (b.card : ℝ) ≤ rightBinBound T := by
    apply right_bin_card_uniform T (i.im + (k : ℝ) + 1/2) hT b
    intro j hj
    have hh := Finset.mem_filter.mp (show j ∈ s.filter
      (fun j => |j.im - (i.im + (k : ℝ) + 1/2)| ≤ 1/2) from hj)
    obtain ⟨hz, hr1, hr2, ht⟩ := hs j hh.1
    exact ⟨hz, hr1, hr2, ht, hh.2⟩
  have hsub : (s.filter fun j => ordinateShell (i.im - j.im) = k) ⊆ a ∪ b :=
    shell_subset_bins s i k
  have hc : (s.filter fun j => ordinateShell (i.im - j.im) = k).card ≤ a.card + b.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le a b)
  have hc' : ((s.filter fun j => ordinateShell (i.im - j.im) = k).card : ℝ) ≤
      (a.card : ℝ) + (b.card : ℝ) := by exact_mod_cast hc
  linarith only [hc', ha, hb]

theorem right_zero_shell_height (T : ℕ) (s : Finset ℂ)
    (hs : RightZerosWithin T s) (i : ℂ) (hi : i ∈ s) (j : ℂ) (hj : j ∈ s) :
    ordinateShell (i.im - j.im) ≤ 2 * T := by
  have h : |i.im - j.im| ≤ (2 : ℝ) * T := by
    calc
      |i.im - j.im| ≤ |i.im| + |j.im| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le i.im (-j.im)
      _ ≤ (T : ℝ) + T := add_le_add (hs i hi).2.2.2 (hs j hj).2.2.2
      _ = _ := by ring
  have h' : |i.im - j.im| ≤ ((2 * T : ℕ) : ℝ) := by
    push_cast
    exact h
  exact Nat.floor_le_of_le h'

theorem dampedPhase_zeta (z : ℂ) (t : ℝ) :
    dampedPhase (z.re - 1) z.im t = Complex.exp ((z - 1) * (t : ℂ)) := by
  unfold dampedPhase
  have hz : (((z.re - 1 : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) = z - 1 := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]
  rw [hz]

/-- Mean-square bound for an arbitrary coefficient-weighted finite subset
of actual Riemann zeta zeros in the right half of the critical strip. -/
theorem right_zero_mean_square (T : ℕ) (s : Finset ℂ)
    (hs : RightZerosWithin T s) (c : ℂ → ℂ) (L : ℝ) (hL : 0 ≤ L) :
    (∫ t in (0 : ℝ)..L, ‖∑ z ∈ s, c z * Complex.exp ((z - 1) * (t : ℂ))‖ ^ 2) ≤
      (2 * rightBinBound T * (L + 4 * Real.log (((2 * T : ℕ) : ℝ) + 1))) *
        ∑ z ∈ s, ‖c z‖ ^ 2 := by
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hM : 0 ≤ 2 * rightBinBound T :=
    mul_nonneg (by norm_num) (rightBinBound_nonneg hT)
  have ha : ∀ z ∈ s, z.re - 1 ≤ 0 :=
    fun z hz => sub_nonpos.mpr (hs z hz).2.2.1
  have h := dampedMeanSquare_le_logShellCounts s c (fun z => z.re - 1) Complex.im
    L (2 * rightBinBound T) (2*T) hL hM ha
    (right_zero_shell_height T s hs)
    (fun i _ k _ => right_zero_shell_card T hT s hs i k)
  simpa only [dampedSum, dampedPhase_zeta] using h

/-- Explicit specialization to the coefficients occurring in normalized
zeta-zero sums: multiplicity times the value of X^(rho-1). -/
theorem right_zero_mean_square_power (T : ℕ) (s : Finset ℂ)
    (hs : RightZerosWithin T s) (X L : ℝ) (hL : 0 ≤ L) :
    (∫ t in (0 : ℝ)..L,
      ‖∑ z ∈ s, (((analyticOrderNatAt riemannZeta z : ℕ) : ℂ) *
        (X : ℂ) ^ (z - 1)) * Complex.exp ((z - 1) * (t : ℂ))‖ ^ 2) ≤
      (2 * rightBinBound T * (L + 4 * Real.log (((2 * T : ℕ) : ℝ) + 1))) *
        ∑ z ∈ s, ‖((analyticOrderNatAt riemannZeta z : ℕ) : ℂ) *
          (X : ℂ) ^ (z - 1)‖ ^ 2 :=
  right_zero_mean_square T s hs
    (fun z => ((analyticOrderNatAt riemannZeta z : ℕ) : ℂ) * (X : ℂ) ^ (z - 1)) L hL

#print axioms PrimeGapZetaMeanSquare.right_zero_shell_card
#print axioms PrimeGapZetaMeanSquare.right_zero_mean_square
#print axioms PrimeGapZetaMeanSquare.right_zero_mean_square_power

end PrimeGapZetaMeanSquare
