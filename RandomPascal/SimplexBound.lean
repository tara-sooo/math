import RandomPascal.Geometry

/-!
# Whole-cone lower certificates for signed absolute-value sums

A linear support for each positive absolute-value term and the triangle
inequality for negative terms give a lower bound on a whole finitely
generated cone. No ray enumeration or native evaluation is used.
The next concrete certificate checker must prove that its integer
coefficient data represent the polarized gap, and its subdivision tree
covers the nonnegative orthant.
-/

open scoped BigOperators
noncomputable section
namespace RandomPascal

section
variable {V I J K : Type*} [AddCommGroup V] [Module ℝ V]
  [Fintype I] [Fintype J] [Fintype K]

/-- The supporting linear form is a pointwise lower bound for the
positive absolute-value terms. -/
theorem abs_support_le (L : V →ₗ[ℝ] ℝ) (P : I → V →ₗ[ℝ] ℝ)
    (a s : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : ∀ i, |s i| ≤ 1)
    (x : V) :
    (L + ∑ i, (a i * s i) • P i) x ≤
      L x + ∑ i, a i * |P i x| := by
  classical
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul]
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro i _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (ha i)
  calc
    s i * P i x ≤ |s i * P i x| := le_abs_self _
    _ = |s i| * |P i x| := abs_mul _ _
    _ ≤ 1 * |P i x| := mul_le_mul_of_nonneg_right (hs i) (abs_nonneg _)
    _ = |P i x| := one_mul _

/-- A nonpositive combination of absolute values has a lower bound
on the entire cone from its values on the generators. -/
theorem negative_abs_cone_bound
    (Q : V →ₗ[ℝ] ℝ) (M : J → V →ₗ[ℝ] ℝ) (b : J → ℝ)
    (hb : ∀ j, 0 ≤ b j) (v : K → V) (w : K → ℝ)
    (hw : ∀ k, 0 ≤ w k)
    (hv : ∀ k, 0 ≤ Q (v k) - ∑ j, b j * |M j (v k)|) :
    0 ≤ Q (∑ k, w k • v k) -
      ∑ j, b j * |M j (∑ k, w k • v k)| := by
  classical
  have hM (j : J) :
      |M j (∑ k, w k • v k)| ≤ ∑ k, w k * |M j (v k)| := by
    simp only [map_sum, map_smul, smul_eq_mul]
    calc
      |∑ k, w k * M j (v k)| ≤ ∑ k, |w k * M j (v k)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k, w k * |M j (v k)| := by
        apply Finset.sum_congr rfl
        intro k _
        rw [abs_mul, abs_of_nonneg (hw k)]
  have hB :
      (∑ j, b j * |M j (∑ k, w k • v k)|) ≤
        ∑ k, w k * ∑ j, b j * |M j (v k)| := by
    calc
      _ ≤ ∑ j, b j * ∑ k, w k * |M j (v k)| :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hM j) (hb j)
      _ = _ := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro j _
        ring
  have hsum : 0 ≤ ∑ k, w k * (Q (v k) - ∑ j, b j * |M j (v k)|) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (hv k)
  simp only [mul_sub, Finset.sum_sub_distrib] at hsum
  simp only [map_sum, map_smul, smul_eq_mul]
  linarith

/-- A certificate consisting of supporting signs and one inequality
per generator proves a signed absolute-value sum on the entire cone.
The coefficients of the supports may be rational numbers in [-1,1].
There is no requirement that the negative absolute-value forms have
fixed signs anywhere in the cone. -/
theorem signed_abs_cone_bound
    (L : V →ₗ[ℝ] ℝ) (P : I → V →ₗ[ℝ] ℝ)
    (M : J → V →ₗ[ℝ] ℝ) (a : I → ℝ) (b : J → ℝ)
    (s : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hs : ∀ i, |s i| ≤ 1) (v : K → V) (w : K → ℝ)
    (hw : ∀ k, 0 ≤ w k)
    (hv : ∀ k, 0 ≤ (L + ∑ i, (a i * s i) • P i) (v k) -
        ∑ j, b j * |M j (v k)|) :
    0 ≤ L (∑ k, w k • v k) +
      (∑ i, a i * |P i (∑ k, w k • v k)|) -
      ∑ j, b j * |M j (∑ k, w k • v k)| := by
  have H := negative_abs_cone_bound (L + ∑ i, (a i * s i) • P i)
    M b hb v w hw hv
  have hP := abs_support_le L P a s ha hs (∑ k, w k • v k)
  linarith

end
end RandomPascal
