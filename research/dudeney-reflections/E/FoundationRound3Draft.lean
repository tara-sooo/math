import Mathlib

/-! Round 3 small algebraic foundations. Uncompiled; not a physical-to-incidence bridge. -/
namespace DudeneyReflections.E.Round3
open scoped BigOperators

/-- On a translated support line the change in weighted support is the
translation dotted with the total weighted outward normal. The rotation
has already been applied to nx, ny. -/
theorem support_translation_sum {ι : Type*} (S : Finset ι)
    (len support nx ny : ι → ℝ) (tx ty : ℝ) :
    (∑ e ∈ S, len e * (support e + tx * nx e + ty * ny e)) =
    (∑ e ∈ S, len e * support e) +
      tx * (∑ e ∈ S, len e * nx e) +
      ty * (∑ e ∈ S, len e * ny e) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    simp only [Finset.sum_insert he]
    rw [ih]
    ring

/-- Nonidentity plane rotation minus identity is injective in coordinates. -/
theorem rotation_sub_id_kernel (c s x y : ℝ)
    (hc : c ≠ 1) (hx : (c-1)*x-s*y = 0)
    (hy : s*x+(c-1)*y = 0) : x = 0 ∧ y = 0 := by
  have hn : 0 < (c-1)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hc)
  have hd : (c-1)^2+s^2 ≠ 0 := by
    have hp : 0 < (c-1)^2+s^2 := by nlinarith [sq_nonneg s]
    exact ne_of_gt hp
  have h1 : ((c-1)^2+s^2)*x = 0 := by
    linear_combination (c-1)*hx+s*hy
  have h2 : ((c-1)^2+s^2)*y = 0 := by
    linear_combination (c-1)*hy-s*hx
  exact ⟨(mul_eq_zero.mp h1).resolve_left hd, (mul_eq_zero.mp h2).resolve_left hd⟩

/-- Any two vectors annihilated by one nonzero covector in the plane
are linearly dependent. Avoids finite-dimensional rank machinery. -/
theorem common_kernel_det_zero (p q x y z w : ℝ)
    (hn : p ≠ 0 ∨ q ≠ 0)
    (hx : p*x+q*y = 0) (hz : p*z+q*w = 0) :
    x*w-y*z = 0 := by
  rcases hn with hp | hq
  · have h : p*(x*w-y*z) = 0 := by
      linear_combination w*hx-y*hz
    exact (mul_eq_zero.mp h).resolve_left hp
  · have h : q*(x*w-y*z) = 0 := by
      linear_combination x*hz-z*hx
    exact (mul_eq_zero.mp h).resolve_left hq

/-- A nonzero axial translation kills a homogeneous axial defect. -/
theorem glide_kills_axial_defect (alpha glide : ℝ)
    (hg : glide ≠ 0) (h : alpha*glide = 0) : alpha = 0 :=
  (mul_eq_zero.mp h).resolve_right hg

/-- The linear support-moment identity suffices for the correct size ratio. -/
theorem closed_size_ratio (a h b s : ℝ)
    (ha : a ≠ 0) (hh : h = a^2)
    (hm : 2*a*s-h*b = 0) : s = a*b/2 := by
  have hp : a*(2*s-a*b) = 0 := by rw [hh] at hm; linear_combination hm
  have hz := (mul_eq_zero.mp hp).resolve_left ha
  linarith

#print axioms support_translation_sum
#print axioms rotation_sub_id_kernel
#print axioms common_kernel_det_zero
#print axioms glide_kills_axial_defect
#print axioms closed_size_ratio
end DudeneyReflections.E.Round3
