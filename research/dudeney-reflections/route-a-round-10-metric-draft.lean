import Mathlib

/-! Route A, round 10. UNTESTED Lean proof fragments for E's metric bridge.
API names checked against Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474.
No local Lean/lake; these are candidates, not kernel-checked declarations.
The regularHull angular support extraction is a separate proof in A45.
No changes to E's verified modules or CI. -/

namespace DudeneyReflections.A.Round10
open Set MeasureTheory
abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem rounded_grid_index (n : ℕ) (u : ℝ)
    (hu : 0 ≤ u) (hun : u < (n : ℝ)) :
    ∃ j : ℕ, j ≤ n ∧ |u - (j : ℝ)| ≤ 1/2 := by
  let j : ℕ := ⌊u + (1 : ℝ)/2⌋₊
  have hf : (j : ℝ) ≤ u+1/2 := Nat.floor_le (by linarith)
  have hg : u+1/2 < (j : ℝ)+1 := Nat.lt_floor_add_one _
  have hjcast : (j : ℝ) < (n : ℝ)+1 := by linarith
  have hj : j < n+1 := by exact_mod_cast hjcast
  refine ⟨j, by omega, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith
  · linarith

/-- Non-normalized support formulation avoids an extra norm_smul argument. -/
theorem closedBall_subset_of_support (K : Set Plane) (r : ℝ)
    (hne : K.Nonempty) (hcomplete : IsComplete K) (hconv : Convex ℝ K)
    (hs : ∀ w : Plane, ∃ y ∈ K, r * ‖w‖ ≤ inner ℝ w y) :
    Metric.closedBall (0 : Plane) r ⊆ K := by
  intro x hx
  by_contra hxn
  obtain ⟨p,hp,hmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hcomplete hconv x
  have hproj := (norm_eq_iInf_iff_real_inner_le_zero hconv hp).mp hmin
  have hxp : x ≠ p := by
    intro h
    apply hxn
    rw [h]
    exact hp
  have hw : 0 < ‖x-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxp)
  obtain ⟨y,hy,hys⟩ := hs (x-p)
  have h1 := hproj y hy
  rw [inner_sub_right] at h1
  have h2 : inner ℝ (x-p) x - inner ℝ (x-p) p = ‖x-p‖^2 := by
    rw [← inner_sub_right, real_inner_self_eq_norm_sq]
  have hx' : ‖x‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have h3 : inner ℝ (x-p) x ≤ ‖x-p‖ * r :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hx' (norm_nonneg _))
  nlinarith [sq_pos_of_pos hw]

theorem area_gt_two_of_inner_disk (K : Set Plane)
    (h : Metric.closedBall (0 : Plane) (Real.sqrt (13/20 : ℝ)) ⊆ K) :
    ENNReal.ofReal 2 < volume K := by
  have hr : 0 ≤ Real.sqrt (13/20 : ℝ) := Real.sqrt_nonneg _
  have hr2 : Real.sqrt (13/20 : ℝ) * Real.sqrt (13/20 : ℝ) = 13/20 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 13/20 by norm_num)]
  have hv : volume (Metric.closedBall (0 : Plane) (Real.sqrt (13/20 : ℝ))) =
      ENNReal.ofReal ((13/20 : ℝ) * Real.pi) := by
    rw [EuclideanSpace.volume_closedBall_fin_two, pow_two,
      ← ENNReal.ofReal_mul hr, hr2, ← ENNReal.ofReal_mul (show (0:ℝ) ≤ 13/20 by norm_num)]
  calc
    ENNReal.ofReal 2 < ENNReal.ofReal ((13/20 : ℝ)*Real.pi) := by
      apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)).mpr
      linarith [Real.pi_gt_d2]
    _ = volume (Metric.closedBall (0 : Plane) (Real.sqrt (13/20 : ℝ))) := hv.symm
    _ ≤ volume K := measure_mono h

#print axioms rounded_grid_index
#print axioms closedBall_subset_of_support
#print axioms area_gt_two_of_inner_disk
end DudeneyReflections.A.Round10
