import CurvedDudeney.Contracts
import Schoenflies.Plane

set_option autoImplicit false
noncomputable section

namespace CurvedDudeney.Alpha

open Set

/-- The three actual vertices of the fixed source triangle. -/
def triangleCorner : Fin 3 → Plane :=
  ![Schoenflies.Plane.mk 0 0, Schoenflies.Plane.mk 2 0,
    Schoenflies.Plane.mk 1 (Real.sqrt 3)]

theorem triangleCorner_mem (i : Fin 3) : triangleCorner i ∈ triangle := by
  fin_cases i <;> norm_num [triangleCorner, triangle, Real.sqrt_nonneg]

theorem triangleCorner_dist_sq {i j : Fin 3} (h : i ≠ j) :
    dist (triangleCorner i) (triangleCorner j) ^ 2 = 4 := by
  fin_cases i <;> fin_cases j <;>
    simp_all [triangleCorner, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two] <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Coordinate bound on the diameter of the actual target polygon. -/
theorem square_dist_sq_le {s : ℝ} {x y : Plane}
    (hx : x ∈ square s) (hy : y ∈ square s) :
    dist x y ^ 2 ≤ 2 * s ^ 2 := by
  change 0 ≤ x 0 ∧ x 0 ≤ s ∧ 0 ≤ x 1 ∧ x 1 ≤ s at hx
  change 0 ≤ y 0 ∧ y 0 ≤ s ∧ 0 ≤ y 1 ∧ y 1 ≤ s at hy
  have h0 : (x 0 - y 0) ^ 2 ≤ s ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ s - (x 0 - y 0) by linarith [hx.2.1, hy.1])
      (show 0 ≤ s + (x 0 - y 0) by linarith [hx.1, hy.2.1])]
  have h1 : (x 1 - y 1) ^ 2 ≤ s ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ s - (x 1 - y 1) by linarith [hx.2.2.2, hy.2.2.1])
      (show 0 ≤ s + (x 1 - y 1) by linarith [hx.2.2.1, hy.2.2.2])]
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply]
  linarith

theorem equalAreaSide_sq : equalAreaSide ^ 2 = Real.sqrt 3 :=
  Real.sq_sqrt (Real.sqrt_nonneg 3)

theorem square_diameter_sq_lt_four :
    2 * equalAreaSide ^ 2 < 4 := by
  rw [equalAreaSide_sq]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg (3 : ℝ)]

/-- A piece cannot contain two distinct triangle vertices, irrespective of
boundary regularity or the orientation of its rigid motion. -/
theorem distinct_corners_distinct_owners {k : ℕ}
    (D : Dissection triangle (square equalAreaSide) k)
    {i j : Fin 3} (hij : i ≠ j) {p : Fin k}
    (hi : triangleCorner i ∈ D.pieces p)
    (hj : triangleCorner j ∈ D.pieces p) : False := by
  have ht (x : Plane) (hx : x ∈ D.pieces p) :
      D.motion p x ∈ square equalAreaSide := by
    have hm : D.motion p x ∈ ⋃ i, D.motion i '' D.pieces i :=
      mem_iUnion.mpr ⟨p, ⟨x, hx, rfl⟩⟩
    exact D.targetCover.le hm
  have hb := square_dist_sq_le (ht _ hi) (ht _ hj)
  have hd : dist (D.motion p (triangleCorner i)) (D.motion p (triangleCorner j)) =
      dist (triangleCorner i) (triangleCorner j) :=
    (D.motion p).isometry.dist_eq _ _
  rw [hd, triangleCorner_dist_sq hij] at hb
  exact (not_lt_of_ge hb) square_diameter_sq_lt_four

/-- The fixed-area zero-, one-, and two-piece exclusions need only exact
coverage and isometry, not a regularity or measure hypothesis. -/
theorem smallExclusion : SmallExclusion := by
  classical
  intro k hk h
  obtain ⟨D⟩ := (dissection_iff triangle (square equalAreaSide) k).mp h
  have howner : ∀ j : Fin 3, ∃ p : Fin k, triangleCorner j ∈ D.pieces p := by
    intro j
    have hmem : triangleCorner j ∈ ⋃ p, D.pieces p := by
      rw [D.sourceCover]
      exact triangleCorner_mem j
    exact mem_iUnion.mp hmem
  choose owner howner using howner
  have hinj : Function.Injective owner := by
    intro i j he
    by_contra hij
    apply distinct_corners_distinct_owners D hij (howner i)
    rw [he]
    exact howner j
  have hcard := Fintype.card_le_of_injective owner hinj
  have hle : 3 ≤ k := by simpa using hcard
  omega

#print axioms smallExclusion

end CurvedDudeney.Alpha
