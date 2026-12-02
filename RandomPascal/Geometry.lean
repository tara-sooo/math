import RandomPascal.Framework

open scoped BigOperators

noncomputable section

namespace RandomPascal

/-- Once a vector is written as a nonnegative sum of generators of one
linear cone, an inequality on those generators implies the inequality
at that vector. Constructing such a decomposition for the actual
hyperplane arrangement is still a separate obligation. -/
theorem cone_linear_bound {ι V : Type*} [Fintype ι]
    [AddCommMonoid V] [Module ℝ V]
    (G mass : V →ₗ[ℝ] ℝ) (r : ι → V) (α : ι → ℝ) (ε : ℝ)
    (hα : ∀ i, 0 ≤ α i)
    (hr : ∀ i, ε * mass (r i) ≤ G (r i)) :
    ε * mass (∑ i, α i • r i) ≤ G (∑ i, α i • r i) := by
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  calc
    ε * (α i * mass (r i)) = α i * (ε * mass (r i)) := by ring
    _ ≤ α i * G (r i) := mul_le_mul_of_nonneg_left (hr i) (hα i)

/-- Four-dimensional cross product is orthogonal to its three inputs.
This is the algebraic part of the ray enumeration argument. -/
def realCross (a b c : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(a 1*b 2-a 2*b 1)*c 3-(a 1*b 3-a 3*b 1)*c 2+
      (a 2*b 3-a 3*b 2)*c 1,
    -(a 0*b 2-a 2*b 0)*c 3+(a 0*b 3-a 3*b 0)*c 2-
      (a 2*b 3-a 3*b 2)*c 0,
    (a 0*b 1-a 1*b 0)*c 3-(a 0*b 3-a 3*b 0)*c 1+
      (a 1*b 3-a 3*b 1)*c 0,
    -(a 0*b 1-a 1*b 0)*c 2+(a 0*b 2-a 2*b 0)*c 1-
      (a 1*b 2-a 2*b 1)*c 0]

def dot4 (a b : Fin 4 → ℝ) : ℝ :=
  a 0*b 0+a 1*b 1+a 2*b 2+a 3*b 3

theorem cross_orthogonal (a b c : Fin 4 → ℝ) :
    dot4 a (realCross a b c) = 0 ∧
      dot4 b (realCross a b c) = 0 ∧
      dot4 c (realCross a b c) = 0 := by
  constructor
  · simp [dot4, realCross] <;> ring
  constructor
  · simp [dot4, realCross] <;> ring
  · simp [dot4, realCross] <;> ring


/-- Mathlib's Krein–Milman theorem reduces a compact convex cell to its
extreme points. In the intended application the cell is a sign region
intersected with the unit-mass simplex, and the target is a closed
linear halfspace. This avoids proving a general polyhedral generation
theorem from scratch. -/
theorem compact_cell_subset_of_extreme
    (s T : Set (Fin 4 → ℝ)) (hs : IsCompact s) (hc : Convex ℝ s)
    (hT : IsClosed T) (hTc : Convex ℝ T)
    (he : s.extremePoints ℝ ⊆ T) : s ⊆ T := by
  rw [← closure_convexHull_extremePoints hs hc]
  exact closure_minimal (convexHull_min he hTc) hT

end RandomPascal
