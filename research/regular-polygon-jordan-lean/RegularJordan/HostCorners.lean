import RegularJordan.JordanReduction
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! All prescribed corners are genuine extreme points of the *actual* hosts
in Euclidean space. They are pairwise distinct for a nonzero radius.
There are no regularity or dissection assumptions in this file. -/
set_option autoImplicit false

noncomputable section
namespace RegularJordan
open Set Metric CurvedDudeney

theorem coord_eq_repr (z : ℂ) : coord z = Complex.orthonormalBasisOneI.repr z := rfl

theorem dist_coord (z w : ℂ) : dist (coord z) (coord w) = dist z w :=
  Complex.orthonormalBasisOneI.repr.isometry.dist_eq z w

theorem vertex_on_sphere (c u : ℂ) (n : ℕ) (i : Fin n) :
    vertex c u n i ∈ sphere (coord c) ‖u‖ := by
  rw [mem_sphere,vertex,dist_coord,dist_eq_norm,add_sub_cancel_left,norm_mul,norm_pow,
    Complex.norm_exp_ofReal_mul_I,one_pow,mul_one]

theorem host_in_circumdisk (c u : ℂ) (n : ℕ) :
    host c u n ⊆ closedBall (coord c) ‖u‖ := by
  apply convexHull_min _ (convex_closedBall _ _)
  rintro _ ⟨i,rfl⟩
  exact sphere_subset_closedBall (vertex_on_sphere c u n i)

theorem vertex_extreme (c u : ℂ) (n : ℕ) (i : Fin n) :
    vertex c u n i ∈ (host c u n).extremePoints ℝ := by
  apply inter_extremePoints_subset_extremePoints_of_subset (host_in_circumdisk c u n)
  refine ⟨vertex_mem_host c u n i,?_⟩
  rw [StrictConvexSpace.extremePoints_closedBall_eq_sphere]
  exact vertex_on_sphere c u n i

theorem host_extreme_exact (c u : ℂ) (n : ℕ) :
    (host c u n).extremePoints ℝ = range (vertex c u n) := by
  apply Subset.antisymm (extremePoints_convexHull_subset (𝕜 := ℝ))
  rintro _ ⟨i,rfl⟩
  exact vertex_extreme c u n i

theorem vertex_injective (c : ℂ) {u : ℂ} (hu : u ≠ 0) (n : ℕ) :
    Function.Injective (vertex c u n) := by
  intro i j h
  have eq := Complex.orthonormalBasisOneI.repr.injective h
  change c + u * _ ^ i.val = c + u * _ ^ j.val at eq
  let g := Complex.exp (((2 / (n : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I)
  have hstep : g = Complex.exp (2 * Real.pi * Complex.I / n) := by
    unfold g
    congr 1
    push_cast
    ring
  have gen : IsPrimitiveRoot g n := hstep ▸ Complex.isPrimitiveRoot_exp n (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  exact Fin.ext (gen.pow_inj i.isLt j.isLt (mul_left_cancel₀ hu (add_left_cancel eq)))

#print axioms host_extreme_exact
#print axioms vertex_injective
end RegularJordan
