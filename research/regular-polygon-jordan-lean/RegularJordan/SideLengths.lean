import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Tactic.Ring

/-! The only length tests needed by the small rim classifier involve one
whole side whose entire set of subintervals matches one or two whole sides.
No hypothesis on general signed row spaces or on an angle field is used. -/
set_option autoImplicit false
namespace RegularJordan.SideLengths
open Finset

/-- The finite partition of an oriented straight side has its actual
endpoint distance as total length, regardless of the artificial cuts. -/
theorem sum_subintervals {E : Type*} [PseudoMetricSpace E] (g : ℝ → E)
    (iso : Isometry g) (u : ℕ → ℝ) (hu : Monotone u) (n : ℕ) :
    (∑ i ∈ range n, dist (g (u i)) (g (u (i+1)))) = dist (g (u 0)) (g (u n)) := by
  have hdist (j k : ℕ) (h : j ≤ k) : dist (g (u j)) (g (u k)) = u k - u j := by
    rw [iso.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hu h)), neg_sub]
  calc
    _ = ∑ i ∈ range n, (u (i+1)-u i) :=
      sum_congr rfl (fun i _ => hdist _ _ (Nat.le_succ i))
    _ = u n - u 0 := sum_range_sub u n
    _ = _ := (hdist _ _ (Nat.zero_le n)).symm

/-- A length-preserving bijection of all the intervals transports their
sum on *any* finite set. This includes reversing a return interval. -/
theorem sum_mate {ι : Type*} {R : Type*} [AddCommMonoid R]
    (len : ι → R) (mate : ι ≃ ι) (iso : ∀ i, len (mate i) = len i) (A : Finset ι) :
    (A.map mate.toEmbedding).sum len = A.sum len := by
  simp [sum_map, iso]

/-- If exactly all the intervals of a full side are matched to exactly the
intervals of one opposite side, their actual whole side lengths agree. -/
theorem one_side {ι : Type*} (len : ι → ℝ) (mate : ι ≃ ι)
    (iso : ∀ i, len (mate i) = len i) {A B : Finset ι} {L M : ℝ}
    (h : A.map mate.toEmbedding = B) (hA : A.sum len = L) (hB : B.sum len = M) : L = M := by
  rw [← hA, ← hB, ← h]
  exact (sum_mate len mate iso A).symm

/-- The two opposite sides must be distinct (disjoint interval domains).
There is no constraint on any other interval pair in the matching. -/
theorem two_sides {ι : Type*} [DecidableEq ι] (len : ι → ℝ) (mate : ι ≃ ι)
    (iso : ∀ i, len (mate i) = len i) {A B C : Finset ι} {L M : ℝ}
    (h : A.map mate.toEmbedding = B ∪ C) (hd : Disjoint B C)
    (hA : A.sum len = L) (hB : B.sum len = M) (hC : C.sum len = M) : L = 2*M := by
  calc
    L = (A.map mate.toEmbedding).sum len := hA.symm.trans (sum_mate len mate iso A).symm
    _ = B.sum len + C.sum len := by rw [h,sum_union hd]
    _ = 2*M := by rw [hB,hC,two_mul]
end RegularJordan.SideLengths
