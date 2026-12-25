import CurvedJ3.RibbonIncidence

/-! Closed component Euler identity after separating whole residual cylinders
from rectangles. The only geometric use of the three-piece assumption here
is `U ≤ 1`. When any cylinder is whole, each level retains its full circle
and hence has positive total graph cycle rank. All other deductions are
made from Euler and connectivity of the genuine incidence multigraph. -/
namespace CurvedJ3.RibbonEuler
open RibbonIncidence

/-- At Euler one there are no whole cylinders, the level graphs on both
sides are forests, and the incidence graph has the minimal number of labeled
edges. No surface classification or postulated disk type is used. -/
theorem rank_zero {B V : Type*} [Finite B] [Finite V] (l r : B → V)
    (conn : (graph l r).Connected) (u ls lt : ℕ) (hu : u≤1)
    (whole : 0<u → 0<ls ∧ 0<lt)
    (euler : (Nat.card V : ℤ) - Nat.card B + u - ls - lt = 1) :
    u=0 ∧ ls=0 ∧ lt=0 ∧ Nat.card B+1=Nat.card V := by
  have h := conn.card_vert_le_card_edgeSet_add_one
  have z := edge_card_le l r
  by_cases h₁ : u=0
  · omega
  · have ⟨hs,ht⟩ := whole (by omega); omega

/-- From zero total cycle surplus one may read zero rank in each of the
actual horizontal connected components independently, even with empty levels. -/
theorem each_zero {V : Type*} [Fintype V] (r : V → ℕ) (h : ∑ v, r v = 0) (v : V) : r v=0 := by
  have e := Finset.single_le_sum (s:=Finset.univ) (f:=r) (fun w _ => Nat.zero_le (r w)) (Finset.mem_univ v)
  omega

end CurvedJ3.RibbonEuler
