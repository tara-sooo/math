import CurvedDudeney.Direct.DiskCount
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

/-!
Euler count for a complementary component, from the local degrees of
its two remaining level graphs. The horizontal ends of the rectangles
at the two levels need no common subdivision.
-/

set_option autoImplicit false
namespace CurvedDudeney.Direct.DiskCount

/-- Numbers of edge ends, rectangle ends, cap ends, and excess incidences
at a vertex. A double exterior junction contributes both a junction and a
branch. Loops have two ends and are allowed. -/
inductive Star : ℕ → ℕ → ℕ → ℕ → Prop
  | seamEnd : Star 1 2 0 0
  | exteriorEnd : Star 1 1 1 0
  | ordinary : Star 2 0 0 0
  | junctionOrTriple : Star 3 0 0 1
  | doubleJunction : Star 4 0 0 2

def degree {n v : ℕ} (pin : Fin n → Fin v) (x : Fin v) :=
  (Finset.univ.filter fun i => pin i = x).card

private theorem sum_degree {n v : ℕ} (pin : Fin n → Fin v) : ∑ x, degree pin x = n := by
  unfold degree
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

/-- One cap gap per exterior vertex. Flat vertices include the added cuts.
Junctions are the other flat vertices and the split tips. -/
structure Level (r tips flats cuts split branches : ℕ) where
  vertices : ℕ
  edges : ℕ
  cuts_flat : cuts ≤ flats
  graph : Fin (2 * edges) → Fin vertices
  horizontal : Fin (2 * r) → Fin vertices
  cap : Fin (2 * (tips + flats)) → Fin vertices
  excess : Fin (flats - cuts + split + branches) → Fin vertices
  star : ∀ x, Star (degree graph x) (degree horizontal x) (degree cap x) (degree excess x)

theorem level_balance {r t f k s b : ℕ} (L : Level r t f k s b) :
    2 * L.edges + r + t + k = 2 * L.vertices + s + b := by
  have localEq (x : Fin L.vertices) :
      2 * degree L.graph x + degree L.horizontal x + degree L.cap x =
      4 + 2 * degree L.excess x := by
    have aux {a c d e : ℕ} (h : Star a c d e) : 2*a + c + d = 4 + 2*e := by
      cases h <;> rfl
    exact aux (L.star x)
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => localEq x)
  have four : (∑ _ : Fin L.vertices, (4 : ℕ)) = L.vertices * 4 := by
    rw [Finset.sum_const_nat (m := 4) (by intros; rfl), Finset.card_univ, Fintype.card_fin]
  simp only [Nat.two_mul, Finset.sum_add_distrib, sum_degree, four] at sum
  have le := L.cuts_flat
  omega

/-- The two level graphs with one contribution of −1 per attached
rectangle. An attached cap gap disk along an arc has net contribution 0.
The rank equation expresses 1 − χ using these cells. -/
structure Cells (p : Row) where
  rectangles : ℕ
  kt : ℕ
  ks : ℕ
  bt : ℕ
  bs : ℕ
  cuts : kt + ks = p.k
  branches : bt + bs = p.b
  triangle : Level rectangles p.t p.ft kt 0 bt
  square : Level rectangles p.s p.fs ks p.split bs
  rank : triangle.vertices + square.vertices + p.rank =
    1 + triangle.edges + square.edges + rectangles

/-- The component Euler identity follows by counting ends at each level. -/
theorem Cells.euler {p : Row} (C : Cells p) :
    p.b + p.split + 2 = p.t + p.s + p.k + 2*p.rank := by
  have t := level_balance C.triangle
  have s := level_balance C.square
  have k := C.cuts
  have b := C.branches
  have r := C.rank
  omega

end CurvedDudeney.Direct.DiskCount
