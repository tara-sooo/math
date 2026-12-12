import Init

/-!
Bounds before any complementary components are counted. Only original
junction counts, split square tips, the pairing equation and the cut
budget are needed. The disk arguments are still useful for the pattern
of components at each possible size.
-/

set_option autoImplicit false
namespace CurvedDudeney.Direct

/-- If all three possible cuts occur, both junction counts are minimal.
No square tip then splits, giving an odd number of refined intervals. -/
theorem size_bounds {m k jT jS split LT LS : Nat}
    (source : 3 ≤ jT) (target : 2 ≤ jS)
    (limit : split ≤ 2) (opposite : jS = 2 → split = 0)
    (budget : jT + jS + k ≤ 8)
    (triangle : 3 + jT ≤ LT) (square : 4 + jS ≤ LS + split)
    (intervals : LT + LS + split = 7 + jT + jS + k) (pairs : 2*m = LT + LS) :
    (m = 6 ∨ m = 7) ∧ k ≤ 2 ∧ 6 ≤ LT ∧ LT ≤ 8 ∧ 5 ≤ LS := by
  omega

end CurvedDudeney.Direct
