import CurvedDudeney.Direct.PolygonSides

/-!
A split square tip uses at least two of the three owners. Opposite tips
cannot both split, since their two owner sets would meet. The resulting
injection into the two diagonals gives the required bound without any
enumeration of junction patterns.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set
open scoped Classical
variable {D : Three} {I : Incidence D}

private def diagonal (z : Plane) : Bool := decide (z 0 = z 1)

private theorem opposite_distance {p q : Plane}
    (hp : OuterCorner .target p) (hq : OuterCorner .target q)
    (tag : diagonal p = diagonal q) (ne : p ≠ q) :
    dist p q ^ 2 = 2 * equalAreaSide ^ 2 := by
  have diff : p 0 ≠ q 0 ∨ p 1 ≠ q 1 := by
    by_contra! same
    exact ne (plane_eq same.1 same.2)
  have eq : p 0 = p 1 ↔ q 0 = q 1 := by simpa [diagonal] using tag
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply]
  rcases hp with ⟨a | a, b | b⟩ <;> rcases hq with ⟨c | c, d | d⟩ <;>
    simp [a, b, c, d, side_pos.ne', side_pos.ne] at eq diff ⊢ <;> ring

theorem split_limit (J : IncidenceGeometry I)
    (avoid : ∀ i p q, i ∈ actualOwners D .target p → i ∈ actualOwners D .target q →
      dist p q ^ 2 = 2 * equalAreaSide ^ 2 → False) :
    (splitTips J .target).card ≤ 2 := by
  suffices le : (splitTips J .target).card ≤ (Finset.univ : Finset Bool).card by simpa using le
  apply Finset.card_le_card_of_injOn diagonal (fun _ _ => Finset.mem_univ _)
  intro p hp q hq tag
  obtain ⟨pj, pc⟩ := Finset.mem_filter.mp hp
  obtain ⟨qj, qc⟩ := Finset.mem_filter.mp hq
  by_contra ne
  have disj : Disjoint (actualOwners D .target p) (actualOwners D .target q) :=
    Finset.disjoint_left.mpr fun {i} pi qi => avoid i p q pi qi (opposite_distance pc qc tag ne)
  have bound : (actualOwners D .target p ∪ actualOwners D .target q).card ≤ 3 := by
    simpa using Finset.card_le_univ (actualOwners D .target p ∪ actualOwners D .target q)
  rw [Finset.card_union_of_disjoint disj] at bound
  have lp := ((J.junctionExact _ _).mp pj).2
  have lq := ((J.junctionExact _ _).mp qj).2
  omega

theorem no_split (J : IncidenceGeometry I) (c : Placement)
    (h : ∀ z ∈ J.junctions c, ¬ OuterCorner c z) : (splitTips J c).card = 0 := by
  apply Finset.card_eq_zero.mpr
  exact Finset.filter_eq_empty_iff.mpr h

end CurvedDudeney.Direct.Carrier
