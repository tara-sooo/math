import RegularJordan.CoreJordanFour

/-! Re-import the actual statement and the two routes into the finite argument. -/
example : RegularJordan.CORE_J3 := RegularJordan.core_jordan_four

/- Check the quantified proposition independently of the names CORE_J3,
EqualPositiveArea and JordanDissectsInto. In particular, allow separate
reflections and require disjoint interiors on both placements. -/
open CurvedDudeney RegularJordan MeasureTheory

example (m n : ℕ) (c u d v : ℂ) (hm : 3 ≤ m) (hn : 3 ≤ n) (ne : m ≠ n)
    (hu : u ≠ 0) (hv : v ≠ 0) (positive : 0 < volume (host c u m))
    (area : volume (host c u m) = volume (host d v n))
    (k : ℕ) (P : Fin k → Set Plane) (g : Fin k → (Plane ≃ᵢ Plane))
    (pieces : ∀ i, IsJordanPiece (P i))
    (src : (⋃ i, P i) = host c u m) (dst : (⋃ i, g i '' P i) = host d v n)
    (ds : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j)))
    (dt : Pairwise fun i j => Disjoint (interior (g i '' P i)) (interior (g j '' P j))) :
    4 ≤ k :=
  core_jordan_four m n c u d v hm hn ne hu hv ⟨positive, area⟩ k ⟨P, g, pieces, src, dst, ds, dt⟩

#print axioms RegularJordan.ActualSlots.Collar.weak_angle
#print axioms RegularJordan.ActualSlots.HLevel.one_boundary_of_euler
#print axioms RegularJordan.actual_three_forces_exceptional
#print axioms RegularJordan.four_outside_exceptional
#print axioms RegularJordan.ActualSlots.physical_finite_final
#print axioms RegularJordan.core_jordan_four
