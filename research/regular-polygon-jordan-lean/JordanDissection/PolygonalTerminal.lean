import JordanDissection.PolygonalRegularHosts
import PortedPolygonal.Chunk012

/-! # Polygonal obstruction on the two actual regular hosts

Only the hosts change coordinates. This version takes exactly the
preconnected interior and finite frontier cover produced by the
synchronous replacement. In particular no simplicity assumption on
a new polygonal owner is necessary.
-/
set_option autoImplicit false
noncomputable section
namespace JordanDissection.PolygonalCoordinates
open Set PolygonDissection.ProblemStatement PolygonDissection.Research
open PolygonDissection.Research.RowGraph

theorem no_three_on_coords {m n : ℕ} {c u e v : ℂ}
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hne : m ≠ n) (hu : u ≠ 0) (hv : v ≠ 0) :
    ¬ AtMostThree (fun P => Filling.SegmentCover (frontier P) ∧ IsPreconnected (interior P))
      (coords '' RegularJordan.host c u m) (coords '' RegularJordan.host e v n) := by
  rw [coords_host, coords_host]
  exact RegularHull.no_three_of_preconnected hu hv hm hn hne

#print axioms RegularHull.no_three
#print axioms RegularHull.no_three_of_preconnected
#print axioms no_three_on_coords
end JordanDissection.PolygonalCoordinates
