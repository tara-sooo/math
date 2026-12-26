import JordanDissection.PolygonalCoordinates
import RegularJordan.JordanReduction
import PortedPolygonal.Chunk007

/-! Equality of the actual source and target host models, independent of any dissection. -/
namespace JordanDissection.PolygonalCoordinates
open Set PolygonDissection.Research.RowGraph
noncomputable section

/-- The actual complex vertices agree, including the degenerate indexing cases. -/
theorem coords_vertex (c u : ℂ) (n : ℕ) (j : Fin n) :
    coords (RegularJordan.vertex c u n j) = RegularHull.vertex c u n j := rfl

/-- Both definitions use a free centre, a free nonzero radius vector and the same root of unity. -/
theorem coords_host (c u : ℂ) (n : ℕ) :
    coords '' RegularJordan.host c u n = RegularHull.polygon c u n := by
  have hv : (fun j => coords (RegularJordan.vertex c u n j)) = RegularHull.vertex c u n :=
    funext (coords_vertex c u n)
  exact (coords_convexHull (Set.range (RegularJordan.vertex c u n))).trans
    (congrArg (convexHull ℝ) ((Set.range_comp' coords (RegularJordan.vertex c u n)).symm.trans
      (congrArg Set.range hv)))

#print axioms coords_vertex
#print axioms coords_host
end
end JordanDissection.PolygonalCoordinates
