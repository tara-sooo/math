import JordanDissection.PolygonalVolume
import PortedPolygonal.Chunk001

/-! Area of the actual Euclidean hosts. Neither theorem assumes a polygonal or curved
piece dissection, or nullity of the boundaries of any pieces. -/
namespace JordanDissection.PolygonalCoordinates
open Set MeasureTheory PolygonDissection.ProblemStatement
noncomputable section

theorem area_coords (H : Set EPlane) :
    PolygonDissection.ProblemArea.area (coords '' H) = volume H := by
  rw [PolygonDissection.ProblemArea.area,PolygonDissection.ProblemArea.planeVolume_eq_volume,
    volume_coords_image]

/-- Use real two-dimensional Lebesgue area for the triangle–square exceptional row. -/
theorem placed_triangle_square_area {T S : Set EPlane} {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hT : RigidImage (triangle a) (coords '' T)) (hS : RigidImage (square s) (coords '' S)) :
    volume T = volume S ↔ Real.sqrt 3*a^2 = 4*s^2 := by
  simpa only [area_coords] using (PolygonDissection.ProblemArea.placed_equal_area a s ha hs hT hS)

#print axioms area_coords
#print axioms placed_triangle_square_area
end
end JordanDissection.PolygonalCoordinates
