import JordanDissection.PolygonalCoordinates
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Convex.Hull

/-! Measure transport for E-plane coordinates. Unlike the polygonal-piece conditions,
there is deliberately no boundary-null premise here, even for the transfer of an arbitrary set. -/
namespace JordanDissection.PolygonalCoordinates
open Set MeasureTheory
noncomputable section

theorem coords_measurePreserving : MeasurePreserving coords volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

theorem volume_coords_image (P : Set EPlane) : volume (coords '' P) = volume P := by
  have h := coords_measurePreserving.measure_preimage_emb
    coords.isOpenEmbedding.measurableEmbedding (coords '' P)
  simpa only [Set.preimage_image_eq _ coords.injective] using h.symm

/-- Finite segment covers commute with the coordinates, so the weaker upstream terminal
`RegularHull.no_three_of_preconnected` needs no cyclic vertex certificate. -/
theorem coords_segment (x y : EPlane) :
    coords '' segment ℝ x y = segment ℝ (coords x) (coords y) := by
  rw [← convexHull_pair, coords_convexHull, Set.image_pair, convexHull_pair]

theorem weak_piece_transfer {P : Set EPlane}
    (hpoly : ∃ m : ℕ, ∃ a b : Fin m → EPlane, frontier P ⊆ ⋃ i, segment ℝ (a i) (b i))
    (hconn : IsPreconnected (interior P)) :
    (∃ m : ℕ, ∃ a b : Fin m → (ℝ × ℝ), frontier (coords '' P) ⊆ ⋃ i, segment ℝ (a i) (b i)) ∧
    IsPreconnected (interior (coords '' P)) := by
  obtain ⟨m,a,b,sub⟩ := hpoly
  refine ⟨⟨m,fun i => coords (a i), fun i => coords (b i), ?_⟩,?_⟩
  · rw [← coords.image_frontier]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (sub hx)
    apply mem_iUnion.mpr ⟨i,?_⟩
    rw [← coords_segment]
    exact mem_image_of_mem _ hi
  · rw [← coords.image_interior]
    exact hconn.image _ coords.continuous.continuousOn

#print axioms volume_coords_image
#print axioms weak_piece_transfer
end
end JordanDissection.PolygonalCoordinates
