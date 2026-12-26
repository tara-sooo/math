import PortedPolygonal.Chunk005
import JordanDissection.PolygonalVolume
/-! Local physical collar comparison and deterministic transport by the
original (possibly reflecting) isometry. -/
noncomputable section
open Set Metric JordanDissection.PolygonalCoordinates
open PolygonDissection PolygonDissection.ProblemStatement
namespace CurvedJ3.PolyReplace.CycleRaw
theorem sideAt_of_same_interior_near {A B : Set EPlane} {a b : ℝ×ℝ} {x : EPlane}
    {bit : Bool} {r : ℝ} (hr : 0<r)
    (same : ∀ y∈ball x r,y∈interior A ↔ y∈interior B)
    (sb : CellOrientation.SideAt (coords '' B) a b (coords x) bit) :
    CellOrientation.SideAt (coords '' A) a b (coords x) bit := by
  obtain ⟨U,ho,hx,hside⟩ := sb
  refine ⟨U ∩ coords '' ball x r,ho.inter (coords.isOpenMap _ isOpen_ball),
    ⟨hx,mem_image_of_mem coords (mem_ball_self hr)⟩,?_⟩
  rintro z ⟨hz,⟨y,hy,rfl⟩⟩
  have he : coords y∈interior (coords '' A) ↔ coords y∈interior (coords '' B) := by
    rw [←coords.image_interior,←coords.image_interior,
      coords.injective.mem_set_image,coords.injective.mem_set_image]
    exact same y hy
  exact he.trans (hside _ hz)

end CurvedJ3.PolyReplace.CycleRaw

namespace RegularJordan.ActualSlots
/-- Transport the *same* old oriented traversal; the bit change is
determined once by the determinant of the real material motion. -/
def pushedBit (f : EPlane ≃ᵢ EPlane) (bit : Bool) : Bool := by
  classical
  exact if bit then decide (LeafRigidOrientation.orientation (rigid f) = 1)
    else !(decide (LeafRigidOrientation.orientation (rigid f) = 1))

theorem push_original_side (P : Set EPlane) (f : EPlane ≃ᵢ EPlane) (a b z : ℝ×ℝ)
    (bit : Bool) (h : CellOrientation.SideAt (coords '' P) a b z bit) :
    CellOrientation.SideAt (coords '' (f '' P)) ((rigid f).toEquiv a) ((rigid f).toEquiv b)
      ((rigid f).toEquiv z) (pushedBit f bit) := by
  classical
  rw [←rigid_image]
  cases bit
  · have g := CellOrientation.sideAt_reverse _ _ _ _ false h
    have q := LeafRigidOrientation.sideAt_image (rigid f) _ b a z g
    exact CellOrientation.sideAt_reverse _ _ _ _ _ q
  · exact LeafRigidOrientation.sideAt_image (rigid f) _ _ _ _ h

end RegularJordan.ActualSlots
#print axioms CurvedJ3.PolyReplace.CycleRaw.sideAt_of_same_interior_near
#print axioms RegularJordan.ActualSlots.push_original_side
