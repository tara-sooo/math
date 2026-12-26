import RegularJordan.PolyAngleFlags
import RegularJordan.ActualRegularWall

/-! A genuine straight visit of an actual material, at a true trim end
on a cyclically listed side of the regular host, points in precisely the
host's positive cyclic direction (not merely parallel to its line). -/
noncomputable section
namespace RegularJordan.ActualSlots.PhysicalRead
open Set CurvedDudeney RegularPolygonJordan.Dynamics CurvedJ3.PolyReplace
open JordanDissection.PolygonalCoordinates PolygonDissection
open GeometricSubdivision
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {i : Fin 3}

theorem shifted_wall (a b p z : Plane) {t : ℝ} (atPoint : coords p=edgePoint (coords a) (coords b) t) :
    CellOrientation.signedLine (coords p) (coords p+coords (SeamSign.normalized a b)) (coords z)=
      ‖b-a‖⁻¹ * CellOrientation.signedLine (coords a) (coords b) (coords z) := by
  rw [atPoint]
  dsimp [CellOrientation.signedLine,AffineSectorTransport.det,edgePoint,SeamSign.normalized,coords_apply]
  ring

theorem actual_regular_wall (M : Model d i) (v : Index d i) (e tag : Bool)
    (c : ℂ) {u : ℂ} {n : ℕ} (hu : u≠0) (hn : 3≤n) (j : Fin n)
    (hostEq : RegularPolygonJordan.Dynamics.host X Y tag=RegularJordan.host c u n)
    (atSide : Model.outputPoint v e tag∈segment ℝ (RegularJordan.vertex c u n j)
      (RegularJordan.vertex c u n (ProblemStatement.next j))) :
    M.outputDir v tag=SeamSign.normalized (RegularJordan.vertex c u n j)
      (RegularJordan.vertex c u n (ProblemStatement.next j)) := by
  let a := RegularJordan.vertex c u n j
  let b := RegularJordan.vertex c u n (ProblemStatement.next j)
  have ne : a≠b := (RegularJordan.vertex_injective c hu n).ne
    (SimplePolygonLocal.next_ne_self hn j).symm
  rw [segment_eq_image_lineMap] at atSide
  obtain ⟨t,_,eq⟩ := atSide
  have pos : coords (Model.outputPoint v e tag)=edgePoint (coords a) (coords b) t :=
    (congrArg coords eq.symm).trans (StraightSide.coordinates a b t)
  apply physical_wall M v e tag _ (SeamSign.norm_normalized a b ne)
  intro z hz
  rw [shifted_wall a b _ z pos]
  exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
    (RegularJordan.ActualRegularChords.actual_left c hu hn j (hostEq ▸ hz))

end RegularJordan.ActualSlots.PhysicalRead
#print axioms RegularJordan.ActualSlots.PhysicalRead.actual_regular_wall
