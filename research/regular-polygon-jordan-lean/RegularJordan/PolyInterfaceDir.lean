import RegularJordan.PolyPlacedSigns
import RegularJordan.PolyRectSign

/-! The actual local interface map consumed by the angle ledger. Equal
physical positions of two distinct owners force the opposite directed
unit vectors. Source-to-target transport uses only the *original*
piece's affine linear isometry and its single determinant bit. -/
noncomputable section
namespace CurvedJ3.PolyReplace.SeamSign
open Set JordanDissection.PolygonalCoordinates
open PolygonDissection

theorem normalized_reverse (a b : EPlane) : normalized b a= -normalized a b := by
  simp only [normalized,norm_sub_rev a b,←smul_neg,neg_sub]

theorem normalized_map (f : EPlane ≃ᵢ EPlane) (a b : EPlane) :
    normalized (f a) (f b)=f.toRealAffineIsometryEquiv.linearIsometryEquiv (normalized a b) := by
  have d : ‖f b-f a‖=‖b-a‖ := by rw [←dist_eq_norm,←dist_eq_norm,f.dist_eq]
  have h : f.toRealAffineIsometryEquiv.linearIsometryEquiv (b-a)=f b-f a :=
    f.toRealAffineIsometryEquiv.map_vsub b a
  rw [normalized,normalized,map_smul,h,d]

theorem directed_transport (f : EPlane ≃ᵢ EPlane) (bit : Bool) (a b : EPlane) :
    directed (RegularJordan.ActualSlots.pushedBit f bit) (f a) (f b)=
      if LeafRigidOrientation.orientation (rigid f)=1
      then f.toRealAffineIsometryEquiv.linearIsometryEquiv (directed bit a b)
      else -(f.toRealAffineIsometryEquiv.linearIsometryEquiv (directed bit a b)) := by
  classical
  by_cases h : LeafRigidOrientation.orientation (rigid f)=1
  · cases bit <;> simp only [RegularJordan.ActualSlots.pushedBit,directed,h,
      decide_true,Bool.not_true,Bool.false_eq_true,if_false,if_true] <;> apply normalized_map
  · cases bit <;> simp only [RegularJordan.ActualSlots.pushedBit,directed,h,
      decide_false,Bool.not_false,Bool.false_eq_true,if_false,if_true] <;>
      rw [←normalized_map,normalized_reverse]

end CurvedJ3.PolyReplace.SeamSign

namespace RegularJordan.ActualSlots.PhysicalRead.Model
open Set CurvedDudeney RegularPolygonJordan.Dynamics
open CurvedJ3.PolyReplace JordanDissection.PolygonalCoordinates
open PolygonDissection
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {i j : Fin 3}

def outputPoint (v : Index d i) (e : Bool) : Bool→Plane
  | false => v.1.coord (Flags.time v.1.1 e)
  | true => D.motion i (v.1.coord (Flags.time v.1.1 e))

def outputDir (M : Model d i) (v : Index d i) : Bool→Plane
  | false => SeamSign.directed (M.sign v) v.1.left v.1.right
  | true => SeamSign.directed (pushedBit (D.motion i) (M.sign v))
      (D.motion i v.1.left) (D.motion i v.1.right)

theorem output_dir_unit (M : Model d i) (v : Index d i) (tag : Bool) : ‖M.outputDir v tag‖=1 := by
  cases tag
  · exact SeamSign.norm_directed _ _ _ v.1.proper
  · exact SeamSign.norm_directed _ _ _ ((D.motion i).injective.ne v.1.proper)

theorem output_germ (M : Model d i) (v : Index d i) (e tag : Bool) :
    SeamSign.Left (piece D tag i) (outputPoint v e tag) (M.outputDir v tag) := by
  cases tag
  · exact M.true_left_source v e
  · exact M.true_left_target v e

theorem opposite_actual_seam (M : Model d i) (N : Model d j) (v : Index d i) (w : Index d j)
    (e f tag : Bool) (ne : i≠j) (same : outputPoint v e tag=outputPoint w f tag) :
    M.outputDir v tag= -N.outputDir w tag := by
  have dis : Disjoint (interior (piece D tag i)) (interior (piece D tag j)) := by
    cases tag
    · exact D.sourceDisjoint ne
    · exact D.targetDisjoint ne
  exact SeamSign.actual_antipodal dis (outputPoint v e tag) _ _
    (M.output_dir_unit v tag) (N.output_dir_unit w tag) (M.output_germ v e tag)
    (same.symm ▸ N.output_germ w f tag)

theorem output_dir_transport (M : Model d i) (v : Index d i) :
    M.outputDir v true =
      if LeafRigidOrientation.orientation (rigid (D.motion i))=1
      then (D.motion i).toRealAffineIsometryEquiv.linearIsometryEquiv (M.outputDir v false)
      else -((D.motion i).toRealAffineIsometryEquiv.linearIsometryEquiv (M.outputDir v false)) :=
  SeamSign.directed_transport (D.motion i) _ _ _

end RegularJordan.ActualSlots.PhysicalRead.Model
#print axioms RegularJordan.ActualSlots.PhysicalRead.Model.opposite_actual_seam
#print axioms RegularJordan.ActualSlots.PhysicalRead.Model.output_dir_transport
