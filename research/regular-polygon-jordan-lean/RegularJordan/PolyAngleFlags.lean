import RegularJordan.PolyInterfaceDir

/-! Make the same geometric sense bit visible to the actual angular
ledger: the only allowed reversals are one constant per true material
circle and the determinant of that very material in the second host. -/
noncomputable section
namespace RegularJordan.ActualSlots.PhysicalRead
open CurvedDudeney RegularPolygonJordan.Dynamics JordanDissection.PolygonalCoordinates
open CurvedJ3.PolyReplace PolygonDissection
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3}

def reverseOwner (d : System D) (tag : Bool) (i : Fin 3) : Bool :=
  if h : Nonempty (Index d i) then
    let b := (model d i h).drawing.bit
    if tag then !(pushedBit (D.motion i) b) else !b
  else false

variable {d : System D} {i : Fin 3}
def senseAt (tag : Bool) (v : Visit d) : Bool := along (reverseOwner d tag) v

theorem senseAt_of (tag : Bool) (v : Index d i) (h : Nonempty (Index d i)) :
    senseAt tag v.1 =
      if tag then pushedBit (D.motion i) ((model d i h).sign v) else (model d i h).sign v := by
  classical
  change (if reverseOwner d tag v.1.owner then !rawAlong v.1 else rawAlong v.1)=_
  rw [rawAlong_owner v.1 v.2 h,v.2]
  simp only [reverseOwner,dif_pos h,Model.sign,pushedBit]
  have law (t a b e : Bool) :
      (if (if t then !(if b then e else !e) else !b) then !a else a) =
        if t then (if (if a then b else !b) then e else !e) else (if a then b else !b) := by
    cases t <;> cases a <;> cases b <;> cases e <;> rfl
  exact law tag ((model d i h).sense v) (model d i h).drawing.bit
    (decide (LeafRigidOrientation.orientation (rigid (D.motion i))=1))

theorem real_pair (p : Pieces d) (tag : Bool) (z : Rect.Selected p) :
    Collar.enter (senseAt (d:=d) tag) p (z,false)≠Collar.enter (senseAt (d:=d) tag) p (z,true) :=
  actual_pair (reverseOwner d tag) p z

theorem physical_wall (M : Model d i) (v : Index d i) (e tag : Bool) (axis : Plane)
    (unit : ‖axis‖=1)
    (wall : ∀ y∈RegularPolygonJordan.Dynamics.host X Y tag,0≤CellOrientation.signedLine (coords (Model.outputPoint v e tag))
      (coords (Model.outputPoint v e tag)+coords axis) (coords y)) :
    M.outputDir v tag=axis :=
  SeamSign.actual_wall ((partition D tag).subset_host i) _ _ _ (M.output_dir_unit v tag) unit
    (M.output_germ v e tag) wall

end RegularJordan.ActualSlots.PhysicalRead
#print axioms RegularJordan.ActualSlots.PhysicalRead.senseAt_of
#print axioms RegularJordan.ActualSlots.PhysicalRead.real_pair
#print axioms RegularJordan.ActualSlots.PhysicalRead.physical_wall
