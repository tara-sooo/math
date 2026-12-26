import RegularJordan.ActualResidual
import RegularJordan.SlotMotion

/-! # Legal residual walks with the actual isometries of a dissection -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots
open CurvedDudeney RegularPolygonJordan.Dynamics Set Relation
open scoped Classical

variable {X Y : Set Plane} {D : Dissection X Y 3} (d : System D)

def label (p : Pieces d) : Fin 3 := p.1
abbrev support : Pieces d → Set Plane := carrier
abbrev State := SlotMotion.Point (support d)
abbrev Move := SlotMotion.Move (label d) D.motion (support d)
abbrev position := SlotMotion.position (label d) D.motion (support d)

theorem support_closed (p : Pieces d) : IsClosed (support d p) :=
  (parts d p.1).closed p.2

theorem support_connected (p : Pieces d) : IsPreconnected (support d p) :=
  ((parts d p.1).connected p.2).isPreconnected

theorem project {a b : State d} (h : ReflTransGen (Move d) a b) :
    ∃ w : SlotMotion.W (label d) D.motion (support d) a b,
      w.place (label d) D.motion (position d a) = position d b :=
  SlotMotion.project (label d) D.motion (support d) (support_closed d) (support_connected d) h

/-- Every surviving material point has a unique slot, on either placement.
The existential input gives the original owner point, before applying the
motion of that owner. -/
theorem point_in_slot {i : Fin 3} {x : Plane} (hx : x ∈ remaining d i) (b : Bool) :
    ∃ p : State d, p.level = b ∧ label d p.slot = i ∧ p.intrinsic = x ∧
      position d p = (if b then D.motion i x else x) := by
  obtain ⟨j,hj,_⟩ := (unique_piece d i x).mp hx
  refine ⟨⟨b,⟨i,j⟩,x,hj⟩,rfl,rfl,rfl,?_⟩
  cases b <;> rfl

#print axioms project
#print axioms point_in_slot
end RegularJordan.ActualSlots
