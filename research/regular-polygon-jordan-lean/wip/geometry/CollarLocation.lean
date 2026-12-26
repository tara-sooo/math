import RegularJordan.CollarFlags

/-! The algebraic pair of flags at each cut or at the ends of a gap
reads the genuine old material trim coordinates. In particular the two
copies of an interior cut are the two different actual seam owners. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Collar
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : Dynamics.System D}
variable (p : Pieces d) (b : Bool)

def markLocation : Groups p b × Bool → Plane
  | (.inl i,_) => i.val.val
  | (.inr g,e) => Cap.flag g.val e

theorem chart_position (z : Rect.Ends p) :
    markLocation p b (chart p b z) = Rect.coord p b z := by
  let E := (Rect.component_ends p b).choose
  have h := (Rect.component_ends p b).choose_spec z
  change Flags.base (Rect.coord p b) _ (E z)=_ at h
  let G := Cap.gapEnds p b
  let F := (Equiv.sumCongr (Equiv.refl (Rect.Interior p b × Bool)) G).trans
    (Equiv.sumProdDistrib (Rect.Interior p b) (Cap.Gaps p b) Bool).symm
  change markLocation p b (F (E z))=_
  rcases hz : E z with i|r
  · exact (show markLocation p b (F (.inl i))=i.1.1.1 by rfl).trans (by rwa [hz] at h)
  · exact (Cap.gapEnds_position p b r).trans (by rwa [hz] at h)

theorem at_inner (i : Rect.Interior p b) (e : Bool) :
    Rect.coord p b ((chart p b).symm (.inl i,e))=i.val.val := by
  rw [←chart_position,(chart p b).apply_symm_apply]
  rfl

theorem at_gap (g : Cap.Gaps p b) (e : Bool) :
    Rect.coord p b ((chart p b).symm (.inr g,e))=Cap.flag g.val e := by
  rw [←chart_position,(chart p b).apply_symm_apply]
  rfl

theorem inner_mate (i : Rect.Interior p b) :
    Flags.mate (Rect.read p b ((chart p b).symm (.inl i,false))) =
      Rect.read p b ((chart p b).symm (.inl i,true)) := by
  let z := fun e : Bool => (chart p b).symm (.inl i,e)
  have he : Flags.pos (Rect.read p b (z false))=Flags.pos (Rect.read p b (z true)) :=
    (Rect.read_pos p b _).trans ((at_inner p b i false).trans
      ((at_inner p b i true).symm.trans (Rect.read_pos p b _).symm))
  apply ((Flags.location _ _).mp he).resolve_left
  intro h
  have eq := (chart p b).symm.injective ((Rect.read_injective p b) h)
  exact Bool.false_ne_true (congrArg Prod.snd eq)

#print axioms chart_position
#print axioms inner_mate
end RegularJordan.ActualSlots.Collar
