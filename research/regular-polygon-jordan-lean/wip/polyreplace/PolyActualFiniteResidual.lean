import RegularJordan.PolyMaterialResidual
import RegularJordan.PolyContactLift

/-! # The literal finite-residual to E implication for a real dissection
Given a dissection and witnesses of its (unconditionally existing) marked
system and *host* rim segments, the only remaining condition is finiteness
of the actual saturated sets of points. No residual pairing, preservation
of a physical cutoff, congruences of the new pieces, or polygonal drawing
is an input. -/
noncomputable section
namespace RegularJordan.OutsideContact
open Set CurvedDudeney RegularPolygonJordan.Dynamics CurvedJ3.PolyReplace
open JordanDissection.PolygonalCoordinates PolygonDissection.ProblemStatement
variable {X Y : Set CurvedDudeney.Plane} {D : Dissection X Y 3}

theorem actual_finite_residual_to_E (d : System D) (m : Bool→Finset CurvedDudeney.Plane)
    (marked : Retains d m) (rim : MarkedRim D m) (finite_bad : ∀ i,(bad d m i).Finite) :
    AtMostThree TerminalPiece (coords '' X) (coords '' Y) := by
  classical
  choose n a b nz on eq using enumerate d
  have prep (t : Bool) (i : Fin 3) :
      MaterialCuts.placed D.motion (MaterialCuts.parts n a b) t i = view D t i '' kept d i := by
    rw [eq i]
    cases t <;> rfl
  have zd (t : Bool) (i : Fin 3) :
      MaterialCuts.placed D.motion (bad d m) t i=view D t i '' bad d m i := by
    cases t <;> rfl
  apply MaterialCuts.terminal (P := piece D) (partition D) d.convex d.cuts D.motion (fun _ => rfl)
    n a b nz on (bad d m) finite_bad (bad_on d m) (marks d m) (fun _ => subset_union_left)
  · intro t
    simpa only [prep] using rim_from_marks d m marked rim t
  · intro t i j x hi hj hm hF
    exact (prep t j).ge (ordinary d m t i j hi hj hm ((prep t i).le hF))
  · intro t i j x hi hj _ hn hz
    rw [prep,zd]; rw [prep] at hn; rw [zd] at hz
    exact upon_contact d m t i j hi hj hn hz
  · intro t i x hi hm hn
    rw [zd]; rw [prep] at hn
    exact from_mark d m t i hi hm hn


/-- Direct boundary with the component-wise rank/holonomy side. The actual
geometric slot moves and starting points occur literally on both sides. -/
theorem actual_slot_saturation_to_E (d : System D) (m : Bool→Finset CurvedDudeney.Plane)
    (marked : Retains d m) (rim : MarkedRim D m)
    (finite_sat : (SlotMotion.saturation (ActualSlots.label d) D.motion (ActualSlots.support d)
      (slotSeeds d m)).Finite) : AtMostThree TerminalPiece (coords '' X) (coords '' Y) :=
  actual_finite_residual_to_E d m marked rim (finite_bad_of_slot_saturation d m finite_sat)

end RegularJordan.OutsideContact
#print axioms RegularJordan.OutsideContact.actual_finite_residual_to_E

#print axioms RegularJordan.OutsideContact.actual_slot_saturation_to_E
