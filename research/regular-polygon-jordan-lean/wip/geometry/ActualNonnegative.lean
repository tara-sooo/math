import RegularJordan.ActualFiniteSeed
import RegularJordan.ActualHorizontalBound
import RegularJordan.PolyActualFiniteResidual

/-! The nonnegative branch has no finiteness, polygonal-boundary or
tangency hypotheses on the owners. It uses ranks of the actual incidence
graph, and only the actual roots outside the selected segment carriers. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.OutsideContact
open Set CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics
open ActualSlots CurvedJ3.PolyReplace JordanDissection.PolygonalCoordinates PolygonDissection.ProblemStatement
open scoped Classical
variable {X Y : Set CurvedDudeney.Plane} {D : Dissection X Y 3}

theorem nonnegative_to_E (d : System D) (m : Bool → Finset CurvedDudeney.Plane)
    (keep : Retains d m) (sides : ∀ b, Cap.Sides d m b) (extra : Bool → Finset CurvedDudeney.Plane)
    (nonnegative : ∀ p : Pieces d,0≤HLevel.residualChi p extra) :
    AtMostThree TerminalPiece (coords '' X) (coords '' Y) := by
  apply actual_slot_saturation_to_E d m keep sides
  apply Graph.finite_seed_saturation _ (finite_slotSeeds d m)
  rintro a ⟨q,rfl⟩
  let a := lift d false q.val ⟨q.property.1,q.property.2.1⟩
  have one := Cap.at_most_one_whole a.slot keep (sides false)
  have bd := HLevel.incidence_bound a.slot extra one
  have nn := nonnegative a.slot
  change Graph.finiteAt a
  apply finite_seed a q.property.2.1 (fun b=>Cap.full_cover keep (sides b))
  · omega
  · exact HLevel.whole_nonnegative_forest a.slot extra keep (sides false) nn

#print axioms nonnegative_to_E
end RegularJordan.OutsideContact
