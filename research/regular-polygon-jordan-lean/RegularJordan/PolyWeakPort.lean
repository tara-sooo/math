import RegularJordan.PolyActualFiniteResidual
import RegularJordan.ActualSaturation
import PortedPolygonal.Chunk005

/-! No translation of a mathematical hypothesis: the geometric output
unfolds to the exact third-party segment-cover predicate on coordinates.
The no-three polygonal lower bound itself lives in a later upstream chunk. -/
noncomputable section
namespace RegularJordan.OutsideContact
open Set CurvedDudeney RegularPolygonJordan.Dynamics CurvedJ3.PolyReplace
open JordanDissection.PolygonalCoordinates PolygonDissection.ProblemStatement
open PolygonDissection.Research
variable {X Y : Set CurvedDudeney.Plane} {D : Dissection X Y 3}

theorem terminalPiece_iff_segmentCover (P : Set (ℝ×ℝ)) :
    TerminalPiece P ↔ Filling.SegmentCover (frontier P) ∧ IsPreconnected (interior P) :=
  Iff.rfl

theorem actual_upper_bound_input (d : System D) (m : Bool→Finset CurvedDudeney.Plane)
    (marked : Retains d m) (rim : MarkedRim D m)
    (finite_sat : (SlotMotion.saturation (ActualSlots.label d) D.motion (ActualSlots.support d)
      (slotSeeds d m)).Finite) :
    AtMostThree (fun P => Filling.SegmentCover (frontier P) ∧ IsPreconnected (interior P))
      (coords '' X) (coords '' Y) :=
  actual_slot_saturation_to_E d m marked rim finite_sat

/-- The rank/GAP-side condition is needed only in components containing
one of the genuinely marked non-retained points of this same System. -/
theorem actual_component_orbits_to_E (d : System D) (m : Bool→Finset CurvedDudeney.Plane)
    (marked : Retains d m) (rim : MarkedRim D m)
    (fin : ∀ s∈slotSeeds d m,ActualSlots.Graph.finiteAt s) :
    AtMostThree (fun P => Filling.SegmentCover (frontier P) ∧ IsPreconnected (interior P))
      (coords '' X) (coords '' Y) :=
  actual_upper_bound_input d m marked rim
    (ActualSlots.Graph.finite_seed_saturation (slotSeeds d m) (finite_slotSeeds d m) fin)

end RegularJordan.OutsideContact
#print axioms RegularJordan.OutsideContact.actual_upper_bound_input

#print axioms RegularJordan.OutsideContact.actual_component_orbits_to_E
