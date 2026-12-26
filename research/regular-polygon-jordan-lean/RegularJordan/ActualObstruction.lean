import JordanDissection.PolygonalTerminal
import RegularJordan.ActualNonnegative
import RegularJordan.ActualInvariant
import RegularJordan.ActualCapRegular

/-! A genuine dissection into three Jordan disks must have a component
of negative residual Euler characteristic. No equality of areas, angular
balance or chosen combinatorial signature is used here. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan
open CurvedDudeney RegularPolygonJordan ActualSlots JordanDissection.PolygonalCoordinates
open RegularPolygonJordan.Dynamics
variable {c u e v : ℂ} {m n : ℕ}

theorem must_have_negative (hu : u ≠ 0) (hv : v ≠ 0) (hm : 3 ≤ m) (hn : 3 ≤ n) (ne : m ≠ n)
    {D : Dissection (host c u m) (host e v n) 3} {d : System D}
    (R : Cap.RegularCaps c u e v m n d) :
    ∃ q : Accounting.Component d, HLevel.residualChi q.out (fun _ => ∅) < 0 := by
  let extra : Bool → Finset Plane := fun _ => ∅
  obtain pos | neg := Accounting.component_branches d extra
  · have E := OutsideContact.nonnegative_to_E d (Cap.regularMarks c u e v m n)
      R.retained (ActualRegularSides.marked_sides c u e v hu hv hm hn d) extra pos
    exact (no_three_on_coords (c := c) (e := e) hm hn ne hu hv E).elim
  · exact neg

/-- The system, both rim tours and the negative component all belong to
the original three pieces. -/
theorem negative_of_actual_three (hu : u ≠ 0) (hv : v ≠ 0) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (ne : m ≠ n) (h : JordanDissectsInto (host c u m) (host e v n) 3) :
    ∃ (D : Dissection (host c u m) (host e v n) 3) (d : System D),
      Nonempty (Cap.RegularCaps c u e v m n d) ∧
      ∃ q : Accounting.Component d, HLevel.residualChi q.out (fun _ => ∅) < 0 := by
  obtain ⟨D⟩ := (dissection_iff _ _ _).mp h
  obtain ⟨d, ⟨R⟩⟩ := Cap.regular_caps_exist D hu hv hm hn
  exact ⟨D, d, ⟨R⟩, must_have_negative hu hv hm hn ne R⟩

#print axioms must_have_negative
#print axioms negative_of_actual_three
end RegularJordan
