import JordanDissection.PolygonalTerminal
import RegularJordan.ActualNonnegative
import RegularJordan.ActualInvariant
import RegularJordan.ActualLocalAngle

/-! The genuine three-material input forces one of three and only three
unordered polygon side-count pairs. This separation does not use the
special finite color sheets, and does not assume equal areas. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan
open CurvedDudeney RegularPolygonJordan.Dynamics ActualSlots
open CurvedJ3.CellLedger JordanDissection.PolygonalCoordinates
open scoped Classical
variable {c u e v : ℂ} {m n : ℕ}

theorem must_have_negative (hu : u≠0) (hv : v≠0) (hm : 3≤m) (hn : 3≤n) (ne : m≠n)
    {D : Dissection (host c u m) (host e v n) 3} {d : System D}
    (R : Cap.RegularCaps c u e v m n d) :
    ∃ q : Accounting.Component d,HLevel.residualChi q.out (fun _=>∅)<0 := by
  let t : Bool→Finset Plane:=fun _=>∅
  obtain pos|neg:=Accounting.component_branches d t
  · have E := OutsideContact.nonnegative_to_E d (Cap.regularMarks c u e v m n)
      R.retained (ActualRegularSides.marked_sides c u e v hu hv hm hn d) t pos
    exact ((no_three_on_coords hm hn ne hu hv) E).elim
  · exact neg

theorem actual_three_forces_exceptional (hu : u≠0) (hv : v≠0) (hm : 3≤m) (ord : m<n)
    (D : Dissection (host c u m) (host e v n) 3) : (m=3 ∧ n=4) ∨ (m=3 ∧ n=6) ∨ (m=4 ∧ n=6) := by
  obtain ⟨d,⟨R⟩⟩:=Cap.regular_caps_exist D hu hv hm (hm.trans ord.le)
  exact (Accounting.classify R.retained (ActualRegularSides.marked_sides c u e v hu hv hm (hm.trans ord.le) d)
    (Cap.regular_extreme c u e v m n) hm ord (ActualRegularSides.marks_rim c u e v d)
    (Accounting.regular_marks_card c u e v hu hv false) (Accounting.regular_marks_card c u e v hu hv true)
    (fun _=>∅) (Collar.weak_angle R hu hv hm (hm.trans ord.le)) (must_have_negative hu hv hm (hm.trans ord.le) ord.ne R)).1.2

#print axioms must_have_negative
#print axioms actual_three_forces_exceptional
end RegularJordan
