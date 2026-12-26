import RegularJordan.ActualObstruction
import RegularJordan.ActualRows
import audit.PhysicalTableSigns

/-! The finite inputs for one and the same marked system. The only
remaining input to this step is the local angle congruence. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan
open CurvedDudeney RegularPolygonJordan ActualSlots CurvedJ3.CellLedger
variable {c u e v : ℂ} {m n : ℕ}
variable {D : Dissection (host c u m) (host e v n) 3} {d : Dynamics.System D}

theorem actual_table_of_weak_angle (hu : u ≠ 0) (hv : v ≠ 0) (hm : 3 ≤ m) (ord : m < n)
    (R : Cap.RegularCaps c u e v m n d)
    (angle : ∀ p : Pieces d, WeakAngle m n (Accounting.row (Cap.regularMarks c u e v m n) p)) :
    Exceptional m n 4 ∧ ∃ T ∈ candidateLedgers m n,
      ((Accounting.rows d (Cap.regularMarks c u e v m n)).map shape).Perm (T.map shape) := by
  have hn := hm.trans ord.le
  exact Accounting.classify R.retained (ActualRegularSides.marked_sides c u e v hu hv hm hn d)
    (Cap.regular_extreme c u e v m n) hm ord (ActualRegularSides.marks_rim c u e v d)
    (Accounting.regular_marks_card c u e v hu hv false)
    (Accounting.regular_marks_card c u e v hu hv true)
    (fun _ => ∅) angle (must_have_negative hu hv hm hn ord.ne R)

#print axioms actual_table_of_weak_angle
end RegularJordan
