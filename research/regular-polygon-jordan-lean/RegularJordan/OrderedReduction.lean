import RegularJordan.ActualWeakCase
import RegularJordan.ActualLocalAngle

/-! The side-count reduction is independent of the area and metric
comparison in the three finite cases. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan
open CurvedDudeney ActualSlots
variable {c u e v : ℂ} {m n : ℕ}

theorem actual_three_forces_exceptional (hu : u ≠ 0) (hv : v ≠ 0) (hm : 3 ≤ m) (ord : m < n)
    (D : Dissection (host c u m) (host e v n) 3) :
    (m = 3 ∧ n = 4) ∨ (m = 3 ∧ n = 6) ∨ (m = 4 ∧ n = 6) := by
  obtain ⟨d, ⟨R⟩⟩ := Cap.regular_caps_exist D hu hv hm (hm.trans ord.le)
  exact (actual_table_of_weak_angle hu hv hm ord R
    (Collar.weak_angle R hu hv hm (hm.trans ord.le))).1.2

theorem four_outside_exceptional (hu : u ≠ 0) (hv : v ≠ 0) (hm : 3 ≤ m) (ord : m < n)
    (other : ¬ ((m = 3 ∧ n = 4) ∨ (m = 3 ∧ n = 6) ∨ (m = 4 ∧ n = 6))) :
    ∀ k, JordanDissectsInto (host c u m) (host e v n) k → 4 ≤ k := by
  apply (four_iff_not_three (host_nonempty c u (by omega : 0 < m))).mpr
  intro witness
  obtain ⟨D⟩ := (dissection_iff _ _ _).mp witness
  exact other (actual_three_forces_exceptional hu hv hm ord D)

#print axioms actual_three_forces_exceptional
#print axioms four_outside_exceptional
end RegularJordan
