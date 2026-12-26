import RegularJordan.OrderedReduction
import audit.PhysicalFinalBundle

/-! Endpoint with exactly the predicate of the audited problem: all
distinct regular polygon pairs, independent original rigid motions
(including reflections), exact closed covers, no regularity condition
on the boundaries of their Jordan material. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan
open CurvedDudeney ActualSlots

theorem core_jordan_four : CORE_J3 := by
  apply core_iff_ordered_three.mpr
  intro m n c u e v hm ord hu hv area witness
  obtain ⟨D⟩ := (dissection_iff _ _ _).mp witness
  obtain ⟨d,⟨R⟩⟩ := Cap.regular_caps_exist D hu hv hm (hm.trans ord.le)
  exact physical_finite_final R hu hv hm ord area (Collar.weak_angle R hu hv hm (hm.trans ord.le))
    (must_have_negative hu hv hm (hm.trans ord.le) ord.ne R)

#print axioms core_jordan_four
end RegularJordan
