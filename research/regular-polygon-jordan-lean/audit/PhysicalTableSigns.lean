import CurvedJ3.GapOrdering

/-! Read the Euler sign at a specific physical component. Only the sum
of the two resources is transported by the permutation of signatures. -/
set_option autoImplicit false
namespace CurvedJ3.AuditActualTable
open CellLedger

abbrev printed := toAuditShape
abbrev printedTable := auditShapes

theorem exact34 : table34.map printedTable = AuditGap.table34 :=
  GapOrdering.table34_matches_auditor
theorem exact36 : table36.map printedTable = AuditPort.table36 :=
  table36_matches_auditor
theorem exact46 : table46.map printedTable = AuditPort.table46 :=
  table46_matches_auditor

private theorem unit_sizes :
    (table34 ++ table36 ++ table46).all (fun T => (T.map shape).all shapeUnit) = true := rfl

theorem nonnegative_of_matching_table {s t : ℕ} {T L : List Cell} {a : Cell}
    (table : T ∈ candidateLedgers s t) (perm : (L.map shape).Perm (T.map shape))
    (mem : a ∈ L) (h : (printed (shape a)).negative = false) :
    a.r + a.v + a.w = Resource a + 2 := by
  have hall : T ∈ table34 ++ table36 ++ table46 := by
    unfold candidateLedgers at table
    split_ifs at table <;> simp_all
  have hit : shape a ∈ T.map shape := perm.mem_iff.mp (List.mem_map.mpr ⟨a, mem, rfl⟩)
  have z := List.all_eq_true.mp (List.all_eq_true.mp unit_sizes T hall) _ hit
  change decide (a.r + a.v + a.w + 2 = Resource a ∨ a.r + a.v + a.w = Resource a + 2) = true at z
  change decide (a.r + a.v + a.w < Resource a) = false at h
  simp only [decide_eq_true_eq] at z
  simp only [decide_eq_false_iff_not] at h
  omega

#print axioms nonnegative_of_matching_table
end CurvedJ3.AuditActualTable
