import audit.HexFiveShapes
import audit.Sheets36.E1_3
import audit.Sheets36.E1_5

/-! Kernel-checked cap sheets for both non-four-source occupancies of all
seven possible triangle--hexagon negative shapes. No JS premise or oracle. -/
namespace CurvedJ3.AuditHexTerminal
open AuditGap AuditPort AuditHexFive

theorem nonfour_excluded {sh : List Shape} {ys : List Occupancy}
    (hs : sh∈table36) (hy : ys∈allocations sh) (h4 : source ys≠4) : Excludes sh ys := by
  intro a b ok ha hb ca cb sig jt
  obtain ⟨eq,states⟩ := two_shapes hs hy ok h4
  subst sh
  rcases states with e|e
  · subst ys
    exact AuditSheets36.exclude1_3 ok ha hb ca cb sig jt
  · subst ys
    exact AuditSheets36.exclude1_5 ok ha hb ca cb sig jt

/-- The four-source geometric threshold is separate from the concrete
word certificate. Each premise below is supplied by a physical or combinatorial
bridge; the witnesses are actual cap words, not an abstract impossible ledger. -/
theorem negative36 {sh : List Shape} {ys : List Occupancy} {c : Nat} {a b : List Nat}
    (hs : sh∈table36) (ha : List.Forall₂ (fun x y => ∃ u≤x.w,split x u=y) sh ys)
    (hn : c≤min (source ys) (target ys)) (port : portTest ys c=true)
    (long : longTest ys c=true) (four : source ys=4 → c≤1)
    (wa : a∈capWords (quotas sh ys true)) (wb : b∈capWords (quotas sh ys false))
    (ca : canonical a=true) (cb : canonical b=true)
    (sig : signature true a=signature false b) (jt : joinedTest 3 sh ys a b=true) : False := by
  have n4 : source ys≠4 := by
    intro eq
    have lo:=four eq
    rcases short_list_36 hs ha hn port long with s|s|s
    · omega
    · omega
    · omega
  have ok : allowed ys=true := List.any_eq_true.mpr
    ⟨c,List.mem_range.mpr (by omega),by simp [port,long]⟩
  exact nonfour_excluded hs (allocations_complete ha) n4 ok wa wb ca cb sig jt

#print axioms nonfour_excluded
#print axioms negative36
end CurvedJ3.AuditHexTerminal
