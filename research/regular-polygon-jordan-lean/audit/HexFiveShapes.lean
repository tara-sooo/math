import audit.GapExclude

/-! Finite four-vs-five split: among the actually allowed triangle/hexagon
occupancies with more than four source intervals, only two remain. -/
namespace CurvedJ3.AuditHexFive
open CurvedJ3.AuditPort CurvedJ3.AuditGap

def case13 : List Occupancy := [⟨1,1,true⟩,⟨0,3,false⟩,⟨2,2,false⟩,⟨2,1,false⟩]
def case15 : List Occupancy := [⟨2,0,true⟩,⟨0,3,false⟩,⟨2,2,false⟩,⟨2,1,false⟩]

private def described (sh : List Shape) (ys : List Occupancy) : Bool :=
  decide (sh=table36[1]! ∧ (ys=case13 ∨ ys=case15))

private def bad (sh : List Shape) :=
  (allocations sh).any fun ys => allowed ys && (source ys != 4) && !described sh ys

private theorem tested : table36.any bad = false := by decide +kernel

theorem two_shapes {sh : List Shape} {ys : List Occupancy}
    (hs : sh∈table36) (hy : ys∈allocations sh) (ok : allowed ys=true)
    (four : source ys≠4) : sh=table36[1]! ∧ (ys=case13 ∨ ys=case15) := by
  by_contra n
  have nd : described sh ys = false := decide_eq_false n
  have h1 : bad sh = true := List.any_eq_true.mpr ⟨ys,hy,by simp [ok,nd,four]⟩
  have h2 : table36.any bad = true := List.any_eq_true.mpr ⟨sh,hs,h1⟩
  exact Bool.false_ne_true (tested.symm.trans h2)

#print axioms two_shapes
end CurvedJ3.AuditHexFive
