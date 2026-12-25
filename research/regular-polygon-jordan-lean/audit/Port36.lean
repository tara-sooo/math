import audit.Port46

/-! A kernel-sized compression of the seven triangle--hexagon negative
ledgers. Only three endpoint situations remain. Exact frontiers and
area comparisons are independent geometric obligations. -/
namespace CurvedJ3.AuditPort

def table36 : List (List Shape) := [
  [S 0 0 2 true, S 0 3 0, S 0 3 0, S 3 0 1],
  [S 0 0 2 true, S 0 3 0, S 1 2 1, S 2 1 0],
  [S 0 3 0, S 0 3 0, S 3 0 1 true],
  [S 0 3 0, S 0 3 0 true, S 3 0 1],
  [S 0 3 0, S 1 2 1, S 2 1 0 true],
  [S 0 3 0, S 1 2 1 true, S 2 1 0],
  [S 0 3 0 true, S 1 2 1, S 2 1 0]]

/-- If zero full-side cuts occur on the triangle its three unsplit longer
sides would have to pair among themselves. With exactly one cut two whole
sides pair and only the two remaining intervals can cross. -/
def longTest (ys : List Occupancy) (c : Nat) : Bool :=
  3 < source ys && (source ys != 4 || c ≤ 2)

def exceptional36 : List Occupancy :=
  [⟨2,0,true⟩, ⟨0,3,false⟩, ⟨2,2,false⟩, ⟨2,1,false⟩]

def rem36 (ys : List Occupancy) (c : Nat) : Bool :=
  (source ys == 4 && c == 2) ||
  (source ys == 5 && target ys == 7 && c == 3) ||
  (ys == exceptional36 && c == 2)

private def counter (sh : List Shape) : Bool :=
  (allocations sh).any fun ys =>
    (List.range (min (source ys) (target ys)+1)).any fun c =>
       portTest ys c && longTest ys c && !rem36 ys c

private theorem checked36 : table36.any counter = false := by rfl

theorem short_list_36 {sh : List Shape} {ys : List Occupancy} {c : Nat}
    (hs : sh ∈ table36) (ha : List.Forall₂
      (fun x y => ∃ u ≤ x.w, split x u = y) sh ys)
    (hc : c ≤ min (source ys) (target ys))
    (hp : portTest ys c = true) (hl : longTest ys c = true) :
    source ys = 4 ∧ c = 2 ∨
    source ys = 5 ∧ target ys = 7 ∧ c = 3 ∨
    ys = exceptional36 ∧ c = 2 := by
  have hr : rem36 ys c = true := by
    by_contra h
    have h₁ : (List.range (min (source ys) (target ys)+1)).any
        (fun i => portTest ys i && longTest ys i && !rem36 ys i) = true := by
      apply List.any_eq_true.mpr
      refine ⟨c,List.mem_range.mpr (by omega),?_⟩
      cases e : rem36 ys c <;> simp_all
    have h₂ : counter sh = true := List.any_eq_true.mpr ⟨ys,allocations_complete ha,h₁⟩
    have h₃ : table36.any counter = true := List.any_eq_true.mpr ⟨sh,hs,h₂⟩
    rw [checked36] at h₃
    contradiction
  simpa [rem36,or_assoc,and_assoc] using hr

#print axioms short_list_36
end CurvedJ3.AuditPort
