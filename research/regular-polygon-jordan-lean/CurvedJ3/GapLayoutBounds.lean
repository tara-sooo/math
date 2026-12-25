import CurvedJ3.GapMasks
import audit.GapFast

/-! Numeric occurrences are valid automatically in the cap checker constructed
from two actual words. Neither the successor bound nor a purported upper
bound on any recorded edge number has to be supplied by geometry. -/
namespace CurvedJ3.GapLayoutBounds
open AuditGap GapMachine GapMasks

private theorem row_count (r : Nat) (xs : List Nat) : (rowNumbers r xs).length=xs.length := by
  induction xs generalizing r with
  | nil => rfl
  | cons i xs ih => simp [rowNumbers,ih]

private theorem row_range {r u : Nat} {xs : List Nat} (hu : u∈rowNumbers r xs) : r≤u ∧ u≤r+xs.length := by
  induction xs generalizing r with
  | nil => simp [rowNumbers] at hu
  | cons i xs ih =>
    rcases List.mem_cons.mp hu with h|h
    · simp [h]; omega
    · obtain ⟨l,k⟩:=ih h; simp; omega

private theorem row_start {a : List Nat} (tip : tipStart a=true) {u : Nat} (hu:u∈rowNumbers 0 a) : 1≤u := by
  cases a with
  | nil => simp [rowNumbers] at hu
  | cons i is =>
    have ht : i%2=1 := by simpa [tipStart] using tip
    rcases List.mem_cons.mp hu with h|h
    · simp [h,ht]
    · simpa [ht] using (row_range h).1

private theorem idx_rw {m : Nat} {sh ys} {a b : List Nat} (ht : tipStart a=true)
    (hm : 1≤m) (hl : m≤a.length) {i : Nat} (hi : i<a.length+b.length) :
    1≤row (layout m sh ys a b) i ∧ row (layout m sh ys a b) i≤a.length+b.length := by
  let C := rowNumbers 0 a++rowNumbers m b
  have hsize : i<C.length := by simpa [C,row_count] using hi
  have hval : row (layout m sh ys a b) i=C[i] := by
    change C.toArray[i]?.getD 0 = C[i]
    rw [List.getElem?_toArray,getElem?_pos C i hsize]; rfl
  rw [hval]
  have inside : C[i]∈C := List.getElem_mem _
  rcases List.mem_append.mp inside with left|right
  · have h := (row_range left).2
    exact ⟨row_start ht left,by omega⟩
  · obtain ⟨hx,hy⟩:=row_range right; omega

private theorem idx_next {m : Nat} {sh ys} {a b : List Nat} {i : Nat} (hi : i<a.length+b.length) :
    nx (layout m sh ys a b) i < a.length+b.length := by
  simp [layout,nx,hi]; split_ifs <;> omega

theorem valid_of_endpoints {m : Nat} {sh ys} {a b : List Nat} (ht : tipStart a=true)
    (hm : 1≤m) (hl : m≤a.length) {p : Nat×Nat} (hi : p.1<a.length+b.length) (hj : p.2<a.length+b.length) :
    ValidPair (layout m sh ys a b) p := by
  have ir := idx_rw (sh:=sh) (ys:=ys) ht hm hl hi
  have jr := idx_rw (sh:=sh) (ys:=ys) ht hm hl hj
  exact ⟨hi,hj,idx_next hi,idx_next hj,ir.1,jr.1,ir.2,jr.2⟩

theorem in_bounds {a b : List Nat} {P : List (Nat×Nat)}
    (cover : (pairEnds P).Perm (List.range (a.length+b.length))) (p : Nat×Nat) (hp : p∈P) :
    p.1<a.length+b.length ∧ p.2<a.length+b.length := by
  constructor
  · exact List.mem_range.mp (cover.mem_iff.1 (List.mem_flatMap.mpr ⟨p,hp,by simp⟩))
  · exact List.mem_range.mp (cover.mem_iff.1 (List.mem_flatMap.mpr ⟨p,hp,by simp⟩))
end CurvedJ3.GapLayoutBounds
