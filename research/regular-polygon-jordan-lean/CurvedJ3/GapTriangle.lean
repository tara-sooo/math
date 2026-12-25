import CurvedJ3.GapReordered
import CurvedJ3.GapLongIndex
import CurvedJ3.GapLayoutBounds

/-! A common finite-geometric bridge for both remaining triangle pairs.
All three changed finite search conditions are produced from an arbitrarily
ordered actual band matching. The only numerical indexing convention is
that the three true initial-vertex numbers are 0,s,s+t and the target follows
the source in the concatenation of the finite cap words. -/
namespace CurvedJ3.GapTriangle
open AuditGap AuditPort GapMachine GapMasks GapGeometry GapLeafDisk GapLeafRows GapLong GapLongIndex GapLayoutBounds

private theorem joined0 (s t : Nat) : List.range' 0 s++List.range' s t=List.range' 0 (s+t) := by
  simpa using (List.range'_append_1 (s:=0) (m:=s) (n:=t))

private theorem all_occurrences {a b : List Nat} {s t u : Nat} (H : TipOrder a s t u) :
    List.range' 0 s++List.range' s t++List.range' (s+t) u++List.range' a.length b.length=
    List.range (a.length+b.length) := by rw [joined0,joined0,←H.len,joined0,List.range_eq_range']

private theorem tip_start {a : List Nat} {s t u : Nat} (H : TipOrder a s t u) : tipStart a=true := by
  have l : 0<a.length := by have := H.hs; have := H.len; omega
  have h := (H.positions 0 l).2 (Or.inl rfl)
  cases a <;> simpa [tipStart,tip,digit] using h

theorem actual_triangle {sh : List Shape} {ys : List Occupancy} {a b : List Nat} {s t u : Nat}
    (H : TipOrder a s t u) {P : List (Nat×Nat)} (cover : (pairEnds P).Perm (List.range (a.length+b.length)))
    (cap : (∀ p∈P,p.1<a.length ↔ p.2<a.length) → (layout 3 sh ys a b).bothNeg=true)
    (walks : DiskWalks (layout 3 sh ys a b) P) (E : Lengths (layout 3 sh ys a b) P)
    (B₀ : Block E.len E.A (List.range' 0 s)) (B₁ : Block E.len E.A (List.range' s t))
    (B₂ : Block E.len E.A (List.range' (s+t) u)) (short : ∀ j∈List.range' a.length b.length,E.len j<E.A)
    (colors : ∀ p∈P, SameColors (entry a b p.1) (entry a b p.2))
    (actualSizes : source ys=a.length) :
    longTest ys (P.countP (fun p => (p.1<a.length)!=(p.2<a.length)))=true ∧
    signature true a=signature false b ∧ joinedTest 3 sh ys a b=true := by
  have lim := all_occurrences (b:=b) H
  have whole : (pairEnds P).Perm (List.range' 0 s++List.range' s t++List.range' (s+t) u++List.range' a.length b.length) := lim ▸ cover
  have bound : 3≤a.length := by have := H.hs; have := H.ht; have := H.hu; have := H.len; omega
  have W : ∀ p∈P,ValidPair (layout 3 sh ys a b) p := by
    intro p hp; exact valid_of_endpoints (tip_start H) (by decide) bound (in_bounds cover p hp).1 (in_bounds cover p hp).2
  have K : ∀ p∈P, (strongLayout 3 sh ys a b).keys[p.1]?.getD 0=(strongLayout 3 sh ys a b).keys[p.2]?.getD 0 := by
    intro p hp; obtain ⟨z,v⟩ := in_bounds cover p hp
    exact strong_matched_key H B₀ B₁ B₂ short whole (fun o h => E.paired o.1 o.2 h) hp z v (colors _ hp)
  refine ⟨?_,GapReordered.fast_of_actual_pairs cover K cap W walks E⟩
  apply physical_long_test _ _ _ _ B₀ B₁ B₂ (fun i => decide (i<a.length)) P whole
  · intro i hi
    rw [joined0,joined0,←H.len] at hi
    simpa [List.mem_range'_1] using hi
  · intro i hi
    have p := List.mem_range'_1.1 hi
    exact ⟨by simp [Nat.not_lt_of_ge p.1],short _ hi⟩
  · exact fun p hp => E.paired p.1 p.2 hp
  · simpa [H.len] using actualSizes
end CurvedJ3.GapTriangle
