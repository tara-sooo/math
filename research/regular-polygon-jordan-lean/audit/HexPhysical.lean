import audit.HexDecision
import audit.HexThreshold
import CurvedJ3.GapTerminal

/-! All seven triangle--hexagon negative ledgers contradict the real
return-band data on reindexed caps. The threshold is derived from lengths
and the actual numbered source rows, not from a postulated numerical
exclusion for source size four. The further extraction of this cap/length
data for every Jordan dissection is a distinct upstream construction. -/
namespace CurvedJ3.AuditHexTerminal
open AuditGap AuditPort GapLongIndex GapLong GapLeafDisk GapLeafRows GapCensusGuard GapTriangle

private theorem ranges_join (s t : Nat) :
    List.range' 0 s++List.range' s t=List.range' 0 (s+t) := by
  simpa only [Nat.zero_add] using List.range'_append_1 (s:=0) (m:=s) (n:=t)

theorem actual_hex_negative {sh : List Shape} {ys : List Occupancy} {a b : List Nat} {s t u : Nat}
    (hs : sh∈table36) (ha : List.Forall₂ (fun x y => ∃ z≤x.w,split x z=y) sh ys)
    (wa : a∈capWords (quotas sh ys true)) (wb : b∈capWords (quotas sh ys false))
    (ca : canonical a=true) (cb : canonical b=true) (H : TipOrder a s t u)
    {P : List (Nat×Nat)} (cover : (pairEnds P).Perm (List.range (a.length+b.length)))
    (countBound : P.countP (cross a.length)≤min (source ys) (target ys))
    (port : portTest ys (P.countP (cross a.length))=true)
    (walks : DiskWalks (layout 3 sh ys a b) P) (E : Lengths (layout 3 sh ys a b) P)
    (B₀ : Block E.len E.A (List.range' 0 s)) (B₁ : Block E.len E.A (List.range' s t))
    (B₂ : Block E.len E.A (List.range' (s+t) u)) (nonneg : 0≤E.B) (scale : 2*E.B<E.A)
    (bounded : ∀ j∈List.range' a.length b.length,E.len j≤E.B)
    (colors : ∀ p∈P, SameColors (entry a b p.1) (entry a b p.2))
    (actualS : source ys=a.length) : False := by
  let src := fun i : Nat => decide (i<a.length)
  have lhs : List.range' 0 s++List.range' s t++List.range' (s+t) u=List.range' 0 a.length := by
    rw [ranges_join,ranges_join,←H.len]
  have cov : (pairEnds P).Perm (List.range' 0 s++List.range' s t++List.range' (s+t) u++
      List.range' a.length b.length) := by rw [lhs,ranges_join,←List.range_eq_range']; exact cover
  have home : ∀ i∈List.range' 0 s++List.range' s t++List.range' (s+t) u,src i=true := by
    rw [lhs]
    intro i hi
    simpa only [src,decide_eq_true_eq] using ((List.mem_range'_1.mp hi).2.trans_eq (Nat.zero_add _))
  have away : ∀ i∈List.range' a.length b.length,src i=false ∧ E.len i≤E.B := by
    intro i hi
    exact ⟨decide_eq_false (Nat.not_lt_of_ge (List.mem_range'_1.mp hi).1),bounded i hi⟩
  have lt : E.B<E.A := by linarith
  obtain ⟨lg,sig,jt⟩:=actual_triangle H cover (cap_guard port) walks E B₀ B₁ B₂
    (fun j hj => (bounded j hj).trans_lt lt) colors actualS
  apply negative36 hs ha countBound port lg _ wa wb ca cb sig jt
  intro four
  apply four_triangle_intervals_cross_at_most_one nonneg scale _ _ _ _ B₀.nonempty
    B₁.nonempty B₂.nonempty B₀.sum B₁.sum B₂.sum _ src P cov home away
    (fun p hp => E.paired p.1 p.2 hp)
  simp only [List.length_range']
  have hl := H.len
  omega

#print axioms actual_hex_negative
end CurvedJ3.AuditHexTerminal
