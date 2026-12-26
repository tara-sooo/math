import audit.Square34.Complete
import CurvedJ3.GapTerminal

/-! The physical numbered square/triangle interface following all nine
possible negative shapes. No sheet certificate or executable check is a
premise. Actual labelled cap paths, lengths and source/target counts
remain inputs to this endpoint, not properties of an arbitrary raw list. -/
namespace CurvedJ3.AuditSquareTerminal
open AuditGap AuditPort GapLongIndex GapLong GapLeafDisk GapLeafRows GapCensusGuard
theorem actual_square_negative {sh : List Shape} {ys : List Occupancy} {a b : List Nat} {s t u : Nat}
    (shape : sh∈table34)
    (allocation : List.Forall₂ (fun x y => ∃ z≤x.w,split x z=y) sh ys)
    (wa : a∈capWords (quotas sh ys true)) (wb : b∈capWords (quotas sh ys false))
    (ca : canonical a=true) (cb : canonical b=true) (H : TipOrder a s t u)
    {P : List (Nat×Nat)} (cover : (pairEnds P).Perm (List.range (a.length+b.length)))
    (port : portTest ys (P.countP (cross a.length))=true)
    (walks : DiskWalks (layout 3 sh ys a b) P) (E : Lengths (layout 3 sh ys a b) P)
    (B₀ : Block E.len E.A (List.range' 0 s)) (B₁ : Block E.len E.A (List.range' s t))
    (B₂ : Block E.len E.A (List.range' (s+t) u)) (short : ∀ j∈List.range' a.length b.length,E.len j<E.A)
    (colors : ∀ p∈P, SameColors (entry a b p.1) (entry a b p.2))
    (actualS : source ys=a.length) (actualT : target ys=b.length) : False := by
  exact GapTerminal.impossible_on_sheet
    (AuditSheets34.all_excluded34 shape (allocations_complete allocation))
    wa wb ca cb H cover port walks E B₀ B₁ B₂ short colors actualS actualT

#print axioms actual_square_negative
end CurvedJ3.AuditSquareTerminal
