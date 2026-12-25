import CurvedJ3.GapTriangle
import CurvedJ3.GapCensusGuard
import audit.GapExclude

/-! A verified finite sheet contradicts the actual data of either triangle
case. `Excludes` is exactly the small computational lemma produced per
sheet by the independent audit; it is not a geometric axiom. -/
namespace CurvedJ3.GapTerminal
open AuditGap AuditPort GapLongIndex GapLong GapLeafDisk GapLeafRows GapCensusGuard GapTriangle

theorem impossible_on_sheet {sh : List Shape} {ys : List Occupancy} {a b : List Nat} {s t u : Nat}
    (checked : Excludes sh ys)
    (wa : a∈capWords (quotas sh ys true)) (wb : b∈capWords (quotas sh ys false))
    (ca : canonical a=true) (cb : canonical b=true) (H : TipOrder a s t u)
    {P : List (Nat×Nat)} (cover : (pairEnds P).Perm (List.range (a.length+b.length)))
    (port : portTest ys (P.countP (cross a.length))=true)
    (walks : DiskWalks (layout 3 sh ys a b) P) (E : Lengths (layout 3 sh ys a b) P)
    (B₀ : Block E.len E.A (List.range' 0 s)) (B₁ : Block E.len E.A (List.range' s t))
    (B₂ : Block E.len E.A (List.range' (s+t) u)) (short : ∀ j∈List.range' a.length b.length,E.len j<E.A)
    (colors : ∀ p∈P, SameColors (entry a b p.1) (entry a b p.2))
    (actualS : source ys=a.length) (actualT : target ys=b.length) : False := by
  obtain ⟨lg,sig,join⟩ := actual_triangle H cover (cap_guard port) walks E B₀ B₁ B₂ short colors actualS
  exact checked (allowed_from_ports_and_long cover actualS actualT port lg) wa wb ca cb sig join

#print axioms impossible_on_sheet
end CurvedJ3.GapTerminal
