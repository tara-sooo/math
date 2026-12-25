import CurvedJ3.GapLongIndex
import CurvedJ3.GapReordered

/-! Relate the cap-only port theorem to the two fast-census scalar guards.
`portTest` is available from `RimAssembly.physical_ports`. In particular,
the no-cross negative-colour guard is *not* a separate geometric premise. -/
namespace CurvedJ3.GapCensusGuard
open AuditGap AuditPort

def cross (l : Nat) (p : Nat×Nat) := (p.1<l)!=(p.2<l)

private theorem ends_bound (left : Nat→Bool) (P : List (Nat×Nat)) :
    P.countP (fun p => left p.1 != left p.2) ≤ (pairEnds P).countP left ∧
    P.countP (fun p => left p.1 != left p.2) ≤ (pairEnds P).countP (fun i => !left i) := by
  induction P with
  | nil => simp [pairEnds]
  | cons p ps ih =>
    change _ ≤ (p.1::p.2::pairEnds ps).countP left ∧ _ ≤ (p.1::p.2::pairEnds ps).countP (fun i => !left i)
    cases h:left p.1 <;> cases j:left p.2 <;> simp [List.countP_cons,h,j] <;> omega

private theorem counts {s t : Nat} {P : List (Nat×Nat)} (cover : (pairEnds P).Perm (List.range (s+t))) :
    P.countP (cross s)≤min s t := by
  let left := fun i : Nat => decide (i<s)
  have eqr : List.range (s+t)=List.range s++List.range' s t := by
    simpa [List.range_eq_range'] using (List.range'_append_1 (s:=0) (m:=s) (n:=t)).symm
  have ll : (List.range s).countP left = (List.range s).length := List.countP_eq_length.2 (fun i hi => by simpa [left] using List.mem_range.mp hi)
  have lr : (List.range' s t).countP left = 0 := List.countP_eq_zero.2 (fun i hi => by simpa [left] using Nat.not_lt_of_ge (List.mem_range'_1.1 hi).1)
  have rl : (List.range s).countP (fun i => !left i) = 0 := List.countP_eq_zero.2 (fun i hi => by simp [left,List.mem_range.mp hi])
  have rr : (List.range' s t).countP (fun i => !left i)=(List.range' s t).length :=
    List.countP_eq_length.2 (fun i hi => by simp [left,Nat.not_lt_of_ge (List.mem_range'_1.1 hi).1])
  have hl:=cover.countP_eq left; have hr:=cover.countP_eq (fun i=> !left i)
  rw [eqr,List.countP_append,ll,lr] at hl
  rw [eqr,List.countP_append,rl,rr] at hr
  obtain ⟨x,y⟩:=ends_bound left P
  change _ ≤ _ at x
  have cc : cross s = (fun p => left p.1 != left p.2) := by funext p; rfl
  rw [cc]
  apply Nat.le_min.mpr; constructor
  · simpa [hl] using x
  · simpa [hr] using y

/-- No extra negative-crossing premise beyond the already derived port
predicate for the actual number of cross-cap bands. -/
theorem cap_guard {a b : List Nat} {P : List (Nat×Nat)} {m sh ys}
    (hport : portTest ys (P.countP (cross a.length))=true)
    (noCross : ∀p∈P,p.1<a.length ↔ p.2<a.length) : (layout m sh ys a b).bothNeg=true := by
  have cz : P.countP (cross a.length)=0 := List.countP_eq_zero.2 (fun p hp => by
    simpa [cross] using noCross p hp)
  rw [cz] at hport
  simp only [portTest,Bool.and_eq_true_iff] at hport
  have hboth : (eligible ys).any Occupancy.negative=true ∧ (eligible ys).all Occupancy.negative=true := by simpa using hport.1.2
  have mixedNeg := hboth.1
  obtain ⟨y,hy,hn⟩:=List.any_eq_true.mp mixedNeg
  obtain ⟨hmem,hm⟩:=List.mem_filter.mp hy
  exact List.any_eq_true.mpr ⟨y,hmem,by simp [hn,hm]⟩

theorem allowed_from_ports_and_long {a b : List Nat} {P : List (Nat×Nat)} {ys : List Occupancy}
    (cover : (pairEnds P).Perm (List.range (a.length+b.length))) (aS : source ys=a.length) (bT : target ys=b.length)
    (p : portTest ys (P.countP (cross a.length))=true) (l : longTest ys (P.countP (cross a.length))=true) :
    AuditGap.allowed ys=true := by
  apply List.any_eq_true.mpr
  refine ⟨P.countP (cross a.length),List.mem_range.mpr ?_,by simp [p,l]⟩
  rw [aS,bT]; exact Nat.lt_succ_of_le (counts cover)
end CurvedJ3.GapCensusGuard
