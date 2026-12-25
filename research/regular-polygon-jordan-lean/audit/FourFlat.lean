import audit.MarkedFlatBound
import audit.SplitSource

/-! A uniform deletion of the high-cardinality triangle--square cap sheets.
All occurrences and mates in the statement have actual identifiers. -/
namespace CurvedJ3.AuditGap
variable {G : Type*} [AddCommMonoid G] [PartialOrder G] [IsOrderedAddMonoid G]

theorem four_source_unique_target_flat {S T C R : Type*} (a b c : List S)
    (ha : a≠[]) (hb : b≠[]) (hc : c≠[]) (nd : ∀ r∈[a,b,c], r.Nodup)
    (four : a.length+b.length+c.length=4) (cross : S→Bool)
    (two : (a++b++c).countP cross=2) (first last : S→C) (tcolor : C)
    (start : ∀ r∈[a,b,c], ∀ x xs, r=x::xs → first x=tcolor)
    (finish : ∀ r∈[a,b,c], ∀ xs x, r=xs++[x] → last x=tcolor)
    (next : T ≃ T) (col : T→C) (row : T→R) (flat : T)
    (only : ∀ x, col x=tcolor → x=flat) (norise : row (next.symm flat)=row flat)
    (mate : S→T) (inj : ∀ {x y}, cross x=true → cross y=true → mate x=mate y → x=y)
    (colorMatch : ∀ x, cross x=true → ∀ k,
      first x=k ∨ last x=k → col (mate x)=k ∨ col (next (mate x))=k)
    (srclen : S→G) (tgtlen : T→G) (A M : G) (gt : M<A)
    (srcMass : ∀ r∈[a,b,c], (r.map srclen).sum=A)
    (matchlen : ∀ x, cross x=true → srclen x=tgtlen (mate x))
    (nonneg : ∀ i, 0≤tgtlen i) (cap : ∀ i, tgtlen i≤M)
    (segs : R→List T) (onrow : ∀ x, x∈segs (row x))
    (tgtMass : ∀ r, ((segs r).map tgtlen).sum=M) : False := by
  have singleton : ∀ r∈[a,b,c], r.length=1 → r.countP cross=0 := by
    intro r hr h
    obtain ⟨x,rfl⟩:=List.length_eq_one_iff.mp h
    have e : srclen x = A := by simpa using srcMass [x] hr
    cases hx : cross x with
    | false => simp [hx]
    | true =>
      have bnd : A ≤ M := calc
        A = srclen x := e.symm
        _ = tgtlen (mate x) := matchlen x hx
        _ ≤ M := cap (mate x)
      exact (not_le_of_gt gt bnd).elim
  obtain ⟨r,hr,i,j,rfl,ci,cj⟩ :=
    two_cross_fill_one_side a b c ha hb hc four cross two singleton
  have ij : i≠j := by simpa using nd [i,j] hr
  have xi := colorMatch i ci tcolor (Or.inl (start [i,j] hr i [j] rfl))
  have xj := colorMatch j cj tcolor (Or.inr (finish [i,j] hr [i] j rfl))
  have sm : srclen i + srclen j = A := by simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using srcMass [i,j] hr
  have full : tgtlen (mate i) + tgtlen (mate j) = A :=
    (congrArg₂ (·+·) (matchlen i ci).symm (matchlen j cj).symm).trans sm
  exact no_full_side_to_one_flat next col row tcolor flat only norise
    segs onrow tgtlen nonneg tgtMass gt (fun h => ij (inj ci cj h)) xi xj full

#print axioms four_source_unique_target_flat
end CurvedJ3.AuditGap
