import audit.GapBridge

/-! One split source row in the four-interval case. Only list cardinalities
and the actual source endpoint of a crossing band are used. -/
namespace CurvedJ3.AuditGap

/-- Counts actual source stubs of cross-cap pairs, independent of the listed
direction of individual physical pairs. -/
theorem crossed_source_ends (ps : List (Nat×Nat)) (src : Nat→Bool) (mate : Nat→Nat)
    (h : ∀ p∈ps, mate p.1=p.2 ∧ mate p.2=p.1) :
    (pairEnds ps).countP (fun i => src i && !src (mate i)) =
      ps.countP (fun p => src p.1 != src p.2) := by
  induction ps with
  | nil => simp [pairEnds]
  | cons p ps ih =>
    obtain ⟨e₁,e₂⟩ := h p (by simp)
    have eq := ih (fun p hp => h p (by simp [hp]))
    change (p.1::p.2::pairEnds ps).countP _=_
    cases l : src p.1 <;> cases r : src p.2 <;> simp [e₁,e₂,l,r,eq]

/-- Three nonempty full source-side rows, four intervals in total, with two
crossings and no crossing on a singleton (=uncut) long side. The two
crossings exhaust the same complete source side. -/
theorem two_cross_fill_one_side {ι : Type*} (a b c : List ι)
    (pa : a≠[]) (pb : b≠[]) (pc : c≠[])
    (four : a.length+b.length+c.length=4) (cr : ι→Bool)
    (two : (a++b++c).countP cr=2)
    (uncut : ∀ r∈[a,b,c], r.length=1 → r.countP cr=0) :
    ∃ r∈[a,b,c], ∃ i j, r=[i,j] ∧ cr i=true ∧ cr j=true := by
  have ha:=List.length_pos_iff_ne_nil.mpr pa
  have hb:=List.length_pos_iff_ne_nil.mpr pb
  have hc:=List.length_pos_iff_ne_nil.mpr pc
  have na:=uncut a (by simp); have nb:=uncut b (by simp); have nc:=uncut c (by simp)
  simp only [List.countP_append] at two
  have produce (r : List ι) (hr : r∈[a,b,c]) (len : r.length=2) (ct : r.countP cr=2) :
      ∃ r∈[a,b,c], ∃ i j, r=[i,j] ∧ cr i=true ∧ cr j=true := by
    have all := List.countP_eq_length.mp (ct.trans len.symm)
    obtain ⟨i,j,e⟩ := List.length_eq_two.mp len
    exact ⟨r,hr,i,j,e,all i (by simp [e]),all j (by simp [e])⟩
  by_cases aa : a.length=2
  · exact produce a (by simp) aa (by have := nb (by omega); have := nc (by omega); omega)
  by_cases bb : b.length=2
  · exact produce b (by simp) bb (by have := na (by omega); have := nc (by omega); omega)
  · exact produce c (by simp) (by omega) (by have := na (by omega); have := nb (by omega); omega)

#print axioms crossed_source_ends
#print axioms two_cross_fill_one_side
end CurvedJ3.AuditGap
