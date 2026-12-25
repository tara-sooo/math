import audit.GapTrace

namespace CurvedJ3.AuditGap
open AuditPort

def pairEnds (ps : List (Nat × Nat)) := ps.flatMap (fun p => [p.1,p.2])

/-- Every remaining occurrence is consumed exactly once (as one endpoint
of a chosen matched pair); the pair order is not fixed in advance. -/
theorem trace_uses_each {L : Layout} {xs : List Nat} {ps qs : List (Nat×Nat)}
    (h : Trace L xs ps qs) :
    ∃ fresh, qs=fresh++ps ∧ (pairEnds fresh).Perm xs := by
  induction h with
  | done ps => exact ⟨[],rfl,.refl _⟩
  | @step i j is ys ps qs hp hk hn ih =>
    obtain ⟨fresh,e,p⟩ := ih
    refine ⟨fresh++[(i,j)],by simpa [List.append_assoc] using e,?_⟩
    have hj := perm_of_removal hp
    have h₁ : ((pairEnds fresh)++[i,j]).Perm (i::j::ys) :=
      (List.perm_append_comm).trans ((p.cons j).cons i)
    simpa [pairEnds] using h₁.trans (hj.cons i).symm

private theorem pairEnds_length (es : List (Nat×Nat)) : (pairEnds es).length = 2*es.length := by
  induction es with
  | nil => rfl
  | cons p ps ih =>
    change Nat.succ (Nat.succ (pairEnds ps).length) = 2 * (ps.length+1)
    omega

theorem trace_even {L : Layout} {xs : List Nat} {ps qs : List (Nat×Nat)}
    (h : Trace L xs ps qs) : xs.length % 2 = 0 := by
  obtain ⟨e,_,p⟩ := trace_uses_each h
  have ev := pairEnds_length e
  have q := p.length_eq
  omega

private theorem array_index_list (L : Layout) (hk : L.keys.size = L.k) :
  L.keys.toList = (List.range L.k).map (fun i => L.keys[i]?.getD 0) := by
  apply List.ext_getElem
  · simp [hk]
  · intro i hi hj
    have h : i<L.keys.size := by simpa using hi
    simp [List.getElem_range,h]

private theorem array_key_xor {L : Layout} {ps qs : List (Nat×Nat)}
    (hk : L.keys.size=L.k) (ht : Trace L (List.range L.k) ps qs) :
    L.keys.foldl (fun a i => a ^^^ mask i) 0 = 0 := by
  have h := trace_key_parity ht 0
  rw [← Array.foldl_toList, array_index_list L hk, List.foldl_map]
  exact h

theorem potential_of_trace {m : Nat} {sh : List Shape} {ys : List Occupancy}
    {a b : List Nat} {ps : List (Nat×Nat)}
    (ht : Trace (layout m sh ys a b) (List.range (a.length+b.length)) [] ps)
    (hl : leaf (layout m sh ys a b) ps = true) :
    potential m sh ys a b = true := by
  let L := layout m sh ys a b
  have keysize : L.keys.size=L.k := by simp [L,layout]
  have tt : Trace L (List.range L.k) [] ps := ht
  have h : (List.range L.k).length ≤ 2*(L.k/2) := by
    have h' := trace_even tt
    simp only [List.length_range] at h' ⊢
    omega
  have hx := array_key_xor keysize tt
  have hh := search_complete tt h hl
  change (if L.keys.foldl (fun a i => a ^^^ mask i) 0 != 0 then false else
     pairSearch L (L.k/2) (List.range L.k) []) = true
  simpa [hx] using hh

theorem admitted_if_real_bands {sh : List Shape} {ys : List Occupancy}
    {a b : List Nat} {ps : List (Nat×Nat)} {c : Nat}
    (ha : List.Forall₂ (fun x y => ∃ u ≤ x.w, split x u=y) sh ys)
    (hca : a ∈ capWords (quotas sh ys true)) (hcb : b ∈ capWords (quotas sh ys false))
    (hc : c ≤ min (source ys) (target ys)) (hp : portTest ys c = true)
    (hlt : longTest ys c = true)
    (ht : Trace (layout 3 sh ys a b) (List.range (a.length+b.length)) [] ps)
    (hl : leaf (layout 3 sh ys a b) ps = true) : possible34 sh = true := by
  apply List.any_eq_true.mpr
  refine ⟨ys,allocations_complete ha,?_⟩
  have hOn : (List.range (min (source ys) (target ys)+1)).any
      (fun d => portTest ys d && longTest ys d) = true := by
    apply List.any_eq_true.mpr
    exact ⟨c,List.mem_range.mpr (by omega),by simp [hp,hlt]⟩
  simp only [possibleAt,hOn,Bool.not_true,Bool.false_eq_true,if_false]
  exact List.any_eq_true.mpr ⟨a,hca,List.any_eq_true.mpr ⟨b,hcb,potential_of_trace ht hl⟩⟩

#print axioms admitted_if_real_bands
end CurvedJ3.AuditGap
