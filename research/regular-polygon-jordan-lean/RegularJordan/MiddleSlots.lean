import RegularJordan.PolyRetainedArc

/-! Identification of the removed and surviving physical slots in an actual
finite marked subdivision of an owner's Jordan circle. The cut set is
exactly the true endpoints of the disjoint closed middle arcs. No slot order
or correspondence is assumed. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.MiddleSlots
open Set Schoenflies CurvedJ3.PolyReplace

variable {J E : Type*}
def marks (l r : J → Plane) : Set Plane := range l ∪ range r

theorem marks_finite [Finite J] (l r : J → Plane) : (marks l r).Finite :=
  (finite_range _).union (finite_range _)

theorem marks_spec {l r : J → Plane} {x : Plane} :
    x∈marks l r ↔ ∃ j,x=l j ∨ x=r j := by
  simp only [marks,mem_union,mem_range]
  constructor
  · rintro (⟨j,h⟩|⟨j,h⟩)
    · exact ⟨j,Or.inl h.symm⟩
    · exact ⟨j,Or.inr h.symm⟩
  · rintro ⟨j,h|h⟩
    · exact Or.inl ⟨j,h.symm⟩
    · exact Or.inr ⟨j,h.symm⟩

theorem open_middle_unmarked {mid : J → Set Plane} {l r : J → Plane}
    (am : ∀ j,IsArcBetween (mid j) (l j) (r j))
    (apart : ∀ i j,i≠j → Disjoint (mid i) (mid j)) (j : J) :
    Disjoint ((mid j) \ {l j,r j}) (marks l r) := by
  apply disjoint_left.mpr
  rintro x ⟨hx,nonend⟩ hm
  obtain ⟨k,hk⟩ := marks_spec.mp hm
  by_cases eq : j=k
  · subst k
    exact nonend (by simpa only [mem_insert_iff,mem_singleton_iff] using hk)
  · rcases hk with e|e
    · exact disjoint_left.mp (apart _ _ eq) hx (e ▸ (am k).left_mem)
    · exact disjoint_left.mp (apart _ _ eq) hx (e ▸ (am k).right_mem)

/-- Without adding a cutpoint, each given closed middle is exactly one
existing geometric subdivision edge. This is equality of real carrier
sets, not equality of endpoint coordinates alone. -/
theorem middle_edge {C : Set Plane} (curve : IsJordanCurve C)
    {mid : J → Set Plane} {l r : J → Plane}
    (am : ∀ j,IsArcBetween (mid j) (l j) (r j)) (nonzero : ∀ j,l j≠r j)
    (subm : ∀ j,mid j⊆C) (apart : ∀ i j,i≠j → Disjoint (mid i) (mid j))
    {ed : E → Set Plane} {s t : E → Plane} (ae : ∀ i, IsArcBetween (ed i) (s i) (t i))
    (nd : ∀ i, s i≠t i) (sube : ∀ i,ed i⊆C) (cover : ∀ x∈C,∃ i,x∈ed i)
    (separate : ∀ i k,i≠k → Disjoint (ed i \ {s i,t i}) (ed k))
    (trim : ∀ i,Disjoint (ed i \ {s i,t i}) (marks l r))
    (ends : ∀ i,s i∈marks l r ∧ t i∈marks l r) (j : J) :
    ∃! i,ed i=mid j := by
  have unmarked := open_middle_unmarked am apart j
  obtain ⟨x,hx⟩ := (am j).isConnected_diff.nonempty
  obtain ⟨i,hi⟩ := cover _ (subm j hx.1)
  have pairs (i : E) : ({s i,t i}:Set Plane) ⊆ marks l r := by
    rintro y (rfl|h)
    · exact (ends i).1
    · exact h ▸ (ends i).2
  have mPair : ({l j,r j}:Set Plane) ⊆ marks l r := by
    rintro y (rfl|h)
    · exact marks_spec.mpr ⟨j,Or.inl rfl⟩
    · exact marks_spec.mpr ⟨j,Or.inr h⟩
  have xie : x∈ed i \ {s i,t i} :=
    ⟨hi,fun y => disjoint_left.mp unmarked hx (pairs _ y)⟩
  have first := absorb_retained_subarc curve (ae i) (nd i) (sube i)
    (am j).isPreconnected_diff (sdiff_subset.trans (subm j))
    (unmarked.mono_right (pairs _)) hx hi
  have second := absorb_retained_subarc curve (am j) (nonzero j) (subm j)
    (ae i).isPreconnected_diff (sdiff_subset.trans (sube i))
    ((trim i).mono_right mPair) xie hx.1
  have eq : ed i=mid j := Subset.antisymm
    ((retained_closure_open (ae i)) ▸ closure_minimal second (am j).isArc.isClosed)
    ((retained_closure_open (am j)) ▸ closure_minimal first (ae i).isArc.isClosed)
  refine ⟨i,eq,fun k hk => ?_⟩
  by_contra different
  exact disjoint_left.mp (separate _ _ (Ne.symm different)) xie (hk.symm ▸ hx.1)

/-- Every marked point belongs to exactly one removed closed edge. -/
theorem unique_middle_at {mid : J → Set Plane} {l r : J → Plane}
    (am : ∀ j,IsArcBetween (mid j) (l j) (r j))
    (apart : ∀ i j,i≠j → Disjoint (mid i) (mid j)) {x : Plane} (hx : x∈marks l r) :
    ∃! j,x∈mid j := by
  obtain ⟨k,h⟩ := marks_spec.mp hx
  have hk : x∈mid k := h.elim (fun z => z ▸ (am k).left_mem) (fun z => z ▸ (am k).right_mem)
  refine ⟨k,hk,fun j hj => ?_⟩
  by_contra h
  exact disjoint_left.mp (apart _ _ h) hj hk

/-- The other of the two actual arcs at a mark is unique; for one middle
the same residual slot can occur at its two different endpoints. -/
theorem unique_survivor {x : Plane} (ed : E → Set Plane) (removed : E → Prop)
    (two : ∃ i j,i≠j ∧ ∀ k,x∈ed k ↔ k=i ∨ k=j)
    (one : ∃! k,x∈ed k ∧ removed k) :
    ∃! k,x∈ed k ∧ ¬removed k := by
  obtain ⟨i,j,ne,atx⟩ := two
  obtain ⟨k,⟨hk,hr⟩,uniq⟩ := one
  have hi := (atx i).2 (Or.inl rfl)
  have hj := (atx j).2 (Or.inr rfl)
  rcases (atx k).1 hk with eq|eq
  · subst k
    refine ⟨j,⟨hj,fun h => ne (uniq _ ⟨hj,h⟩).symm⟩,fun a ha => ?_⟩
    exact ((atx a).1 ha.1).resolve_left (fun q => ha.2 (q ▸ hr))
  · subst k
    refine ⟨i,⟨hi,fun h => ne (uniq _ ⟨hi,h⟩)⟩,fun a ha => ?_⟩
    exact ((atx a).1 ha.1).resolve_right (fun q => ha.2 (q ▸ hr))

#print axioms middle_edge
#print axioms unique_survivor
end RegularJordan.MiddleSlots
