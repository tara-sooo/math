import CurvedDudeney.Alpha.Local

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Alpha
open Set

/-- Any two actual pieces meeting at a point have that point on both
frontiers, even if the frontier has positive measure. -/
theorem common_point_frontier {D : Three} {c : Placement} {x : Plane}
    {i j : Fin 3} (hij : i ≠ j) (hi : x ∈ D.placed c i)
    (hj : x ∈ D.placed c j) : x ∈ frontier (D.placed c i) := by
  rw [(placedClosed D c i).frontier_eq]
  refine ⟨hi, ?_⟩
  intro h
  exact disjoint_left.mp
    (interior_disjoint_closed (jordanPieceTopology _ (placedJordan D c j)).2.2.2.1
      (placedDisjoint D c hij)) h hj

/-- At a nonmarked two-owner contact, all other pieces are locally absent,
and the two actual frontiers coincide on a whole ambient ball. -/
theorem ordinary_boundary_agreement {D : Three} {c : Placement} {x : Plane}
    {i j : Fin 3} (hij : i ≠ j) (hi : i ∈ actualOwners D c x)
    (hj : j ∈ actualOwners D c x) (hm : ¬ ActualMark D c x) :
    ∃ ρ : ℝ, 0 < ρ ∧
      frontier (D.placed c i) ∩ Metric.ball x ρ =
      frontier (D.placed c j) ∩ Metric.ball x ρ := by
  classical
  have hi' := (mem_actualOwners D c x i).mp hi
  have hj' := (mem_actualOwners D c x j).mp hj
  have hix := frontierPlacedSubset D c i hi'
  have hjx := frontierPlacedSubset D c j hj'
  have hI : x ∈ interior (outerRegion c) := by
    by_contra hn
    apply hm
    right
    left
    refine ⟨?_, ?_⟩
    · rw [(outerClosed D c).frontier_eq]
      exact ⟨placedSubset D c i hix, hn⟩
    · have hs : ({i,j} : Finset (Fin 3)) ⊆ actualOwners D c x := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact hi
        · exact hj
      have h := Finset.card_le_card hs
      simpa [hij] using h
  let U : Set Plane := interior (outerRegion c) ∩
    ⋂ k : {k : Fin 3 // k ≠ i ∧ k ≠ j}, (D.placed c k.val)ᶜ
  have hU : IsOpen U := isOpen_interior.inter
    (isOpen_iInter_of_finite fun k => (placedClosed D c k.val).isOpen_compl)
  have hxU : x ∈ U := by
    refine ⟨hI, mem_iInter.mpr fun k hk => ?_⟩
    have hk' := (mem_actualOwners D c x k.val).mpr
      (common_point_frontier k.property.1 hk hix)
    exact hm (actualMark_of_three_owners
      (three_owners_card hi hj hk' hij (Ne.symm k.property.1) (Ne.symm k.property.2)))
  have hcov : U ⊆ D.placed c i ∪ D.placed c j := by
    rintro y ⟨hy,hny⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp ((placedCover D c).ge (interior_subset hy))
    by_cases hki : k = i
    · subst k
      exact Or.inl hk
    by_cases hkj : k = j
    · subst k
      exact Or.inr hk
    exact False.elim ((mem_iInter.mp hny ⟨k,hki,hkj⟩) hk)
  have hforward (a b : Fin 3) (hab : a ≠ b)
      (hc : U ⊆ D.placed c a ∪ D.placed c b) :
      frontier (D.placed c a) ∩ U ⊆ frontier (D.placed c b) ∩ U := by
    rintro y ⟨hy,hyU⟩
    refine ⟨?_,hyU⟩
    have hya := frontierPlacedSubset D c a hy
    have hyb : y ∈ D.placed c b := by
      by_contra hn
      have hs : U ∩ (D.placed c b)ᶜ ⊆ D.placed c a := by
        rintro z ⟨hz,hz'⟩
        exact (hc hz).resolve_right hz'
      exact hy.2 ((hU.inter (placedClosed D c b).isOpen_compl).subset_interior_iff.mpr hs
        ⟨hyU,hn⟩)
    exact common_point_frontier hab.symm hyb hya
  obtain ⟨ρ,hρ,hball⟩ := Metric.isOpen_iff.mp hU x hxU
  refine ⟨ρ,hρ,subset_antisymm ?_ ?_⟩
  · rintro y ⟨hy,hyr⟩
    exact ⟨(hforward i j hij hcov ⟨hy,hball hyr⟩).1,hyr⟩
  · rintro y ⟨hy,hyr⟩
    have hcov' : U ⊆ D.placed c j ∪ D.placed c i := by
      simpa only [union_comm] using hcov
    exact ⟨(hforward j i hij.symm hcov' ⟨hy,hball hyr⟩).1,hyr⟩

/-- The actual intersections of the three labelled pieces, in terms of
the two actual cuts. No extra finite-contact premise is used. -/
theorem twoCuts_intersections {X : Set Plane} {P : Fin 3 → Set Plane}
    (T : TwoCuts X P) :
    (P (T.labels 0) ∪ P (T.labels 1)) ∩ P (T.labels 2) =
      T.first.cut.arc.carrier ∧
    P (T.labels 0) ∩ P (T.labels 1) = T.second.cut.arc.carrier := by
  have h0 : P (T.labels 0) = T.second.left := T.finalCells 0
  have h1 : P (T.labels 1) = T.second.right := T.finalCells 1
  have h2 : P (T.labels 2) = (if T.splitLeft then T.first.right else T.first.left) :=
    T.finalCells 2
  refine ⟨?_, ?_⟩
  · rw [h0,h1,h2,T.second.cover]
    cases h : T.splitLeft
    · simpa [h, inter_comm] using T.first.meet
    · simpa [h] using T.first.meet
  · rw [h0,h1,T.second.meet]

/-- At any contact of distinct final pieces the point lies on at least
one of the two cuts. -/
theorem twoCuts_contact {X : Set Plane} {P : Fin 3 → Set Plane}
    (T : TwoCuts X P) {x : Plane} {i j : Fin 3} (hij : i ≠ j)
    (hi : x ∈ P i) (hj : x ∈ P j) :
    x ∈ T.first.cut.arc.carrier ∨ x ∈ T.second.cut.arc.carrier := by
  obtain ⟨hF,hS⟩ := twoCuts_intersections T
  have he (k : Fin 3) : k = T.labels 0 ∨ k = T.labels 1 ∨ k = T.labels 2 := by
    obtain ⟨l,rfl⟩ := T.labels.surjective k
    fin_cases l <;> simp
  rcases he i with rfl | rfl | rfl <;> rcases he j with rfl | rfl | rfl
  · exact (hij rfl).elim
  · exact Or.inr (hS.le ⟨hi,hj⟩)
  · exact Or.inl (hF.le ⟨Or.inl hi,hj⟩)
  · exact Or.inr (hS.le ⟨hj,hi⟩)
  · exact (hij rfl).elim
  · exact Or.inl (hF.le ⟨Or.inr hi,hj⟩)
  · exact Or.inl (hF.le ⟨Or.inl hj,hi⟩)
  · exact Or.inl (hF.le ⟨Or.inr hj,hi⟩)
  · exact (hij rfl).elim

def twoCutEndpoints {X : Set Plane} {P : Fin 3 → Set Plane}
    (T : TwoCuts X P) : Finset Plane := by
  classical
  exact {T.first.cut.arc.start, T.first.cut.arc.finish,
    T.second.cut.arc.start, T.second.cut.arc.finish}

/-- Every exterior contact is one of the four endpoint occurrences. -/
theorem exteriorJunction_mem_endpoints {D : Three} {c : Placement} {x : Plane}
    (T : TwoCuts (outerRegion c) (D.placed c))
    (h : ExteriorJunction D c x) : x ∈ twoCutEndpoints T := by
  classical
  have hh : 1 < (actualOwners D c x).card := h.2
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hh
  have hc := twoCuts_contact T hij
    (frontierPlacedSubset D c i ((mem_actualOwners D c x i).mp hi))
    (frontierPlacedSubset D c j ((mem_actualOwners D c x j).mp hj))
  have hM : (if T.splitLeft then T.first.left else T.first.right) ⊆ outerRegion c := by
    cases hb : T.splitLeft
    · simpa [hb] using (subset_union_right.trans T.first.cover.le)
    · simpa [hb] using (subset_union_left.trans T.first.cover.le)
  by_contra hn
  rcases hc with hF | hS
  · have hnF : x ∉ ({T.first.cut.arc.start,T.first.cut.arc.finish} : Set Plane) := by
      intro hh'
      apply hn
      simpa [twoCutEndpoints] using (show x = T.first.cut.arc.start ∨ x = T.first.cut.arc.finish ∨
        x = T.second.cut.arc.start ∨ x = T.second.cut.arc.finish from by
          simp only [mem_insert_iff,mem_singleton_iff] at hh'
          tauto)
    exact h.1.2 (T.first.cut.inside ⟨hF,hnF⟩)
  · have hnS : x ∉ ({T.second.cut.arc.start,T.second.cut.arc.finish} : Set Plane) := by
      intro hh'
      apply hn
      simpa [twoCutEndpoints] using (show x = T.first.cut.arc.start ∨ x = T.first.cut.arc.finish ∨
        x = T.second.cut.arc.start ∨ x = T.second.cut.arc.finish from by
          simp only [mem_insert_iff,mem_singleton_iff] at hh'
          tauto)
    exact h.1.2 (interior_mono hM (T.second.cut.inside ⟨hS,hnS⟩))

/-- Every interior triple contact is one of the two second-cut endpoints. -/
theorem interiorTriple_mem_second_endpoints {D : Three} {c : Placement} {x : Plane}
    (T : TwoCuts (outerRegion c) (D.placed c))
    (h : InteriorTriple D c x) :
    x = T.second.cut.arc.start ∨ x = T.second.cut.arc.finish := by
  classical
  have hu : actualOwners D c x = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using h.2)
  have hm (i : Fin 3) : x ∈ D.placed c i :=
    frontierPlacedSubset D c i ((mem_actualOwners D c x i).mp (by rw [hu]; exact Finset.mem_univ _))
  obtain ⟨hF,hS⟩ := twoCuts_intersections T
  have hxS := hS.le ⟨hm (T.labels 0),hm (T.labels 1)⟩
  have hxF := hF.le ⟨Or.inl (hm (T.labels 0)),hm (T.labels 2)⟩
  by_contra hn
  have hI := T.second.cut.inside ⟨hxS, by simpa using hn⟩
  have he := T.first.meet.ge hxF
  cases hb : T.splitLeft
  · have hI' : x ∈ interior T.first.right := by simpa [hb] using hI
    exact disjoint_left.mp
      (interior_disjoint_closed (jordanPieceTopology _ T.first.leftJordan).2.2.2.1
        T.first.disjointInterior.symm) hI' he.1
  · have hI' : x ∈ interior T.first.left := by simpa [hb] using hI
    exact disjoint_left.mp
      (interior_disjoint_closed (jordanPieceTopology _ T.first.rightJordan).2.2.2.1
        T.first.disjointInterior) hI' he.2

theorem finite_exteriorJunctions {D : Three} {c : Placement}
    (T : TwoCuts (outerRegion c) (D.placed c)) :
    {x | ExteriorJunction D c x}.Finite :=
  (twoCutEndpoints T).finite_toSet.subset fun _ h => exteriorJunction_mem_endpoints T h

theorem finite_interiorTriples {D : Three} {c : Placement}
    (T : TwoCuts (outerRegion c) (D.placed c)) :
    {x | InteriorTriple D c x}.Finite := by
  refine ((Set.finite_singleton T.second.cut.arc.finish).insert T.second.cut.arc.start).subset ?_
  intro x hx
  simpa only [mem_insert_iff,mem_singleton_iff] using interiorTriple_mem_second_endpoints T hx

#print axioms ordinary_boundary_agreement
#print axioms finite_exteriorJunctions
#print axioms finite_interiorTriples

end CurvedDudeney.Alpha
