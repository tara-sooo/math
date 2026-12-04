import CurvedDudeney.Alpha.Marks

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Alpha
open Set
open scoped BigOperators Classical

def firstEndpoints {X : Set Plane} {P : Fin 3 → Set Plane} (T : TwoCuts X P) :
    Finset Plane := by
  classical
  exact {T.first.cut.arc.start,T.first.cut.arc.finish}

def secondEndpoints {X : Set Plane} {P : Fin 3 → Set Plane} (T : TwoCuts X P) :
    Finset Plane := by
  classical
  exact {T.second.cut.arc.start,T.second.cut.arc.finish}

theorem firstEndpoints_card {X : Set Plane} {P : Fin 3 → Set Plane} (T : TwoCuts X P) :
    (firstEndpoints T).card = 2 := by
  classical
  exact Finset.card_pair (arc_start_ne_finish T.first.cut.arc)

theorem secondEndpoints_card {X : Set Plane} {P : Fin 3 → Set Plane} (T : TwoCuts X P) :
    (secondEndpoints T).card = 2 := by
  classical
  exact Finset.card_pair (arc_start_ne_finish T.second.cut.arc)

theorem arc_start_mem (a : Arc) : a.start ∈ a.carrier :=
  ⟨⟨0,Schoenflies.zero_mem_I⟩,rfl⟩

theorem arc_finish_mem (a : Arc) : a.finish ∈ a.carrier :=
  ⟨⟨1,Schoenflies.one_mem_I⟩,rfl⟩

theorem firstEndpoints_frontier {X : Set Plane} {P : Fin 3 → Set Plane}
    (T : TwoCuts X P) {x : Plane} (hx : x ∈ firstEndpoints T) : x ∈ frontier X := by
  classical
  have h : x = T.first.cut.arc.start ∨ x = T.first.cut.arc.finish := by
    simpa only [firstEndpoints,Finset.mem_insert,Finset.mem_singleton] using hx
  rcases h with rfl | rfl
  · exact T.first.cut.startOn
  · exact T.first.cut.finishOn

theorem secondParent_subset {X : Set Plane} {P : Fin 3 → Set Plane}
    (T : TwoCuts X P) :
    (if T.splitLeft then T.first.left else T.first.right) ⊆ X := by
  cases h : T.splitLeft
  · simpa [h] using (subset_union_right.trans T.first.cover.le)
  · simpa [h] using (subset_union_left.trans T.first.cover.le)

theorem secondParent_jordan {X : Set Plane} {P : Fin 3 → Set Plane}
    (T : TwoCuts X P) : IsJordanPiece (if T.splitLeft then T.first.left else T.first.right) := by
  cases h : T.splitLeft
  · simpa [h] using T.first.rightJordan
  · simpa [h] using T.first.leftJordan

theorem secondEndpoints_parent_frontier {X : Set Plane} {P : Fin 3 → Set Plane}
    (T : TwoCuts X P) {x : Plane} (hx : x ∈ secondEndpoints T) :
    x ∈ frontier (if T.splitLeft then T.first.left else T.first.right) := by
  classical
  have h : x = T.second.cut.arc.start ∨ x = T.second.cut.arc.finish := by
    simpa only [secondEndpoints,Finset.mem_insert,Finset.mem_singleton] using hx
  rcases h with rfl | rfl
  · exact T.second.cut.startOn
  · exact T.second.cut.finishOn

theorem secondEndpoints_subset {X : Set Plane} {P : Fin 3 → Set Plane}
    (T : TwoCuts X P) {x : Plane} (hx : x ∈ secondEndpoints T) : x ∈ X := by
  have hc := (jordanPieceTopology _ (secondParent_jordan T)).1.isClosed
  exact secondParent_subset T (hc.closure_eq.le (frontier_subset_closure
    (secondEndpoints_parent_frontier T hx)))

theorem first_cut_frontier_iff {X : Set Plane} {P : Fin 3 → Set Plane}
    (T : TwoCuts X P) {x : Plane} (hx : x ∈ frontier X) :
    x ∈ T.first.cut.arc.carrier ↔ x ∈ firstEndpoints T := by
  classical
  constructor
  · intro h
    by_contra hn
    exact hx.2 (T.first.cut.inside ⟨h,by
      simpa only [firstEndpoints,Finset.mem_insert,Finset.mem_singleton,
        mem_insert_iff,mem_singleton_iff] using hn⟩)
  · intro h
    have h' : x = T.first.cut.arc.start ∨ x = T.first.cut.arc.finish := by
      simpa only [firstEndpoints,Finset.mem_insert,Finset.mem_singleton] using h
    rcases h' with rfl | rfl
    · exact arc_start_mem _
    · exact arc_finish_mem _

theorem second_cut_frontier_iff {X : Set Plane} {P : Fin 3 → Set Plane}
    (T : TwoCuts X P) {x : Plane} (hx : x ∈ frontier X) :
    x ∈ T.second.cut.arc.carrier ↔ x ∈ secondEndpoints T := by
  classical
  constructor
  · intro h
    by_contra hn
    exact hx.2 (interior_mono (secondParent_subset T) (T.second.cut.inside ⟨h,by
      simpa only [secondEndpoints,Finset.mem_insert,Finset.mem_singleton,
        mem_insert_iff,mem_singleton_iff] using hn⟩))
  · intro h
    have h' : x = T.second.cut.arc.start ∨ x = T.second.cut.arc.finish := by
      simpa only [secondEndpoints,Finset.mem_insert,Finset.mem_singleton] using h
    rcases h' with rfl | rfl
    · exact arc_start_mem _
    · exact arc_finish_mem _

theorem actualOwners_at_outer {D : Three} {c : Placement} {x : Plane}
    (hx : x ∈ frontier (outerRegion c)) (i : Fin 3) :
    i ∈ actualOwners D c x ↔ x ∈ D.placed c i := by
  rw [mem_actualOwners,(placedClosed D c i).frontier_eq]
  exact ⟨And.left,fun h => ⟨h,fun hi => hx.2 (interior_mono (placedSubset D c i) hi)⟩⟩

/-- A boundary point belongs to one original piece, plus one for each
actual crosscut having it as an endpoint. This counts coincident
endpoint occurrences with their true multiplicities. -/
theorem outer_owner_count {D : Three} {c : Placement}
    (T : TwoCuts (outerRegion c) (D.placed c)) {x : Plane}
    (hx : x ∈ frontier (outerRegion c)) :
    (actualOwners D c x).card =
      1 + (if x ∈ firstEndpoints T then 1 else 0) +
          (if x ∈ secondEndpoints T then 1 else 0) := by
  classical
  let P := D.placed c
  let A := x ∈ P (T.labels 0)
  let B := x ∈ P (T.labels 1)
  let C := x ∈ P (T.labels 2)
  have hmap : (actualOwners D c x).map T.labels.symm.toEmbedding =
      Finset.univ.filter (fun j => x ∈ P (T.labels j)) := by
    ext j
    rw [Finset.mem_map,Finset.mem_filter]
    constructor
    · rintro ⟨i,hi,he⟩
      have hh : i = T.labels j := by
        have h := congrArg T.labels he
        simpa using h
      exact ⟨Finset.mem_univ _,(actualOwners_at_outer hx _).mp (hh ▸ hi)⟩
    · rintro ⟨_,hj⟩
      exact ⟨T.labels j,(actualOwners_at_outer hx _).mpr hj,by simp⟩
  have hcard : (actualOwners D c x).card =
      (if A then 1 else 0) + (if B then 1 else 0) + (if C then 1 else 0) := by
    have he := congrArg Finset.card hmap
    simpa only [Finset.card_map,Finset.card_filter,Fin.sum_univ_three,A,B,C] using he
  obtain ⟨hF,hS⟩ := twoCuts_intersections T
  have hfirst : x ∈ firstEndpoints T ↔ (A ∨ B) ∧ C := by
    rw [← first_cut_frontier_iff T hx,← hF]
    rfl
  have hsecond : x ∈ secondEndpoints T ↔ A ∧ B := by
    rw [← second_cut_frontier_iff T hx,← hS]
    rfl
  have hsome : A ∨ B ∨ C := by
    have hX : x ∈ outerRegion c :=
      (outerClosed D c).closure_eq.le (frontier_subset_closure hx)
    obtain ⟨i,hi⟩ := mem_iUnion.mp ((placedCover D c).ge hX)
    obtain ⟨j,rfl⟩ := T.labels.surjective i
    fin_cases j
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  rw [hcard]
  by_cases ha : A <;> by_cases hb : B <;> by_cases hc : C <;>
    simp_all

/-- Interior second-cut endpoints, and only those endpoints, are actual
three-owner contacts. -/
theorem interiorTriple_iff_secondEndpoint {D : Three} {c : Placement}
    (T : TwoCuts (outerRegion c) (D.placed c)) {x : Plane} :
    InteriorTriple D c x ↔ x ∈ secondEndpoints T ∧ x ∈ interior (outerRegion c) := by
  classical
  constructor
  · intro h
    exact ⟨by simpa only [secondEndpoints,Finset.mem_insert,Finset.mem_singleton] using
      interiorTriple_mem_second_endpoints T h,h.1⟩
  rintro ⟨hx,hI⟩
  have hxS : x ∈ T.second.cut.arc.carrier := by
    have hh : x = T.second.cut.arc.start ∨ x = T.second.cut.arc.finish := by
      simpa only [secondEndpoints,Finset.mem_insert,Finset.mem_singleton] using hx
    rcases hh with rfl | rfl
    · exact arc_start_mem _
    · exact arc_finish_mem _
  have hMfront := secondEndpoints_parent_frontier T hx
  have hc := (jordanPieceTopology _ (secondParent_jordan T)).1.isClosed
  have hM := hc.closure_eq.le (frontier_subset_closure hMfront)
  have hxF : x ∈ T.first.cut.arc.carrier := by
    by_contra hn
    rcases split_interior_cover T.first ⟨hI,hn⟩ with hl | hr
    · cases hb : T.splitLeft
      · have hm : x ∈ T.first.right := by simpa [hb] using hM
        exact disjoint_left.mp
          (interior_disjoint_closed (jordanPieceTopology _ T.first.rightJordan).2.2.2.1
            T.first.disjointInterior) hl hm
      · exact hMfront.2 (by simpa [hb] using hl)
    · cases hb : T.splitLeft
      · exact hMfront.2 (by simpa [hb] using hr)
      · have hm : x ∈ T.first.left := by simpa [hb] using hM
        exact disjoint_left.mp
          (interior_disjoint_closed (jordanPieceTopology _ T.first.leftJordan).2.2.2.1
            T.first.disjointInterior.symm) hr hm
  obtain ⟨hF,hS⟩ := twoCuts_intersections T
  have h0 := (hS.ge hxS).1
  have h1 := (hS.ge hxS).2
  have h2 := (hF.ge hxF).2
  have h01 : T.labels 0 ≠ T.labels 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (T.labels.injective h)
  have h02 : T.labels 0 ≠ T.labels 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (T.labels.injective h)
  have h12 : T.labels 1 ≠ T.labels 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (T.labels.injective h)
  have ho0 := (mem_actualOwners D c x _).mpr (common_point_frontier h01 h0 h1)
  have ho1 := (mem_actualOwners D c x _).mpr (common_point_frontier h01.symm h1 h0)
  have ho2 := (mem_actualOwners D c x _).mpr (common_point_frontier h02.symm h2 h0)
  exact ⟨hI,three_owners_card ho0 ho1 ho2 h01 h02 h12⟩

def outerSecondEndpoints {D : Three} {c : Placement}
    (T : TwoCuts (outerRegion c) (D.placed c)) : Finset Plane := by
  classical
  exact (secondEndpoints T).filter (fun x => x ∈ frontier (outerRegion c))

theorem actualJunctionFinset_eq {D : Three} {c : Placement}
    (T : TwoCuts (outerRegion c) (D.placed c)) :
    actualJunctionFinset T = firstEndpoints T ∪ outerSecondEndpoints T := by
  classical
  ext x
  rw [actualJunctionFinset_exact,Finset.mem_union,outerSecondEndpoints,Finset.mem_filter]
  constructor
  · intro h
    have hc := outer_owner_count T h.1
    by_cases h1 : x ∈ firstEndpoints T
    · exact Or.inl h1
    · right
      refine ⟨?_,h.1⟩
      by_contra h2
      simp [h1,h2] at hc
      have hh := h.2
      omega
  · intro h
    have hx : x ∈ frontier (outerRegion c) := h.elim (fun h' => firstEndpoints_frontier T h') And.right
    refine ⟨hx,?_⟩
    have hc := outer_owner_count T hx
    rcases h with h1 | ⟨h2,_⟩
    · simp only [if_pos h1] at hc
      omega
    · simp only [if_pos h2] at hc
      omega

theorem actualTripleFinset_eq {D : Three} {c : Placement}
    (T : TwoCuts (outerRegion c) (D.placed c)) :
    actualTripleFinset T =
      (secondEndpoints T).filter (fun x => x ∈ interior (outerRegion c)) := by
  classical
  ext x
  rw [actualTripleFinset_exact,Finset.mem_filter,interiorTriple_iff_secondEndpoint T]

def actualPortCount {D : Three} {c : Placement}
    (T : TwoCuts (outerRegion c) (D.placed c)) : ℕ :=
  ∑ x ∈ actualJunctionFinset T, ((actualOwners D c x).card - 1)

/-- The geometric port count is the number of exterior endpoint
occurrences, including two occurrences at a shared endpoint. -/
theorem actualPortCount_eq {D : Three} {c : Placement}
    (T : TwoCuts (outerRegion c) (D.placed c)) :
    actualPortCount T = 2 + (outerSecondEndpoints T).card := by
  classical
  let J := actualJunctionFinset T
  let E := firstEndpoints T
  let F := outerSecondEndpoints T
  have hJ : J = E ∪ F := actualJunctionFinset_eq T
  have hterm (x : Plane) (hx : x ∈ J) :
      (actualOwners D c x).card - 1 =
        (if x ∈ E then 1 else 0) + (if x ∈ F then 1 else 0) := by
    have h := (actualJunctionFinset_exact T x).mp hx
    have hc := outer_owner_count T h.1
    have hF : x ∈ F ↔ x ∈ secondEndpoints T := by
      simp [F,outerSecondEndpoints,h.1]
    change (actualOwners D c x).card =
      1 + (if x ∈ E then 1 else 0) + (if x ∈ secondEndpoints T then 1 else 0) at hc
    by_cases hmem : x ∈ F
    · have hmem' := hF.mp hmem
      rw [if_pos hmem'] at hc
      rw [if_pos hmem]
      omega
    · have hmem' : x ∉ secondEndpoints T := fun h => hmem (hF.mpr h)
      rw [if_neg hmem'] at hc
      rw [if_neg hmem]
      omega
  have hE : J.filter (fun x => x ∈ E) = E := by
    ext x
    rw [Finset.mem_filter,hJ,Finset.mem_union]
    tauto
  have hF : J.filter (fun x => x ∈ F) = F := by
    ext x
    rw [Finset.mem_filter,hJ,Finset.mem_union]
    tauto
  change (∑ x ∈ J, ((actualOwners D c x).card - 1)) = 2 + F.card
  calc
    _ = ∑ x ∈ J, ((if x ∈ E then 1 else 0) + (if x ∈ F then 1 else 0)) :=
      Finset.sum_congr rfl hterm
    _ = (J.filter (fun x => x ∈ E)).card + (J.filter (fun x => x ∈ F)).card := by
      rw [Finset.sum_add_distrib,Finset.card_filter,Finset.card_filter]
    _ = 2 + F.card := by rw [hE,hF]; exact congrArg (fun n => n + F.card) (firstEndpoints_card T)

/-- All four endpoint occurrences are counted once: either at an
exterior port or at an interior triple. -/
theorem actualIncidence_budget {D : Three} {c : Placement}
    (T : TwoCuts (outerRegion c) (D.placed c)) :
    actualPortCount T + (actualTripleFinset T).card = 4 := by
  classical
  have hpart : outerSecondEndpoints T =
      (secondEndpoints T).filter (fun x => x ∉ interior (outerRegion c)) := by
    ext x
    rw [outerSecondEndpoints,Finset.mem_filter,Finset.mem_filter,
      (outerClosed D c).frontier_eq]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,
      fun h => ⟨h.1,secondEndpoints_subset T h.1,h.2⟩⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := secondEndpoints T)
    (fun x => x ∈ interior (outerRegion c))
  rw [← actualTripleFinset_eq T,← hpart,secondEndpoints_card] at hsum
  rw [actualPortCount_eq]
  omega

#print axioms outer_owner_count
#print axioms actualIncidence_budget
#print axioms interiorTriple_iff_secondEndpoint

end CurvedDudeney.Alpha
