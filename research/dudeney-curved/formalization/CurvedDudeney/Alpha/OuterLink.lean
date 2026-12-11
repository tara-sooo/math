import CurvedDudeney.Alpha.ActualAngle

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Alpha
open Set unitInterval

/-- Two distinct flags of any Jordan curve, including the exterior. -/
structure JordanBoundaryPair (C : Set Plane) (x : Plane) where
  incoming : Arc
  outgoing : Arc
  incomingStart : incoming.start = x
  outgoingStart : outgoing.start = x
  incomingBoundary : incoming.carrier ⊆ C
  outgoingBoundary : outgoing.carrier ⊆ C
  meet : incoming.carrier ∩ outgoing.carrier = {x}
  exhausts : ∃ ρ : ℝ, 0 < ρ ∧ C ∩ Metric.ball x ρ =
    (incoming.carrier ∪ outgoing.carrier) ∩ Metric.ball x ρ

theorem jordanBoundaryPair_exists {C : Set Plane} {x : Plane}
    (hj : IsJordanCurve C) (hx : x ∈ C) : Nonempty (JordanBoundaryPair C x) := by
  have hinf : C.Infinite := curve_infinite hj
  have hy' : ∃ y ∈ C, y ≠ x := by
    by_contra! h
    exact hinf ((Set.finite_singleton x).subset fun y hy => h y hy)
  obtain ⟨y,hy,hne⟩ := hy'
  obtain ⟨A,B,hA,hB,hcov,hmeet⟩ :=
    (jordanCurve_iff_upstream.mp hj).two_arcs hx hy hne.symm
  obtain ⟨a,ha,haA,hay,ρ,hρ,hlocalA⟩ := initial_boundary_arc hA
  obtain ⟨b,hb,hbB,hby,tau,htau,hlocalB⟩ := initial_boundary_arc hB
  have haC : a.carrier ⊆ C := haA.trans (subset_union_left.trans hcov.le)
  have hbC : b.carrier ⊆ C := hbB.trans (subset_union_right.trans hcov.le)
  have hab : a.carrier ∩ b.carrier = {x} := by
    refine subset_antisymm ?_ ?_
    · rintro z ⟨hz,hz'⟩
      have hm := hmeet.le ⟨haA hz,hbB hz'⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hm
      rcases hm with h | h
      · exact h
      · exact (hay (h ▸ hz)).elim
    · intro z hz
      have he : z = x := hz
      subst z
      exact ⟨⟨⟨0,Schoenflies.zero_mem_I⟩,ha⟩,
        ⟨⟨0,Schoenflies.zero_mem_I⟩,hb⟩⟩
  refine ⟨⟨a,b,ha,hb,haC,hbC,hab, min ρ tau,lt_min hρ htau,?_⟩⟩
  refine subset_antisymm ?_ ?_
  · rintro z ⟨hz,hzb⟩
    refine ⟨?_,hzb⟩
    rcases hcov.ge hz with hza | hzb'
    · exact Or.inl (hlocalA ⟨hza,Metric.ball_subset_ball (min_le_left _ _) hzb⟩)
    · exact Or.inr (hlocalB ⟨hzb',Metric.ball_subset_ball (min_le_right _ _) hzb⟩)
  · rintro z ⟨hz,hzb⟩
    exact ⟨hz.elim (fun h => haC h) (fun h => hbC h),hzb⟩

private theorem link_preconnected_closed_choice {U A B : Set Plane}
    (hU : IsPreconnected U) (hA : IsClosed A) (hB : IsClosed B)
    (hcov : U ⊆ A ∪ B) (hno : ∀ x ∈ U, x ∈ A → x ∈ B → False) :
    U ⊆ A ∨ U ⊆ B := by
  by_contra hn
  obtain ⟨x,hx,hxa⟩ := not_subset.mp (show ¬ U ⊆ A from fun h => hn (Or.inl h))
  obtain ⟨y,hy,hyb⟩ := not_subset.mp (show ¬ U ⊆ B from fun h => hn (Or.inr h))
  obtain ⟨z,hz,ha,hb⟩ := isPreconnected_closed_iff.mp hU A B hA hB hcov
    ⟨y,hy,(hcov hy).resolve_right hyb⟩ ⟨x,hx,(hcov hx).resolve_left hxa⟩
  exact hno z hz ha hb

/-- Any arc contained locally in a two-germ boundary agrees with exactly
one of its two germs, up to the choice of traversal. -/
theorem sameGerm_of_local_curve {C : Set Plane} {x : Plane}
    (G : JordanBoundaryPair C x) (a : Arc) (ha : a.start = x)
    (hlocal : ∃ δ : ℝ, 0 < δ ∧
      a.carrier ∩ Metric.ball x δ ⊆ C) :
    SameGermAt x a G.incoming ∨ SameGermAt x a G.outgoing := by
  obtain ⟨δ,hδ,hsub⟩ := hlocal
  obtain ⟨ρ,hρ,hG⟩ := G.exhausts
  obtain ⟨t,ht,htsmall⟩ := arcPrefix_small a (lt_min hδ hρ)
  let U : Set Plane := a.point '' Ioc (0 : ↥I) t
  have hU : IsPreconnected U := isPreconnected_Ioc.image _ a.continuous.continuousOn
  have hUne : ∀ y ∈ U, y ≠ x := by
    rintro y ⟨s,hs,rfl⟩ he
    exact (ne_of_gt hs.1) (a.injective (he.trans ha.symm))
  have hcov : U ⊆ G.incoming.carrier ∪ G.outgoing.carrier := by
    rintro y ⟨s,hs,rfl⟩
    have hball : a.point s ∈ Metric.ball x (min δ ρ) := by
      rw [← ha]
      exact htsmall ⟨s,⟨hs.1.le,hs.2⟩,rfl⟩
    have hfront := hsub ⟨⟨s,rfl⟩,Metric.ball_subset_ball (min_le_left _ _) hball⟩
    exact (hG.le ⟨hfront,Metric.ball_subset_ball (min_le_right _ _) hball⟩).1
  have hAc : IsClosed G.incoming.carrier := (isCompact_range G.incoming.continuous).isClosed
  have hBc : IsClosed G.outgoing.carrier := (isCompact_range G.outgoing.continuous).isClosed
  rcases link_preconnected_closed_choice hU hAc hBc hcov
    (fun y hy h₁ h₂ => hUne y hy (G.meet.le ⟨h₁,h₂⟩)) with h | h
  · left
    obtain ⟨ε,hε,hnear⟩ := arcPrefix_local a t ht
    apply sameGerm_of_local_subset ha G.incomingStart hε
    rintro y ⟨hy,hyb⟩
    obtain ⟨s,hs,he⟩ := hnear ⟨hy,by rwa [ha]⟩
    by_cases hs0 : s = 0
    · rw [hs0] at he
      exact ⟨0,G.incomingStart.trans (ha.symm.trans he)⟩
    · exact h ⟨s,⟨lt_of_le_of_ne hs.1 (Ne.symm hs0),hs.2⟩,he⟩
  · right
    obtain ⟨ε,hε,hnear⟩ := arcPrefix_local a t ht
    apply sameGerm_of_local_subset ha G.outgoingStart hε
    rintro y ⟨hy,hyb⟩
    obtain ⟨s,hs,he⟩ := hnear ⟨hy,by rwa [ha]⟩
    by_cases hs0 : s = 0
    · rw [hs0] at he
      exact ⟨0,G.outgoingStart.trans (ha.symm.trans he)⟩
    · exact h ⟨s,⟨lt_of_le_of_ne hs.1 (Ne.symm hs0),hs.2⟩,he⟩

/-- Each outer branch belongs locally to one actual owner. -/
theorem outerGerm_owner {D : Three} {c : Placement} {x : Plane}
    (T : TwoCuts (outerRegion c) (D.placed c)) (a : Arc) (ha : a.start = x)
    (haB : a.carrier ⊆ frontier (outerRegion c)) :
    ∃ i ∈ actualOwners D c x, ∃ δ : ℝ, 0 < δ ∧
      a.carrier ∩ Metric.ball x δ ⊆ frontier (D.placed c i) := by
  classical
  obtain ⟨ρ,hρ,hiso⟩ := actualMarks_isolated T x
  obtain ⟨t,ht,hsmall⟩ := arcPrefix_small a hρ
  let U : Set Plane := a.point '' Ioc (0 : ↥I) t
  have hU : IsPreconnected U := isPreconnected_Ioc.image _ a.continuous.continuousOn
  have htU : a.point t ∈ U := ⟨t,⟨ht,le_rfl⟩,rfl⟩
  have outer (y : Plane) (hy : y ∈ U) : y ∈ frontier (outerRegion c) :=
    haB (image_subset_range _ _ hy)
  have existsOwner (y : Plane) (hy : y ∈ U) :
      ∃ i : Fin 3, y ∈ frontier (D.placed c i) := by
    have hyK := (outerClosed D c).closure_eq.le (frontier_subset_closure (outer y hy))
    obtain ⟨i,hi⟩ := mem_iUnion.mp ((placedCover D c).ge hyK)
    exact ⟨i,(mem_actualOwners D c y i).mp ((actualOwners_at_outer (outer y hy) i).mpr hi)⟩
  have uniqueOwner (y : Plane) (hy : y ∈ U) {i j : Fin 3}
      (hi : y ∈ frontier (D.placed c i)) (hj : y ∈ frontier (D.placed c j)) : i = j := by
    by_contra hn
    have hc := Finset.one_lt_card.mpr
      ⟨i,(mem_actualOwners D c y i).mpr hi,j,(mem_actualOwners D c y j).mpr hj,hn⟩
    obtain ⟨s,hs,rfl⟩ := hy
    have hball : a.point s ∈ Metric.ball x ρ := by
      rw [← ha]
      exact hsmall ⟨s,⟨hs.1.le,hs.2⟩,rfl⟩
    have hne : a.point s ≠ x := fun he => (ne_of_gt hs.1) (a.injective (he.trans ha.symm))
    exact hiso _ hball hne (Or.inr (Or.inl ⟨haB ⟨s,rfl⟩,hc⟩))
  obtain ⟨i,hi⟩ := existsOwner _ htU
  let A := frontier (D.placed c i)
  let B : Set Plane := ⋃ j : {j : Fin 3 // j ≠ i}, frontier (D.placed c j.val)
  have hBc : IsClosed B := isClosed_iUnion_of_finite fun _ => isClosed_frontier
  have hcov : U ⊆ A ∪ B := by
    intro y hy
    obtain ⟨j,hj⟩ := existsOwner y hy
    by_cases hji : j = i
    · subst j
      exact Or.inl hj
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩)
  have hno (y : Plane) (hy : y ∈ U) (hyA : y ∈ A) (hyB : y ∈ B) : False := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp hyB
    exact j.property (uniqueOwner y hy hj hyA)
  have hUA : U ⊆ A := by
    rcases link_preconnected_closed_choice hU isClosed_frontier hBc hcov hno with h | h
    · exact h
    · exact (hno _ htU hi (h htU)).elim
  have hprefix := arcPrefix_extend_closed a t ht isClosed_frontier hUA
  have hxA : x ∈ A := hprefix ⟨0,⟨le_rfl,ht.le⟩,ha⟩
  obtain ⟨δ,hδ,hnear⟩ := arcPrefix_local a t ht
  refine ⟨i,(mem_actualOwners D c x i).mpr hxA,δ,hδ,?_⟩
  rw [← ha]
  exact hnear.trans hprefix

def linkFaceBoundary (D : Three) (c : Placement) : LinkFace → Set Plane
  | none => frontier (outerRegion c)
  | some i => frontier (D.placed c i)

theorem linkFaceBoundary_jordan (D : Three) (c : Placement) (f : LinkFace) :
    IsJordanCurve (linkFaceBoundary D c f) := by
  cases f with
  | none => exact (jordanPieceTopology _ (outerRegion_jordan D c)).2.2.2.2
  | some i => exact (jordanPieceTopology _ (placedJordan D c i)).2.2.2.2

theorem linkFace_incident_iff_boundary (D : Three) (c : Placement) (x : Plane)
    (f : LinkFace) : linkFaceIncident D c x f ↔ x ∈ linkFaceBoundary D c f := by
  cases f with
  | none => rfl
  | some i => exact mem_actualOwners D c x i

theorem linkFace_pair_exists {D : Three} {c : Placement} {x : Plane} {f : LinkFace}
    (hf : linkFaceIncident D c x f) : Nonempty (JordanBoundaryPair (linkFaceBoundary D c f) x) :=
  jordanBoundaryPair_exists (linkFaceBoundary_jordan D c f)
    ((linkFace_incident_iff_boundary D c x f).mp hf)

/-- Every one-sided flag has a partner of a different actual face. -/
theorem faceGerm_partner {D : Three} {c : Placement} {x : Plane}
    (T : TwoCuts (outerRegion c) (D.placed c)) {f : LinkFace}
    (a : Arc) (ha : a.start = x) (haB : a.carrier ⊆ linkFaceBoundary D c f) :
    ∃ g : LinkFace, g ≠ f ∧ ∃ _hg : linkFaceIncident D c x g,
      ∀ G : JordanBoundaryPair (linkFaceBoundary D c g) x,
        SameGermAt x a G.incoming ∨ SameGermAt x a G.outgoing := by
  cases f with
  | none =>
    obtain ⟨i,hi,δ,hδ,hsub⟩ := outerGerm_owner T a ha haB
    exact ⟨some i,by simp,hi,fun G => sameGerm_of_local_curve G a ha ⟨δ,hδ,hsub⟩⟩
  | some i =>
    rcases actualGerm_neighbor T a ha haB with ⟨δ,hδ,hsub⟩ | ⟨j,hji,hj,δ,hδ,hsub⟩
    · have hx : x ∈ frontier (outerRegion c) := hsub
        ⟨by rw [← ha]; exact arc_start_mem a,Metric.mem_ball_self hδ⟩
      exact ⟨none,by simp,hx,fun G => sameGerm_of_local_curve G a ha ⟨δ,hδ,hsub⟩⟩
    · exact ⟨some j,by simpa using hji,hj,fun G =>
        sameGerm_of_local_curve G a ha ⟨δ,hδ,hsub⟩⟩

theorem jordanBoundaryPair_distinct {C : Set Plane} {x : Plane}
    (G : JordanBoundaryPair C x) : ¬ SameGermAt x G.incoming G.outgoing := by
  rintro ⟨ρ,hρ,he⟩
  obtain ⟨y,hy,hyb,hne⟩ := germ_nonstart_in_ball G.incoming G.incomingStart hρ
  exact hne (G.meet.le ⟨hy,(he.le ⟨hy,hyb⟩).1⟩)

theorem no_three_face_boundaries {D : Three} {c : Placement} {y : Plane}
    (hm : ¬ ActualMark D c y) {f g h : LinkFace}
    (hfg : f ≠ g) (hfh : f ≠ h) (hgh : g ≠ h)
    (hf : y ∈ linkFaceBoundary D c f) (hg : y ∈ linkFaceBoundary D c g)
    (hh : y ∈ linkFaceBoundary D c h) : False := by
  have outer_two (ho : y ∈ frontier (outerRegion c)) {i j : Fin 3}
      (hij : i ≠ j) (hi : y ∈ frontier (D.placed c i))
      (hj : y ∈ frontier (D.placed c j)) : False :=
    hm (Or.inr (Or.inl ⟨ho,Finset.one_lt_card.mpr
      ⟨i,(mem_actualOwners D c y i).mpr hi,j,(mem_actualOwners D c y j).mpr hj,hij⟩⟩))
  cases f with
  | none =>
    cases g with
    | none => exact hfg rfl
    | some j =>
      cases h with
      | none => exact hfh rfl
      | some k => exact outer_two hf (fun he => hgh (congrArg some he)) hg hh
  | some i =>
    cases g with
    | none =>
      cases h with
      | none => exact hgh rfl
      | some k => exact outer_two hg (fun he => hfh (congrArg some he)) hf hh
    | some j =>
      cases h with
      | none => exact outer_two hh (fun he => hfg (congrArg some he)) hf hg
      | some k =>
        exact hm (actualMark_of_three_owners (three_owners_card
          ((mem_actualOwners D c y i).mpr hf) ((mem_actualOwners D c y j).mpr hg)
          ((mem_actualOwners D c y k).mpr hh)
          (fun he => hfg (congrArg some he)) (fun he => hfh (congrArg some he))
          (fun he => hgh (congrArg some he))))

/-- No embedded germ is carried by three different faces; this includes
the outer face and does not identify parallel edges. -/
theorem local_face_germ_at_most_two {D : Three} {c : Placement} {x : Plane}
    (T : TwoCuts (outerRegion c) (D.placed c)) (a : Arc) (ha : a.start = x)
    {f g h : LinkFace} (hfg : f ≠ g) (hfh : f ≠ h) (hgh : g ≠ h)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hf : a.carrier ∩ Metric.ball x ρ ⊆ linkFaceBoundary D c f)
    (hg : a.carrier ∩ Metric.ball x ρ ⊆ linkFaceBoundary D c g)
    (hh : a.carrier ∩ Metric.ball x ρ ⊆ linkFaceBoundary D c h) : False := by
  obtain ⟨δ,hδ,hiso⟩ := actualMarks_isolated T x
  obtain ⟨y,hy,hyb,hne⟩ := germ_nonstart_in_ball a ha (lt_min hρ hδ)
  have hmem : y ∈ a.carrier ∩ Metric.ball x ρ :=
    ⟨hy,Metric.ball_subset_ball (min_le_left _ _) hyb⟩
  exact no_three_face_boundaries (hiso y (Metric.ball_subset_ball (min_le_right _ _) hyb) hne)
    hfg hfh hgh (hf hmem) (hg hmem) (hh hmem)

end CurvedDudeney.Alpha
