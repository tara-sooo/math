import CurvedDudeney.Alpha.Angles
import CurvedDudeney.Alpha.Germs

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Alpha
open Set unitInterval

def arcPrefix (a : Arc) (t : ↥I) : Set Plane := a.point '' Icc 0 t

theorem arcPrefix_preconnected (a : Arc) (t : ↥I) :
    IsPreconnected (arcPrefix a t) :=
  isPreconnected_Icc.image _ a.continuous.continuousOn

theorem arcPrefix_local (a : Arc) (t : ↥I) (ht : 0 < t) :
    ∃ δ : ℝ, 0 < δ ∧ a.carrier ∩ Metric.ball a.start δ ⊆ arcPrefix a t := by
  let B : Set Plane := a.point '' Icc t 1
  have hBc : IsClosed B := (isCompact_Icc.image a.continuous).isClosed
  have hnot : a.start ∉ B := by
    rintro ⟨s,hs,he⟩
    have he' : s = 0 := a.injective he
    have h := hs.1
    rw [he'] at h
    exact (not_le_of_gt ht) h
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hBc.isOpen_compl a.start hnot
  refine ⟨δ,hδ,?_⟩
  rintro y ⟨⟨s,rfl⟩,hy⟩
  have hst : s ≤ t := by
    by_contra! hn
    exact (hball hy) ⟨s,⟨hn.le,unitInterval.le_one'⟩,rfl⟩
  exact ⟨s,⟨unitInterval.nonneg',hst⟩,rfl⟩

theorem arcPrefix_small (a : Arc) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ t : ↥I, 0 < t ∧ arcPrefix a t ⊆ Metric.ball a.start ρ := by
  have hd : 0 < dist a.finish a.start := dist_pos.mpr (arc_start_ne_finish a).symm
  let r := min ρ (dist a.finish a.start) / 2
  have hr : 0 < r := half_pos (lt_min hρ hd)
  have hrρ : r < ρ := (half_lt_self (lt_min hρ hd)).trans_le (min_le_left _ _)
  have hrd : r ≤ dist a.finish a.start :=
    (half_lt_self (lt_min hρ hd)).le.trans (min_le_right _ _)
  obtain ⟨E⟩ := firstExit_exists a hr hrd
  have ht : 0 < E.parameter := by
    apply unitInterval.pos_iff_ne_zero.mpr
    intro he
    apply firstExit_ne_start E
    change a.point E.parameter = a.point 0
    rw [he]
  refine ⟨E.parameter,ht,?_⟩
  rintro y ⟨s,hs,rfl⟩
  apply Metric.mem_ball.mpr
  rcases lt_or_eq_of_le hs.2 with h | h
  · exact (E.earlier s h).trans hrρ
  · rw [h,E.distance]
    exact hrρ

/-- Local inclusion of two embedded arcs with the same start already
forces equality of their one-sided germs. -/
theorem sameGerm_of_local_subset {a b : Arc} {x : Plane} {ρ : ℝ}
    (ha : a.start = x) (hb : b.start = x) (hρ : 0 < ρ)
    (hsub : a.carrier ∩ Metric.ball x ρ ⊆ b.carrier) : SameGermAt x a b := by
  obtain ⟨t,ht,hsmall⟩ := arcPrefix_small a hρ
  let A := arcPrefix a t
  have hAb : A ⊆ b.carrier := by
    intro y hy
    exact hsub ⟨image_subset_range _ _ hy,by rw [← ha]; exact hsmall hy⟩
  have hAt : a.point t ∈ A := ⟨t,⟨unitInterval.nonneg',le_rfl⟩,rfl⟩
  obtain ⟨s,hs⟩ := hAb hAt
  have hs0 : 0 < s := by
    apply unitInterval.pos_iff_ne_zero.mpr
    intro he
    have he' : a.start = a.point t := by
      rw [he] at hs
      exact ha.trans (hb.symm.trans hs)
    exact (ne_of_gt ht) (a.injective he').symm
  have hpre : IsPreconnected (b.point ⁻¹' A) :=
    (arcPrefix_preconnected a t).preimage_of_isClosedMap
      b.injective b.continuous.isClosedMap hAb
  have h0 : (0 : ↥I) ∈ b.point ⁻¹' A := by
    change b.start ∈ A
    rw [hb,← ha]
    exact ⟨0,⟨le_rfl,ht.le⟩,rfl⟩
  have hsA : s ∈ b.point ⁻¹' A := by
    change b.point s ∈ A
    rwa [hs]
  have hbA : arcPrefix b s ⊆ A := by
    rintro y ⟨u,hu,rfl⟩
    exact hpre.Icc_subset h0 hsA hu
  obtain ⟨δ,hδ,hnear⟩ := arcPrefix_local b s hs0
  refine ⟨min ρ δ,lt_min hρ hδ,subset_antisymm ?_ ?_⟩
  · rintro y ⟨hy,hyb⟩
    exact ⟨hsub ⟨hy,Metric.ball_subset_ball (min_le_left _ _) hyb⟩,hyb⟩
  · rintro y ⟨hy,hyb⟩
    have hy' : y ∈ Metric.ball b.start δ := by
      rw [hb]
      exact Metric.ball_subset_ball (min_le_right _ _) hyb
    exact ⟨image_subset_range _ _ (hbA (hnear ⟨hy,hy'⟩)),hyb⟩

private theorem preconnected_closed_choice {U A B : Set Plane}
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
theorem sameGerm_of_local_boundary {D : Three} {c : Placement} {x : Plane} {i : Fin 3}
    (G : BoundaryGerms D c x i) (a : Arc) (ha : a.start = x)
    (hlocal : ∃ δ : ℝ, 0 < δ ∧
      a.carrier ∩ Metric.ball x δ ⊆ frontier (D.placed c i)) :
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
  rcases preconnected_closed_choice hU hAc hBc hcov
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

/-- At an interior boundary point there is another actual boundary owner.
No choice of incidence marks is involved. -/
theorem interior_boundary_other_owner {D : Three} {c : Placement} {x : Plane}
    {i : Fin 3} (hi : i ∈ actualOwners D c x) (hx : x ∈ interior (outerRegion c)) :
    ∃ j : Fin 3, j ≠ i ∧ j ∈ actualOwners D c x := by
  have hfront := (mem_actualOwners D c x i).mp hi
  have hmem := frontierPlacedSubset D c i hfront
  by_contra! hn
  have hno (j : Fin 3) (hj : j ≠ i) : x ∉ D.placed c j := by
    intro h
    exact hn j hj ((mem_actualOwners D c x j).mpr (common_point_frontier hj h hmem))
  exact hfront.2 (unique_owner_interior hx hmem hno)

/-- A ball avoiding all actual marks except its centre. -/
theorem actualMarks_isolated {D : Three} {c : Placement}
    (T : TwoCuts (outerRegion c) (D.placed c)) (x : Plane) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Metric.ball x δ, y ≠ x → ¬ ActualMark D c y := by
  let M : Set Plane := {y | ActualMark D c y} \ {x}
  have hMc : IsClosed M := ((finite_actualMarks T).subset
    (show M ⊆ {y | ActualMark D c y} from sdiff_subset)).isClosed
  have hx : x ∈ Mᶜ := by simp [M]
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hMc.isOpen_compl x hx
  exact ⟨δ,hδ,fun y hy hne hm => hball hy ⟨hm,hne⟩⟩


/-- A closed set containing a punctured initial subarc contains its
starting point too. This uses only connectedness and closedness. -/
theorem arcPrefix_extend_closed (a : Arc) (t : ↥I) (ht : 0 < t)
    {B : Set Plane} (hB : IsClosed B)
    (hU : a.point '' Ioc (0 : ↥I) t ⊆ B) : arcPrefix a t ⊆ B := by
  have hcov : arcPrefix a t ⊆ {a.start} ∪ B := by
    rintro y ⟨s,hs,rfl⟩
    by_cases he : s = 0
    · exact Or.inl (show a.point s = a.start from congrArg a.point he)
    · exact Or.inr (hU ⟨s,⟨lt_of_le_of_ne hs.1 (Ne.symm he),hs.2⟩,rfl⟩)
  have hstart : a.start ∈ B := by
    by_contra hn
    rcases preconnected_closed_choice (arcPrefix_preconnected a t)
      isClosed_singleton hB hcov
      (fun y _ hy hy' => hn (by have he : y = a.start := hy; rwa [← he])) with h | h
    · have he : a.point t = a.start := h ⟨t,⟨ht.le,le_rfl⟩,rfl⟩
      exact (ne_of_gt ht) (a.injective he)
    · exact hn (h ⟨0,⟨le_rfl,ht.le⟩,rfl⟩)
  intro y hy
  rcases hcov hy with h | h
  · have he : y = a.start := h
    rw [he]
    exact hstart
  · exact h

/-- Every actual one-sided boundary germ is locally either on the outer
frontier or on the boundary of one fixed distinct owner. The finite
physical marks, not arbitrary chosen labels, separate these alternatives. -/
theorem actualGerm_neighbor {D : Three} {c : Placement} {x : Plane} {i : Fin 3}
    (T : TwoCuts (outerRegion c) (D.placed c)) (a : Arc) (ha : a.start = x)
    (haB : a.carrier ⊆ frontier (D.placed c i)) :
    (∃ δ : ℝ, 0 < δ ∧ a.carrier ∩ Metric.ball x δ ⊆ frontier (outerRegion c)) ∨
    ∃ j : Fin 3, j ≠ i ∧ j ∈ actualOwners D c x ∧
      ∃ δ : ℝ, 0 < δ ∧ a.carrier ∩ Metric.ball x δ ⊆ frontier (D.placed c j) := by
  classical
  obtain ⟨ρ,hρ,hiso⟩ := actualMarks_isolated T x
  obtain ⟨t,ht,hsmall⟩ := arcPrefix_small a hρ
  let U : Set Plane := a.point '' Ioc (0 : ↥I) t
  have hU : IsPreconnected U := isPreconnected_Ioc.image _ a.continuous.continuousOn
  have hUi (y : Plane) (hy : y ∈ U) : i ∈ actualOwners D c y :=
    (mem_actualOwners D c y i).mpr (haB (image_subset_range _ _ hy))
  have hUn (y : Plane) (hy : y ∈ U) : ¬ ActualMark D c y := by
    obtain ⟨s,hs,rfl⟩ := hy
    apply hiso
    · rw [← ha]
      exact hsmall ⟨s,⟨hs.1.le,hs.2⟩,rfl⟩
    · intro he
      exact (ne_of_gt hs.1) (a.injective (he.trans ha.symm))
  let A := frontier (outerRegion c)
  let B : Set Plane := ⋃ j : {j : Fin 3 // j ≠ i}, frontier (D.placed c j.val)
  have hBc : IsClosed B := isClosed_iUnion_of_finite fun _ => isClosed_frontier
  have hcov : U ⊆ A ∪ B := by
    intro y hy
    by_cases he : y ∈ A
    · exact Or.inl he
    · have hyX := placedSubset D c i (frontierPlacedSubset D c i
        ((mem_actualOwners D c y i).mp (hUi y hy)))
      have hI : y ∈ interior (outerRegion c) := by
        by_contra hn
        apply he
        change y ∈ frontier (outerRegion c)
        rw [(outerClosed D c).frontier_eq]
        exact ⟨hyX,hn⟩
      obtain ⟨j,hji,hj⟩ := interior_boundary_other_owner (hUi y hy) hI
      exact Or.inr (mem_iUnion.mpr ⟨⟨j,hji⟩,(mem_actualOwners D c y j).mp hj⟩)
  have hno (y : Plane) (hy : y ∈ U) (hyA : y ∈ A) (hyB : y ∈ B) : False := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp hyB
    have hc : 1 < (actualOwners D c y).card := Finset.one_lt_card.mpr
      ⟨i,hUi y hy,j.val,(mem_actualOwners D c y j.val).mpr hj,j.property.symm⟩
    exact hUn y hy (Or.inr (Or.inl ⟨hyA,hc⟩))
  obtain ⟨ε,hε,hnear⟩ := arcPrefix_local a t ht
  have hnear' : a.carrier ∩ Metric.ball x ε ⊆ arcPrefix a t := by
    rw [← ha]
    exact hnear
  rcases preconnected_closed_choice hU isClosed_frontier hBc hcov hno with hA | hB
  · exact Or.inl ⟨ε,hε,hnear'.trans (arcPrefix_extend_closed a t ht isClosed_frontier hA)⟩
  · have htU : a.point t ∈ U := ⟨t,⟨ht,le_rfl⟩,rfl⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hB htU)
    let C := frontier (D.placed c j.val)
    let E : Set Plane := ⋃ k : {k : Fin 3 // k ≠ i ∧ k ≠ j.val},
      frontier (D.placed c k.val)
    have hEc : IsClosed E := isClosed_iUnion_of_finite fun _ => isClosed_frontier
    have hcover : U ⊆ C ∪ E := by
      intro y hy
      obtain ⟨k,hk⟩ := mem_iUnion.mp (hB hy)
      by_cases he : k.val = j.val
      · exact Or.inl (by change y ∈ frontier (D.placed c j.val); rw [← he]; exact hk)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨k.val,k.property,he⟩,hk⟩)
    have hno' (y : Plane) (hy : y ∈ U) (hyC : y ∈ C) (hyE : y ∈ E) : False := by
      obtain ⟨k,hk⟩ := mem_iUnion.mp hyE
      exact hUn y hy (actualMark_of_three_owners
        (three_owners_card (hUi y hy)
          ((mem_actualOwners D c y j.val).mpr hyC)
          ((mem_actualOwners D c y k.val).mpr hk)
          j.property.symm k.property.1.symm k.property.2.symm))
    have hUC : U ⊆ C := by
      rcases preconnected_closed_choice hU isClosed_frontier hEc hcover hno' with h | h
      · exact h
      · exact (hno' (a.point t) htU hj (h htU)).elim
    have hAC := arcPrefix_extend_closed a t ht isClosed_frontier hUC
    have hxC : x ∈ C := hAC ⟨0,⟨le_rfl,ht.le⟩,ha⟩
    exact Or.inr ⟨j.val,j.property,(mem_actualOwners D c x j.val).mpr hxC,
      ε,hε,hnear'.trans hAC⟩

/-- Local matching of an actual germ to another owner's boundary germs,
before the positive traversal has been selected. -/
theorem actualGerm_partner {D : Three} {c : Placement} {x : Plane} {i : Fin 3}
    (T : TwoCuts (outerRegion c) (D.placed c)) (a : Arc) (ha : a.start = x)
    (haB : a.carrier ⊆ frontier (D.placed c i)) :
    (∃ δ : ℝ, 0 < δ ∧ a.carrier ∩ Metric.ball x δ ⊆ frontier (outerRegion c)) ∨
    ∃ j : Fin 3, j ≠ i ∧ j ∈ actualOwners D c x ∧
      ∀ G : BoundaryGerms D c x j,
        SameGermAt x a G.incoming ∨ SameGermAt x a G.outgoing := by
  rcases actualGerm_neighbor T a ha haB with h | ⟨j,hji,hj,hlocal⟩
  · exact Or.inl h
  · exact Or.inr ⟨j,hji,hj,fun G => sameGerm_of_local_boundary G a ha hlocal⟩

/-- One common small radius for first-exit sectors of every actual owner.
This does not yet assert the angular sum or the oriented matching. -/
theorem allOwners_localSectors (D : Three) (c : Placement) (x : Plane)
    (h : (actualOwners D c x).Nonempty) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r < ρ →
      Nonempty ((i : {i : Fin 3 // i ∈ actualOwners D c x}) → LocalSector D c x i.val r) := by
  classical
  let ι := {i : Fin 3 // i ∈ actualOwners D c x}
  haveI : Nonempty ι := by
    obtain ⟨i,hi⟩ := h
    exact ⟨⟨i,hi⟩⟩
  have hG (i : ι) : Nonempty (BoundaryGerms D c x i.val) :=
    boundaryGerms_exists i.property
  let G (i : ι) := Classical.choice (hG i)
  choose ρ hρ hE using fun i : ι => boundaryGerms_firstExits (G i)
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ ρ Finset.univ_nonempty
  refine ⟨ρ j,hρ j,?_⟩
  intro r hr hsmall
  have hS (i : ι) : Nonempty (LocalSector D c x i.val r) := by
    obtain ⟨E,F,hne⟩ := hE i r hr (hsmall.trans_le (hj i (Finset.mem_univ i)))
    exact localSector_of_exits (G i) E F hne
  exact ⟨fun i => Classical.choice (hS i)⟩

#print axioms sameGerm_of_local_subset
#print axioms sameGerm_of_local_boundary
#print axioms interior_boundary_other_owner
#print axioms actualMarks_isolated
#print axioms actualGerm_neighbor
#print axioms actualGerm_partner
#print axioms allOwners_localSectors

end CurvedDudeney.Alpha
