import CurvedDudeney.Alpha.OuterCorners
import CurvedDudeney.Beta.SupportedFlags

set_option autoImplicit false

noncomputable section
namespace CurvedDudeney.Beta
open Set Alpha

theorem marked_twoSidedSupport_badTriple {D : Three} {I : Incidence D}
    {F : Skeleton I} (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    (C : ClosureDecomposition F) (c : Placement) (p : IntrinsicPoint D)
    (hp : TwoSidedSupport F p) (hm : p.point ∈ I.marks c p.owner) :
    BadTriple D c (physical c p) := by
  classical
  let x := physical c p
  obtain ⟨T⟩ := actualTwoCuts D c
  obtain ⟨L⟩ := actualFlagLink_exists (x := x) T
  have hi := J.actualBoundary c p
  let f : IncidentFace D c x := ⟨some p.owner, hi⟩
  let a : FaceFlag D c x := (f, false)
  let b : FaceFlag D c x := (f, true)
  have hmain := (twoSidedSupport_iff_flags C p L f rfl).mp hp
  have ha := FlagSupported.partner J S T L a hmain.1
  have hb := FlagSupported.partner J S T L b hmain.2
  obtain ⟨i, hiTag, hiSupport⟩ := ha
  obtain ⟨j, hjTag, hjSupport⟩ := hb
  have hiOwn : i ∈ actualOwners D c x := by
    have h := (L.partner a).1.property
    rw [hiTag] at h
    exact h
  have hjOwn : j ∈ actualOwners D c x := by
    have h := (L.partner b).1.property
    rw [hjTag] at h
    exact h
  have hiNe : p.owner ≠ i := by
    intro he
    apply L.otherFace a
    exact Subtype.ext (hiTag.trans (congrArg some he).symm)
  have hjNe : p.owner ≠ j := by
    intro he
    apply L.otherFace b
    exact Subtype.ext (hjTag.trans (congrArg some he).symm)
  have hij : i ≠ j := by
    intro he
    have hbEq : (L.partner b).1 = (L.partner a).1 :=
      Subtype.ext (hjTag.trans ((congrArg some he).symm.trans hiTag.symm))
    have hall := L.same_neighbor_faces_only_two
      (actualFlagLink_connected T ⟨p.owner,hi⟩ L) f (L.partner a).1 rfl hbEq
    have noOuter (hx : x ∈ frontier (outerRegion c)) : False := by
      let outside : IncidentFace D c x := ⟨none,hx⟩
      rcases hall outside with heq | heq
      · have h : (none : LinkFace) = some p.owner := congrArg Subtype.val heq
        cases h
      · have h : (none : LinkFace) = some i :=
          (congrArg Subtype.val heq).trans hiTag
        cases h
    rcases (J.markExact c p).mp hm with hcorner | hjunction | htriple
    · exact noOuter (outerCorner_frontier D hcorner)
    · exact noOuter hjunction.1
    · have hsub : actualOwners D c x ⊆ {p.owner,i} := by
        intro k hk
        let face : IncidentFace D c x := ⟨some k,hk⟩
        rcases hall face with h | h
        · have heq : k = p.owner := Option.some.inj (congrArg Subtype.val h)
          subst k
          exact Finset.mem_insert_self _ _
        · have heq : k = i := Option.some.inj ((congrArg Subtype.val h).trans hiTag)
          exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr heq)
      have hle := Finset.card_le_card hsub
      rw [htriple.2] at hle
      simp [hiNe] at hle
  have hc := three_owners_card hi hiOwn hjOwn hiNe hjNe hij
  have hx := placedSubset D c p.owner
    (frontierPlacedSubset D c p.owner ((mem_actualOwners D c x p.owner).mp hi))
  refine ⟨?_, ?_⟩
  · by_cases h : x ∈ interior (outerRegion c)
    · exact Or.inl ⟨h, hc⟩
    · refine Or.inr ⟨⟨?_, by omega⟩,hc⟩
      rw [(outerClosed D c).frontier_eq]
      exact ⟨hx,h⟩
  · have hsub : ({p.owner,i,j} : Finset (Fin 3)) ⊆ actualOwners D c x := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      · exact hi
      · exact hiOwn
      · exact hjOwn
    have heq : ({p.owner,i,j} : Finset (Fin 3)) = actualOwners D c x := by
      apply Finset.eq_of_subset_of_card_le hsub
      simp [hc, hiNe, hjNe, hij]
    intro k hk
    rw [← heq] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact FlagSupported.no_twoStraightGerms S L a rfl hmain.1
    · exact FlagSupported.no_twoStraightGerms S L (L.partner a) hiTag
        ⟨i,hiTag,hiSupport⟩
    · exact FlagSupported.no_twoStraightGerms S L (L.partner b) hjTag
        ⟨j,hjTag,hjSupport⟩

end CurvedDudeney.Beta
