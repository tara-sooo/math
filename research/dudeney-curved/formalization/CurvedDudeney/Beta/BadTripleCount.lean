import CurvedDudeney.Beta.AddedPortExistence
import CurvedDudeney.Beta.SupportSiteCount
import CurvedDudeney.Eta.EnumerationFree.Terminal

set_option autoImplicit false

noncomputable section
namespace CurvedDudeney.Beta
open Set Alpha
open scoped BigOperators

def residualPortSite {D : Three} (p : ResidualPort D) : Placement × Plane :=
  (p.2, physical p.2 p.1)

theorem badTriple_of_residualMarkedPort {D : Three} {I : Incidence D} {F : Skeleton I}
    (J : IncidenceGeometry I) (S : SkeletonCertificate F) (C : ClosureDecomposition F)
    {p : ResidualPort D} (hp : p ∈ residualMarkedPorts F) :
    BadTriple D (residualPortSite p).1 (residualPortSite p).2 := by
  obtain ⟨hcut,hmark⟩ := (residualMarkedPorts_exact F p).mp hp
  exact marked_twoSidedSupport_badTriple J S C p.2 p.1
    ((residualCuts_exact F p.1).mp hcut).1 hmark

theorem residualMarkedPorts_at_site_odd {D : Three} {I : Incidence D} {F : Skeleton I}
    (J : IncidenceGeometry I) (S : SkeletonCertificate F) (C : ClosureDecomposition F)
    (v : Placement × Plane) (hv : v ∈ (residualMarkedPorts F).image residualPortSite) :
    ((residualMarkedPorts F).filter (fun p => residualPortSite p = v)).card = 1 ∨
      ((residualMarkedPorts F).filter (fun p => residualPortSite p = v)).card = 3 := by
  classical
  obtain ⟨c,x⟩ := v
  let A := (residualMarkedPorts F).filter (fun p => residualPortSite p = (c,x))
  let P := A.image (fun p => p.1.owner)
  have hvA : A.Nonempty := by
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hv
    exact ⟨p,Finset.mem_filter.mpr ⟨hp,he⟩⟩
  obtain ⟨p,hp⟩ := hvA
  obtain ⟨hpM,hps⟩ := Finset.mem_filter.mp hp
  have hbad := badTriple_of_residualMarkedPort J S C hpM
  rw [hps] at hbad
  have hc : (actualOwners D c x).card = 3 := by
    rcases hbad.1 with h | h
    · exact h.2
    · exact h.2
  obtain ⟨T⟩ := actualTwoCuts D c
  obtain ⟨L⟩ := actualFlagLink_exists (x := x) T
  have exactOwner (f : IncidentFace D c x) (i : Fin 3) (hf : f.val = some i) :
      i ∈ P ↔ FaceSupported F L f := by
    constructor
    · intro hi
      obtain ⟨⟨q,d⟩,hq,hown⟩ := Finset.mem_image.mp hi
      obtain ⟨hm,hloc⟩ := Finset.mem_filter.mp hq
      have hdc : d = c := congrArg Prod.fst hloc
      subst d
      have he : physical c q = x := congrArg Prod.snd hloc
      subst x
      have hcut := (residualMarkedPorts_exact F (q,c)).mp hm
      exact (twoSidedSupport_iff_flags C q L f (hf.trans (congrArg some hown).symm)).mp
        ((residualCuts_exact F q).mp hcut.1).1
    · intro hs
      have hown : i ∈ actualOwners D c x := by
        have hh := f.property
        rw [hf] at hh
        exact hh
      obtain ⟨q,hq,he⟩ := J.allPlacedBoundary c x i hown
      have hm : q.point ∈ I.marks c q.owner := (J.markExact c q).mpr
        (he.symm ▸ actualMark_of_three_owners hc)
      subst x
      have hsupport := (twoSidedSupport_iff_flags C q L f
        (hf.trans (congrArg some hq).symm)).mpr hs
      refine Finset.mem_image.mpr ⟨(q,c), Finset.mem_filter.mpr ⟨?_,rfl⟩, hq⟩
      exact (residualMarkedPorts_exact F (q,c)).mpr
        ⟨(residualCuts_exact F q).mpr ⟨hsupport, c, hm⟩, hm⟩
  have hcard : P.card = A.card := Finset.card_image_of_injOn (by
    intro q hq r hr ho
    have he := (Finset.mem_filter.mp hq).2.trans (Finset.mem_filter.mp hr).2.symm
    have hcolor : q.2 = r.2 := congrArg Prod.fst he
    have hphysical : physical q.2 q.1 = physical q.2 r.1 := by
      have h : physical q.2 q.1 = physical r.2 r.1 := congrArg Prod.snd he
      rwa [hcolor] at h ⊢
    exact Prod.ext (physical_same_owner_injective q.2 ho hphysical) hcolor)
  rcases supported_owners_odd J S T L P hc exactOwner (hvA.image _) with h | h
  · left
    exact hcard.symm.trans h
  · right
    exact hcard.symm.trans h.1

/-- Whole matching of the independently refined partitions supplies the
one missing parity input. The ensuing two bad sites are actual triples. -/
theorem twoBadTriples_of_added_even {D : Three} {I : Incidence D} {F : Skeleton I}
    (J : IncidenceGeometry I) (S : SkeletonCertificate F) (C : ClosureDecomposition F)
    (heven : (residualAddedPorts F).card % 2 = 0) (hinf : ¬ FiniteResidual F) :
    TwoBadTriples D := by
  classical
  let M := residualMarkedPorts F
  let A := M.image residualPortSite
  let weight (v : Placement × Plane) := (M.filter (fun p => residualPortSite p = v)).card
  have hbad (v : Placement × Plane) (hv : v ∈ A) : BadTriple D v.1 v.2 := by
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hv
    exact he ▸ badTriple_of_residualMarkedPort J S C hp
  have hbound : A.card ≤ 3 := by
    have hsub : A ⊆ Eta.tripleSites J := fun v hv =>
      (Eta.mem_tripleSites J v.1 v.2).mpr (hbad v hv).1
    exact (Finset.card_le_card hsub).trans (Eta.total_triple_budget J)
  have hsum : (∑ v ∈ A, weight v) = M.card := by
    unfold weight
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    have hall : M.filter (fun p => residualPortSite p ∈ A) = M := by
      apply Finset.filter_eq_self.mpr
      exact fun p hp => Finset.mem_image_of_mem _ hp
    rw [hall]
  obtain ⟨pairs,hcount⟩ := residualPorts_count J S
  have hle := residualAdded_le_marked F
  have hpos := residualAdded_pos_of_infinite J S C hinf
  have hMpos : 0 < M.card := hpos.trans_le hle
  have hMeven : M.card % 2 = 0 := by
    change (residualMarkedPorts F).card % 2 = 0
    omega
  have hA := two_active_sites_of_odd_contributions A weight
    (residualMarkedPorts_at_site_odd J S C) hbound (hsum.symm ▸ hMpos) (hsum.symm ▸ hMeven)
  obtain ⟨v,hv,w,hw,hn⟩ := Finset.one_lt_card.mp (show 1 < A.card by omega)
  exact ⟨v.1,w.1,v.2,w.2,hn,hbad v hv,hbad w hw⟩

end CurvedDudeney.Beta
