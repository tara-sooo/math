import CurvedDudeney.Beta.ResidualPorts
import CurvedDudeney.Beta.ClosureDecomposition

set_option autoImplicit false

noncomputable section
namespace CurvedDudeney.Beta
open Set

/-- At a two-sided material endpoint, neither one-sided germ is
straight. Otherwise a nearby open point of the straight interval would
belong to the residual closure. -/
theorem noStraightGerm_of_twoSidedSupport {D : Three} {I : Incidence D} {F : Skeleton I}
    (S : SkeletonCertificate F) {p : IntrinsicPoint D} (hp : TwoSidedSupport F p) :
    ¬ StraightGerm p := by
  rintro ⟨a, howner, hstraight, hend⟩
  obtain ⟨r, hr, hball⟩ := hp
  have hpc : p.point ∈ a.arc.carrier := by
    rcases hend with he | he
    · rw [he]
      exact arcEnd_mem a.arc false
    · rw [he]
      exact arcEnd_mem a.arc true
  have hpCl : p.point ∈ closure (arcOpen a.arc) := by rwa [closure_arcOpen]
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp hpCl r hr
  have hyB : y ∈ Metric.ball p.point r := Metric.mem_ball.mpr (by rwa [dist_comm])
  have hyF : y ∈ frontier (D.pieces p.owner) := howner ▸ a.boundary hy.1
  have hyCl := (hball ⟨hyF, hyB⟩).1
  exact Set.disjoint_left.mp (residualClosure_noStraightInterior S a hstraight)
    hy (howner.symm ▸ hyCl)

/-- The residual support in the plane of one of the two placements. -/
def placedSupport {D : Three} {I : Incidence D} (F : Skeleton I) (c : Placement) (i : Fin 3) :
    Set Plane :=
  placementMotion D c i '' residualSupport F i

theorem mem_placedSupport_at_physical {D : Three} {I : Incidence D} (F : Skeleton I)
    (c : Placement) (p : IntrinsicPoint D) :
    physical c p ∈ placedSupport F c p.owner ↔ p.point ∈ residualSupport F p.owner := by
  unfold placedSupport
  rw [physical_eq_motion]
  constructor
  · rintro ⟨y, hy, he⟩
    exact (placementMotion D c p.owner).injective he ▸ hy
  · intro h
    exact ⟨p.point, h, rfl⟩

theorem placedSupport_ordinary_iff {D : Three} {I : Incidence D}
    {F : Skeleton I} (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    {c : Placement} {y : Plane} {i j : Fin 3}
    (hi : i ∈ actualOwners D c y) (hj : j ∈ actualOwners D c y)
    (hne : i ≠ j) (hy : ¬ ActualMark D c y) :
    y ∈ placedSupport F c i ↔ y ∈ placedSupport F c j := by
  obtain ⟨p, hpo, hpy⟩ := J.allPlacedBoundary c y i hi
  obtain ⟨q, hqo, hqy⟩ := J.allPlacedBoundary c y j hj
  have unmarked (v : IntrinsicPoint D) (hv : physical c v = y) :
      v.point ∉ I.marks c v.owner := by
    intro h
    exact hy (hv ▸ (J.markExact c v).mp h)
  have hOrd : Ordinary I c p q :=
    ⟨fun h => hne (hpo.symm.trans (h.trans hqo)), hpy.trans hqy.symm,
      unmarked p hpy, unmarked q hqy⟩
  have hp : y ∈ placedSupport F c i ↔ p.point ∈ residualSupport F p.owner := by
    rw [← hpo, ← hpy]
    exact mem_placedSupport_at_physical F c p
  have hq : y ∈ placedSupport F c j ↔ q.point ∈ residualSupport F q.owner := by
    rw [← hqo, ← hqy]
    exact mem_placedSupport_at_physical F c q
  exact hp.trans ((residualSupport_ordinary_iff J S hOrd).trans hq.symm)

theorem placedSupport_closed {D : Three} {I : Incidence D} {F : Skeleton I}
    (C : ClosureDecomposition F) (c : Placement) (i : Fin 3) :
    IsClosed (placedSupport F c i) := by
  classical
  let A := {a : IntrinsicArc D // a ∈ C.arcs ∧ a.owner = i}
  have hFinite : ({a : IntrinsicArc D | a ∈ C.arcs ∧ a.owner = i} : Set (IntrinsicArc D)).Finite :=
    C.arcs.toFinset.finite_toSet.subset (fun _ ha => List.mem_toFinset.mpr ha.1)
  letI : Finite A := hFinite
  have he : residualSupport F i = ⋃ a : A, a.val.arc.carrier := by
    rw [C.supportExact]
    ext x
    simp only [mem_setOf_eq, mem_iUnion]
    exact ⟨fun ⟨a, ha, ho, hx⟩ => ⟨⟨a, ha, ho⟩, hx⟩,
      fun ⟨a, hx⟩ => ⟨a.val, a.property.1, a.property.2, hx⟩⟩
  have hcompact : IsCompact (residualSupport F i) := by
    rw [he]
    exact isCompact_iUnion fun a => isCompact_range a.val.arc.continuous
  exact (hcompact.image (placementMotion D c i).continuous).isClosed

theorem twoSidedSupport_iff_placed {D : Three} {I : Incidence D} {F : Skeleton I}
    (c : Placement) (p : IntrinsicPoint D) :
    TwoSidedSupport F p ↔ ∃ r : ℝ, 0 < r ∧
      frontier (D.placed c p.owner) ∩ Metric.ball (physical c p) r ⊆ placedSupport F c p.owner := by
  let f := placementMotion D c p.owner
  have hphys : physical c p = f p.point := physical_eq_motion c p
  constructor
  · rintro ⟨r, hr, hb⟩
    refine ⟨r, hr, ?_⟩
    intro y hy
    let z := f.symm y
    have hz : f z = y := f.apply_symm_apply y
    have hzB : z ∈ frontier (D.pieces p.owner) := by
      apply (placed_frontier_iff D c p.owner z).mp
      change f z ∈ frontier (D.placed c p.owner)
      exact hz.symm ▸ hy.1
    have hzNear : z ∈ Metric.ball p.point r := by
      apply Metric.mem_ball.mpr
      have h := Metric.mem_ball.mp hy.2
      rw [hphys, ← hz, f.isometry.dist_eq] at h
      exact h
    exact ⟨z, hb ⟨hzB, hzNear⟩, hz⟩
  · rintro ⟨r, hr, hb⟩
    refine ⟨r, hr, ?_⟩
    intro z hz
    have hzB : f z ∈ frontier (D.placed c p.owner) :=
      (placed_frontier_iff D c p.owner z).mpr hz.1
    have hzNear : f z ∈ Metric.ball (physical c p) r := by
      rw [Metric.mem_ball, hphys, f.isometry.dist_eq]
      exact Metric.mem_ball.mp hz.2
    obtain ⟨y, hy, he⟩ := hb ⟨hzB, hzNear⟩
    exact f.injective he ▸ hy

/-- Only the punctured one-sided germ is tested. The base point itself
may be marked in the chosen placement. -/
def GermSupported {D : Three} {I : Incidence D} (F : Skeleton I)
    (c : Placement) (i : Fin 3) (x : Plane) (a : Arc) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧
    (a.carrier ∩ Metric.ball x ρ) \ {x} ⊆ placedSupport F c i

theorem GermSupported.not_exterior {D : Three} {I : Incidence D}
    {F : Skeleton I} (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    {c : Placement} (T : TwoCuts (outerRegion c) (D.placed c))
    {x : Plane} {i : Fin 3} {a : Arc} (ha : a.start = x)
    (haB : a.carrier ⊆ frontier (D.placed c i)) (hSup : GermSupported F c i x a) :
    ¬ ∃ ε : ℝ, 0 < ε ∧ a.carrier ∩ Metric.ball x ε ⊆ frontier (outerRegion c) := by
  rintro ⟨ε, hε, hout⟩
  obtain ⟨r, hr, hsupport⟩ := hSup
  obtain ⟨δ, hδ, hmark⟩ := Alpha.actualMarks_isolated T x
  obtain ⟨y, hy, hyNear, hyne⟩ :=
    Alpha.germ_nonstart_in_ball a ha (lt_min hr (lt_min hδ hε))
  have hY := Metric.mem_ball.mp hyNear
  have hyδ : y ∈ Metric.ball x δ := Metric.mem_ball.mpr
    (hY.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hyε : y ∈ Metric.ball x ε := Metric.mem_ball.mpr
    (hY.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hyS := hsupport
    ⟨⟨hy, Metric.mem_ball.mpr (hY.trans_le (min_le_left _ _))⟩, hyne⟩
  have hi := (mem_actualOwners D c y i).mpr (haB hy)
  obtain ⟨q, hqo, hqy⟩ := J.allPlacedBoundary c y i hi
  have hqS : physical c q ∈ placedSupport F c q.owner := by rw [hqy, hqo]; exact hyS
  have hqK := ((mem_placedSupport_at_physical F c q).mp hqS).1
  have hqMark : q.point ∉ I.marks c q.owner := by
    intro h
    have he := (J.markExact c q).mp h
    rw [hqy] at he
    exact hmark y hyδ hyne he
  have hqOuter : physical c q ∈ frontier (outerRegion c) := by
    rw [hqy]
    exact hout ⟨hy, hyε⟩
  exact residualClosure_unmarked_not_exterior J S c q hqK hqMark hqOuter

theorem no_exterior_germ_of_twoSidedSupport {D : Three} {I : Incidence D} {F : Skeleton I}
    (J : IncidenceGeometry I) (S : SkeletonCertificate F) {c : Placement}
    (T : TwoCuts (outerRegion c) (D.placed c)) {p : IntrinsicPoint D}
    (hp : TwoSidedSupport F p) (a : Arc) (ha : a.start = physical c p)
    (howner : a.carrier ⊆ frontier (D.placed c p.owner)) :
    ¬ ∃ ε : ℝ, 0 < ε ∧
      a.carrier ∩ Metric.ball (physical c p) ε ⊆ frontier (outerRegion c) := by
  obtain ⟨r, hr, hnear⟩ := (twoSidedSupport_iff_placed c p).mp hp
  exact GermSupported.not_exterior J S T ha howner
    ⟨r, hr, fun _ hy => hnear ⟨howner hy.1.1, hy.1.2⟩⟩

theorem GermSupported.across {D : Three} {I : Incidence D}
    {F : Skeleton I} (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    {c : Placement} (T : TwoCuts (outerRegion c) (D.placed c))
    {x : Plane} {i j : Fin 3} {a b : Arc}
    (ha : a.carrier ⊆ frontier (D.placed c i))
    (hb : b.carrier ⊆ frontier (D.placed c j))
    (hne : i ≠ j) (hm : SameGermAt x a b)
    (hSup : GermSupported F c i x a) : GermSupported F c j x b := by
  obtain ⟨r, hr, hsupport⟩ := hSup
  obtain ⟨ρ, hρ, hmatch⟩ := hm
  obtain ⟨δ, hδ, hmark⟩ := Alpha.actualMarks_isolated T x
  refine ⟨min r (min ρ δ), lt_min hr (lt_min hρ hδ), ?_⟩
  intro y hy
  have hsmall := Metric.mem_ball.mp hy.1.2
  have hρB : y ∈ Metric.ball x ρ := Metric.mem_ball.mpr
    (hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hδB : y ∈ Metric.ball x δ := Metric.mem_ball.mpr
    (hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have haY : y ∈ a.carrier := (hmatch.ge ⟨hy.1.1, hρB⟩).1
  have hi := (mem_actualOwners D c y i).mpr (ha haY)
  have hj := (mem_actualOwners D c y j).mpr (hb hy.1.1)
  have hSupY := hsupport
    ⟨⟨haY, Metric.mem_ball.mpr (hsmall.trans_le (min_le_left _ _))⟩, hy.2⟩
  exact (placedSupport_ordinary_iff J S hi hj hne (hmark y hδB hy.2)).mp hSupY

/-- A supported branch cannot have a straight germ. Truncate the
straightness witness inside the supporting neighborhood and pull it
back to a genuine straight subarc of the intrinsic boundary. -/
theorem GermSupported.not_straight {D : Three} {I : Incidence D} {F : Skeleton I}
    (S : SkeletonCertificate F) {c : Placement} {i : Fin 3} {x : Plane} {a : Arc}
    (ha : a.start = x) (haB : a.carrier ⊆ frontier (D.placed c i))
    (hSup : GermSupported F c i x a) : ¬ LocallyStraightGerm a := by
  rintro ⟨b, hb, hbStart, hMatch⟩
  rw [ha] at hMatch
  obtain ⟨r, hr, hsupport⟩ := hSup
  obtain ⟨δ, hδ, hmatch⟩ := hMatch
  have hxB : b.start = x := hbStart.trans ha
  obtain ⟨y, hy, hyNear, hyne⟩ := Alpha.germ_nonstart_in_ball b hxB (lt_min hr hδ)
  have hx : x ∈ b.carrier := hxB ▸ arcEnd_mem b false
  have hsub : segment ℝ x y ⊆ b.carrier := by
    have hconvex : Convex ℝ b.carrier := by
      rw [hb]
      exact convex_segment (𝕜 := ℝ) _ _
    exact hconvex.segment_subset hx hy
  have hball : segment ℝ x y ⊆ Metric.ball x (min r δ) :=
    (convex_ball x (min r δ)).segment_subset (Metric.mem_ball_self (lt_min hr hδ)) hyNear
  have hsegA : segment ℝ x y ⊆ a.carrier := fun z hz =>
    (hmatch.ge ⟨hsub hz, Metric.ball_subset_ball (min_le_right _ _) (hball hz)⟩).1
  let f := placementMotion D c i
  have hxy : f.symm x ≠ f.symm y := fun h => hyne (f.symm.injective h).symm
  let t := Alpha.straightSegmentArc (f.symm x) (f.symm y) hxy
  have htIm : f '' t.carrier = segment ℝ x y := by
    change f '' (Alpha.straightSegmentArc (f.symm x) (f.symm y) hxy).carrier = segment ℝ x y
    rw [Alpha.straightSegmentArc_carrier, isometry_segment, f.apply_symm_apply, f.apply_symm_apply]
  have htB : t.carrier ⊆ frontier (D.pieces i) := by
    intro z hz
    apply (placed_frontier_iff D c i z).mp
    have hzSeg : f z ∈ segment ℝ x y := htIm ▸ mem_image_of_mem f hz
    exact haB (hsegA hzSeg)
  let b' : IntrinsicArc D := ⟨i, t, htB⟩
  obtain ⟨z, hz⟩ := (Alpha.arc_upstream t).nonempty_diff
  have hzSeg : f z ∈ segment ℝ x y := htIm ▸ mem_image_of_mem f hz.1
  have htStart : t.start = f.symm x := by
    change f.symm x + (0 : ℝ) • (f.symm y - f.symm x) = f.symm x
    simp
  have hzne : f z ≠ x := by
    intro he
    have hzStart : z = t.start := f.injective (he.trans (by rw [htStart, f.apply_symm_apply]))
    exact hz.2 (Set.mem_insert_iff.mpr (Or.inl hzStart))
  obtain ⟨w, hw, hwe⟩ := hsupport
    ⟨⟨hsegA hzSeg, Metric.ball_subset_ball (min_le_left _ _) (hball hzSeg)⟩, hzne⟩
  have hzS : z ∈ residualSupport F i := f.injective hwe ▸ hw
  exact Set.disjoint_left.mp (residualClosure_noStraightInterior S b'
    (Alpha.straightSegmentArc_straight _ _ hxy)) hz hzS.1

theorem twoSidedSupport_iff_germs {D : Three} {I : Incidence D} {F : Skeleton I}
    (C : ClosureDecomposition F) (c : Placement) (p : IntrinsicPoint D)
    (G : BoundaryGerms D c (physical c p) p.owner) :
    TwoSidedSupport F p ↔
      GermSupported F c p.owner (physical c p) G.incoming ∧
        GermSupported F c p.owner (physical c p) G.outgoing := by
  let x := physical c p
  constructor
  · intro hp
    obtain ⟨r, hr, hnear⟩ := (twoSidedSupport_iff_placed c p).mp hp
    exact ⟨⟨r, hr, fun _ hy => hnear ⟨G.incomingBoundary hy.1.1, hy.1.2⟩⟩,
      ⟨r, hr, fun _ hy => hnear ⟨G.outgoingBoundary hy.1.1, hy.1.2⟩⟩⟩
  · rintro ⟨⟨r, hr, hin⟩, ⟨s, hs, hout⟩⟩
    obtain ⟨δ, hδ, hboundary⟩ := G.exhausts
    have hx : x ∈ placedSupport F c p.owner := by
      rw [← (placedSupport_closed C c p.owner).closure_eq]
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨y, hy, hball, hne⟩ :=
        Alpha.germ_nonstart_in_ball G.incoming G.incomingStart (lt_min hr hε)
      have hyR := Metric.mem_ball.mp hball
      refine ⟨y, hin ⟨⟨hy, Metric.mem_ball.mpr (hyR.trans_le (min_le_left _ _))⟩, hne⟩, ?_⟩
      rw [dist_comm]
      exact hyR.trans_le (min_le_right _ _)
    apply (twoSidedSupport_iff_placed c p).mpr
    refine ⟨min δ (min r s), lt_min hδ (lt_min hr hs), ?_⟩
    intro y hy
    by_cases he : y = x
    · exact he.symm ▸ hx
    have hd := Metric.mem_ball.mp hy.2
    have hyδ := Metric.mem_ball.mpr (hd.trans_le (min_le_left _ _))
    rcases (hboundary.le ⟨hy.1, hyδ⟩).1 with hA | hB
    · exact hin ⟨⟨hA, Metric.mem_ball.mpr
        (hd.trans_le ((min_le_right _ _).trans (min_le_left _ _)))⟩, he⟩
    · exact hout ⟨⟨hB, Metric.mem_ball.mpr
        (hd.trans_le ((min_le_right _ _).trans (min_le_right _ _)))⟩, he⟩

end CurvedDudeney.Beta
