import CurvedDudeney.Beta.ResidualPorts
import CurvedDudeney.Beta.ResidualPartition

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

/-- Both sides of a two-sided supported point are internal. A putative
exterior germ would contain a nearby unmarked point still in the
closure, where ordinary interior transport has already been proved. -/
theorem no_exterior_germ_of_twoSidedSupport {D : Three} {I : Incidence D} {F : Skeleton I}
    (J : IncidenceGeometry I) (S : SkeletonCertificate F) {c : Placement}
    (T : TwoCuts (outerRegion c) (D.placed c)) {p : IntrinsicPoint D}
    (hp : TwoSidedSupport F p) (a : Arc) (ha : a.start = physical c p)
    (howner : a.carrier ⊆ frontier (D.placed c p.owner)) :
    ¬ ∃ ε : ℝ, 0 < ε ∧
      a.carrier ∩ Metric.ball (physical c p) ε ⊆ frontier (outerRegion c) := by
  rintro ⟨ε, hε, hout⟩
  obtain ⟨r, hr, hsupport⟩ := hp
  obtain ⟨δ, hδ, hmark⟩ := Alpha.actualMarks_isolated T (physical c p)
  obtain ⟨y, hy, hyNear, hyne⟩ :=
    Alpha.germ_nonstart_in_ball a ha (lt_min hr (lt_min hδ hε))
  have hY : dist y (physical c p) < min r (min δ ε) := Metric.mem_ball.mp hyNear
  have hyδ : y ∈ Metric.ball (physical c p) δ := Metric.mem_ball.mpr
    (hY.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hyε : y ∈ Metric.ball (physical c p) ε := Metric.mem_ball.mpr
    (hY.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hactual : p.owner ∈ actualOwners D c y := (mem_actualOwners D c y p.owner).mpr (howner hy)
  obtain ⟨q, hqo, hqy⟩ := J.allPlacedBoundary c y p.owner hactual
  have hd : dist q.point p.point = dist y (physical c p) := by
    rw [← hqy, physical_eq_motion c q, physical_eq_motion c p, hqo,
      (placementMotion D c p.owner).isometry.dist_eq]
  have hqNear : q.point ∈ Metric.ball p.point r := Metric.mem_ball.mpr (by
    rw [hd]
    exact hY.trans_le (min_le_left _ _))
  have hqb : q.point ∈ frontier (D.pieces p.owner) := hqo ▸ q.onBoundary
  have hqK : q.point ∈ residualClosure F q.owner := by
    rw [hqo]
    exact (hsupport ⟨hqb, hqNear⟩).1
  have hqMark : q.point ∉ I.marks c q.owner := by
    intro h
    have he := (J.markExact c q).mp h
    rw [hqy] at he
    exact hmark y hyδ hyne he
  have hqOuter : physical c q ∈ frontier (outerRegion c) := by
    rw [hqy]
    exact hout ⟨hy, hyε⟩
  exact residualClosure_unmarked_not_exterior J S c q hqK hqMark hqOuter

end CurvedDudeney.Beta
