import CurvedDudeney.Beta.ResidualTransport

set_option autoImplicit false

noncomputable section
namespace CurvedDudeney.Beta
open Set

/-- Cutpoints and whole selected segments that delimit an unselected
residual interval on each actual intrinsic boundary. -/
def residualBarrier {D : Three} {I : Incidence D} (F : Skeleton I) (i : Fin 3) :
    Set Plane :=
  {x | ∃ a ∈ F.selected, a.owner = i ∧ x ∈ a.arc.carrier} ∪
    {x | ∃ p ∈ F.residual, p.owner = i ∧ p.point = x}

theorem residualBarrier_mem_point {D : Three} {I : Incidence D} (F : Skeleton I)
    (p : IntrinsicPoint D) :
    p.point ∈ residualBarrier F p.owner ↔ Selected F p ∨ p ∈ F.residual := by
  constructor
  · rintro (hs | ⟨q, hq, ho, he⟩)
    · exact Or.inl hs
    · exact Or.inr ((intrinsic_eq ho he) ▸ hq)
  · rintro (hs | hr)
    · exact Or.inl hs
    · exact Or.inr ⟨p, hr, rfl, rfl⟩

theorem residualBarrier_closed {D : Three} {I : Incidence D}
    (F : Skeleton I) (hf : FiniteResidual F) (i : Fin 3) :
    IsClosed (residualBarrier F i) := by
  classical
  let S := {a : IntrinsicArc D // a ∈ F.selected ∧ a.owner = i}
  have hFinite : ({a : IntrinsicArc D | a ∈ F.selected ∧ a.owner = i} :
      Set (IntrinsicArc D)).Finite := by
    apply F.selected.toFinset.finite_toSet.subset
    intro a ha
    exact List.mem_toFinset.mpr ha.1
  letI : Finite S := hFinite
  have hLeft : {x | ∃ a ∈ F.selected, a.owner = i ∧ x ∈ a.arc.carrier} =
      ⋃ a : S, a.val.arc.carrier := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion]
    exact ⟨fun ⟨a, ha, ho, hx⟩ => ⟨⟨a, ha, ho⟩, hx⟩,
      fun ⟨a, hx⟩ => ⟨a.val, a.property.1, a.property.2, hx⟩⟩
  have hRight : ({x | ∃ p ∈ F.residual, p.owner = i ∧ p.point = x} : Set Plane).Finite := by
    apply ((show F.residual.Finite from hf).image (fun p : IntrinsicPoint D => p.point)).subset
    rintro x ⟨p, hp, _, rfl⟩
    exact ⟨p, hp, rfl⟩
  unfold residualBarrier
  rw [hLeft]
  exact (isClosed_iUnion_of_finite fun a => (isCompact_range a.val.arc.continuous).isClosed).union
    hRight.isClosed

theorem residualBarrier_ordinary_iff {D : Three} {I : Incidence D}
    {F : Skeleton I} (S : SkeletonCertificate F) {c : Placement}
    {p q : IntrinsicPoint D} (h : Ordinary I c p q) :
    p.point ∈ residualBarrier F p.owner ↔ q.point ∈ residualBarrier F q.owner := by
  rw [residualBarrier_mem_point, residualBarrier_mem_point]
  exact or_congr (S.ordinaryClosed c p q h) (residual_ordinary_iff S h)

theorem unmarked_of_outside_residualBarrier {D : Three} {I : Incidence D}
    {F : Skeleton I} (S : SkeletonCertificate F) {p : IntrinsicPoint D}
    (hp : p.point ∉ residualBarrier F p.owner) : ¬ Marked I p := by
  have hn := fun h => hp ((residualBarrier_mem_point F p).mpr h)
  apply unmarked_of_outside_seed S _ (fun h => hn (Or.inl h))
  intro hs
  exact hn (Or.inr ((S.residualExact p).mpr ⟨p, hs, Relation.ReflTransGen.refl⟩))

/-- An intrinsic occurrence outside the selected and residual parts is
ordinary in each placement. -/
theorem ordinary_of_outside_residualBarrier {D : Three} {I : Incidence D}
    {F : Skeleton I} (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    (c : Placement) (p : IntrinsicPoint D) (hp : p.point ∉ residualBarrier F p.owner) :
    ∃ q : IntrinsicPoint D, Ordinary I c p q := by
  have hm : p.point ∉ I.marks c p.owner :=
    fun h => unmarked_of_outside_residualBarrier S hp ⟨c, h⟩
  apply ordinary_exists_of_not_exterior J c p hm
  intro he
  apply hp
  exact (residualBarrier_mem_point F p).mpr
    (Or.inl (S.outerCovered c p (Alpha.unmarkedExteriorStraight J c p hm he)))

/-- The ordinary isometry transports an entire unselected interval to
another such interval. The transported endpoints are forced to belong
to the new cut set, even when one of them is a mark. -/
theorem residual_interval_match {D : Three} {I : Incidence D}
    {F : Skeleton I} (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    (a : IntrinsicArc D) (c : Placement)
    (ha : Disjoint (arcOpen a.arc) (residualBarrier F a.owner))
    (hEnd : ∀ e : Bool, arcEnd a.arc e ∈ residualBarrier F a.owner) :
    ∃ b : IntrinsicArc D, b.owner ≠ a.owner ∧ arcPhysical c b = arcPhysical c a ∧
      Disjoint (arcOpen b.arc) (residualBarrier F b.owner) ∧
      (∀ e : Bool, arcEnd b.arc e ∈ residualBarrier F b.owner) := by
  obtain ⟨x, hx⟩ := (Alpha.arc_upstream a.arc).nonempty_diff
  let p : IntrinsicPoint D := ⟨a.owner, x, a.boundary hx.1⟩
  obtain ⟨q, hq⟩ := ordinary_of_outside_residualBarrier J S c p
    (fun h => Set.disjoint_left.mp ha hx h)
  let g := ordinaryTransport D c a.owner q.owner
  have hu (y : Plane) (hy : y ∈ arcOpen a.arc) : y ∉ I.marks c a.owner := by
    intro hm
    let z : IntrinsicPoint D := ⟨a.owner, y, a.boundary hy.1⟩
    exact unmarked_of_outside_residualBarrier (p := z) S
      (fun hb => Set.disjoint_left.mp ha hy hb) ⟨c, hm⟩
  have htransfer := ordinary_whole_open_arc J a c hu (p := p) (q := q) rfl hx hq
  let b := isometryArc g a.arc
  have hOpen : arcOpen b ⊆ frontier (D.pieces q.owner) \ residualBarrier F q.owner := by
    intro y hy
    change y ∈ arcOpen (isometryArc g a.arc) at hy
    rw [isometryArc_open] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨w, hwo, hwp, hw⟩ := htransfer z hz
    constructor
    · rw [← hwp, ← hwo]
      exact w.onBoundary
    · intro hB
      rw [← hwp, ← hwo] at hB
      exact Set.disjoint_left.mp ha hz ((residualBarrier_ordinary_iff S hw).mpr hB)
  have hbound : b.carrier ⊆ frontier (D.pieces q.owner) := by
    rw [← closure_arcOpen b]
    exact closure_minimal (hOpen.trans sdiff_subset) isClosed_frontier
  let B : IntrinsicArc D := ⟨q.owner, b, hbound⟩
  have hphysical : arcPhysical c B = arcPhysical c a := by
    rw [arcPhysical_image, arcPhysical_image]
    change placementMotion D c q.owner '' (isometryArc g a.arc).carrier =
      placementMotion D c a.owner '' a.arc.carrier
    rw [isometryArc_carrier, image_image]
    have he : (placementMotion D c q.owner : Plane → Plane) ∘ g =
        (placementMotion D c a.owner : Plane → Plane) :=
      funext (ordinaryTransport_actual D c a.owner q.owner)
    rw [he]
  refine ⟨B, hq.1.symm, hphysical, ?_, ?_⟩
  · exact Set.disjoint_left.mpr (fun _ hy hB => (hOpen hy).2 hB)
  · intro e
    have he : arcEnd b e = g (arcEnd a.arc e) := by cases e <;> rfl
    change arcEnd b e ∈ residualBarrier F q.owner
    by_contra hn
    let u : IntrinsicPoint D := ⟨a.owner, arcEnd a.arc e, a.boundary (arcEnd_mem a.arc e)⟩
    let v : IntrinsicPoint D := ⟨q.owner, arcEnd b e, hbound (arcEnd_mem b e)⟩
    have hphys : physical c u = physical c v := by
      rw [physical_eq_motion, physical_eq_motion]
      change placementMotion D c a.owner (arcEnd a.arc e) =
        placementMotion D c q.owner (arcEnd b e)
      rw [he, ordinaryTransport_actual]
    have hv : v.point ∉ I.marks c v.owner :=
      fun hm => unmarked_of_outside_residualBarrier (p := v) S hn ⟨c, hm⟩
    have huw : Ordinary I c u v :=
      ⟨hq.1, hphys, fun hm => hv ((marks_match J hphys).mp hm), hv⟩
    exact hn ((residualBarrier_ordinary_iff S huw).mp (hEnd e))

end CurvedDudeney.Beta
