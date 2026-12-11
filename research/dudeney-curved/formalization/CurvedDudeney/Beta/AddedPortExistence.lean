import CurvedDudeney.Beta.ResidualPorts
import CurvedDudeney.Beta.ClosureDecomposition

set_option autoImplicit false

noncomputable section
namespace CurvedDudeney.Beta
open Set

/-- A point in the open part of a supported arc has a two-sided
neighborhood in the support. -/
theorem twoSidedSupport_of_decomposition_arc {D : Three} {I : Incidence D} {F : Skeleton I}
    (C : ClosureDecomposition F) {a : IntrinsicArc D} (ha : a ∈ C.arcs)
    {p : IntrinsicPoint D} (howner : p.owner = a.owner) (hp : p.point ∈ arcOpen a.arc) :
    TwoSidedSupport F p := by
  obtain ⟨V, hV, hOpen⟩ := arcOpen_relative_jordan
    (Alpha.jordanPieceTopology _ (D.jordan a.owner)).2.2.2.2 a.arc a.boundary
  have hpV : p.point ∈ V := (hOpen ▸ hp).2
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV p.point hpV
  refine ⟨r, hr, ?_⟩
  intro x hx
  have hxB : x ∈ frontier (D.pieces a.owner) := howner ▸ hx.1
  have hxA : x ∈ arcOpen a.arc := hOpen.symm ▸ And.intro hxB (hball hx.2)
  exact (C.supportExact p.owner).symm ▸
    (show x ∈ {y | ∃ b ∈ C.arcs, b.owner = p.owner ∧ y ∈ b.arc.carrier} from
      ⟨a, ha, howner.symm, hxA.1⟩)

/-- If there are no added ports, every unmarked two-sided supported
point lies in an unmarked ordinary pocket. Only finitely many residual
points can lie outside that pocket. -/
theorem residualAdded_pos_of_infinite {D : Three} {I : Incidence D} {F : Skeleton I}
    (J : IncidenceGeometry I) (S : SkeletonCertificate F) (C : ClosureDecomposition F)
    (hinf : ¬ FiniteResidual F) : 0 < (residualAddedPorts F).card := by
  classical
  by_contra hn
  have hnone (x : ResidualPort D) : x ∉ residualAddedPorts F := fun hx =>
    hn (Finset.card_pos.mpr ⟨x, hx⟩)
  let U : Set (IntrinsicPoint D) := {p | TwoSidedSupport F p ∧ ¬ Marked I p}
  have hpaired : ∀ p ∈ U, ∀ c : Placement, ∃ q ∈ U, Ordinary I c p q := by
    intro p hp c
    have hu : p.point ∉ I.marks c p.owner := fun h => hp.2 ⟨c, h⟩
    have he := residualClosure_unmarked_not_exterior J S c p (twoSidedSupport_mem_closure hp.1) hu
    obtain ⟨q, hq⟩ := ordinary_exists_of_not_exterior J c p hu he
    have hqs := twoSidedSupport_forward J S hq hp.1
    have hqm : ¬ Marked I q := by
      intro hm
      apply hnone (q, c)
      exact (residualAddedPorts_exact F (q, c)).mpr
        ⟨(residualCuts_exact F q).mpr ⟨hqs, hm⟩, hq.2.2.2, p, ordinary_symm hq, hp.1, hp.2⟩
    exact ⟨q, ⟨hqs, hqm⟩, hq⟩
  have hmiss : ∀ p ∈ U, p ∉ F.residual := fun _ hp =>
    residual_misses_ordinary_pocket J S U (fun _ h => h.2) hpaired hp
  let Arcs := {a : IntrinsicArc D // a ∈ C.arcs}
  have hArcs : ({a : IntrinsicArc D | a ∈ C.arcs} : Set (IntrinsicArc D)).Finite := by
    apply (C.arcs.toFinset.finite_toSet).subset
    intro a ha
    exact List.mem_toFinset.mpr ha
  letI : Finite Arcs := hArcs
  let start (a : IntrinsicArc D) : IntrinsicPoint D :=
    ⟨a.owner, a.arc.start, a.boundary (arcEnd_mem a.arc false)⟩
  let finish (a : IntrinsicArc D) : IntrinsicPoint D :=
    ⟨a.owner, a.arc.finish, a.boundary (arcEnd_mem a.arc true)⟩
  let ends : Set (IntrinsicPoint D) := ⋃ a : Arcs, ({start a.val, finish a.val} : Set (IntrinsicPoint D))
  have hEnds : ends.Finite := Set.finite_iUnion fun _ => (Set.finite_singleton _).insert _
  apply hinf
  apply (marked_finite.union (C.isolated.finite_toSet.union hEnds)).subset
  intro p hp
  by_cases hm : Marked I p
  · exact Or.inl hm
  right
  have hk : p.point ∈ residualClosure F p.owner := subset_closure ⟨p, hp, rfl, rfl⟩
  rw [C.closureExact] at hk
  rcases hk with hsupport | ⟨q, hq, hqo, hqp⟩
  · rw [C.supportExact] at hsupport
    obtain ⟨a, ha, hown, hac⟩ := hsupport
    right
    refine mem_iUnion.mpr ⟨⟨a, ha⟩, ?_⟩
    have he : p.point ∈ ({a.arc.start, a.arc.finish} : Set Plane) := by
      by_contra hnot
      apply hmiss p _ hp
      exact ⟨twoSidedSupport_of_decomposition_arc C ha hown.symm ⟨hac, hnot⟩, hm⟩
    rcases Set.mem_insert_iff.mp he with hstart | hfinish
    · exact Or.inl (intrinsic_eq hown.symm hstart)
    · exact Or.inr (intrinsic_eq hown.symm (Set.mem_singleton_iff.mp hfinish))
  · exact Or.inl ((intrinsic_eq hqo hqp) ▸ hq)

end CurvedDudeney.Beta
