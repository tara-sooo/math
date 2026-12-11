import CurvedDudeney.Beta.WholeResidualMatch
import CurvedDudeney.Beta.ResidualPartition

set_option autoImplicit false

noncomputable section
namespace CurvedDudeney.Beta
open Set

def residualIntervals {D : Three} {I : Incidence D} (F : Skeleton I) (i : Fin 3) :
    Set (Set Plane) :=
  {U | ∃ x ∈ frontier (D.pieces i) \ residualBarrier F i,
    U = connectedComponentIn (frontier (D.pieces i) \ residualBarrier F i) x}

theorem residualBarrier_subset_frontier {D : Three} {I : Incidence D}
    (F : Skeleton I) (i : Fin 3) : residualBarrier F i ⊆ frontier (D.pieces i) := by
  rintro x (⟨a, _, ha, hx⟩ | ⟨p, _, hp, rfl⟩)
  · exact ha ▸ a.boundary hx
  · exact hp ▸ p.onBoundary

theorem owner_selected_arc {D : Three} {I : Incidence D} {F : Skeleton I}
    (J : IncidenceGeometry I) (S : SkeletonCertificate F) (i : Fin 3) :
    ∃ a ∈ F.selected, a.owner = i := by
  obtain ⟨p, ho, hp⟩ := (Alpha.exteriorIntervals D I J).2 i
  obtain ⟨a, ha, howner, _⟩ := S.outerCovered .source p hp
  exact ⟨a, ha, howner.trans ho⟩

theorem residualInterval_actual_arc {D : Three} {I : Incidence D} {F : Skeleton I}
    (J : IncidenceGeometry I) (S : SkeletonCertificate F) (hf : FiniteResidual F)
    (i : Fin 3) {U : Set Plane} (hU : U ∈ residualIntervals F i) :
    ∃ a : IntrinsicArc D, a.owner = i ∧ arcOpen a.arc = U ∧
      (∀ b : Bool, arcEnd a.arc b ∈ residualBarrier F i) := by
  obtain ⟨b, hb, ho⟩ := owner_selected_arc J S i
  have hends (e : Bool) : arcEnd b.arc e ∈ residualBarrier F i :=
    Or.inl ⟨b, hb, ho, arcEnd_mem b.arc e⟩
  obtain ⟨x, hx, he⟩ := hU
  obtain ⟨a, ha, hstart, hfinish, hArc⟩ := jordan_gap_actual_arc
    (Alpha.jordanPieceTopology _ (D.jordan i)).2.2.2.2 (residualBarrier_closed F hf i)
    (residualBarrier_subset_frontier F i) (hends false) (hends true)
    (Alpha.arc_start_ne_finish b.arc) hx
  exact ⟨⟨i, a, ha⟩, rfl, hArc.trans he.symm, fun e => by
    cases e
    · exact hstart
    · exact hfinish⟩

/-- The finitely many selected endpoints and residual points suffice
to enumerate the complementary open intervals of each boundary. -/
theorem residualIntervals_finite {D : Three} {I : Incidence D} {F : Skeleton I}
    (J : IncidenceGeometry I) (S : SkeletonCertificate F) (hf : FiniteResidual F)
    (i : Fin 3) : (residualIntervals F i).Finite := by
  classical
  let C := frontier (D.pieces i)
  let K := residualBarrier F i
  let Q := {a : IntrinsicArc D // a ∈ F.selected ∧ a.owner = i}
  have hQ : ({a : IntrinsicArc D | a ∈ F.selected ∧ a.owner = i} :
      Set (IntrinsicArc D)).Finite := by
    apply F.selected.toFinset.finite_toSet.subset
    intro a ha
    exact List.mem_toFinset.mpr ha.1
  letI : Finite Q := hQ
  let ends : Set Plane := ⋃ a : Q, ({a.val.arc.start, a.val.arc.finish} : Set Plane)
  let hits : Set Plane := (fun p : IntrinsicPoint D => p.point) '' F.residual
  let marks := ends ∪ hits
  have hends : ends.Finite := Set.finite_iUnion fun _ => (Set.finite_singleton _).insert _
  have hmarks : marks.Finite := hends.union ((show F.residual.Finite from hf).image _)
  have hC : IsJordanCurve C := (Alpha.jordanPieceTopology _ (D.jordan i)).2.2.2.2
  obtain ⟨b, hb, ho⟩ := owner_selected_arc J S i
  have hbC : b.arc.carrier ⊆ C := fun _ h => ho ▸ b.boundary h
  have hendsB (e : Bool) : arcEnd b.arc e ∈ marks := by
    left
    refine mem_iUnion.mpr ⟨⟨b, hb, ho⟩, ?_⟩
    cases e <;> simp [arcEnd]
  obtain ⟨n, arcs, hbound, hcover, _, hav⟩ := Delta.finite_jordan_partition hC marks hmarks
    b.arc.start b.arc.finish (hbC (arcEnd_mem b.arc false)) (hbC (arcEnd_mem b.arc true))
    (Alpha.arc_start_ne_finish b.arc) (hendsB false) (hendsB true)
  choose rep hrep using fun j : Fin n => (Alpha.arc_upstream (arcs j)).nonempty_diff
  let gap (j : Fin n) := connectedComponentIn (C \ K) (rep j)
  apply (Set.finite_range gap).subset
  intro U hU
  obtain ⟨d, hdo, hgap, _⟩ := residualInterval_actual_arc J S hf i hU
  obtain ⟨x, hx, hUx⟩ := hU
  have hdC : d.arc.carrier ⊆ C := fun _ h => hdo ▸ d.boundary h
  obtain ⟨V, hV, hRel⟩ := arcOpen_relative_jordan hC d.arc hdC
  have hxU : x ∈ U := hUx.symm ▸ mem_connectedComponentIn hx
  have hxV : x ∈ V := ((hgap.symm.trans hRel) ▸ hxU).2
  obtain ⟨j, hj⟩ := hcover x hx.1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV x hxV
  rw [← closure_arcOpen] at hj
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hj r hr
  have hyV := hball (Metric.mem_ball.mpr (by rwa [dist_comm]))
  have hyU : y ∈ U := hgap ▸ (hRel.symm ▸ And.intro (hbound j hy.1) hyV)
  have hyComp : y ∈ connectedComponentIn (C \ K) x := hUx ▸ hyU
  have hyOutside : y ∉ K := (connectedComponentIn_subset _ _ hyComp).2
  have hsub : arcOpen (arcs j) ⊆ C \ K := by
    intro z hz
    refine ⟨hbound j hz.1, ?_⟩
    rintro (⟨a, ha, hao, hza⟩ | ⟨p, hp, _, rfl⟩)
    · let s : Q := ⟨a, ha, hao⟩
      have havo : Disjoint (arcOpen (arcs j)) ({a.arc.start, a.arc.finish} : Set Plane) :=
        (hav j).mono_right (fun _ h => Or.inl (mem_iUnion.mpr ⟨s, h⟩))
      have hzA : z ∈ arcOpen a.arc :=
        ⟨hza, fun h => Set.disjoint_left.mp havo hz h⟩
      have haC : a.arc.carrier ⊆ C := fun _ h => hao ▸ a.boundary h
      have hyA := arcOpen_subset_of_meets_without_endpoints hC (arcs j) a.arc
        (hbound j) haC havo ⟨z, hz, hzA⟩ hy
      exact hyOutside (Or.inl ⟨a, ha, hao, hyA.1⟩)
    · exact Set.disjoint_left.mp (hav j) hz (Or.inr ⟨p, hp, rfl⟩)
  have hrComp : rep j ∈ connectedComponentIn (C \ K) y :=
    (Alpha.arc_upstream (arcs j)).isPreconnected_diff.subset_connectedComponentIn
      hy hsub (hrep j)
  exact ⟨j, (hUx.trans ((connectedComponentIn_eq hyComp).trans
    (connectedComponentIn_eq hrComp))).symm⟩

end CurvedDudeney.Beta
