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
  have hbC : b.arc.carrier ⊆ C := by
    intro y hy
    change y ∈ frontier (D.pieces i)
    rw [← ho]
    exact b.boundary hy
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
  have hdC : d.arc.carrier ⊆ C := by
    intro y hy
    change y ∈ frontier (D.pieces i)
    rw [← hdo]
    exact d.boundary hy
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
      have haC : a.arc.carrier ⊆ C := by
        intro w hw
        change w ∈ frontier (D.pieces i)
        rw [← hao]
        exact a.boundary hw
      have hyA := arcOpen_subset_of_meets_without_endpoints hC (arcs j) a.arc
        (hbound j) haC havo ⟨z, hz, hzA⟩ hy
      exact hyOutside (Or.inl ⟨a, ha, hao, hyA.1⟩)
    · exact Set.disjoint_left.mp (hav j) hz (Or.inr ⟨p, hp, rfl⟩)
  have hrComp : rep j ∈ connectedComponentIn (C \ K) y :=
    (Alpha.arc_upstream (arcs j)).isPreconnected_diff.subset_connectedComponentIn
      hy hsub (hrep j)
  exact ⟨j, (hUx.trans ((connectedComponentIn_eq hyComp).trans
    (connectedComponentIn_eq hrComp))).symm⟩

/-- Open parts are relatively open on a common Jordan boundary, so
disjointness from another open part extends to its entire closed arc. -/
theorem arcOpen_disjoint_carrier_of_disjoint_open {C : Set Plane} (hC : IsJordanCurve C)
    (a b : Arc) (ha : a.carrier ⊆ C) (hb : b.carrier ⊆ C)
    (hd : Disjoint (arcOpen a) (arcOpen b)) :
    Disjoint (arcOpen a) b.carrier := by
  obtain ⟨V, hV, he⟩ := arcOpen_relative_jordan hC a ha
  apply Set.disjoint_left.mpr
  intro x hx hxb
  have hxV : x ∈ V := (he ▸ hx).2
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV x hxV
  rw [← closure_arcOpen] at hxb
  obtain ⟨y, hyb, hdxy⟩ := Metric.mem_closure_iff.mp hxb r hr
  have hyV := hball (Metric.mem_ball.mpr (by rwa [dist_comm]))
  have hya : y ∈ arcOpen a := he.symm ▸ And.intro (hb hyb.1) hyV
  exact Set.disjoint_left.mp hd hya hyb

/-- The closed selected carriers and closures of their complementary
residual intervals cover the entire actual boundary. Finite marked
points between the intervals are included by closedness. -/
theorem residualIntervals_cover {D : Three} {I : Incidence D} {F : Skeleton I}
    (J : IncidenceGeometry I) (S : SkeletonCertificate F) (hf : FiniteResidual F)
    (i : Fin 3) {x : Plane} (hx : x ∈ frontier (D.pieces i)) :
    (∃ a ∈ F.selected, a.owner = i ∧ x ∈ a.arc.carrier) ∨
      (∃ U ∈ residualIntervals F i, x ∈ closure U) := by
  classical
  let C := frontier (D.pieces i)
  let A := {z | ∃ a ∈ F.selected, a.owner = i ∧ z ∈ a.arc.carrier}
  let B := {z | ∃ U ∈ residualIntervals F i, z ∈ closure U}
  let R : Set Plane := (fun p : IntrinsicPoint D => p.point) '' F.residual
  have hR : R.Finite := (show F.residual.Finite from hf).image _
  let Q := {a : IntrinsicArc D // a ∈ F.selected ∧ a.owner = i}
  have hQ : ({a : IntrinsicArc D | a ∈ F.selected ∧ a.owner = i} :
      Set (IntrinsicArc D)).Finite := by
    apply F.selected.toFinset.finite_toSet.subset
    intro a ha
    exact List.mem_toFinset.mpr ha.1
  letI : Finite Q := hQ
  letI : Finite (residualIntervals F i) := residualIntervals_finite J S hf i
  have hA : IsClosed A := by
    have he : A = ⋃ a : Q, a.val.arc.carrier := by
      ext z
      change (∃ a ∈ F.selected, a.owner = i ∧ z ∈ a.arc.carrier) ↔
        z ∈ ⋃ a : Q, a.val.arc.carrier
      exact ⟨fun ⟨a, ha, ho, hz⟩ => mem_iUnion.mpr ⟨⟨a, ha, ho⟩, hz⟩, fun hz => by
        obtain ⟨a, ha⟩ := mem_iUnion.mp hz
        exact ⟨a.val, a.property.1, a.property.2, ha⟩⟩
    rw [he]
    exact isClosed_iUnion_of_finite fun a => (isCompact_range a.val.arc.continuous).isClosed
  have hB : IsClosed B := by
    have he : B = ⋃ U : residualIntervals F i, closure U.val := by
      ext z
      change (∃ U ∈ residualIntervals F i, z ∈ closure U) ↔
        z ∈ ⋃ U : residualIntervals F i, closure U.val
      exact ⟨fun ⟨U, hU, hz⟩ => mem_iUnion.mpr ⟨⟨U, hU⟩, hz⟩, fun hz => by
        obtain ⟨U, hU⟩ := mem_iUnion.mp hz
        exact ⟨U.val, U.property, hU⟩⟩
    rw [he]
    exact isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hcover : C ⊆ (A ∪ B) ∪ R := by
    intro z hz
    by_cases h : z ∈ residualBarrier F i
    · rcases h with hs | ⟨p, hp, _, rfl⟩
      · exact Or.inl (Or.inl hs)
      · exact Or.inr ⟨p, hp, rfl⟩
    · have he : z ∈ C \ residualBarrier F i := ⟨hz, h⟩
      exact Or.inl (Or.inr ⟨_, ⟨z, he, rfl⟩, subset_closure (mem_connectedComponentIn he)⟩)
  change x ∈ A ∪ B
  by_contra hxW
  let V : Set Plane := ((A ∪ B) ∪ (R \ {x}))ᶜ
  have hV : IsOpen V := ((hA.union hB).union (hR.subset sdiff_subset).isClosed).isOpen_compl
  have hxV : x ∈ V := fun h => h.elim hxW (fun hr => hr.2 rfl)
  have hVC : C ⊆ V ∪ ({x} : Set Plane)ᶜ := by
    intro y _
    by_cases hy : y = x
    · exact Or.inl (hy.symm ▸ hxV)
    · exact Or.inr (by simpa only [mem_compl_iff, mem_singleton_iff] using hy)
  obtain ⟨a, ha, ho⟩ := owner_selected_arc J S i
  have haA : a.arc.carrier ⊆ A := fun _ hy => ⟨a, ha, ho, hy⟩
  have hs : a.arc.start ≠ x := fun he => hxW (Or.inl (he ▸ haA (arcEnd_mem a.arc false)))
  have hsC : a.arc.start ∈ C := by
    change a.arc.start ∈ frontier (D.pieces i)
    rw [← ho]
    exact a.boundary (arcEnd_mem a.arc false)
  have hC := (Alpha.jordanCurve_iff_upstream.mp
    (Alpha.jordanPieceTopology _ (D.jordan i)).2.2.2.2).isConnected
  obtain ⟨y, hy, hyV, hyx⟩ := hC.2 V ({x} : Set Plane)ᶜ hV
    isClosed_singleton.isOpen_compl hVC ⟨x, hx, hxV⟩ ⟨a.arc.start, hsC, hs⟩
  exact hyV ((hcover hy).elim Or.inl (fun hr => Or.inr ⟨hr, hyx⟩))

end CurvedDudeney.Beta
