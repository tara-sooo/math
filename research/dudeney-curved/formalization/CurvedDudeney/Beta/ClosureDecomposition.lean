import CurvedDudeney.Beta.ResidualPartition

set_option autoImplicit false

noncomputable section
namespace CurvedDudeney.Beta
open Set

/-- A nondegenerate arc contained in the residual closure has no isolated
points there, including at its endpoints. -/
theorem arc_carrier_subset_residualSupport {D : Three} {I : Incidence D}
    {F : Skeleton I} {i : Fin 3} (a : Arc) (ha : a.carrier ⊆ residualClosure F i) :
    a.carrier ⊆ residualSupport F i := by
  intro x hx
  refine ⟨ha hx, fun r hr => ?_⟩
  have hconn : IsConnected a.carrier := isConnected_range a.continuous
  have hother : ∃ y ∈ a.carrier, y ≠ x := by
    by_cases h : x = a.start
    · exact ⟨a.finish, arcEnd_mem a true, by rw [h]; exact (Alpha.arc_start_ne_finish a).symm⟩
    · exact ⟨a.start, arcEnd_mem a false, Ne.symm h⟩
  have hcover : a.carrier ⊆ Metric.ball x r ∪ ({x} : Set Plane)ᶜ := by
    intro y _
    by_cases hy : y = x
    · exact Or.inl (by rw [hy]; exact Metric.mem_ball_self hr)
    · exact Or.inr (by simpa only [mem_compl_iff, mem_singleton_iff] using hy)
  obtain ⟨y, hy, hyx⟩ := hother
  obtain ⟨z, hz, hzBall, hzNe⟩ := hconn.isPreconnected
    (Metric.ball x r) ({x} : Set Plane)ᶜ Metric.isOpen_ball
    isClosed_singleton.isOpen_compl hcover
    ⟨x, hx, Metric.mem_ball_self hr⟩
    ⟨y, hy, by simpa only [mem_compl_iff, mem_singleton_iff] using hyx⟩
  exact ⟨z, ha hz, by simpa only [mem_compl_iff, mem_singleton_iff] using hzNe,
    Metric.mem_ball.mp hzBall⟩

/-- Each owner's supported residual boundary is a finite union of arcs.
The remaining closure points are isolated and form a finite set. -/
theorem owner_residual_decomposition {D : Three} {I : Incidence D} {F : Skeleton I}
    (hf : FiniteClosureGaps F) (i : Fin 3) :
    ∃ n : ℕ, ∃ arcs : Fin n → Arc,
      (∀ j, (arcs j).carrier ⊆ frontier (D.pieces i)) ∧
      (residualSupport F i = ⋃ j, (arcs j).carrier) ∧
      (residualClosure F i \ residualSupport F i).Finite ∧
      (∀ j k, j ≠ k → Disjoint (arcOpen (arcs j)) (arcs k).carrier) ∧
      (∀ j c, Disjoint (arcOpen (arcs j)) (↑(I.marks c i) : Set Plane)) := by
  classical
  let K := residualClosure F i
  by_cases hK : K.Nontrivial
  · obtain ⟨n, arcs, hbound, hcover, hdisjoint, hmarks, hchoice⟩ :=
      partition_at_residual_gaps hf i hK
    let Good := {j : Fin n // (arcs j).carrier ⊆ K}
    let U : Set Plane := ⋃ j : Good, (arcs j.val).carrier
    let ends : Set Plane := ⋃ j : Fin n, ({(arcs j).start, (arcs j).finish} : Set Plane)
    have hUF : IsClosed U :=
      isClosed_iUnion_of_finite fun j => (isCompact_range (arcs j.val).continuous).isClosed
    have hEF : ends.Finite := Set.finite_iUnion fun _ => (Set.finite_singleton _).insert _
    have hKU : K ⊆ U ∪ ends := by
      intro x hx
      obtain ⟨j, hj⟩ := hcover x (residualClosure_subset_frontier F i hx)
      rcases hchoice j with hgood | hbad
      · exact Or.inl (mem_iUnion.mpr ⟨⟨j, hgood⟩, hj⟩)
      · right
        refine mem_iUnion.mpr ⟨j, ?_⟩
        by_contra hn
        exact Set.disjoint_left.mp hbad ⟨hj, hn⟩ hx
    have hUS : U ⊆ residualSupport F i := by
      intro x hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact arc_carrier_subset_residualSupport (arcs j.val) j.property hj
    have hSU : residualSupport F i ⊆ U := by
      intro x hx
      by_contra hxU
      let V : Set Plane := (U ∪ (ends \ {x}))ᶜ
      have hV : IsOpen V := (hUF.union (hEF.subset sdiff_subset).isClosed).isOpen_compl
      have hxV : x ∈ V := by
        intro hh
        exact hh.elim hxU (fun h => h.2 rfl)
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV x hxV
      obtain ⟨y, hyK, hyx, hyr⟩ := hx.2 r hr
      have hyV := hball (Metric.mem_ball.mpr hyr)
      apply hyV
      exact (hKU hyK).elim Or.inl (fun h => Or.inr ⟨h, hyx⟩)
    let e := Fintype.equivFin Good
    refine ⟨_, fun j => arcs (e.symm j).val, fun j => hbound _, ?_, ?_, ?_,
      fun j c => hmarks _ c⟩
    · have he : residualSupport F i = U := Subset.antisymm hSU hUS
      rw [he]
      ext x
      simp only [U, mem_iUnion]
      constructor
      · rintro ⟨j, hj⟩
        exact ⟨e j, by simpa only [Equiv.symm_apply_apply] using hj⟩
      · rintro ⟨j, hj⟩
        exact ⟨e.symm j, hj⟩
    · apply hEF.subset
      intro x hx
      exact (hKU hx.1).resolve_left (fun h => hx.2 (hUS h))
    · intro j k hjk
      apply hdisjoint
      intro h
      exact hjk (e.symm.injective (Subtype.ext h))
  · have hs : K.Subsingleton := by
      intro x hx y hy
      by_contra hne
      exact hK ⟨x, hx, y, hy, hne⟩
    refine ⟨0, Fin.elim0, fun j => j.elim0, ?_, hs.finite.subset sdiff_subset,
      fun j => j.elim0, fun j => j.elim0⟩
    have he : residualSupport F i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨y, hy, hne, _⟩ := hx.2 1 zero_lt_one
      exact hne (hs hy hx.1)
    rw [he]
    ext x
    simp

/-- Assemble the ownerwise compact-arc decompositions and the actual
isolated intrinsic points into the residual-closure certificate. -/
theorem closureDecomposition {D : Three} {I : Incidence D} {F : Skeleton I}
    (J : IncidenceGeometry I) (S : SkeletonCertificate F) (hf : FiniteClosureGaps F) :
    Nonempty (ClosureDecomposition F) := by
  classical
  choose n family hbound hsupport hfinite hdisjoint hmarks
    using fun i : Fin 3 => owner_residual_decomposition hf i
  let K (i : Fin 3) := residualClosure F i \ residualSupport F i
  let isolated : Set (IntrinsicPoint D) := {p | p.point ∈ K p.owner}
  letI (i : Fin 3) : Finite (K i) := hfinite i
  let code : isolated → Σ i : Fin 3, K i := fun p =>
    ⟨p.val.owner, ⟨p.val.point, p.property⟩⟩
  have hcode : Function.Injective code := by
    intro p q hpq
    apply Subtype.ext
    exact intrinsic_eq (congrArg Sigma.fst hpq)
      (congrArg (fun s : Σ i : Fin 3, K i => s.2.val) hpq)
  have hisolated : isolated.Finite := Finite.of_injective code hcode
  let iPoints := hisolated.toFinset
  let Id := Σ i : Fin 3, Fin (n i)
  let arc (s : Id) : IntrinsicArc D := ⟨s.1, family s.1 s.2, hbound _ _⟩
  let e := Fintype.equivFin Id
  let arcs : List (IntrinsicArc D) := List.ofFn fun j => arc (e.symm j)
  have hlength : arcs.length = Fintype.card Id := List.length_ofFn
  have hget (j : Fin arcs.length) : arcs.get j = arc (e.symm (Fin.cast hlength j)) := by
    rw [List.get_eq_getElem]
    exact List.getElem_ofFn j.isLt
  have hi (p : IntrinsicPoint D) : p ∈ iPoints ↔ p.point ∈ K p.owner :=
    Set.Finite.mem_toFinset hisolated
  refine ⟨⟨arcs, iPoints, ?_, ?_, hi, residualClosure_proper_of_exterior S
    (Alpha.exteriorIntervals D I J).2, residualClosure_noStraightInterior S, ?_, ?_⟩⟩
  · intro i
    rw [hsupport i]
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      refine ⟨arc ⟨i, j⟩, List.mem_ofFn.mpr ⟨e ⟨i, j⟩, ?_⟩, rfl, hj⟩
      rw [Equiv.symm_apply_apply]
    · rintro ⟨a, ha, hown, hx⟩
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      generalize e.symm j = s at hown hx
      obtain ⟨k, l⟩ := s
      change k = i at hown
      subst k
      exact mem_iUnion.mpr ⟨l, hx⟩
  · intro i
    ext x
    constructor
    · intro hx
      by_cases hs : x ∈ residualSupport F i
      · exact Or.inl hs
      · let p : IntrinsicPoint D := ⟨i, x, residualClosure_subset_frontier F i hx⟩
        exact Or.inr ⟨p, (hi p).mpr ⟨hx, hs⟩, rfl, rfl⟩
    · rintro (hx | ⟨p, hp, rfl, rfl⟩)
      · exact hx.1
      · exact ((hi p).mp hp).1
  · intro a ha p hown hp hm
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨c, hc⟩ := hm
    have hpm : p.point ∈ I.marks c (e.symm j).1 := by
      change p.owner = (e.symm j).1 at hown
      rwa [← hown]
    exact Set.disjoint_left.mp (hmarks _ _ c) hp hpm
  · intro j k hjk ho
    rw [hget j, hget k] at ho ⊢
    have hne : e.symm (Fin.cast hlength j) ≠ e.symm (Fin.cast hlength k) :=
      fun h => hjk (Fin.ext (congrArg (fun u : Fin (Fintype.card Id) => u.val)
        (e.symm.injective h)))
    generalize e.symm (Fin.cast hlength j) = s at ho hne ⊢
    generalize e.symm (Fin.cast hlength k) = t at ho hne ⊢
    obtain ⟨i, u⟩ := s
    obtain ⟨l, v⟩ := t
    change i = l at ho
    subst l
    exact hdisjoint i u v (fun h => hne (by cases h; rfl))

end CurvedDudeney.Beta
