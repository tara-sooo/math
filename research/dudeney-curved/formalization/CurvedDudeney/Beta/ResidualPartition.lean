import CurvedDudeney.Beta.ActualResidual
import CurvedDudeney.Delta.RoundTwoBoundary

set_option autoImplicit false

noncomputable section
namespace CurvedDudeney.Beta
open Set

/-- An open subarc that meets another open subarc without meeting its
endpoints stays inside that subarc. -/
theorem arcOpen_subset_of_meets_without_endpoints {C : Set Plane} (hC : IsJordanCurve C)
    (a b : Arc) (ha : a.carrier ⊆ C) (hb : b.carrier ⊆ C)
    (hends : Disjoint (arcOpen a) ({b.start, b.finish} : Set Plane))
    (hmeet : (arcOpen a ∩ arcOpen b).Nonempty) : arcOpen a ⊆ arcOpen b := by
  obtain ⟨V, hV, he⟩ := arcOpen_relative_jordan hC b hb
  have hpart (p : Plane) (hp : p ∈ arcOpen a) : p ∈ b.carrier → p ∈ arcOpen b :=
    fun hpb => ⟨hpb, fun hend => Set.disjoint_left.mp hends hp hend⟩
  have hcover : arcOpen a ⊆ V ∪ b.carrierᶜ := by
    intro p hp
    by_cases hpb : p ∈ b.carrier
    · exact Or.inl (he ▸ hpart p hp hpb).2
    · exact Or.inr hpb
  intro p hp
  by_contra hn
  obtain ⟨x, hxa, hxb⟩ := hmeet
  have hxV : x ∈ V := (he ▸ hxb).2
  have hp' : p ∈ b.carrierᶜ := fun hpb => hn (hpart p hp hpb)
  obtain ⟨y, hya, hyV, hyb⟩ := (Alpha.arc_upstream a).isPreconnected_diff
    V b.carrierᶜ hV (Alpha.arc_upstream b).isArc.isClosed.isOpen_compl hcover
    ⟨x, hxa, hxV⟩ ⟨p, hp, hp'⟩
  have hy : y ∈ arcOpen b := by
    rw [he]
    exact ⟨ha hya.1, hyV⟩
  exact hyb hy.1

/-- Split the actual Jordan boundary at all gap endpoints and all marks.
The open part of each resulting arc lies wholly in the residual closure
or misses it. -/
theorem partition_at_residual_gaps {D : Three} {I : Incidence D} {F : Skeleton I}
    (hf : FiniteClosureGaps F) (i : Fin 3) (hK : (residualClosure F i).Nontrivial) :
    ∃ n : ℕ, ∃ arcs : Fin n → Arc,
      (∀ j, (arcs j).carrier ⊆ frontier (D.pieces i)) ∧
      (∀ x ∈ frontier (D.pieces i), ∃ j, x ∈ (arcs j).carrier) ∧
      (∀ j k, j ≠ k → Disjoint (arcOpen (arcs j)) (arcs k).carrier) ∧
      (∀ j c, Disjoint (arcOpen (arcs j)) (↑(I.marks c i) : Set Plane)) ∧
      (∀ j, (arcs j).carrier ⊆ residualClosure F i ∨
        Disjoint (arcOpen (arcs j)) (residualClosure F i)) := by
  classical
  let K := residualClosure F i
  let C := frontier (D.pieces i)
  have hC : IsJordanCurve C := (Alpha.jordanPieceTopology _ (D.jordan i)).2.2.2.2
  have hsub : K ⊆ C := residualClosure_subset_frontier F i
  have hK' := hK
  obtain ⟨p, hp, q, hq, hpq⟩ := hK'
  let G := residualGaps F i
  letI : Finite G := hf i ⟨p, hp⟩
  have hArc (U : G) : ∃ a : Arc, a.carrier ⊆ C ∧ arcOpen a = U.val := by
    obtain ⟨a, ha, _, _, ho⟩ := residualGap_actual_arc F i hK U.property
    exact ⟨a, ha, ho⟩
  choose gap hgapC hopen using hArc
  let ends : Set Plane := ⋃ U : G, ({(gap U).start, (gap U).finish} : Set Plane)
  have hends : ends.Finite := Set.finite_iUnion fun _ => (Set.finite_singleton _).insert _
  let marks : Set Plane := (↑(I.marks .source i) : Set Plane) ∪ (↑(I.marks .target i) : Set Plane)
  have hm : marks.Finite := (I.marks .source i).finite_toSet.union (I.marks .target i).finite_toSet
  let cuts : Set Plane := ({p, q} : Set Plane) ∪ (ends ∪ marks)
  have hcuts : cuts.Finite := ((Set.finite_singleton q).insert p).union (hends.union hm)
  obtain ⟨n, arcs, hbound, hcover, hdisjoint, hav⟩ :=
    Delta.finite_jordan_partition hC cuts hcuts p q (hsub hp) (hsub hq) hpq
      (Or.inl (by simp)) (Or.inl (by simp))
  refine ⟨n, arcs, hbound, hcover, hdisjoint, ?_, ?_⟩
  · intro j c
    apply (hav j).mono_right
    intro x hx
    apply Or.inr
    apply Or.inr
    cases c
    · exact Or.inl hx
    · exact Or.inr hx
  · intro j
    by_cases hj : arcOpen (arcs j) ⊆ K
    · left
      have hcl := closure_minimal hj (isClosed_closure : IsClosed K)
      rwa [closure_arcOpen] at hcl
    · right
      obtain ⟨x, hx, hxK⟩ := Set.not_subset.mp hj
      have hxDiff : x ∈ C \ K := ⟨hbound j hx.1, hxK⟩
      let U : G := ⟨connectedComponentIn (C \ K) x, ⟨x, hxDiff, rfl⟩⟩
      have hxGap : x ∈ arcOpen (gap U) := by
        rw [hopen U]
        exact mem_connectedComponentIn hxDiff
      have havoid : Disjoint (arcOpen (arcs j)) ({(gap U).start, (gap U).finish} : Set Plane) := by
        apply (hav j).mono_right
        intro y hy
        exact Or.inr (Or.inl (mem_iUnion.mpr ⟨U, hy⟩))
      have hin := arcOpen_subset_of_meets_without_endpoints hC (arcs j) (gap U)
        (hbound j) (hgapC U) havoid ⟨x, hx, hxGap⟩
      apply Set.disjoint_left.mpr
      intro y hy hyK
      have hyGap := hin hy
      rw [hopen U] at hyGap
      have hdiff := connectedComponentIn_subset (C \ K) x hyGap
      exact hdiff.2 hyK

end CurvedDudeney.Beta
