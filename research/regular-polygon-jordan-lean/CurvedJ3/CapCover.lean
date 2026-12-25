import Mathlib.Topology.Connected.Basic

/-!
# A connected closed surface cannot be assembled from two separated caps
without a bridging complement

The argument is for an arbitrary topological space and finite closed family.
Complement closures need not be pairwise disjoint: different ones are merely
allowed to meet only on the cap neighborhoods. This is the topological input
behind the zero-crossing clause of the port test; no Euler or surface
classification theorem is imported here.
-/
namespace CurvedJ3.CapCover
open Set

theorem bridge_of_closed_cover {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {K A B : Set X} {P : ι → Set X}
    (hK : IsPreconnected K) (hA : IsClosed A) (hB : IsClosed B)
    (hnA : (K∩A).Nonempty) (hnB : (K∩B).Nonempty) (hAB : Disjoint A B)
    (hP : ∀ i, IsClosed (P i)) (hcover : K ⊆ (A∪B) ∪ ⋃ i, P i)
    (hmeet : ∀ ⦃i j⦄, i≠j → P i ∩ P j ⊆ A ∪ B) :
    ∃ i, (P i ∩ A).Nonempty ∧ (P i ∩ B).Nonempty := by
  classical
  by_contra hno
  let L : Set X := A ∪ ⋃ i : {i : ι // (P i ∩ A).Nonempty}, P i.1
  let R : Set X := B ∪ ⋃ i : {i : ι // ¬(P i ∩ A).Nonempty}, P i.1
  have hLc : IsClosed L := hA.union (isClosed_iUnion_of_finite fun i => hP i.1)
  have hRc : IsClosed R := hB.union (isClosed_iUnion_of_finite fun i => hP i.1)
  have KL : (K∩L).Nonempty := by
    obtain ⟨x,hx,ha⟩ := hnA
    exact ⟨x,hx,Or.inl ha⟩
  have KR : (K∩R).Nonempty := by
    obtain ⟨x,hx,hb⟩ := hnB
    exact ⟨x,hx,Or.inl hb⟩
  have C : K ⊆ L∪R := by
    intro x hx
    rcases hcover hx with (ha|hb)|hp
    · exact Or.inl (Or.inl ha)
    · exact Or.inr (Or.inl hb)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hp
      by_cases hm:(P i∩A).Nonempty
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i,hm⟩,hi⟩))
      · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨i,hm⟩,hi⟩))
  obtain ⟨x,hx,hL,hR⟩ := isPreconnected_closed_iff.mp hK L R hLc hRc C KL KR
  rcases hL with xA|hL
  · rcases hR with xB|hR
    · exact Set.disjoint_left.mp hAB xA xB
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hR
      exact j.2 ⟨x,hj,xA⟩
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hL
    rcases hR with xB|hR
    · exact hno ⟨i.1,i.2,⟨x,hi,xB⟩⟩
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hR
      have hij : i.1≠j.1 := fun e => j.2 (e ▸ i.2)
      rcases hmeet hij ⟨hi,hj⟩ with xA|xB
      · exact j.2 ⟨x,hj,xA⟩
      · exact hno ⟨i.1,i.2,⟨x,hi,xB⟩⟩

/-- In particular the unique non-disk bridges both cap neighborhoods when
every other complement's single boundary circuit stays on one cap. -/
theorem distinguished_bridge {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {K A B : Set X} {P : ι → Set X} (i₀ : ι)
    (hK : IsPreconnected K) (hA : IsClosed A) (hB : IsClosed B)
    (hnA : (K∩A).Nonempty) (hnB : (K∩B).Nonempty) (hAB : Disjoint A B)
    (hP : ∀ i, IsClosed (P i)) (hcover : K ⊆ (A∪B) ∪ ⋃ i, P i)
    (hmeet : ∀ ⦃i j⦄, i≠j → P i ∩ P j ⊆ A ∪ B)
    (hdisk : ∀ i, i≠i₀ → ¬((P i ∩ A).Nonempty ∧ (P i ∩ B).Nonempty)) :
    (P i₀ ∩ A).Nonempty ∧ (P i₀ ∩ B).Nonempty := by
  obtain ⟨i,hi⟩ := bridge_of_closed_cover hK hA hB hnA hnB hAB hP hcover hmeet
  by_cases h:i=i₀
  · exact h ▸ hi
  · exact (hdisk i h hi).elim

end CurvedJ3.CapCover
