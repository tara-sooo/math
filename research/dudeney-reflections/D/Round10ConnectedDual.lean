import Mathlib

/-! Round 10 candidate for the finite conforming mesh -> dual connectivity
bridge. NOT kernel checked in D's environment. E can use the same proof
twice: on the boundary of a small square around a mesh point, then on
the actual connected open piece interior or complement. This is a
generic closed-cover lemma, not a theorem that constructs the mesh. -/
namespace DudeneyReflections.D.Round10
open Set

theorem reach_of_connected_closed_cover {F X : Type*}
    [Fintype F] [TopologicalSpace X]
    (U : Set X) (cell : F → Set X) (step : F → F → Prop)
    (hU : IsPreconnected U) (hclosed : ∀ f, IsClosed (cell f))
    (hcover : U ⊆ ⋃ f, cell f)
    (hmeet : ∀ x ∈ U, ∀ f g, x ∈ cell f → x ∈ cell g →
      Relation.ReflTransGen step f g)
    (a b : F) (ha : (U ∩ cell a).Nonempty)
    (hb : (U ∩ cell b).Nonempty) :
    Relation.ReflTransGen step a b := by
  classical
  by_contra h
  let R := ⋃ f : {f : F // Relation.ReflTransGen step a f}, cell f.1
  let N := ⋃ f : {f : F // ¬ Relation.ReflTransGen step a f}, cell f.1
  have hR : IsClosed R := isClosed_iUnion_of_finite (fun f => hclosed f.1)
  have hN : IsClosed N := isClosed_iUnion_of_finite (fun f => hclosed f.1)
  have hdis : ∀ z ∈ U, z ∈ R → z ∉ N := by
    intro z hz zr zn
    obtain ⟨f, hf⟩ := mem_iUnion.mp zr
    obtain ⟨g, hg⟩ := mem_iUnion.mp zn
    exact g.2 (f.2.trans (hmeet z hz f.1 g.1 hf hg))
  have hsep : U ⊆ Rᶜ ∪ Nᶜ := by
    intro z hz
    by_cases zr : z ∈ R
    · exact Or.inr (hdis z hz zr)
    · exact Or.inl zr
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  have hxR : x ∈ R :=
    mem_iUnion.mpr ⟨⟨a, Relation.ReflTransGen.refl⟩, hx.2⟩
  have hyN : y ∈ N := mem_iUnion.mpr ⟨⟨b, h⟩, hy.2⟩
  have hxN : x ∈ Nᶜ := hdis x hx.1 hxR
  have hyR : y ∈ Rᶜ := fun yr => hdis y hy.1 yr hyN
  obtain ⟨z, hz, hzR, hzN⟩ :=
    hU Rᶜ Nᶜ hR.isOpen_compl hN.isOpen_compl hsep
      ⟨y, hy.1, hyR⟩ ⟨x, hx.1, hxN⟩
  obtain ⟨f, hf⟩ := mem_iUnion.mp (hcover hz)
  by_cases hr : Relation.ReflTransGen step a f
  · exact hzR (mem_iUnion.mpr ⟨⟨f, hr⟩, hf⟩)
  · exact hzN (mem_iUnion.mpr ⟨⟨f, hr⟩, hf⟩)

#print axioms reach_of_connected_closed_cover
end DudeneyReflections.D.Round10
