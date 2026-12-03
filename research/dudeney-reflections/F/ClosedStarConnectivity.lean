import Mathlib

/-! F10 geometry handoff. UNTESTED Lean implementation candidate.
The actual mesh star invariant is proved on paper in F-round10.md.
These lemmas do not assume planar Euler or a polygonal path theorem.
The first can be instantiated with E.Round9.DualReach on selected dual edges.
The second permits E.Round7.PlacementTable to keep straight cut marks while
computing VD components using only actual true corners.
-/
namespace DudeneyReflections.F.Round10
open Set
open scoped BigOperators

/-- Connectedness of a finite closed cover's local stars forces a
single reachability class on the selected faces. R need only be reflexive
and transitive; geometric star connectivity supplies hstar. -/
theorem closed_star_reachable {X F : Type*} [TopologicalSpace X] [Fintype F]
    (U : Set X) (cell : F → Set X) (R : F → F → Prop)
    (sel : F → Prop)
    (hrefl : ∀ f, R f f) (htrans : ∀ a b c, R a b → R b c → R a c)
    (hclosed : ∀ f, IsClosed (cell f))
    (hconn : IsPreconnected U) (hcover : U ⊆ ⋃ f, cell f)
    (hsel : ∀ x ∈ U, ∀ f, x ∈ cell f → sel f)
    (hhit : ∀ f, sel f → (U ∩ cell f).Nonempty)
    (hstar : ∀ x ∈ U, ∀ a b, x ∈ cell a → x ∈ cell b → R a b)
    (seed : F) (hseed : sel seed) :
    ∀ f, sel f → R seed f := by
  classical
  let Good := ⋃ j : {j : F // sel j ∧ R seed j}, cell j.1
  let Bad := ⋃ j : {j : F // sel j ∧ ¬ R seed j}, cell j.1
  have hG : IsClosed Good := isClosed_iUnion_of_finite (fun j => hclosed j.1)
  have hB : IsClosed Bad := isClosed_iUnion_of_finite (fun j => hclosed j.1)
  have hdis : ∀ x ∈ U, x ∈ Good → x ∉ Bad := by
    intro x hx hg hb
    obtain ⟨a,ha⟩ := mem_iUnion.mp hg
    obtain ⟨b,hb'⟩ := mem_iUnion.mp hb
    exact b.2.2 (htrans seed a.1 b.1 a.2.2 (hstar x hx a.1 b.1 ha hb'))
  have hsub : U ⊆ Badᶜ ∪ Goodᶜ := by
    intro x hx
    by_cases hg : x ∈ Good
    · exact Or.inl (hdis x hx hg)
    · exact Or.inr hg
  intro f hf
  by_contra hnr
  obtain ⟨x,hx⟩ := hhit seed hseed
  obtain ⟨y,hy⟩ := hhit f hf
  have hxG : x ∈ Good := mem_iUnion.mpr ⟨⟨seed,hseed,hrefl seed⟩,hx.2⟩
  have hyB : y ∈ Bad := mem_iUnion.mpr ⟨⟨f,hf,hnr⟩,hy.2⟩
  have hyNG : y ∉ Good := fun h => hdis y hy.1 h hyB
  obtain ⟨z,hz,hzb,hzg⟩ := hconn Badᶜ Goodᶜ hB.isOpen_compl hG.isOpen_compl hsub
    ⟨x,hx.1,hdis x hx.1 hxG⟩ ⟨y,hy.1,hyNG⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hz)
  have hs := hsel z hz i hi
  by_cases hr : R seed i
  · exact hzg (mem_iUnion.mpr ⟨⟨i,hs,hr⟩,hi⟩)
  · exact hzb (mem_iUnion.mpr ⟨⟨i,hs,hr⟩,hi⟩)

/-- Straight cut-graph subdivision marks carry zero resource, corner,
root, flat and material corner counts. Their arbitrary component tags
do not affect any component sum. This does not count them as actual VD
vertices in the cycle rank. -/
theorem sum_filter_zero_padding {P Z I : Type*} [Fintype P] [Fintype Z]
    [DecidableEq I] (cp : P → I) (cz : Z → I) (f : P → ℕ) (i : I) :
    (∑ v ∈ Finset.univ with Sum.elim cp cz v = i,
      Sum.elim f (fun _ : Z => 0) v) =
    ∑ v ∈ Finset.univ with cp v = i, f v := by
  classical
  simp only [Finset.sum_filter]
  rw [Fintype.sum_sum_type]
  simp

#print axioms closed_star_reachable
#print axioms sum_filter_zero_padding
end DudeneyReflections.F.Round10
