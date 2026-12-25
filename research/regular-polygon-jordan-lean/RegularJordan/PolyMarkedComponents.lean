import Mathlib.Topology.Homeomorph.Lemmas

/-!
# A saturated marked vertex set forces whole-edge matches

A connected component of the complement of the vertices in a finite
closed-edge graph is an actual edge interior. Taking closures then
proves whole-edge matching from the *punctured-boundary* equality under
the given homeomorphism, without a prescribed edge bijection.
-/
noncomputable section
open Set
namespace CurvedJ3.PolyReplace

structure MarkedEdgeCover {X E : Type*} [TopologicalSpace X] (A : E→Set X) (V : Set X) : Prop where
  closed : ∀ e, IsClosed (A e)
  connected : ∀ e, IsConnected (A e \ V)
  dense : ∀ e, closure (A e \ V)=A e
  meet : ∀ e f, e≠f → A e ∩ A f ⊆ V

theorem MarkedEdgeCover.real_component {X E : Type*} [TopologicalSpace X] [Finite E]
    {A : E→Set X} {V : Set X} (h : MarkedEdgeCover A V) {e : E} {x : X} (hx : x∈A e \ V) :
    connectedComponentIn ((⋃ f,A f) \ V) x=A e \ V := by
  classical
  let S := (⋃ f,A f) \ V
  let B := ⋃ f : {f : E // f≠e}, A f.val
  let C := connectedComponentIn S x
  have hxS : x∈S := ⟨mem_iUnion.mpr ⟨e,hx.1⟩,hx.2⟩
  have hxC : x∈C := mem_connectedComponentIn hxS
  have hCS : C⊆S := connectedComponentIn_subset _ _
  have hB : IsClosed B := isClosed_iUnion_of_finite fun f => h.closed f.val
  have hcov : C⊆A e ∪ B := by
    intro z hz
    obtain ⟨f,hf⟩ := mem_iUnion.mp (hCS hz).1
    by_cases he : f=e
    · exact Or.inl (he ▸ hf)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨f,he⟩,hf⟩)
  have hn (z : X) (hz : z∈C) (he : z∈A e) : z∉B := by
    intro hB'
    obtain ⟨f,hf⟩ := mem_iUnion.mp hB'
    exact (hCS hz).2 (h.meet e f.val f.property.symm ⟨he,hf⟩)
  apply Subset.antisymm
  · intro z hz
    refine ⟨?_,(hCS hz).2⟩
    by_contra he
    obtain ⟨w,hw,ha,hb⟩ := isPreconnected_closed_iff.mp
      (isPreconnected_connectedComponentIn : IsPreconnected C) (A e) B
      (h.closed e) hB hcov ⟨x,hxC,hx.1⟩ ⟨z,hz,(hcov hz).resolve_left he⟩
    exact hn w hw ha hb
  · apply (h.connected e).isPreconnected.subset_connectedComponentIn hx
    exact fun z hz => ⟨mem_iUnion.mpr ⟨e,hz.1⟩,hz.2⟩

theorem edge_matches_from_punctured_eq {X Y E F : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Finite E] [Finite F] {A : E→Set X} {B : F→Set Y} {V : Set X} {W : Set Y}
    (ha : MarkedEdgeCover A V) (hb : MarkedEdgeCover B W) (g : X ≃ₜ Y)
    (hm : g '' ((⋃ e,A e) \ V)=((⋃ f,B f) \ W)) (e : E) : ∃ f, g '' A e=B f := by
  obtain ⟨x,hx⟩ := (ha.connected e).nonempty
  have hxS : x∈(⋃ e,A e) \ V := ⟨mem_iUnion.mpr ⟨e,hx.1⟩,hx.2⟩
  have hy : g x∈(⋃ f,B f) \ W := hm ▸ mem_image_of_mem g hxS
  obtain ⟨f,hf⟩ := mem_iUnion.mp hy.1
  have hh := g.image_connectedComponentIn hxS
  rw [hm,ha.real_component hx,hb.real_component ⟨hf,hy.2⟩] at hh
  refine ⟨f,?_⟩
  calc
    g '' A e = g '' closure (A e \ V) := by rw [ha.dense]
    _ = closure (g '' (A e \ V)) := g.image_closure _
    _ = B f := by rw [hh,hb.dense]

end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.edge_matches_from_punctured_eq
