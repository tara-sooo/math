import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Compactness.Compact

/-!
# Reassembling an actual embedded Jordan boundary from its replacement edges

Parametrize each old and new edge from the same two retained endpoint
coordinates. If distinct old edges and distinct new edges meet only at
endpoints, the two global evaluation maps have exactly the same fibers.
Compact-to-Hausdorff quotient maps produce the homeomorphism between
their *actual unions*. In particular the range of every chosen simple
closed old owner traversal is a simple closed new owner traversal. No
cyclic order of germs or ambient-extension assumption is required. The
same result applies immediately to any subfamily, including each owner.
-/
noncomputable section
open Set Function Topology
namespace CurvedJ3.PolyReplace

/-- Two continuous parametrizations of a compact space which identify
the same parameters induce a homeomorphism between their actual
images, intertwining the given evaluation maps pointwise. -/
theorem compact_ranges_homeo {K X Y : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    (f : K → X) (g : K → Y) (hf : Continuous f) (hg : Continuous g)
    (hker : ∀ p q, f p = f q ↔ g p = g q) :
    ∃ h : ↥(range f) ≃ₜ ↥(range g), ∀ p : K, ↑(h (rangeFactorization f p)) = g p := by
  let a := rangeFactorization f
  let b := rangeFactorization g
  have ha : Surjective a := rangeFactorization_surjective
  have hb : Surjective b := rangeFactorization_surjective
  have ca : Continuous a := hf.rangeFactorization
  have cb : Continuous b := hg.rangeFactorization
  let F := b ∘ surjInv ha
  have fac (t : K) : F (a t)=b t := by
    apply Subtype.ext
    exact (hker _ _).mp (congrArg Subtype.val (surjInv_eq ha (a t)))
  have fac' : F ∘ a = b := funext fac
  have cq : IsQuotientMap a := .of_surjective_continuous ha ca
  have cF : Continuous F := cq.continuous_iff.mpr (fac' ▸ cb)
  have hj : Injective F := by
    intro x y he
    obtain ⟨p,rfl⟩ := ha x
    obtain ⟨q,rfl⟩ := ha y
    rw [fac,fac] at he
    exact Subtype.ext ((hker _ _).mpr (congrArg Subtype.val he))
  have hs : Surjective F := by
    intro z
    obtain ⟨p,rfl⟩ := hb z
    exact ⟨a p,fac p⟩
  letI : CompactSpace ↥(range f) := isCompact_iff_compactSpace.mp (isCompact_range hf)
  let e := Equiv.ofBijective F ⟨hj,hs⟩
  let h : ↥(range f) ≃ₜ ↥(range g) := Continuous.homeoOfEquivCompactToT2 (f:=e) cF
  exact ⟨h,fun p => congrArg Subtype.val (fac p)⟩

/-- Equality of fibers does not need to be supplied for arbitrary pairs
of parameter values. Equality of endpoint positions and the proved
noncrossing of different edges in each drawing suffice. -/
theorem same_fibers_of_embedded_edges {E T X : Type*} (a b : E → T → X)
    (u v : T) (ha : ∀ e, Injective (a e)) (hb : ∀ e, Injective (b e))
    (h0 : ∀ e, a e u = b e u) (h1 : ∀ e, a e v = b e v)
    (xa : ∀ e f, e ≠ f → ∀ s t, a e s=a f t → (s=u ∨ s=v) ∧ (t=u ∨ t=v))
    (xb : ∀ e f, e ≠ f → ∀ s t, b e s=b f t → (s=u ∨ s=v) ∧ (t=u ∨ t=v)) :
    ∀ (p q : E × T), uncurry a p=uncurry a q ↔ uncurry b p=uncurry b q := by
  rintro ⟨e,s⟩ ⟨f,t⟩
  change a e s=a f t ↔ b e s=b f t
  by_cases he : e=f
  · subst f
    exact ⟨fun h => congrArg (b e) (ha e h),fun h => congrArg (a e) (hb e h)⟩
  · have htip (i : E) (r : T) (h : r=u ∨ r=v) : a i r=b i r := by
      rcases h with rfl|rfl; exact h0 _; exact h1 _
    constructor
    · intro h; obtain ⟨l,r⟩ := xa e f he s t h
      exact (htip _ _ l).symm.trans (h.trans (htip _ _ r))
    · intro h; obtain ⟨l,r⟩ := xb e f he s t h
      exact (htip _ _ l).trans (h.trans (htip _ _ r).symm)

/-- Complete global reassembly for the finite family, including the
declaration that it is the original endpoints which are identified.
Apply this also with the subtype of physical edges incident to one
owner; the hypotheses restrict by subtype injectivity. -/
theorem finite_redrawing_homeo {E T X : Type*} [Finite E] [TopologicalSpace T] [CompactSpace T]
    [TopologicalSpace X] [T2Space X] (a b : E → T → X) (u v : T)
    (ca : ∀ e, Continuous (a e)) (cb : ∀ e, Continuous (b e))
    (ha : ∀ e, Injective (a e)) (hb : ∀ e, Injective (b e))
    (h0 : ∀ e, a e u = b e u) (h1 : ∀ e, a e v = b e v)
    (xa : ∀ e f, e ≠ f → ∀ s t, a e s=a f t → (s=u ∨ s=v) ∧ (t=u ∨ t=v))
    (xb : ∀ e f, e ≠ f → ∀ s t, b e s=b f t → (s=u ∨ s=v) ∧ (t=u ∨ t=v)) :
    ∃ h : ↥(range (uncurry a)) ≃ₜ ↥(range (uncurry b)),
      ∀ e t, ↑(h (rangeFactorization (uncurry a) (e,t))) = b e t := by
  letI : TopologicalSpace E := ⊥
  letI : DiscreteTopology E := ⟨rfl⟩
  obtain ⟨h,hh⟩ := compact_ranges_homeo (uncurry a) (uncurry b)
    (continuous_prod_of_discrete_left.mpr ca) (continuous_prod_of_discrete_left.mpr cb)
    (same_fibers_of_embedded_edges a b u v ha hb h0 h1 xa xb)
  exact ⟨h,fun e t => hh (e,t)⟩

/-- In particular a simple closed parametrization of one original
union gives an actual simple closed parametrization of the replacement
union. E.g. specialize `Q` to the unit circle. -/
theorem reparametrize_carrier {Q X Y : Type*} [TopologicalSpace Q]
    [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
    (h : ↥A ≃ₜ ↥B) (γ : Q → X) (hc : Continuous γ) (hi : Injective γ) (ht : range γ = A) :
    ∃ δ : Q → Y, Continuous δ ∧ Injective δ ∧ range δ = B := by
  let f : Q → A := fun q => ⟨γ q,ht ▸ mem_range_self q⟩
  have hf : Continuous f := hc.subtype_mk _
  have hf' : Injective f := fun x y e => hi (congrArg Subtype.val e)
  have hs : Surjective f := by
    rintro ⟨x,hx⟩
    obtain ⟨q,hq⟩ := ht ▸ hx
    exact ⟨q,Subtype.ext hq⟩
  let δ : Q → Y := fun q => h (f q)
  refine ⟨δ,continuous_subtype_val.comp (h.continuous.comp hf),
    Subtype.val_injective.comp (h.injective.comp hf'),?_⟩
  ext y
  constructor
  · rintro ⟨q,rfl⟩; exact (h (f q)).property
  · intro hy
    obtain ⟨q,hq⟩ := hs (h.symm ⟨y,hy⟩)
    exact ⟨q,by change ↑(h (f q))=y; rw [hq,h.apply_symm_apply]⟩

end CurvedJ3.PolyReplace

#print axioms CurvedJ3.PolyReplace.finite_redrawing_homeo
#print axioms CurvedJ3.PolyReplace.reparametrize_carrier
