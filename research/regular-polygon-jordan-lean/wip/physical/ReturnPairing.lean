import CurvedJ3.IntervalReturn
import CurvedJ3.ReturnReversal
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Exact pairing of complementary exterior components

From only one-step charts, involutive congruence and seam maps, compactness,
and the finite singular set, the entire open component containing a good
exterior point is paired onto a different whole component. No a.e. or
pre-existing return partition is a hypothesis. -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Return
open Function Set Reversal
open scoped Classical

theorem first_unique {X : Type*} {F : X → X} {E B : Set X} {m n : ℕ} {x y z : X}
    (h : First F E B m x y) (h' : First F E B n x z) : m = n ∧ y = z := by
  obtain ⟨_,hy,hm,hym,avoid⟩ := h
  obtain ⟨_,hz,hn,hzn,avoid'⟩ := h'
  rcases lt_trichotomy m n with hh | rfl | hh
  · exact (avoid' m hm hh (Or.inl (hym.symm ▸ hy))).elim
  · exact ⟨rfl,hym.symm.trans hzn⟩
  · exact (avoid n hn hh (Or.inl (hzn.symm ▸ hz))).elim

theorem regular_not_exceptional {X : Type*} {F : X → X} {E B : Set X} (hEB : Disjoint E B)
    {n : ℕ} {x y : X} (h : First F E B n x y) : x ∉ exceptional F E B := by
  obtain ⟨_,hy,hn,hh,hno⟩ := h
  rintro ⟨_,m,hm,hB,hE⟩
  rcases lt_trichotomy m n with h | rfl | h
  · exact hno m hm h (Or.inr hB)
  · exact disjoint_left.mp hEB hy (hh ▸ hB)
  · exact hE n hn h (hh.symm ▸ hy)

theorem component_return {J : Type*} {C I : ℝ → ℝ} {S E B K : Set ℝ}
    (hC : Involutive C) (hI : Involutive I)
    (hEfix : ∀ x ∈ E, I x = x) (hBfix : ∀ x ∈ B, I x = x)
    (he : IsOpen E) (hEB : Disjoint E B) (hB : B.Finite)
    (hES : E ⊆ S) (hSK : S ⊆ K) (hK : IsCompact K)
    (hFS : MapsTo (I ∘ C) S S) (a : Atlas (I ∘ C) S E B J)
    {x : ℝ} (hx : x ∈ E \ exceptional (I ∘ C) E B) :
    let F := I ∘ C
    let W := E \ exceptional F E B
    let U := connectedComponentIn W x
    ∃ n : ℕ, ∃ g : ℝ ≃ᵢ ℝ, (∀ z ∈ U, First F E B n z (g z)) ∧
      g '' U ⊆ W ∧ g '' U ⊆ connectedComponentIn W (g x) := by
  let F := I ∘ C
  let W := E \ exceptional F E B
  let U := connectedComponentIn W x
  have inj : Injective F := hI.injective.comp hC.injective
  have hopen : IsOpen W := he.sdiff ((exceptional_finite inj E hB).isClosed)
  have hu := (isConnected_connectedComponentIn_iff.mpr hx : IsConnected U)
  have hball := Metric.isOpen_iff.mp (show IsOpen U from hopen.connectedComponentIn) x
    (mem_connectedComponentIn hx)
  have hUW : U ⊆ W := connectedComponentIn_subset W x
  have hUE : U ⊆ E := fun _ hz => (hUW hz).1
  have hQ : Disjoint U (exceptional F E B) := disjoint_left.mpr fun _ hz => (hUW hz).2
  obtain ⟨n,hn,hret,hfresh,g,hg⟩ := uniform_first_return inj a hFS hK hSK hUE
    (hUE.trans hES) hQ hu ⟨x,hball⟩
  have hF (z : ℝ) (hz : z ∈ U) : First F E B n z (g z) := by
    refine ⟨hUE hz,hg hz ▸ hret z hz,hn,hg hz,?_⟩
    intro j hj hjn hterm
    rcases hterm with he' | hb'
    · exact hfresh j hj hjn z hz he'
    · exact (hUW hz).2 ⟨hUE hz,j,hj,hb',fun k hk hkj => hfresh k hk (hkj.trans hjn) z hz⟩
  have hGW : g '' U ⊆ W := by
    rintro _ ⟨z,hz,rfl⟩
    have h := hF z hz
    exact ⟨h.2.1,regular_not_exceptional hEB (h.reverse hC hI hEfix hBfix)⟩
  exact ⟨n,g,hF,hGW,(hu.image _ g.continuous.continuousOn).isPreconnected.subset_connectedComponentIn
    ⟨x,mem_connectedComponentIn hx,rfl⟩ hGW⟩

/-- Each good exterior interval pairs bijectively (including uniform time
and affine isometry) onto an entire different component. The reversed
itinerary gives its pointwise inverse. -/
theorem component_pairing {J : Type*} {C I : ℝ → ℝ} {S E B K : Set ℝ}
    (hC : Involutive C) (hI : Involutive I) (hCfree : ∀ x ∈ S, C x ≠ x)
    (hEfix : ∀ x ∈ E, I x = x) (hBfix : ∀ x ∈ B, I x = x)
    (hFix : ∀ x ∈ S, I x = x → x ∈ E ∪ B)
    (he : IsOpen E) (hEB : Disjoint E B) (hB : B.Finite)
    (hES : E ⊆ S) (hSK : S ⊆ K) (hK : IsCompact K)
    (hFS : MapsTo (I ∘ C) S S) (a : Atlas (I ∘ C) S E B J)
    {x : ℝ} (hx : x ∈ E \ exceptional (I ∘ C) E B) :
    let F := I ∘ C
    let W := E \ exceptional F E B
    let U := connectedComponentIn W x
    ∃ n : ℕ, ∃ g : ℝ ≃ᵢ ℝ, (∀ z ∈ U, First F E B n z (g z)) ∧
      g '' U = connectedComponentIn W (g x) ∧
      U ≠ connectedComponentIn W (g x) := by
  let F := I ∘ C
  let W := E \ exceptional F E B
  let U := connectedComponentIn W x
  have xU : x ∈ U := mem_connectedComponentIn hx
  obtain ⟨n,g,hF,hGW,hGV⟩ := component_return hC hI hEfix hBfix he hEB hB hES hSK hK hFS a hx
  let V := connectedComponentIn W (g x)
  have gxU : g x ∈ g '' U := ⟨x,xU,rfl⟩
  have gy : g x ∈ W := hGW gxU
  have gxV : g x ∈ V := hGV gxU
  obtain ⟨m,f,hF',_,hFU'⟩ := component_return hC hI hEfix hBfix he hEB hB hES hSK hK hFS a gy
  have hrev (z : ℝ) (hz : z ∈ U) : First F E B n (g z) z :=
    (hF z hz).reverse hC hI hEfix hBfix
  obtain ⟨_,heq⟩ := first_unique (hF' (g x) gxV) (hrev x xU)
  have hFU : f '' V ⊆ U := by
    change f '' V ⊆ connectedComponentIn W (f (g x)) at hFU'
    rwa [heq] at hFU'
  have gr (z : ℝ) (hz : z ∈ V) : g (f z) = z := (first_unique
    (hF (f z) (hFU ⟨z,hz,rfl⟩)) ((hF' z hz).reverse hC hI hEfix hBfix)).2
  have surj : g '' U = V := subset_antisymm hGV fun z hz => ⟨f z,hFU ⟨z,hz,rfl⟩,gr z hz⟩
  refine ⟨n,g,hF,surj,?_⟩
  intro hself
  have hmaps : MapsTo g U U := fun z hz => hself ▸ (hGV ⟨z,hz,rfl⟩)
  have inv (z : ℝ) (hz : z ∈ U) : g (g z) = z :=
    (first_unique (hF (g z) (hmaps hz)) (hrev z hz)).2
  obtain ⟨z,hz,hgz⟩ := interval_involution_has_fixed (isConnected_connectedComponentIn_iff.mpr hx)
    g.continuous.continuousOn hmaps inv
  have hzW : z ∈ W := connectedComponentIn_subset W x hz
  exact (hF z hz).ne_within hC hI hCfree hEfix hFix hFS (hES hzW.1) hgz.symm

#print axioms component_pairing
end RegularPolygonJordan.Return
