import StraightCarriers
import PhysicalEdges

/-! # Local continuity of actual maximal carrier matching

When two distinct closed Jordan pieces agree locally along their two-owner
seam, overlapping maximal collinear segments can differ only if their common
part contains a true multisite. The component argument also handles endpoints.
-/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Straight
open Set CurvedDudeney Function
open scoped Classical

/-- Exact parametrization of the greatest straight segment along the line of
a positive common chord; both endpoints are actual points of the frontier. -/
theorem carrier_line_component {C A : Set Plane} (hC : IsCompact C)
    (hA : MaximalIn C A) {p q : Plane} (hn : p ≠ q) (hp : p ∈ A) (hq : q ∈ A) :
    let L : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap p q
    A = L '' connectedComponentIn ((L : ℝ → Plane) ⁻¹' C) 0 := by
  let L : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap p q
  let T := (L : ℝ → Plane) ⁻¹' C
  have hL : Injective L := AffineMap.lineMap_injective ℝ hn
  have hpq := hA.convex.segment_subset hp hq
  obtain ⟨l,r,hl,hr,hcc⟩ := Beta.line_component_interval C hC p q hn (hpq.trans hA.2.1)
  change connectedComponentIn T 0 = Icc l r at hcc
  have hu : L '' connectedComponentIn T 0 = segment ℝ (L l) (L r) := by
    rw [hcc, ← segment_eq_Icc (show l ≤ r by linarith), image_segment]
  have hinc : A ⊆ L '' connectedComponentIn T 0 := by
    obtain ⟨a,b,_,hab⟩ := hA.1
    have hap : p ∈ segment ℝ a b := hab.le hp
    have haq : q ∈ segment ℝ a b := hab.le hq
    rw [segment_eq_image_lineMap] at hap haq
    obtain ⟨s,_,hs⟩ := hap
    obtain ⟨t,_,ht⟩ := haq
    have hst : s ≠ t := by intro he; exact hn (hs.symm.trans (he ▸ ht))
    let u := (0-s)/(t-s)
    let v := (1-s)/(t-s)
    have hau : L u = a := (Beta.line_reparam a b p q s t hs ht hst 0).trans (by simp)
    have hbv : L v = b := (Beta.line_reparam a b p q s t hs ht hst 1).trans (by simp)
    have he : A = L '' segment ℝ u v := by rw [image_segment,hau,hbv,hab]
    have hst' : segment ℝ u v ⊆ T := by
      intro z hz
      exact hA.2.1 (he.ge ⟨z,hz,rfl⟩)
    have h0 : (0 : ℝ) ∈ segment ℝ u v := by
      obtain ⟨z,hz,hzp⟩ := he.le hp
      have hz0 : z = 0 := hL (hzp.trans (by simp [L]))
      exact hz0 ▸ hz
    rw [he]
    exact image_mono ((convex_segment ℝ u v).isPreconnected.subset_connectedComponentIn h0 hst')
  have hs : L '' connectedComponentIn T 0 ⊆ C := by
    rintro _ ⟨s,hs,rfl⟩
    exact connectedComponentIn_subset T 0 hs
  exact (hA.2.2 (L l) (L r) (hinc.trans hu.le) (hu.ge.trans hs)).symm.trans hu.symm

private theorem line_comps_subset {C D : Set ℝ} (hD : IsClosed D) {p : ℝ}
    (hpc : p ∈ C) (hpd : p ∈ D)
    (h : ∀ z ∈ connectedComponentIn C p, z ∈ connectedComponentIn D p →
      ∃ ε > 0, ∀ y ∈ Metric.ball z ε, y ∈ C → y ∈ D) :
    connectedComponentIn C p ⊆ connectedComponentIn D p := by
  let A := connectedComponentIn C p
  let B := connectedComponentIn D p
  have hB : IsClosed B := by
    change IsClosed (connectedComponentIn D p)
    rw [connectedComponentIn_eq_image hpd]
    exact hD.isClosedMap_subtype_val _ isClosed_connectedComponent
  have hc : IsConnected A := isConnected_connectedComponentIn_iff.mpr hpc
  letI : ConnectedSpace ↥A := isConnected_iff_connectedSpace.mp hc
  let G : Set ↥A := ((↑) : ↥A → ℝ) ⁻¹' B
  have hcG : IsClosed G := hB.preimage continuous_subtype_val
  have hoG : IsOpen G := by
    apply Metric.isOpen_iff.mpr
    intro z hz
    obtain ⟨ε,hε,he⟩ := h z z.2 hz
    refine ⟨ε,hε,?_⟩
    let W := A ∩ Metric.ball (z:ℝ) ε
    have hconv : Convex ℝ A := convex_iff_ordConnected.mpr hc.isPreconnected.ordConnected
    have hw : IsPreconnected W := (hconv.inter (convex_ball (z:ℝ) ε)).isPreconnected
    have hwd : W ⊆ D := fun y hy => he y hy.2 (connectedComponentIn_subset C p hy.1)
    have hzW : (z:ℝ) ∈ W := ⟨z.2,Metric.mem_ball_self hε⟩
    have hWB := hw.subset_connectedComponentIn hzW hwd
    have heq := connectedComponentIn_eq (show (z:ℝ) ∈ connectedComponentIn D p from hz)
    intro y hy
    exact heq.ge (hWB ⟨y.2,hy⟩)
  have hne : G.Nonempty := ⟨⟨p,mem_connectedComponentIn hpc⟩,mem_connectedComponentIn hpd⟩
  have hG : G = univ := (show IsClopen G from ⟨hcG,hoG⟩).eq_univ hne
  intro y hy
  have hy' : (⟨y,hy⟩ : ↥A) ∈ G := hG.ge (mem_univ _)
  exact hy'

/-- If two closed ambient sets agree locally at every point shared by
their overlapping candidate carriers, the two maximal carriers coincide. -/
theorem eq_of_local_agreement {C D A B : Set Plane} (hC : IsCompact C) (hD : IsCompact D)
    (hA : MaximalIn C A) (hB : MaximalIn D B) {p q : Plane} (hn : p ≠ q)
    (hp : p ∈ A ∩ B) (hq : q ∈ A ∩ B)
    (hloc : ∀ z ∈ A ∩ B, ∃ U : Set Plane, IsOpen U ∧ z ∈ U ∧ C ∩ U = D ∩ U) :
    A = B := by
  let L : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap p q
  let S := (L : ℝ → Plane) ⁻¹' C
  let T := (L : ℝ → Plane) ⁻¹' D
  have hLc : Continuous L := AffineMap.lineMap_continuous
  have heA : A = L '' connectedComponentIn S 0 := carrier_line_component hC hA hn hp.1 hq.1
  have heB : B = L '' connectedComponentIn T 0 := carrier_line_component hD hB hn hp.2 hq.2
  have h0 : (0:ℝ) ∈ S := by change L 0 ∈ C; simpa [L] using hA.2.1 hp.1
  have h1 : (0:ℝ) ∈ T := by change L 0 ∈ D; simpa [L] using hB.2.1 hp.2
  have hloc' (z : ℝ) (hz : z ∈ connectedComponentIn S 0) (hz' : z ∈ connectedComponentIn T 0) :
      ∃ ε > 0, ∀ y ∈ Metric.ball z ε, y ∈ S ↔ y ∈ T := by
    obtain ⟨U,hU,hzU,he⟩ := hloc (L z) ⟨heA.ge ⟨z,hz,rfl⟩,heB.ge ⟨z,hz',rfl⟩⟩
    obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp (hU.preimage hLc) z hzU
    refine ⟨ε,hε,?_⟩
    intro y hy
    exact ⟨fun h => (he.le ⟨h,hsub hy⟩).1,fun h => (he.ge ⟨h,hsub hy⟩).1⟩
  have hST : connectedComponentIn S 0 ⊆ connectedComponentIn T 0 := by
    apply line_comps_subset (hD.isClosed.preimage hLc) h0 h1
    intro z hz hz'
    obtain ⟨ε,he,HH⟩ := hloc' z hz hz'
    exact ⟨ε,he,fun y hy => (HH y hy).mp⟩
  have hTS : connectedComponentIn T 0 ⊆ connectedComponentIn S 0 := by
    apply line_comps_subset (hC.isClosed.preimage hLc) h1 h0
    intro z hz hz'
    obtain ⟨ε,he,HH⟩ := hloc' z hz' hz
    exact ⟨ε,he,fun y hy => (HH y hy).mpr⟩
  rw [heA,heB,subset_antisymm hST hTS]

/-- Genuine geometric dichotomy on a physical seam. Distinct maximal
carriers genuinely share a true multisite, the hypothesis for selection by
marked lengths. There is no finite-length hypothesis on the old frontiers. -/
theorem equal_or_share_site {X : Set Plane} {P : Fin 3 → Set Plane}
    (H : Physical.Partition X P) (T : TwoCuts X P) {i j : Fin 3} (hij : i ≠ j)
    {A B : Set Plane} (ha : MaximalIn (frontier (P i)) A)
    (hb : MaximalIn (frontier (P j)) B) {p q : Plane} (hpq : p ≠ q)
    (hp : p ∈ A ∩ B) (hq : q ∈ A ∩ B) :
    A = B ∨ ∃ s ∈ Physical.sites T, s ∈ A ∩ B := by
  by_cases hs : ∃ s ∈ Physical.sites T, s ∈ A ∩ B
  · exact Or.inr hs
  left
  have hCi : IsJordanCurve (frontier (P i)) := (Alpha.jordanPieceTopology _ (H.jordan i)).2.2.2.2
  have hCj : IsJordanCurve (frontier (P j)) := (Alpha.jordanPieceTopology _ (H.jordan j)).2.2.2.2
  apply eq_of_local_agreement (curve_compact hCi) (curve_compact hCj) ha hb hpq hp hq
  intro x hx
  have hni : x ∉ Physical.sites T := fun hh => hs ⟨x,hh,hx⟩
  have hfi := ha.2.1 hx.1
  have hfj := hb.2.1 hx.2
  have hi := (H.closed i).closure_eq.le (frontier_subset_closure hfi)
  have hj := (H.closed j).closure_eq.le (frontier_subset_closure hfj)
  have hin : x ∈ interior X := by
    by_contra hn
    have hr : x ∈ frontier X := by rw [H.closed_host.frontier_eq]; exact ⟨H.subset_host i hi,hn⟩
    exact hni (Finset.mem_union_left _ ((Physical.mem_rimSites H T x).mpr
      ⟨hr,Physical.two_le_owners hij hi hj⟩))
  have hjust (l : Fin 3) (hl : x ∈ P l) : l = i ∨ l = j := by
    by_contra! H'
    exact hni (Finset.mem_union_right _ ((Physical.mem_innerSites H T x).mpr
      ⟨hin,Physical.three_owners hij H'.1.symm H'.2.symm hi hj hl⟩))
  obtain ⟨U,hU,hxU,_,_,_,he⟩ := H.ordinary hin hij hi hj hjust
  exact ⟨U,hU,hxU,he⟩

#print axioms eq_of_local_agreement
#print axioms equal_or_share_site
end RegularPolygonJordan.Straight

