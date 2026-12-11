import Mathlib.Topology.MetricSpace.Thickening
import CurvedDudeney.Beta.EnumerationFree
import CurvedDudeney.Alpha.EnumerationFree

/-! Actual maximal straight carriers and the finite complementary gaps of the residual closure. -/

namespace CurvedDudeney.Beta

open Set
open scoped BigOperators

set_option autoImplicit false

noncomputable section

/-! ## v6: finite maximal straight carriers, independently of residual finiteness. -/

/-- Distinct maximal straight carrier keys on a Jordan boundary have
disjoint open parts. Relative openness supplies a second common point
whenever the open parts meet. -/
theorem maximalStraight_disjoint_open {D : Three} {a b : IntrinsicArc D}
    (ha : MaximalStraight a) (hb : MaximalStraight b) (ho : a.owner = b.owner)
    (hne : a.arc.carrier ≠ b.arc.carrier) :
    Disjoint (arcOpen a.arc) (arcOpen b.arc) := by
  apply Set.disjoint_left.mpr
  intro x hxa hxb
  obtain ⟨U, hU, he⟩ := arcOpen_relative_jordan
    (Alpha.jordanPieceTopology _ (D.jordan b.owner)).2.2.2.2 b.arc b.boundary
  have hxU : x ∈ U := (he ▸ hxb).2
  obtain ⟨y, hy, hyA⟩ : ∃ y : Plane, x ≠ y ∧ y ∈ a.arc.carrier := by
    by_cases h : x = a.arc.start
    · exact ⟨a.arc.finish, by rw [h]; exact Alpha.arc_start_ne_finish a.arc, arcEnd_mem a.arc true⟩
    · exact ⟨a.arc.start, h, arcEnd_mem a.arc false⟩
  have hc : Convex ℝ a.arc.carrier := by
    rw [ha.1]
    exact convex_segment (𝕜 := ℝ) _ _
  obtain ⟨z, hz, hsmall⟩ := short_segment U hU x y hxU hy
  have hza : z ∈ a.arc.carrier :=
    hc.segment_subset hxa.1 hyA (hsmall (right_mem_segment ℝ _ _)).1
  have hzU : z ∈ U := (hsmall (right_mem_segment ℝ _ _)).2
  have hzb : z ∈ b.arc.carrier := by
    have hfront : z ∈ frontier (D.pieces b.owner) := ho ▸ a.boundary hza
    have hm : z ∈ arcOpen b.arc := by rw [he]; exact ⟨hfront, hzU⟩
    exact hm.1
  exact hne (maximalStraight_same_of_overlap ha hb ho x z hz hxa.1 hza hxb.1 hzb).2

/-- Use the common Jordan packing theory on actual straight carrier keys.
The parameter type need not be finite a priori. -/
theorem finite_maximal_family_of_diam {D : Three} {σ : Type*}
    (A : σ → IntrinsicArc D) (hmax : ∀ s, MaximalStraight (A s))
    (hkey : Function.Injective (fun s => straightKey (A s)))
    (δ : ℝ) (hδ : 0 < δ) (hsize : ∀ s, δ ≤ Metric.diam (A s).arc.carrier) :
    Finite σ := by
  classical
  let W (i : Fin 3) := {s : σ // (A s).owner = i}
  have hW (i : Fin 3) : Finite (W i) := by
    refine finite_diam_arcs_in_jordan (Alpha.jordanPieceTopology _ (D.jordan i)).2.2.2.2
      (fun s : W i => (A s.val).arc) ?_ ?_ δ hδ ?_
    · intro s x hx
      rw [← s.property]
      exact (A s.val).boundary hx
    · intro s t hne
      have ho := s.property.trans t.property.symm
      apply maximalStraight_disjoint_open (hmax s.val) (hmax t.val) ho
      intro he
      exact hne (Subtype.ext (hkey ((straightKey_eq_iff _ _).mpr ⟨ho, he⟩)))
    · exact fun s => hsize s.val
  letI (i : Fin 3) : Finite (W i) := hW i
  let f : σ → Σ i : Fin 3, W i := fun s => ⟨(A s).owner, ⟨s, rfl⟩⟩
  exact Finite.of_injective f (fun s t h => congrArg (fun z : Σ i : Fin 3, W i => z.2.val) h)

/-- At a fixed actual intrinsic occurrence only finitely many maximal
straight carrier keys meet the point, including their endpoints. -/
theorem finite_maximal_keys_at_point {D : Three} (i : Fin 3) (x : Plane) :
    {k : Fin 3 × Set Plane | ∃ a : IntrinsicArc D, MaximalStraight a ∧
      straightKey a = k ∧ a.owner = i ∧ x ∈ a.arc.carrier}.Finite := by
  classical
  let W := {k : Fin 3 × Set Plane | ∃ a : IntrinsicArc D, MaximalStraight a ∧
      straightKey a = k ∧ a.owner = i ∧ x ∈ a.arc.carrier}
  change Finite W
  choose A hmax hkey ho hx using fun k : W => k.property
  apply finite_arcs_at_point_in_jordan (Alpha.jordanPieceTopology _ (D.jordan i)).2.2.2.2
    (fun k : W => (A k).arc) _ _ x hx
  · intro k z hz
    rw [← ho k]
    exact (A k).boundary hz
  · intro k l hne
    have hei := (ho k).trans (ho l).symm
    apply maximalStraight_disjoint_open (hmax k) (hmax l) hei
    intro he
    exact hne (Subtype.ext ((hkey k).symm.trans
      (((straightKey_eq_iff _ _).mpr ⟨hei, he⟩).trans (hkey l))))

/-- Actual marked maximal carriers are finite, independently of the
number of unmarked straight intervals of the Jordan curves. -/
theorem finite_marked_maximal_keys {D : Three} (I : Incidence D) :
    {k : Fin 3 × Set Plane | ∃ a : IntrinsicArc D, MaximalStraight a ∧
      MarkedArc I a ∧ straightKey a = k}.Finite := by
  classical
  have h := (marked_finite (D := D) (I := I)).biUnion
    (fun p _ => finite_maximal_keys_at_point (D := D) p.owner p.point)
  apply h.subset
  rintro k ⟨a, ha, ⟨c, x, hm, hx⟩, hk⟩
  let p : IntrinsicPoint D := ⟨a.owner, x, a.boundary hx⟩
  exact mem_iUnion₂.mpr ⟨p, ⟨c, hm⟩, a, ha, hk, rfl, hx⟩

/-- A segment containing two distinct points on the reference line has
a real interval representation on that same line. -/
theorem segment_on_common_line (x y p q : Plane) (hxy : x ≠ y)
    (hx : x ∈ segment ℝ p q) (hy : y ∈ segment ℝ p q) :
    ∃ u v : ℝ, (AffineMap.lineMap x y) '' segment ℝ u v = segment ℝ p q := by
  rw [segment_eq_image_lineMap] at hx hy
  obtain ⟨s, _, hs⟩ := hx
  obtain ⟨t, _, ht⟩ := hy
  have hst : s ≠ t := by
    intro he
    exact hxy (hs.symm.trans (he ▸ ht))
  let u := (0-s)/(t-s)
  let v := (1-s)/(t-s)
  have hu : AffineMap.lineMap x y u = p :=
    (line_reparam p q x y s t hs ht hst 0).trans (by simp)
  have hv : AffineMap.lineMap x y v = q :=
    (line_reparam p q x y s t hs ht hst 1).trans (by simp)
  exact ⟨u, v, by rw [image_segment, hu, hv]⟩

/-- A maximal straight carrier absorbs any connected interval on its
line meeting it at the reference point, provided the interval is locally
in the actual boundary wherever it meets the maximal carrier. This
compact connected-component argument is independent of incidence. -/
theorem maximalStraight_absorb_line {D : Three} (a : IntrinsicArc D)
    (ha : MaximalStraight a) (x y : Plane) (hxy : x ≠ y)
    (hxyA : segment ℝ x y ⊆ a.arc.carrier) (u v : ℝ)
    (h0 : (0 : ℝ) ∈ segment ℝ u v)
    (hlocal : ∀ z ∈ a.arc.carrier ∩ (AffineMap.lineMap x y '' segment ℝ u v),
      ∃ U : Set Plane, IsOpen U ∧ z ∈ U ∧
        (AffineMap.lineMap x y '' segment ℝ u v) ∩ U ⊆ frontier (D.pieces a.owner)) :
    AffineMap.lineMap x y '' segment ℝ u v ⊆ a.arc.carrier := by
  classical
  let K := frontier (D.pieces a.owner)
  let L : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap x y
  let P := (L : ℝ → Plane) ⁻¹' K
  let T := connectedComponentIn P 0
  let B := segment ℝ u v
  have hL : Function.Injective L := AffineMap.lineMap_injective ℝ hxy
  have hx : x ∈ a.arc.carrier := hxyA (left_mem_segment ℝ _ _)
  have hy : y ∈ a.arc.carrier := hxyA (right_mem_segment ℝ _ _)
  obtain ⟨l,r,hl,hr,hT⟩ := line_component_interval K
    (piece_frontier_compact D a.owner) x y hxy (hxyA.trans a.boundary)
  change T = Icc l r at hT
  have hTclosed : IsClosed T := hT.symm ▸ isClosed_Icc
  have hlr : l < r := by linarith
  have hcarrier : L '' T = a.arc.carrier := by
    obtain ⟨s,t,he⟩ := segment_on_common_line x y a.arc.start a.arc.finish hxy
      (ha.1 ▸ hx) (ha.1 ▸ hy)
    change L '' segment ℝ s t = _ at he
    rw [← ha.1] at he
    have hsub : segment ℝ s t ⊆ P := by
      intro z hz
      apply a.boundary
      rw [← he]
      exact ⟨z,hz,rfl⟩
    have hzero : (0 : ℝ) ∈ segment ℝ s t := by
      rw [← he] at hx
      obtain ⟨z,hz,hze⟩ := hx
      have hz0 : z = 0 := hL (hze.trans (by simp [L]))
      exact hz0 ▸ hz
    have hsegT : segment ℝ s t ⊆ T :=
      (by rw [segment_eq_uIcc]; exact isPreconnected_uIcc :
        IsPreconnected (segment ℝ s t)).subset_connectedComponentIn hzero hsub
    have hAT : a.arc.carrier ⊆ L '' T := by rw [← he]; exact image_mono hsegT
    have heT : L '' T = segment ℝ (L l) (L r) := by
      rw [hT, ← segment_eq_Icc hlr.le, image_segment]
    have hBnd : segment ℝ (L l) (L r) ⊆ K := by
      rw [← heT]
      rintro _ ⟨z,hz,rfl⟩
      exact connectedComponentIn_subset P 0 hz
    let b : IntrinsicArc D := ⟨a.owner, segmentArc (L l) (L r) (hL.ne hlr.ne),
      by rw [segmentArc_carrier]; exact hBnd⟩
    have hab : a.arc.carrier ⊆ b.arc.carrier := by
      change _ ⊆ (segmentArc (L l) (L r) (hL.ne hlr.ne)).carrier
      rw [segmentArc_carrier, ← heT]
      exact hAT
    have hEq := ha.2 b rfl (segmentArc_straight (L l) (L r) (hL.ne hlr.ne)) hab
    change a.arc.carrier = (segmentArc (L l) (L r) (hL.ne hlr.ne)).carrier at hEq
    rw [segmentArc_carrier, ← heT] at hEq
    exact hEq.symm
  have hnear (z : ↥(B ∩ T)) : ∃ U : Set ℝ, IsOpen U ∧ z.val ∈ U ∧
      ∀ w ∈ B, w ∈ U → w ∈ T := by
    have hz : L z.val ∈ a.arc.carrier := by
      rw [← hcarrier]
      exact ⟨z.val,z.property.2,rfl⟩
    obtain ⟨U,hU,hzU,hsub⟩ := hlocal (L z.val) ⟨hz,⟨z.val,z.property.1,rfl⟩⟩
    obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp
      (hU.preimage AffineMap.lineMap_continuous) z.val hzU
    refine ⟨Metric.ball z.val δ, Metric.isOpen_ball, Metric.mem_ball_self hδ, ?_⟩
    intro w hw hwball
    have hsegB : segment ℝ z.val w ⊆ B :=
      (convex_segment (𝕜 := ℝ) u v).segment_subset z.property.1 hw
    have hsegU : segment ℝ z.val w ⊆ Metric.ball z.val δ :=
      (convex_ball z.val δ).segment_subset (Metric.mem_ball_self hδ) hwball
    have hsegP : segment ℝ z.val w ⊆ P := by
      intro t ht
      exact hsub ⟨⟨t,hsegB ht,rfl⟩, hball (hsegU ht)⟩
    have hsegT := (by rw [segment_eq_uIcc]; exact isPreconnected_uIcc :
        IsPreconnected (segment ℝ z.val w)).subset_connectedComponentIn
          (left_mem_segment ℝ _ _) hsegP
    rw [← connectedComponentIn_eq z.property.2] at hsegT
    exact hsegT (right_mem_segment ℝ _ _)
  choose U hU hzU hmap using hnear
  let V := ⋃ z : ↥(B ∩ T), U z
  have hV : IsOpen V := isOpen_iUnion hU
  have hcov : B ⊆ V ∪ Tᶜ := by
    intro w hw
    by_cases ht : w ∈ T
    · exact Or.inl (mem_iUnion.mpr ⟨⟨w,hw,ht⟩,hzU ⟨w,hw,ht⟩⟩)
    · exact Or.inr ht
  have hVT : B ∩ V ⊆ T := by
    rintro w ⟨hw,hwV⟩
    obtain ⟨z,hz⟩ := mem_iUnion.mp hwV
    exact hmap z w hw hz
  have hzeroT : (0 : ℝ) ∈ T := by rw [hT]; exact ⟨hl,by linarith⟩
  have hall : B ⊆ T := by
    intro w hw
    by_contra hn
    have hzV : (0 : ℝ) ∈ V := (hcov h0).resolve_right (fun h => h hzeroT)
    have hB : IsPreconnected B := by
      change IsPreconnected (segment ℝ u v)
      rw [segment_eq_uIcc]
      exact isPreconnected_uIcc
    obtain ⟨z,hz,hzV,hzT⟩ := hB V Tᶜ hV hTclosed.isOpen_compl
      hcov ⟨0,h0,hzV⟩ ⟨w,hw,hn⟩
    exact hzT (hVT ⟨hz,hzV⟩)
  rw [← hcarrier]
  exact image_mono hall

theorem maximalStraight_absorb_segment {D : Three} (a : IntrinsicArc D)
    (ha : MaximalStraight a) (p q x y : Plane) (hxy : x ≠ y)
    (hxA : x ∈ a.arc.carrier) (hyA : y ∈ a.arc.carrier)
    (hxB : x ∈ segment ℝ p q) (hyB : y ∈ segment ℝ p q)
    (hlocal : ∀ z ∈ a.arc.carrier ∩ segment ℝ p q,
      ∃ U : Set Plane, IsOpen U ∧ z ∈ U ∧
        segment ℝ p q ∩ U ⊆ frontier (D.pieces a.owner)) :
    segment ℝ p q ⊆ a.arc.carrier := by
  obtain ⟨u,v,he⟩ := segment_on_common_line x y p q hxy hxB hyB
  have hL : Function.Injective (AffineMap.lineMap x y : ℝ → Plane) :=
    AffineMap.lineMap_injective ℝ hxy
  have h0 : (0 : ℝ) ∈ segment ℝ u v := by
    rw [← he] at hxB
    obtain ⟨z,hz,hze⟩ := hxB
    have hz0 : z = 0 := hL (hze.trans (by simp))
    exact hz0 ▸ hz
  have hc : Convex ℝ a.arc.carrier := by rw [ha.1]; exact convex_segment (𝕜 := ℝ) _ _
  rw [← he]
  exact maximalStraight_absorb_line a ha x y hxy (hc.segment_subset hxA hyA)
    u v h0 (by rw [he]; exact hlocal)

/-- Isometry images retain straightness of the actual carrier. -/
theorem isometryArc_straight (f : Plane ≃ᵢ Plane) (a : Arc)
    (ha : a.IsStraight) : (isometryArc f a).IsStraight := by
  change (isometryArc f a).carrier = segment ℝ (f a.start) (f a.finish)
  rw [isometryArc_carrier, ha, isometry_segment]

/-- On a positive overlap with an unmarked maximal carrier, the entire
carrier matches the other maximal carrier, even if the latter initially
is allowed to have marks. The reverse local chart at every common point
precludes a longer interval on the destination side. -/
theorem maximalStraight_whole_overlap {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) {a b : IntrinsicArc D} (ha : MaximalStraight a)
    (hb : MaximalStraight b) (hne : a.owner ≠ b.owner) (c : Placement)
    (hu : ∀ x ∈ a.arc.carrier, x ∉ I.marks c a.owner)
    (x y : Plane) (hxy : x ≠ y)
    (hxa : x ∈ arcPhysical c a) (hxb : x ∈ arcPhysical c b)
    (hya : y ∈ arcPhysical c a) (hyb : y ∈ arcPhysical c b) :
    ordinaryTransport D c a.owner b.owner '' a.arc.carrier = b.arc.carrier := by
  rw [arcPhysical_image] at hxa hxb hya hyb
  obtain ⟨s,hs,hsx⟩ := hxa
  obtain ⟨t,ht,htx⟩ := hxb
  obtain ⟨u,huA,huy⟩ := hya
  obtain ⟨v,hv,hvy⟩ := hyb
  let p : IntrinsicPoint D := ⟨a.owner,s,a.boundary hs⟩
  let q : IntrinsicPoint D := ⟨b.owner,t,b.boundary ht⟩
  have hpq : physical c p = physical c q := by
    rw [physical_eq_motion,physical_eq_motion]
    exact hsx.trans htx.symm
  have hOrd : Ordinary I c p q :=
    ⟨hne,hpq,hu s hs,fun h => hu s hs ((marks_match J hpq).mpr h)⟩
  let f := ordinaryTransport D c a.owner b.owner
  have hfs : f s = t := ordinaryTransport_point hOrd
  have hfu : f u = v := by
    apply (placementMotion D c b.owner).injective
    change placementMotion D c b.owner (ordinaryTransport D c a.owner b.owner u) = _
    rw [ordinaryTransport_actual]
    exact huy.trans hvy.symm
  have hsu : s ≠ u := fun h => hxy (hsx.symm.trans (h ▸ huy))
  have htv : t ≠ v := by
    simpa only [hfs,hfu] using f.injective.ne hsu
  have hm := ordinary_whole_arc J a c hu (p := p) (q := q) rfl hs hOrd
  have hfb : f '' a.arc.carrier ⊆ frontier (D.pieces b.owner) := by
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨z,hzo,hzp,_⟩ := hm w hw
    change z.owner = b.owner at hzo
    change z.point = f w at hzp
    rw [← hzp,← hzo]
    exact z.onBoundary
  have hseg : f '' a.arc.carrier = segment ℝ (f a.arc.start) (f a.arc.finish) := by
    rw [ha.1,isometry_segment]
  have hfsub : f '' a.arc.carrier ⊆ b.arc.carrier := by
    rw [hseg]
    apply maximalStraight_absorb_segment b hb _ _ t v htv ht hv
    · rw [← hseg,← hfs]; exact ⟨s,hs,rfl⟩
    · rw [← hseg,← hfu]; exact ⟨u,huA,rfl⟩
    · intro z hz
      refine ⟨univ,isOpen_univ,mem_univ _,?_⟩
      rw [← hseg]
      exact fun _ h => hfb h.1
  have hrevseg : f.symm '' b.arc.carrier =
      segment ℝ (f.symm b.arc.start) (f.symm b.arc.finish) := by
    rw [hb.1,isometry_segment]
  have hrevsub : f.symm '' b.arc.carrier ⊆ a.arc.carrier := by
    rw [hrevseg]
    apply maximalStraight_absorb_segment a ha _ _ s u hsu hs huA
    · rw [← hrevseg]; exact ⟨t,ht,by rw [← hfs]; exact f.symm_apply_apply s⟩
    · rw [← hrevseg]; exact ⟨v,hv,by rw [← hfu]; exact f.symm_apply_apply u⟩
    · intro z hz
      obtain ⟨w,hwo,hwp,hOrd'⟩ := hm z hz.1
      obtain ⟨U,hU,hwU,hmap⟩ := ordinary_intrinsic_neighborhood J (ordinary_symm hOrd')
      change w.owner = b.owner at hwo
      change w.point = f z at hwp
      have hback : ordinaryTransport D c w.owner a.owner = f.symm := by
        rw [hwo]
        apply ordinaryTransport_unique
        intro r
        have he := ordinaryTransport_actual D c a.owner b.owner (f.symm r)
        change placementMotion D c b.owner (f (f.symm r)) =
          placementMotion D c a.owner (f.symm r) at he
        rw [f.apply_symm_apply] at he
        exact he.symm
      refine ⟨f ⁻¹' U,hU.preimage f.continuous,by change f z ∈ U; rwa [← hwp],?_⟩
      rintro r ⟨hr,hrU⟩
      have hrB : f r ∈ b.arc.carrier := by
        rw [← hrevseg] at hr
        obtain ⟨k,hk,rfl⟩ := hr
        simpa only [f.apply_symm_apply] using hk
      have he := hmap (f r) (by rw [hwo]; exact b.boundary hrB) hrU
      change ordinaryTransport D c w.owner a.owner (f r) ∈ frontier (D.pieces a.owner) at he
      rw [hback,f.symm_apply_apply] at he
      exact he
  change f '' a.arc.carrier = b.arc.carrier
  apply Subset.antisymm hfsub
  intro z hz
  exact ⟨f.symm z,hrevsub ⟨z,hz,rfl⟩,f.apply_symm_apply z⟩

/-- If at least one end of an actual overlap is globally unmarked, its
diameter is preserved. This is stronger than preservation only between
two unmarked carriers. -/
theorem overlap_diam_of_unmarked {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) {a b : IntrinsicArc D} (h : StraightOverlap a b)
    (hu : ¬ MarkedArc I a ∨ ¬ MarkedArc I b) :
    Metric.diam a.arc.carrier = Metric.diam b.arc.carrier := by
  obtain ⟨ha,hb,hne,c,x,y,hxy,hxa,hxb,hya,hyb⟩ := h
  rcases hu with hu | hu
  · have he := maximalStraight_whole_overlap J ha hb hne c
      (fun z hz hm => hu ⟨c,z,hm,hz⟩) x y hxy hxa hxb hya hyb
    rw [← he,(ordinaryTransport D c a.owner b.owner).isometry.diam_image]
  · have he := maximalStraight_whole_overlap J hb ha hne.symm c
      (fun z hz hm => hu ⟨c,z,hm,hz⟩) x y hxy hxb hxa hyb hya
    rw [← he,(ordinaryTransport D c b.owner a.owner).isometry.diam_image]

/-- Every selected diameter comes from an actually marked maximal
carrier. No separate finite-neighbor hypothesis is required. -/
theorem reachable_diam_marked {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) {a : IntrinsicArc D} (ha : StraightReach I a) :
    ∃ b : IntrinsicArc D, MaximalStraight b ∧ MarkedArc I b ∧
      Metric.diam b.arc.carrier = Metric.diam a.arc.carrier := by
  obtain ⟨hmax,b,hb,hm,hpath⟩ := ha
  clear hmax
  induction hpath with
  | refl => exact ⟨b,hb,hm,rfl⟩
  | @tail z w _ hzw ih =>
    by_cases hw : MarkedArc I w
    · exact ⟨w,hzw.2.1,hw,rfl⟩
    · obtain ⟨m,hm,hmark,he⟩ := ih
      exact ⟨m,hm,hmark,he.trans (overlap_diam_of_unmarked J hzw (Or.inr hw))⟩

/-- The actual finite selected key set, using positive diameter fibres of
global Jordan packing and the finite set of marked keys. -/
theorem finite_straightKeys_actual {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) : (straightKeys I).Finite := by
  classical
  let M := {k : Fin 3 × Set Plane | ∃ a : IntrinsicArc D, MaximalStraight a ∧
    MarkedArc I a ∧ straightKey a = k}
  let V := (fun k : Fin 3 × Set Plane => Metric.diam k.2) '' M
  have hV : V.Finite := (finite_marked_maximal_keys I).image _
  have hpos (r : ℝ) (hr : r ∈ V) : 0 < r := by
    obtain ⟨k,⟨a,_,_,hk⟩,rfl⟩ := hr
    rw [← hk]
    change 0 < Metric.diam a.arc.carrier
    exact Metric.diam_pos ⟨a.arc.start,arcEnd_mem a.arc false,a.arc.finish,
      arcEnd_mem a.arc true,Alpha.arc_start_ne_finish a.arc⟩
      (Alpha.arc_upstream a.arc).isArc.isCompact.isBounded
  have hfiber (r : ℝ) (hr : r ∈ V) :
      {k : Fin 3 × Set Plane | k ∈ straightKeys I ∧ Metric.diam k.2 = r}.Finite := by
    let W := {k : Fin 3 × Set Plane | k ∈ straightKeys I ∧ Metric.diam k.2 = r}
    change Finite W
    choose A hA hkey using fun k : W => (show ∃ a : IntrinsicArc D, StraightReach I a ∧ straightKey a = k.val from k.property.1)
    refine finite_maximal_family_of_diam A (fun k => (hA k).1) ?_ r (hpos r hr) ?_
    · intro k l he
      exact Subtype.ext ((hkey k).symm.trans (he.trans (hkey l)))
    · intro k
      have he := k.property.2
      rw [← hkey k] at he
      exact he.ge
  apply (hV.biUnion hfiber).subset
  rintro k ⟨a,ha,rfl⟩
  obtain ⟨b,hb,hm,he⟩ := reachable_diam_marked J ha
  exact mem_iUnion₂.mpr ⟨Metric.diam a.arc.carrier,
    ⟨straightKey b,⟨b,hb,hm,rfl⟩,he⟩,⟨a,ha,rfl⟩,rfl⟩

/-- A planar affine line can be parametrized using either nonconstant
coordinate. This only uses the supporting line equation. -/
theorem lineMap_of_common_linear_level (a b d : ℝ) (x y z : Plane)
    (hne : a ≠ 0 ∨ b ≠ 0) (hxy : x ≠ y)
    (hx : Eta.lin a b x = d) (hy : Eta.lin a b y = d) (hz : Eta.lin a b z = d) :
    ∃ t : ℝ, AffineMap.lineMap x y t = z := by
  have hcoord (t : ℝ) (i : Fin 2) :
      (AffineMap.lineMap x y t) i = (1-t)*x i+t*y i := by
    rw [AffineMap.lineMap_apply_module]
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  have hlevel (t : ℝ) : Eta.lin a b (AffineMap.lineMap x y t) = d := by
    simp only [Eta.lin] at hx hy ⊢
    rw [hcoord,hcoord]
    calc
      _ = (1-t)*(a*x 0+b*x 1)+t*(a*y 0+b*y 1) := by ring
      _ = d := by rw [hx,hy]; ring
  by_cases h0 : x 0 = y 0
  · have h1 : x 1 ≠ y 1 := by
      intro he
      apply hxy
      ext i
      fin_cases i <;> assumption
    have ha : a ≠ 0 := by
      intro he
      have hb := hne.resolve_left (fun h => h he)
      simp only [Eta.lin,he,zero_mul,zero_add] at hx hy
      exact h1 (mul_left_cancel₀ hb (hx.trans hy.symm))
    let t := (z 1-x 1)/(y 1-x 1)
    have ht : (AffineMap.lineMap x y t) 1 = z 1 := by
      rw [hcoord]
      dsimp [t]
      field_simp [sub_ne_zero.mpr (Ne.symm h1)]
      ring
    have hh := hlevel t
    simp only [Eta.lin] at hh hz
    rw [ht] at hh
    have ht0 : (AffineMap.lineMap x y t) 0 = z 0 :=
      mul_left_cancel₀ ha (by linarith only [hh,hz])
    refine ⟨t,?_⟩
    ext i
    fin_cases i <;> assumption
  · have hb : b ≠ 0 := by
      intro he
      have ha := hne.resolve_right (fun h => h he)
      simp only [Eta.lin,he,zero_mul,add_zero] at hx hy
      exact h0 (mul_left_cancel₀ ha (hx.trans hy.symm))
    let t := (z 0-x 0)/(y 0-x 0)
    have ht : (AffineMap.lineMap x y t) 0 = z 0 := by
      rw [hcoord]
      dsimp [t]
      field_simp [sub_ne_zero.mpr (Ne.symm h0)]
      ring
    have hh := hlevel t
    simp only [Eta.lin] at hh hz
    rw [ht] at hh
    have ht1 : (AffineMap.lineMap x y t) 1 = z 1 :=
      mul_left_cancel₀ hb (by linarith only [hh,hz])
    refine ⟨t,?_⟩
    ext i
    fin_cases i <;> assumption

theorem lin_lineMap (a b : ℝ) (x y : Plane) (t : ℝ) :
    Eta.lin a b (AffineMap.lineMap x y t) =
      (1-t)*Eta.lin a b x+t*Eta.lin a b y := by
  rw [AffineMap.lineMap_apply_module]
  simp only [Eta.lin,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

/-- Each supporting line active at an outer boundary point contains a
true marked polygon corner. This is the only polygon-specific input
to the following exterior reachability argument. -/
theorem outer_supporting_corner (c : Placement) {x : Plane}
    (hx : x ∈ frontier (outerRegion c)) :
    ∃ a b d : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ outerRegion c ⊆ Eta.lo a b d ∧
      Eta.lin a b x = d ∧ ∃ z : Plane, z ∈ outerRegion c ∧ OuterCorner c z ∧
        Eta.lin a b z = d := by
  cases c with
  | source =>
    let a : Fin 3 → ℝ := ![0,-Real.sqrt 3,Real.sqrt 3]
    let b : Fin 3 → ℝ := ![-1,1,1]
    let d : Fin 3 → ℝ := ![0,0,2*Real.sqrt 3]
    have hK : triangle = ⋂ j, Eta.lo (a j) (b j) (d j) := by
      ext z
      rw [mem_iInter]
      change (0 ≤ z 1 ∧ z 1 ≤ Real.sqrt 3*z 0 ∧
        z 1 ≤ Real.sqrt 3*(2-z 0)) ↔ ∀ j, Eta.lin (a j) (b j) z ≤ d j
      constructor
      · intro hz j
        fin_cases j <;> simp [a,b,d,Eta.lin] <;> linarith [hz.1,hz.2.1,hz.2.2]
      · intro hz
        have h0 := hz 0
        have h1 := hz 1
        have h2 := hz 2
        simp [a,b,d,Eta.lin] at h0 h1 h2
        exact ⟨by linarith,by linarith,by linarith⟩
    obtain ⟨j,hj⟩ := Alpha.frontier_active_halfspace a b d hK hx
    refine ⟨a j,b j,d j,?_,?_,hj,?_⟩
    · right
      fin_cases j <;> norm_num [b]
    · change triangle ⊆ _
      rw [hK]
      intro z hz
      exact mem_iInter.mp hz j
    · fin_cases j
      · refine ⟨Alpha.triangleCorner 0,Alpha.triangleCorner_mem _,?_,?_⟩
        · norm_num [OuterCorner,Alpha.triangleCorner]
        · norm_num [a,b,d,Eta.lin,Alpha.triangleCorner]
      · refine ⟨Alpha.triangleCorner 0,Alpha.triangleCorner_mem _,?_,?_⟩
        · norm_num [OuterCorner,Alpha.triangleCorner]
        · norm_num [a,b,d,Eta.lin,Alpha.triangleCorner]
      · refine ⟨Alpha.triangleCorner 1,Alpha.triangleCorner_mem _,?_,?_⟩
        · norm_num [OuterCorner,Alpha.triangleCorner]
        · change Real.sqrt 3 * 2 + 1 * 0 = 2 * Real.sqrt 3
          ring
  | target =>
    let s := equalAreaSide
    let a : Fin 4 → ℝ := ![-1,1,0,0]
    let b : Fin 4 → ℝ := ![0,0,-1,1]
    let d : Fin 4 → ℝ := ![0,s,0,s]
    have hK : square s = ⋂ j, Eta.lo (a j) (b j) (d j) := by
      ext z
      rw [mem_iInter]
      change (0 ≤ z 0 ∧ z 0 ≤ s ∧ 0 ≤ z 1 ∧ z 1 ≤ s) ↔
        ∀ j, Eta.lin (a j) (b j) z ≤ d j
      constructor
      · intro hz j
        fin_cases j <;> simp [a,b,d,Eta.lin] <;>
          linarith [hz.1,hz.2.1,hz.2.2.1,hz.2.2.2]
      · intro hz
        have h0 := hz 0
        have h1 := hz 1
        have h2 := hz 2
        have h3 := hz 3
        simp [a,b,d,Eta.lin] at h0 h1 h2 h3
        exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    obtain ⟨j,hj⟩ := Alpha.frontier_active_halfspace a b d hK hx
    have hs : 0 < s := Eta.s_pos
    have hm (u v : ℝ) (hu : 0 ≤ u ∧ u ≤ s) (hv : 0 ≤ v ∧ v ≤ s) :
        Eta.point u v ∈ square s := by
      simpa only [square,mem_setOf_eq,Eta.point_zero,Eta.point_one] using
        And.intro hu.1 (And.intro hu.2 hv)
    have h0 : 0 ≤ (0 : ℝ) ∧ 0 ≤ s := ⟨le_rfl,hs.le⟩
    have h1 : 0 ≤ s ∧ s ≤ s := ⟨hs.le,le_rfl⟩
    refine ⟨a j,b j,d j,?_,?_,hj,?_⟩
    · fin_cases j <;> norm_num [a,b]
    · change square s ⊆ _
      rw [hK]
      intro z hz
      exact mem_iInter.mp hz j
    · fin_cases j
      · exact ⟨Eta.point 0 0,hm _ _ h0 h0,
          by simp [OuterCorner,Eta.point_zero,Eta.point_one],
          by simp [a,b,d,Eta.lin]⟩
      · exact ⟨Eta.point s 0,hm _ _ h1 h0,
          by simp [OuterCorner,s,Eta.point_zero,Eta.point_one],
          by simp [a,b,d,Eta.lin]⟩
      · exact ⟨Eta.point 0 0,hm _ _ h0 h0,
          by simp [OuterCorner,Eta.point_zero,Eta.point_one],
          by simp [a,b,d,Eta.lin]⟩
      · exact ⟨Eta.point 0 s,hm _ _ h0 h1,
          by simp [OuterCorner,s,Eta.point_zero,Eta.point_one],
          by simp [a,b,d,Eta.lin]⟩

/-- Isometries preserve affine line parameters, not just segment sets. -/
theorem isometry_lineMap_actual (f : Plane ≃ᵢ Plane) (x y : Plane) (t : ℝ) :
    f (AffineMap.lineMap x y t) = AffineMap.lineMap (f x) (f y) t := by
  let A := f.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  exact A.apply_lineMap x y t

/-- Any maximal carrier containing an actual nondegenerate exterior
interval is marked. Continue the supporting line to a polygon corner:
if the carrier has no mark, the sole-owner local chart forces it to
absorb that entire interval, including the corner. -/
theorem exterior_maximal_marked {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) (c : Placement) (a e : IntrinsicArc D)
    (ha : MaximalStraight a) (he : e.arc.IsStraight) (ho : e.owner = a.owner)
    (hsub : e.arc.carrier ⊆ a.arc.carrier)
    (hext : arcPhysical c e ⊆ frontier (outerRegion c)) : MarkedArc I a := by
  classical
  by_contra hn
  let f := placementMotion D c a.owner
  let x := e.arc.start
  let y := e.arc.finish
  have hxy : x ≠ y := Alpha.arc_start_ne_finish e.arc
  have hsegA : segment ℝ x y ⊆ a.arc.carrier := by
    change segment ℝ e.arc.start e.arc.finish ⊆ _
    rw [← he]
    exact hsub
  have hext' : segment ℝ (f x) (f y) ⊆ frontier (outerRegion c) := by
    rw [← isometry_segment]
    change f '' segment ℝ e.arc.start e.arc.finish ⊆ _
    rw [← he]
    change placementMotion D c a.owner '' e.arc.carrier ⊆ _
    rw [← ho, ← arcPhysical_image]
    exact hext
  let m := AffineMap.lineMap (f x) (f y) (1/2 : ℝ)
  have hm : m ∈ frontier (outerRegion c) := hext' (lineMap_mem_segment ℝ _ _ (by norm_num))
  obtain ⟨A,B,d,hAB,hhalf,hlevel,z,hz,hcorner,hzlevel⟩ := outer_supporting_corner c hm
  have hxK : f x ∈ outerRegion c := (Alpha.outerClosed D c).closure_eq.le
    (frontier_subset_closure (hext' (left_mem_segment ℝ _ _)))
  have hyK : f y ∈ outerRegion c := (Alpha.outerClosed D c).closure_eq.le
    (frontier_subset_closure (hext' (right_mem_segment ℝ _ _)))
  have hxle : Eta.lin A B (f x) ≤ d := hhalf hxK
  have hyle : Eta.lin A B (f y) ≤ d := hhalf hyK
  change Eta.lin A B (AffineMap.lineMap (f x) (f y) (1/2 : ℝ)) = d at hlevel
  rw [lin_lineMap] at hlevel
  have hxlevel : Eta.lin A B (f x) = d := by linarith only [hxle,hyle,hlevel]
  have hylevel : Eta.lin A B (f y) = d := by linarith only [hxle,hyle,hlevel]
  obtain ⟨t,ht⟩ := lineMap_of_common_linear_level A B d (f x) (f y) z
    hAB (f.injective.ne hxy) hxlevel hylevel hzlevel
  let L : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap x y
  have hfz : f (L t) = z := (isometry_lineMap_actual f x y t).trans ht
  have hB : f '' (L '' segment ℝ (0 : ℝ) t) ⊆ frontier (outerRegion c) := by
    have hEq : L '' segment ℝ (0 : ℝ) t = segment ℝ x (L t) := by
      rw [image_segment]
      simp [L]
    rw [hEq,isometry_segment,hfz]
    have hconv : Convex ℝ (outerRegion c) := by
      cases c
      · exact Eta.audited_triangle_convex
      · exact Eta.audited_square_convex _
    exact Alpha.supporting_face_segment hconv hhalf hAB hxK hz hxlevel hzlevel
  have hfill : L '' segment ℝ (0 : ℝ) t ⊆ a.arc.carrier := by
    apply maximalStraight_absorb_line a ha x y hxy hsegA 0 t (left_mem_segment ℝ _ _)
    intro w hw
    let p : IntrinsicPoint D := ⟨a.owner,w,a.boundary hw.1⟩
    have hwp : physical c p ∈ frontier (outerRegion c) := by
      rw [physical_eq_motion]
      exact hB ⟨w,hw.2,rfl⟩
    have hmark : ¬ ActualMark D c (physical c p) :=
      fun h => hn ⟨c,w,(J.markExact c p).mpr h,hw.1⟩
    obtain ⟨ρ,hρ,_,hnear⟩ := Alpha.exterior_sole_owner_near hwp (J.actualBoundary c p)
      (fun h => hmark (Or.inr (Or.inl h)))
    refine ⟨f ⁻¹' Metric.ball (physical c p) ρ,
      Metric.isOpen_ball.preimage f.continuous,?_,?_⟩
    · change f w ∈ Metric.ball (physical c p) ρ
      rw [physical_eq_motion]
      exact Metric.mem_ball_self hρ
    · rintro v ⟨hv,hvU⟩
      apply (placed_frontier_iff D c a.owner v).mp
      exact hnear ⟨hB ⟨v,hv,rfl⟩,hvU⟩
  have htA : L t ∈ a.arc.carrier := hfill ⟨t,right_mem_segment ℝ _ _,rfl⟩
  let p : IntrinsicPoint D := ⟨a.owner,L t,a.boundary htA⟩
  have hphys : physical c p = z := by rw [physical_eq_motion]; exact hfz
  exact hn ⟨c,L t,(J.markExact c p).mpr (Or.inl (hphys.symm ▸ hcorner)),htA⟩

theorem exterior_straight_reachable {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) (c : Placement) (p : IntrinsicPoint D)
    (hp : ExteriorStraight c p) :
    ∃ a : IntrinsicArc D, StraightReach I a ∧ a.owner = p.owner ∧ p.point ∈ a.arc.carrier := by
  obtain ⟨e,heo,he,hpE,hext⟩ := hp
  obtain ⟨a,ha,hao,hsub⟩ := maximalStraight_extension e he
  have hm := exterior_maximal_marked J c a e ha he hao.symm hsub hext
  exact ⟨a,⟨ha,a,ha,hm,Relation.ReflTransGen.refl⟩,hao.trans heo,hsub hpE⟩

/-- The actual certified skeleton: all selected maximal keys are finite,
seeds and residual are exactly the actual marked reachability sets.
No residual-finiteness or recurrence premise is used. -/
theorem certifiedSkeleton : CertifiedSkeletonConstruction := by
  intro D I J
  exact skeleton_of_finite_keys_outer J (finite_straightKeys_actual J)
    (exterior_straight_reachable J)


/-- An entire compact, globally unmarked ordinary carrier admits one
uniform metric neighborhood for its prescribed matching placement. -/
theorem compact_ordinary_neighborhood {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) (c : Placement) (i j : Fin 3) {K : Set Plane}
    (hK : IsCompact K) (hb : K ⊆ frontier (D.pieces i))
    (hm : ∀ x ∈ K, ∀ d : Placement, x ∉ I.marks d i)
    (hord : ∀ (x : Plane) (hx : x ∈ K), ∃ q : IntrinsicPoint D,
        q.owner = j ∧ Ordinary I c ⟨i,x,hb hx⟩ q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : IntrinsicPoint D, p.owner = i →
      p.point ∈ Metric.thickening δ K →
      ¬ Marked I p ∧ ∃ q : IntrinsicPoint D, q.owner = j ∧
        q.point = ordinaryTransport D c i j p.point ∧ Ordinary I c p q := by
  classical
  have hloc (x : K) : ∃ U : Set Plane, IsOpen U ∧ x.val ∈ U ∧
      ∀ p : IntrinsicPoint D, p.owner = i → p.point ∈ U →
        ¬ Marked I p ∧ ∃ q : IntrinsicPoint D, q.owner = j ∧
          q.point = ordinaryTransport D c i j p.point ∧ Ordinary I c p q := by
    obtain ⟨q,hqo,hOrd⟩ := hord x.val x.property
    obtain ⟨V,hV,hxV,hchart⟩ := ordinary_chart_at J hOrd
    let U := V ∩ (↑(I.marks .source i) : Set Plane)ᶜ ∩
      (↑(I.marks .target i) : Set Plane)ᶜ
    have hU : IsOpen U :=
      (hV.inter (I.marks .source i).finite_toSet.isClosed.isOpen_compl).inter
        (I.marks .target i).finite_toSet.isClosed.isOpen_compl
    refine ⟨U,hU,⟨⟨hxV,hm x.val x.property .source⟩,hm x.val x.property .target⟩,?_⟩
    intro p hp hpU
    refine ⟨?_,?_⟩
    · rintro ⟨d,hd⟩
      rw [hp] at hd
      cases d
      · exact hpU.1.2 hd
      · exact hpU.2 hd
    · obtain ⟨s,hso,hsp,hOrd'⟩ := hchart p hp hpU.1.1
      change s.point = ordinaryTransport D c i q.owner p.point at hsp
      rw [hqo] at hsp
      exact ⟨s,hso.trans hqo,hsp,hOrd'⟩
  choose U hU hxU hchart using hloc
  let V := ⋃ x : K, U x
  have hV : IsOpen V := isOpen_iUnion hU
  have hsub : K ⊆ V := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩
  obtain ⟨δ,hδ,hthick⟩ := hK.exists_thickening_subset_open hV hsub
  refine ⟨δ,hδ,?_⟩
  intro p hp hpK
  obtain ⟨x,hx⟩ := mem_iUnion.mp (hthick hpK)
  exact hchart x p hp hx

/-- Finite invariant compact whole-match families are separated from the
residual closure. The same positive metric thickening works for every
carrier in both placements. No finite-order isometry premise is needed. -/
theorem finite_whole_family_misses_residualClosure
    {D : Three} {I : Incidence D} {F : Skeleton I}
    (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    {σ : Type*} [Finite σ] (owner : σ → Fin 3) (C : σ → Set Plane)
    (hcompact : ∀ s, IsCompact (C s))
    (hb : ∀ s, C s ⊆ frontier (D.pieces (owner s)))
    (hm : ∀ s x, x ∈ C s → ∀ c : Placement, x ∉ I.marks c (owner s))
    (hmatch : ∀ s c, ∃ t,
      owner s ≠ owner t ∧ ordinaryTransport D c (owner s) (owner t) '' C s = C t)
    (s₀ : σ) : Disjoint (C s₀) (residualClosure F (owner s₀)) := by
  classical
  letI : Fintype σ := Fintype.ofFinite σ
  letI : Nonempty σ := ⟨s₀⟩
  choose target hne hwhole using hmatch
  have hlocal (s : σ) (c : Placement) : ∃ δ : ℝ, 0 < δ ∧
      ∀ p : IntrinsicPoint D, p.owner = owner s →
        p.point ∈ Metric.thickening δ (C s) →
        ¬ Marked I p ∧ ∃ q : IntrinsicPoint D, q.owner = owner (target s c) ∧
          q.point = ordinaryTransport D c (owner s) (owner (target s c)) p.point ∧
          Ordinary I c p q := by
    apply compact_ordinary_neighborhood J c (owner s) (owner (target s c))
      (hcompact s) (hb s) (hm s)
    intro x hx
    let f := ordinaryTransport D c (owner s) (owner (target s c))
    have hfx : f x ∈ C (target s c) := by
      rw [← hwhole s c]
      exact ⟨x,hx,rfl⟩
    let q : IntrinsicPoint D := ⟨owner (target s c),f x,hb _ hfx⟩
    refine ⟨q,rfl,hne s c,?_,hm s x hx c,hm (target s c) (f x) hfx c⟩
    rw [physical_eq_motion,physical_eq_motion]
    exact (ordinaryTransport_actual D c (owner s) (owner (target s c)) x).symm
  choose R hR hN using hlocal
  obtain ⟨δ,hδ,hmin⟩ := Alpha.finite_common_radius
    (fun s => min (R s .source) (R s .target))
    (fun s => lt_min (hR s .source) (hR s .target))
  have hle (s : σ) (c : Placement) : δ ≤ R s c := by
    cases c
    · exact (hmin s).trans (min_le_left _ _)
    · exact (hmin s).trans (min_le_right _ _)
  let U : Set (IntrinsicPoint D) := {p | ∃ s, p.owner = owner s ∧
    p.point ∈ Metric.thickening δ (C s)}
  have hunmarked : ∀ p ∈ U, ¬ Marked I p := by
    rintro p ⟨s,ho,hp⟩
    exact (hN s .source p ho (Metric.thickening_mono (hle s .source) _ hp)).1
  have hpaired : ∀ p ∈ U, ∀ c : Placement, ∃ q ∈ U, Ordinary I c p q := by
    rintro p ⟨s,ho,hp⟩ c
    obtain ⟨_,q,hqo,hqp,hOrd⟩ :=
      hN s c p ho (Metric.thickening_mono (hle s c) _ hp)
    obtain ⟨z,hz,hd⟩ := Metric.mem_thickening_iff.mp hp
    let f := ordinaryTransport D c (owner s) (owner (target s c))
    have hfz : f z ∈ C (target s c) := by
      rw [← hwhole s c]
      exact ⟨z,hz,rfl⟩
    refine ⟨q,⟨target s c,hqo,Metric.mem_thickening_iff.mpr ⟨f z,hfz,?_⟩⟩,hOrd⟩
    rw [hqp]
    change dist (f p.point) (f z) < δ
    rwa [f.isometry.dist_eq]
  apply Set.disjoint_left.mpr
  intro x hx hk
  unfold residualClosure at hk
  obtain ⟨y,⟨p,hp,ho,he⟩,hd⟩ := Metric.mem_closure_iff.mp hk δ hδ
  have hpU : p ∈ U := ⟨s₀,ho,Metric.mem_thickening_iff.mpr ⟨x,hx,by
    rw [he, dist_comm]
    exact hd⟩⟩
  exact residual_misses_ordinary_pocket J S U hunmarked hpaired hpU hp

/-- Every unmarked occurrence of the residual closure has an ordinary
partner: a sole-owner exterior neighborhood would consist of straight
germs and hence miss that closure. -/
theorem residualClosure_unmarked_not_exterior {D : Three} {I : Incidence D}
    {F : Skeleton I} (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    (c : Placement) (p : IntrinsicPoint D)
    (hk : p.point ∈ residualClosure F p.owner)
    (hm : p.point ∉ I.marks c p.owner) :
    physical c p ∉ frontier (outerRegion c) := by
  intro hext
  obtain ⟨ρ,hρ,hnear,_⟩ := Alpha.exterior_sole_owner_near hext (J.actualBoundary c p)
    (fun h => hm ((J.markExact c p).mpr (Or.inr (Or.inl h))))
  let f := placementMotion D c p.owner
  let U := f ⁻¹' Metric.ball (physical c p) ρ ∩
    (↑(I.marks c p.owner) : Set Plane)ᶜ
  have hU : IsOpen U := (Metric.isOpen_ball.preimage f.continuous).inter
    (I.marks c p.owner).finite_toSet.isClosed.isOpen_compl
  have hpU : p.point ∈ U := ⟨by
    change f p.point ∈ Metric.ball (physical c p) ρ
    rw [physical_eq_motion]
    exact Metric.mem_ball_self hρ,hm⟩
  apply residualClosure_misses_straight_neighborhood S p.owner hU hpU ?_ hk
  intro q hqo hqU
  have hqball : physical c q ∈ Metric.ball (physical c p) ρ := by
    have hmotion : physical c q = f q.point :=
      (physical_eq_motion c q).trans (by rw [hqo])
    rw [hmotion]
    exact hqU.1
  have hfront : physical c q ∈ frontier (D.placed c p.owner) := by
    rw [← hqo]
    exact (mem_actualOwners D c (physical c q) q.owner).mp (J.actualBoundary c q)
  have hqouter := Alpha.placedSubset D c p.owner
    (placed_frontier_subset D c p.owner hfront)
  have hnotint : physical c q ∉ interior (outerRegion c) := by
    intro hi
    have hsub : interior (outerRegion c) ∩ Metric.ball (physical c p) ρ ⊆
        D.placed c p.owner := fun z hz => hnear ⟨interior_subset hz.1,hz.2⟩
    exact hfront.2 (interior_maximal hsub (isOpen_interior.inter Metric.isOpen_ball)
      ⟨hi,hqball⟩)
  have hmark : q.point ∉ I.marks c q.owner := by rw [hqo]; exact hqU.2
  exact outerCovered_requiresStraightGerm S c q
    (Alpha.unmarkedExteriorStraight J c q hmark ⟨subset_closure hqouter,hnotint⟩)

theorem ordinary_exists_of_not_exterior {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) (c : Placement) (p : IntrinsicPoint D)
    (hm : p.point ∉ I.marks c p.owner)
    (hext : physical c p ∉ frontier (outerRegion c)) :
    ∃ q : IntrinsicPoint D, Ordinary I c p q := by
  have hp := (mem_actualOwners D c (physical c p) p.owner).mp (J.actualBoundary c p)
  have ho := Alpha.placedSubset D c p.owner (placed_frontier_subset D c p.owner hp)
  have hi : physical c p ∈ interior (outerRegion c) := by
    by_contra hn
    exact hext ⟨subset_closure ho,hn⟩
  obtain ⟨j,hjne,hj⟩ := Alpha.interior_boundary_other_owner (J.actualBoundary c p) hi
  obtain ⟨q,hqo,hqp⟩ := J.allPlacedBoundary c (physical c p) j hj
  exact ⟨q,fun h => hjne (hqo.symm.trans h.symm),hqp.symm,hm,
    fun h => hm ((marks_match J hqp.symm).mpr h)⟩

/-- Every closed gap unmarked in the chosen placement has an actual
whole-gap match. Both distinct endpoints transport into the target
residual closure, so the target remains in the nontrivial-closure class. -/
theorem residualGap_nonexceptional_match {D : Three} {I : Incidence D} {F : Skeleton I}
    (J : IncidenceGeometry I) (S : SkeletonCertificate F) (i : Fin 3)
    (hK : (residualClosure F i).Nontrivial)
    {U : Set Plane} (hU : U ∈ residualGaps F i) (c : Placement)
    (hu : ∀ x ∈ closure U, x ∉ I.marks c i) :
    ∃ j : Fin 3, ∃ V ∈ residualGaps F j, i ≠ j ∧
      (residualClosure F j).Nontrivial ∧
      ordinaryTransport D c i j '' closure U = closure V ∧
      Metric.diam (closure V) = Metric.diam (closure U) := by
  obtain ⟨a,ha,has,hat,hopen⟩ := residualGap_actual_arc F i hK hU
  have hcl : closure U = a.carrier := by rw [← hopen,closure_arcOpen]
  let A : IntrinsicArc D := ⟨i,a,ha⟩
  let p : IntrinsicPoint D := ⟨i,a.start,ha (arcEnd_mem a false)⟩
  have hpU : p.point ∈ closure U := by rw [hcl]; exact arcEnd_mem a false
  have hpmark : p.point ∉ I.marks c p.owner := hu p.point hpU
  obtain ⟨q,hOrd⟩ := ordinary_exists_of_not_exterior J c p hpmark
    (residualClosure_unmarked_not_exterior J S c p has hpmark)
  obtain ⟨V,hV,_,hwhole,hdiam⟩ := residualGap_whole_match J S i hK hU c hu rfl hpU hOrd
  let f := ordinaryTransport D c i q.owner
  have hm := ordinary_whole_arc J A c (fun x hx => hu x (hcl.symm ▸ hx))
    (p := p) (q := q) rfl (arcEnd_mem a false) hOrd
  have hcarry (x : Plane) (hx : x ∈ a.carrier) (hk : x ∈ residualClosure F i) :
      f x ∈ residualClosure F q.owner := by
    obtain ⟨z,hzo,hzp,hOrd'⟩ := hm x hx
    change z.point = f x at hzp
    rw [← hzp,← hzo]
    exact residualClosure_forward J S hOrd' hk
  refine ⟨q.owner,V,hV,hOrd.1,?_,hwhole,hdiam⟩
  exact ⟨f a.start,hcarry _ (arcEnd_mem a false) has,
    f a.finish,hcarry _ (arcEnd_mem a true) hat,f.injective.ne (Alpha.arc_start_ne_finish a)⟩

/-- Owner-tagged actual gaps with nontrivial closure and a fixed diameter. -/
def gapDiameterFibre {D : Three} {I : Incidence D} (F : Skeleton I) (r : ℝ) :
    Set (Fin 3 × Set Plane) :=
  {k | k.2 ∈ residualGaps F k.1 ∧ (residualClosure F k.1).Nontrivial ∧
    Metric.diam (closure k.2) = r}

theorem gapDiameterFibre_finite {D : Three} {I : Incidence D} (F : Skeleton I)
    (r : ℝ) (hr : 0 < r) : (gapDiameterFibre F r).Finite := by
  classical
  let W (i : Fin 3) := {U : Set Plane | U ∈ residualGaps F i ∧
    (residualClosure F i).Nontrivial ∧ Metric.diam (closure U) = r}
  have hW (i : Fin 3) : (W i).Finite := by
    by_cases hi : (residualClosure F i).Nontrivial
    · exact (residualGap_large_finite F i hi r hr).subset
        (fun U h => ⟨h.1,h.2.2.ge⟩)
    · exact Set.finite_empty.subset (fun U h => (hi h.2.1).elim)
  letI (i : Fin 3) : Fintype (W i) := (hW i).fintype
  let f : gapDiameterFibre F r → Σ i : Fin 3, W i :=
    fun k => ⟨k.val.1,⟨k.val.2,k.property⟩⟩
  exact Finite.of_injective f (fun k l h =>
    Subtype.ext (congrArg (fun z : Σ i : Fin 3, W i => (z.1,z.2.val)) h))

def exceptionalGapDiameters {D : Three} {I : Incidence D} (F : Skeleton I) : Set ℝ :=
  {r | ∃ (i : Fin 3) (U : Set Plane), U ∈ residualGaps F i ∧
    (residualClosure F i).Nontrivial ∧
    (∃ c : Placement, ∃ x ∈ I.marks c i, x ∈ closure U) ∧
    Metric.diam (closure U) = r}

theorem exceptionalGapDiameters_finite {D : Three} {I : Incidence D} (F : Skeleton I) :
    (exceptionalGapDiameters F).Finite := by
  classical
  let E (i : Fin 3) := {U : Set Plane | U ∈ residualGaps F i ∧
    (residualClosure F i).Nontrivial ∧ ∃ c : Placement, ∃ x ∈ I.marks c i, x ∈ closure U}
  have hE (i : Fin 3) : (E i).Finite := by
    by_cases hi : (residualClosure F i).Nontrivial
    · exact (residualGap_exceptional_finite F i hi).subset (fun U h => ⟨h.1,h.2.2⟩)
    · exact Set.finite_empty.subset (fun U h => (hi h.2.1).elim)
  have hfin := (Set.finite_univ (α := Fin 3)).biUnion
    (fun i _ => (hE i).image (fun U : Set Plane => Metric.diam (closure U)))
  apply hfin.subset
  rintro r ⟨i,U,hU,hi,hmark,hr⟩
  exact mem_iUnion₂.mpr ⟨i,mem_univ _,U,⟨hU,hi,hmark⟩,hr⟩

/-- No phase or finite-order return is needed: a diameter not represented
by an exceptional gap would itself give a finite invariant pocket. -/
theorem gap_diameter_exceptional {D : Three} {I : Incidence D} {F : Skeleton I}
    (J : IncidenceGeometry I) (S : SkeletonCertificate F) (i : Fin 3)
    (hi : (residualClosure F i).Nontrivial) {U : Set Plane}
    (hU : U ∈ residualGaps F i) :
    Metric.diam (closure U) ∈ exceptionalGapDiameters F := by
  classical
  by_contra hn
  let r := Metric.diam (closure U)
  let σ := gapDiameterFibre F r
  letI : Finite σ := gapDiameterFibre_finite F r (residualGap_diam_pos F i hi hU)
  let owner (s : σ) := s.val.1
  let C (s : σ) := closure s.val.2
  have hc (s : σ) : IsCompact (C s) := by
    obtain ⟨a,_,_,_,he⟩ := residualGap_actual_arc F s.val.1 s.property.2.1 s.property.1
    change IsCompact (closure s.val.2)
    rw [← he,closure_arcOpen]
    exact (Alpha.arc_upstream a).isArc.isCompact
  have hb (s : σ) : C s ⊆ frontier (D.pieces (owner s)) := by
    obtain ⟨a,ha,_,_,he⟩ := residualGap_actual_arc F s.val.1 s.property.2.1 s.property.1
    change closure s.val.2 ⊆ _
    rw [← he,closure_arcOpen]
    exact ha
  have hm (s : σ) (x : Plane) (hx : x ∈ C s) (c : Placement) :
      x ∉ I.marks c (owner s) := by
    intro h
    exact hn ⟨s.val.1,s.val.2,s.property.1,s.property.2.1,
      ⟨c,x,h,hx⟩,s.property.2.2⟩
  have hmatch (s : σ) (c : Placement) : ∃ t : σ, owner s ≠ owner t ∧
      ordinaryTransport D c (owner s) (owner t) '' C s = C t := by
    obtain ⟨j,V,hV,hne,hK,hwhole,hd⟩ := residualGap_nonexceptional_match J S s.val.1
      s.property.2.1 s.property.1 c (fun x hx => hm s x hx c)
    let t : σ := ⟨(j,V),hV,hK,hd.trans s.property.2.2⟩
    exact ⟨t,hne,hwhole⟩
  let s₀ : σ := ⟨(i,U),hU,hi,rfl⟩
  have hd := finite_whole_family_misses_residualClosure J S owner C hc hb hm hmatch s₀
  obtain ⟨a,_,has,_,he⟩ := residualGap_actual_arc F i hi hU
  have hx : a.start ∈ C s₀ := by
    change a.start ∈ closure U
    rw [← he,closure_arcOpen]
    exact arcEnd_mem a false
  exact Set.disjoint_left.mp hd hx has

/-- A Jordan circle punctured at a single point remains preconnected. -/
theorem jordan_puncture_preconnected {C : Set Plane} (hC : IsJordanCurve C)
    {p : Plane} (hp : p ∈ C) : IsPreconnected (C \ {p}) := by
  have hnot : ¬ C ⊆ ({p} : Set Plane) :=
    fun h => Alpha.curve_infinite hC ((Set.finite_singleton p).subset h)
  obtain ⟨q,hq,hqn⟩ := Set.not_subset.mp hnot
  have hpq : p ≠ q := fun h => hqn (Set.mem_singleton_iff.mpr h.symm)
  obtain ⟨A,B,hA,hB,hcov,_⟩ := (Alpha.jordanCurve_iff_upstream.mp hC).two_arcs hp hq hpq
  have hpart (X : Set Plane) (hX : Schoenflies.IsArcBetween X p q) :
      IsPreconnected (X \ {p}) := by
    apply hX.isPreconnected_diff.subset_closure
    · intro x hx
      exact ⟨hx.1,fun h => hx.2 (Or.inl (Set.mem_singleton_iff.mp h))⟩
    · intro x hx
      by_cases h : x = q
      · exact h.symm ▸ hX.right_mem_closure_diff
      · apply subset_closure
        exact ⟨hx.1,by
          intro hn
          rcases hn with he | he
          · exact hx.2 (Set.mem_singleton_iff.mpr he)
          · exact h (Set.mem_singleton_iff.mp he)⟩
  have he : (A \ {p}) ∪ (B \ {p}) = C \ {p} := by
    rw [← hcov]
    ext x
    simp only [mem_union,mem_sdiff]
    tauto
  rw [← he]
  exact IsPreconnected.union q ⟨hA.right_mem,hqn⟩ ⟨hB.right_mem,hqn⟩
    (hpart A hA) (hpart B hB)

theorem residualGaps_of_singleton {D : Three} {I : Incidence D} (F : Skeleton I)
    (i : Fin 3) {p : Plane} (hK : residualClosure F i = {p}) :
    (residualGaps F i).Finite := by
  have hp : p ∈ frontier (D.pieces i) := residualClosure_subset_frontier F i
    (hK.symm ▸ Set.mem_singleton p)
  have hpre := jordan_puncture_preconnected (Alpha.jordanPieceTopology _ (D.jordan i)).2.2.2.2 hp
  apply (Set.finite_singleton (frontier (D.pieces i) \ {p})).subset
  rintro U ⟨x,hx,rfl⟩
  rw [hK] at hx ⊢
  exact Set.mem_singleton_iff.mpr (hpre.connectedComponentIn hx)

/-- The full closure-gap provider. Exceptional diameters and finite
positive-diameter packing replace a return-word analysis. -/
theorem finiteClosureGaps {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) {F : Skeleton I}
    (S : SkeletonCertificate F) : FiniteClosureGaps F := by
  classical
  intro i hK
  by_cases hi : (residualClosure F i).Nontrivial
  · let W (r : ℝ) := {U : Set Plane | U ∈ residualGaps F i ∧ Metric.diam (closure U) = r}
    have hW (r : ℝ) (hr : r ∈ exceptionalGapDiameters F) : (W r).Finite := by
      obtain ⟨j,V,hV,hj,_,he⟩ := hr
      have hpos : 0 < r := he ▸ residualGap_diam_pos F j hj hV
      exact (residualGap_large_finite F i hi r hpos).subset (fun U h => ⟨h.1,h.2.ge⟩)
    apply ((exceptionalGapDiameters_finite F).biUnion hW).subset
    intro U hU
    exact mem_iUnion₂.mpr ⟨Metric.diam (closure U),gap_diameter_exceptional J S i hi hU,hU,rfl⟩
  · obtain ⟨p,hp⟩ := hK
    have he : residualClosure F i = {p} := by
      ext x
      constructor
      · intro hx
        apply Set.mem_singleton_iff.mpr
        by_contra hn
        exact hi ⟨x,hx,p,hp,hn⟩
      · intro hx
        exact (Set.mem_singleton_iff.mp hx).symm ▸ hp
    exact residualGaps_of_singleton F i he

end

end CurvedDudeney.Beta
