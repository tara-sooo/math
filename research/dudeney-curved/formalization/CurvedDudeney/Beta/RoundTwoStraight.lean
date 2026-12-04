import CurvedDudeney.Beta.RoundTwoOrder

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Beta
open Set

/-- Canonical segment parametrization; it remains an Arc of the actual
boundary when its carrier is included there. -/
def segmentArc (x y : Plane) (h : x ≠ y) : Arc where
  point := fun t => AffineMap.lineMap x y (t : ℝ)
  continuous := AffineMap.lineMap_continuous.comp continuous_subtype_val
  injective := fun _ _ he => Subtype.ext (AffineMap.lineMap_injective ℝ h he)

theorem segmentArc_start (x y : Plane) (h : x ≠ y) :
    (segmentArc x y h).start = x := by
  simp [segmentArc,Arc.start]

theorem segmentArc_finish (x y : Plane) (h : x ≠ y) :
    (segmentArc x y h).finish = y := by
  simp [segmentArc,Arc.finish]

theorem segmentArc_carrier (x y : Plane) (h : x ≠ y) :
    (segmentArc x y h).carrier = segment ℝ x y := by
  rw [segment_eq_image_lineMap]
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t.val,t.property,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨⟨t,ht⟩,rfl⟩

theorem segmentArc_straight (x y : Plane) (h : x ≠ y) :
    (segmentArc x y h).IsStraight := by
  unfold Arc.IsStraight
  rw [segmentArc_start,segmentArc_finish,segmentArc_carrier]

theorem straightGerm_iff_segment {D : Three} (p : IntrinsicPoint D) :
    StraightGerm p ↔ ∃ y : Plane, p.point ≠ y ∧
      segment ℝ p.point y ⊆ frontier (D.pieces p.owner) := by
  constructor
  · rintro ⟨a,ho,hs,he | he⟩
    · refine ⟨a.arc.finish,?_,?_⟩
      · rw [he]
        exact Alpha.arc_start_ne_finish a.arc
      · rw [he,← hs,← ho]
        exact a.boundary
    · refine ⟨a.arc.start,?_,?_⟩
      · rw [he]
        exact (Alpha.arc_start_ne_finish a.arc).symm
      · rw [he,segment_symm,← hs,← ho]
        exact a.boundary
  · rintro ⟨y,hy,hsub⟩
    let a := segmentArc p.point y hy
    refine ⟨⟨p.owner,a,?_⟩,rfl,segmentArc_straight p.point y hy,Or.inl ?_⟩
    · rw [segmentArc_carrier]
      exact hsub
    · exact (segmentArc_start p.point y hy).symm

/-- Preimage of a compact planar set along a nonconstant affine line is
compact. A single nonzero coordinate supplies the inverse bound. -/
theorem line_preimage_compact (K : Set Plane) (hK : IsCompact K)
    (x y : Plane) (hxy : x ≠ y) :
    IsCompact ((AffineMap.lineMap x y : ℝ → Plane) ⁻¹' K) := by
  obtain ⟨j,hj⟩ : ∃ j : Fin 2, x j ≠ y j := by
    by_contra! h
    exact hxy (by ext j; exact h j)
  let inv : Plane → ℝ := fun z => (z j - x j) / (y j - x j)
  have hinv (t : ℝ) : inv (AffineMap.lineMap x y t) = t := by
    unfold inv
    rw [AffineMap.lineMap_apply_module]
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    field_simp [sub_ne_zero.mpr hj.symm]
    ring
  have hc : Continuous inv := by
    unfold inv
    fun_prop
  apply (hK.image hc).of_isClosed_subset
    (hK.isClosed.preimage AffineMap.lineMap_continuous)
  intro t ht
  exact ⟨AffineMap.lineMap x y t,ht,hinv t⟩

/-- The maximal interval on the supporting line is the connected component
of the actual closed preimage containing the starting segment. -/
theorem line_component_interval (K : Set Plane) (hK : IsCompact K)
    (x y : Plane) (hxy : x ≠ y) (hsub : segment ℝ x y ⊆ K) :
    ∃ l r : ℝ, l ≤ 0 ∧ 1 ≤ r ∧
      connectedComponentIn ((AffineMap.lineMap x y : ℝ → Plane) ⁻¹' K) 0 = Icc l r := by
  let S := (AffineMap.lineMap x y : ℝ → Plane) ⁻¹' K
  let T := connectedComponentIn S 0
  have hS := line_preimage_compact K hK x y hxy
  have h01 : Icc (0 : ℝ) 1 ⊆ S :=
    fun t ht => hsub (lineMap_mem_segment ℝ x y ht)
  have hz : (0 : ℝ) ∈ S := h01 (by norm_num)
  have hTcl : IsClosed T := by
    change IsClosed (connectedComponentIn S 0)
    rw [connectedComponentIn_eq_image hz]
    exact hS.isClosed.isClosedMap_subtype_val _ isClosed_connectedComponent
  have hT : IsCompact T := hS.of_isClosed_subset hTcl (connectedComponentIn_subset S 0)
  have h01T : Icc (0 : ℝ) 1 ⊆ T :=
    isPreconnected_Icc.subset_connectedComponentIn (by norm_num) h01
  have hzero : (0 : ℝ) ∈ T := h01T (by norm_num)
  have hone : (1 : ℝ) ∈ T := h01T (by norm_num)
  obtain ⟨l,hl⟩ := hT.exists_isLeast ⟨0,hzero⟩
  obtain ⟨r,hr⟩ := hT.exists_isGreatest ⟨0,hzero⟩
  refine ⟨l,r,hl.2 hzero,hr.2 hone,?_⟩
  exact Subset.antisymm (fun _ ht => ⟨hl.2 ht,hr.2 ht⟩)
    (isPreconnected_connectedComponentIn.Icc_subset hl.1 hr.1)

/-- Any line containing two distinct points of another line contains that
whole line. This explicit reparametrization retains the actual points. -/
theorem line_reparam (p q x y : Plane) (s t : ℝ)
    (hs : AffineMap.lineMap p q s = x) (ht : AffineMap.lineMap p q t = y)
    (hst : s ≠ t) (u : ℝ) :
    AffineMap.lineMap x y ((u-s)/(t-s)) = AffineMap.lineMap p q u := by
  rw [← hs,← ht,← (AffineMap.lineMap p q).apply_lineMap]
  congr 1
  rw [AffineMap.lineMap_apply_ring]
  field_simp [sub_ne_zero.mpr hst.symm]
  ring

/-- Maximal extension of a nondegenerate straight segment in a compact set.
The result is maximal among all straight segments, not only among the
parametrizations of the chosen supporting line. -/
theorem maximal_segment_contains_extensions (K : Set Plane) (hK : IsCompact K)
    (x y : Plane) (hxy : x ≠ y) (hsub : segment ℝ x y ⊆ K) :
    ∃ u v : Plane, u ≠ v ∧ segment ℝ x y ⊆ segment ℝ u v ∧
      segment ℝ u v ⊆ K ∧ ∀ p q : Plane,
        segment ℝ x y ⊆ segment ℝ p q → segment ℝ p q ⊆ K →
        segment ℝ p q ⊆ segment ℝ u v := by
  obtain ⟨l,r,hl,hr,hcomp⟩ := line_component_interval K hK x y hxy hsub
  let L : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap x y
  let S := (L : ℝ → Plane) ⁻¹' K
  have hlr : l < r := by linarith
  have hL : Function.Injective L := AffineMap.lineMap_injective ℝ hxy
  have hseg : L '' Icc l r = segment ℝ (L l) (L r) := by
    rw [← segment_eq_Icc hlr.le, image_segment]
  have hcontain : segment ℝ x y ⊆ segment ℝ (L l) (L r) := by
    rw [segment_eq_image_lineMap,← hseg]
    exact image_mono (Icc_subset_Icc hl hr)
  have hKseg : segment ℝ (L l) (L r) ⊆ K := by
    rw [← hseg,← hcomp]
    exact image_subset_iff.mpr (connectedComponentIn_subset S 0)
  refine ⟨L l,L r,hL.ne hlr.ne,hcontain,hKseg,?_⟩
  intro p q hpq hKpq
  have hx : x ∈ segment ℝ p q := hpq (left_mem_segment ℝ x y)
  have hy : y ∈ segment ℝ p q := hpq (right_mem_segment ℝ x y)
  rw [segment_eq_image_lineMap] at hx hy
  obtain ⟨s,_,hs⟩ := hx
  obtain ⟨t,_,ht⟩ := hy
  have hst : s ≠ t := by
    intro h
    exact hxy (hs.symm.trans (h ▸ ht))
  let a := (0-s)/(t-s)
  let b := (1-s)/(t-s)
  have ha : L a = p := (line_reparam p q x y s t hs ht hst 0).trans (by simp)
  have hb : L b = q := (line_reparam p q x y s t hs ht hst 1).trans (by simp)
  have hAB : L '' segment ℝ a b = segment ℝ p q := by
    rw [image_segment,ha,hb]
  have hSAB : segment ℝ a b ⊆ S := by
    intro z hz
    apply hKpq
    rw [← hAB]
    exact ⟨z,hz,rfl⟩
  have h0AB : (0 : ℝ) ∈ segment ℝ a b := by
    have hx' : x ∈ L '' segment ℝ a b := by
      rw [hAB]
      exact hpq (left_mem_segment ℝ x y)
    obtain ⟨z,hz,he⟩ := hx'
    have hz0 : z = 0 := hL (he.trans (by simp [L]))
    exact hz0 ▸ hz
  have hABT : segment ℝ a b ⊆ connectedComponentIn S 0 :=
    (by rw [segment_eq_uIcc]; exact isPreconnected_uIcc :
      IsPreconnected (segment ℝ a b)).subset_connectedComponentIn h0AB hSAB
  rw [← hAB,← hseg]
  apply image_mono
  rw [← hcomp]
  exact hABT


/-- The usual maximal segment formulation follows from the stronger
common-subsegment extension property. -/
theorem maximal_segment_in_compact (K : Set Plane) (hK : IsCompact K)
    (x y : Plane) (hxy : x ≠ y) (hsub : segment ℝ x y ⊆ K) :
    ∃ u v : Plane, u ≠ v ∧ segment ℝ x y ⊆ segment ℝ u v ∧
      segment ℝ u v ⊆ K ∧ ∀ p q : Plane,
        segment ℝ u v ⊆ segment ℝ p q → segment ℝ p q ⊆ K →
        segment ℝ p q = segment ℝ u v := by
  obtain ⟨u,v,huv,hinc,hbound,hmax⟩ :=
    maximal_segment_contains_extensions K hK x y hxy hsub
  exact ⟨u,v,huv,hinc,hbound,fun p q hpq hKpq =>
    Subset.antisymm (hmax p q (hinc.trans hpq) hKpq) hpq⟩

/-- An actual straight arc always extends to a maximal straight arc on
its owner's frontier. No rectifiability or Jordan parametrization is
needed for this compactness step. -/
theorem maximalStraight_extension {D : Three} (a : IntrinsicArc D)
    (hs : a.arc.IsStraight) :
    ∃ b : IntrinsicArc D, MaximalStraight b ∧ b.owner = a.owner ∧
      a.arc.carrier ⊆ b.arc.carrier := by
  have hseg : segment ℝ a.arc.start a.arc.finish ⊆ frontier (D.pieces a.owner) := by
    rw [← hs]
    exact a.boundary
  obtain ⟨u,v,huv,hsub,hbound,hmax⟩ := maximal_segment_in_compact
    (frontier (D.pieces a.owner)) (piece_frontier_compact D a.owner)
    a.arc.start a.arc.finish (Alpha.arc_start_ne_finish a.arc) hseg
  let b : IntrinsicArc D := ⟨a.owner,segmentArc u v huv,by rw [segmentArc_carrier]; exact hbound⟩
  refine ⟨b,⟨segmentArc_straight u v huv,?_⟩,rfl,?_⟩
  · intro c hc hcs hbc
    change c.owner = a.owner at hc
    change (segmentArc u v huv).carrier ⊆ c.arc.carrier at hbc
    rw [segmentArc_carrier,hcs] at hbc
    change (segmentArc u v huv).carrier = c.arc.carrier
    rw [segmentArc_carrier,hcs]
    exact (hmax _ _ hbc (by rw [← hcs,← hc]; exact c.boundary)).symm
  · change a.arc.carrier ⊆ (segmentArc u v huv).carrier
    rw [hs,segmentArc_carrier]
    exact hsub

/-- A marked straight germ is in a selected-reachable maximal carrier.
This discharges the hmark input of skeleton_of_finite_straightKeys. -/
theorem marked_straight_reachable {D : Three} {I : Incidence D}
    (p : IntrinsicPoint D) (hm : Marked I p) (hg : StraightGerm p) :
    ∃ a : IntrinsicArc D, StraightReach I a ∧ a.owner = p.owner ∧ p.point ∈ a.arc.carrier := by
  obtain ⟨a,ho,hs,he⟩ := hg
  obtain ⟨b,hb,hbo,hsub⟩ := maximalStraight_extension a hs
  have hp : p.point ∈ a.arc.carrier := by
    rcases he with he | he
    · rw [he]
      exact arcEnd_mem a.arc false
    · rw [he]
      exact arcEnd_mem a.arc true
  have hm' : MarkedArc I b := by
    obtain ⟨c,hc⟩ := hm
    exact ⟨c,p.point,by rw [hbo,ho]; exact hc,hsub hp⟩
  exact ⟨b,⟨hb,b,hb,hm',Relation.ReflTransGen.refl⟩,hbo.trans ho,hsub hp⟩


/-- Two maximal straight carriers on the same owner cannot have a
nondegenerate overlap unless they are equal. This uses the actual
compact boundary and does not require a chosen circle parametrization. -/
theorem maximalStraight_same_of_overlap {D : Three} {a b : IntrinsicArc D}
    (ha : MaximalStraight a) (hb : MaximalStraight b) (ho : a.owner = b.owner)
    (x y : Plane) (hxy : x ≠ y) (hxa : x ∈ a.arc.carrier)
    (hya : y ∈ a.arc.carrier) (hxb : x ∈ b.arc.carrier) (hyb : y ∈ b.arc.carrier) :
    SameArc a b := by
  have ca : Convex ℝ a.arc.carrier := by rw [ha.1]; exact convex_segment (𝕜 := ℝ) a.arc.start a.arc.finish
  have cb : Convex ℝ b.arc.carrier := by rw [hb.1]; exact convex_segment (𝕜 := ℝ) b.arc.start b.arc.finish
  have hsa := ca.segment_subset hxa hya
  have hsb := cb.segment_subset hxb hyb
  obtain ⟨u,v,huv,_,hbound,hmax⟩ :=
    maximal_segment_contains_extensions (frontier (D.pieces a.owner))
      (piece_frontier_compact D a.owner) x y hxy (hsa.trans a.boundary)
  let c : IntrinsicArc D := ⟨a.owner,segmentArc u v huv,
    by rw [segmentArc_carrier]; exact hbound⟩
  have hca : a.arc.carrier ⊆ c.arc.carrier := by
    change a.arc.carrier ⊆ (segmentArc u v huv).carrier
    rw [ha.1,segmentArc_carrier]
    apply hmax
    · rw [← ha.1]; exact hsa
    · rw [← ha.1]; exact a.boundary
  have hcb : b.arc.carrier ⊆ c.arc.carrier := by
    change b.arc.carrier ⊆ (segmentArc u v huv).carrier
    rw [hb.1,segmentArc_carrier]
    apply hmax
    · rw [← hb.1]; exact hsb
    · rw [← hb.1,ho]; exact b.boundary
  exact ⟨ho,(ha.2 c rfl (segmentArc_straight u v huv) hca).trans
    (hb.2 c ho (segmentArc_straight u v huv) hcb).symm⟩


end CurvedDudeney.Beta
