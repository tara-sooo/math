import CurvedDudeney.Eta.EnumerationFree.Terminal
import CurvedDudeney.Alpha.EnumerationFree

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Eta
open Set

/-- Two segments with a common root and a second common point are nested.
No angle or choice of direction is needed. -/
theorem rooted_segments_nested {x y z w : Plane}
    (hy : w ∈ segment ℝ x y) (hz : w ∈ segment ℝ x z) (hw : w ≠ x) :
    segment ℝ x y ⊆ segment ℝ x z ∨ segment ℝ x z ⊆ segment ℝ x y := by
  rw [segment_eq_image'] at hy hz
  obtain ⟨t,ht,he⟩ := hy
  obtain ⟨u,hu,hf⟩ := hz
  change x + t • (y-x) = w at he
  change x + u • (z-x) = w at hf
  have ht0 : 0 < t := by
    by_contra! H
    have h0 : t = 0 := le_antisymm H ht.1
    rw [h0,zero_smul,add_zero] at he
    exact hw he.symm
  have hu0 : 0 < u := by
    by_contra! H
    have h0 : u = 0 := le_antisymm H hu.1
    rw [h0,zero_smul,add_zero] at hf
    exact hw hf.symm
  have htu : t • (y-x) = u • (z-x) := add_left_cancel (he.trans hf.symm)
  have hsub (a b : Plane) (s r : ℝ) (hs : 0 < s) (hr : 0 ≤ r) (hle : r ≤ s)
      (h : s • (a-x) = r • (b-x)) : segment ℝ x a ⊆ segment ℝ x b := by
    apply (convex_segment (𝕜 := ℝ) x b).segment_subset (left_mem_segment ℝ x b)
    rw [segment_eq_image']
    refine ⟨r/s,⟨div_nonneg hr hs.le,(div_le_iff₀ hs).mpr (by simpa using hle)⟩,?_⟩
    have hscale : (r/s) • (b-x) = a-x := by
      calc
        _ = s⁻¹ • (r • (b-x)) := by rw [smul_smul,div_eq_mul_inv,mul_comm r s⁻¹]
        _ = s⁻¹ • (s • (a-x)) := by rw [h]
        _ = a-x := by rw [smul_smul,inv_mul_cancel₀ (ne_of_gt hs),one_smul]
    change x + (r/s) • (b-x) = a
    rw [hscale]
    abel
  rcases le_total u t with h | h
  · exact Or.inl (hsub y z t u ht0 hu0.le h htu)
  · exact Or.inr (hsub z y u t hu0 ht0.le h htu.symm)

/-- A straight segment containing a point splits at that point into the
two closed subsegments. This is used to exclude opposite rays of distinct
maximal segments, not to subdivide the residual boundary. -/
theorem segment_subset_rooted_union {x y z : Plane}
    (hx : x ∈ segment ℝ y z) (hxy : x ≠ y) (hxz : x ≠ z) :
    segment ℝ y z ⊆ segment ℝ x y ∪ segment ℝ x z := by
  rw [segment_eq_image'] at hx
  obtain ⟨t,ht,he⟩ := hx
  change y + t • (z-y) = x at he
  have ht0 : 0 < t := by
    by_contra! H
    have h0 : t = 0 := le_antisymm H ht.1
    rw [h0,zero_smul,add_zero] at he
    exact hxy he.symm
  have ht1 : t < 1 := by
    by_contra! H
    have h1 : t = 1 := le_antisymm ht.2 H
    rw [h1,one_smul] at he
    exact hxz (he.symm.trans (by abel))
  have hxy' : x-y = t • (z-y) := by rw [← he]; abel
  have hxz' : z-x = (1-t) • (z-y) := by
    rw [sub_smul,one_smul,← hxy']
    abel
  intro w hw
  rw [segment_eq_image'] at hw
  obtain ⟨s,hs,rfl⟩ := hw
  rcases le_total s t with hst | hts
  · left
    rw [segment_symm ℝ x y,segment_eq_image']
    refine ⟨s/t,⟨div_nonneg hs.1 ht0.le,(div_le_iff₀ ht0).mpr (by simpa using hst)⟩,?_⟩
    change y + (s/t) • (x-y) = y + s • (z-y)
    rw [hxy',smul_smul,div_mul_cancel₀ _ (ne_of_gt ht0)]
  · right
    rw [segment_eq_image']
    refine ⟨(s-t)/(1-t),⟨div_nonneg (sub_nonneg.mpr hts) (sub_nonneg.mpr ht.2),
      (div_le_iff₀ (sub_pos.mpr ht1)).mpr (by linarith [hs.2])⟩,?_⟩
    change x + ((s-t)/(1-t)) • (z-x) = y + s • (z-y)
    rw [hxz',smul_smul,div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr ht1)),← he,
      sub_smul,add_assoc]
    abel

theorem straight_endpoint_segment (a : Arc) (ha : a.IsStraight) {x : Plane}
    (hx : x = a.start ∨ x = a.finish) :
    ∃ y : Plane, x ≠ y ∧ a.carrier = segment ℝ x y := by
  rcases hx with rfl | rfl
  · exact ⟨a.finish,Alpha.arc_start_ne_finish a,ha⟩
  · exact ⟨a.start,(Alpha.arc_start_ne_finish a).symm,ha.trans (segment_symm ℝ _ _)⟩

/-- The actual selected corner consists of two maximal rays with neither
a positive overlap nor a straight continuation through their common root. -/
theorem straightCorner_intrinsic_selected_rays {D : Three} {I : Incidence D}
    {F : Skeleton I} (S : Beta.SkeletonCertificate F) {p : IntrinsicPoint D}
    (hp : StraightCorner F p) :
    ∃ y z : Plane, p.point ≠ y ∧ p.point ≠ z ∧
      segment ℝ p.point y ⊆ frontier (D.pieces p.owner) ∧
      segment ℝ p.point z ⊆ frontier (D.pieces p.owner) ∧
      (segment ℝ p.point y ∩ segment ℝ p.point z ⊆ {p.point}) ∧
      p.point ∉ segment ℝ y z ∧
      (∃ a ∈ F.selected, a.owner = p.owner ∧ a.arc.carrier = segment ℝ p.point y) ∧
      (∃ b ∈ F.selected, b.owner = p.owner ∧ b.arc.carrier = segment ℝ p.point z) := by
  obtain ⟨a,ha,b,hb,hoa,hob,hne,hpa,hpb⟩ := hp
  have hma := S.maximal a ha
  have hmb := S.maximal b hb
  obtain ⟨y,hy,hay⟩ := straight_endpoint_segment a.arc hma.1 hpa
  obtain ⟨z,hz,hbz⟩ := straight_endpoint_segment b.arc hmb.1 hpb
  have hA : segment ℝ p.point y ⊆ frontier (D.pieces p.owner) := by
    rw [← hay,← hoa]
    exact a.boundary
  have hB : segment ℝ p.point z ⊆ frontier (D.pieces p.owner) := by
    rw [← hbz,← hob]
    exact b.boundary
  have hd : segment ℝ p.point y ∩ segment ℝ p.point z ⊆ {p.point} := by
    rintro w ⟨hw,hw'⟩
    by_contra hn
    have hn' : w ≠ p.point := hn
    rcases rooted_segments_nested hw hw' hn' with h | h
    · rw [← hay,← hbz] at h
      exact hne (hma.2 b (hob.trans hoa.symm) hmb.1 h)
    · rw [← hay,← hbz] at h
      exact hne (hmb.2 a (hoa.trans hob.symm) hma.1 h).symm
  refine ⟨y,z,hy,hz,hA,hB,hd,?_,⟨a,ha,hoa,hay⟩,⟨b,hb,hob,hbz⟩⟩
  intro hflat
  have hyz : y ≠ z := by
    intro he
    exact hy (hd ⟨right_mem_segment ℝ _ _,by rw [he]; exact right_mem_segment ℝ _ _⟩).symm
  let d := Alpha.straightSegmentArc y z hyz
  have hc : d.carrier = segment ℝ y z := Alpha.straightSegmentArc_carrier y z hyz
  have hdB : d.carrier ⊆ frontier (D.pieces p.owner) := by
    rw [hc]
    exact (segment_subset_rooted_union hflat hy hz).trans (union_subset hA hB)
  let A : IntrinsicArc D := ⟨p.owner,d,hdB⟩
  have haSub : a.arc.carrier ⊆ A.arc.carrier := by
    change a.arc.carrier ⊆ d.carrier
    rw [hay,hc]
    exact (convex_segment (𝕜 := ℝ) y z).segment_subset hflat (left_mem_segment ℝ _ _)
  have he := hma.2 A hoa.symm (Alpha.straightSegmentArc_straight y z hyz) haSub
  have hzA : z ∈ a.arc.carrier := by
    rw [he]
    change z ∈ d.carrier
    rw [hc]
    exact right_mem_segment ℝ _ _
  rw [hay] at hzA
  exact hz (hd ⟨hzA,right_mem_segment ℝ _ _⟩).symm

theorem straightCorner_intrinsic_rays {D : Three} {I : Incidence D}
    {F : Skeleton I} (S : Beta.SkeletonCertificate F) {p : IntrinsicPoint D}
    (hp : StraightCorner F p) :
    ∃ y z : Plane, p.point ≠ y ∧ p.point ≠ z ∧
      segment ℝ p.point y ⊆ frontier (D.pieces p.owner) ∧
      segment ℝ p.point z ⊆ frontier (D.pieces p.owner) ∧
      (segment ℝ p.point y ∩ segment ℝ p.point z ⊆ {p.point}) ∧
      p.point ∉ segment ℝ y z := by
  obtain ⟨y,z,hy,hz,hA,hB,hd,hflat,_,_⟩ := straightCorner_intrinsic_selected_rays S hp
  exact ⟨y,z,hy,hz,hA,hB,hd,hflat⟩

/-- A genuine rigid image of the intrinsic segment lies in the actual
placed piece boundary, including reflected placements. -/
theorem placed_rooted_segment {D : Three} (c : Placement) (p : IntrinsicPoint D)
    (y : Plane) (hs : segment ℝ p.point y ⊆ frontier (D.pieces p.owner)) :
    segment ℝ (physical c p) (Beta.placementMotion D c p.owner y) ⊆
      frontier (D.placed c p.owner) := by
  cases c with
  | source => exact hs
  | target =>
    let g := D.motion p.owner
    have hm := image_segment ℝ g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap p.point y
    change g '' segment ℝ p.point y = segment ℝ (g p.point) (g y) at hm
    change segment ℝ (g p.point) (g y) ⊆ frontier (g '' D.pieces p.owner)
    rw [← hm]
    change g.toHomeomorph '' segment ℝ p.point y ⊆
      frontier (g.toHomeomorph '' D.pieces p.owner)
    rw [← g.toHomeomorph.image_frontier]
    exact image_mono hs

theorem straightCorner_placed_rays {D : Three} {I : Incidence D}
    {F : Skeleton I} (S : Beta.SkeletonCertificate F) {p : IntrinsicPoint D}
    (hp : StraightCorner F p) (c : Placement) :
    ∃ y z : Plane, physical c p ≠ y ∧ physical c p ≠ z ∧
      segment ℝ (physical c p) y ⊆ frontier (D.placed c p.owner) ∧
      segment ℝ (physical c p) z ⊆ frontier (D.placed c p.owner) ∧
      (segment ℝ (physical c p) y ∩ segment ℝ (physical c p) z ⊆ {physical c p}) ∧
      physical c p ∉ segment ℝ y z := by
  obtain ⟨y,z,hy,hz,hA,hB,hd,hflat⟩ := straightCorner_intrinsic_rays S hp
  let g := Beta.placementMotion D c p.owner
  have hg : physical c p = g p.point := Beta.physical_eq_motion c p
  have imageSeg (u v : Plane) : g '' segment ℝ u v = segment ℝ (g u) (g v) :=
    image_segment ℝ g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap u v
  refine ⟨g y,g z,fun he => hy (g.injective (hg.symm.trans he)),
    fun he => hz (g.injective (hg.symm.trans he)),placed_rooted_segment c p y hA,
    placed_rooted_segment c p z hB,?_,?_⟩
  · rw [hg,← imageSeg,← imageSeg]
    rintro w ⟨⟨a,ha,he⟩,⟨b,hb,hf⟩⟩
    have hab := g.injective (he.trans hf.symm)
    subst b
    have h : a = p.point := hd ⟨ha,hb⟩
    exact he.symm.trans (congrArg g h)
  · rw [hg,← imageSeg]
    rintro ⟨a,ha,he⟩
    exact hflat ((g.injective he) ▸ ha)

/-- Two different locally straight arcs on the same local boundary
identify both actual boundary flags. This also applies to ordinary
transfer across a shared boundary, with no choice of positive direction. -/
theorem twoStraightGerms_of_local_arcs {D : Three} {c : Placement} {x : Plane}
    {i : Fin 3} (hi : i ∈ actualOwners D c x) (a b : Arc)
    (ha : a.start = x) (hb : b.start = x)
    (hsa : LocallyStraightGerm a) (hsb : LocallyStraightGerm b)
    (hne : ¬ SameGermAt x a b)
    (hA : ∃ δ : ℝ, 0 < δ ∧ a.carrier ∩ Metric.ball x δ ⊆ frontier (D.placed c i))
    (hB : ∃ δ : ℝ, 0 < δ ∧ b.carrier ∩ Metric.ball x δ ⊆ frontier (D.placed c i)) :
    TwoStraightGerms D c x i := by
  obtain ⟨G⟩ := Alpha.boundaryGerms_exists hi
  rcases Alpha.sameGerm_of_local_boundary G a ha hA with h | h
  · rcases Alpha.sameGerm_of_local_boundary G b hb hB with k | k
    · exact (hne (Alpha.sameGermAt_trans h (Alpha.sameGermAt_symm k))).elim
    · exact ⟨G,(Alpha.locallyStraightGerm_congr ha G.incomingStart h).mp hsa,
        (Alpha.locallyStraightGerm_congr hb G.outgoingStart k).mp hsb⟩
  · rcases Alpha.sameGerm_of_local_boundary G b hb hB with k | k
    · exact ⟨G,(Alpha.locallyStraightGerm_congr hb G.incomingStart k).mp hsb,
        (Alpha.locallyStraightGerm_congr ha G.outgoingStart h).mp hsa⟩
    · exact (hne (Alpha.sameGermAt_trans h (Alpha.sameGermAt_symm k))).elim

theorem straightCorner_twoStraightGerms {D : Three} {I : Incidence D}
    {F : Skeleton I} (S : Beta.SkeletonCertificate F) {p : IntrinsicPoint D}
    (hp : StraightCorner F p) (c : Placement) :
    TwoStraightGerms D c (physical c p) p.owner := by
  obtain ⟨y,z,hy,hz,hA,hB,hd,_⟩ := straightCorner_placed_rays S hp c
  let x := physical c p
  let a := Alpha.straightSegmentArc x y hy
  let b := Alpha.straightSegmentArc x z hz
  have ha : a.start = x := by change x + (0:ℝ) • (y-x) = x; simp
  have hb : b.start = x := by change x + (0:ℝ) • (z-x) = x; simp
  have hac : a.carrier = segment ℝ x y := Alpha.straightSegmentArc_carrier x y hy
  have hbc : b.carrier = segment ℝ x z := Alpha.straightSegmentArc_carrier x z hz
  have hne : ¬ SameGermAt x a b := by
    rintro ⟨ρ,hρ,he⟩
    obtain ⟨w,hw,hwB,hn⟩ := Alpha.germ_nonstart_in_ball a ha hρ
    have hw' := (he.le ⟨hw,hwB⟩).1
    rw [hac] at hw
    rw [hbc] at hw'
    exact hn (hd ⟨hw,hw'⟩)
  exact twoStraightGerms_of_local_arcs (Alpha.actualBoundary c p) a b ha hb
    ⟨a,Alpha.straightSegmentArc_straight x y hy,rfl,1,by norm_num,rfl⟩
    ⟨b,Alpha.straightSegmentArc_straight x z hz,rfl,1,by norm_num,rfl⟩ hne
    ⟨1,by norm_num,inter_subset_left.trans (by rw [hac]; exact hA)⟩
    ⟨1,by norm_num,inter_subset_left.trans (by rw [hbc]; exact hB)⟩

/-- The two straight flags transfer at an ordinary site. The equality
here is equality of actual local placed boundaries, not of fitted rays. -/
theorem ordinary_twoStraightGerms {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) {c : Placement} {p q : IntrinsicPoint D}
    (H : Ordinary I c p q) (hs : TwoStraightGerms D c (physical c p) p.owner) :
    TwoStraightGerms D c (physical c q) q.owner := by
  have hi := J.actualBoundary c p
  have hj := J.actualBoundary c q
  rw [← H.2.1] at hj ⊢
  have hm : ¬ ActualMark D c (physical c p) :=
    fun h => H.2.2.1 ((J.markExact c p).mpr h)
  obtain ⟨ρ,hρ,he⟩ := Alpha.ordinary_boundary_agreement H.1 hi hj hm
  obtain ⟨G,hA,hB⟩ := hs
  apply twoStraightGerms_of_local_arcs hj G.incoming G.outgoing
    G.incomingStart G.outgoingStart hA hB (Alpha.boundaryGerms_distinct G)
  · exact ⟨ρ,hρ,fun _ hw => (he.le ⟨G.incomingBoundary hw.1,hw.2⟩).1⟩
  · exact ⟨ρ,hρ,fun _ hw => (he.le ⟨G.outgoingBoundary hw.1,hw.2⟩).1⟩

theorem badTriple_no_straightCorner {D : Three} {I : Incidence D}
    {F : Skeleton I} (S : Beta.SkeletonCertificate F) (c : Placement)
    {p : IntrinsicPoint D} (H : BadTriple D c (physical c p)) :
    ¬ StraightCorner F p :=
  fun hp => H.2 p.owner (Alpha.actualBoundary c p) (straightCorner_twoStraightGerms S hp c)

theorem straightAt_badTriple_empty {D : Three} {I : Incidence D}
    {F : Skeleton I} (S : Beta.SkeletonCertificate F) (c : Placement) (x : Plane)
    (H : BadTriple D c x) : straightAt F c x = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  rw [straightAt,Finset.mem_filter,mem_straightCorners] at hp
  exact badTriple_no_straightCorner S c (hp.2.symm ▸ H) hp.1

#print axioms straightCorner_intrinsic_rays
#print axioms straightCorner_placed_rays
#print axioms straightCorner_twoStraightGerms
#print axioms ordinary_twoStraightGerms
#print axioms straightAt_badTriple_empty

/-- Antipodal first exits of two rooted straight segments force their
root to lie between the far endpoints. The proof uses only actual
Euclidean distances and the scalar coefficients of the two points. -/
theorem flat_exit_forces_root_between {x y z u v : Plane} {r : ℝ}
    (hr : 0 < r) (hu : u ∈ segment ℝ x y) (hv : v ∈ segment ℝ x z)
    (hdu : dist u x = r) (hdv : dist v x = r)
    (hflat : Alpha.exitDot x u v = -r^2) : x ∈ segment ℝ y z := by
  have hU := Alpha.dist_sq_coords u x
  have hV := Alpha.dist_sq_coords v x
  rw [hdu] at hU
  rw [hdv] at hV
  unfold Alpha.exitDot at hflat
  have hzero :
      (u 0-x 0+(v 0-x 0))^2 + (u 1-x 1+(v 1-x 1))^2 = 0 := by
    nlinarith only [hU,hV,hflat]
  have h0 : u 0-x 0+(v 0-x 0) = 0 := by
    by_contra hn
    nlinarith only [hzero,sq_pos_of_ne_zero hn,sq_nonneg (u 1-x 1+(v 1-x 1))]
  have h1 : u 1-x 1+(v 1-x 1) = 0 := by
    by_contra hn
    nlinarith only [hzero,sq_pos_of_ne_zero hn,sq_nonneg (u 0-x 0+(v 0-x 0))]
  rw [segment_eq_image'] at hu hv
  obtain ⟨t,ht,he⟩ := hu
  obtain ⟨s,hs,hf⟩ := hv
  change x + t • (y-x) = u at he
  change x + s • (z-x) = v at hf
  have ht0 : 0 < t := by
    by_contra! H
    have h : t=0 := le_antisymm H ht.1
    rw [h,zero_smul,add_zero] at he
    rw [← he,dist_self] at hdu
    linarith
  have hs0 : 0 < s := by
    by_contra! H
    have h : s=0 := le_antisymm H hs.1
    rw [h,zero_smul,add_zero] at hf
    rw [← hf,dist_self] at hdv
    linarith
  have hts : 0 < t+s := add_pos ht0 hs0
  rw [← he,← hf] at h0 h1
  simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul] at h0 h1
  refine ⟨t/(t+s),s/(t+s),div_nonneg ht.1 hts.le,div_nonneg hs.1 hts.le,?_,?_⟩
  · rw [← add_div,div_self (ne_of_gt hts)]
  · ext i
    fin_cases i
    · change (t/(t+s))*y 0 + (s/(t+s))*z 0 = x 0
      field_simp
      nlinarith only [h0]
    · change (t/(t+s))*y 1 + (s/(t+s))*z 1 = x 1
      field_simp
      nlinarith only [h1]

/-- The two actual boundary germs, in either choice of traversal, have
nonflat first exits for all sufficiently small radii. No orientation
of the interior is inferred merely from the cosine equation. -/
theorem straightCorner_nonflat_firstExits {D : Three} {I : Incidence D}
    {F : Skeleton I} (S : Beta.SkeletonCertificate F) {p : IntrinsicPoint D}
    (hp : StraightCorner F p) (c : Placement)
    (G : BoundaryGerms D c (physical c p) p.owner) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (r : ℝ), r < ρ →
      ∀ (E : FirstExit G.incoming r) (V : FirstExit G.outgoing r),
        Alpha.exitDot (physical c p) E.point V.point ≠ -r^2 := by
  obtain ⟨y,z,hy,hz,hA,hB,hd,hflat⟩ := straightCorner_placed_rays S hp c
  let x := physical c p
  let a := Alpha.straightSegmentArc x y hy
  let b := Alpha.straightSegmentArc x z hz
  have ha : a.start=x := by change x+(0:ℝ) • (y-x)=x; simp
  have hb : b.start=x := by change x+(0:ℝ) • (z-x)=x; simp
  have hac : a.carrier=segment ℝ x y := Alpha.straightSegmentArc_carrier x y hy
  have hbc : b.carrier=segment ℝ x z := Alpha.straightSegmentArc_carrier x z hz
  have hne : ¬ SameGermAt x a b := by
    rintro ⟨ρ,hρ,he⟩
    obtain ⟨w,hw,hwB,hn⟩ := Alpha.germ_nonstart_in_ball a ha hρ
    have hw' := (he.le ⟨hw,hwB⟩).1
    rw [hac] at hw
    rw [hbc] at hw'
    exact hn (hd ⟨hw,hw'⟩)
  have hlocalA : ∃ δ : ℝ, 0 < δ ∧
      a.carrier ∩ Metric.ball x δ ⊆ frontier (D.placed c p.owner) := by
    refine ⟨1,by norm_num,?_⟩
    rw [hac]
    exact inter_subset_left.trans hA
  have hlocalB : ∃ δ : ℝ, 0 < δ ∧
      b.carrier ∩ Metric.ball x δ ⊆ frontier (D.placed c p.owner) := by
    refine ⟨1,by norm_num,?_⟩
    rw [hbc]
    exact inter_subset_left.trans hB
  have hmatch :
      (SameGermAt x a G.incoming ∧ SameGermAt x b G.outgoing) ∨
      (SameGermAt x a G.outgoing ∧ SameGermAt x b G.incoming) := by
    rcases Alpha.sameGerm_of_local_boundary G a ha hlocalA with h | h
    · rcases Alpha.sameGerm_of_local_boundary G b hb hlocalB with k | k
      · exact (hne (Alpha.sameGermAt_trans h (Alpha.sameGermAt_symm k))).elim
      · exact Or.inl ⟨h,k⟩
    · rcases Alpha.sameGerm_of_local_boundary G b hb hlocalB with k | k
      · exact Or.inr ⟨h,k⟩
      · exact (hne (Alpha.sameGermAt_trans h (Alpha.sameGermAt_symm k))).elim
  have exit_mem (d e : Arc) (w : Plane) (δ r : ℝ) (hr : r < δ)
      (he : e.start=x) (hdc : d.carrier=segment ℝ x w)
      (hmatch : d.carrier ∩ Metric.ball x δ = e.carrier ∩ Metric.ball x δ)
      (E : FirstExit e r) : E.point ∈ segment ℝ x w := by
    have hdist : dist E.point x = r := by rw [← he]; exact E.distance
    have hmem : E.point ∈ e.carrier ∩ Metric.ball x δ :=
      ⟨⟨E.parameter,rfl⟩,Metric.mem_ball.mpr (hdist.trans_lt hr)⟩
    rw [← hdc]
    exact (hmatch.ge hmem).1
  rcases hmatch with ⟨⟨ρ,hρ,he⟩,⟨δ,hδ,hf⟩⟩ | ⟨⟨ρ,hρ,he⟩,⟨δ,hδ,hf⟩⟩
  · refine ⟨min ρ δ,lt_min hρ hδ,?_⟩
    intro r hr E V hdot
    have hE : dist E.point x = r := (congrArg (dist E.point) G.incomingStart).symm.trans E.distance
    have hV : dist V.point x = r := (congrArg (dist V.point) G.outgoingStart).symm.trans V.distance
    exact hflat (flat_exit_forces_root_between E.radius_pos
      (exit_mem a _ y ρ r (hr.trans_le (min_le_left _ _)) G.incomingStart hac he E)
      (exit_mem b _ z δ r (hr.trans_le (min_le_right _ _)) G.outgoingStart hbc hf V)
      hE hV hdot)
  · refine ⟨min ρ δ,lt_min hρ hδ,?_⟩
    intro r hr E V hdot
    have hE : dist E.point x = r := (congrArg (dist E.point) G.incomingStart).symm.trans E.distance
    have hV : dist V.point x = r := (congrArg (dist V.point) G.outgoingStart).symm.trans V.distance
    have hdot' : Alpha.exitDot x V.point E.point = -r^2 := by
      unfold Alpha.exitDot at hdot ⊢
      nlinarith only [hdot]
    exact hflat (flat_exit_forces_root_between E.radius_pos
      (exit_mem a _ y ρ r (hr.trans_le (min_le_left _ _)) G.outgoingStart hac he V)
      (exit_mem b _ z δ r (hr.trans_le (min_le_right _ _)) G.incomingStart hbc hf E)
      hV hE hdot')

/-- The same actual vertex carries a genuine nonflat sector whenever
the chosen sector uses these two germs at a sufficiently small radius. -/
theorem straightCorner_nonflat_sector {D : Three} {I : Incidence D}
    {F : Skeleton I} (S : Beta.SkeletonCertificate F) {p : IntrinsicPoint D}
    (hp : StraightCorner F p) (c : Placement)
    (G : BoundaryGerms D c (physical c p) p.owner) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (r : ℝ), r < ρ →
      ∀ (A : LocalSector D c (physical c p) p.owner r),
        A.germs = G → A.angle ≠ Real.pi := by
  obtain ⟨ρ,hρ,h⟩ := straightCorner_nonflat_firstExits S hp c G
  refine ⟨ρ,hρ,?_⟩
  intro r hr A he hπ
  have hcos := A.cosine
  rw [hπ,Real.cos_pi,mul_neg_one] at hcos
  have hcos' : Alpha.exitDot (physical c p) A.incomingExit.point A.outgoingExit.point = -r^2 := by
    unfold Alpha.exitDot
    nlinarith only [hcos]
  cases A with
  | mk germs incomingExit outgoingExit angle positive lessFull cosine sine =>
    change germs = G at he
    subst germs
    exact h r hr incomingExit outgoingExit hcos'

/-- A degree-three site of the actual selected-corner graph is a genuine
triple site. The graph uses owner-labelled edges, so this statement
also holds for parallel edges. -/
theorem degree_three_is_triple {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) (F : Skeleton I) (c : Placement) (x : Plane)
    (hd : 3 ≤ (straightAt F c x).card) : TripleSite D c x := by
  classical
  have hc : (actualOwners D c x).card = 3 := by
    have hl := straightAt_card_le_owners J F c x
    have hu := Alpha.owners_card_le_three D c x
    omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (actualOwners D c x).card by omega)
  have hx := Alpha.placedSubset D c i
    (Alpha.frontierPlacedSubset D c i ((mem_actualOwners D c x i).mp hi))
  by_cases hI : x ∈ interior (outerRegion c)
  · exact Or.inl ⟨hI,hc⟩
  · exact Or.inr ⟨⟨by rw [(Alpha.outerClosed D c).frontier_eq]; exact ⟨hx,hI⟩,by omega⟩,hc⟩

theorem degree_three_not_bad {D : Three} {I : Incidence D}
    {F : Skeleton I} (S : Beta.SkeletonCertificate F) (c : Placement) (x : Plane)
    (hd : 3 ≤ (straightAt F c x).card) : ¬ BadTriple D c x := by
  intro H
  rw [straightAt_badTriple_empty S c x H,Finset.card_empty] at hd
  omega

theorem twoBad_unique_branch_site {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) {F : Skeleton I} (S : Beta.SkeletonCertificate F)
    (H : TwoBadTriples D) (c d : Placement) (x y : Plane)
    (hx : 3 ≤ (straightAt F c x).card) (hy : 3 ≤ (straightAt F d y).card) :
    (c,x) = (d,y) :=
  twoBad_unique_remaining_triple J H c d x y (degree_three_is_triple J F c x hx)
    (degree_three_is_triple J F d y hy) (degree_three_not_bad S c x hx)
    (degree_three_not_bad S d y hy)

/-- Existence of a single actual graph branch, together with the two
bad sites, saturates the entire triple and exterior-junction budget. -/
theorem twoBad_branch_forces_three_triples {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) {F : Skeleton I} (S : Beta.SkeletonCertificate F)
    (H : TwoBadTriples D) (c : Placement) (x : Plane)
    (hd : 3 ≤ (straightAt F c x).card) : 3 ≤ (tripleSites J).card := by
  classical
  obtain ⟨a,b,p,q,hab,hp,hq⟩ := H
  have hn := degree_three_not_bad S c x hd
  have hpa : (a,p) ≠ (c,x) := by
    intro he
    cases Prod.mk.inj he with
    | intro h₁ h₂ => subst c; subst x; exact hn hp
  have hqa : (b,q) ≠ (c,x) := by
    intro he
    cases Prod.mk.inj he with
    | intro h₁ h₂ => subst c; subst x; exact hn hq
  have hsub : ({(a,p),(b,q),(c,x)} : Finset (Placement × Plane)) ⊆ tripleSites J := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact (mem_tripleSites J a p).mpr hp.1
    · exact (mem_tripleSites J b q).mpr hq.1
    · exact (mem_tripleSites J c x).mpr (degree_three_is_triple J F c x hd)
  have hcard := Finset.card_le_card hsub
  simpa [hab,hpa,hqa] using hcard

theorem twoBad_branch_forces_junction_counts {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) {F : Skeleton I} (S : Beta.SkeletonCertificate F)
    (H : TwoBadTriples D) (c : Placement) (x : Plane)
    (hd : 3 ≤ (straightAt F c x).card) :
    (J.junctions .source).card = 3 ∧ (J.junctions .target).card = 2 :=
  three_triples_force_junction_counts J (twoBad_branch_forces_three_triples J S H c x hd)

#print axioms straightCorner_nonflat_sector
#print axioms twoBad_unique_branch_site
#print axioms twoBad_branch_forces_junction_counts


end CurvedDudeney.Eta
