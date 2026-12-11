import CurvedDudeney.Eta.EnumerationFree.StraightCorners
import CurvedDudeney.Beta.ActualResidual

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Eta
open Set

/-- Every actual straight segment on an intrinsic Jordan boundary
extends to a maximal intrinsic straight arc. -/
theorem maximalStraight_extension (D : Three) (i : Fin 3) {x y : Plane}
    (hxy : x ≠ y) (hs : segment ℝ x y ⊆ frontier (D.pieces i)) :
    ∃ a : IntrinsicArc D, a.owner=i ∧ Beta.MaximalStraight a ∧
      segment ℝ x y ⊆ a.arc.carrier := by
  let a : Arc := Alpha.straightSegmentArc x y hxy
  have hc : a.carrier = segment ℝ x y := Alpha.straightSegmentArc_carrier x y hxy
  let A : IntrinsicArc D := ⟨i, a, hc.symm ▸ hs⟩
  have hstraight : A.arc.IsStraight := Alpha.straightSegmentArc_straight x y hxy
  obtain ⟨b, hb, ho, hsub⟩ := Beta.maximalStraight_extension A hstraight
  refine ⟨b, ho, hb, ?_⟩
  rw [← hc]
  exact hsub

/-- A maximal extension through a marked intrinsic point is selected
(up to exact carrier equality). This is an application of the actual
skeleton certificate, not an additional selection assumption. -/
theorem marked_segment_has_selected_extension {D : Three} {I : Incidence D}
    {F : Skeleton I} (S : Beta.SkeletonCertificate F) (p : IntrinsicPoint D)
    (hm : Beta.Marked I p) {y : Plane} (hne : p.point ≠ y)
    (hs : segment ℝ p.point y ⊆ frontier (D.pieces p.owner)) :
    ∃ a ∈ F.selected, a.owner=p.owner ∧
      segment ℝ p.point y ⊆ a.arc.carrier := by
  obtain ⟨b,hb,hmax,hsub⟩ := maximalStraight_extension D p.owner hne hs
  obtain ⟨c,hc⟩ := hm
  have hmark : Beta.MarkedArc I b :=
    ⟨c,p.point,by rwa [hb],hsub (left_mem_segment ℝ _ _)⟩
  obtain ⟨a,ha,he⟩ := (S.selectedExact b hmax).mpr
    ⟨b,hmax,hmark,Relation.ReflTransGen.refl⟩
  exact ⟨a,ha,he.1.symm.trans hb,by rw [← he.2]; exact hsub⟩

#print axioms maximalStraight_extension
#print axioms marked_segment_has_selected_extension

theorem rooted_member_sameRay {x y z : Plane} (h : z ∈ segment ℝ x y) :
    SameRay ℝ (z-x) (y-x) := by
  rw [segment_eq_image'] at h
  obtain ⟨t,ht,rfl⟩ := h
  have he : (x+t • (y-x))-x=t • (y-x) := by abel
  change SameRay ℝ ((x+t • (y-x))-x) (y-x)
  rw [he]
  exact SameRay.sameRay_nonneg_smul_left _ ht.1

theorem ray_trans_nonzero {x y z : Plane} (h : SameRay ℝ x y)
    (h' : SameRay ℝ y z) (hy : y ≠ 0) : SameRay ℝ x z :=
  h.trans h' (fun he => (hy he).elim)

theorem sameRay_of_common_rooted_point {x y z w : Plane}
    (hy : w ∈ segment ℝ x y) (hz : w ∈ segment ℝ x z) (hw : w ≠ x) :
    SameRay ℝ (y-x) (z-x) :=
  ray_trans_nonzero (rooted_member_sameRay hy).symm (rooted_member_sameRay hz)
    (sub_ne_zero.mpr hw)

theorem sameRay_of_rooted_segment_germ {x y z : Plane}
    (hy : x ≠ y) (hz : x ≠ z)
    (H : SameGermAt x (Alpha.straightSegmentArc x y hy)
      (Alpha.straightSegmentArc x z hz)) : SameRay ℝ (y-x) (z-x) := by
  obtain ⟨ρ,hρ,he⟩ := H
  have ha : (Alpha.straightSegmentArc x y hy).start=x := by
    change x+(0:ℝ) • (y-x)=x
    simp
  obtain ⟨w,hw,hwB,hne⟩ := Alpha.germ_nonstart_in_ball _ ha hρ
  have hz' := (he.le ⟨hw,hwB⟩).1
  rw [Alpha.straightSegmentArc_carrier] at hw hz'
  exact sameRay_of_common_rooted_point hw hz' hne

theorem not_sameRay_of_disjoint_rooted {x y z : Plane}
    (hy : x ≠ y) (hz : x ≠ z)
    (hd : segment ℝ x y ∩ segment ℝ x z ⊆ {x}) :
    ¬ SameRay ℝ (y-x) (z-x) := by
  intro h
  obtain ⟨t,ht,he⟩ := h.exists_pos_right (sub_ne_zero.mpr hy.symm) (sub_ne_zero.mpr hz.symm)
  by_cases ht1 : t ≤ 1
  · have hw : y ∈ segment ℝ x z := by
      rw [segment_eq_image']
      refine ⟨t,⟨ht.le,ht1⟩,?_⟩
      change x+t • (z-x)=y
      rw [← he]
      abel
    exact hy (hd ⟨right_mem_segment ℝ _ _,hw⟩).symm
  · have hw : z ∈ segment ℝ x y := by
      rw [segment_eq_image']
      refine ⟨t⁻¹,⟨(inv_pos.mpr ht).le,(inv_le_one₀ ht).mpr (le_of_lt (lt_of_not_ge ht1))⟩,?_⟩
      change x+t⁻¹ • (y-x)=z
      rw [he,smul_smul,inv_mul_cancel₀ (ne_of_gt ht),one_smul]
      abel
    exact hz (hd ⟨hw,right_mem_segment ℝ _ _⟩).symm

/-- At a Jordan boundary site with two distinct straight ray germs,
every actual straight ray has one of their two directions. -/
theorem straight_ray_direction_choice {D : Three} {c : Placement} {x : Plane}
    {i : Fin 3} (G : BoundaryGerms D c x i)
    (u v w : Plane) (hu : x≠u) (hv : x≠v) (hw : x≠w)
    (hU : segment ℝ x u ⊆ frontier (D.placed c i))
    (hV : segment ℝ x v ⊆ frontier (D.placed c i))
    (hW : segment ℝ x w ⊆ frontier (D.placed c i))
    (hne : ¬ SameRay ℝ (u-x) (v-x)) :
    SameRay ℝ (w-x) (u-x) ∨ SameRay ℝ (w-x) (v-x) := by
  let a (y : Plane) (hy : x≠y) := Alpha.straightSegmentArc x y hy
  have matchG (y : Plane) (hy : x≠y)
      (hY : segment ℝ x y ⊆ frontier (D.placed c i)) :
      SameGermAt x (a y hy) G.incoming ∨ SameGermAt x (a y hy) G.outgoing := by
    have hstart : (a y hy).start=x := by
      change x+(0:ℝ) • (y-x)=x
      simp
    apply Alpha.sameGerm_of_local_boundary G _ hstart
    refine ⟨1,by norm_num,?_⟩
    change (Alpha.straightSegmentArc x y hy).carrier ∩ _ ⊆ _
    rw [Alpha.straightSegmentArc_carrier]
    exact inter_subset_left.trans hY
  have pair (y z : Plane) (hy : x≠y) (hz : x≠z) (b : Arc)
      (hY : SameGermAt x (a y hy) b) (hZ : SameGermAt x (a z hz) b) :
      SameRay ℝ (y-x) (z-x) :=
    sameRay_of_rooted_segment_germ hy hz (Alpha.sameGermAt_trans hY (Alpha.sameGermAt_symm hZ))
  rcases matchG u hu hU with h | h
  · rcases matchG v hv hV with k | k
    · exact (hne (pair u v hu hv _ h k)).elim
    · rcases matchG w hw hW with l | l
      · exact Or.inl (pair w u hw hu _ l h)
      · exact Or.inr (pair w v hw hv _ l k)
  · rcases matchG v hv hV with k | k
    · rcases matchG w hw hW with l | l
      · exact Or.inr (pair w v hw hv _ l k)
      · exact Or.inl (pair w u hw hu _ l h)
    · exact (hne (pair u v hu hv _ h k)).elim

/-- A genuine nonflat pair of rays rules out a through segment in the
same actual Jordan boundary. This uses the two-germ topology rather
than a tangent line or an assumption about a finite partition. -/
theorem nonflat_rays_forbid_through {D : Three} {c : Placement} {x y z u v : Plane}
    {i : Fin 3} (G : BoundaryGerms D c x i)
    (hy : x≠y) (hz : x≠z) (hu : x≠u) (hv : x≠v)
    (hY : segment ℝ x y ⊆ frontier (D.placed c i))
    (hZ : segment ℝ x z ⊆ frontier (D.placed c i))
    (hUV : segment ℝ u v ⊆ frontier (D.placed c i))
    (hne : ¬ SameRay ℝ (y-x) (z-x)) (hflat : x∉segment ℝ y z)
    (hx : x∈segment ℝ u v) : False := by
  have hU := (convex_segment (𝕜 := ℝ) u v).segment_subset hx (left_mem_segment ℝ u v)
  have hV := (convex_segment (𝕜 := ℝ) u v).segment_subset hx (right_mem_segment ℝ u v)
  have hu0 : u-x ≠ 0 := sub_ne_zero.mpr hu.symm
  have hv0 : v-x ≠ 0 := sub_ne_zero.mpr hv.symm
  have hop : SameRay ℝ (-(u-x)) (v-x) := by
    rw [neg_sub]
    exact mem_segment_iff_sameRay.mp hx
  have hop' : SameRay ℝ (-(v-x)) (u-x) := by
    simpa only [neg_neg] using hop.neg.symm
  have hneq : ¬ SameRay ℝ (u-x) (v-x) := by
    intro h
    exact hu0 (eq_zero_of_sameRay_self_neg (ray_trans_nonzero h hop.symm hv0))
  have hneg : ¬ SameRay ℝ (-(y-x)) (z-x) := by
    rw [neg_sub]
    exact fun h => hflat (mem_segment_iff_sameRay.mpr h)
  rcases straight_ray_direction_choice G u v y hu hv hy (hU.trans hUV)
    (hV.trans hUV) hY hneq with h | h
  · rcases straight_ray_direction_choice G u v z hu hv hz (hU.trans hUV)
      (hV.trans hUV) hZ hneq with k | k
    · exact hne (ray_trans_nonzero h k.symm hu0)
    · exact hneg (ray_trans_nonzero (ray_trans_nonzero h.neg hop (neg_ne_zero.mpr hu0)) k.symm hv0)
  · rcases straight_ray_direction_choice G u v z hu hv hz (hU.trans hUV)
      (hV.trans hUV) hZ hneq with k | k
    · exact hneg (ray_trans_nonzero (ray_trans_nonzero h.neg hop' (neg_ne_zero.mpr hv0)) k.symm hu0)
    · exact hne (ray_trans_nonzero h k.symm hv0)

/-- Two selected extensions of actual nonflat rays must both end at the
root and have distinct carriers; hence they give the exact StraightCorner
predicate. -/
theorem straightCorner_of_selected_rays {D : Three} {I : Incidence D}
    {F : Skeleton I} (S : Beta.SkeletonCertificate F) (p : IntrinsicPoint D)
    {y z : Plane} (hy : p.point≠y) (hz : p.point≠z)
    (hne : ¬ SameRay ℝ (y-p.point) (z-p.point))
    (hflat : p.point∉segment ℝ y z)
    (a b : IntrinsicArc D) (ha : a∈F.selected) (hb : b∈F.selected)
    (hoa : a.owner=p.owner) (hob : b.owner=p.owner)
    (hA : segment ℝ p.point y ⊆ a.arc.carrier)
    (hB : segment ℝ p.point z ⊆ b.arc.carrier) : StraightCorner F p := by
  have hAb : segment ℝ p.point y ⊆ frontier (D.pieces p.owner) := by
    rw [← hoa]
    exact hA.trans a.boundary
  have hBb : segment ℝ p.point z ⊆ frontier (D.pieces p.owner) := by
    rw [← hob]
    exact hB.trans b.boundary
  obtain ⟨G⟩ := Alpha.boundaryGerms_exists (Alpha.actualBoundary .source p)
  have endpoint (d : IntrinsicArc D) (hd : d∈F.selected) (ho : d.owner=p.owner)
      (hroot : p.point∈d.arc.carrier) : p.point=d.arc.start ∨ p.point=d.arc.finish := by
    by_contra! hn
    have hst := (S.maximal d hd).1
    have hseg : segment ℝ d.arc.start d.arc.finish ⊆ frontier (D.pieces p.owner) := by
      rw [← hst,← ho]
      exact d.boundary
    rw [hst] at hroot
    exact nonflat_rays_forbid_through G hy hz hn.1 hn.2 hAb hBb hseg hne hflat hroot
  have hea := endpoint a ha hoa (hA (left_mem_segment ℝ _ _))
  have heb := endpoint b hb hob (hB (left_mem_segment ℝ _ _))
  refine ⟨a,ha,b,hb,hoa,hob,?_,hea,heb⟩
  intro he
  obtain ⟨w,hw,hseg⟩ := straight_endpoint_segment a.arc (S.maximal a ha).1 hea
  have hyw := hA (right_mem_segment ℝ _ _)
  have hzw := hB (right_mem_segment ℝ _ _)
  rw [hseg] at hyw
  rw [← he,hseg] at hzw
  exact hne (ray_trans_nonzero (rooted_member_sameRay hyw) (rooted_member_sameRay hzw).symm
    (sub_ne_zero.mpr hw.symm))

theorem straightCorner_of_marked_nonflat_rays {D : Three} {I : Incidence D}
    {F : Skeleton I} (S : Beta.SkeletonCertificate F) (p : IntrinsicPoint D)
    (hm : Beta.Marked I p) {y z : Plane} (hy : p.point≠y) (hz : p.point≠z)
    (hA : segment ℝ p.point y ⊆ frontier (D.pieces p.owner))
    (hB : segment ℝ p.point z ⊆ frontier (D.pieces p.owner))
    (hd : segment ℝ p.point y ∩ segment ℝ p.point z ⊆ {p.point})
    (hflat : p.point∉segment ℝ y z) : StraightCorner F p := by
  obtain ⟨a,ha,hoa,hsubA⟩ := marked_segment_has_selected_extension S p hm hy hA
  obtain ⟨b,hb,hob,hsubB⟩ := marked_segment_has_selected_extension S p hm hz hB
  exact straightCorner_of_selected_rays S p hy hz (not_sameRay_of_disjoint_rooted hy hz hd)
    hflat a b ha hb hoa hob hsubA hsubB

#print axioms nonflat_rays_forbid_through
#print axioms straightCorner_of_marked_nonflat_rays


/-- The actual physical carrier is the image under the owner's placement. -/
theorem arcPhysical_eq_image {D : Three} (c : Placement) (a : IntrinsicArc D) :
    Beta.arcPhysical c a = Beta.placementMotion D c a.owner '' a.arc.carrier := by
  cases c
  · change a.arc.carrier = id '' a.arc.carrier
    exact (Set.image_id _).symm
  · rfl

/-- At an ordinary contact, a selected ray has a selected continuation
on the other owner, by positive-length overlap, not just point saturation. -/
theorem selected_segment_ordinary_extension {D : Three} {I : Incidence D}
    {F : Skeleton I} (J : IncidenceGeometry I) (S : Beta.SkeletonCertificate F)
    {c : Placement} {p q : IntrinsicPoint D} (H : Ordinary I c p q)
    (a : IntrinsicArc D) (ha : a∈F.selected) (hoa : a.owner=p.owner)
    (y : Plane) (hy : p.point≠y) (hs : segment ℝ p.point y ⊆ a.arc.carrier) :
    ∃ z : Plane, p.point≠z ∧ z∈segment ℝ p.point y ∧
      ∃ b∈F.selected, b.owner=q.owner ∧
        segment ℝ q.point (Beta.ordinaryTransport D c p.owner q.owner z) ⊆ b.arc.carrier := by
  obtain ⟨U,hU,hpU,hchart⟩ := Beta.ordinary_chart_at J H
  obtain ⟨ρ,hρ,hball⟩ := Metric.isOpen_iff.mp hU p.point hpU
  obtain ⟨z,hz,hsub⟩ := Alpha.small_frontier_segment hy
    (Subset.rfl : segment ℝ p.point y ⊆ segment ℝ p.point y) hρ
  have hzseg := (hsub (right_mem_segment ℝ _ _)).1
  let g := Beta.ordinaryTransport D c p.owner q.owner
  have hg : g p.point = q.point := Beta.ordinaryTransport_point H
  have hmap : g '' segment ℝ p.point z = segment ℝ q.point (g z) := by
    rw [← hg]
    exact image_segment ℝ g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap _ _
  have hQ : segment ℝ q.point (g z) ⊆ frontier (D.pieces q.owner) := by
    rw [← hmap]
    rintro _ ⟨w,hw,rfl⟩
    have hwa : w∈a.arc.carrier := hs (hsub hw).1
    let t : IntrinsicPoint D := ⟨a.owner,w,a.boundary hwa⟩
    obtain ⟨s,hso,hsp,_⟩ := hchart t hoa (hball (hsub hw).2)
    change s.point = g w at hsp
    rw [← hsp,← hso]
    exact s.onBoundary
  obtain ⟨b,hob,hmb,hB⟩ := maximalStraight_extension D q.owner
    (fun he => hz (g.injective (hg.trans he))) hQ
  have hma := S.maximal a ha
  have him (w : Plane) (hw : w∈segment ℝ p.point z) :
      Beta.placementMotion D c p.owner w ∈ Beta.arcPhysical c a ∧
      Beta.placementMotion D c p.owner w ∈ Beta.arcPhysical c b := by
    rw [arcPhysical_eq_image,arcPhysical_eq_image,hoa,hob]
    refine ⟨⟨w,hs (hsub hw).1,rfl⟩,⟨g w,hB (by rw [← hmap]; exact mem_image_of_mem g hw),?_⟩⟩
    exact Beta.ordinaryTransport_actual D c p.owner q.owner w
  have hx := him p.point (left_mem_segment ℝ _ _)
  have hx' := him z (right_mem_segment ℝ _ _)
  have hov : Beta.StraightOverlap a b :=
    ⟨hma,hmb,by rw [hoa,hob]; exact H.1,c,_,_,
      fun he => hz ((Beta.placementMotion D c p.owner).injective he),
      hx.1,hx.2,hx'.1,hx'.2⟩
  obtain ⟨d,hd,hdm,hdpath⟩ := (S.selectedExact a hma).mp ⟨a,ha,rfl,rfl⟩
  obtain ⟨b',hb',hbb'⟩ := (S.selectedExact b hmb).mpr ⟨d,hd,hdm,hdpath.tail hov⟩
  exact ⟨z,hz,hzseg,b',hb',hbb'.1.symm.trans hob,by rw [← hbb'.2]; exact hB⟩

/-- Shrinking both actual rays preserves their nonflat directions. -/
theorem nonflat_shrink {x y z u v : Plane} (hu : x≠u) (hv : x≠v)
    (hU : u∈segment ℝ x y) (hV : v∈segment ℝ x z)
    (hd : segment ℝ x y ∩ segment ℝ x z ⊆ {x})
    (hflat : x∉segment ℝ y z) :
    (segment ℝ x u ∩ segment ℝ x v ⊆ {x}) ∧ x∉segment ℝ u v := by
  refine ⟨?_,?_⟩
  · intro w hw
    exact hd ⟨(convex_segment (𝕜 := ℝ) x y).segment_subset (left_mem_segment ℝ _ _) hU hw.1,
      (convex_segment (𝕜 := ℝ) x z).segment_subset (left_mem_segment ℝ _ _) hV hw.2⟩
  · intro h
    have h₁ := rooted_member_sameRay hU
    have h₂ := rooted_member_sameRay hV
    have h₃ : SameRay ℝ (-(u-x)) (v-x) := by
      rw [neg_sub]
      exact mem_segment_iff_sameRay.mp h
    have h₄ := ray_trans_nonzero h₁.neg.symm h₃ (neg_ne_zero.mpr (sub_ne_zero.mpr hu.symm))
    have h₅ := ray_trans_nonzero h₄ h₂ (sub_ne_zero.mpr hv.symm)
    rw [neg_sub] at h₅
    exact hflat (mem_segment_iff_sameRay.mpr h₅)

/-- Ordinary contact transfers the actual selected nonflat corner,
including selection of both maximal carriers. -/
theorem ordinary_straightCorner {D : Three} {I : Incidence D}
    {F : Skeleton I} (J : IncidenceGeometry I) (S : Beta.SkeletonCertificate F)
    {c : Placement} {p q : IntrinsicPoint D} (H : Ordinary I c p q)
    (hp : StraightCorner F p) : StraightCorner F q := by
  obtain ⟨y,z,hy,hz,_,_,hd,hflat,⟨a,ha,hoa,hA⟩,⟨b,hb,hob,hB⟩⟩ :=
    straightCorner_intrinsic_selected_rays S hp
  obtain ⟨u,hu,huy,a',ha',hoa',hA'⟩ :=
    selected_segment_ordinary_extension J S H a ha hoa y hy hA.ge
  obtain ⟨v,hv,hvz,b',hb',hob',hB'⟩ :=
    selected_segment_ordinary_extension J S H b hb hob z hz hB.ge
  obtain ⟨hsmall,hflat'⟩ := nonflat_shrink hu hv huy hvz hd hflat
  let g := Beta.ordinaryTransport D c p.owner q.owner
  have hg : g p.point = q.point := Beta.ordinaryTransport_point H
  have hgu : q.point ≠ g u := fun he => hu (g.injective (hg.trans he))
  have hgv : q.point ≠ g v := fun he => hv (g.injective (hg.trans he))
  have imageSeg (x y : Plane) : g '' segment ℝ x y = segment ℝ (g x) (g y) :=
    image_segment ℝ g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap x y
  have hd' : segment ℝ q.point (g u) ∩ segment ℝ q.point (g v) ⊆ {q.point} := by
    rw [← hg,← imageSeg,← imageSeg]
    rintro w ⟨⟨a,ha,he⟩,⟨b,hb,hf⟩⟩
    have hab := g.injective (he.trans hf.symm)
    subst b
    have he' : a=p.point := hsmall ⟨ha,hb⟩
    exact he.symm.trans (congrArg g he')
  have hflat'' : q.point∉segment ℝ (g u) (g v) := by
    rw [← hg,← imageSeg]
    rintro ⟨a,ha,he⟩
    exact hflat' ((g.injective he) ▸ ha)
  exact straightCorner_of_selected_rays S q hgu hgv
    (not_sameRay_of_disjoint_rooted hgu hgv hd') hflat''
    a' b' ha' hb' hoa' hob' hA' hB'

theorem ordinary_straightCorner_iff {D : Three} {I : Incidence D}
    {F : Skeleton I} (J : IncidenceGeometry I) (S : Beta.SkeletonCertificate F)
    {c : Placement} {p q : IntrinsicPoint D} (H : Ordinary I c p q) :
    StraightCorner F p ↔ StraightCorner F q :=
  ⟨ordinary_straightCorner J S H, ordinary_straightCorner J S (Beta.ordinary_symm H)⟩

#print axioms selected_segment_ordinary_extension
#print axioms ordinary_straightCorner_iff

end CurvedDudeney.Eta
