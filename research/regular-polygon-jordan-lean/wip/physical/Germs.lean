import CurvedJ3.StraightCarriers
import CurvedJ3.Physical
import Schoenflies.MatchedArc

/-! # A genuine straight-through germ has an ambient flat frontier

The initial local straightness conclusion is derived from an arbitrary Jordan
curve containing the *actual* closed segment. It is not a boundary regularity
hypothesis. -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Straight
open CurvedDudeney Set Function
open scoped Classical

private theorem arcOpen_dense (a : Arc) : a.carrier ⊆ closure (Beta.arcOpen a) := by
  have h := Alpha.arc_upstream a
  intro z hz
  by_cases hm : z ∈ ({a.start,a.finish} : Set Plane)
  · rcases mem_insert_iff.mp hm with rfl | hf
    · exact h.left_mem_closure_diff
    · rw [mem_singleton_iff] at hf
      exact hf ▸ h.right_mem_closure_diff
  · exact subset_closure (show z ∈ Beta.arcOpen a from ⟨hz,hm⟩)

/-- Any compact subarc of a Jordan circle has a relatively open interior
in that circle, even if the complement accumulates wildly at its endpoints. -/
theorem arcOpen_in_curve (a : Arc) {C : Set Plane} (hC : IsJordanCurve C)
    (hsub : a.carrier ⊆ C) : ∃ U : Set Plane, IsOpen U ∧ C ∩ U = Beta.arcOpen a := by
  have ha := Alpha.arc_upstream a
  have hp := hsub (Alpha.arc_start_mem a)
  have hq := hsub (Alpha.arc_finish_mem a)
  obtain ⟨A,B,hA,hB,hU,hI⟩ := (Alpha.jordanCurve_iff_upstream.mp hC).two_arcs hp hq
    (Alpha.arc_start_ne_finish a)
  let E : Set Plane := {a.start,a.finish}
  have hW : Beta.arcOpen a ⊆ A ∪ B := fun _ hz => hU.ge (hsub hz.1)
  have hdis : Disjoint (Beta.arcOpen a) (A ∩ B) :=
    disjoint_left.mpr fun _ hz hz' => hz.2 (hI.le hz')
  have use_side (K D : Set Plane) (hK : Schoenflies.IsArcBetween K a.start a.finish)
      (hD : IsClosed D) (hc : K ∪ D = C) (hi : K ∩ D = E)
      (hh : Beta.arcOpen a ⊆ K) : ∃ U : Set Plane, IsOpen U ∧ C ∩ U = Beta.arcOpen a := by
    have hKsub : a.carrier ⊆ K := (arcOpen_dense a).trans (closure_minimal hh hK.isArc.isClosed)
    have heq : a.carrier = K := ha.eq_of_subset_arc hK hK hKsub subset_rfl
    refine ⟨Dᶜ,hD.isOpen_compl,?_⟩
    ext z
    change (z ∈ C ∧ z ∉ D) ↔ z ∈ a.carrier ∧ z ∉ E
    constructor
    · rintro ⟨hz,hn⟩
      exact ⟨heq.ge ((hc.ge hz).resolve_right hn),fun h => hn (hi.ge h).2⟩
    · rintro ⟨hz,hn⟩
      exact ⟨hsub hz,fun hd => hn (hi.le ⟨heq.le hz,hd⟩)⟩
  rcases side_of_closed hA.isArc.isClosed hB.isArc.isClosed ha.isConnected_diff hW hdis with hh|hh
  · exact use_side A B hA hB.isArc.isClosed hU hI hh
  · exact use_side B A hB hA.isArc.isClosed ((union_comm B A).trans hU)
      ((inter_comm B A).trans hI) hh

/-- The straight-through predicate is purely intrinsic actual segment
membership, with a strictly interior occurrence. -/
def Through (C : Set Plane) (x : Plane) : Prop :=
  ∃ p q : Plane, p ≠ q ∧ segment ℝ p q ⊆ C ∧
    x ∈ segment ℝ p q ∧ x ≠ p ∧ x ≠ q

/-- In a genuine ambient neighborhood of a straight-through occurrence, all
points of the Jordan frontier lie on the same Euclidean line. -/
theorem through_axis {C : Set Plane} (hC : IsJordanCurve C) {x : Plane} (H : Through C x) :
    ∃ U : Set Plane, IsOpen U ∧ x ∈ U ∧ ∃ v : Plane, v ≠ 0 ∧
      ∀ z ∈ C ∩ U, Schoenflies.Plane.det v (z - x) = 0 := by
  obtain ⟨p,q,hpq,hsub,hx,hxp,hxq⟩ := H
  let a := Beta.segmentArc p q hpq
  have hC' : a.carrier = segment ℝ p q := Beta.segmentArc_carrier _ _ _
  have he : a.start = p := Beta.segmentArc_start _ _ _
  have hf : a.finish = q := Beta.segmentArc_finish _ _ _
  obtain ⟨U,hU,hA⟩ := arcOpen_in_curve a hC (hC'.le.trans hsub)
  have hxo : x ∈ Beta.arcOpen a := by
    refine ⟨hC'.ge hx,?_⟩
    rw [he,hf]
    simpa only [mem_insert_iff,mem_singleton_iff,not_or] using And.intro hxp hxq
  refine ⟨U,hU,(hA.ge hxo).2,q-p,sub_ne_zero.mpr hpq.symm,?_⟩
  intro z hz
  have hz' := hC'.le (hA.le hz).1
  rw [segment_eq_image_lineMap] at hx hz'
  obtain ⟨s,_,hs⟩ := hx
  obtain ⟨t,_,ht⟩ := hz'
  apply (Schoenflies.Plane.det_eq_zero_iff_smul _ _ (sub_ne_zero.mpr hpq.symm)).2
  exact ⟨t-s,by rw [← ht,← hs,AffineMap.lineMap_apply_module',AffineMap.lineMap_apply_module',sub_smul]; abel⟩

#print axioms arcOpen_in_curve
#print axioms through_axis
/-- A straight-through boundary occurrence of a subset of a convex host
cannot be an extreme vertex of that host. Convexity is not even needed
for this formulation of extremality. -/
theorem through_not_extreme {C X : Set Plane} (hCX : C ⊆ X) {x : Plane}
    (h : Through C x) : x ∉ X.extremePoints ℝ := by
  obtain ⟨p,q,_,hs,hx,hxp,hxq⟩ := h
  intro he
  exact hxp (he.2 (hCX (hs (left_mem_segment ℝ p q)))
    (hCX (hs (right_mem_segment ℝ p q)))
    (mem_openSegment_of_ne_left_right hxp.symm hxq.symm hx)).symm

private theorem step_into {U : Set Plane} (hU : IsOpen U) {x : Plane} (hx : x ∈ U)
    (v : Plane) : ∃ t : ℝ, 0 < t ∧ x + t • v ∈ U := by
  let g := fun t : ℝ => x + t • v
  have hc : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : (0 : ℝ) ∈ g ⁻¹' U := by simpa only [mem_preimage,g,zero_smul,add_zero] using hx
  obtain ⟨δ,hδ,hs⟩ := Metric.isOpen_iff.mp (hU.preimage hc) 0 h0
  refine ⟨δ/2,half_pos hδ,hs ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hδ)]
  exact half_lt_self hδ

private theorem open_off_level {U : Set Plane} (hU : IsOpen U) (hm : U.Nonempty)
    (f : Plane →ₗ[ℝ] ℝ) {v : Plane} (hv : 0 < f v) (c : ℝ) :
    ∃ z ∈ U, f z ≠ c := by
  obtain ⟨z,hz⟩ := hm
  by_cases he : f z = c
  · obtain ⟨t,ht,hz'⟩ := step_into hU hz v
    refine ⟨_,hz',?_⟩
    rw [map_add,map_smul,he,smul_eq_mul]
    linarith [mul_pos ht hv]
  · exact ⟨z,hz,he⟩

/-- The positive side is actually inside, the negative side is actually
outside. Nothing about the shape of other germs is assumed. -/
def HalfGerm (K : Set Plane) (x : Plane) : Prop :=
  ∃ f : Plane →ₗ[ℝ] ℝ, (∃ v : Plane, 0 < f v) ∧ ∃ r > (0:ℝ),
    ∀ z ∈ Metric.ball x r, (f x < f z → z ∈ interior K) ∧ (f z < f x → z ∉ K)

/-- On a straight-through occurrence of a Jordan disk, the disk fills an
entire one-sided open half-ball. This works for any nonrectifiable disk. -/
theorem half_germ_of_through {K : Set Plane} (hK : IsJordanPiece K) {x : Plane}
    (hx : Through (frontier K) x) : HalfGerm K x := by
  have ht := Alpha.jordanPieceTopology _ hK
  obtain ⟨U,hU,hxU,v,hv,hline⟩ := through_axis ht.2.2.2.2 hx
  let f : Plane →ₗ[ℝ] ℝ := {
    toFun := Schoenflies.Plane.det v
    map_add' := Schoenflies.Plane.det_add_right v
    map_smul' := fun t w => Schoenflies.Plane.det_smul_right t v w }
  let w := Schoenflies.Plane.perp v
  have hw : 0 < f w := by
    change 0 < Schoenflies.Plane.det v (Schoenflies.Plane.perp v)
    rw [Schoenflies.Plane.det_perp_self]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hc := ht.1.isClosed
  have hf : x ∈ frontier K := by
    obtain ⟨_,_,_,hsub,hx',_,_⟩ := hx
    exact hsub hx'
  obtain ⟨r,hr,hBU⟩ := Metric.isOpen_iff.mp hU x hxU
  let D := Metric.ball x r
  let P := D ∩ {z | f x < f z}
  let N := D ∩ {z | f z < f x}
  have cls (V : Set Plane) (hV : IsPreconnected V) (hs : V ⊆ D)
      (ho : ∀ z ∈ V, f z ≠ f x) : V ⊆ interior K ∨ V ⊆ Kᶜ := by
    apply hV.subset_or_subset isOpen_interior hc.isOpen_compl
      (disjoint_left.mpr fun _ hi hn => hn (interior_subset hi))
    intro z hz
    by_cases hzK : z ∈ K
    · left
      by_contra hnot
      have hfr : z ∈ frontier K := ⟨subset_closure hzK,hnot⟩
      have he : f (z-x) = 0 := hline z ⟨hfr,hBU (hs hz)⟩
      exact ho z hz (sub_eq_zero.mp (by simpa only [map_sub] using he))
    · exact Or.inr hzK
  have hP := cls P ((convex_ball x r).inter (convex_halfSpace_gt f.isLinear (f x))).isPreconnected
    inter_subset_left (fun _ hz => hz.2.ne')
  have hN := cls N ((convex_ball x r).inter (convex_halfSpace_lt f.isLinear (f x))).isPreconnected
    inter_subset_left (fun _ hz => hz.2.ne)
  have hi : x ∈ closure (interior K) := ht.2.2.2.1.ge (hc.closure_eq.le hf.1)
  have ho : x ∈ closure Kᶜ := (frontier_eq_closure_inter_closure.le hf).2
  have hD : IsOpen D := Metric.isOpen_ball
  have hxD : x ∈ D := Metric.mem_ball_self hr
  obtain ⟨zi,⟨ziD,ziK⟩,ziN⟩ := open_off_level (hD.inter isOpen_interior)
    (mem_closure_iff.mp hi D hD hxD) f hw (f x)
  obtain ⟨zo,⟨zoD,zoK⟩,zoN⟩ := open_off_level (hD.inter hc.isOpen_compl)
    (mem_closure_iff.mp ho D hD hxD) f hw (f x)
  rcases hP with hp | hp <;> rcases hN with hn | hn
  · rcases lt_or_gt_of_ne zoN with hl | hg
    · exact (zoK (interior_subset (hn ⟨zoD,hl⟩))).elim
    · exact (zoK (interior_subset (hp ⟨zoD,hg⟩))).elim
  · exact ⟨f,⟨w,hw⟩,r,hr,fun _ hz => ⟨fun hg => hp ⟨hz,hg⟩,fun hl => hn ⟨hz,hl⟩⟩⟩
  · refine ⟨-f,⟨-w,by simpa using hw⟩,r,hr,?_⟩
    intro z hz
    exact ⟨fun hg => hn ⟨hz,neg_lt_neg_iff.mp hg⟩,fun hl => hp ⟨hz,neg_lt_neg_iff.mp hl⟩⟩
  · rcases lt_or_gt_of_ne ziN with hl | hg
    · exact (hn ⟨ziD,hl⟩ (interior_subset ziK)).elim
    · exact (hp ⟨ziD,hg⟩ (interior_subset ziK)).elim

/-- Disjoint open hemispheres are opposite. This short separation proof
uses no dimension-specific trigonometry. -/
private theorem antipodal (f g : Plane →ₗ[ℝ] ℝ) {w : Plane} (hw : 0 < g w)
    (no : ∀ v : Plane, 0 < f v → 0 < g v → False) (v : Plane) (hf : f v < 0) :
    0 < g v := by
  by_contra hn
  have hg : g v ≤ 0 := le_of_not_gt hn
  rcases hg.lt_or_eq with hlt | he
  · exact no (-v) (by simpa using hf) (by simpa using hlt)
  · let a := (1+|f w|)/(-f v)
    have hh : a * (-f v) = 1 + |f w| := div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hf))
    apply no (w + a • (-v))
    · rw [map_add,map_smul,map_neg,smul_eq_mul,hh]
      linarith [neg_abs_le (f w)]
    · simpa [he] using hw

theorem no_two_through_with_third {k : ℕ} {X : Set Plane} {P : Fin k → Set Plane}
    (h : Physical.Partition X P) {x : Plane} {i j l : Fin k} (hij : i ≠ j)
    (hil : i ≠ l) (hjl : j ≠ l) (hl : x ∈ P l)
    (Hi : Through (frontier (P i)) x) (Hj : Through (frontier (P j)) x) : False := by
  obtain ⟨f,⟨v,hv⟩,r,hr,hf⟩ := half_germ_of_through (h.jordan i) Hi
  obtain ⟨g,⟨w,hw⟩,s,hs,hg⟩ := half_germ_of_through (h.jordan j) Hj
  let D := Metric.ball x (min r s)
  have ho : IsOpen D := Metric.isOpen_ball
  have hxD : x ∈ D := Metric.mem_ball_self (lt_min hr hs)
  have Di : D ⊆ Metric.ball x r := Metric.ball_subset_ball (min_le_left _ _)
  have Dj : D ⊆ Metric.ball x s := Metric.ball_subset_ball (min_le_right _ _)
  have no (u : Plane) (hu : 0 < f u) (hu' : 0 < g u) : False := by
    obtain ⟨t,ht,hD⟩ := step_into ho hxD u
    have hz : f x < f (x+t•u) := by simpa only [map_add,map_smul,smul_eq_mul,lt_add_iff_pos_right] using mul_pos ht hu
    have hz' : g x < g (x+t•u) := by simpa only [map_add,map_smul,smul_eq_mul,lt_add_iff_pos_right] using mul_pos ht hu'
    exact disjoint_left.mp (h.disj hij) ((hf _ (Di hD)).1 hz) ((hg _ (Dj hD)).1 hz')
  have hcl : x ∈ closure (interior (P l)) := (Alpha.jordanPieceTopology _ (h.jordan l)).2.2.2.1.ge hl
  obtain ⟨z,⟨hzD,hzl⟩,hne⟩ := open_off_level (ho.inter isOpen_interior)
    (mem_closure_iff.mp hcl D ho hxD) f hv (f x)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hneg : f (z-x) < 0 := by simpa only [map_sub,sub_neg] using hlt
    have hp := antipodal f g hw no (z-x) hneg
    have hpos : g x < g z := by simpa only [map_sub,sub_pos] using hp
    exact disjoint_left.mp (h.disj hjl) ((hg _ (Dj hzD)).1 hpos) hzl
  · exact disjoint_left.mp (h.disj hil) ((hf _ (Di hzD)).1 hgt) hzl

/-- At any boundary of any convex host, if another material is present,
no real straight-through carrier is possible. We do not ask whether the
host boundary here is a flat side, a smooth arc, or a polygonal corner. -/
theorem no_through_rim_contact {k : ℕ} {X : Set Plane} {P : Fin k → Set Plane}
    (h : Physical.Partition X P) (hc : Convex ℝ X) {x : Plane} (hx : x ∈ frontier X)
    {i j : Fin k} (hij : i ≠ j) (hj : x ∈ P j)
    (H : Through (frontier (P i)) x) : False := by
  obtain ⟨f,⟨v,hv⟩,r,hr,hf⟩ := half_germ_of_through (h.jordan i) H
  let D := Metric.ball x r
  have hD : IsOpen D := Metric.isOpen_ball
  have hxD : x ∈ D := Metric.mem_ball_self hr
  have hcl : x ∈ closure (interior (P j)) := (Alpha.jordanPieceTopology _ (h.jordan j)).2.2.2.1.ge hj
  obtain ⟨z,⟨hzD,hzj⟩,hne⟩ := open_off_level (hD.inter isOpen_interior)
    (mem_closure_iff.mp hcl D hD hxD) f hv (f x)
  have hl : f z < f x := lt_of_not_ge (fun hge => disjoint_left.mp (h.disj hij)
    ((hf z hzD).1 (lt_of_le_of_ne hge hne.symm)) hzj)
  obtain ⟨t,ht,hyD⟩ := step_into hD hxD (x-z)
  let y := x + t • (x-z)
  have hy : f x < f y := by
    change f x < f (x+t•(x-z))
    rw [map_add,map_smul,map_sub,smul_eq_mul,lt_add_iff_pos_right]
    exact mul_pos ht (sub_pos.mpr hl)
  have hyX := interior_mono (h.subset_host i) ((hf y hyD).1 hy)
  have hzX := interior_mono (h.subset_host j) hzj
  apply hx.2
  apply hc.interior.segment_subset hzX hyX
  rw [segment_eq_image_lineMap]
  have ht' : (0:ℝ) < 1+t := by linarith
  refine ⟨1/(1+t),⟨by positivity,(div_le_one ht').mpr (by linarith)⟩,?_⟩
  have hyz : y-z = (1+t) • (x-z) := by dsimp [y]; rw [add_smul,one_smul]; abel
  rw [AffineMap.lineMap_apply_module',hyz,smul_smul,div_mul_cancel₀ _ ht'.ne',one_smul]
  abel

#print axioms through_not_extreme
#print axioms half_germ_of_through
#print axioms no_two_through_with_third
#print axioms no_through_rim_contact

end RegularPolygonJordan.Straight
