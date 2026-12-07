import CurvedDudeney.Eta.EnumerationFree.StraightCorners
import CurvedDudeney.ArcPacking

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Eta
open Set

theorem segment_parameter_distance (x y : Plane) (s t : ℝ) :
    dist (x+s • (y-x)) (x+t • (y-x)) = |s-t| * dist y x := by
  rw [dist_eq_norm]
  have he : (x+s • (y-x))-(x+t • (y-x)) = (s-t) • (y-x) := by
    rw [sub_smul]
    abel
  rw [he,norm_smul,Real.norm_eq_abs,← dist_eq_norm]

/-- If one nondegenerate segment is included in another, equality of
lengths forces equality of the carriers, irrespective of parametrization. -/
theorem segment_eq_of_containment_length {a b u v : Plane}
    (hab : a ≠ b) (hsub : segment ℝ a b ⊆ segment ℝ u v)
    (hlen : dist u v ≤ dist a b) : segment ℝ a b = segment ℝ u v := by
  have ha := hsub (left_mem_segment ℝ a b)
  have hb := hsub (right_mem_segment ℝ a b)
  rw [segment_eq_image'] at ha hb
  obtain ⟨s,hs,he⟩ := ha
  obtain ⟨t,ht,hf⟩ := hb
  have hd : dist a b = |s-t|*dist v u := by
    rw [← he,← hf,segment_parameter_distance]
  have huv : 0 < dist v u := by
    by_contra! H
    have h0 : dist v u = 0 := le_antisymm H dist_nonneg
    rw [h0,mul_zero] at hd
    exact hab (dist_eq_zero.mp hd)
  have hlength : dist v u ≤ dist a b := by rwa [dist_comm v u]
  have hst : 1 ≤ |s-t| := by
    by_contra! H
    have hlt := mul_lt_mul_of_pos_right H huv
    rw [one_mul,← hd] at hlt
    exact (not_lt_of_ge hlength) hlt
  by_cases h : 0 ≤ s-t
  · rw [abs_of_nonneg h] at hst
    have hs1 : s=1 := by linarith [hs.2,ht.1]
    have ht0 : t=0 := by linarith [hs.2,ht.1]
    have hae : a=v := by rw [← he,hs1,one_smul]; abel
    have hbe : b=u := by rw [← hf,ht0,zero_smul,add_zero]
    rw [hae,hbe,segment_symm ℝ v u]
  · rw [abs_of_neg (lt_of_not_ge h)] at hst
    have hs0 : s=0 := by linarith [hs.1,ht.2]
    have ht1 : t=1 := by linarith [hs.1,ht.2]
    have hae : a=u := by rw [← he,hs0,zero_smul,add_zero]
    have hbe : b=v := by rw [← hf,ht1,one_smul]; abel
    rw [hae,hbe]

/-- A maximal straight extension exists in every compact set containing
a nondegenerate straight segment. Maximize length over actual endpoints
and two segment parameters; no enumeration or finite-boundary assumption. -/
theorem compact_segment_maximal_extension {C : Set Plane} (hC : IsCompact C)
    {x y : Plane} (hxy : x ≠ y) (hseg : segment ℝ x y ⊆ C) :
    ∃ u v : Plane, u ≠ v ∧ segment ℝ x y ⊆ segment ℝ u v ∧
      segment ℝ u v ⊆ C ∧
      ∀ a b : Plane, segment ℝ u v ⊆ segment ℝ a b →
        segment ℝ a b ⊆ C → segment ℝ u v = segment ℝ a b := by
  let P := (Plane × Plane) × (ℝ × ℝ)
  let f (w : P) (t : ℝ) : Plane := w.1.1+t • (w.1.2-w.1.1)
  let U : Set P := (C ×ˢ C) ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
  let A : Set P := {w | f w w.2.1=x}
  let B : Set P := {w | f w w.2.2=y}
  let Q : Set P := ⋂ t : ↥(Icc (0:ℝ) 1), {w | f w t∈C}
  let K : Set P := U ∩ (A ∩ (B ∩ Q))
  have hU : IsCompact U := (hC.prod hC).prod (isCompact_Icc.prod isCompact_Icc)
  have hA : IsClosed A := isClosed_eq (by unfold f; fun_prop) continuous_const
  have hB : IsClosed B := isClosed_eq (by unfold f; fun_prop) continuous_const
  have hQ : IsClosed Q := isClosed_iInter fun t =>
    hC.isClosed.preimage (by unfold f; fun_prop)
  have hK : IsCompact K := hU.of_isClosed_subset
    (hU.isClosed.inter (hA.inter (hB.inter hQ))) inter_subset_left
  have pack (a b : Plane) (s t : ℝ) (hs : s∈Icc (0:ℝ) 1)
      (ht : t∈Icc (0:ℝ) 1) (ha : a+s • (b-a)=x) (hb : a+t • (b-a)=y)
      (hsub : segment ℝ a b ⊆ C) : (((a,b),(s,t)) : P)∈K := by
    refine ⟨⟨⟨hsub (left_mem_segment ℝ _ _),hsub (right_mem_segment ℝ _ _)⟩,hs,ht⟩,
      ha,hb,?_⟩
    apply mem_iInter.mpr
    intro r
    apply hsub
    rw [segment_eq_image']
    exact ⟨r,r.property,rfl⟩
  have hne : K.Nonempty :=
    ⟨((x,y),(0,1)),pack x y 0 1 (by constructor <;> norm_num)
      (by constructor <;> norm_num) (by simp) (by rw [one_smul]; abel) hseg⟩
  let len (w : P) := dist w.1.1 w.1.2
  have hlen : Continuous len := by unfold len; fun_prop
  obtain ⟨w,hw,hm⟩ := hK.exists_isMaxOn hne hlen.continuousOn
  let u := w.1.1
  let v := w.1.2
  have hxc : x∈segment ℝ u v := by
    rw [segment_eq_image']
    exact ⟨w.2.1,hw.1.2.1,hw.2.1⟩
  have hyc : y∈segment ℝ u v := by
    rw [segment_eq_image']
    exact ⟨w.2.2,hw.1.2.2,hw.2.2.1⟩
  have hcontained : segment ℝ x y ⊆ segment ℝ u v :=
    (convex_segment (𝕜 := ℝ) u v).segment_subset hxc hyc
  have hcarrier : segment ℝ u v ⊆ C := by
    intro z hz
    rw [segment_eq_image'] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    exact mem_iInter.mp hw.2.2.2 ⟨t,ht⟩
  have huv : u ≠ v := by
    intro he
    rw [he,segment_same] at hxc hyc
    exact hxy (hxc.trans hyc.symm)
  refine ⟨u,v,huv,hcontained,hcarrier,?_⟩
  intro a b hab habC
  have ha := hab hxc
  have hb := hab hyc
  rw [segment_eq_image'] at ha hb
  obtain ⟨s,hs,he⟩ := ha
  obtain ⟨t,ht,hf⟩ := hb
  have hw' := pack a b s t hs ht he hf habC
  have hlen' : dist a b ≤ dist u v := hm hw'
  exact segment_eq_of_containment_length huv hab hlen'

/-- Every actual straight segment on an intrinsic Jordan boundary
extends to a maximal intrinsic straight arc. -/
theorem maximalStraight_extension (D : Three) (i : Fin 3) {x y : Plane}
    (hxy : x ≠ y) (hs : segment ℝ x y ⊆ frontier (D.pieces i)) :
    ∃ a : IntrinsicArc D, a.owner=i ∧ Beta.MaximalStraight a ∧
      segment ℝ x y ⊆ a.arc.carrier := by
  obtain ⟨u,v,huv,hsub,hB,hm⟩ :=
    compact_segment_maximal_extension (Beta.piece_frontier_compact D i) hxy hs
  let a := Alpha.straightSegmentArc u v huv
  have hc : a.carrier=segment ℝ u v := Alpha.straightSegmentArc_carrier u v huv
  let A : IntrinsicArc D := ⟨i,a,by rw [hc]; exact hB⟩
  refine ⟨A,rfl,⟨Alpha.straightSegmentArc_straight u v huv,?_⟩,?_⟩
  · intro b hb hbst hinc
    change b.owner=i at hb
    change a.carrier ⊆ b.arc.carrier at hinc
    change a.carrier = b.arc.carrier
    rw [hc,hbst] at hinc
    rw [hc,hbst]
    apply hm _ _ hinc
    rw [← hbst,← hb]
    exact b.boundary
  · change segment ℝ x y ⊆ a.carrier
    rw [hc]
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

#print axioms compact_segment_maximal_extension
#print axioms maximalStraight_extension
#print axioms marked_segment_has_selected_extension

end CurvedDudeney.Eta
