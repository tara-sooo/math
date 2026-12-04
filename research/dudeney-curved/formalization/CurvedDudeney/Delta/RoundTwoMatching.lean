import CurvedDudeney.Delta.RoundTwoBoundary
import CurvedDudeney.Alpha.Small

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Delta
open Set

/-- Each source vertex is on the actual outer boundary. The explicit
vertical perturbation excludes an interior ball even at the apex. -/
theorem triangleCorner_frontier (i : Fin 3) :
    Alpha.triangleCorner i ∈ frontier triangle := by
  refine ⟨subset_closure (Alpha.triangleCorner_mem i),?_⟩
  intro hi
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  let t : ℝ := if i = 2 then r/2 else -(r/2)
  let y := Schoenflies.Plane.mk (Alpha.triangleCorner i 0) (Alpha.triangleCorner i 1+t)
  have hd : dist y (Alpha.triangleCorner i) ^ 2 = t^2 := by
    rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    simp only [y,PiLp.sub_apply,Schoenflies.Plane.mk_zero,Schoenflies.Plane.mk_one]
    ring
  have ht : t^2 = (r/2)^2 := by
    unfold t
    split_ifs <;> ring
  have hb : y ∈ Metric.ball (Alpha.triangleCorner i) r := by
    change dist y (Alpha.triangleCorner i) < r
    by_contra h
    have hge := le_of_not_gt h
    have hmul := mul_nonneg (sub_nonneg.mpr hge)
      (show 0 ≤ dist y (Alpha.triangleCorner i) + r from add_nonneg dist_nonneg hr.le)
    nlinarith only [hd,ht,hmul, sq_pos_of_pos hr]
  have hy := hball hb
  change 0 ≤ y 1 ∧ y 1 ≤ Real.sqrt 3 * y 0 ∧
    y 1 ≤ Real.sqrt 3 * (2-y 0) at hy
  fin_cases i
  · have h := hy.1
    change 0 ≤ (Alpha.triangleCorner 0) 1 + t at h
    norm_num [Alpha.triangleCorner,t] at h
    linarith
  · have h := hy.1
    change 0 ≤ (Alpha.triangleCorner 1) 1 + t at h
    norm_num [Alpha.triangleCorner,t] at h
    linarith
  · have h := hy.2.1
    change (Alpha.triangleCorner 2) 1 + t ≤ Real.sqrt 3 * (Alpha.triangleCorner 2) 0 at h
    norm_num [Alpha.triangleCorner,t] at h
    linarith

/-- The diameter exclusion in the audited source forces one triangle
corner per owner, using exact coverage and finiteness of the owner set. -/
theorem source_corner_each_owner (D : Three) (i : Fin 3) :
    ∃ j : Fin 3, Alpha.triangleCorner j ∈ frontier (D.pieces i) := by
  classical
  have h : ∀ j : Fin 3, ∃ p : Fin 3, Alpha.triangleCorner j ∈ D.pieces p := by
    intro j
    have hmem : Alpha.triangleCorner j ∈ ⋃ p, D.pieces p := by
      rw [D.sourceCover]
      exact Alpha.triangleCorner_mem j
    exact mem_iUnion.mp hmem
  choose owner ho using h
  have hinj : Function.Injective owner := by
    intro a b he
    by_contra hne
    exact Alpha.distinct_corners_distinct_owners D hne (ho a) (he.symm ▸ ho b)
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective hinj i
  have hjmem : Alpha.triangleCorner j ∈ D.pieces i := hj ▸ ho j
  refine ⟨j,subset_closure hjmem,?_⟩
  intro hi
  have hsub : D.pieces i ⊆ triangle := by
    intro x hx
    rw [← D.sourceCover]
    exact mem_iUnion.mpr ⟨i,hx⟩
  exact (triangleCorner_frontier j).2 (interior_mono hsub hi)

/-- Every owner has a selected straight carrier, because it contains a
source triangle corner and the certified skeleton covers outer boundary.
Its two distinct endpoints are already in the saturated cut set. -/
theorem actual_owner_cutpoints {D : Three} {I : Incidence D} {F : Skeleton I}
    (S : Beta.SkeletonCertificate F) (i : Fin 3) :
    ∃ p q : Plane, p ∈ frontier (D.pieces i) ∧ q ∈ frontier (D.pieces i) ∧
      p ≠ q ∧ p ∈ finiteCutpoints F i ∧ q ∈ finiteCutpoints F i := by
  obtain ⟨j,hj⟩ := source_corner_each_owner D i
  let p : IntrinsicPoint D := ⟨i,Alpha.triangleCorner j,hj⟩
  have hselected := S.outerCovered .source p (triangleCorner_frontier j)
  obtain ⟨a,ha,hoi,_⟩ := hselected
  have ho : a.owner = i := hoi
  have hs : a.arc.start ∈ frontier (D.pieces i) := by
    rw [← ho]
    exact a.boundary ⟨paramZero,rfl⟩
  have hf : a.arc.finish ∈ frontier (D.pieces i) := by
    rw [← ho]
    exact a.boundary ⟨paramOne,rfl⟩
  exact ⟨a.arc.start,a.arc.finish,hs,hf,Alpha.arc_start_ne_finish a.arc,
    Or.inr ⟨a,ha,ho,Or.inl rfl⟩,Or.inr ⟨a,ha,ho,Or.inr rfl⟩⟩

/-- Finite actual intrinsic frontier partition without extra anchor
assumptions. The selected-vs-residual interval classification remains. -/
theorem finite_intrinsic_boundary_all {D : Three} {I : Incidence D} {F : Skeleton I}
    (S : Beta.SkeletonCertificate F) (hf : FiniteResidual F) (i : Fin 3) :
    ∃ n : ℕ, ∃ arcs : Fin n → IntrinsicArc D,
      (∀ j, (arcs j).owner = i) ∧
      (∀ x ∈ frontier (D.pieces i), ∃ j, x ∈ (arcs j).arc.carrier) ∧
      (∀ j k, j ≠ k → Disjoint (Beta.arcOpen (arcs j).arc) (arcs k).arc.carrier) ∧
      (∀ j, Disjoint (Beta.arcOpen (arcs j).arc) (finiteCutpoints F i)) := by
  obtain ⟨p,q,hp,hq,hne,hpM,hqM⟩ := actual_owner_cutpoints S i
  exact finite_intrinsic_boundary F hf i p q hp hq hne hpM hqM

/-- The upstream interval-parametrization convention, used only on the
closed unit interval. -/
def arcExtension (a : Arc) (t : ℝ) : Plane := by
  classical
  exact if h : t ∈ unitInterval.I then a.point ⟨t,h⟩ else 0

theorem arcExtension_eq (a : Arc) (t : ℝ) (h : t ∈ unitInterval.I) :
    arcExtension a t = a.point ⟨t,h⟩ := dif_pos h

theorem arcExtension_continuousOn (a : Arc) : ContinuousOn (arcExtension a) unitInterval.I := by
  rw [continuousOn_iff_continuous_restrict]
  have h : Set.restrict unitInterval.I (arcExtension a) = a.point := by
    funext t
    exact arcExtension_eq a t.val t.property
  rw [h]
  exact a.continuous

theorem arcExtension_injOn (a : Arc) : InjOn (arcExtension a) unitInterval.I := by
  intro x hx y hy he
  rw [arcExtension_eq a x hx,arcExtension_eq a y hy] at he
  exact congrArg Subtype.val (a.injective he)

theorem arcExtension_image (a : Arc) : arcExtension a '' unitInterval.I = a.carrier := by
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨⟨t,ht⟩,(arcExtension_eq a t ht).symm⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t.val,t.property,arcExtension_eq a t.val t.property⟩

/-- Actual whole carrier equality and matching start determine the
monotone transfer of parameters. No ordered matching is assumed. -/
theorem whole_match_orderIso (a b : Arc) (g : Plane ≃ᵢ Plane)
    (hmatch : g '' a.carrier = b.carrier) (hstart : g a.start = b.start) :
    ∃ E : ArcParameter ≃o ArcParameter,
      (∀ t, g (a.point t) = b.point (E t)) ∧
      E paramZero = paramZero ∧ E paramOne = paramOne := by
  let H : Schoenflies.ArcMatch (arcExtension a) (arcExtension b) g :=
    ⟨arcExtension_continuousOn a,arcExtension_injOn a,
      arcExtension_continuousOn b,arcExtension_injOn b,
      g.continuous.continuousOn,g.injective.injOn,by
        rw [arcExtension_image,arcExtension_image]
        exact hmatch⟩
  have h0 : g (arcExtension a 0) = arcExtension b 0 := by
    rw [arcExtension_eq a 0 paramZero.property,arcExtension_eq b 0 paramZero.property]
    exact hstart
  let f : ArcParameter → ArcParameter := fun t =>
    ⟨Schoenflies.transferParam (arcExtension a) (arcExtension b) g t.val,
      H.param_mem_I t.property⟩
  have hmono : StrictMono f := by
    intro x y hxy
    exact H.strictMonoOn_param h0 x.property y.property hxy
  have hsurj : Function.Surjective f := by
    intro t
    obtain ⟨x,hx,he⟩ := H.surjOn_param t.property
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  let E := OrderIso.ofSurjective (OrderEmbedding.ofStrictMono f hmono) hsurj
  refine ⟨E,?_,?_,?_⟩
  · intro t
    have he := H.apply_param t.property
    change arcExtension b (f t).val = g (arcExtension a t.val) at he
    rw [arcExtension_eq b _ (f t).property,arcExtension_eq a _ t.property] at he
    exact he.symm
  · apply Subtype.ext
    change Schoenflies.transferParam (arcExtension a) (arcExtension b) g 0 = 0
    exact H.param_zero h0
  · apply Subtype.ext
    change Schoenflies.transferParam (arcExtension a) (arcExtension b) g 1 = 1
    exact H.param_one h0

theorem firstExit_whole_match (a b : Arc) (r : ℝ) (g : Plane ≃ᵢ Plane)
    (hmatch : g '' a.carrier = b.carrier) (hstart : g a.start = b.start)
    (X : FirstExit a r) (Y : FirstExit b r) :
    g X.point = Y.point := by
  obtain ⟨E,hm,_,_⟩ := whole_match_orderIso a b g hmatch hstart
  exact firstExit_sync a b r g E hm hstart X Y

theorem firstExit_whole_match_reversed (a b : Arc) (r : ℝ) (g : Plane ≃ᵢ Plane)
    (hmatch : g '' a.carrier = b.carrier) (hstart : g a.start = b.finish)
    (X : FirstExit a r) (Y : FirstExit (reverseArc b) r) :
    g X.point = Y.point := by
  apply firstExit_whole_match a (reverseArc b) r g
  · rwa [reverseArc_carrier]
  · rwa [reverseArc_start]
  · exact X
  · exact Y

end CurvedDudeney.Delta
