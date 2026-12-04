import CurvedDudeney.Contracts
import Schoenflies.JordanSchoenflies

set_option autoImplicit false
noncomputable section

namespace CurvedDudeney.Alpha

open Set unitInterval

abbrev unitSphere : Set Plane := Metric.sphere (0 : Plane) 1

private theorem sphere_norm (x : ↥unitSphere) : ‖(x : Plane)‖ = 1 := by
  have h : dist (x : Plane) 0 = 1 := x.property
  simpa only [dist_zero_right] using h

private theorem model_norm_pos (x : ↥Schoenflies.modelCurve) : 0 < ‖(x : Plane)‖ := by
  have h : Schoenflies.Plane.supNorm (x : Plane) = 1 := x.property
  have h' := Schoenflies.Plane.supNorm_le_norm (x : Plane)
  linarith

private theorem sphere_supNorm_pos (x : ↥unitSphere) :
    0 < Schoenflies.Plane.supNorm (x : Plane) := by
  by_contra! h
  have hz := le_antisymm h (Schoenflies.Plane.supNorm_nonneg (x : Plane))
  have hb := Schoenflies.Plane.norm_le_sqrt_two_mul_supNorm (x : Plane)
  rw [hz, mul_zero, sphere_norm x] at hb
  norm_num at hb

private theorem supNorm_smul_nonneg (a : ℝ) (x : Plane) (ha : 0 ≤ a) :
    Schoenflies.Plane.supNorm (a • x) = a * Schoenflies.Plane.supNorm x := by
  simp only [Schoenflies.Plane.supNorm, Schoenflies.smul_coord, abs_mul, abs_of_nonneg ha]
  rcases le_total |x 0| |x 1| with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h ha)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h ha)]

private def modelToSphere (x : ↥Schoenflies.modelCurve) : ↥unitSphere := by
  refine ⟨‖(x : Plane)‖⁻¹ • (x : Plane), ?_⟩
  change dist (‖(x : Plane)‖⁻¹ • (x : Plane)) 0 = 1
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (model_norm_pos x))]
  exact inv_mul_cancel₀ (ne_of_gt (model_norm_pos x))

private def sphereToModel (x : ↥unitSphere) : ↥Schoenflies.modelCurve := by
  refine ⟨(Schoenflies.Plane.supNorm (x : Plane))⁻¹ • (x : Plane), ?_⟩
  change Schoenflies.Plane.supNorm
    ((Schoenflies.Plane.supNorm (x : Plane))⁻¹ • (x : Plane)) = 1
  rw [supNorm_smul_nonneg _ _ (inv_pos.mpr (sphere_supNorm_pos x)).le]
  exact inv_mul_cancel₀ (ne_of_gt (sphere_supNorm_pos x))

private theorem modelToSphere_left_inv (x : ↥Schoenflies.modelCurve) :
    sphereToModel (modelToSphere x) = x := by
  have hs : Schoenflies.Plane.supNorm (x : Plane) = 1 := x.property
  have hn := model_norm_pos x
  apply Subtype.ext
  change (Schoenflies.Plane.supNorm (‖(x : Plane)‖⁻¹ • (x : Plane)))⁻¹ •
    (‖(x : Plane)‖⁻¹ • (x : Plane)) = (x : Plane)
  rw [supNorm_smul_nonneg _ _ (inv_pos.mpr hn).le, hs, mul_one,
    inv_inv, smul_smul, mul_inv_cancel₀ (ne_of_gt hn), one_smul]

private theorem modelToSphere_right_inv (x : ↥unitSphere) :
    modelToSphere (sphereToModel x) = x := by
  have hp := sphere_supNorm_pos x
  apply Subtype.ext
  change ‖(Schoenflies.Plane.supNorm (x : Plane))⁻¹ • (x : Plane)‖⁻¹ •
    ((Schoenflies.Plane.supNorm (x : Plane))⁻¹ • (x : Plane)) = (x : Plane)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
    sphere_norm x, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ (ne_of_gt hp), one_smul]

/-- Radial identification of the pinned upstream model boundary with the
audited Euclidean unit sphere. It does not use any smoothness of a piece. -/
def modelSphere : ↥Schoenflies.modelCurve ≃ₜ ↥unitSphere := by
  letI : CompactSpace ↥Schoenflies.modelCurve :=
    isCompact_iff_compactSpace.mp Schoenflies.isCompact_modelCurve
  let e : ↥Schoenflies.modelCurve ≃ ↥unitSphere :=
    { toFun := modelToSphere
      invFun := sphereToModel
      left_inv := modelToSphere_left_inv
      right_inv := modelToSphere_right_inv }
  refine Continuous.homeoOfEquivCompactToT2 (f := e) ?_
  have hc : Continuous (fun x : ↥Schoenflies.modelCurve => ‖(x : Plane)‖) :=
    continuous_norm.comp continuous_subtype_val
  have hi := hc.inv₀ (fun x => ne_of_gt (model_norm_pos x))
  exact (hi.smul continuous_subtype_val).subtype_mk _

private theorem upstreamJordan_of_modelEmbedding
    {f : ↥Schoenflies.modelCurve → Plane} (hc : Continuous f)
    (hi : Function.Injective f) : Schoenflies.IsJordanCurve (range f) := by
  classical
  obtain ⟨g, hg, hgi⟩ := Schoenflies.isJordanCurve_modelCurve
  have gm (t : ℝ) (ht : t ∈ I) : g t ∈ Schoenflies.modelCurve := by
    rw [← hgi]
    exact mem_image_of_mem g ht
  let G : ℝ → Plane := fun t =>
    if ht : t ∈ I then f ⟨g t, gm t ht⟩ else 0
  have hG (t : ℝ) (ht : t ∈ I) : G t = f ⟨g t, gm t ht⟩ := by
    simp only [G, dif_pos ht]
  refine ⟨G, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    have he : Set.restrict I G = (fun t : ↥I => f ⟨g t, gm t t.property⟩) := by
      funext t
      exact hG t t.property
    rw [he]
    exact hc.comp (hg.continuousOn.restrict.subtype_mk _)
  · rw [hG 0 Schoenflies.zero_mem_I, hG 1 Schoenflies.one_mem_I]
    exact congrArg f (Subtype.ext hg.closes)
  · intro s hs t ht he
    have hsI : s ∈ I := ⟨hs.1, hs.2.le⟩
    have htI : t ∈ I := ⟨ht.1, ht.2.le⟩
    rw [hG s hsI, hG t htI] at he
    exact hg.injOn hs ht (congrArg Subtype.val (hi he))
  · ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨g t, gm t ht⟩, (hG t ht).symm⟩
    · rintro ⟨x, rfl⟩
      have hx : (x : Plane) ∈ g '' I := hgi.symm ▸ x.property
      obtain ⟨t, ht, he⟩ := hx
      refine ⟨t, ht, ?_⟩
      rw [hG t ht]
      exact congrArg f (Subtype.ext he)

/-- The sphere-embedding and interval-loop definitions refer to exactly the
same subsets of the plane. -/
theorem jordanCurve_iff_upstream {C : Set Plane} :
    IsJordanCurve C ↔ Schoenflies.IsJordanCurve C := by
  constructor
  · rintro ⟨f, hc, hi, rfl⟩
    have hr : range (f ∘ modelSphere) = range f := by
      rw [Set.range_comp, modelSphere.surjective.range_eq, Set.image_univ]
    rw [← hr]
    exact upstreamJordan_of_modelEmbedding (hc.comp modelSphere.continuous)
      (hi.comp modelSphere.injective)
  · intro h
    obtain ⟨e⟩ := h.modelCurve_homeomorph
    let f : ↥unitSphere → Plane := fun x => e (modelSphere.symm x)
    refine ⟨f, continuous_subtype_val.comp (e.continuous.comp modelSphere.symm.continuous),
      ?_, ?_⟩
    · intro x y he
      exact modelSphere.symm.injective (e.injective (Subtype.ext he))
    · ext x
      constructor
      · rintro ⟨t, rfl⟩
        exact (e (modelSphere.symm t)).property
      · intro hx
        refine ⟨modelSphere (e.symm ⟨x, hx⟩), ?_⟩
        simp [f]

theorem jordanInside_eq_upstream (C : Set Plane) :
    jordanInside C = Schoenflies.inside C := rfl

theorem jordan_separates {C : Set Plane} (h : IsJordanCurve C) :
    Schoenflies.IsSeparating C :=
  Schoenflies.jordan_curve_theorem (jordanCurve_iff_upstream.mp h)

/-- Jordan–Schönflies extension in the actual audited circle vocabulary. -/
theorem extend_boundary {C E : Set Plane} (hC : IsJordanCurve C)
    (hE : IsJordanCurve E) (e : ↥C ≃ₜ ↥E) :
    ∃ H : Plane ≃ₜ Plane, ∀ z : ↥C, H z = e z :=
  Schoenflies.jordan_schoenflies_of_homeomorph
    (jordanCurve_iff_upstream.mp hC) (jordanCurve_iff_upstream.mp hE) e

theorem closure_inside {C : Set Plane} (h : Schoenflies.IsSeparating C) :
    closure (Schoenflies.inside C) = C ∪ Schoenflies.inside C := by
  have hfr := h.frontier_inside
  rw [h.isOpen_inside.frontier_eq] at hfr
  ext x
  constructor
  · intro hx
    by_cases hi : x ∈ Schoenflies.inside C
    · exact Or.inr hi
    · exact Or.inl (by rw [← hfr]; exact ⟨hx, hi⟩)
  · rintro (hx | hx)
    · have hf : x ∈ closure (Schoenflies.inside C) \ Schoenflies.inside C := by
        rw [hfr]
        exact hx
      exact hf.1
    · exact subset_closure hx

theorem interior_closedCell {C : Set Plane} (h : Schoenflies.IsSeparating C) :
    interior (C ∪ Schoenflies.inside C) = Schoenflies.inside C := by
  have hsub : Schoenflies.outside C ⊆ (C ∪ Schoenflies.inside C)ᶜ := by
    intro x hx hu
    rcases hu with hC | hI
    · exact hx.1 hC
    · exact hx.2 hI.2
  have hcl := closure_mono hsub
  rw [closure_compl] at hcl
  refine subset_antisymm ?_ (h.isOpen_inside.subset_interior_iff.mpr subset_union_right)
  intro x hx
  rcases interior_subset hx with hxC | hxI
  · exfalso
    have hxc : x ∈ closure (Schoenflies.outside C) :=
      frontier_subset_closure (by rw [h.frontier_outside]; exact hxC)
    exact hcl hxc hx
  · exact hxI

theorem frontier_closedCell {C : Set Plane} (h : Schoenflies.IsSeparating C) :
    frontier (C ∪ Schoenflies.inside C) = C := by
  rw [frontier, (Schoenflies.isClosed_union_inside h).closure_eq, interior_closedCell h]
  ext x
  constructor
  · rintro ⟨hx | hx, hn⟩
    · exact hx
    · exact False.elim (hn hx)
  · intro hx
    exact ⟨Or.inl hx, fun hi => hi.1 hx⟩

/-- Compactness, nonempty connected interior, regular closedness and actual
Jordan frontier, with no area-zero boundary assumption. -/
theorem jordanPieceTopology : JordanPieceTopology := by
  intro A hA
  obtain ⟨C, hC, rfl⟩ := hA
  have h := jordan_separates hC
  rw [jordanInside_eq_upstream]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← closure_inside h]
    exact h.isBounded_inside.isCompact_closure
  · rw [interior_closedCell h]
    exact h.isConnected_inside.nonempty
  · rw [interior_closedCell h]
    exact h.isConnected_inside
  · rw [interior_closedCell h, closure_inside h]
  · rw [frontier_closedCell h]
    exact hC

/-- Interior points of one regular closed piece cannot belong to another
piece with disjoint interior. -/
theorem interior_disjoint_closed {A B : Set Plane}
    (hB : closure (interior B) = B)
    (hd : Disjoint (interior A) (interior B)) :
    Disjoint (interior A) B := by
  rw [← hB]
  exact hd.closure_right isOpen_interior

#print axioms jordanCurve_iff_upstream
#print axioms extend_boundary
#print axioms jordanPieceTopology
#print axioms interior_disjoint_closed

end CurvedDudeney.Alpha
