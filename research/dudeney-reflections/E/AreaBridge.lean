import Mathlib

/-! E round 5: measure and minimum bridges. Independent formulation,
not a copy of the upstream statement. No orientation restriction. -/
namespace DudeneyReflections.E.Round5

open Set MeasureTheory
open scoped ENNReal

section Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A finite union of convex sets differs from its interior by a null set.
No full-dimensionality, closedness, or connectedness assumption. -/
theorem finite_convex_union_null {ι : Type*} (T : Finset ι)
    (C : ι → Set E) (hc : ∀ t, Convex ℝ (C t)) :
    volume ((⋃ t ∈ T, C t) \ interior (⋃ t ∈ T, C t)) = 0 := by
  classical
  apply measure_mono_null (t := ⋃ t : {t // t ∈ T}, frontier (C t.1))
  · intro x hx
    obtain ⟨t, ht⟩ := mem_iUnion.mp hx.1
    obtain ⟨htT, hxt⟩ := mem_iUnion.mp ht
    refine mem_iUnion.mpr ⟨⟨t, htT⟩, ?_⟩
    refine ⟨subset_closure hxt, ?_⟩
    intro hxi
    apply hx.2
    exact interior_mono (fun y hy => mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨htT, hy⟩⟩) hxi
  · exact measure_iUnion_null fun t => (hc t.1).addHaar_frontier volume

/-- Finite unions of the triangles occurring in the target have null
difference from interior, including degenerate input triangles. -/
theorem triangle_union_null (T : Finset (Fin 3 → E)) :
    volume ((⋃ t ∈ T, convexHull ℝ (range t)) \
      interior (⋃ t ∈ T, convexHull ℝ (range t))) = 0 :=
  finite_convex_union_null T (fun t => convexHull ℝ (range t)) (fun _ => convex_convexHull ℝ _)

/-- Any bijective Euclidean isometry preserves volume, including reflections
and translations; reduce to its linear part via Mazur-Ulam. -/
theorem isometry_volume_preserving (g : E ≃ᵢ E) :
    MeasurePreserving g volume volume := by
  have heq : (fun x : E => g.toRealLinearIsometryEquiv x + g 0) = (g : E → E) := by
    funext x
    simp [IsometryEquiv.toRealLinearIsometryEquiv_apply]
  rw [← heq]
  exact (measurePreserving_add_right (volume : Measure E) (g 0)).comp
    g.toRealLinearIsometryEquiv.measurePreserving

theorem isometry_volume_image (g : E ≃ᵢ E) (S : Set E) :
    volume (g '' S) = volume S := by
  have h := (isometry_volume_preserving g).measure_preimage_emb
    g.toHomeomorph.measurableEmbedding (g '' S)
  rw [preimage_image_eq _ g.injective] at h
  exact h.symm

/-- A null difference from interior is transported by any isometry. -/
theorem isometry_image_null (g : E ≃ᵢ E) (S : Set E)
    (h : volume (S \ interior S) = 0) :
    volume ((g '' S) \ interior (g '' S)) = 0 := by
  have hi : g '' interior S = interior (g '' S) :=
    g.toHomeomorph.image_interior S
  rw [← hi, ← image_sdiff g.injective, isometry_volume_image, h]

/-- Finite cover area additivity from disjoint interiors. The overlap sets
need not be empty: only the difference from interior must be null. -/
theorem volume_union_of_disjoint_interiors {ι : Type*} [Fintype ι]
    (P : ι → Set E) (hn : ∀ i, volume (P i \ interior (P i)) = 0)
    (hd : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    volume (⋃ i, P i) = ∑ i, volume (interior (P i)) := by
  have hs : (⋃ i, P i) ⊆ (⋃ i, interior (P i)) ∪ (⋃ i, P i \ interior (P i)) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    by_cases hxi : x ∈ interior (P i)
    · exact Or.inl (mem_iUnion.mpr ⟨i, hxi⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨i, ⟨hi, hxi⟩⟩)
  have hz : volume (⋃ i, P i \ interior (P i)) = 0 := measure_iUnion_null hn
  have he : volume (⋃ i, P i) = volume (⋃ i, interior (P i)) := by
    apply le_antisymm
    · calc
        volume (⋃ i, P i) ≤ volume ((⋃ i, interior (P i)) ∪ (⋃ i, P i \ interior (P i))) :=
          measure_mono hs
        _ ≤ volume (⋃ i, interior (P i)) + volume (⋃ i, P i \ interior (P i)) :=
          measure_union_le _ _
        _ = _ := by rw [hz, add_zero]
    · exact measure_mono (iUnion_mono fun _ => interior_subset)
  rw [he, measure_iUnion hd (fun _ => isOpen_interior.measurableSet), tsum_fintype]

/-- The exact area-preservation step in the target model. All remaining
piece-validity assumptions (regular closure, connectedness) are unused. -/
theorem polygonal_dissection_volume {ι : Type*} [Fintype ι]
    (A B : Set E) (P : ι → Set E) (g : ι → E ≃ᵢ E)
    (hp : ∀ i, ∃ T : Finset (Fin 3 → E), P i = ⋃ t ∈ T, convexHull ℝ (range t))
    (hA : (⋃ i, P i) = A) (hB : (⋃ i, g i '' P i) = B)
    (hdA : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (hdB : Pairwise (fun i j => Disjoint (interior (g i '' P i)) (interior (g j '' P j)))) :
    volume A = volume B := by
  have hn : ∀ i, volume (P i \ interior (P i)) = 0 := by
    intro i
    obtain ⟨T, hT⟩ := hp i
    rw [hT]
    exact triangle_union_null T
  calc
    volume A = ∑ i, volume (interior (P i)) := by
      rw [← hA, volume_union_of_disjoint_interiors P hn hdA]
    _ = ∑ i, volume (interior (g i '' P i)) := by
      apply Finset.sum_congr rfl
      intro i _
      have hi : g i '' interior (P i) = interior (g i '' P i) :=
        (g i).toHomeomorph.image_interior (P i)
      rw [← hi]
      exact (isometry_volume_image (g i) (interior (P i))).symm
    _ = volume B := by
      rw [← hB, volume_union_of_disjoint_interiors (fun i => g i '' P i)
        (fun i => isometry_image_null (g i) (P i) (hn i)) hdB]

/-- A closed contained subset of a regular closed set of finite volume is
the entire set if their volumes agree. Useful for exact cover certificates. -/
theorem closed_subset_eq_of_volume_eq {K U : Set E}
    (hK : closure (interior K) = K) (hU : IsClosed U)
    (hsub : U ⊆ K) (hfin : volume K ≠ ∞)
    (he : volume U = volume K) : U = K := by
  have hfinU : volume U ≠ ∞ := by rw [he]; exact hfin
  have hz : volume (K \ U) = 0 := by
    rw [measure_sdiff hsub hU.measurableSet.nullMeasurableSet hfinU, he, tsub_self]
  have ho : IsOpen (interior K \ U) := isOpen_interior.sdiff hU
  have hsub' : interior K \ U ⊆ K \ U := by
    intro x hx
    exact ⟨interior_subset hx.1, hx.2⟩
  have hz' : volume (interior K \ U) = 0 := measure_mono_null hsub' hz
  have hin : interior K ⊆ U := by
    intro x hx
    by_contra hn
    have hpos := ho.measure_pos (volume : Measure E) ⟨x, hx, hn⟩
    rw [hz'] at hpos
    exact (lt_irrefl (0 : ℝ≥0∞)) hpos
  exact Subset.antisymm hsub (by rw [← hK]; exact closure_minimal hin hU)

/-- Null overlap excludes interior overlap, regardless of polygon topology. -/
theorem disjoint_interiors_of_null_inter {P Q : Set E}
    (hn : volume (P ∩ Q) = 0) : Disjoint (interior P) (interior Q) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have hp := (isOpen_interior.inter isOpen_interior).measure_pos
    (volume : Measure E) (show (interior P ∩ interior Q).Nonempty from ⟨x, hx, hy⟩)
  have hsub : interior P ∩ interior Q ⊆ P ∩ Q := by
    intro y hy'
    exact ⟨interior_subset hy'.1, interior_subset hy'.2⟩
  have hz : volume (interior P ∩ interior Q) = 0 := measure_mono_null hsub hn
  rw [hz] at hp
  exact (lt_irrefl (0 : ℝ≥0∞)) hp


/-- Remove null cells from a finite closed cover of a regular closed
finite-volume target, preserving exact coverage. Useful both for
degenerate input triangles and convex intersection refinement. -/
theorem closed_cover_remove_null {I : Type*} [Fintype I]
    (K : Set E) (P : I → Set E) (keep : I → Prop)
    (hP : ∀ i, IsClosed (P i)) (hcover : (⋃ i, P i)=K)
    (hK : closure (interior K)=K) (hfin : volume K≠∞)
    (hnull : ∀ i, ¬keep i → volume (P i)=0) :
    (⋃ i : {i // keep i}, P i.1)=K := by
  classical
  let U := ⋃ i : {i // keep i}, P i.1
  let D := ⋃ i : {i // ¬keep i}, P i.1
  have hU : IsClosed U := isClosed_iUnion_of_finite (fun i => hP i.1)
  have hsub : U⊆K := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [← hcover]
    exact mem_iUnion.mpr ⟨i.1,hi⟩
  have hUD : K⊆U∪D := by
    intro x hx
    rw [← hcover] at hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    by_cases h : keep i
    · exact Or.inl (mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩)
  have hD : volume D=0 := measure_iUnion_null (fun i => hnull i.1 i.2)
  have he : volume U=volume K := by
    apply le_antisymm (measure_mono hsub)
    calc
      volume K ≤ volume (U∪D) := measure_mono hUD
      _ ≤ volume U+volume D := measure_union_le _ _
      _ = volume U := by rw [hD,add_zero]
  exact closed_subset_eq_of_volume_eq hK hU hsub hfin he

/-- Convex cells with empty interior are null even if their affine
dimension is less than the ambient dimension. -/
theorem convex_empty_interior_null (C : Set E) (hc : Convex ℝ C)
    (h : ¬(interior C).Nonempty) : volume C=0 := by
  have hi : interior C=∅ := Set.not_nonempty_iff_eq_empty.mp h
  have hsub : C⊆frontier C := by
    intro x hx
    refine ⟨subset_closure hx,?_⟩
    rw [hi]
    exact Set.notMem_empty x
  exact measure_mono_null hsub (hc.addHaar_frontier volume)

/-- Exact coverage by nondegenerate convex refinement cells. The
polygonal nature and finite construction of cells are separate. -/
theorem convex_cover_remove_empty_interior {I : Type*} [Fintype I]
    (K : Set E) (P : I → Set E) (hP : ∀ i, IsClosed (P i))
    (hc : ∀ i, Convex ℝ (P i)) (hcover : (⋃ i,P i)=K)
    (hK : closure (interior K)=K) (hfin : volume K≠∞) :
    (⋃ i : {i // (interior (P i)).Nonempty}, P i.1)=K :=
  closed_cover_remove_null K P (fun i => (interior (P i)).Nonempty)
    hP hcover hK hfin (fun i hi => convex_empty_interior_null (P i) (hc i) hi)


end Measure

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The actual upstream square uses exactly these four coordinate bounds. -/
def rectangle (w h : ℝ) : Set Plane :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ w ∧ 0 ≤ x 1 ∧ x 1 ≤ h}

theorem rectangle_volume (w h : ℝ) :
    volume (rectangle w h) = ENNReal.ofReal w * ENNReal.ofReal h := by
  let v : Fin 2 → ℝ := ![w, h]
  have he : rectangle w h =
      (fun x : Plane => x.ofLp) ⁻¹' Icc (0 : Fin 2 → ℝ) v := by
    ext x
    simp [rectangle, mem_Icc, Pi.le_def, Fin.forall_fin_two, v]
    tauto
  rw [he, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp [Fin.prod_univ_two, v]

theorem square_volume (s : ℝ) (hs : 0 ≤ s) :
    volume (rectangle s s) = ENNReal.ofReal (s * s) := by
  rw [rectangle_volume s s, ENNReal.ofReal_mul hs]

/-- Direct squared-distance bound in the actual Euclidean plane. -/
theorem square_dist_sq_le (s : ℝ) (x y : Plane)
    (hx : x ∈ rectangle s s) (hy : y ∈ rectangle s s) :
    dist x y ^ 2 ≤ 2 * s^2 := by
  rcases hx with ⟨hx0, hx0', hx1, hx1'⟩
  rcases hy with ⟨hy0, hy0', hy1, hy1'⟩
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  have h0 : (x 0 - y 0)^2 ≤ s^2 := by
    have h := mul_nonneg (show 0 ≤ s - (x 0 - y 0) by linarith)
      (show 0 ≤ s + (x 0 - y 0) by linarith)
    nlinarith
  have h1 : (x 1 - y 1)^2 ≤ s^2 := by
    have h := mul_nonneg (show 0 ≤ s - (x 1 - y 1) by linarith)
      (show 0 ≤ s + (x 1 - y 1) by linarith)
    nlinarith
  linarith

/-- Actual finite-triangle cover and isometric rearrangement need at least
three pieces once the normalized triangle area and corner distances are
supplied. The exact regularPolygon 3 area/normalization is separate. -/
theorem normalized_packing_from_area {k : ℕ} (A : Set Plane)
    (P : Fin k → Set Plane) (g : Fin k → Plane ≃ᵢ Plane) (s h : ℝ)
    (hs : 0 < s) (hh : 0 ≤ h) (hh2 : h^2 = 3)
    (hvol : volume A = ENNReal.ofReal h)
    (hp : ∀ i, ∃ T : Finset (Fin 3 → Plane), P i = ⋃ t ∈ T, convexHull ℝ (range t))
    (hA : (⋃ i, P i) = A) (hB : (⋃ i, g i '' P i) = rectangle s s)
    (hdA : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (hdB : Pairwise (fun i j => Disjoint (interior (g i '' P i)) (interior (g j '' P j))))
    (v : Fin 3 → Plane) (hv : ∀ i, v i ∈ A)
    (hsep : ∀ i j, i ≠ j → dist (v i) (v j) = 2) : 3 ≤ k := by
  have harea := polygonal_dissection_volume A (rectangle s s) P g hp hA hB hdA hdB
  rw [hvol, square_volume s hs.le] at harea
  have heq := congrArg ENNReal.toReal harea
  rw [ENNReal.toReal_ofReal hh, ENNReal.toReal_ofReal (mul_nonneg hs.le hs.le)] at heq
  have hlt : h < 2 := by
    by_contra! hn
    have hp' := mul_nonneg (show 0 ≤ h-2 by linarith) (show 0 ≤ h+2 by linarith)
    nlinarith
  have hc : ∀ i : Fin 3, ∃ j : Fin k, v i ∈ P j := by
    intro i
    have hi := hv i
    rw [← hA] at hi
    exact mem_iUnion.mp hi
  classical
  choose f hf using hc
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hn
    have hx : g (f i) (v i) ∈ rectangle s s := by
      rw [← hB]
      exact mem_iUnion.mpr ⟨f i, ⟨v i, hf i, rfl⟩⟩
    have hy : g (f i) (v j) ∈ rectangle s s := by
      rw [← hB, hij]
      exact mem_iUnion.mpr ⟨f j, ⟨v j, hf j, rfl⟩⟩
    have hd := square_dist_sq_le s _ _ hx hy
    rw [(g (f i)).dist_eq, hsep i j hn] at hd
    nlinarith
  simpa using Fintype.card_le_of_injective f hinj


/-- The final infimum step uses only a feasible witness and the lower bound. -/
theorem nat_minimum_of_witness (S : Set ℕ) (k : ℕ)
    (hk : k ∈ S) (hl : ∀ n ∈ S, k ≤ n) : sInf S = k :=
  le_antisymm (csInf_le' hk) (le_csInf ⟨k, hk⟩ hl)

/-- For the n=3 target, once feasibility and infeasibility are proved,
no further geometric argument is needed for the infimum. -/
theorem four_of_exclusion (S : Set ℕ) (h4 : 4 ∈ S)
    (hsmall : ∀ n : ℕ, n ≤ 3 → n ∉ S) : sInf S = 4 := by
  apply nat_minimum_of_witness S 4 h4
  intro n hn
  by_contra! h
  exact hsmall n (by omega) hn

/-! Round 8 geometry: actual disk containment and square-corner packing.
The fan volume premise remains separate. -/
noncomputable def point2 (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]

noncomputable def regularVertex (n : ℕ) (i : Fin n) : Plane :=
  point2 (Real.cos (2*Real.pi*(i.val : ℝ)/n)) (Real.sin (2*Real.pi*(i.val : ℝ)/n))

noncomputable def regularHull (n : ℕ) : Set Plane :=
  convexHull ℝ (range (regularVertex n))

theorem regularVertex_norm (n : ℕ) (i : Fin n) :
    ‖regularVertex n i‖ = 1 := by
  have h : ‖regularVertex n i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [regularVertex, point2, PiLp.toLp_apply]
  nlinarith [norm_nonneg (regularVertex n i)]

theorem regularHull_in_unit_disk (n : ℕ) :
    regularHull n ⊆ Metric.closedBall (0 : Plane) 1 := by
  apply convexHull_min _ (convex_closedBall _ _)
  rintro x ⟨i,rfl⟩
  exact Metric.mem_closedBall.mpr (by rw [dist_zero_right,regularVertex_norm])

theorem regularHull_dist_le (n : ℕ) {x y : Plane}
    (hx : x ∈ regularHull n) (hy : y ∈ regularHull n) :
    dist x y ≤ 2 := by
  have h1 := Metric.mem_closedBall.mp (regularHull_in_unit_disk n hx)
  have h2 := Metric.mem_closedBall.mp (regularHull_in_unit_disk n hy)
  have h3 := dist_triangle x 0 y
  rw [dist_comm (0 : Plane) y] at h3
  linarith

/-- Finite-triangle piece regularity plus connected interior excludes
empty or lower-dimensional pieces. No dummy face may be counted. -/
theorem connected_interior_nonempty {E : Type*} [TopologicalSpace E]
    (P : Set E) (h : IsConnected (interior P)) : P.Nonempty :=
  h.nonempty.mono interior_subset

theorem opposite_main_dist_sq (s : ℝ) :
    dist (point2 0 0) (point2 s s) ^ 2 = 2*s^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [point2, PiLp.toLp_apply, Real.dist_eq, sq_abs]
  ring

theorem opposite_other_dist_sq (s : ℝ) :
    dist (point2 s 0) (point2 0 s) ^ 2 = 2*s^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [point2, PiLp.toLp_apply, Real.dist_eq, sq_abs]
  ring

/-- Actual isometric image of any subset of the regular hull excludes
opposite square corners, assuming equal-area square side squared > 2. -/
theorem image_no_opposite {n : ℕ} (P : Set Plane) (g : Plane ≃ᵢ Plane)
    (hP : P ⊆ regularHull n) (s : ℝ) (hs : 2<s*s) :
    ¬ (point2 0 0 ∈ g '' P ∧ point2 s s ∈ g '' P) ∧
    ¬ (point2 s 0 ∈ g '' P ∧ point2 0 s ∈ g '' P) := by
  have hdiam : ∀ x ∈ g '' P, ∀ y ∈ g '' P, dist x y ≤ 2 := by
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,hv,rfl⟩ := hy
    rw [g.dist_eq]
    exact regularHull_dist_le n (hP hu) (hP hv)
  constructor
  · rintro ⟨hx,hy⟩
    have hd := hdiam _ hx _ hy
    have hp := mul_nonneg (sub_nonneg.mpr hd)
      (show 0≤2+dist (point2 0 0) (point2 s s) by positivity)
    have hsq := opposite_main_dist_sq s
    nlinarith
  · rintro ⟨hx,hy⟩
    have hd := hdiam _ hx _ hy
    have hp := mul_nonneg (sub_nonneg.mpr hd)
      (show 0≤2+dist (point2 s 0) (point2 0 s) by positivity)
    have hsq := opposite_other_dist_sq s
    nlinarith

/-- Actual cover/measure interface for G4: the only missing area
premise is the area of the regular hull itself (not piece volumes). -/
theorem regular_dissection_no_opposite {k n : ℕ}
    (P : Fin k → Set Plane) (g : Fin k → Plane ≃ᵢ Plane) (s : ℝ)
    (hs : 0<s) (hvol : ENNReal.ofReal 2 < volume (regularHull n))
    (hp : ∀ i, ∃ T : Finset (Fin 3 → Plane), P i = ⋃ t ∈ T, convexHull ℝ (range t))
    (hA : (⋃ i, P i) = regularHull n) (hB : (⋃ i, g i '' P i) = rectangle s s)
    (hdA : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (hdB : Pairwise (fun i j => Disjoint (interior (g i '' P i)) (interior (g j '' P j)))) :
    ∀ i, ¬ (point2 0 0 ∈ g i '' P i ∧ point2 s s ∈ g i '' P i) ∧
    ¬ (point2 s 0 ∈ g i '' P i ∧ point2 0 s ∈ g i '' P i) := by
  have ha := polygonal_dissection_volume (regularHull n) (rectangle s s) P g hp hA hB hdA hdB
  rw [ha, square_volume s hs.le] at hvol
  have hs' : 2<s*s := by
    by_contra! hle
    exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal hle)) hvol
  intro i
  apply image_no_opposite (n := n) (P i) (g i) _ s hs'
  intro x hx
  rw [← hA]
  exact mem_iUnion.mpr ⟨i,hx⟩


/-- Actual finite union of closed triangles is closed, even when some
input triangles are degenerate. -/
theorem triangle_union_closed (T : Finset (Fin 3 → Plane)) :
    IsClosed (⋃ t ∈ T, convexHull ℝ (range t)) := by
  apply isClosed_biUnion_finset
  intro t _
  exact (Set.finite_range t).isClosed_convexHull ℝ

/-- Every physical boundary point is on an input triangle boundary.
This does not identify all input triangle edges with physical cuts. -/
theorem triangle_union_frontier_subset (T : Finset (Fin 3 → Plane)) :
    frontier (⋃ t ∈ T, convexHull ℝ (range t)) ⊆
      ⋃ t ∈ T, frontier (convexHull ℝ (range t)) := by
  intro x hx
  rw [frontier, (triangle_union_closed T).closure_eq] at hx
  obtain ⟨t,ht⟩ := mem_iUnion.mp hx.1
  obtain ⟨hT,hxt⟩ := mem_iUnion.mp ht
  refine mem_iUnion.mpr ⟨t,mem_iUnion.mpr ⟨hT,?_⟩⟩
  refine ⟨subset_closure hxt,?_⟩
  intro hi
  exact hx.2 (interior_mono (fun y hy =>
    mem_iUnion.mpr ⟨t,mem_iUnion.mpr ⟨hT,hy⟩⟩) hi)


/-! Round 10: actual regular-hull metric premise, by angular rounding
and convex projection. No fan-area formula or extra geometric axiom. -/
open scoped RealInnerProductSpace

theorem unit_plane_polar (u : Plane) (hu : ‖u‖=1) :
    ∃ θ : ℝ, u 0=Real.cos θ ∧ u 1=Real.sin θ := by
  have h := EuclideanSpace.real_norm_sq_eq u
  rw [hu, Fin.sum_univ_two] at h
  have hsq : (u 0)^2+(u 1)^2=1 := by nlinarith
  have h0 : -1≤u 0 := by nlinarith [sq_nonneg (u 1)]
  have h1 : u 0≤1 := by nlinarith [sq_nonneg (u 1)]
  let θ := Real.arccos (u 0)
  have hc : Real.cos θ=u 0 := Real.cos_arccos h0 h1
  have hs : Real.sin θ=Real.sqrt (1-(u 0)^2) := Real.sin_arccos _
  have hx : 0≤1-(u 0)^2 := by nlinarith [sq_nonneg (u 1)]
  have hs2 := Real.sq_sqrt hx
  have hsn := Real.sqrt_nonneg (1-(u 0)^2)
  by_cases hy : 0≤u 1
  · refine ⟨θ,hc.symm,?_⟩
    rw [hs]
    nlinarith
  · refine ⟨-θ,by rw [Real.cos_neg,hc],?_⟩
    rw [Real.sin_neg,hs]
    have hy' : u 1≤0 := le_of_not_ge hy
    nlinarith

/-- Rounding on the universal cover, then reduction modulo n. -/
theorem nearest_regular_angle (n : ℕ) (hn : 0<n) (θ : ℝ) :
    ∃ i : Fin n, Real.cos (θ-2*Real.pi*(i.val:ℝ)/n) ≥ Real.cos (Real.pi/n) := by
  let j : ℤ := ⌊θ*(n:ℝ)/(2*Real.pi)+1/2⌋
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hπ := Real.pi_pos
  have hjlo := Int.floor_le (θ*(n:ℝ)/(2*Real.pi)+1/2)
  have hjhi := Int.lt_floor_add_one (θ*(n:ℝ)/(2*Real.pi)+1/2)
  change (j:ℝ)≤θ*(n:ℝ)/(2*Real.pi)+1/2 at hjlo
  change θ*(n:ℝ)/(2*Real.pi)+1/2<(j:ℝ)+1 at hjhi
  have hlo := (le_div_iff₀ (by positivity : 0<2*Real.pi)).mp
    (show (j:ℝ)-1/2 ≤ θ*(n:ℝ)/(2*Real.pi) by linarith)
  have hhi := (div_lt_iff₀ (by positivity : 0<2*Real.pi)).mp
    (show θ*(n:ℝ)/(2*Real.pi) < (j:ℝ)+1/2 by linarith)
  have hδ : |θ-2*Real.pi*(j:ℝ)/n| ≤ Real.pi/n := by
    rw [show θ-2*Real.pi*(j:ℝ)/n=(θ*(n:ℝ)-2*Real.pi*(j:ℝ))/n by
      field_simp; ring,abs_div,abs_of_pos hnR]
    apply (div_le_div_iff_of_pos_right hnR).mpr
    exact abs_le.mpr ⟨by nlinarith [hlo],by nlinarith [hhi]⟩
  let r : ℤ := j % (n:ℤ)
  have hr0 : 0≤r := Int.emod_nonneg _ (by exact_mod_cast (Nat.ne_of_gt hn))
  have hrn : r<(n:ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hn)
  let i : Fin n := ⟨r.toNat,by omega⟩
  have hir : (i.val:ℤ)=r := by dsimp [i]; omega
  have hj : j=(i.val:ℤ)+(n:ℤ)*(j/(n:ℤ)) := by
    rw [hir]
    exact (Int.emod_add_mul_ediv j (n:ℤ)).symm
  have hjR : (j:ℝ)=(i.val:ℝ)+(n:ℝ)*((j/(n:ℤ):ℤ):ℝ) := by exact_mod_cast hj
  have he : θ-2*Real.pi*(i.val:ℝ)/n =
      (θ-2*Real.pi*(j:ℝ)/n)+((j/(n:ℤ):ℤ):ℝ)*(2*Real.pi) := by
    rw [hjR]
    field_simp; ring
  refine ⟨i,?_⟩
  rw [he,Real.cos_add_int_mul_two_pi]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (show Real.pi/(n:ℝ)≤Real.pi by
    apply (div_le_iff₀ hnR).mpr
    have hn1 : 1≤(n:ℝ) := by exact_mod_cast hn
    nlinarith) hδ
  rwa [Real.cos_abs] at hc

theorem regularVertex_support (n : ℕ) (hn : 0<n) (u : Plane) (hu : ‖u‖=1) :
    ∃ i : Fin n, Real.cos (Real.pi/n) ≤ ⟪u,regularVertex n i⟫_ℝ := by
  obtain ⟨θ,hc,hs⟩ := unit_plane_polar u hu
  obtain ⟨i,hi⟩ := nearest_regular_angle n hn θ
  refine ⟨i,?_⟩
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  rw [Real.cos_sub] at hi
  simpa [regularVertex,point2,PiLp.toLp_apply,Real.inner_apply,hc,hs] using hi

/-- The nearest-point inequality gives disk containment directly. -/
theorem closedBall_subset_of_unit_support {K : Set Plane} (hK : Convex ℝ K)
    (hc : IsCompact K) (hne : K.Nonempty) (r : ℝ)
    (hs : ∀ u : Plane, ‖u‖=1 → ∃ y ∈ K, r ≤ ⟪u,y⟫_ℝ) :
    Metric.closedBall (0:Plane) r⊆K := by
  intro x hx
  by_contra hnot
  obtain ⟨p,hp,hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hK x
  have hproj := (norm_eq_iInf_iff_real_inner_le_zero hK hp).mp hmin
  have hd : x-p≠0 := sub_ne_zero.mpr (fun he => hnot (he.symm ▸ hp))
  have hn : 0<‖x-p‖ := norm_pos_iff.mpr hd
  let u : Plane := ‖x-p‖⁻¹ • (x-p)
  have hu : ‖u‖=1 := by
    dsimp [u]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_cancel₀ hn.ne']
  obtain ⟨y,hy,hyu⟩ := hs u hu
  have hpy := hproj y hy
  have hpy' : ⟪x-p,y⟫_ℝ ≤ ⟪x-p,p⟫_ℝ := by
    rw [inner_sub_right] at hpy
    linarith
  have hup : ⟪u,y⟫_ℝ ≤ ⟪u,p⟫_ℝ := by
    dsimp [u]
    rw [real_inner_smul_left,real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left hpy' (inv_nonneg.mpr hn.le)
  have hux : ⟪u,p⟫_ℝ < ⟪u,x⟫_ℝ := by
    have hh : ⟪u,x-p⟫_ℝ > 0 := by
      dsimp [u]
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
      positivity
    rw [inner_sub_right] at hh
    linarith
  have hbound := real_inner_le_norm u x
  rw [hu,one_mul] at hbound
  have hx' := Metric.mem_closedBall.mp hx
  rw [dist_zero_right] at hx'
  linarith

theorem regularHull_contains_inner_disk (n : ℕ) (hn : 5≤n) :
    Metric.closedBall (0:Plane) (Real.sqrt (13/20))⊆regularHull n := by
  have hn0 : 0<n := by omega
  have hcos : Real.sqrt (13/20)≤Real.cos (Real.pi/n) := by
    have hnR : (5:ℝ)≤n := by exact_mod_cast hn
    have hπ := Real.pi_pos
    have harg : Real.pi/(n:ℝ)≤Real.pi/5 := by
      apply (div_le_div_iff₀ (by positivity : 0<(n:ℝ)) (by norm_num : (0:ℝ)<5)).mpr
      nlinarith
    have hm := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0≤Real.pi/(n:ℝ))
      (by linarith : Real.pi/5≤Real.pi) harg
    rw [Real.cos_pi_div_five] at hm
    have h5 := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
    have h5n := Real.sqrt_nonneg 5
    have h5lt : (11/5:ℝ)<Real.sqrt 5 := by nlinarith
    have hr := Real.sq_sqrt (by norm_num : (0:ℝ)≤13/20)
    have hrn := Real.sqrt_nonneg (13/20)
    have hb : Real.sqrt (13/20)≤(1+Real.sqrt 5)/4 := by nlinarith
    exact hb.trans hm
  apply closedBall_subset_of_unit_support (convex_convexHull ℝ _)
    ((Set.finite_range (regularVertex n)).isCompact_convexHull ℝ)
  · exact ⟨regularVertex n ⟨0,hn0⟩,subset_convexHull ℝ _ (mem_range_self _)⟩
  · intro u hu
    obtain ⟨i,hi⟩ := regularVertex_support n hn0 u hu
    exact ⟨regularVertex n i,subset_convexHull ℝ _ (mem_range_self _),hcos.trans hi⟩

theorem regularHull_volume_gt_two (n : ℕ) (hn : 5≤n) :
    ENNReal.ofReal 2 < volume (regularHull n) := by
  have h : volume (Metric.closedBall (0:Plane) (Real.sqrt (13/20))) ≤ volume (regularHull n) :=
    measure_mono (regularHull_contains_inner_disk n hn)
  rw [EuclideanSpace.volume_closedBall_fin_two] at h
  have hr : ENNReal.ofReal (Real.sqrt (13/20)) ^ 2 * ENNReal.ofReal Real.pi =
      ENNReal.ofReal (13/20*Real.pi) := by
    rw [pow_two,← ENNReal.ofReal_mul (Real.sqrt_nonneg _),← sq,
      Real.sq_sqrt (by norm_num),← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤13/20)]
  rw [hr] at h
  apply lt_of_lt_of_le _ h
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0<(13/20:ℝ)*Real.pi)).mpr
    (by linarith [Real.pi_gt_d2])

/-- All geometric inputs now belong to the actual dissection, not an
additional hull-volume premise. -/
theorem regular_dissection_no_opposite_actual {k n : ℕ}
    (hn : 5≤n) (P : Fin k → Set Plane) (g : Fin k → Plane ≃ᵢ Plane) (s : ℝ)
    (hs : 0<s)
    (hp : ∀ i, ∃ T : Finset (Fin 3 → Plane), P i = ⋃ t ∈ T, convexHull ℝ (range t))
    (hA : (⋃ i, P i) = regularHull n) (hB : (⋃ i, g i '' P i) = rectangle s s)
    (hdA : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (hdB : Pairwise (fun i j => Disjoint (interior (g i '' P i)) (interior (g j '' P j)))) :
    ∀ i, ¬ (point2 0 0 ∈ g i '' P i ∧ point2 s s ∈ g i '' P i) ∧
    ¬ (point2 s 0 ∈ g i '' P i ∧ point2 0 s ∈ g i '' P i) :=
  regular_dissection_no_opposite P g s hs (regularHull_volume_gt_two n hn) hp hA hB hdA hdB

#print axioms unit_plane_polar
#print axioms nearest_regular_angle
#print axioms regularVertex_support
#print axioms closedBall_subset_of_unit_support
#print axioms regularHull_contains_inner_disk
#print axioms regularHull_volume_gt_two
#print axioms regular_dissection_no_opposite_actual

#print axioms finite_convex_union_null
#print axioms triangle_union_null
#print axioms isometry_volume_preserving
#print axioms isometry_volume_image
#print axioms isometry_image_null
#print axioms volume_union_of_disjoint_interiors
#print axioms polygonal_dissection_volume
#print axioms closed_subset_eq_of_volume_eq
#print axioms disjoint_interiors_of_null_inter
#print axioms rectangle_volume
#print axioms square_volume
#print axioms square_dist_sq_le
#print axioms normalized_packing_from_area
#print axioms nat_minimum_of_witness
#print axioms four_of_exclusion
#print axioms regularVertex_norm
#print axioms regularHull_in_unit_disk
#print axioms regularHull_dist_le
#print axioms connected_interior_nonempty
#print axioms opposite_main_dist_sq
#print axioms opposite_other_dist_sq
#print axioms image_no_opposite
#print axioms regular_dissection_no_opposite
#print axioms triangle_union_closed
#print axioms triangle_union_frontier_subset
#print axioms closed_cover_remove_null
#print axioms convex_empty_interior_null
#print axioms convex_cover_remove_empty_interior
end DudeneyReflections.E.Round5
