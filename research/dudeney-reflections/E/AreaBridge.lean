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
end DudeneyReflections.E.Round5
