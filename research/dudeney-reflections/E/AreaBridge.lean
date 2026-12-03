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
  rw [← hi, ← image_diff g.injective, isometry_volume_image, h]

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
      rw [← (g i).toHomeomorph.image_interior (P i)]
      exact (isometry_volume_image (g i) (interior (P i))).symm
    _ = volume B := by
      rw [← hB, volume_union_of_disjoint_interiors (fun i => g i '' P i)
        (fun i => isometry_image_null (g i) (P i) (hn i)) hdB]

end Measure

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
#print axioms nat_minimum_of_witness
#print axioms four_of_exclusion
end DudeneyReflections.E.Round5
