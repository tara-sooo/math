import CurvedDudeney.Zeta.EnumerationFree.CrossFlux

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Zeta
open EnumerationFree
open scoped Classical BigOperators

section LengthBudget
variable (A : ActualFiniteInstance)

theorem scale_lt_three_halves : equalAreaSide<(3/2 : ℝ) := by
  by_contra hn
  have hle : (3/2 : ℝ)≤equalAreaSide := le_of_not_gt hn
  have h4 : (3/2 : ℝ)^4≤equalAreaSide^4 :=
    pow_le_pow_left₀ (by norm_num) hle 4
  rw [equalAreaSide_pow_four] at h4
  norm_num at h4

/-- Cardinality of the actual source rows, via the proved
one-tip-per-side bijection and the source-tip inventory. -/
theorem triangle_side_count :
    (Finset.univ.filter (fun r : Fin 7 => r.val<3)).card=3 := by
  classical
  have h := classT_total A
  unfold classT at h
  rw [classCount_total A] at h
  have ht := Gamma.exterior_tip_card A.exterior (fun r => r.val<3)
  have he : (Finset.univ.filter
      (fun i => A.exterior.onSource i ∧ A.exterior.tip i)) =
      Finset.univ.filter (fun i => A.exterior.tip i ∧ (A.exterior.side i).val<3) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Gamma.exterior_source_side]
    tauto
  rw [he,ht] at h
  exact h

theorem square_side_count :
    (Finset.univ.filter (fun r : Fin 7 => ¬ r.val<3)).card=4 := by
  classical
  have h := classS_total A
  unfold classS at h
  rw [classCount_total A] at h
  have ht := Gamma.exterior_tip_card A.exterior (fun r => ¬ r.val<3)
  have he : (Finset.univ.filter
      (fun i => ¬ A.exterior.onSource i ∧ A.exterior.tip i)) =
      Finset.univ.filter (fun i => A.exterior.tip i ∧ ¬ (A.exterior.side i).val<3) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Gamma.exterior_source_side]
    tauto
  rw [he,ht] at h
  exact h

def sourceRows : Finset (Fin 7) := Finset.univ.filter (fun r => r.val<3)
def targetRows : Finset (Fin 7) := Finset.univ.filter (fun r => ¬ r.val<3)

theorem source_row_length :
    (∑ i ∈ sideIntervals A sourceRows, A.exterior.length i)=6 := by
  classical
  rw [sideIntervals_length A,sideDemand_sum]
  have hT : sourceSideCount sourceRows=3 := by
    unfold sourceSideCount sourceRows
    rw [Finset.filter_filter]
    simpa using triangle_side_count A
  have hS : targetSideCount sourceRows=0 := by
    unfold targetSideCount sourceRows
    rw [Finset.filter_filter]
    simp
  rw [hT,hS]
  norm_num

theorem target_row_length :
    (∑ i ∈ sideIntervals A targetRows, A.exterior.length i)=4*equalAreaSide := by
  classical
  rw [sideIntervals_length A,sideDemand_sum]
  have hS : targetSideCount targetRows=4 := by
    unfold targetSideCount targetRows
    rw [Finset.filter_filter]
    simpa using square_side_count A
  have hT : sourceSideCount targetRows=0 := by
    unfold sourceSideCount targetRows
    rw [Finset.filter_filter]
    simp
  rw [hT,hS]
  ring

/-- A T-T pair is forced by total perimeter capacity. This supplies
the mixed reflection argument and the identity-frame obstruction,
without making a hypothesis about which side receives the pair. -/
theorem exists_source_source_pair :
    ∃ i : Fin (2*A.exterior.m), A.exterior.onSource i ∧
      A.exterior.onSource (A.exterior.mate i) := by
  classical
  by_contra hn
  let U := sideIntervals A sourceRows
  let V := sideIntervals A targetRows
  have hsub : U.image A.exterior.mate⊆V := by
    intro j hj
    obtain ⟨i,hi,hij⟩ := Finset.mem_image.mp hj
    have hsi : A.exterior.onSource i := by
      apply (Gamma.exterior_source_side A.exterior i).mpr
      simpa [U,sideIntervals,sourceRows] using hi
    have hmi : ¬ A.exterior.onSource (A.exterior.mate i) := fun h =>
      hn ⟨i,hsi,h⟩
    have hnt : ¬ (A.exterior.side (A.exterior.mate i)).val<3 :=
      fun h => hmi ((Gamma.exterior_source_side A.exterior _).mpr h)
    rw [← hij]
    simpa [V,sideIntervals,targetRows] using hnt
  have hle : (∑ i ∈ U.image A.exterior.mate, A.exterior.length i) ≤
      ∑ i ∈ V, A.exterior.length i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => (A.exterior.positive i).le)
  rw [Finset.sum_image (fun i _ j _ h => A.exterior.mate_involutive.injective h)] at hle
  simp_rw [A.exterior.mateLength] at hle
  change (∑ i ∈ sideIntervals A sourceRows,A.exterior.length i) ≤
    ∑ i ∈ sideIntervals A targetRows,A.exterior.length i at hle
  rw [source_row_length A,target_row_length A] at hle
  linarith only [hle,scale_lt_three_halves]

end LengthBudget
end CurvedDudeney.Zeta
