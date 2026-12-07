import CurvedDudeney.Epsilon.EnumerationFree.Frames

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Epsilon
open EnumerationFree
open scoped BigOperators Matrix Classical

/-- Group a sum by the fibers of any finite map. -/
theorem sum_by_fiber {X Y V : Type} [Fintype X] [Fintype Y]
    [AddCommMonoid V] (p : X → Y) (f : X → V) :
    (∑ i : X, f i) = ∑ j : Y, ∑ i : X, if p i=j then f i else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem equalAreaSide_lt_three_halves : equalAreaSide < 3/2 := by
  by_contra h
  have ha : (3/2 : ℝ)≤equalAreaSide := le_of_not_gt h
  have h2 : (3/2 : ℝ)*(3/2)≤equalAreaSide*equalAreaSide :=
    mul_le_mul ha ha (by norm_num) (by linarith only [ha])
  have h4 := mul_le_mul h2 h2 (by norm_num : 0≤(3/2 : ℝ)*(3/2))
    (mul_nonneg Zeta.equalAreaSide_pos.le Zeta.equalAreaSide_pos.le)
  nlinarith only [h4,Zeta.equalAreaSide_pow_four]

section Lengths
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W}
  (E : ExteriorData S)

theorem onSource_iff_side (i : Fin (2*E.m)) :
    E.onSource i ↔ (E.side i).val<3 := by
  unfold ExteriorData.onSource
  rw [E.placementExact]
  by_cases h : (E.side i).val<3 <;> simp [sidePlacement,h]

theorem faceOf_zero_iff (i : Fin (2*E.m)) :
    faceOf E i=0 ↔ E.onSource i := by
  unfold faceOf faceIndex ExteriorData.onSource
  cases h : (E.leaf i).val.1 <;> simp

/-- Weighted side sums hold for arbitrary occurrence weights, including
signed and zero weights after coefficient separation. -/
theorem weighted_side_sum (u : Fin (2*E.m) → ℝ) (f : Fin 7 → ℝ) :
    (∑ i : Fin (2*E.m), f (E.side i)*u i) =
      ∑ r : Fin 7, f r*(∑ i : Fin (2*E.m), if E.side i=r then u i else 0) := by
  classical
  rw [sum_by_fiber E.side (fun i => f (E.side i)*u i)]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : E.side i=r <;> simp [h]

theorem source_total (u : Fin (2*E.m) → ℝ) :
    (∑ i : Fin (2*E.m), if E.onSource i then u i else 0) =
      ∑ r : Fin 7, if r.val<3 then
        (∑ i : Fin (2*E.m), if E.side i=r then u i else 0) else 0 := by
  classical
  have h := weighted_side_sum E u (fun r => if r.val<3 then 1 else 0)
  simp only [ite_mul,one_mul,zero_mul,← onSource_iff_side E] at h
  exact h

theorem target_total (u : Fin (2*E.m) → ℝ) :
    (∑ i : Fin (2*E.m), if ¬ E.onSource i then u i else 0) =
      ∑ r : Fin 7, if ¬ r.val<3 then
        (∑ i : Fin (2*E.m), if E.side i=r then u i else 0) else 0 := by
  classical
  have h := weighted_side_sum E u (fun r => if ¬ r.val<3 then 1 else 0)
  simp only [ite_mul,one_mul,zero_mul,← onSource_iff_side E] at h
  exact h

theorem actual_source_total :
    (∑ i : Fin (2*E.m), if E.onSource i then E.length i else 0)=6 := by
  classical
  rw [source_total]
  simp only [E.sideSum]
  norm_num [Fin.sum_univ_succ,sideDemand]

theorem actual_target_total :
    (∑ i : Fin (2*E.m), if ¬ E.onSource i then E.length i else 0)=4*equalAreaSide := by
  classical
  rw [target_total]
  simp only [E.sideSum]
  norm_num [Fin.sum_univ_succ,sideDemand]
  all_goals ring

/-- The perimeter inequality forces an actual source-source pair, without
classifying pairings or using a candidate model. -/
theorem source_pair_exists :
    ∃ e : Fin E.m, faceOf E (firstOccurrence E e)=0 ∧
      faceOf E (secondOccurrence E e)=0 := by
  classical
  by_contra hn
  have hno (e : Fin E.m) :
      ¬ (E.onSource (firstOccurrence E e) ∧ E.onSource (secondOccurrence E e)) := by
    intro h
    exact hn ⟨e,(faceOf_zero_iff E _).2 h.1,(faceOf_zero_iff E _).2 h.2⟩
  have hle (e : Fin E.m) :
      ((if E.onSource (firstOccurrence E e) then E.length (firstOccurrence E e) else 0) +
       (if E.onSource (secondOccurrence E e) then E.length (secondOccurrence E e) else 0)) ≤
      ((if ¬ E.onSource (firstOccurrence E e) then E.length (firstOccurrence E e) else 0) +
       (if ¬ E.onSource (secondOccurrence E e) then E.length (secondOccurrence E e) else 0)) := by
    have hl := pair_length_eq E e
    have hp := E.positive (firstOccurrence E e)
    by_cases h0 : E.onSource (firstOccurrence E e)
    · by_cases h1 : E.onSource (secondOccurrence E e)
      · exact (hno e ⟨h0,h1⟩).elim
      · simp [h0,h1,hl]
    · by_cases h1 : E.onSource (secondOccurrence E e)
      · simp [h0,h1,hl]
      · simp only [h0,h1,if_false,not_false_eq_true,if_true,zero_add,hl]
        linarith only [hp]
  have h := Finset.sum_le_sum (fun e (_ : e∈Finset.univ) => hle e)
  simp only [firstOccurrence,secondOccurrence] at h
  rw [← sum_two_occurrences E.pairCount
      (fun i => if E.onSource i then E.length i else 0),
    ← sum_two_occurrences E.pairCount
      (fun i => if ¬ E.onSource i then E.length i else 0),
    actual_source_total E,actual_target_total E] at h
  linarith only [h,equalAreaSide_lt_three_halves]

end Lengths
end CurvedDudeney.Epsilon
