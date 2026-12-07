import CurvedDudeney.EnumerationFree.Area

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Epsilon
open EnumerationFree
open scoped BigOperators Matrix Classical

/-- Reindex a finite sum by the two occurrences of each actual pair.
No assumption about the number of pairs is needed. -/
theorem sum_two_occurrences {X V : Type} [Fintype X] [AddCommMonoid V]
    {m : ℕ} (p : X ≃ Fin m × Bool) (f : X → V) :
    (∑ i, f i) = ∑ e : Fin m, (f (p.symm (e,false)) + f (p.symm (e,true))) := by
  classical
  calc
    (∑ i, f i) = ∑ q : Fin m × Bool, f (p.symm q) :=
      (p.symm.sum_comp f).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro e _
      rw [show (Finset.univ : Finset Bool) = {false,true} by decide]
      simp

/-- Explicit numeral transport through the subfield inclusion. -/
theorem subfield_coe_two (K : Subfield ℝ) : ((2 : K) : ℝ)=2 := by
  change K.subtype (2 : K)=2
  exact map_ofNat K.subtype 2

section Pairs
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W}
  (E : ExteriorData S)

def firstOccurrence (e : Fin E.m) : Fin (2*E.m) := E.pairCount.symm (e,false)
def secondOccurrence (e : Fin E.m) : Fin (2*E.m) := E.pairCount.symm (e,true)

theorem mate_firstOccurrence (e : Fin E.m) :
    E.mate (firstOccurrence E e) = secondOccurrence E e := by
  apply E.pairCount.injective
  simp [firstOccurrence,secondOccurrence,E.pairCountExact]

theorem mate_secondOccurrence (e : Fin E.m) :
    E.mate (secondOccurrence E e) = firstOccurrence E e := by
  rw [← mate_firstOccurrence E e,E.mate_involutive]

theorem pair_length_eq (e : Fin E.m) :
    E.length (secondOccurrence E e) = E.length (firstOccurrence E e) := by
  rw [← mate_firstOccurrence E e,E.mateLength]

/-- The actual real lengths solve the prescribed integer side-pair matrix,
over any real coefficient subfield. A pair on the same side is counted twice. -/
theorem sidePair_actual (K : Subfield ℝ) :
    realMatrix (sidePairMatrix E K) *ᵥ pairLengths E =
      fun r => (Ttotals K r : ℝ) + equalAreaSide * (Stotals K r : ℝ) := by
  classical
  funext r
  change (∑ e : Fin E.m, (sidePairMatrix E K r e : ℝ)*pairLengths E e) = _
  calc
    _ = ∑ e : Fin E.m,
        ((if E.side (firstOccurrence E e)=r then E.length (firstOccurrence E e) else 0) +
         (if E.side (secondOccurrence E e)=r then E.length (secondOccurrence E e) else 0)) := by
      apply Finset.sum_congr rfl
      intro e _
      have hl := pair_length_eq E e
      change (↑((if E.side (firstOccurrence E e)=r then (1 : K) else 0) +
        (if E.side (secondOccurrence E e)=r then (1 : K) else 0)) : ℝ) *
        E.length (firstOccurrence E e) = _
      by_cases h : E.side (firstOccurrence E e)=r <;>
        by_cases h' : E.side (secondOccurrence E e)=r <;>
        simp [h,h',hl]
      all_goals ring
    _ = ∑ i : Fin (2*E.m), if E.side i=r then E.length i else 0 :=
      (sum_two_occurrences E.pairCount (fun i => if E.side i=r then E.length i else 0)).symm
    _ = sideDemand r := E.sideSum r
    _ = _ := by
      by_cases h : r.val<3 <;> norm_num [sideDemand,Ttotals,Stotals,h,subfield_coe_two]

/-- Recover the two separate feasible side-demand systems from actual
lengths; no positivity requirement is imposed on either solution. -/
theorem sidePair_separation (K : Subfield ℝ) (ha : equalAreaSide ∉ K) :
    (∃ x : Fin E.m → K, sidePairMatrix E K *ᵥ x=Ttotals K) ∧
    (∃ y : Fin E.m → K, sidePairMatrix E K *ᵥ y=Stotals K) :=
  separate_finite_system K equalAreaSide ha (sidePairMatrix E K)
    (Ttotals K) (Stotals K) (pairLengths E) (sidePair_actual E K)

def occurrenceWeight {K : Subfield ℝ} (x : Fin E.m → K)
    (i : Fin (2*E.m)) : ℝ := (x (E.pairCount i).1 : ℝ)

theorem occurrenceWeight_mate {K : Subfield ℝ} (x : Fin E.m → K)
    (i : Fin (2*E.m)) : occurrenceWeight E x (E.mate i) = occurrenceWeight E x i := by
  simp [occurrenceWeight,E.pairCountExact]

/-- A separated row gives its exact real signed side total. -/
theorem sidePair_decode_row {K : Subfield ℝ} (x : Fin E.m → K)
    (b : Fin 7 → K) (hx : sidePairMatrix E K *ᵥ x=b) (r : Fin 7) :
    (∑ i : Fin (2*E.m), if E.side i=r then occurrenceWeight E x i else 0) =
      (b r : ℝ) := by
  classical
  have hr := congrArg (fun v : Fin 7 → K => (v r : ℝ)) hx
  change (↑(∑ e : Fin E.m, sidePairMatrix E K r e*x e) : ℝ) = (b r : ℝ) at hr
  calc
    _ = ∑ e : Fin E.m,
        ((if E.side (firstOccurrence E e)=r then occurrenceWeight E x (firstOccurrence E e) else 0) +
         (if E.side (secondOccurrence E e)=r then occurrenceWeight E x (secondOccurrence E e) else 0)) :=
      sum_two_occurrences E.pairCount _
    _ = (↑(∑ e : Fin E.m, sidePairMatrix E K r e*x e) : ℝ) := by
      push_cast
      apply Finset.sum_congr rfl
      intro e _
      change _ = (↑((if E.side (firstOccurrence E e)=r then (1 : K) else 0) +
        (if E.side (secondOccurrence E e)=r then (1 : K) else 0)) : ℝ) * (x e : ℝ)
      simp only [occurrenceWeight,firstOccurrence,secondOccurrence,Equiv.apply_symm_apply]
      split_ifs <;> norm_num [subfield_coe_two]
      all_goals ring
    _ = _ := hr

end Pairs
end CurvedDudeney.Epsilon
