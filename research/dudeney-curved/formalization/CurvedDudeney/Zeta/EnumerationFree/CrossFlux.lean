import CurvedDudeney.Zeta.EnumerationFree.TerminalCapacity

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Zeta
open EnumerationFree
open scoped Classical BigOperators

section Flux
variable (A : ActualFiniteInstance)

/-- A class potential on endpoints gives a signed difference on each
actual interval occurrence, keeping both occurrences of every pair. -/
def endpointDifference (f : Fin A.classes.c → ℤ) (i : Fin (2*A.exterior.m)) : ℤ :=
  f (A.classes.classOf (A.exterior.next i))-f (A.classes.classOf i)

theorem endpointDifference_mate (P : PreservingData A.holonomy)
    (f : Fin A.classes.c → ℤ) (i : Fin (2*A.exterior.m)) :
    endpointDifference A f (A.exterior.mate i) = -endpointDifference A f i := by
  have h₀ := class_partner A.classes i false
  have h₁ := class_partner A.classes i true
  simp [ExteriorData.partnerVertex,P.reversed i] at h₀ h₁
  unfold endpointDifference
  rw [← h₀,← h₁]
  omega

/-- Telescope the oriented source boundary for any endpoint-class
potential. Only preservation of placement by the actual successor
permutation is required. -/
theorem source_difference_zero (f : Fin A.classes.c → ℤ) :
    (∑ i : Fin (2*A.exterior.m), if A.exterior.onSource i then
      endpointDifference A f i else 0)=0 := by
  classical
  let g : Fin (2*A.exterior.m) → ℤ := fun i =>
    if A.exterior.onSource i then f (A.classes.classOf i) else 0
  have hs (i : Fin (2*A.exterior.m)) :
      A.exterior.onSource (A.exterior.next i) ↔ A.exterior.onSource i := by
    unfold ExteriorData.onSource
    rw [A.exterior.nextPlacement]
  have he (i : Fin (2*A.exterior.m)) :
      (if A.exterior.onSource i then endpointDifference A f i else 0) =
        g (A.exterior.next i)-g i := by
    by_cases h : A.exterior.onSource i
    · have hn := (hs i).mpr h
      simp [g,endpointDifference,h,hn]
    · have hn : ¬ A.exterior.onSource (A.exterior.next i) := fun h' => h ((hs i).mp h')
      simp [g,h,hn]
  simp_rw [he]
  rw [Finset.sum_sub_distrib,Equiv.sum_comp A.exterior.next g,sub_self]

/-- The internal source pairs cancel by reversed matching, even when
they have coincident endpoint classes or parallel side incidences. -/
theorem source_internal_difference_zero (P : PreservingData A.holonomy)
    (f : Fin A.classes.c → ℤ) :
    (∑ i : Fin (2*A.exterior.m), if A.exterior.onSource i ∧
      A.exterior.onSource (A.exterior.mate i) then endpointDifference A f i else 0)=0 := by
  classical
  let g : Fin (2*A.exterior.m) → ℤ := fun i =>
    if A.exterior.onSource i ∧ A.exterior.onSource (A.exterior.mate i)
      then endpointDifference A f i else 0
  have h (i : Fin (2*A.exterior.m)) : g (exteriorMatePerm A i) = -g i := by
    change g (A.exterior.mate i) = -g i
    dsimp [g]
    rw [A.exterior.mate_involutive i]
    by_cases hi : A.exterior.onSource i <;>
      by_cases hj : A.exterior.onSource (A.exterior.mate i) <;>
      simp [hi,hj,endpointDifference_mate A P]
  have hsum := Equiv.sum_comp (exteriorMatePerm A) g
  simp_rw [h] at hsum
  rw [Finset.sum_neg_distrib] at hsum
  change (∑ i, g i)=0
  omega

/-- The class-valued oriented cross flux vanishes: subtract all internal
source pairs from the telescoping source boundary. This proves the
one-cross rule of section 9.2 and applies to arbitrary cross counts. -/
theorem source_cross_difference_zero (P : PreservingData A.holonomy)
    (f : Fin A.classes.c → ℤ) :
    (∑ i : Fin (2*A.exterior.m), if A.exterior.onSource i ∧
      ¬ A.exterior.onSource (A.exterior.mate i) then endpointDifference A f i else 0)=0 := by
  classical
  have he (i : Fin (2*A.exterior.m)) :
      (if A.exterior.onSource i then endpointDifference A f i else 0) =
      (if A.exterior.onSource i ∧ A.exterior.onSource (A.exterior.mate i)
        then endpointDifference A f i else 0)+
      (if A.exterior.onSource i ∧ ¬ A.exterior.onSource (A.exterior.mate i)
        then endpointDifference A f i else 0) := by
    by_cases hi : A.exterior.onSource i <;>
      by_cases hj : A.exterior.onSource (A.exterior.mate i) <;> simp [hi,hj]
  have hs := source_difference_zero A f
  simp_rw [he] at hs
  rw [Finset.sum_add_distrib,source_internal_difference_zero A P f,zero_add] at hs
  exact hs

/-- If a single cross interval leaves the source, its two actual
endpoints belong to the same class. No model or side profile appears. -/
theorem sole_cross_same_class (P : PreservingData A.holonomy)
    (i : Fin (2*A.exterior.m)) (hi : A.exterior.onSource i)
    (hm : ¬ A.exterior.onSource (A.exterior.mate i))
    (hu : ∀ j, A.exterior.onSource j →
      ¬ A.exterior.onSource (A.exterior.mate j) → j=i) :
    A.classes.classOf (A.exterior.next i)=A.classes.classOf i := by
  classical
  by_contra hne
  let f : Fin A.classes.c → ℤ := fun q => if q=A.classes.classOf i then 1 else 0
  have h := source_cross_difference_zero A P f
  rw [Finset.sum_eq_single i] at h
  · simp [hi,hm,endpointDifference,f,hne] at h
  · intro j _ hj
    have hn : ¬ (A.exterior.onSource j ∧ ¬ A.exterior.onSource (A.exterior.mate j)) :=
      fun h => hj (hu j h.1 h.2)
    exact if_neg hn
  · simp

end Flux
end CurvedDudeney.Zeta
