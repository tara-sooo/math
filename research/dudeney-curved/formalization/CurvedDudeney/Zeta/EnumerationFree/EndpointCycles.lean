import CurvedDudeney.RoundFive
import Mathlib.GroupTheory.Perm.Cycle.Basic

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Zeta
open EnumerationFree
open scoped Classical BigOperators

section Cycles

variable (A : ActualFiniteInstance)

/-- The actual fixed-point-free pairing, with edge occurrences retained. -/
def exteriorMatePerm : Equiv.Perm (Fin (2*A.exterior.m)) :=
  ⟨A.exterior.mate, A.exterior.mate, A.exterior.mate_involutive,
    A.exterior.mate_involutive⟩

/-- Section 7.1: the boundary permutation in the preserving regime. -/
def endpointPerm : Equiv.Perm (Fin (2*A.exterior.m)) :=
  A.exterior.next * exteriorMatePerm A

theorem endpointPerm_apply (i : Fin (2*A.exterior.m)) :
    endpointPerm A i=A.exterior.next (A.exterior.mate i) := rfl

theorem class_step (P : PreservingData A.holonomy) (i : Fin (2*A.exterior.m)) :
    A.classes.classOf i=A.classes.classOf (endpointPerm A i) := by
  have h := class_partner A.classes i false
  simpa [ExteriorData.partnerVertex, P.reversed i, endpointPerm_apply] using h

/-- The two endpoint links are precisely a step of sigma*pi or its reverse.
This identifies the actual equivalence classes without a surface model. -/
theorem endpointRelation_sameCycle (P : PreservingData A.holonomy)
    {i j : Fin (2*A.exterior.m)} (h : A.exterior.endpointRelation i j) :
    (endpointPerm A).SameCycle i j := by
  have step (k : Fin (2*A.exterior.m)) :
      (endpointPerm A).SameCycle k (A.exterior.next (A.exterior.mate k)) := by
    rw [← endpointPerm_apply]
    exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _)
  have link (k : Fin (2*A.exterior.m)) (b : Bool) :
      (endpointPerm A).SameCycle (if b then A.exterior.next k else k)
        (A.exterior.partnerVertex k b) := by
    cases b
    · simpa [ExteriorData.partnerVertex, P.reversed k] using step k
    · have hs := (step (A.exterior.mate k)).symm
      rw [A.exterior.mate_involutive k] at hs
      simpa [ExteriorData.partnerVertex, P.reversed k] using hs
  rcases h with ⟨k,b,rfl,rfl⟩ | ⟨k,b,rfl,rfl⟩
  · exact link k b
  · exact (link k b).symm

theorem class_iff_sameCycle (P : PreservingData A.holonomy)
    (i j : Fin (2*A.exterior.m)) :
    A.classes.classOf i=A.classes.classOf j ↔ (endpointPerm A).SameCycle i j := by
  constructor
  · intro h
    have hp := (A.classes.exactClass i j).mp h
    clear h
    induction hp with
    | refl => exact Equiv.Perm.SameCycle.refl _ _
    | tail _ hstep ih => exact ih.trans (endpointRelation_sameCycle A P hstep)
  · intro h
    obtain ⟨n,hn⟩ := h.exists_nat_pow_eq
    rw [← hn]
    clear h hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (class_step A P _)

/-- A reversed adjacent pair is equivalent to a singleton endpoint class. -/
theorem singleton_iff_adjacent (P : PreservingData A.holonomy)
    (i : Fin (2*A.exterior.m)) :
    (∀ j, A.classes.classOf j=A.classes.classOf i → j=i) ↔
      A.exterior.mate i=A.exterior.next.symm i := by
  constructor
  · intro h
    exact singleton_adjacent_pair A.classes i h (P.reversed i)
  · intro h j hj
    have hf : endpointPerm A i=i := by
      rw [endpointPerm_apply,h,A.exterior.next.apply_symm_apply]
    exact ((class_iff_sameCycle A P j i).mp hj).eq_of_right hf

/-- If two distinct starts are singleton classes, their adjacent pairs
cannot share a member. This uses only involutivity and fixed-point freeness. -/
theorem singleton_pairs_disjoint (P : PreservingData A.holonomy)
    {i j : Fin (2*A.exterior.m)} (hne : i≠j)
    (hi : ∀ k, A.classes.classOf k=A.classes.classOf i → k=i)
    (hj : ∀ k, A.classes.classOf k=A.classes.classOf j → k=j)
    (hnext : ∀ k, A.exterior.next (A.exterior.next k)≠k) :
    Disjoint ({i,A.exterior.mate i} : Finset _) {j,A.exterior.mate j} := by
  classical
  have h₁ := (singleton_iff_adjacent A P i).mp hi
  have h₂ := (singleton_iff_adjacent A P j).mp hj
  have hcross : A.exterior.mate i≠j := by
    intro h
    have hij : A.exterior.next j=i := by rw [← h,h₁,A.exterior.next.apply_symm_apply]
    have hji : A.exterior.mate j=i := by rw [← h,A.exterior.mate_involutive]
    have hji' : A.exterior.next i=j := by rw [← hji,h₂,A.exterior.next.apply_symm_apply]
    exact hnext i (by rw [hji',hij])
  have hcross' : i≠A.exterior.mate j := by
    intro h
    exact hcross (by rw [h,A.exterior.mate_involutive])
  have hm : A.exterior.mate i≠A.exterior.mate j :=
    fun h => hne (A.exterior.mate_involutive.injective h)
  apply Finset.disjoint_left.mpr
  intro x hx hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with h | h
  · exact hne h
  · exact hcross' h
  · exact hcross h
  · exact hm h

/-- A unique unordered endpoint type in a residual union of complete
pairs is impossible (the final section 9 obstruction). -/
theorem unique_endpoint_type_impossible (U : Finset (Fin (2*A.exterior.m)))
    (hU : ∀ i, i∈U → A.exterior.mate i∈U)
    (t : Finset (Fin A.classes.c))
    (h : (U.filter (fun i => endpointType A.classes i=t)).card=1) : False := by
  obtain ⟨n,hn⟩ := endpoint_type_even A.classes U hU t
  omega

end Cycles

section Lengths

variable (A : ActualFiniteInstance)

/-- Any collection of intervals on one side has length at most the
whole side. No equality or positivity of individual separated lengths
is used; these are the actual geometric lengths. -/
theorem subset_side_length_le (r : Fin 7)
    (U : Finset (Fin (2*A.exterior.m))) (h : ∀ i∈U, A.exterior.side i=r) :
    (∑ i ∈ U, A.exterior.length i) ≤ sideDemand r := by
  classical
  rw [← A.exterior.sideSum r]
  calc
    (∑ i ∈ U, A.exterior.length i) =
        ∑ i ∈ U, if A.exterior.side i=r then A.exterior.length i else 0 := by
          apply Finset.sum_congr rfl
          intro i hi
          simp [h i hi]
    _ ≤ ∑ i : Fin (2*A.exterior.m), if A.exterior.side i=r then A.exterior.length i else 0 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
          intro i _ _
          split
          · exact (A.exterior.positive i).le
          · exact le_rfl

theorem interval_length_le (i : Fin (2*A.exterior.m)) :
    A.exterior.length i ≤ sideDemand (A.exterior.side i) := by
  simpa using subset_side_length_le A (A.exterior.side i) {i} (by simp)

theorem full_side_length (r : Fin 7) (hd : A.exterior.sideDegree r=1)
    {i : Fin (2*A.exterior.m)} (hi : A.exterior.side i=r) :
    A.exterior.length i=sideDemand r := by
  classical
  have hl : (A.exterior.sideOrder r).length=1 := hd
  obtain ⟨j,hj⟩ := List.length_eq_one_iff.mp hl
  have huniq : ∀ k, A.exterior.side k=r → k=i := by
    intro k hk
    have hm := (A.exterior.sideExact r k).2 hk
    have him := (A.exterior.sideExact r i).2 hi
    simp only [hj,List.mem_singleton] at hm him
    exact hm.trans him.symm
  rw [← A.exterior.sideSum r]
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · intro j _ hj'
    simp [show A.exterior.side j≠r from fun h => hj' (huniq j h)]
  · simp

/-- A strictly shorter proper interval cannot be the mate of a full
side of the same demand, regardless of the rest of the pairing. -/
theorem full_side_mate_not_proper (r s : Fin 7)
    (hd : A.exterior.sideDegree r=1) (hDemand : sideDemand r=sideDemand s)
    {i j : Fin (2*A.exterior.m)} (hi : A.exterior.side i=r)
    (hm : A.exterior.side (A.exterior.mate i)=s)
    (hj : A.exterior.side j=s) (hne : j≠A.exterior.mate i) : False := by
  have h := subset_side_length_le A s {j,A.exterior.mate i} (by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption)
  rw [Finset.sum_insert (by simpa using hne),Finset.sum_singleton,
    A.exterior.mateLength, full_side_length A r hd hi,hDemand] at h
  linarith [A.exterior.positive j]

end Lengths

end CurvedDudeney.Zeta
