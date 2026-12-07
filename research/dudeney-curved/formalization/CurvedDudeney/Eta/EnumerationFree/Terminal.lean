import CurvedDudeney.Eta.EnumerationFree.Square
import CurvedDudeney.EnumerationFree.FiniteGraph

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Eta

open scoped BigOperators

/-- Concentration of the three triangle tips. The component index is
arbitrary; at most one component need not obey the angle congruence. -/
theorem three_tips_one_component {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι → ℕ) (exception : ι)
    (htotal : ∑ i, t i = 3)
    (hbal : ∀ i, i ≠ exception → t i % 3 = 0) :
    ∃ i, t i = 3 := by
  have hle (i : ι) : t i ≤ 3 := by
    rw [← htotal]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (t j)) (Finset.mem_univ i)
  by_cases H : ∃ i, t i = 3
  · exact H
  · have hz (i : ι) (hi : i ≠ exception) : t i = 0 := by
      have hne : t i ≠ 3 := fun he => H ⟨i,he⟩
      have hm := hbal i hi
      have hb := hle i
      omega
    have he : ∑ i, t i = t exception := by
      exact Finset.sum_eq_single exception (fun i _ hi => hz i hi)
        (fun hn => (hn (Finset.mem_univ exception)).elim)
    exact False.elim (H ⟨exception,he.symm.trans htotal⟩)

/-- The angle and degree identities force a three-leaf tree with one
trivalent vertex. This lemma does not assume a bound on the number of
other components, and uses no enumeration of graph shapes.
The physical realization of the identities is a separate obligation. -/
theorem three_tip_tree_of_component_counts {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t s leaves branches rank : ι → ℕ) (exception : ι)
    (htotal : ∑ i, t i = 3)
    (hangle : ∀ i, i ≠ exception → ∃ u v : ℤ,
      4*(t i : ℤ)+6*u = 3*(s i : ℤ)+6*v)
    (htip : ∀ i, t i ≤ leaves i)
    (hbranch : ∑ i, branches i ≤ 1)
    (heuler : ∀ i, (leaves i : ℤ) = 2-2*(rank i : ℤ)+(branches i : ℤ)) :
    ∃ i, t i = 3 ∧ leaves i = 3 ∧ branches i = 1 ∧ rank i = 0 := by
  have hbal (i : ι) (hi : i ≠ exception) : t i % 3 = 0 := by
    obtain ⟨u,v,he⟩ := hangle i hi
    omega
  obtain ⟨i,hi⟩ := three_tips_one_component t exception htotal hbal
  have hb : branches i ≤ 1 := le_trans
    (Finset.single_le_sum (fun j _ => Nat.zero_le (branches j)) (Finset.mem_univ i))
    hbranch
  have hl := htip i
  have he := heuler i
  exact ⟨i,hi,by omega,by omega,by omega⟩

/-- Once the component containing the three tips is known, all other
components have no trivalent vertices. -/
theorem other_component_branchless {ι : Type*} [Fintype ι] [DecidableEq ι]
    (branches : ι → ℕ) (i j : ι) (hij : i ≠ j)
    (hi : branches i = 1) (hbudget : ∑ k, branches k ≤ 1) :
    branches j = 0 := by
  have hsub : ({i,j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun k _ _ => Nat.zero_le (branches k))
  simp [Finset.sum_insert, hij] at hle
  omega

#print axioms three_tips_one_component
#print axioms three_tip_tree_of_component_counts
#print axioms other_component_branchless

end CurvedDudeney.Eta
