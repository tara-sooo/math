import Mathlib.Topology.Baire.Lemmas
import Mathlib.Data.Finset.Card

/-! # Exact coverage from the off-graph multiplicity formula

This final topological step of simultaneous replacement is stated for an
arbitrary finite family of regular-closed sets and an arbitrary dense
testing set. Neither measure-zero boundaries nor local finiteness of the
graph on the testing set are assumed. -/
noncomputable section
open Set
namespace CurvedJ3.PolyReplace

variable {X ι : Type*} [TopologicalSpace X] [Finite ι]

/-- A regular closed set is determined by its open interior on a dense set.
A closed target containing the tested interior contains the entire set. -/
theorem closed_contains_of_dense_interior {D P A : Set X} (hD : Dense D)
    (hP : closure (interior P) = P) (hA : IsClosed A)
    (h : interior P ∩ D ⊆ A) : P ⊆ A := by
  have hin : interior P ⊆ A :=
    (hD.open_subset_closure_inter isOpen_interior).trans (closure_minimal h hA)
  exact hP ▸ closure_minimal hin hA

/-- Exact closed union and disjoint ambient interiors from an off-graph
one-owner test. This expresses the implication used *after* winding or
crossing calculations; it does not assume those calculations for an
actual redrawing. -/
theorem exact_cover_of_dense_test (D H : Set X) (P : ι → Set X) (hD : Dense D)
    (hH : closure (interior H) = H)
    (hP : ∀ i, closure (interior (P i)) = P i)
    (hinside : ∀ x ∈ D, x ∈ interior H ↔ ∃ i, x ∈ interior (P i))
    (hunique : ∀ x ∈ D, ∀ i j, x ∈ interior (P i) → x ∈ interior (P j) → i=j) :
    (⋃ i, P i) = H ∧ Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))) := by
  have hHC : IsClosed H := hH ▸ isClosed_closure
  have hPC : ∀ i, IsClosed (P i) := fun i => hP i ▸ isClosed_closure
  constructor
  · apply Subset.antisymm
    · apply iUnion_subset
      intro i
      apply closed_contains_of_dense_interior hD (hP i) hHC
      rintro x ⟨hxi,hxD⟩
      exact interior_subset ((hinside x hxD).mpr ⟨i,hxi⟩)
    · apply closed_contains_of_dense_interior hD hH (isClosed_iUnion_of_finite hPC)
      rintro x ⟨hxi,hxD⟩
      obtain ⟨i,hi⟩ := (hinside x hxD).mp hxi
      exact mem_iUnion.mpr ⟨i,interior_subset hi⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨y,hyD,hy⟩ := hD.exists_mem_open (isOpen_interior.inter isOpen_interior)
      ⟨x,hxi,hxj⟩
    exact hij (hunique y hyD i j hy.1 hy.2)

end CurvedJ3.PolyReplace

#print axioms CurvedJ3.PolyReplace.exact_cover_of_dense_test
