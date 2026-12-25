import CurvedJ3.DenseCover
import Mathlib.Topology.Connected.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Set.Card

/-!
# From one witness per face to exact global coverage

The only numerical input is an upper bound for the number of actual
connected components of the off-graph set. For two embeddings of the
same connected finite graph on the sphere this is the number supplied
by Euler's formula. The conclusion is exact closed coverage and
pairwise disjoint ambient interiors, not parity alone.
-/
noncomputable section
open Set
namespace CurvedJ3.PolyReplace

/-- The connected components of `D` actually containing a point of `D`;
the empty connected component of a point outside `D` is not counted. -/
def actualFaces {X : Type*} [TopologicalSpace X] (D : Set X) : Set (Set X) :=
  range (fun x : D => connectedComponentIn D x.val)

theorem component_interior_bit {X : Type*} [TopologicalSpace X] {D A : Set X}
    (hd : Disjoint D (frontier A)) {x y : X} (hx : x ∈ D) (hy : y ∈ D)
    (he : connectedComponentIn D x = connectedComponentIn D y) :
    x ∈ interior A ↔ y ∈ interior A := by
  let C := connectedComponentIn D x
  have hcx : x ∈ C := mem_connectedComponentIn hx
  have hcy : y ∈ C := by change y ∈ connectedComponentIn D x; rw [he]; exact mem_connectedComponentIn hy
  have hsub : C ⊆ interior A ∪ (closure A)ᶜ := by
    intro z hz
    by_cases hi : z ∈ interior A
    · exact Or.inl hi
    · refine Or.inr fun ha => ?_
      exact Set.disjoint_left.mp hd (connectedComponentIn_subset D x hz)
        (show z ∈ frontier A from ⟨ha,hi⟩)
  have hsep : Disjoint (interior A) (closure A)ᶜ :=
    Set.disjoint_left.mpr fun _ ha hh => hh (subset_closure (interior_subset ha))
  rcases (isPreconnected_connectedComponentIn (F:=D) (x:=x)).subset_or_subset isOpen_interior
    isClosed_closure.isOpen_compl hsep hsub with h | h
  · exact ⟨fun _ => h hcy,fun _ => h hcx⟩
  · exact ⟨fun hxi => ((h hcx) (subset_closure (interior_subset hxi))).elim,
      fun hyi => ((h hcy) (subset_closure (interior_subset hyi))).elim⟩

/-- Use k finite interior witnesses and an exterior witness. All membership
on the full off-graph set follows from the witness membership table.
The target's global count is recovered rather than imposed. -/
theorem exact_cover_of_face_witnesses {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (D H : Set X) (P : ι → Set X) (hD : Dense D)
    (hH : closure (interior H) = H) (hP : ∀ i, closure (interior (P i)) = P i)
    (hdH : Disjoint D (frontier H)) (hdP : ∀ i, Disjoint D (frontier (P i)))
    (hfin : (actualFaces D).Finite)
    (hEuler : (actualFaces D).ncard ≤ Nat.card (Option ι))
    (w : Option ι → X) (hwD : ∀ l, w l ∈ D)
    (hwH : ∀ l, w l ∈ interior H ↔ l ≠ none)
    (hwP : ∀ l i, w l ∈ interior (P i) ↔ l = some i) :
    (⋃ i, P i) = H ∧ Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))) := by
  classical
  letI : Finite (actualFaces D) := hfin
  let face : Option ι → ↥(actualFaces D) := fun l =>
    ⟨connectedComponentIn D (w l),⟨⟨w l,hwD l⟩,rfl⟩⟩
  have hinj : Function.Injective face := by
    intro l m eqf
    have he : connectedComponentIn D (w l) = connectedComponentIn D (w m) :=
      congrArg Subtype.val eqf
    cases l with
    | some i =>
      exact ((hwP m i).mp ((component_interior_bit (hdP i) (hwD _) (hwD _) he).mp
        ((hwP (some i) i).mpr rfl))).symm
    | none =>
      cases m with
      | none => rfl
      | some i =>
        exact (hwP none i).mp ((component_interior_bit (hdP i) (hwD _) (hwD _) he).mpr
          ((hwP (some i) i).mpr rfl))
  have hsurj : Function.Surjective face := (hinj.bijective_of_nat_card_le hEuler).surjective
  have ex (x : X) (hx : x ∈ D) :
      ∃ l, connectedComponentIn D (w l)=connectedComponentIn D x := by
    obtain ⟨l,hl⟩ := hsurj ⟨connectedComponentIn D x,⟨⟨x,hx⟩,rfl⟩⟩
    exact ⟨l,congrArg Subtype.val hl⟩
  apply exact_cover_of_dense_test D H P hD hH hP
  · intro x hx
    obtain ⟨l,hl⟩ := ex x hx
    have hbit := component_interior_bit hdH (hwD l) hx hl
    have hbitP (i : ι) := component_interior_bit (hdP i) (hwD l) hx hl
    constructor
    · intro hxin
      have hL := (hwH l).mp (hbit.mpr hxin)
      cases l with
      | none => exact (hL rfl).elim
      | some i => exact ⟨i,(hbitP i).mp ((hwP _ i).mpr rfl)⟩
    · rintro ⟨i,hi⟩
      have hL := (hwP l i).mp ((hbitP i).mpr hi)
      exact hbit.mp ((hwH l).mpr (by rw [hL]; simp))
  · intro x hx i j hi hj
    obtain ⟨l,hl⟩ := ex x hx
    have h1 := (hwP l i).mp ((component_interior_bit (hdP i) (hwD l) hx hl).mpr hi)
    have h2 := (hwP l j).mp ((component_interior_bit (hdP j) (hwD l) hx hl).mpr hj)
    exact Option.some.inj (h1.symm.trans h2)

end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.exact_cover_of_face_witnesses
