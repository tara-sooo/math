import CurvedJ3.PhysicalDynamics

/-! # The singular-cut charge stays outside every regular open strip
Regard both paths as first hits of the common terminal set E∪B. Their
last endpoints have different types. Direct and reversed coincidences
of congruence records are therefore both impossible. -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Return
open Set Function Reversal
open scoped Classical

theorem regular_union {A : Type*} {F : A → A} {E B : Set A} {n : ℕ} {x y : A}
    (H : First F E B n x y) : First F (E ∪ B) ∅ n x y := by
  refine ⟨Or.inl H.1,Or.inl H.2.1,H.2.2.1,H.2.2.2.1,?_⟩
  intro i hi hj
  simpa only [union_empty] using H.2.2.2.2 i hi hj

theorem exceptional_union {A : Type*} {F : A → A} {E B : Set A} {x : A}
    (H : x ∈ exceptional F E B) :
    ∃ m : ℕ, F^[m] x ∈ B ∧ First F (E ∪ B) ∅ m x (F^[m] x) := by
  obtain ⟨m,hm,hh,havoid⟩ := singular_first_hit H
  refine ⟨m,hh,Or.inl H.1,Or.inr hh,hm,rfl,?_⟩
  intro i hi hj
  simpa only [union_empty] using havoid i hi hj

/-- Open congruence records of a B-hit cannot agree with any regular
record, either directly or across the cylinder under congruence. -/
theorem singular_regular_disjoint {A : Type*} {C I : A → A} {E B : Set A}
    (cI : Involutive C) (sI : Involutive I) (fix : ∀ x ∈ E ∪ B, I x = x)
    (d : Disjoint E B) {m n i j : ℕ} {x y p q : A}
    (hB : y ∈ B) (hs : First (I ∘ C) (E ∪ B) ∅ m x y)
    (hr : First (I ∘ C) E B n p q) (hi : i<m) (hj : j<n) :
    (I ∘ C)^[i] x ≠ (I ∘ C)^[j] p ∧ C ((I ∘ C)^[i] x) ≠ (I ∘ C)^[j] p := by
  refine ⟨?_,?_⟩
  · intro h
    obtain ⟨_,rfl⟩ := same_regular_visit (sI.injective.comp cI.injective) hs (regular_union hr) hi hj h
    have he := (first_unique hs (regular_union hr)).2
    exact disjoint_left.mp d hr.2.1 (he ▸ hB)
  · intro h
    have he := (reverse_regular_visit cI sI fix (fun _ hz => hz.elim) hs (regular_union hr) hi hj h).2
    exact disjoint_left.mp d hr.1 (he ▸ hB)

#print axioms singular_regular_disjoint
end RegularPolygonJordan.Return

namespace RegularPolygonJordan.Dynamics
open Set Function CurvedDudeney Reversal
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3}

/-- The charge in the actual host is connected to its *own* originating
cut by a finite singular itinerary missing every regular strip, including
across owner congruences. Thus later components can count it locally. -/
theorem local_charge_record (d : System D) :
    ∃ g : ↥(Return.exceptional (F d) (exterior d) (singular d)) ↪ TaggedInterior d,
      ∀ x, ∃ n : ℕ, 0 < n ∧ (F d)^[n] x.1 ∈ singular d ∧
        (g x).1 = (((F d)^[n] x.1).1.1,((F d)^[n] x.1).1.2.2) ∧
        (∀ i, 0 < i → i < n → (F d)^[i] x.1 ∉ exterior d ∪ singular d) ∧
        ∀ {m : ℕ} {p q : State d}, First (F d) (exterior d) (singular d) m p q →
          ∀ i < n, ∀ j < m,
            (F d)^[i] x.1 ≠ (F d)^[j] p ∧ congruence d ((F d)^[i] x.1) ≠ (F d)^[j] p := by
  obtain ⟨g,hg⟩ := anchored_exceptional d
  refine ⟨g,?_⟩
  intro x
  obtain ⟨n,hn,hB,hno,hanchor⟩ := hg x
  have hS : First (F d) (exterior d ∪ singular d) ∅ n x.1 ((F d)^[n] x.1) :=
    ⟨Or.inl x.2.1,Or.inr hB,hn,rfl,fun i h1 h2 => by simpa only [union_empty] using hno i h1 h2⟩
  refine ⟨n,hn,hB,hanchor,hno,?_⟩
  intro m p q hr i hi j hj
  exact Return.singular_regular_disjoint (congruence_involutive d) (seam_involutive d)
    (fun z hz => (fixed_iff_terminal d z).mpr hz) (terminal_disjoint d) hB hS hr hi hj

#print axioms local_charge_record
end RegularPolygonJordan.Dynamics
