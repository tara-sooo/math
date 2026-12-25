import CurvedJ3.ExteriorReturn

/-! # Singular paths and separation of the regular return records -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Return
open Function Set Reversal
open scoped Classical

/-- Choose the first singular hit; the entire strict intermediate path
avoids both types of degree-one endpoint. The injection obtained by
cancelling visits therefore applies locally along these actual paths. -/
theorem singular_first_hit {X : Type*} {F : X → X} {E B : Set X} {x : X}
    (hx : x ∈ exceptional F E B) :
    ∃ n : ℕ, 0 < n ∧ F^[n] x ∈ B ∧ ∀ j, 0 < j → j < n → F^[j] x ∉ E ∪ B := by
  let P (n : ℕ) := 0 < n ∧ F^[n] x ∈ B ∧ ∀ j, 0 < j → j < n → F^[j] x ∉ E
  have hp : ∃ n, P n := hx.2
  let n := Nat.find hp
  obtain ⟨hn,hB,ha⟩ := (Nat.find_spec hp : P n)
  refine ⟨n,hn,hB,?_⟩
  intro j hj hjn H
  rcases H with h | h
  · exact ha j hj hjn h
  · have hp' : P j := ⟨hj,h,fun k hk hkj => ha k hk (hkj.trans hjn)⟩
    exact (not_le_of_gt hjn) (Nat.find_min' hp hp')

/-- Visits including time zero but excluding each path's final endpoint
cannot agree across different starts or time indices. -/
theorem same_regular_visit {X : Type*} {F : X → X} (hF : Injective F)
    {E B : Set X} {x x' y y' : X} {m n i j : ℕ} (hm : First F E B m x x')
    (hn : First F E B n y y') (hi : i < m) (hj : j < n)
    (he : F^[i] x = F^[j] y) : i = j ∧ x = y := by
  by_cases i0 : i = 0
  · subst i
    by_cases j0 : j = 0
    · subst j; exact ⟨rfl,he⟩
    · exact (hn.2.2.2.2 j (by omega) hj (Or.inl (he ▸ hm.1))).elim
  by_cases j0 : j = 0
  · subst j
    exact (hm.2.2.2.2 i (by omega) hi (Or.inl (he.symm ▸ hn.1))).elim
  exact first_arrival_injective hF hm.1 hn.1 (by omega) (by omega)
    (fun k hk hki hh => hm.2.2.2.2 k hk (hki.trans hi) (Or.inl hh))
    (fun k hk hkj hh => hn.2.2.2.2 k hk (hkj.trans hj) (Or.inl hh)) he

/-- If two visits coincide only after forgetting the placement tag (one
congruence edge), they are the very same edge traversed in reverse. -/
theorem reverse_regular_visit {X : Type*} {C I : X → X} {E B : Set X}
    (hC : Involutive C) (hI : Involutive I)
    (hE : ∀ p ∈ E, I p = p) (hB : ∀ p ∈ B, I p = p)
    {x x' y y' : X} {m n i j : ℕ} (hm : First (I ∘ C) E B m x x')
    (hn : First (I ∘ C) E B n y y') (hi : i < m) (hj : j < n)
    (he : C ((I ∘ C)^[i] x) = (I ∘ C)^[j] y) : i + j + 1 = m ∧ x' = y := by
  let F := I ∘ C
  let k := m-(i+1)
  have hkm : k < m := by dsimp [k]; omega
  have hmk : m-k = i+1 := by dsimp [k]; omega
  have hh := reverse_at (reverse_step hC hI) hkm.le x
  rw [hm.2.2.2.1,hE x' hm.2.1,hmk,iterate_succ_apply'] at hh
  change F^[k] x' = I (I (C (F^[i] x))) at hh
  rw [hI] at hh
  obtain ⟨hidx,hstart⟩ := same_regular_visit (hI.injective.comp hC.injective)
    (hm.reverse hC hI hE hB) hn hkm hj (hh.trans he)
  exact ⟨by dsimp [k] at hidx; omega,hstart⟩

#print axioms singular_first_hit
#print axioms same_regular_visit
#print axioms reverse_regular_visit
end RegularPolygonJordan.Return
