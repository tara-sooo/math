import Mathlib

/-!
Independent draft: NOT compiled in this session. No upstream imports.
Check with lake env lean research/dudeney-reflections/E/FoundationDraft.lean
-/
namespace DudeneyReflections.E

theorem separated_cover_card
    {X I J : Type*} [PseudoMetricSpace X] [Fintype I] [Fintype J]
    (v : I → X) (pieces : J → Set X) (D : ℝ)
    (hcover : ∀ i, ∃ j, v i ∈ pieces j)
    (hsep : ∀ i l, i ≠ l → D < dist (v i) (v l))
    (hdiam : ∀ j x y, x ∈ pieces j → y ∈ pieces j → dist x y ≤ D) :
    Fintype.card I ≤ Fintype.card J := by
  classical
  let f : I → J := fun i => Classical.choose (hcover i)
  have hf : ∀ i, v i ∈ pieces (f i) := fun i => Classical.choose_spec (hcover i)
  have hinj : Function.Injective f := by
    intro i l hil
    by_contra hne
    have hm : v l ∈ pieces (f i) := by
      rw [hil]
      exact hf l
    exact (not_lt_of_ge (hdiam (f i) (v i) (v l) (hf i) hm))
      (hsep i l hne)
  exact Fintype.card_le_of_injective f hinj

theorem three_corners_require_three
    {X : Type*} [PseudoMetricSpace X] {k : ℕ}
    (v : Fin 3 → X) (pieces : Fin k → Set X) (D : ℝ)
    (hD : D < 2)
    (hcover : ∀ i, ∃ j, v i ∈ pieces j)
    (hsep : ∀ i l, i ≠ l → dist (v i) (v l) = 2)
    (hdiam : ∀ j x y, x ∈ pieces j → y ∈ pieces j → dist x y ≤ D) :
    3 ≤ k := by
  have h := separated_cover_card v pieces D hcover
    (fun i l hne => by rw [hsep i l hne]; exact hD) hdiam
  simpa using h

/-- A piece owning a different corner cannot enter the open exclusion ball. -/
theorem other_corner_excluded
    {X : Type*} [PseudoMetricSpace X]
    (P : Set X) (v w x : X) (D : ℝ)
    (hvw : dist v w = 2)
    (hw : w ∈ P)
    (hdiam : ∀ y z, y ∈ P → z ∈ P → dist y z ≤ D)
    (hx : dist v x < 2 - D) :
    x ∉ P := by
  intro hmem
  have ht := dist_triangle v x w
  have hd := hdiam x w hmem hw
  linarith

theorem normalized_diagonal_lt_two
    (h D : ℝ) (hh : h ^ 2 = 3) (hD : D ^ 2 = 2 * h) : D < 2 := by
  have hlt : h < 2 := by
    by_contra! hn
    have hp : 0 ≤ (h - 2) * (h + 2) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  by_contra! hn
  have hp : 0 ≤ (D - 2) * (D + 2) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

#print axioms separated_cover_card
#print axioms three_corners_require_three
#print axioms other_corner_excluded
#print axioms normalized_diagonal_lt_two
end DudeneyReflections.E
