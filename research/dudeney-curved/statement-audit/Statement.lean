import Mathlib

/-!
# Curved Dudeney: proposed formal statement (2026-12-04 JST)

This is a statement-only draft for independent semantic and Lean API audit.
The named targets below are definitions of propositions, not proofs of them.
No axioms, `sorry`, or assumptions of boundary regularity are introduced.
-/

noncomputable section

namespace CurvedDudeney

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A closed topological disk embedded in the real plane. The intended
equivalence with the curve plus its bounded complementary component is an
audit obligation (Jordan–Schönflies), not an extra axiom or hypothesis. -/
def IsJordanPiece (A : Set Plane) : Prop :=
  ∃ f : ↥(Metric.closedBall (0 : Plane) (1 : ℝ)) → Plane,
    Continuous f ∧ Function.Injective f ∧ Set.range f = A

/-- Exactly k nondegenerate closed Jordan pieces; overlaps on boundaries
are allowed. Both covers are exact set equalities, with pairwise disjoint
ambient interiors in each placement. Each move is a surjective Euclidean
isometry, with no orientation restriction. -/
def JordanDissectsInto (T S : Set Plane) (k : ℕ) : Prop :=
  ∃ pieces : Fin k → Set Plane,
  ∃ g : Fin k → (Plane ≃ᵢ Plane),
    (∀ i, IsJordanPiece (pieces i)) ∧
    (⋃ i, pieces i) = T ∧
    (⋃ i, g i '' pieces i) = S ∧
    Pairwise (fun i j =>
      Disjoint (interior (pieces i)) (interior (pieces j))) ∧
    Pairwise (fun i j =>
      Disjoint (interior (g i '' pieces i)) (interior (g j '' pieces j)))

/-- Closed equilateral triangle with vertices (0,0), (2,0), (1,√3). -/
def triangle : Set Plane :=
  {x | 0 ≤ x 1 ∧
       x 1 ≤ Real.sqrt 3 * x 0 ∧
       x 1 ≤ Real.sqrt 3 * (2 - x 0)}

/-- Axis-aligned closed square of side s; intended for s > 0. -/
def square (s : ℝ) : Set Plane :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ s ∧ 0 ≤ x 1 ∧ x 1 ≤ s}

/-- Positive fourth root of 3. Thus the square and triangle have area √3. -/
def equalAreaSide : ℝ := Real.sqrt (Real.sqrt 3)

/-- Primary lower bound, at fixed equal-area normalization. -/
def LowerBound : Prop :=
  ∀ k : ℕ, k < 4 → ¬ JordanDissectsInto triangle (square equalAreaSide) k

/-- The classical four-piece construction supplies the upper bound,
after proving that its pieces satisfy IsJordanPiece. -/
def UpperBound : Prop :=
  JordanDissectsInto triangle (square equalAreaSide) 4

/-- Main target. -/
def MinimumFour : Prop := UpperBound ∧ LowerBound

/-- Separate stronger formulation allowing an initially unspecified positive
square side. No boundary-measure-zero premise is imposed. -/
def ArbitraryScaleLowerBound : Prop :=
  ∀ s : ℝ, 0 < s → ∀ k : ℕ, k < 4 →
    ¬ JordanDissectsInto triangle (square s) k

/-- Auxiliary area-rigidity target for the variable-side formulation.
This is not used as an assumption in any definition above. -/
def SquareSideRigidity : Prop :=
  ∀ (s : ℝ) (k : ℕ), 0 < s →
    JordanDissectsInto triangle (square s) k → s = equalAreaSide

end CurvedDudeney

end
