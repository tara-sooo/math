import Mathlib

/-!
# Curved Dudeney: independently audited statement (2026-12-04 JST)

Definition-only target, not a proof of minimality. The canonical piece predicate
now literally uses a Jordan curve and its bounded complementary component.
The closed-disk embedding predicate from the initial draft is retained separately.
Their classical mathematical equivalence is proved in INDEPENDENT-AUDIT.md;
the Lean equivalence proof is not supplied here.
-/

set_option autoImplicit false
noncomputable section

namespace CurvedDudeney

open Set

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- An arbitrary simple closed curve, with no regularity restriction. -/
def IsJordanCurve (C : Set Plane) : Prop :=
  ∃ f : ↥(Metric.sphere (0 : Plane) (1 : ℝ)) → Plane,
    Continuous f ∧ Function.Injective f ∧ Set.range f = C

/-- Union of bounded connected components of the complement. For a Jordan
curve this is exactly its unique bounded complementary component. -/
def jordanInside (C : Set Plane) : Set Plane :=
  {x | x ∉ C ∧ Bornology.IsBounded (connectedComponentIn Cᶜ x)}

/-- The original curve-plus-bounded-interior definition, including the curve. -/
def IsJordanPiece (A : Set Plane) : Prop :=
  ∃ C : Set Plane, IsJordanCurve C ∧ A = C ∪ jordanInside C

/-- The closed-disk embedding formulation in the initial statement draft. -/
def IsJordanDisk (A : Set Plane) : Prop :=
  ∃ f : ↥(Metric.closedBall (0 : Plane) (1 : ℝ)) → Plane,
    Continuous f ∧ Function.Injective f ∧ Set.range f = A

/-- A separate adapter target, not an axiom or a proved theorem. -/
def JordanDiskEquivalence : Prop :=
  ∀ A : Set Plane, IsJordanDisk A ↔ IsJordanPiece A

/-- Consequences needed by the proof architecture; not assumed by the pieces. -/
def JordanPieceTopology : Prop :=
  ∀ A : Set Plane, IsJordanPiece A →
    IsCompact A ∧ (interior A).Nonempty ∧
    IsConnected (interior A) ∧ closure (interior A) = A ∧
    IsJordanCurve (frontier A)

/-- Exactly k nondegenerate closed Jordan pieces; both exact covers and
pairwise disjoint ambient interiors. Arbitrary Euclidean isometries,
including orientation-reversing ones. -/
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

/-- Positive fourth root of 3. Both outer polygons have area √3. -/
def equalAreaSide : ℝ := Real.sqrt (Real.sqrt 3)

def LowerBound : Prop :=
  ∀ k : ℕ, k < 4 → ¬ JordanDissectsInto triangle (square equalAreaSide) k

def UpperBound : Prop :=
  JordanDissectsInto triangle (square equalAreaSide) 4

/-- Primary fixed-side minimum. -/
def MinimumFour : Prop := UpperBound ∧ LowerBound

/-- Separate target, not a premise of the fixed-side result. -/
def ArbitraryScaleLowerBound : Prop :=
  ∀ s : ℝ, 0 < s → ∀ k : ℕ, k < 4 →
    ¬ JordanDissectsInto triangle (square s) k

def SquareSideRigidity : Prop :=
  ∀ (s : ℝ) (k : ℕ), 0 < s →
    JordanDissectsInto triangle (square s) k → s = equalAreaSide

/-- Minimum over all positive square side lengths. -/
def ArbitraryScaleMinimumFour : Prop :=
  UpperBound ∧ ArbitraryScaleLowerBound

end CurvedDudeney

end
