import CurvedDudeney.Statement

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney
open Set

inductive Placement where
  | source | target
  deriving DecidableEq, Repr

structure Dissection (T S : Set Plane) (k : ℕ) where
  pieces : Fin k → Set Plane
  motion : Fin k → (Plane ≃ᵢ Plane)
  jordan : ∀ i, IsJordanPiece (pieces i)
  sourceCover : (⋃ i, pieces i) = T
  targetCover : (⋃ i, motion i '' pieces i) = S
  sourceDisjoint : Pairwise (fun i j => Disjoint (interior (pieces i)) (interior (pieces j)))
  targetDisjoint : Pairwise (fun i j => Disjoint (interior (motion i '' pieces i)) (interior (motion j '' pieces j)))

def Dissection.placed {T S : Set Plane} {k : ℕ} (D : Dissection T S k)
    (c : Placement) (i : Fin k) : Set Plane :=
  match c with
  | .source => D.pieces i
  | .target => D.motion i '' D.pieces i

theorem dissection_iff (T S : Set Plane) (k : ℕ) :
    JordanDissectsInto T S k ↔ Nonempty (Dissection T S k) := by
  constructor
  · rintro ⟨p, g, hj, hs, ht, hd, he⟩
    exact ⟨⟨p, g, hj, hs, ht, hd, he⟩⟩
  · rintro ⟨D⟩
    exact ⟨D.pieces, D.motion, D.jordan, D.sourceCover, D.targetCover,
      D.sourceDisjoint, D.targetDisjoint⟩

abbrev Three := Dissection triangle (square equalAreaSide) 3

def UnitSquareSide : ℝ := 2 / equalAreaSide

/-- Compact parametrized arc; endpoint order is not a tangent assumption. -/
structure Arc where
  point : ↥(Set.Icc (0 : ℝ) 1) → Plane
  continuous : Continuous point
  injective : Function.Injective point

def Arc.carrier (a : Arc) : Set Plane := Set.range a.point

def Arc.start (a : Arc) : Plane := a.point ⟨0, by constructor <;> norm_num⟩
def Arc.finish (a : Arc) : Plane := a.point ⟨1, by constructor <;> norm_num⟩

def Arc.IsStraight (a : Arc) : Prop :=
  a.carrier = segment ℝ a.start a.finish

def Arc.IsCircular (a : Arc) : Prop :=
  ∃ (o : Plane) (r : ℝ), 0 < r ∧ a.carrier ⊆ Metric.sphere o r

structure Crosscut (P : Set Plane) where
  arc : Arc
  startOn : arc.start ∈ frontier P
  finishOn : arc.finish ∈ frontier P
  inside : arc.carrier \ {arc.start, arc.finish} ⊆ interior P

structure Split (P : Set Plane) where
  cut : Crosscut P
  left : Set Plane
  right : Set Plane
  leftJordan : IsJordanPiece left
  rightJordan : IsJordanPiece right
  cover : left ∪ right = P
  meet : left ∩ right = cut.arc.carrier
  disjointInterior : Disjoint (interior left) (interior right)

structure TwoCuts (P : Set Plane) (pieces : Fin 3 → Set Plane) where
  first : Split P
  splitLeft : Bool
  second : Split (if splitLeft then first.left else first.right)
  labels : Fin 3 ≃ Fin 3
  finalCells : ∀ i, pieces (labels i) =
    (if i.val = 0 then second.left else if i.val = 1 then second.right
      else if splitLeft then first.right else first.left)

structure Incidence (D : Three) where
  source : TwoCuts triangle (D.placed .source)
  target : TwoCuts (square equalAreaSide) (D.placed .target)
  /-- Original marks in intrinsic piece coordinates, separately by color. -/
  marks : Placement → Fin 3 → Finset Plane
  portCount : Placement → ℕ
  interiorTriples : Placement → ℕ
  budget : ∀ c, portCount c + interiorTriples c = 4
  sourceTriples : interiorTriples .source ≤ 1
  targetTriples : interiorTriples .target ≤ 2

def CutExtraction : Prop := ∀ D : Three, Nonempty (Incidence D)
def SmallExclusion : Prop :=
  ∀ k : ℕ, k < 3 → ¬ JordanDissectsInto triangle (square equalAreaSide) k
def SmallScaleRigidity : Prop :=
  ∀ (s : ℝ) (k : ℕ), 0 < s → k < 4 →
    JordanDissectsInto triangle (square s) k → s = equalAreaSide

end CurvedDudeney
