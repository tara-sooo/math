import Mathlib

/-! B3 layout I: direct local rejection of the 104 endpoint matchings.
Source data: B round 3 pinned output log, reproduced in E/b3-layout1.txt.
No graph-enumerator completeness or physical-to-core theorem is asserted here.
-/
namespace DudeneyReflections.E.Round4

def Whole (i : Fin 12) : Prop := i = 6 ∨ i = 7 ∨ i = 11
def Split (i : Fin 12) : Prop := i = 8 ∨ i = 9 ∨ i = 10
def TrianglePair (i j : Fin 12) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
  (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
  (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4)

instance (i : Fin 12) : Decidable (Whole i) := by unfold Whole; infer_instance
instance (i : Fin 12) : Decidable (Split i) := by unfold Split; infer_instance
instance (i j : Fin 12) : Decidable (TrianglePair i j) := by
  unfold TrianglePair
  infer_instance

structure Budgets (a : ℝ) (x : Fin 12 → ℝ) : Prop where
  positive : ∀ i, 0 < x i
  triangle0 : x 0 + x 1 = 2
  triangle1 : x 2 + x 3 = 2
  triangle2 : x 4 + x 5 = 2
  whole6 : x 6 = a
  whole7 : x 7 = a
  whole11 : x 11 = a
  splitSide : x 8 + x 9 + x 10 = a

theorem whole_length {a : ℝ} {x : Fin 12 → ℝ} (h : Budgets a x)
    {i : Fin 12} (hi : Whole i) : x i = a := by
  rcases hi with hi | hi | hi
  · subst i; exact h.whole6
  · subst i; exact h.whole7
  · subst i; exact h.whole11

theorem triangle_pair_length {a : ℝ} {x : Fin 12 → ℝ} (h : Budgets a x)
    {i j : Fin 12} (hij : TrianglePair i j) : x i + x j = 2 := by
  rcases hij with ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩ <;>
    subst i <;> subst j <;>
    linarith [h.triangle0,h.triangle1,h.triangle2]

theorem split_length_lt {a : ℝ} {x : Fin 12 → ℝ} (h : Budgets a x)
    {i : Fin 12} (hi : Split i) : x i < a := by
  rcases hi with hi | hi | hi <;> subst i <;>
    linarith [h.splitSide,h.positive 8,h.positive 9,h.positive 10]

theorem split_pair_length_lt {a : ℝ} {x : Fin 12 → ℝ} (h : Budgets a x)
    {i j : Fin 12} (hi : Split i) (hj : Split j) (hne : i ≠ j) : x i + x j < a := by
  rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;>
    subst i <;> subst j <;>
    first | exact (hne rfl).elim | linarith [h.splitSide,h.positive 8,h.positive 9,h.positive 10]

inductive Kind where
  | wholeToSplit
  | twoWholeToTriangle
  | triangleToSplit

structure Certificate where
  partner : Fin 12 → Fin 12
  kind : Kind
  i : Fin 12
  j : Fin 12

def Valid (c : Certificate) : Prop :=
  match c.kind with
  | .wholeToSplit => Whole c.i ∧ Split (c.partner c.i)
  | .twoWholeToTriangle =>
      Whole c.i ∧ Whole c.j ∧ TrianglePair (c.partner c.i) (c.partner c.j)
  | .triangleToSplit =>
      TrianglePair c.i c.j ∧ Split (c.partner c.i) ∧ Split (c.partner c.j) ∧
      c.partner c.i ≠ c.partner c.j

instance (c : Certificate) : Decidable (Valid c) := by
  cases c with
  | mk partner kind i j =>
    cases kind <;> unfold Valid <;> infer_instance

/-- Only 1<a<2, rather than a radical or the stronger interval a<4/3, is needed. -/
theorem local_certificate_reject (c : Certificate) (hv : Valid c)
    (a : ℝ) (ha : 1 < a) (hb : a < 2) (x : Fin 12 → ℝ) (h : Budgets a x)
    (hm : ∀ i, x i = x (c.partner i)) : False := by
  cases hk : c.kind with
  | wholeToSplit =>
    have hv' : Whole c.i ∧ Split (c.partner c.i) := by simpa [Valid,hk] using hv
    linarith [whole_length h hv'.1, split_length_lt h hv'.2, hm c.i]
  | twoWholeToTriangle =>
    have hv' : Whole c.i ∧ Whole c.j ∧ TrianglePair (c.partner c.i) (c.partner c.j) := by
      simpa [Valid,hk] using hv
    linarith [whole_length h hv'.1, whole_length h hv'.2.1,
      triangle_pair_length h hv'.2.2, hm c.i, hm c.j]
  | triangleToSplit =>
    have hv' : TrianglePair c.i c.j ∧ Split (c.partner c.i) ∧ Split (c.partner c.j) ∧
        c.partner c.i ≠ c.partner c.j := by simpa [Valid,hk] using hv
    linarith [triangle_pair_length h hv'.1, split_pair_length_lt h hv'.2.1 hv'.2.2.1 hv'.2.2.2,
      hm c.i, hm c.j]

def certificates : Fin 104 → Certificate := ![
  ⟨![2, 6, 0, 9, 7, 11, 1, 4, 10, 3, 8, 5], .twoWholeToTriangle, 11, 7⟩,
  ⟨![1, 0, 6, 9, 7, 11, 2, 4, 10, 3, 8, 5], .twoWholeToTriangle, 11, 7⟩,
  ⟨![2, 6, 0, 9, 8, 11, 1, 10, 4, 3, 7, 5], .wholeToSplit, 7, 0⟩,
  ⟨![1, 0, 6, 9, 8, 11, 2, 10, 4, 3, 7, 5], .wholeToSplit, 7, 0⟩,
  ⟨![1, 0, 9, 6, 8, 11, 3, 10, 4, 2, 7, 5], .wholeToSplit, 7, 0⟩,
  ⟨![3, 6, 9, 0, 7, 11, 1, 4, 10, 2, 8, 5], .twoWholeToTriangle, 11, 7⟩,
  ⟨![9, 3, 6, 1, 8, 11, 2, 10, 4, 0, 7, 5], .wholeToSplit, 7, 0⟩,
  ⟨![3, 6, 9, 0, 8, 11, 1, 10, 4, 2, 7, 5], .wholeToSplit, 7, 0⟩,
  ⟨![1, 0, 6, 9, 11, 7, 2, 5, 10, 3, 8, 4], .twoWholeToTriangle, 11, 7⟩,
  ⟨![2, 6, 0, 9, 11, 7, 1, 5, 10, 3, 8, 4], .twoWholeToTriangle, 11, 7⟩,
  ⟨![9, 3, 6, 1, 10, 7, 2, 5, 11, 0, 4, 8], .wholeToSplit, 11, 0⟩,
  ⟨![3, 6, 9, 0, 10, 7, 1, 5, 11, 2, 4, 8], .wholeToSplit, 11, 0⟩,
  ⟨![1, 0, 9, 6, 10, 7, 3, 5, 11, 2, 4, 8], .wholeToSplit, 11, 0⟩,
  ⟨![3, 6, 9, 0, 11, 7, 1, 5, 10, 2, 8, 4], .twoWholeToTriangle, 11, 7⟩,
  ⟨![1, 0, 6, 9, 10, 7, 2, 5, 11, 3, 4, 8], .wholeToSplit, 11, 0⟩,
  ⟨![2, 6, 0, 9, 10, 7, 1, 5, 11, 3, 4, 8], .wholeToSplit, 11, 0⟩,
  ⟨![1, 0, 6, 9, 11, 8, 2, 10, 5, 3, 7, 4], .wholeToSplit, 7, 0⟩,
  ⟨![3, 9, 6, 0, 10, 8, 2, 11, 5, 1, 4, 7], .triangleToSplit, 4, 5⟩,
  ⟨![2, 9, 0, 6, 10, 8, 3, 11, 5, 1, 4, 7], .triangleToSplit, 4, 5⟩,
  ⟨![1, 0, 9, 6, 10, 8, 3, 11, 5, 2, 4, 7], .triangleToSplit, 4, 5⟩,
  ⟨![2, 9, 0, 6, 11, 8, 3, 10, 5, 1, 7, 4], .wholeToSplit, 7, 0⟩,
  ⟨![1, 0, 9, 6, 11, 8, 3, 10, 5, 2, 7, 4], .wholeToSplit, 7, 0⟩,
  ⟨![6, 3, 9, 1, 11, 8, 0, 10, 5, 2, 7, 4], .wholeToSplit, 7, 0⟩,
  ⟨![3, 9, 6, 0, 11, 8, 2, 10, 5, 1, 7, 4], .wholeToSplit, 7, 0⟩,
  ⟨![2, 6, 0, 9, 11, 8, 1, 10, 5, 3, 7, 4], .wholeToSplit, 7, 0⟩,
  ⟨![1, 0, 6, 9, 7, 10, 2, 4, 11, 3, 5, 8], .wholeToSplit, 11, 0⟩,
  ⟨![3, 9, 6, 0, 8, 10, 2, 11, 4, 1, 5, 7], .triangleToSplit, 4, 5⟩,
  ⟨![1, 0, 9, 6, 8, 10, 3, 11, 4, 2, 5, 7], .triangleToSplit, 4, 5⟩,
  ⟨![2, 9, 0, 6, 8, 10, 3, 11, 4, 1, 5, 7], .triangleToSplit, 4, 5⟩,
  ⟨![6, 3, 9, 1, 7, 10, 0, 4, 11, 2, 5, 8], .wholeToSplit, 11, 0⟩,
  ⟨![3, 9, 6, 0, 7, 10, 2, 4, 11, 1, 5, 8], .wholeToSplit, 11, 0⟩,
  ⟨![1, 0, 9, 6, 7, 10, 3, 4, 11, 2, 5, 8], .wholeToSplit, 11, 0⟩,
  ⟨![2, 9, 0, 6, 7, 10, 3, 4, 11, 1, 5, 8], .wholeToSplit, 11, 0⟩,
  ⟨![2, 6, 0, 9, 7, 10, 1, 4, 11, 3, 5, 8], .wholeToSplit, 11, 0⟩,
  ⟨![9, 6, 3, 2, 8, 11, 1, 10, 4, 0, 7, 5], .wholeToSplit, 7, 0⟩,
  ⟨![6, 9, 3, 2, 7, 11, 0, 4, 10, 1, 8, 5], .twoWholeToTriangle, 11, 7⟩,
  ⟨![6, 9, 3, 2, 8, 11, 0, 10, 4, 1, 7, 5], .wholeToSplit, 7, 0⟩,
  ⟨![6, 3, 9, 1, 8, 11, 0, 10, 4, 2, 7, 5], .wholeToSplit, 7, 0⟩,
  ⟨![9, 6, 3, 2, 10, 7, 1, 5, 11, 0, 4, 8], .wholeToSplit, 11, 0⟩,
  ⟨![6, 3, 9, 1, 10, 7, 0, 5, 11, 2, 4, 8], .wholeToSplit, 11, 0⟩,
  ⟨![6, 9, 3, 2, 10, 7, 0, 5, 11, 1, 4, 8], .wholeToSplit, 11, 0⟩,
  ⟨![6, 9, 3, 2, 11, 7, 0, 5, 10, 1, 8, 4], .twoWholeToTriangle, 11, 7⟩,
  ⟨![9, 6, 3, 2, 11, 8, 1, 10, 5, 0, 7, 4], .wholeToSplit, 7, 0⟩,
  ⟨![9, 3, 6, 1, 11, 8, 2, 10, 5, 0, 7, 4], .wholeToSplit, 7, 0⟩,
  ⟨![6, 9, 3, 2, 11, 8, 0, 10, 5, 1, 7, 4], .wholeToSplit, 7, 0⟩,
  ⟨![9, 3, 6, 1, 7, 10, 2, 4, 11, 0, 5, 8], .wholeToSplit, 11, 0⟩,
  ⟨![9, 6, 3, 2, 7, 10, 1, 4, 11, 0, 5, 8], .wholeToSplit, 11, 0⟩,
  ⟨![6, 9, 3, 2, 7, 10, 0, 4, 11, 1, 5, 8], .wholeToSplit, 11, 0⟩,
  ⟨![1, 0, 9, 6, 7, 11, 3, 4, 10, 2, 8, 5], .twoWholeToTriangle, 11, 7⟩,
  ⟨![1, 0, 9, 6, 11, 7, 3, 5, 10, 2, 8, 4], .twoWholeToTriangle, 11, 7⟩,
  ⟨![1, 0, 6, 9, 10, 8, 2, 11, 5, 3, 4, 7], .triangleToSplit, 4, 5⟩,
  ⟨![1, 0, 6, 9, 8, 10, 2, 11, 4, 3, 5, 7], .triangleToSplit, 4, 5⟩,
  ⟨![6, 9, 7, 10, 5, 4, 0, 2, 11, 1, 3, 8], .wholeToSplit, 11, 0⟩,
  ⟨![4, 9, 7, 10, 0, 6, 5, 2, 11, 1, 3, 8], .wholeToSplit, 11, 0⟩,
  ⟨![6, 9, 10, 7, 5, 4, 0, 3, 11, 1, 2, 8], .wholeToSplit, 11, 0⟩,
  ⟨![4, 9, 10, 7, 0, 6, 5, 3, 11, 1, 2, 8], .wholeToSplit, 11, 0⟩,
  ⟨![6, 9, 11, 8, 5, 4, 0, 10, 3, 1, 7, 2], .wholeToSplit, 7, 0⟩,
  ⟨![4, 9, 11, 8, 0, 6, 5, 10, 3, 1, 7, 2], .wholeToSplit, 7, 0⟩,
  ⟨![4, 9, 8, 11, 0, 6, 5, 10, 2, 1, 7, 3], .wholeToSplit, 7, 0⟩,
  ⟨![6, 9, 8, 11, 5, 4, 0, 10, 2, 1, 7, 3], .wholeToSplit, 7, 0⟩,
  ⟨![9, 6, 7, 10, 5, 4, 1, 2, 11, 0, 3, 8], .wholeToSplit, 11, 0⟩,
  ⟨![4, 6, 7, 10, 0, 9, 1, 2, 11, 5, 3, 8], .wholeToSplit, 11, 0⟩,
  ⟨![9, 6, 10, 7, 5, 4, 1, 3, 11, 0, 2, 8], .wholeToSplit, 11, 0⟩,
  ⟨![4, 6, 10, 7, 0, 9, 1, 3, 11, 5, 2, 8], .wholeToSplit, 11, 0⟩,
  ⟨![9, 6, 11, 7, 5, 4, 1, 3, 10, 0, 8, 2], .twoWholeToTriangle, 11, 7⟩,
  ⟨![9, 6, 7, 11, 5, 4, 1, 2, 10, 0, 8, 3], .twoWholeToTriangle, 11, 7⟩,
  ⟨![4, 6, 11, 8, 0, 9, 1, 10, 3, 5, 7, 2], .wholeToSplit, 7, 0⟩,
  ⟨![9, 6, 11, 8, 5, 4, 1, 10, 3, 0, 7, 2], .wholeToSplit, 7, 0⟩,
  ⟨![9, 6, 8, 11, 5, 4, 1, 10, 2, 0, 7, 3], .wholeToSplit, 7, 0⟩,
  ⟨![4, 6, 8, 11, 0, 9, 1, 10, 2, 5, 7, 3], .wholeToSplit, 7, 0⟩,
  ⟨![6, 4, 7, 10, 1, 9, 0, 2, 11, 5, 3, 8], .wholeToSplit, 11, 0⟩,
  ⟨![6, 5, 7, 11, 9, 1, 0, 2, 10, 4, 8, 3], .twoWholeToTriangle, 11, 7⟩,
  ⟨![1, 0, 7, 11, 9, 6, 5, 2, 10, 4, 8, 3], .twoWholeToTriangle, 11, 7⟩,
  ⟨![6, 5, 7, 10, 9, 1, 0, 2, 11, 4, 3, 8], .wholeToSplit, 11, 0⟩,
  ⟨![1, 0, 7, 10, 9, 6, 5, 2, 11, 4, 3, 8], .wholeToSplit, 11, 0⟩,
  ⟨![9, 4, 8, 10, 1, 6, 5, 11, 2, 0, 3, 7], .triangleToSplit, 2, 3⟩,
  ⟨![1, 0, 8, 11, 9, 6, 5, 10, 2, 4, 7, 3], .wholeToSplit, 7, 0⟩,
  ⟨![9, 4, 10, 8, 1, 6, 5, 11, 3, 0, 2, 7], .triangleToSplit, 2, 3⟩,
  ⟨![1, 0, 10, 7, 9, 6, 5, 3, 11, 4, 2, 8], .wholeToSplit, 11, 0⟩,
  ⟨![6, 5, 10, 7, 9, 1, 0, 3, 11, 4, 2, 8], .wholeToSplit, 11, 0⟩,
  ⟨![1, 0, 11, 8, 9, 6, 5, 10, 3, 4, 7, 2], .wholeToSplit, 7, 0⟩,
  ⟨![6, 5, 11, 8, 9, 1, 0, 10, 3, 4, 7, 2], .wholeToSplit, 7, 0⟩,
  ⟨![1, 0, 11, 7, 9, 6, 5, 3, 10, 4, 8, 2], .twoWholeToTriangle, 11, 7⟩,
  ⟨![6, 5, 11, 7, 9, 1, 0, 3, 10, 4, 8, 2], .twoWholeToTriangle, 11, 7⟩,
  ⟨![6, 4, 11, 8, 1, 9, 0, 10, 3, 5, 7, 2], .wholeToSplit, 7, 0⟩,
  ⟨![6, 5, 8, 11, 9, 1, 0, 10, 2, 4, 7, 3], .wholeToSplit, 7, 0⟩,
  ⟨![6, 4, 11, 7, 1, 9, 0, 3, 10, 5, 8, 2], .twoWholeToTriangle, 11, 7⟩,
  ⟨![1, 0, 11, 8, 6, 9, 4, 10, 3, 5, 7, 2], .wholeToSplit, 7, 0⟩,
  ⟨![6, 4, 7, 11, 1, 9, 0, 2, 10, 5, 8, 3], .twoWholeToTriangle, 11, 7⟩,
  ⟨![1, 0, 7, 10, 6, 9, 4, 2, 11, 5, 3, 8], .wholeToSplit, 11, 0⟩,
  ⟨![9, 4, 10, 7, 1, 6, 5, 3, 11, 0, 2, 8], .wholeToSplit, 11, 0⟩,
  ⟨![9, 5, 10, 8, 6, 1, 4, 11, 3, 0, 2, 7], .triangleToSplit, 2, 3⟩,
  ⟨![1, 0, 10, 8, 6, 9, 4, 11, 3, 5, 2, 7], .triangleToSplit, 2, 3⟩,
  ⟨![9, 5, 10, 7, 6, 1, 4, 3, 11, 0, 2, 8], .wholeToSplit, 11, 0⟩,
  ⟨![1, 0, 10, 7, 6, 9, 4, 3, 11, 5, 2, 8], .wholeToSplit, 11, 0⟩,
  ⟨![1, 0, 8, 11, 6, 9, 4, 10, 2, 5, 7, 3], .wholeToSplit, 7, 0⟩,
  ⟨![9, 5, 8, 11, 6, 1, 4, 10, 2, 0, 7, 3], .wholeToSplit, 7, 0⟩,
  ⟨![1, 0, 8, 10, 6, 9, 4, 11, 2, 5, 3, 7], .triangleToSplit, 2, 3⟩,
  ⟨![9, 5, 8, 10, 6, 1, 4, 11, 2, 0, 3, 7], .triangleToSplit, 2, 3⟩,
  ⟨![9, 4, 8, 11, 1, 6, 5, 10, 2, 0, 7, 3], .wholeToSplit, 7, 0⟩,
  ⟨![1, 0, 8, 10, 9, 6, 5, 11, 2, 4, 3, 7], .triangleToSplit, 2, 3⟩,
  ⟨![1, 0, 10, 8, 9, 6, 5, 11, 3, 4, 2, 7], .triangleToSplit, 2, 3⟩,
  ⟨![1, 0, 11, 7, 6, 9, 4, 3, 10, 5, 8, 2], .twoWholeToTriangle, 11, 7⟩,
  ⟨![1, 0, 7, 11, 6, 9, 4, 2, 10, 5, 8, 3], .twoWholeToTriangle, 11, 7⟩
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem certificates_valid : ∀ k : Fin 104, Valid (certificates k) := by decide

theorem all_listed_matchings_rejected (k : Fin 104) (a : ℝ)
    (ha : 1 < a) (hb : a < 2) (x : Fin 12 → ℝ) (h : Budgets a x)
    (hm : ∀ i, x i = x ((certificates k).partner i)) : False :=
  local_certificate_reject (certificates k) (certificates_valid k) a ha hb x h hm

#print axioms whole_length
#print axioms triangle_pair_length
#print axioms split_length_lt
#print axioms split_pair_length_lt
#print axioms local_certificate_reject
#print axioms certificates_valid
#print axioms all_listed_matchings_rejected
end DudeneyReflections.E.Round4
