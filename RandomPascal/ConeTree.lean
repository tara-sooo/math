import RandomPascal.Polyhedral
import Mathlib.Data.Fin.Tuple.Sort

/-! A binary subdivision certificate covers its parent cone by elementary
barycentric algebra. Sorting supplies the 24 initial cones. -/

open scoped BigOperators
noncomputable section
namespace RandomPascal

abbrev ConeVertices := Fin 4 → R4

def generatedCone (v : ConeVertices) : Set R4 :=
  {x | ∃ w : Fin 4 → ℝ, (∀ k, 0 ≤ w k) ∧ x = ∑ k, w k • v k}

def midVertex (v : ConeVertices) (i j : Fin 4) : R4 :=
  (1/2 : ℝ) • (v i + v j)

def childCone (v : ConeVertices) (i j : Fin 4) : ConeVertices :=
  fun k => if k = j then midVertex v i j else v k

def childWeights (w : Fin 4 → ℝ) (i j : Fin 4) : Fin 4 → ℝ :=
  fun k => if k = i then w i - w j else if k = j then 2*w j else w k

theorem childWeights_nonneg (w : Fin 4 → ℝ) (i j : Fin 4)
    (hw : ∀ k, 0 ≤ w k) (h : w j ≤ w i) :
    ∀ k, 0 ≤ childWeights w i j k := by
  intro k
  unfold childWeights
  split_ifs
  · exact sub_nonneg.mpr h
  · exact mul_nonneg (by norm_num) (hw j)
  · exact hw k

theorem child_sum (v : ConeVertices) (w : Fin 4 → ℝ) (i j : Fin 4)
    (h : i ≠ j) :
    (∑ k, childWeights w i j k • childCone v i j k) =
      ∑ k, w k • v k := by
  funext t
  fin_cases i <;> fin_cases j <;>
    simp_all [childWeights, childCone, midVertex, Fin.sum_univ_succ,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul] <;> ring

theorem generatedCone_split (v : ConeVertices) (i j : Fin 4)
    (h : i ≠ j) (x : R4) (hx : x ∈ generatedCone v) :
    x ∈ generatedCone (childCone v i j) ∨
      x ∈ generatedCone (childCone v j i) := by
  obtain ⟨w, hw, hx⟩ := hx
  rcases le_total (w j) (w i) with hji | hij
  · exact Or.inl ⟨childWeights w i j, childWeights_nonneg w i j hw hji,
      hx.trans (child_sum v w i j h).symm⟩
  · exact Or.inr ⟨childWeights w j i, childWeights_nonneg w j i hw hij,
      hx.trans (child_sum v w j i h.symm).symm⟩

inductive ConeTree where
  | leaf
  | split (i j : Fin 4) (left right : ConeTree)
  deriving Inhabited

/-- The real root generators are prefix indicator vectors in decreasing
coordinate order. All positive rescalings yield the same cone. -/
def orderVertices (p : Equiv.Perm (Fin 4)) : ConeVertices :=
  fun i j => if p.symm j ≤ i then 1 else 0

def orderWeights (p : Equiv.Perm (Fin 4)) (x : R4) : Fin 4 → ℝ :=
  ![x (p 0)-x (p 1),x (p 1)-x (p 2),x (p 2)-x (p 3),x (p 3)]

theorem orderCone_mem (p : Equiv.Perm (Fin 4)) (x : R4)
    (hx : ∀ i, 0 ≤ x i) (hp : Antitone (x ∘ p)) :
    x ∈ generatedCone (orderVertices p) := by
  refine ⟨orderWeights p x, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact sub_nonneg.mpr (hp (show (0 : Fin 4) ≤ 1 by decide))
    · exact sub_nonneg.mpr (hp (show (1 : Fin 4) ≤ 2 by decide))
    · exact sub_nonneg.mpr (hp (show (2 : Fin 4) ≤ 3 by decide))
    · exact hx (p 3)
  · funext j
    obtain ⟨k, rfl⟩ := p.surjective j
    fin_cases k <;>
      simp [orderWeights, orderVertices, Fin.sum_univ_succ,
        Pi.smul_apply, smul_eq_mul] <;> ring

theorem nonnegative_order_cover (x : R4) (hx : ∀ i, 0 ≤ x i) :
    ∃ p : Equiv.Perm (Fin 4), x ∈ generatedCone (orderVertices p) := by
  let p := Tuple.sort (fun i => -x i)
  have hp : Antitone (x ∘ p) := by
    intro i j hij
    have h := Tuple.monotone_sort (fun i => -x i) hij
    change -x (p i) ≤ -x (p j) at h
    exact neg_le_neg_iff.mp h
  exact ⟨p, orderCone_mem p x hx hp⟩

/-- A subdivision proof can be checked recursively with an arbitrary
certified leaf predicate, independent of the arithmetic implementation. -/
def TreeAccepted (good : ConeVertices → Prop) (v : ConeVertices) :
    ConeTree → Prop
  | .leaf => good v
  | .split i j l r => i ≠ j ∧
    TreeAccepted good (childCone v i j) l ∧
    TreeAccepted good (childCone v j i) r

theorem tree_cover_sound (good : ConeVertices → Prop) (F : R4 → ℝ)
    (hs : ∀ v, good v → ∀ x ∈ generatedCone v, 0 ≤ F x)
    (tree : ConeTree) (v : ConeVertices)
    (h : TreeAccepted good v tree) :
    ∀ x ∈ generatedCone v, 0 ≤ F x := by
  induction tree generalizing v with
  | leaf => exact hs v h
  | split i j l r ihl ihr =>
    intro x hx
    obtain ⟨hne, hl, hr⟩ := h
    rcases generatedCone_split v i j hne x hx with hx' | hx'
    · exact ihl _ hl x hx'
    · exact ihr _ hr x hx'

end RandomPascal
