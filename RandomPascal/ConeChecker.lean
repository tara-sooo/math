import RandomPascal.ConeForm
import RandomPascal.RayEnumerationCore

/-! Exact leaf and subdivision-tree checking. The checker uses integers;
the soundness theorem refers to every real vector in the represented cone. -/

open scoped BigOperators
noncomputable section
namespace RandomPascal

abbrev IntVertices := Fin 4 → V4

def center4 (v : IntVertices) : V4 :=
  plus4 (plus4 (v 0) (v 1)) (plus4 (v 2) (v 3))

def AbsAtom.lowerR (t : AbsAtom) (center : V4) (x : R4) : ℝ :=
  if 0 < t.coeff then
    (t.coeff : ℝ) * (if 0 ≤ intDot4 t.normal center then
      dot4 (realV4 t.normal) x else -dot4 (realV4 t.normal) x)
  else t.eval x

def AbsAtom.lowerI (t : AbsAtom) (center x : V4) : Int :=
  if 0 < t.coeff then
    t.coeff * (if 0 ≤ intDot4 t.normal center then intDot4 t.normal x
      else -intDot4 t.normal x)
  else t.coeff * iabs (intDot4 t.normal x)

def atomsLowerR (ts : List AbsAtom) (center : V4) (x : R4) : ℝ :=
  (ts.map fun t => t.lowerR center x).sum

def atomsLowerI (ts : List AbsAtom) (center x : V4) : Int :=
  (ts.map fun t => t.lowerI center x).sum

def ConeForm.lowerR (f : ConeForm) (center : V4) (x : R4) : ℝ :=
  dot4 (realV4 f.linear) x + atomsLowerR f.atoms center x

def ConeForm.lowerI (f : ConeForm) (center x : V4) : Int :=
  intDot4 f.linear x + atomsLowerI f.atoms center x

theorem AbsAtom.lower_cast (t : AbsAtom) (center x : V4) :
    (t.lowerI center x : ℝ) = t.lowerR center (realV4 x) := by
  unfold AbsAtom.lowerI AbsAtom.lowerR AbsAtom.eval
  split_ifs <;> simp [intDot4_cast,iabs_cast]

theorem atomsLower_cast (ts : List AbsAtom) (center x : V4) :
    (atomsLowerI ts center x : ℝ) = atomsLowerR ts center (realV4 x) := by
  induction ts with
  | nil => simp [atomsLowerI,atomsLowerR]
  | cons t ts ih =>
    simp only [atomsLowerI,atomsLowerR,List.map_cons,List.sum_cons,Int.cast_add] at *
    rw [AbsAtom.lower_cast,ih]

theorem ConeForm.lower_cast (f : ConeForm) (center x : V4) :
    (f.lowerI center x : ℝ) = f.lowerR center (realV4 x) := by
  simp [ConeForm.lowerI,ConeForm.lowerR,intDot4_cast,atomsLower_cast]

theorem dot4_combo (u : R4) (v : ConeVertices) (w : Fin 4 → ℝ) :
    dot4 u (∑ i, w i • v i) = ∑ i, w i * dot4 u (v i) := by
  simp [Fin.sum_univ_succ,dot4,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem AbsAtom.lower_combo (t : AbsAtom) (center : V4) (v : ConeVertices)
    (w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * t.lowerR center (v i)) ≤ t.eval (∑ i, w i • v i) := by
  classical
  unfold AbsAtom.lowerR AbsAtom.eval
  by_cases h : 0 < t.coeff
  · simp only [if_pos h]
    have hc : 0 ≤ (t.coeff : ℝ) := by exact_mod_cast h.le
    by_cases hs : 0 ≤ intDot4 t.normal center
    · simp only [if_pos hs, dot4_combo]
      calc
        _ = (t.coeff : ℝ) * ∑ i, w i * dot4 (realV4 t.normal) (v i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_abs_self _) hc
    · simp only [if_neg hs, dot4_combo]
      calc
        _ = (t.coeff : ℝ) * (-(∑ i, w i * dot4 (realV4 t.normal) (v i))) := by
          rw [← Finset.sum_neg_distrib,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (neg_le_abs _) hc
  · simp only [if_neg h, dot4_combo]
    have hc : (t.coeff : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt h
    have ht :
        |∑ i, w i * dot4 (realV4 t.normal) (v i)| ≤
          ∑ i, w i * |dot4 (realV4 t.normal) (v i)| := by
      calc
        _ ≤ ∑ i, |w i * dot4 (realV4 t.normal) (v i)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i _
          rw [abs_mul,abs_of_nonneg (hw i)]
    calc
      _ = (t.coeff : ℝ) * ∑ i, w i * |dot4 (realV4 t.normal) (v i)| := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ _ := mul_le_mul_of_nonpos_left ht hc

theorem atomsLower_combo (ts : List AbsAtom) (center : V4) (v : ConeVertices)
    (w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * atomsLowerR ts center (v i)) ≤
      atomsEval ts (∑ i, w i • v i) := by
  induction ts with
  | nil => simp [atomsLowerR,atomsEval]
  | cons t ts ih =>
    simp only [atomsLowerR,atomsEval,List.map_cons,List.sum_cons,mul_add,
      Finset.sum_add_distrib] at *
    exact add_le_add (AbsAtom.lower_combo t center v w hw) ih

theorem ConeForm.lower_combo (f : ConeForm) (center : V4) (v : ConeVertices)
    (w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * f.lowerR center (v i)) ≤ f.eval (∑ i, w i • v i) := by
  simp only [ConeForm.lowerR,ConeForm.eval,dot4_combo,mul_add,Finset.sum_add_distrib]
  exact add_le_add_left (atomsLower_combo f.atoms center v w hw) _

def checkConeLeaf (f : ConeForm) (v : IntVertices) : Bool :=
  decide (∀ i : Fin 4, 0 ≤ f.lowerI (center4 v) (v i))

theorem checkConeLeaf_sound (f : ConeForm) (v : IntVertices)
    (h : checkConeLeaf f v = true) :
    ∀ x ∈ generatedCone (fun i => realV4 (v i)), 0 ≤ f.eval x := by
  intro x hx
  obtain ⟨w, hw, rfl⟩ := hx
  have hb : ∀ i : Fin 4, 0 ≤ f.lowerI (center4 v) (v i) :=
    of_decide_eq_true h
  have hr (i : Fin 4) : 0 ≤ f.lowerR (center4 v) (realV4 (v i)) := by
    rw [← ConeForm.lower_cast]
    exact_mod_cast hb i
  exact (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hr i)).trans
    (ConeForm.lower_combo f (center4 v) _ w hw)

def intMid (u v : V4) : V4 := divide4 (plus4 u v) 2

def intMidOK (u v : V4) : Bool :=
  scale4 2 (intMid u v) == plus4 u v

def intChild (v : IntVertices) (i j : Fin 4) : IntVertices :=
  fun k => if k = j then intMid (v i) (v j) else v k

theorem intMid_real (u v : V4) (h : intMidOK u v = true) :
    realV4 (intMid u v) = (1/2 : ℝ) • (realV4 u+realV4 v) := by
  have he : scale4 2 (intMid u v) = plus4 u v := eq_of_beq h
  have H := congrArg realV4 he
  rw [realV4_scale,realV4_plus] at H
  funext i
  have hi := congrFun H i
  simp [Pi.smul_apply,Pi.add_apply,smul_eq_mul] at hi ⊢
  linarith

theorem intChild_real (v : IntVertices) (i j : Fin 4)
    (h : intMidOK (v i) (v j) = true) :
    (fun k => realV4 (intChild v i j k)) =
      childCone (fun k => realV4 (v k)) i j := by
  funext k
  unfold intChild childCone midVertex
  split_ifs
  · exact intMid_real _ _ h
  · rfl

theorem intMidOK_comm (u v : V4) : intMidOK u v = intMidOK v u := by
  have h : plus4 u v = plus4 v u := by
    cases u; cases v
    simp [plus4,add_comm]
  simp only [intMidOK,intMid,h]

def checkConeTree (f : ConeForm) (v : IntVertices) : ConeTree → Bool
  | .leaf => checkConeLeaf f v
  | .split i j l r => decide (i ≠ j) && intMidOK (v i) (v j) &&
      checkConeTree f (intChild v i j) l &&
      checkConeTree f (intChild v j i) r

theorem checkConeTree_sound (f : ConeForm) (v : IntVertices) (tree : ConeTree)
    (h : checkConeTree f v tree = true) :
    ∀ x ∈ generatedCone (fun i => realV4 (v i)), 0 ≤ f.eval x := by
  induction tree generalizing v with
  | leaf => exact checkConeLeaf_sound f v h
  | split i j l r ihl ihr =>
    simp only [checkConeTree,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hne, hm⟩,hl⟩,hr⟩ := h
    intro x hx
    have hm' : intMidOK (v j) (v i) = true := by
      rw [← intMidOK_comm]
      exact hm
    rcases generatedCone_split (fun k => realV4 (v k)) i j hne x hx with hx' | hx'
    · rw [← intChild_real v i j hm] at hx'
      exact ihl _ hl x hx'
    · rw [← intChild_real v j i hm'] at hx'
      exact ihr _ hr x hx'

end RandomPascal
