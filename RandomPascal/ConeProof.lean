import RandomPascal.BernsteinForm

/-! The actual subdivision certificate checker. Fixed-sign atoms are
converted to linear coefficients at every node, so descendants do not
re-evaluate them. Initial cones exhaust the nonnegative orthant. -/

open scoped BigOperators
noncomputable section
namespace RandomPascal

def compressAtom (v : IntVertices) (t : AbsAtom) : ConeForm :=
  if ∀ i : Fin 4, 0 ≤ intDot4 t.normal (v i) then
    ConeForm.lin (scale4 t.coeff t.normal)
  else if ∀ i : Fin 4, intDot4 t.normal (v i) ≤ 0 then
    ConeForm.lin (scale4 (-t.coeff) t.normal)
  else ⟨zero4,[t]⟩

theorem compressAtom_eval (v : IntVertices) (t : AbsAtom) (x : R4)
    (hx : x ∈ generatedCone (fun i => realV4 (v i))) :
    (compressAtom v t).eval x = t.eval x := by
  obtain ⟨w,hw,rfl⟩ := hx
  unfold compressAtom
  split_ifs with hp hn
  · have h : 0 ≤ dot4 (realV4 t.normal) (∑ i, w i • realV4 (v i)) := by
      rw [dot4_combo]
      apply Finset.sum_nonneg
      intro i _
      apply mul_nonneg (hw i)
      rw [← intDot4_cast]
      exact_mod_cast hp i
    rw [ConeForm.eval_lin,realV4_scale,dot4_smul_left_form,AbsAtom.eval,abs_of_nonneg h]
  · have h : dot4 (realV4 t.normal) (∑ i, w i • realV4 (v i)) ≤ 0 := by
      rw [dot4_combo]
      apply Finset.sum_nonpos
      intro i _
      apply mul_nonpos_of_nonneg_of_nonpos (hw i)
      rw [← intDot4_cast]
      exact_mod_cast hn i
    rw [ConeForm.eval_lin,realV4_scale,dot4_smul_left_form,AbsAtom.eval,abs_of_nonpos h]
    push_cast
    ring
  · simp [ConeForm.eval,atomsEval,realV4_zero,dot4]

def compressForm (f : ConeForm) (v : IntVertices) : ConeForm :=
  foldForms f.atoms (compressAtom v) (ConeForm.lin f.linear)

theorem atomsEval_foldr (ts : List AbsAtom) (x : R4) :
    atomsEval ts x = ts.foldr (fun t acc => t.eval x+acc) 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [atomsEval,List.map_cons,List.sum_cons,List.foldr_cons] at *
    rw [ih]

theorem compressForm_eval (f : ConeForm) (v : IntVertices) (x : R4)
    (hx : x ∈ generatedCone (fun i => realV4 (v i))) :
    (compressForm f v).eval x = f.eval x := by
  rw [compressForm,foldForms_eval,ConeForm.eval_lin,ConeForm.eval,atomsEval_foldr]
  simp_rw [compressAtom_eval v _ x hx]

def checkReducedTree (f : ConeForm) (v : IntVertices) : ConeTree → Bool
  | .leaf => checkConeLeaf (compressForm f v) v
  | .split i j l r =>
    let g := compressForm f v
    decide (i ≠ j) && intMidOK (v i) (v j) &&
      checkReducedTree g (intChild v i j) l &&
      checkReducedTree g (intChild v j i) r

theorem checkReducedTree_sound (f : ConeForm) (v : IntVertices) (tree : ConeTree)
    (h : checkReducedTree f v tree = true) :
    ∀ x ∈ generatedCone (fun i => realV4 (v i)), 0 ≤ f.eval x := by
  induction tree generalizing f v with
  | leaf =>
    intro x hx
    rw [← compressForm_eval f v x hx]
    exact checkConeLeaf_sound _ v h x hx
  | split i j l r ihl ihr =>
    simp only [checkReducedTree,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hne, hm⟩,hl⟩,hr⟩ := h
    intro x hx
    rw [← compressForm_eval f v x hx]
    have hm' : intMidOK (v j) (v i) = true := by
      rw [← intMidOK_comm]
      exact hm
    rcases generatedCone_split (fun k => realV4 (v k)) i j hne x hx with hx' | hx'
    · rw [← intChild_real v i j hm] at hx'
      exact ihl _ _ hl x hx'
    · rw [← intChild_real v j i hm'] at hx'
      exact ihr _ _ hr x hx'

/-- The generator uses common mass 12*2^30, allowing exact integer
midpoint subdivision. Each initial ray is rescaled by a positive factor. -/
def rootScale (i : Fin 4) : Int := 12884901888 / (Int.ofNat i.val+1)

def rootIntVertices (p : Equiv.Perm (Fin 4)) : IntVertices :=
  fun i =>
    let q := fun j : Fin 4 => if p.symm j ≤ i then rootScale i else 0
    ⟨q 0,q 1,q 2,q 3⟩

theorem rootScale_pos (i : Fin 4) : 0 < rootScale i := by
  fin_cases i <;> decide

theorem rootIntVertices_real (p : Equiv.Perm (Fin 4)) (i : Fin 4) :
    realV4 (rootIntVertices p i) = (rootScale i : ℝ) • orderVertices p i := by
  funext j
  fin_cases j <;>
    simp [rootIntVertices,realV4,orderVertices,Pi.smul_apply,smul_eq_mul] <;>
    split_ifs <;> simp

theorem rootInt_cover (p : Equiv.Perm (Fin 4)) (x : R4)
    (hx : x ∈ generatedCone (orderVertices p)) :
    x ∈ generatedCone (fun i => realV4 (rootIntVertices p i)) := by
  obtain ⟨w,hw,hx⟩ := hx
  have hp (i : Fin 4) : 0 < (rootScale i : ℝ) := by
    exact_mod_cast rootScale_pos i
  refine ⟨fun i => w i/(rootScale i : ℝ),fun i => div_nonneg (hw i) (hp i).le,?_⟩
  rw [hx]
  apply Finset.sum_congr rfl
  intro i _
  rw [rootIntVertices_real,smul_smul,div_mul_cancel₀ _ (ne_of_gt (hp i))]

theorem orderCone_antitone (p : Equiv.Perm (Fin 4)) (x : R4)
    (hx : x ∈ generatedCone (orderVertices p)) : Antitone (x ∘ p) := by
  obtain ⟨w,hw,rfl⟩ := hx
  intro i j hij
  simp only [Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (hw k)
  simp only [orderVertices,Equiv.symm_apply_apply]
  by_cases h : j ≤ k
  · simp [h,hij.trans h]
  · simp [h]
    split_ifs <;> norm_num

def orderBranch (p : Equiv.Perm (Fin 4)) : Nat :=
  (if p.symm 0 ≤ p.symm 1 then 1 else 0) +
  (if p.symm 1 ≤ p.symm 2 then 2 else 0) +
  (if p.symm 2 ≤ p.symm 3 then 4 else 0)

theorem orderCone_branch (p : Equiv.Perm (Fin 4)) (x : R4)
    (hx : x ∈ generatedCone (orderVertices p)) :
    BranchMatches (orderBranch p) x := by
  have ha := orderCone_antitone p x hx
  have order (i j : Fin 4) (h : p.symm i ≤ p.symm j) : x j ≤ x i := by
    simpa using ha h
  unfold BranchMatches orderBranch
  split_ifs with h0 h1 h2 <;> norm_num [bit] <;>
    constructor <;> first
      | exact order _ _ (by assumption)
      | exact order _ _ (le_of_not_ge (by assumption))
      | constructor <;> first
        | exact order _ _ (by assumption)
        | exact order _ _ (le_of_not_ge (by assumption))

/-- A proof certificate comprises one tree for each ordering. All four
Bernstein forms must be accepted; no external computation is assumed. -/
def checkOrderTree (c : Certificate) (p : Equiv.Perm (Fin 4)) (t : ConeTree) : Bool :=
  (List.range 4).all fun k =>
    checkReducedTree (bernsteinForm c (orderBranch p) k) (rootIntVertices p) t

theorem checkOrderTree_sound (c : Certificate) (p : Equiv.Perm (Fin 4))
    (t : ConeTree) (h : checkOrderTree c p t = true) (x : R4)
    (hx : x ∈ generatedCone (orderVertices p)) :
    ∀ k : Fin 4, 0 ≤ (bernsteinForm c (orderBranch p) k).eval x := by
  intro k
  have hk := List.all_eq_true.mp h k.val (List.mem_range.mpr k.isLt)
  exact checkReducedTree_sound _ _ _ hk x (rootInt_cover p x hx)

theorem localCertificate_of_orderTrees (c : Certificate)
    (trees : Equiv.Perm (Fin 4) → ConeTree)
    (h : ∀ p, checkOrderTree c p (trees p) = true)
    (hd : 0 < c.den) (hi : lowP c < highP c)
    (p : ℝ) (hl : lowP c ≤ p) (hu : p ≤ highP c) : LocalCertificate c p := by
  intro a b d e ha hb hd' he
  let x : R4 := ![a,b,d,e]
  have hx : ∀ i, 0 ≤ x i := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hd'
    · exact he
  obtain ⟨o,ho⟩ := nonnegative_order_cover x hx
  have H := local_of_coneForms c (orderBranch o) x (orderCone_branch o x ho)
    hd hi p hl hu (checkOrderTree_sound c o (trees o) (h o) x ho)
  simpa [x,mass4] using H

end RandomPascal
