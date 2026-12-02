import RandomPascal.ConeChecker

/-! Construct the signed absolute-value representation directly from the
original certificate, so the generator's algebraic rearrangement need
not be trusted. The four Bernstein inequalities are unchanged. -/

noncomputable section
namespace RandomPascal

def e0 : V4 := ⟨1,0,0,0⟩
def e1 : V4 := ⟨0,1,0,0⟩
def e2 : V4 := ⟨0,0,1,0⟩
def e3 : V4 := ⟨0,0,0,1⟩

def lift3 (t : V3) (u v w : V4) : V4 :=
  plus4 (plus4 (scale4 t.a u) (scale4 t.b v)) (scale4 t.c w)

theorem lift3_eval (t : V3) (u v w : V4) (x : R4) :
    dot4 (realV4 (lift3 t u v w)) x =
      realDot t (dot4 (realV4 u) x) (dot4 (realV4 v) x) (dot4 (realV4 w) x) := by
  simp [lift3,realV4_plus,realV4_scale,dot4_add_left_form,
    dot4_smul_left_form,realDot]

def fTermForm (t : Term) (u v w : V4) : ConeForm :=
  ((ConeForm.abs (lift3 t.v u v w)).add
    (ConeForm.abs (lift3 t.w u v w))).scale (3*t.f)

def hTermForm (t : Term) (u v w : V4) : ConeForm :=
  ((ConeForm.abs (lift3 t.v u v w)).add
    ((ConeForm.abs (lift3 t.w u v w)).scale (-1))).scale (6*t.h)

def foldForms {α : Type*} (xs : List α) (g : α → ConeForm)
    (base : ConeForm) : ConeForm :=
  xs.foldl (fun acc t => acc.add (g t)) base

theorem foldForms_eval {α : Type*} (xs : List α) (g : α → ConeForm)
    (base : ConeForm) (x : R4) :
    (foldForms xs g base).eval x =
      base.eval x + xs.foldr (fun t acc => (g t).eval x+acc) 0 := by
  induction xs generalizing base with
  | nil => simp [foldForms]
  | cons t ts ih =>
    change (foldForms ts g (base.add (g t))).eval x = _
    rw [ih,ConeForm.eval_add,List.foldr_cons]
    ring

theorem foldr_scaled_form {α : Type*} (xs : List α)
    (g h : α → ℝ) (s : ℝ) (he : ∀ t, g t = s*h t) :
    xs.foldr (fun t acc => g t+acc) 0 =
      s*xs.foldr (fun t acc => h t+acc) 0 := by
  induction xs with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldr_cons,he,ih]
    ring

def fForm (c : Certificate) (u v w : V4) : ConeForm :=
  foldForms c.terms.toList (fun t => fTermForm t u v w)
    ((ConeForm.lin (plus4 (plus4 u v) w)).scale (2*D))

def hForm (c : Certificate) (u v w : V4) : ConeForm :=
  foldForms c.terms.toList (fun t => hTermForm t u v w)
    ((ConeForm.lin (plus4 u (scale4 (-1) w))).scale (6*c.h0))

theorem fForm_eval (c : Certificate) (u v w : V4) (x : R4) :
    (fForm c u v w).eval x =
      600000 * potential c (dot4 (realV4 u) x) (dot4 (realV4 v) x)
        (dot4 (realV4 w) x) := by
  unfold fForm potential
  rw [foldForms_eval]
  rw [foldr_scaled_form _ _ _ 600000]
  · simp [realV4_plus,dot4_add_left_form,D]
    ring
  · intro t
    simp [fTermForm,lift3_eval]
    push_cast
    ring

theorem hForm_eval (c : Certificate) (u v w : V4) (x : R4) :
    (hForm c u v w).eval x =
      600000 * correction c (dot4 (realV4 u) x) (dot4 (realV4 v) x)
        (dot4 (realV4 w) x) := by
  unfold hForm correction
  rw [foldForms_eval]
  rw [foldr_scaled_form _ _ _ 600000]
  · simp [realV4_plus,realV4_scale,dot4_add_left_form,dot4_smul_left_form]
    push_cast
    ring
  · intro t
    simp [hTermForm,lift3_eval]
    push_cast
    ring

def BranchMatches (b : Nat) (x : R4) : Prop :=
  (if bit b 0 then x 1 ≤ x 0 else x 0 ≤ x 1) ∧
  (if bit b 1 then x 2 ≤ x 1 else x 1 ≤ x 2) ∧
  (if bit b 2 then x 3 ≤ x 2 else x 2 ≤ x 3)

def childNormal (b z j : Nat) (u v : V4) : V4 :=
  if bit z j then plus4 u v else
    if bit b j then plus4 u (scale4 (-1) v)
    else plus4 v (scale4 (-1) u)

theorem childNormal_eval (b z j : Nat) (u v : V4) (x : R4)
    (h : if bit b j then dot4 (realV4 v) x ≤ dot4 (realV4 u) x
      else dot4 (realV4 u) x ≤ dot4 (realV4 v) x) :
    dot4 (realV4 (childNormal b z j u v)) x =
      if bit z j then dot4 (realV4 u) x+dot4 (realV4 v) x
      else |dot4 (realV4 u) x-dot4 (realV4 v) x| := by
  unfold childNormal
  split_ifs with hz hb
  · simp [realV4_plus,dot4_add_left_form]
  · simp only [if_pos hb] at h
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    simp [realV4_plus,realV4_scale,dot4_add_left_form,dot4_smul_left_form]
    ring
  · simp only [if_neg hb] at h
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    simp [realV4_plus,realV4_scale,dot4_add_left_form,dot4_smul_left_form]
    ring

theorem e0_eval (x : R4) : dot4 (realV4 e0) x = x 0 := by simp [e0,realV4,dot4]
theorem e1_eval (x : R4) : dot4 (realV4 e1) x = x 1 := by simp [e1,realV4,dot4]
theorem e2_eval (x : R4) : dot4 (realV4 e2) x = x 2 := by simp [e2,realV4,dot4]
theorem e3_eval (x : R4) : dot4 (realV4 e3) x = x 3 := by simp [e3,realV4,dot4]

def outputForm (c : Certificate) (b z : Nat) : ConeForm :=
  fForm c (childNormal b z 0 e0 e1) (childNormal b z 1 e1 e2)
    (childNormal b z 2 e2 e3)

theorem outputForm_eval (c : Certificate) (b z : Nat) (x : R4)
    (hb : BranchMatches b x) :
    (outputForm c b z).eval x = 600000 * potential c
      (if bit z 0 then x 0+x 1 else |x 0-x 1|)
      (if bit z 1 then x 1+x 2 else |x 1-x 2|)
      (if bit z 2 then x 2+x 3 else |x 2-x 3|) := by
  unfold outputForm
  rw [fForm_eval]
  rw [childNormal_eval _ _ _ _ _ _ (by simpa [e0_eval,e1_eval] using hb.1),
      childNormal_eval _ _ _ _ _ _ (by simpa [e1_eval,e2_eval] using hb.2.1),
      childNormal_eval _ _ _ _ _ _ (by simpa [e2_eval,e3_eval] using hb.2.2)]
  simp only [e0_eval,e1_eval,e2_eval,e3_eval]

def baseForm (c : Certificate) : ConeForm :=
  (((fForm c e0 e1 e2).scale (-1)).add
    ((fForm c e1 e2 e3).scale (-1))).add
    (((hForm c e0 e1 e2).add ((hForm c e1 e2 e3).scale (-1))).scale 2)

def rawBernsteinForm (c : Certificate) (b k : Nat) : ConeForm :=
  let s := bin3 k*c.den^3
  let base := (baseForm c).scale s
  let initial := base.add (ConeForm.lin ⟨-12*s,-12*s,-12*s,-12*s⟩)
  foldForms (List.range 8) (fun z => (outputForm c b z).scale (2*weights c k z)) initial

def bernsteinForm (c : Certificate) (b k : Nat) : ConeForm :=
  (rawBernsteinForm c b k).aggregate

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem bernsteinForm_eval (c : Certificate) (b : Nat) (k : Fin 4)
    (x : R4) (hb : BranchMatches b x) (hd : c.den ≠ 0) :
    (bernsteinForm c b k).eval x =
      1200000*(c.den : ℝ)^3*polarizedSum c k (x 0) (x 1) (x 2) (x 3)
        -12*(bin3 k : ℝ)*(c.den : ℝ)^3*mass4 x := by
  have hd' : (c.den : ℝ) ≠ 0 := by exact_mod_cast hd
  unfold bernsteinForm rawBernsteinForm
  rw [ConeForm.eval_aggregate,foldForms_eval]
  simp only [baseForm,ConeForm.eval_add,ConeForm.eval_scale,ConeForm.eval_lin,
    fForm_eval,hForm_eval,e0_eval,e1_eval,e2_eval,e3_eval]
  simp_rw [ConeForm.eval_scale,outputForm_eval _ _ _ _ hb]
  fin_cases k <;>
    norm_num [weights,weight,probabilityFactor,bit,pop3,bin3,
      List.range_succ,List.foldl,List.foldr,polarizedSum,lowP,highP,
      gap,expect3,mix,realV4,dot4,mass4] <;>
    push_cast <;> field_simp [hd'] <;> ring

theorem polarized_of_coneForm (c : Certificate) (b : Nat) (k : Fin 4)
    (x : R4) (hb : BranchMatches b x) (hd : 0 < c.den)
    (h : 0 ≤ (bernsteinForm c b k).eval x) :
    (bin3 k : ℝ)*mass4 x/100000 ≤ polarizedSum c k (x 0) (x 1) (x 2) (x 3) := by
  rw [bernsteinForm_eval c b k x hb (ne_of_gt hd)] at h
  have hp : 0 < (c.den : ℝ) := by exact_mod_cast hd
  have hs : 0 < 1200000*(c.den : ℝ)^3 := by positivity
  apply le_of_mul_le_mul_left _ hs
  calc
    _ = 12*(bin3 k : ℝ)*(c.den : ℝ)^3*mass4 x := by ring
    _ ≤ _ := by linarith

theorem local_of_coneForms (c : Certificate) (b : Nat) (x : R4)
    (hb : BranchMatches b x) (hd : 0 < c.den)
    (hi : lowP c < highP c) (p : ℝ) (hl : lowP c ≤ p) (hu : p ≤ highP c)
    (h : ∀ k : Fin 4, 0 ≤ (bernsteinForm c b k).eval x) :
    mass4 x/100000 ≤ gap (potential c) (correction c) p p p (x 0) (x 1) (x 2) (x 3) := by
  let L := lowP c
  let U := highP c
  let t := (p-L)/(U-L)
  have hUL : 0 < U-L := sub_pos.mpr hi
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hUL.le
  have ht1 : t ≤ 1 := (div_le_one hUL).2 (by linarith)
  have he : L+(U-L)*t = p := by
    dsimp [t]
    field_simp [ne_of_gt hUL] <;> ring
  have h0 := polarized_of_coneForm c b (0 : Fin 4) x hb hd (h 0)
  have h1 := polarized_of_coneForm c b (1 : Fin 4) x hb hd (h 1)
  have h2 := polarized_of_coneForm c b (2 : Fin 4) x hb hd (h 2)
  have h3 := polarized_of_coneForm c b (3 : Fin 4) x hb hd (h 3)
  norm_num [bin3,polarizedSum] at h0 h1 h2 h3
  rw [← he]
  apply gap_ge_of_polarized _ _ L U t _ _ _ _ _ ht0 ht1
  · linarith
  · linarith
  · linarith
  · linarith

end RandomPascal
