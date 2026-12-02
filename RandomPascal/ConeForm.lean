import RandomPascal.Normalization
import RandomPascal.ConeTree
import RandomPascal.IntegerBridge
import RandomPascal.RayEnumerationCore

/-! Signed integer linear forms with absolute-value atoms.
All transformations preserve their real interpretation. -/

open scoped BigOperators
noncomputable section
namespace RandomPascal

def plus4 (u v : V4) : V4 :=
  ⟨u.a+v.a,u.b+v.b,u.c+v.c,u.d+v.d⟩

def zero4 : V4 := ⟨0,0,0,0⟩

def intDot4 (u v : V4) : Int :=
  u.a*v.a+u.b*v.b+u.c*v.c+u.d*v.d

theorem realV4_plus (u v : V4) : realV4 (plus4 u v) = realV4 u+realV4 v := by
  funext i
  fin_cases i <;> simp [plus4,realV4,Pi.add_apply]

theorem realV4_zero : realV4 zero4 = 0 := by
  funext i
  fin_cases i <;> simp [zero4,realV4]

theorem intDot4_cast (u v : V4) :
    (intDot4 u v : ℝ) = dot4 (realV4 u) (realV4 v) := by
  simp [intDot4,dot4,realV4]

theorem dot4_add_left_form (u v x : R4) :
    dot4 (u+v) x = dot4 u x + dot4 v x := by
  simp [dot4,Pi.add_apply] <;> ring

theorem dot4_smul_left_form (t : ℝ) (u x : R4) :
    dot4 (t • u) x = t * dot4 u x := by
  simp [dot4,Pi.smul_apply,smul_eq_mul] <;> ring

structure AbsAtom where
  normal : V4
  coeff : Int

def AbsAtom.eval (t : AbsAtom) (x : R4) : ℝ :=
  (t.coeff : ℝ) * |dot4 (realV4 t.normal) x|

def atomsEval (ts : List AbsAtom) (x : R4) : ℝ :=
  (ts.map (fun t => t.eval x)).sum

structure ConeForm where
  linear : V4
  atoms : List AbsAtom

def ConeForm.eval (f : ConeForm) (x : R4) : ℝ :=
  dot4 (realV4 f.linear) x + atomsEval f.atoms x

def ConeForm.lin (u : V4) : ConeForm := ⟨u,[]⟩
def ConeForm.abs (u : V4) : ConeForm := ⟨zero4,[⟨u,1⟩]⟩
def ConeForm.add (f g : ConeForm) : ConeForm :=
  ⟨plus4 f.linear g.linear, f.atoms++g.atoms⟩
def ConeForm.scale (s : Int) (f : ConeForm) : ConeForm :=
  ⟨scale4 s f.linear, f.atoms.map fun t => ⟨t.normal,s*t.coeff⟩⟩

@[simp] theorem ConeForm.eval_lin (u : V4) (x : R4) :
    (ConeForm.lin u).eval x = dot4 (realV4 u) x := by
  simp [ConeForm.lin,ConeForm.eval,atomsEval]

@[simp] theorem ConeForm.eval_abs (u : V4) (x : R4) :
    (ConeForm.abs u).eval x = |dot4 (realV4 u) x| := by
  simp [ConeForm.abs,ConeForm.eval,atomsEval,AbsAtom.eval,realV4_zero,dot4]

@[simp] theorem ConeForm.eval_add (f g : ConeForm) (x : R4) :
    (f.add g).eval x = f.eval x + g.eval x := by
  simp [ConeForm.add,ConeForm.eval,realV4_plus,dot4_add_left_form,atomsEval]
  ring

theorem atomsEval_scale (s : Int) (ts : List AbsAtom) (x : R4) :
    atomsEval (ts.map fun t => ⟨t.normal,s*t.coeff⟩) x =
      (s : ℝ) * atomsEval ts x := by
  induction ts with
  | nil => simp [atomsEval]
  | cons t ts ih =>
    simp only [List.map_cons,atomsEval,List.sum_cons,AbsAtom.eval,Int.cast_mul] at *
    rw [ih]
    ring

@[simp] theorem ConeForm.eval_scale (s : Int) (f : ConeForm) (x : R4) :
    (f.scale s).eval x = (s : ℝ)*f.eval x := by
  simp [ConeForm.scale,ConeForm.eval,realV4_scale,dot4_smul_left_form,
    atomsEval_scale]
  ring

/-- Normalize proportional normals, absorbing the gcd in the weight. -/
def AbsAtom.canonical (t : AbsAtom) : AbsAtom :=
  ⟨normalize t.normal,t.coeff * Int.ofNat (gcd4 t.normal)⟩

theorem canonical_abs (v : V4) (x : R4) :
    |dot4 (realV4 v) x| =
      (gcd4 v : ℝ) * |dot4 (realV4 (normalize v)) x| := by
  have H := congrArg realV4 (scale_divide4 v)
  rw [realV4_scale] at H
  have h : realV4 v = (gcd4 v : ℝ) • realV4 (divide4 v (gcd4 v)) := by
    simpa using H.symm
  rw [h,dot4_smul_left_form,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (gcd4 v : ℝ))]
  rw [normalize_eq]
  split_ifs with hz hn
  · simp [hz]
  · rw [realV4_scale,dot4_smul_left_form,abs_mul]
    norm_num
  · rfl

@[simp] theorem AbsAtom.eval_canonical (t : AbsAtom) (x : R4) :
    t.canonical.eval x = t.eval x := by
  unfold AbsAtom.canonical AbsAtom.eval
  have hc : ((Int.ofNat (gcd4 t.normal) : Int) : ℝ) = (gcd4 t.normal : ℝ) :=
    Int.cast_natCast _
  rw [Int.cast_mul, hc, mul_assoc]
  exact congrArg (fun y : ℝ => (t.coeff : ℝ) * y) (canonical_abs t.normal x).symm

/-- Insertion-order aggregation of equal normalized forms. -/
def insertAtom (t : AbsAtom) : List AbsAtom → List AbsAtom
  | [] => [t]
  | u::us =>
    if t.normal == u.normal then ⟨u.normal,u.coeff+t.coeff⟩::us
    else u::insertAtom t us

theorem atomsEval_insert (t : AbsAtom) (ts : List AbsAtom) (x : R4) :
    atomsEval (insertAtom t ts) x = t.eval x + atomsEval ts x := by
  induction ts with
  | nil => simp [insertAtom,atomsEval]
  | cons u us ih =>
    unfold insertAtom
    split_ifs with h
    · have he : t.normal = u.normal := eq_of_beq h
      simp [atomsEval,AbsAtom.eval,he,Int.cast_add]
      ring
    · simp only [atomsEval,List.map_cons,List.sum_cons] at *
      rw [ih]
      ring

def aggregateAtoms (ts : List AbsAtom) : List AbsAtom :=
  ts.foldl (fun acc t => insertAtom t.canonical acc) []

theorem atomsEval_aggregateAux (ts acc : List AbsAtom) (x : R4) :
    atomsEval (ts.foldl (fun acc t => insertAtom t.canonical acc) acc) x =
      atomsEval ts x + atomsEval acc x := by
  induction ts generalizing acc with
  | nil => simp [atomsEval]
  | cons t ts ih =>
    rw [List.foldl_cons,ih,atomsEval_insert,AbsAtom.eval_canonical]
    simp [atomsEval]
    ring

theorem atomsEval_aggregate (ts : List AbsAtom) (x : R4) :
    atomsEval (aggregateAtoms ts) x = atomsEval ts x := by
  rw [aggregateAtoms,atomsEval_aggregateAux]
  simp [atomsEval]

def ConeForm.aggregate (f : ConeForm) : ConeForm :=
  ⟨f.linear,aggregateAtoms f.atoms⟩

@[simp] theorem ConeForm.eval_aggregate (f : ConeForm) (x : R4) :
    f.aggregate.eval x = f.eval x := by
  simp [ConeForm.aggregate,ConeForm.eval,atomsEval_aggregate]

end RandomPascal
