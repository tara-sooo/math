import CurvedDudeney.Finite

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Zeta
open scoped BigOperators

/-- Basis extension, with the two prescribed values. No continuity is imposed. -/
theorem exists_projection (K : Subfield ℝ) (B : ℝ) (hB : B ∉ K) :
    ∃ l : ℝ →ₗ[K] K, l 1 = 0 ∧ l B = 1 := by
  let U : Submodule K ℝ := Submodule.span K ({1} : Set ℝ)
  have hBU : B ∉ U := by
    intro h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
    change (a : ℝ) * 1 = B at ha
    have ha' : (a : ℝ) = B := by simpa using ha
    exact hB (ha' ▸ a.property)
  obtain ⟨l, hl, hval⟩ :=
    LinearMap.exists_extend_of_notMem (0 : U →ₗ[K] K) hBU 1
  have h1 : (1 : ℝ) ∈ U := Submodule.subset_span (by simp)
  refine ⟨l, ?_, hval⟩
  have hh := congrArg (fun f : U →ₗ[K] K => f ⟨1, h1⟩) hl
  simpa using hh

/-- Real coordinates of a K-valued projection. -/
def project {K : Subfield ℝ} (l : ℝ →ₗ[K] K) (x : ℝ) : ℝ := (l x : ℝ)

@[simp] theorem project_zero {K : Subfield ℝ} (l : ℝ →ₗ[K] K) :
    project l 0 = 0 := by simp [project]

@[simp] theorem project_add {K : Subfield ℝ} (l : ℝ →ₗ[K] K) (x y : ℝ) :
    project l (x + y) = project l x + project l y := by simp [project]

@[simp] theorem project_sub {K : Subfield ℝ} (l : ℝ →ₗ[K] K) (x y : ℝ) :
    project l (x - y) = project l x - project l y := by simp [project]

theorem project_mul {K : Subfield ℝ} (l : ℝ →ₗ[K] K) (a : K) (x : ℝ) :
    project l ((a : ℝ) * x) = (a : ℝ) * project l x := by
  change ((l (a • x) : K) : ℝ) = _
  rw [map_smul]
  rfl

abbrev Point := ℝ × ℝ
abbrev DirectedEdge := Point × Point

def det (v w : Point) : ℝ := v.1 * w.2 - v.2 * w.1

def projectedPoint {K : Subfield ℝ} (l : ℝ →ₗ[K] K) (v : Point) : Point :=
  (project l v.1, project l v.2)

def projectedDet {K : Subfield ℝ} (l : ℝ →ₗ[K] K) (v w : Point) : ℝ :=
  det (projectedPoint l v) (projectedPoint l w)

def edgeSum {K : Subfield ℝ} (l : ℝ →ₗ[K] K) (es : List DirectedEdge) : ℝ :=
  (es.map fun e => projectedDet l e.1 e.2).sum

/-- Both differences lie on a single line with K direction.
The two lengths are real, not required to lie in K. -/
def FlatOver (K : Subfield ℝ) (v w z : Point) : Prop :=
  ∃ (t u : ℝ) (a b : K),
    w.1 - v.1 = t * (a : ℝ) ∧ w.2 - v.2 = t * (b : ℝ) ∧
    z.1 - v.1 = u * (a : ℝ) ∧ z.2 - v.2 = u * (b : ℝ)

theorem flat_removal {K : Subfield ℝ} (l : ℝ →ₗ[K] K)
    (v w z : Point) (h : FlatOver K v w z) :
    projectedDet l v w + projectedDet l w z = projectedDet l v z := by
  obtain ⟨t, u, a, b, h1, h2, h3, h4⟩ := h
  have eq1 : project l w.1 - project l v.1 = (a : ℝ) * project l t := by
    rw [← project_sub, h1, mul_comm t, project_mul]
  have eq2 : project l w.2 - project l v.2 = (b : ℝ) * project l t := by
    rw [← project_sub, h2, mul_comm t, project_mul]
  have eq3 : project l z.1 - project l v.1 = (a : ℝ) * project l u := by
    rw [← project_sub, h3, mul_comm u, project_mul]
  have eq4 : project l z.2 - project l v.2 = (b : ℝ) * project l u := by
    rw [← project_sub, h4, mul_comm u, project_mul]
  have e1 : project l w.1 = project l v.1 + (a : ℝ) * project l t := by linarith
  have e2 : project l w.2 = project l v.2 + (b : ℝ) * project l t := by linarith
  have e3 : project l z.1 = project l v.1 + (a : ℝ) * project l u := by linarith
  have e4 : project l z.2 = project l v.2 + (b : ℝ) * project l u := by linarith
  simp only [projectedDet, det, projectedPoint]
  rw [e1, e2, e3, e4]
  ring

/-- Algebraic rewrite certificate on oriented formal edge occurrences.
List positions retain multiplicity even for coincident endpoint coordinates.
Only K-direction flat splits and exact reversed twins may disappear. -/
inductive EdgeRewrite (K : Subfield ℝ) : List DirectedEdge → List DirectedEdge → Prop
  | refl (es : List DirectedEdge) : EdgeRewrite K es es
  | trans {es fs gs : List DirectedEdge} :
      EdgeRewrite K es fs → EdgeRewrite K fs gs → EdgeRewrite K es gs
  | symm {es fs : List DirectedEdge} : EdgeRewrite K es fs → EdgeRewrite K fs es
  | perm {es fs : List DirectedEdge} : es.Perm fs → EdgeRewrite K es fs
  | flat (pre post : List DirectedEdge) (v w z : Point) :
      FlatOver K v w z →
      EdgeRewrite K (pre ++ (v,w) :: (w,z) :: post) (pre ++ (v,z) :: post)
  | twin (pre post : List DirectedEdge) (v w : Point) :
      EdgeRewrite K (pre ++ (v,w) :: (w,v) :: post) (pre ++ post)

theorem edgeRewrite_sound {K : Subfield ℝ} (l : ℝ →ₗ[K] K)
    {es fs : List DirectedEdge} (h : EdgeRewrite K es fs) :
    edgeSum l es = edgeSum l fs := by
  induction h with
  | refl _ => rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | symm _ ih => exact ih.symm
  | perm hp =>
    exact (hp.map (fun e => projectedDet l e.1 e.2)).sum_eq
  | flat pre post v w z hf =>
    simp only [edgeSum, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    linarith [flat_removal l v w z hf]
  | twin pre post v w =>
    simp only [edgeSum, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      projectedDet, projectedPoint, det]
    ring

/-- Oriented outer triangle/square in common square-side-one coordinates. -/
def triangleEdges (B : ℝ) : List DirectedEdge :=
  [((0,0),(B,0)), ((B,0),(B/2,Real.sqrt 3 * B/2)),
    ((B/2,Real.sqrt 3 * B/2),(0,0))]

def squareEdges : List DirectedEdge :=
  [((0,0),(1,0)), ((1,0),(1,1)), ((1,1),(0,1)), ((0,1),(0,0))]

theorem project_mem_zero {K : Subfield ℝ} (l : ℝ →ₗ[K] K)
    (h1 : l 1 = 0) (a : K) : project l (a : ℝ) = 0 := by
  calc
    project l (a : ℝ) = project l ((a : ℝ) * 1) := by rw [mul_one]
    _ = (a : ℝ) * project l 1 := project_mul l a 1
    _ = 0 := by simp [project, h1]

/-- The algebraic target discrepancy, independent of the three events.
The inputs are geometric rewrite certificates and congruence invariance,
not an assumption of equality of the two target determinant sums. -/
theorem projection_contradiction (K : Subfield ℝ) (B : ℝ)
    (hB : B ∉ K) (hs : Real.sqrt 3 ∈ K)
    (source target : List DirectedEdge)
    (hsource : EdgeRewrite K source (triangleEdges B))
    (htarget : EdgeRewrite K target squareEdges)
    (hcongr : ∀ l : ℝ →ₗ[K] K, edgeSum l source = edgeSum l target) : False := by
  obtain ⟨l, h1, hB1⟩ := exists_projection K B hB
  have p1 : project l 1 = 0 := by simp [project, h1]
  have pB : project l B = 1 := by simp [project, hB1]
  let half : K := (2 : K)⁻¹
  let s : K := ⟨Real.sqrt 3, hs⟩
  have hh : (half : ℝ) = 1 / 2 := by norm_num [half]
  have hhalf : project l (B / 2) = 1 / 2 := by
    calc
      project l (B / 2) = project l ((half : ℝ) * B) := by rw [hh]; ring_nf
      _ = _ := by rw [project_mul, hh, pB, mul_one]
  have hheight : project l (Real.sqrt 3 * B / 2) = Real.sqrt 3 / 2 := by
    calc
      project l (Real.sqrt 3 * B / 2) =
          project l ((s : ℝ) * (B / 2)) := by change project l (_ * B / 2) = project l (_ * (B / 2)); congr 1; ring
      _ = _ := by rw [project_mul, hhalf]; change Real.sqrt 3 * (1/2) = _; ring
  have he := (edgeRewrite_sound l hsource).symm.trans
    ((hcongr l).trans (edgeRewrite_sound l htarget))
  simp [edgeSum, triangleEdges, squareEdges, projectedDet, projectedPoint, det,
    p1, pB, hhalf, hheight] at he
  have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  linarith

end CurvedDudeney.Zeta
