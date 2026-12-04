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
  have hh : (half : ℝ) = 1 / 2 := by
    change (2 : ℝ)⁻¹ = 1 / 2
    norm_num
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

/-- A normalized affine coordinate representation. The determinant constraint
is kept separate so reflections are treated explicitly. -/
structure AffineK (K : Subfield ℝ) where
  a : K
  b : K
  c : K
  d : K
  tx : ℝ
  ty : ℝ

def AffineK.lin {K : Subfield ℝ} (A : AffineK K) (v : Point) : Point :=
  ((A.a : ℝ) * v.1 + (A.b : ℝ) * v.2,
   (A.c : ℝ) * v.1 + (A.d : ℝ) * v.2)

def AffineK.apply {K : Subfield ℝ} (A : AffineK K) (v : Point) : Point :=
  ((A.lin v).1 + A.tx, (A.lin v).2 + A.ty)

def AffineK.determinant {K : Subfield ℝ} (A : AffineK K) : ℝ :=
  (A.a : ℝ) * (A.d : ℝ) - (A.b : ℝ) * (A.c : ℝ)

def AffineK.potential {K : Subfield ℝ} (A : AffineK K) (l : ℝ →ₗ[K] K)
    (v : Point) : ℝ :=
  det (projectedPoint l (A.tx,A.ty)) (A.lin (projectedPoint l v))

theorem affine_det {K : Subfield ℝ} (A : AffineK K) (l : ℝ →ₗ[K] K)
    (v w : Point) :
    projectedDet l (A.apply v) (A.apply w) =
      A.determinant * projectedDet l v w + A.potential l w - A.potential l v := by
  simp only [projectedDet, projectedPoint, det, AffineK.apply, AffineK.lin,
    AffineK.potential, AffineK.determinant, project_add, project_mul]
  ring

/-- Closedness here is equality of endpoint multisets; simplicity is irrelevant. -/
def CycleClosed (es : List DirectedEdge) : Prop :=
  (es.map Prod.fst).Perm (es.map Prod.snd)

theorem affine_sum {K : Subfield ℝ} (A : AffineK K) (l : ℝ →ₗ[K] K)
    (es : List DirectedEdge) :
    edgeSum l (es.map fun e => (A.apply e.1,A.apply e.2)) =
      A.determinant * edgeSum l es +
        (es.map fun e => A.potential l e.2).sum -
        (es.map fun e => A.potential l e.1).sum := by
  induction es with
  | nil => simp [edgeSum]
  | cons e es ih =>
    simp only [edgeSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [affine_det, ih]
    ring

theorem cyclic_affine_sum {K : Subfield ℝ} (A : AffineK K) (l : ℝ →ₗ[K] K)
    (es : List DirectedEdge) (hc : CycleClosed es) :
    edgeSum l (es.map fun e => (A.apply e.1,A.apply e.2)) =
      A.determinant * edgeSum l es := by
  change (es.map Prod.fst).Perm (es.map Prod.snd) at hc
  have hp := (hc.map (A.potential l)).sum_eq
  simp only [List.map_map, Function.comp_def] at hp
  rw [affine_sum, ← hp]
  ring

theorem reversed_edge_sum {K : Subfield ℝ} (l : ℝ →ₗ[K] K)
    (es : List DirectedEdge) :
    edgeSum l (es.map fun e => (e.2,e.1)) = -edgeSum l es := by
  induction es with
  | nil => simp [edgeSum]
  | cons e es ih =>
    simp only [edgeSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [projectedDet, projectedPoint, det]
    ring

/-- Positive boundary orientation is restored after a reflection by swapping
the endpoints of each edge occurrence. The order of the list is immaterial. -/
def AffineK.transport {K : Subfield ℝ} (A : AffineK K) (es : List DirectedEdge) :
    List DirectedEdge := by
  classical
  let fs := es.map fun e => (A.apply e.1,A.apply e.2)
  exact if A.determinant = 1 then fs else fs.map fun e => (e.2,e.1)

theorem transport_preserves {K : Subfield ℝ} (A : AffineK K) (l : ℝ →ₗ[K] K)
    (es : List DirectedEdge) (hc : CycleClosed es)
    (hd : A.determinant = 1 ∨ A.determinant = -1) :
    edgeSum l (A.transport es) = edgeSum l es := by
  classical
  rcases hd with hd | hd
  · simp [AffineK.transport, hd, cyclic_affine_sum A l es hc]
  · have hn : A.determinant ≠ 1 := by rw [hd]; norm_num
    rw [AffineK.transport, if_neg hn, reversed_edge_sum, cyclic_affine_sum A l es hc, hd]
    ring

@[simp] theorem edgeSum_append {K : Subfield ℝ} (l : ℝ →ₗ[K] K)
    (es fs : List DirectedEdge) : edgeSum l (es ++ fs) = edgeSum l es + edgeSum l fs := by
  simp [edgeSum]

def joinCycles (es : Fin 3 → List DirectedEdge) : List DirectedEdge :=
  es 0 ++ es 1 ++ es 2

/-- Three closed retained cycles, normalized actual affine transports and
raw incidence rewrite certificates suffice for the field contradiction.
This theorem does not mention pairings, events or embedding. -/
theorem projection_contradiction_cycles (K : Subfield ℝ) (B : ℝ)
    (hB : B ∉ K) (hs : Real.sqrt 3 ∈ K)
    (es : Fin 3 → List DirectedEdge) (A : Fin 3 → AffineK K)
    (hc : ∀ i, CycleClosed (es i))
    (hd : ∀ i, (A i).determinant = 1 ∨ (A i).determinant = -1)
    (hsource : EdgeRewrite K (joinCycles es) (triangleEdges B))
    (htarget : EdgeRewrite K (joinCycles fun i => (A i).transport (es i)) squareEdges) :
    False := by
  apply projection_contradiction K B hB hs _ _ hsource htarget
  intro l
  simp only [joinCycles, edgeSum_append]
  rw [transport_preserves (A 0) l (es 0) (hc 0) (hd 0),
    transport_preserves (A 1) l (es 1) (hc 1) (hd 1),
    transport_preserves (A 2) l (es 2) (hc 2) (hd 2)]

end CurvedDudeney.Zeta
