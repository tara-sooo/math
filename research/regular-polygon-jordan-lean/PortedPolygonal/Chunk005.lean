-- MODIFIED source layout / imports for Lean 4.32.2 by the RegularJordan port.
-- Based on Kaito Ariga, kanicoro0/regular-polygon-dissection, 757b4a18eea87584707afe09edc34cd3d36325cd.
-- Apache-2.0. See the vendor license and attribution.
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.LocallyConstant.Basic
import PortedPolygonal.Chunk000
import PortedPolygonal.Chunk001
import PortedPolygonal.Chunk002
import PortedPolygonal.Chunk003
import PortedPolygonal.Chunk004

section
-- Source: PolygonDissection/TargetCornerGeometry.lean
-- import hoisted: import PolygonDissection.CellKernelMarking
-- import hoisted: import PolygonDissection.TargetCornerOwnership

/-! Standard target vertices are genuine extreme boundary points.
This connects the concrete target geometry to arbitrary raw witnesses,
without minimizing the raw polygon representation. Unbuilt draft. -/
open Set
namespace PolygonDissection.TargetCornerGeometry
open ProblemStatement TargetCornerOwnership CellKernelMarking
open GeometricSubdivision

noncomputable section

def height (a : ℝ) : ℝ := Real.sqrt 3*a/2

def Bary (a : ℝ) (p : Plane) : Prop :=
  ∃ r s t : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧ r+s+t=1 ∧
    p.1 = s*a+t*(a/2) ∧ p.2 = t*height a

/-- The direct barycentric containment uses only convexHull_min.
The same three coefficients can later be transported by each rigid
motion, so no separate acute-cone representation is needed. -/
theorem triangle_bary (a : ℝ) {p : Plane} (hp : p ∈ triangle a) :
    Bary a p := by
  let B : Set Plane := {x | Bary a x}
  have hconv : Convex ℝ B := by
    intro x hx y hy u w hu hw huw
    obtain ⟨r,s,t,hr,hs,ht,hsum,hx1,hx2⟩ := hx
    obtain ⟨r',s',t',hr',hs',ht',hsum',hy1,hy2⟩ := hy
    refine ⟨u*r+w*r',u*s+w*s',u*t+w*t',
      add_nonneg (mul_nonneg hu hr) (mul_nonneg hw hr'),
      add_nonneg (mul_nonneg hu hs) (mul_nonneg hw hs'),
      add_nonneg (mul_nonneg hu ht) (mul_nonneg hw ht'),?_,?_,?_⟩
    · calc
        _ = u*(r+s+t)+w*(r'+s'+t') := by ring
        _ = 1 := by rw [hsum,hsum']; linarith
    · change u*x.1+w*y.1 = _
      rw [hx1,hy1]
      ring
    · change u*x.2+w*y.2 = _
      rw [hx2,hy2]
      ring
  have hsub : ({(0,0),(a,0),(a/2,Real.sqrt 3*a/2)} : Set Plane) ⊆ B := by
    intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with h|h|h
    · subst x
      exact ⟨1,0,0,by norm_num,by norm_num,by norm_num,by norm_num,by simp,by simp⟩
    · subst x
      exact ⟨0,1,0,by norm_num,by norm_num,by norm_num,by norm_num,by simp,by simp⟩
    · subst x
      exact ⟨0,0,1,by norm_num,by norm_num,by norm_num,by norm_num,by simp,by simp [height]⟩
  exact convexHull_min hsub hconv hp

theorem height_pos {a : ℝ} (ha : 0 < a) : 0 < height a := by
  unfold height
  exact div_pos (mul_pos (Real.sqrt_pos.2 (by norm_num)) ha) (by norm_num)

theorem triangle_bounds {a : ℝ} (ha : 0 < a) {p : Plane} (hp : p ∈ triangle a) :
    0 ≤ p.1 ∧ p.1 ≤ a ∧ 0 ≤ p.2 ∧ p.2 ≤ height a ∧
      (p.2 = height a → p.1 = a/2) := by
  obtain ⟨r,s,t,hr,hs,ht,hsum,hx,hy⟩ := triangle_bary a hp
  have hh := height_pos ha
  have htle : t ≤ 1 := by linarith
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hx]
    positivity
  · rw [hx]
    nlinarith [mul_nonneg ha.le hr,mul_nonneg ha.le ht,
      congrArg (fun x : ℝ => x*a) hsum]
  · rw [hy]
    positivity
  · rw [hy]
    simpa using mul_le_mul_of_nonneg_right htle hh.le
  · intro he
    have ht1 : t = 1 := by
      have htprod : t*height a = height a := hy.symm.trans he
      have hprod : (t-1)*height a = 0 := by
        calc
          _ = t*height a-height a := by ring
          _ = 0 := sub_eq_zero.mpr htprod
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hh.ne')
    have hs0 : s=0 := by linarith
    rw [hx,hs0,ht1]
    ring

theorem triangle_corner_extreme {a : ℝ} (ha : 0 < a) (i : Fin 3) :
    StrictExtreme (triangle a) (corner a i) := by
  intro p hp q hq u hu0 hu1 he
  have hpb := triangle_bounds ha hp
  have hqb := triangle_bounds ha hq
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  change p.1+u*(q.1-p.1) = (corner a i).1 at hx
  change p.2+u*(q.2-p.2) = (corner a i).2 at hy
  fin_cases i
  · apply Prod.ext
    · exact scalar_extreme a p.1 q.1 _ u ⟨hpb.1,hpb.2.1⟩ ⟨hqb.1,hqb.2.1⟩
        (Or.inl (by simp [corner])) ⟨hu0,hu1⟩ hx
    · exact scalar_extreme (height a) p.2 q.2 _ u ⟨hpb.2.2.1,hpb.2.2.2.1⟩
        ⟨hqb.2.2.1,hqb.2.2.2.1⟩ (Or.inl (by simp [corner])) ⟨hu0,hu1⟩ hy
  · apply Prod.ext
    · exact scalar_extreme a p.1 q.1 _ u ⟨hpb.1,hpb.2.1⟩ ⟨hqb.1,hqb.2.1⟩
        (Or.inr (by simp [corner])) ⟨hu0,hu1⟩ hx
    · exact scalar_extreme (height a) p.2 q.2 _ u ⟨hpb.2.2.1,hpb.2.2.2.1⟩
        ⟨hqb.2.2.1,hqb.2.2.2.1⟩ (Or.inl (by simp [corner])) ⟨hu0,hu1⟩ hy
  · have htop : p.2 = (corner a (2 : Fin 3)).2 :=
      scalar_extreme (height a) p.2 q.2 _ u ⟨hpb.2.2.1,hpb.2.2.2.1⟩
        ⟨hqb.2.2.1,hqb.2.2.2.1⟩ (Or.inr (by simp [corner,height])) ⟨hu0,hu1⟩ hy
    have htop' : p.2 = height a := by simpa [corner,height] using htop
    apply Prod.ext
    · simpa [corner] using hpb.2.2.2.2 htop'
    · exact htop

/-- No point attaining a lower or upper vertical support bound can be
interior, by a single explicit point of every metric ball. -/
theorem support_frontier (X : Set Plane) (p : Plane) (hp : p ∈ X)
    (h : (∀ x ∈ X, p.2 ≤ x.2) ∨ (∀ x ∈ X, x.2 ≤ p.2)) :
    p ∈ frontier X := by
  change p ∈ closure X ∧ p ∉ interior X
  refine ⟨subset_closure hp,?_⟩
  intro hi
  obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hi
  rcases h with hlo|hhi
  · let z : Plane := (p.1,p.2-e/2)
    have hz : z ∈ Metric.ball p e := by
      rw [Metric.mem_ball,Prod.dist_eq]
      change max (dist p.1 p.1) (dist (p.2-e/2) p.2) < e
      rw [dist_self,Real.dist_eq]
      have hh : p.2-e/2-p.2 = -(e/2) := by ring
      rw [hh,abs_neg,abs_of_pos (by linarith : 0 < e/2)]
      exact max_lt_iff.mpr ⟨by linarith,by linarith⟩
    have hbound := hlo z (interior_subset (hball hz))
    change p.2 ≤ p.2-e/2 at hbound
    linarith
  · let z : Plane := (p.1,p.2+e/2)
    have hz : z ∈ Metric.ball p e := by
      rw [Metric.mem_ball,Prod.dist_eq]
      change max (dist p.1 p.1) (dist (p.2+e/2) p.2) < e
      rw [dist_self,Real.dist_eq]
      have hh : p.2+e/2-p.2 = e/2 := by ring
      rw [hh,abs_of_pos (by linarith : 0 < e/2)]
      exact max_lt_iff.mpr ⟨by linarith,by linarith⟩
    have hbound := hhi z (interior_subset (hball hz))
    change p.2+e/2 ≤ p.2 at hbound
    linarith

theorem triangle_corner_frontier {a : ℝ} (ha : 0 < a) (i : Fin 3) :
    corner a i ∈ frontier (triangle a) := by
  apply support_frontier _ _ (corner_mem a i)
  fin_cases i
  · left
    intro p hp
    simpa [corner] using (triangle_bounds ha hp).2.2.1
  · left
    intro p hp
    simpa [corner] using (triangle_bounds ha hp).2.2.1
  · right
    intro p hp
    simpa [corner,height] using (triangle_bounds ha hp).2.2.2.1

theorem square_corner_frontier {s : ℝ} (hs : 0 ≤ s) (p : Plane)
    (hx : p.1=0 ∨ p.1=s) (hy : p.2=0 ∨ p.2=s) :
    p ∈ frontier (square s) := by
  have hp : p ∈ square s := by
    change 0 ≤ p.1 ∧ p.1 ≤ s ∧ 0 ≤ p.2 ∧ p.2 ≤ s
    rcases hx with hx|hx <;> rcases hy with hy|hy <;> simp [hx,hy,hs]
  apply support_frontier _ _ hp
  rcases hy with h|h
  · left
    intro x hx
    rw [h]
    exact hx.2.2.1
  · right
    intro x hx
    rw [h]
    exact hx.2.2.2

end
end PolygonDissection.TargetCornerGeometry
end

section
-- Source: PolygonDissection/CellKernelOrders.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.CellKernelFaces
-- import hoisted: import PolygonDissection.CellKernelNumbering
-- import hoisted: import PolygonDissection.FiniteCycleOrder

/-! Anchored face and rotation numbering on the same raw witness.
Draft pending target build and audit. -/
namespace PolygonDissection.CellKernelOrders
open Set
open CellOwnerWitness CellFaceOrder DirectedCells CellIncidence
open CellKernelCount CellKernelIntervals CellKernelFaces CellKernelMarking
open CellKernelNumbering FiniteCycleOrder
open AffineSectorTransport GeometricSubdivision LocalPolygonGeometry
noncomputable section

variable {I : Type*} [Fintype I] {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
variable (D : Data n v s Q) (R : Plane → Prop)
  (hhit : ∀ i, ∃ b : FaceCell (s i), R (D.start ⟨i,b⟩))
  (hdeg : ∀ d, ¬ R (D.start d) → degree D (D.start d) = 2)

local instance : Fintype (Occurrence n s) := Fintype.ofFinite _
local instance : DecidableEq (Occurrence n s) := Classical.decEq _
local instance : Fintype (Retained D R) := Fintype.ofFinite _

def facePerm : Equiv.Perm (Retained D R) :=
  Equiv.ofBijective (CellKernelFaces.next D R hhit) (next_bijective D R hhit hdeg)

def faceSet (i : I) : Finset (Retained D R) := by
  classical
  exact Finset.univ.filter (fun a => a.val.1 = i)

theorem mem_faceSet (i : I) (a : Retained D R) :
    a ∈ faceSet D R i ↔ a.val.1 = i := by
  classical
  simp [faceSet]

theorem faceCycle (i : I) :
    (facePerm D R hhit hdeg).IsCycleOn (faceSet D R i : Set (Retained D R)) := by
  apply cycle_of_iterates
  · intro a
    rw [mem_faceSet,mem_faceSet]
    change a.val.1 = i ↔ (CellKernelFaces.next D R hhit a).val.1 = i
    rw [next_owner]
  · intro a ha b hb
    exact (reaches_iff_owner D R hhit hdeg a b).mpr
      (((mem_faceSet D R i a).mp ha).trans ((mem_faceSet D R i b).mp hb).symm)

def faceOrder (i : I) (a : Retained D R) (ha : a.val.1=i) :
    Fin (faceSet D R i).card ≃ ↥(faceSet D R i) :=
  numbering _ _ (faceCycle D R hhit hdeg i) a ((mem_faceSet D R i a).mpr ha)

/-- Opposite to the exterior face direction is exactly the orientation
required for the exterior word. Anchor at the chosen target corner. -/
def reverseFaceOrder (i : I) (a : Retained D R) (ha : a.val.1=i) :
    Fin (faceSet D R i).card ≃ ↥(faceSet D R i) :=
  numbering (facePerm D R hhit hdeg)⁻¹ _ (faceCycle D R hhit hdeg i).inv
    a ((mem_faceSet D R i a).mpr ha)

theorem reverseFaceOrder_step (i : I) (a : Retained D R) (ha : a.val.1=i)
    (j : Fin (faceSet D R i).card) :
    CellKernelFaces.next D R hhit
      (reverseFaceOrder D R hhit hdeg i a ha
        ⟨(j.val+1)%(faceSet D R i).card,Nat.mod_lt _
          (Finset.card_pos.mpr ⟨a,(mem_faceSet D R i a).mpr ha⟩)⟩).val =
      (reverseFaceOrder D R hhit hdeg i a ha j).val := by
  have h := numbering_step (facePerm D R hhit hdeg)⁻¹ _
    (faceCycle D R hhit hdeg i).inv a ((mem_faceSet D R i a).mpr ha) j
  have he := congrArg (facePerm D R hhit hdeg) h
  simpa only [Equiv.Perm.inv_def,Equiv.apply_symm_apply,reverseFaceOrder,facePerm,Equiv.coe_ofBijective] using he.symm

/-- Local order can be obtained directly on the raw vertex fiber, since
retention keeps every outgoing dart of any retained vertex. -/
def vertexSet (p : Plane) : Finset (Occurrence n s) := by
  classical
  exact Finset.univ.filter (fun d => D.start d = p)

theorem mem_vertexSet (p : Plane) (d : Occurrence n s) :
    d ∈ vertexSet D p ↔ D.start d = p := by
  classical
  simp [vertexSet]

theorem vertexCycle (p : Plane)
    (hrot : ∀ a b, D.start a = D.start b → ∃ m : ℕ,
      ((D.rho : Occurrence n s → Occurrence n s)^[m]) a = b) :
    D.rho.IsCycleOn (vertexSet D p : Set (Occurrence n s)) := by
  apply cycle_of_iterates
  · intro a
    rw [mem_vertexSet,mem_vertexSet,D.rho_start]
  · intro a ha b hb
    exact hrot a b (((mem_vertexSet D p a).mp ha).trans ((mem_vertexSet D p b).mp hb).symm)

def vertexOrder (p : Plane) (a : Occurrence n s) (ha : D.start a=p)
    (hrot : ∀ a b, D.start a = D.start b → ∃ m : ℕ,
      ((D.rho : Occurrence n s → Occurrence n s)^[m]) a = b) :
    Fin (vertexSet D p).card ≃ ↥(vertexSet D p) :=
  numbering _ _ (vertexCycle D p hrot) a ((mem_vertexSet D p a).mpr ha)

section Exterior
variable {A : Type*} [Fintype A]
  {n' : Option A → ℕ} {v' : ∀ i, Fin (n' i) → Plane}
  {s' : ∀ i, Fin (n' i) → Finset ℝ} {Q' : Option A → Set Plane}
variable (E : Data n' v' s' Q')

/-- The two boundary darts at a vertex are the unique exterior-owned
dart and its local rotation predecessor. This does not depend on the
choice of raw subdivisions or on a geometric ray sort. -/
theorem boundary_ends (a d : Occurrence n' s') (ha : a.1=none)
    (hs : E.start d = E.start a) :
    (d.1 = none ∨ (E.twin d).1 = none) ↔
      (d = a ∨ d = E.rho.symm a) := by
  constructor
  · rintro (h|h)
    · exact Or.inl (same_start_owner E d a hs (h.trans ha.symm))
    · right
      apply E.rho.injective
      rw [Equiv.apply_symm_apply]
      exact same_start_owner E (E.rho d) a
        ((E.rho_start d).trans hs) (h.trans ha.symm)
  · rintro (rfl|rfl)
    · exact Or.inl ha
    · right
      change (E.rho (E.rho.symm a)).1=none
      rwa [Equiv.apply_symm_apply]

theorem boundary_port_upper (a : Occurrence n' s') (ha : a.1=none)
    (hthree : Fintype.card A=3) :
    ports E (E.start a) ≤ 2 := by
  have hd := E.vertex_degree_le (E.start a)
  rw [← degree_eq_card,Fintype.card_option,hthree] at hd
  rw [exterior_ports E _ a rfl ha]
  omega

theorem side_retained_port_positive (corners : Finset Plane)
    (a : Occurrence n' s') (ha : a.1=none)
    (hk : keep E corners (E.start a)) (hc : E.start a ∉ corners) :
    0 < ports E (E.start a) := by
  have hd : 3 ≤ degree E (E.start a) := hk.resolve_left hc
  rw [exterior_ports E _ a rfl ha]
  omega

/-- The forward outer dart at an exterior-word vertex is the twin of
the next exterior-owned dart (which travels backwards along the word).
Its local rotation successor is the backward dart at this vertex. -/
theorem boundary_rotation_link (R' : Plane → Prop)
    (hh : ∀ i, ∃ b : FaceCell (s' i), R' (E.start ⟨i,b⟩))
    (a b : Retained E R')
    (h : CellKernelFaces.next E R' hh b = a) :
    kernelRho E R' (kernelTwin E R' hh b) = a := h

end Exterior
end
end PolygonDissection.CellKernelOrders
end

section
-- Source: PolygonDissection/TargetAcuteCone.lean
-- import hoisted: import PolygonDissection.TargetCornerGeometry

/-! Metric part of the square diagonal obstruction. Uses the actual
triangle's barycentric data and rigid squared-distance preservation.
The endpoint case also needs the unique-owner short rays.
Draft pending target build and audit. -/
namespace PolygonDissection.TargetAcuteCone
open Set
open ProblemStatement TargetCornerOwnership TargetCornerGeometry
noncomputable section

def dot (p q : Plane) : ℝ := p.1*q.1+p.2*q.2

def diff (p q : Plane) : Plane := (p.1-q.1,p.2-q.2)

def combo (u v : Plane) (r s : ℝ) : Plane :=
  (r*u.1+s*v.1,r*u.2+s*v.2)

theorem dot_polarization (p q z : Plane) :
    2*dot (diff p z) (diff q z) =
      sqDist p z+sqDist q z-sqDist p q := by
  dsimp [dot,diff,sqDist]
  ring

theorem rigid_dot (f : RigidMotion) (p q z : Plane) :
    dot (diff (f.toEquiv p) (f.toEquiv z)) (diff (f.toEquiv q) (f.toEquiv z)) =
      dot (diff p z) (diff q z) := by
  have h := dot_polarization (f.toEquiv p) (f.toEquiv q) (f.toEquiv z)
  rw [f.preserves,f.preserves,f.preserves] at h
  linarith [dot_polarization p q z]

theorem corner_cone (a : ℝ) (i : Fin 3) {p : Plane}
    (hp : p ∈ triangle a) :
    ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r+s ≤ 1 ∧
      diff p (corner a i) =
        combo (diff (corner a (i+1)) (corner a i))
          (diff (corner a (i+2)) (corner a i)) r s := by
  obtain ⟨r,s,t,hr,hs,ht,hall,hx,hy⟩ := triangle_bary a hp
  fin_cases i
  · refine ⟨s,t,hs,ht,by linarith,?_⟩
    apply Prod.ext
    · change p.1-0 = s*(a-0)+t*(a/2-0)
      rw [hx]
      ring
    · change p.2-0 = s*(0-0)+t*(Real.sqrt 3*a/2-0)
      rw [hy]
      simp [height]
  · refine ⟨t,r,ht,hr,by linarith,?_⟩
    apply Prod.ext
    · change p.1-a = t*(a/2-a)+r*(0-a)
      rw [hx]
      nlinarith [congrArg (fun x : ℝ => x*a) hall]
    · change p.2-0 = t*(Real.sqrt 3*a/2-0)+r*(0-0)
      rw [hy]
      simp [height]
  · refine ⟨r,s,hr,hs,by linarith,?_⟩
    apply Prod.ext
    · change p.1-a/2 = r*(0-a/2)+s*(a-a/2)
      rw [hx]
      nlinarith [congrArg (fun x : ℝ => x*a) hall]
    · change p.2-Real.sqrt 3*a/2 =
        r*(0-Real.sqrt 3*a/2)+s*(0-Real.sqrt 3*a/2)
      rw [hy]
      unfold height
      nlinarith [congrArg (fun x : ℝ => x*(Real.sqrt 3*a/2)) hall]

theorem corner_directions (a : ℝ) (i : Fin 3) :
    let e := diff (corner a (i+1)) (corner a i)
    let f := diff (corner a (i+2)) (corner a i)
    dot e e = a^2 ∧ dot f f = a^2 ∧ 2*dot e f = a^2 := by
  have h₁ : i+1 ≠ i := by fin_cases i <;> decide
  have h₂ : i+2 ≠ i := by fin_cases i <;> decide
  have h₃ : i+1 ≠ i+2 := by fin_cases i <;> decide
  have hd₁ := corner_dist a (i+1) i h₁
  have hd₂ := corner_dist a (i+2) i h₂
  have hd₃ := corner_dist a (i+1) (i+2) h₃
  dsimp
  refine ⟨?_,?_,?_⟩
  · simpa only [dot,diff,sqDist,pow_two] using hd₁
  · simpa only [dot,diff,sqDist,pow_two] using hd₂
  · rw [dot_polarization,hd₁,hd₂,hd₃]
    ring

/-- Two nonzero vectors in the actual corner cone have positive dot
product. This replaces a numeric angle computation by exact algebra. -/
theorem cone_positive (e f : Plane) (k r s u v : ℝ)
    (hk : 0 < k)
    (he : dot e e=k) (hf : dot f f=k) (hef : 2*dot e f=k)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h₁ : combo e f r s ≠ (0,0)) (h₂ : combo e f u v ≠ (0,0)) :
    0 < dot (combo e f r s) (combo e f u v) := by
  have hrs : 0 < r+s := by
    by_contra! hn
    have hr0 : r=0 := by linarith
    have hs0 : s=0 := by linarith
    exact h₁ (by simp [combo,hr0,hs0])
  have huv : 0 < u+v := by
    by_contra! hn
    have hu0 : u=0 := by linarith
    have hv0 : v=0 := by linarith
    exact h₂ (by simp [combo,hu0,hv0])
  have heq : 2*dot (combo e f r s) (combo e f u v) =
      2*(r*u)*dot e e+2*(s*v)*dot f f+(r*v+s*u)*(2*dot e f) := by
    dsimp [dot,combo]
    ring
  rw [he,hf,hef] at heq
  have hsum : 2*(r*u)*k+2*(s*v)*k+(r*v+s*u)*k =
      k*((r+s)*(u+v))+k*(r*u)+k*(s*v) := by ring
  rw [hsum] at heq
  have hpos := mul_pos hk (mul_pos hrs huv)
  have hn₁ := mul_nonneg hk.le (mul_nonneg hr hu)
  have hn₂ := mul_nonneg hk.le (mul_nonneg hs hv)
  linarith

theorem diff_ne_zero {p q : Plane} (h : p≠q) : diff p q ≠ (0,0) := by
  intro he
  apply h
  apply Prod.ext
  · have hh := congrArg Prod.fst he
    dsimp [diff] at hh
    linarith
  · have hh := congrArg Prod.snd he
    dsimp [diff] at hh
    linarith

theorem triangle_corner_acute (a : ℝ) (ha : 0 < a) (i : Fin 3)
    (p q : Plane) (hp : p ∈ triangle a) (hq : q ∈ triangle a)
    (hpne : p≠corner a i) (hqne : q≠corner a i) :
    0 < dot (diff p (corner a i)) (diff q (corner a i)) := by
  obtain ⟨r,s,hr,hs,_,hpr⟩ := corner_cone a i hp
  obtain ⟨u,v,hu,hv,_,hqr⟩ := corner_cone a i hq
  have hd := corner_directions a i
  dsimp at hd
  have h₁ := diff_ne_zero hpne
  have h₂ := diff_ne_zero hqne
  rw [hpr] at h₁
  rw [hqr] at h₂
  rw [hpr,hqr]
  exact cone_positive _ _ (a^2) r s u v (by positivity) hd.1 hd.2.1 hd.2.2
    hr hs hu hv h₁ h₂

/-- The two opposite square vertices subtend a nonacute angle at every
point of the square. -/
theorem diagonal_dot_nonpos (z : Plane) (hz : z ∈ square 1) :
    dot (diff (0,0) z) (diff (1,1) z) ≤ 0 := by
  change 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 at hz
  dsimp [dot,diff]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hz.1 (sub_nonpos.mpr hz.2.1),
    mul_nonpos_of_nonneg_of_nonpos hz.2.2.1 (sub_nonpos.mpr hz.2.2.2)]

/-- If the rigid image of a piece containing a triangle corner also
contains both square diagonal endpoints, that corner's image is one
of the endpoints. The exceptional endpoint case is a separate lemma. -/
theorem diagonal_forces_corner_endpoint (a : ℝ) (ha : 0<a)
    (P : Set Plane) (hP : P ⊆ triangle a) (i : Fin 3)
    (hc : corner a i ∈ P) (f : RigidMotion)
    (hfit : f.toEquiv '' P ⊆ square 1)
    (hp : (0,0) ∈ f.toEquiv '' P) (hq : (1,1) ∈ f.toEquiv '' P) :
    f.toEquiv (corner a i) = (0,0) ∨ f.toEquiv (corner a i) = (1,1) := by
  by_contra hn
  obtain ⟨p,hpP,hp⟩ := hp
  obtain ⟨q,hqP,hq⟩ := hq
  have hpne : p≠corner a i := fun h => hn (Or.inl (h ▸ hp))
  have hqne : q≠corner a i := fun h => hn (Or.inr (h ▸ hq))
  have hpos := triangle_corner_acute a ha i p q (hP hpP) (hP hqP) hpne hqne
  have h := rigid_dot f p q (corner a i)
  rw [hp,hq] at h
  have hneg := diagonal_dot_nonpos _ (hfit ⟨_,hc,rfl⟩)
  linarith

end
end PolygonDissection.TargetAcuteCone
end

section
-- Source: PolygonDissection/TargetSimpleTriangle.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.TargetCornerGeometry
-- import hoisted: import Mathlib.Analysis.Convex.Combination
-- import hoisted: import Mathlib.Analysis.Convex.Topology

/-! The three barycentric coordinates describe the actual boundary of
the standard triangle and its three embedded edges. -/
namespace PolygonDissection.TargetSimpleTriangle

open Set ProblemStatement TargetCornerGeometry TargetCornerOwnership
open scoped BigOperators
noncomputable section

private theorem fin_zero (h : 0 < 3) : (⟨0,h⟩ : Fin 3) = 0 := rfl
private theorem fin_one (h : 1 < 3) : (⟨1,h⟩ : Fin 3) = 1 := rfl
private theorem fin_two (h : 2 < 3) : (⟨2,h⟩ : Fin 3) = 2 := rfl

def coord (a : ℝ) (p : Plane) : Fin 3 → ℝ :=
  let t := p.2 / height a
  let s := (p.1 - t * (a/2)) / a
  ![1-s-t,s,t]

theorem sum_coord (a : ℝ) (p : Plane) : ∑ i, coord a p i = 1 := by
  simp [Fin.sum_univ_three, coord] <;> ring

theorem reconstruct (a : ℝ) (ha : 0 < a) (p : Plane) :
    (∑ i, coord a p i • corner a i) = p := by
  have hh := height_pos ha
  apply Prod.ext
  · rw [Fin.sum_univ_three]
    simp [coord, corner, height, Prod.smul_mk]
    field_simp [ha.ne', (Real.sqrt_pos.2 (by norm_num : 0 < (3 : ℝ))).ne']
    <;> ring
  · rw [Fin.sum_univ_three]
    simp [coord, corner, height, Prod.smul_mk]
    field_simp [ha.ne', (Real.sqrt_pos.2 (by norm_num : 0 < (3 : ℝ))).ne']
    <;> ring

theorem coord_injective (a : ℝ) (ha : 0 < a) : Function.Injective (coord a) := by
  intro p q h
  calc
    p = ∑ i, coord a p i • corner a i := (reconstruct a ha p).symm
    _ = ∑ i, coord a q i • corner a i := by rw [h]
    _ = q := reconstruct a ha q

theorem mem_iff_coord (a : ℝ) (ha : 0 < a) (p : Plane) :
    p ∈ triangle a ↔ ∀ i, 0 ≤ coord a p i := by
  constructor
  · intro h i
    obtain ⟨r,s,t,hr,hs,ht,hsum,hp1,hp2⟩ := triangle_bary a h
    have ht' : p.2 / height a = t := (div_eq_iff (height_pos ha).ne').mpr hp2
    have hs' : (p.1 - t * (a/2)) / a = s := by
      apply (div_eq_iff ha.ne').mpr
      rw [hp1]
      ring
    fin_cases i <;> simp [coord, ht', hs'] <;> linarith
  · intro h
    rw [← reconstruct a ha p]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => h i) (sum_coord a p)
      (fun i _ => corner_mem a i)

theorem coord_corner (a : ℝ) (ha : 0 < a) (i j : Fin 3) :
    coord a (corner a i) j = if i = j then 1 else 0 := by
  have hs := (Real.sqrt_pos.2 (by norm_num : 0 < (3 : ℝ))).ne'
  fin_cases i <;> fin_cases j <;> norm_num [coord, corner, height, ha.ne', hs] <;>
    (try field_simp [ha.ne', hs]) <;> (try ring) <;> simp [ha.ne', hs]

theorem coord_segment (a : ℝ) (p q : Plane) (t : ℝ) (i : Fin 3) :
    coord a ((1-t) • p + t • q) i = (1-t) * coord a p i + t * coord a q i := by
  fin_cases i <;> simp [coord, div_eq_mul_inv] <;> ring

theorem continuous_coord (a : ℝ) (i : Fin 3) : Continuous (fun p => coord a p i) := by
  fin_cases i <;> simp [coord] <;> fun_prop

private theorem not_interior_of_steps (s : Set Plane) (p q : Plane)
    (h : ∀ t : ℝ, 0 < t → p + t • q ∉ s) : p ∉ interior s := by
  intro hp
  obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let t := e / (‖q‖ + 1)
  have ht : 0 < t := div_pos he (by positivity)
  have hmul : t * (‖q‖ + 1) = e := div_mul_cancel₀ _ (by positivity)
  apply h t ht
  apply hball
  change dist (p + t • q) p < e
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
  linarith

theorem zero_coord_not_interior (a : ℝ) (ha : 0 < a) (p : Plane)
    (i : Fin 3) (hi : coord a p i = 0) : p ∉ interior (triangle a) := by
  fin_cases i
  · apply not_interior_of_steps _ p (1,0)
    intro t ht h
    change coord a p 0 = 0 at hi
    have H := (mem_iff_coord a ha _).mp h 0
    have he : coord a (p + t • ((1 : ℝ), (0 : ℝ))) 0 = coord a p 0 - t/a := by
      simp [coord, div_eq_mul_inv]
      ring
    rw [he,hi] at H
    linarith [div_pos ht ha]
  · apply not_interior_of_steps _ p (-1,0)
    intro t ht h
    change coord a p 1 = 0 at hi
    have H := (mem_iff_coord a ha _).mp h 1
    have he : coord a (p + t • ((-1 : ℝ), (0 : ℝ))) 1 = coord a p 1 - t/a := by
      simp [coord, div_eq_mul_inv]
      ring
    rw [he,hi] at H
    linarith [div_pos ht ha]
  · apply not_interior_of_steps _ p (0,-1)
    intro t ht h
    change coord a p 2 = 0 at hi
    have H := (mem_iff_coord a ha _).mp h 2
    have he : coord a (p + t • ((0 : ℝ), (-1 : ℝ))) 2 = coord a p 2 - t/height a := by
      simp [coord, div_eq_mul_inv]
      ring
    rw [he,hi] at H
    linarith [div_pos ht (height_pos ha)]

theorem all_pos_interior (a : ℝ) (ha : 0 < a) (p : Plane)
    (h : ∀ i, 0 < coord a p i) : p ∈ interior (triangle a) := by
  let U : Set Plane := {x | 0 < coord a x 0 ∧ 0 < coord a x 1 ∧ 0 < coord a x 2}
  have ho : IsOpen U :=
    (isOpen_lt continuous_const (continuous_coord a 0)).inter
      ((isOpen_lt continuous_const (continuous_coord a 1)).inter
        (isOpen_lt continuous_const (continuous_coord a 2)))
  have hs : U ⊆ triangle a := by
    intro x hx
    apply (mem_iff_coord a ha x).mpr
    intro i
    fin_cases i
    · exact hx.1.le
    · exact hx.2.1.le
    · exact hx.2.2.le
  exact interior_maximal hs ho ⟨h 0,h 1,h 2⟩

private theorem compact_triangle (a : ℝ) : IsCompact (triangle a) := by
  unfold triangle
  exact ((finite_singleton _).insert _ |>.insert _).isCompact_convexHull ℝ

theorem frontier_iff_coord (a : ℝ) (ha : 0 < a) (p : Plane) :
    p ∈ frontier (triangle a) ↔ p ∈ triangle a ∧ ∃ i, coord a p i = 0 := by
  rw [(compact_triangle a).isClosed.frontier_eq]
  constructor
  · rintro ⟨hp, hn⟩
    refine ⟨hp,?_⟩
    by_contra h
    push_neg at h
    exact hn (all_pos_interior a ha p (fun i =>
      lt_of_le_of_ne ((mem_iff_coord a ha p).mp hp i) (h i).symm))
  · rintro ⟨hp,i,hi⟩
    exact ⟨hp,zero_coord_not_interior a ha p i hi⟩

theorem edge_iff_coord (a : ℝ) (ha : 0 < a) (i : Fin 3) (p : Plane) :
    p ∈ edge (corner a) i ↔ p ∈ triangle a ∧ coord a p (next (next i)) = 0 := by
  constructor
  · intro hp
    refine ⟨(convex_convexHull ℝ _).segment_subset (corner_mem a i)
      (corner_mem a (next i)) hp,?_⟩
    unfold edge at hp
    rw [segment_eq_image] at hp
    obtain ⟨t,_,rfl⟩ := hp
    rw [coord_segment, coord_corner a ha, coord_corner a ha]
    fin_cases i <;> norm_num [next]
  · rintro ⟨hp,hzero⟩
    have hnp := (mem_iff_coord a ha p).mp hp
    have hsum := sum_coord a p
    let t := coord a p (next i)
    have ht : t ≤ 1 := by
      have h := hnp i
      rw [Fin.sum_univ_three] at hsum
      dsimp only [t]
      fin_cases i <;> simp [next] at hzero h ⊢ <;> linarith
    unfold edge
    rw [segment_eq_image]
    refine ⟨t,⟨hnp _,ht⟩,?_⟩
    apply coord_injective a ha
    funext j
    rw [coord_segment, coord_corner a ha, coord_corner a ha]
    rw [Fin.sum_univ_three] at hsum
    dsimp only [t]
    fin_cases i <;> fin_cases j <;> norm_num [next, Fin.ext_iff, fin_zero, fin_one, fin_two] at hzero ⊢ <;> linarith

theorem simple_triangle (a : ℝ) (ha : 0 < a) : SimplePolygon (triangle a) := by
  classical
  refine ⟨compact_triangle a,?_,3,by decide,corner a,?_,?_,?_⟩
  · let p : Plane := (a/2,height a/3)
    refine ⟨p,all_pos_interior a ha p ?_⟩
    have h : height a ≠ 0 := (height_pos ha).ne'
    have ht : (height a / 3) / height a = (1/3 : ℝ) := by field_simp [h] <;> ring
    have hs : (a/2 - (1/3 : ℝ) * (a/2)) / a = 1/3 := by field_simp [ha.ne'] <;> ring
    intro i
    fin_cases i <;> norm_num [coord, p, ht, hs]
  · intro i j h
    by_cases hij : i = j
    · exact hij
    exfalso
    have hji : j ≠ i := Ne.symm hij
    have he : coord a (corner a i) i = coord a (corner a j) i := congrArg (fun p => coord a p i) h
    simp [coord_corner a ha, hji] at he
  · ext p
    rw [frontier_iff_coord a ha, mem_iUnion]
    simp_rw [edge_iff_coord a ha]
    constructor
    · rintro ⟨hp,i,hi⟩
      fin_cases i
      · exact ⟨1,hp,hi⟩
      · exact ⟨2,hp,hi⟩
      · exact ⟨0,hp,hi⟩
    · rintro ⟨i,hp,hi⟩
      exact ⟨hp,_,hi⟩
  · intro i j hne p hp
    obtain ⟨ht,hi⟩ := (edge_iff_coord a ha i p).mp hp.1
    have hj := ((edge_iff_coord a ha j p).mp hp.2).2
    have hsum := sum_coord a p
    rw [Fin.sum_univ_three] at hsum
    have hvertex (k : Fin 3) (hk : coord a p k = 1) : p = corner a k := by
      have hn := (mem_iff_coord a ha p).mp ht
      apply coord_injective a ha
      funext r
      rw [coord_corner a ha]
      have h0 := hn 0
      have h1 := hn 1
      have h2 := hn 2
      fin_cases k <;> fin_cases r <;>
        norm_num [Fin.ext_iff, fin_zero, fin_one, fin_two] at hk ⊢ <;> linarith
    fin_cases i <;> fin_cases j <;>
      (try norm_num [next, fin_zero, fin_one, fin_two] at hne) <;>
      (try norm_num [next, fin_zero, fin_one, fin_two] at hi) <;>
      (try norm_num [next, fin_zero, fin_one, fin_two] at hj) <;>
      norm_num [next, fin_zero, fin_one, fin_two]
    · exact ⟨Or.inr (hvertex 1 (by linarith)), Or.inl (hvertex 1 (by linarith))⟩
    · exact ⟨Or.inl (hvertex 0 (by linarith)), Or.inr (hvertex 0 (by linarith))⟩
    · exact ⟨Or.inl (hvertex 1 (by linarith)), Or.inr (hvertex 1 (by linarith))⟩
    · exact ⟨Or.inr (hvertex 2 (by linarith)), Or.inl (hvertex 2 (by linarith))⟩
    · exact ⟨Or.inr (hvertex 0 (by linarith)), Or.inl (hvertex 0 (by linarith))⟩
    · exact ⟨Or.inl (hvertex 2 (by linarith)), Or.inr (hvertex 2 (by linarith))⟩

end
end PolygonDissection.TargetSimpleTriangle

#print axioms PolygonDissection.TargetSimpleTriangle.simple_triangle
end

section
-- Source: PolygonDissection/CellKernelCornerBridge.lean
-- import hoisted: import PolygonDissection.TargetCornerGeometry
-- import hoisted: import PolygonDissection.CellKernelOrders

/-! Connect actual target corner data to the same subdivision witness.
No minimal polygon representation or independent corner assignment.
Draft pending target build and audit. -/
namespace PolygonDissection.CellKernelCornerBridge
open Set
open ProblemStatement CellOwnerWitness CellFaceOrder DirectedCells CellIncidence
open CellKernelCount CellKernelMarking CellKernelIntervals
open GeometricSubdivision LocalPolygonGeometry
noncomputable section

variable {A : Type*} [Fintype A]
  {n : Option A → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ}
variable (X : Set Plane) (P : A → Set Plane)
  (D : Data n v s (CommonEdgeOwners.withExterior X P))
  (V : Finset Plane)
  (hb : ∀ i, frontier (CommonEdgeOwners.withExterior X P i) =
    ⋃ k, ProblemStatement.edge (v i) k)
  (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
    edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
  (hvmem : ∀ i k, v i k ∈ V)

include hb hex hvmem in
theorem extreme_on_exterior (hX : SimplePolygon X)
    (p : Plane) (hp : p ∈ frontier X) (he : StrictExtreme X p) :
    p ∈ V ∧ onExterior D p := by
  have hc := hX.1.isClosed
  have hf := (CommonEdgeOwners.exterior_data X hc
    (SimplePolygonLocal.simple_polygon_regular_closed X hX)).2.2
  have hb' : frontier X = ⋃ k, ProblemStatement.edge (v none) k := by
    rw [← hf]
    exact hb none
  obtain ⟨k,hk⟩ := extreme_is_raw_vertex X (v none) hc hb' p hp he
  have hmem : p ∈ V := hk ▸ hvmem none k
  refine ⟨hmem,(exterior_iff_frontier D V hb hex hvmem p hmem).mpr ?_⟩
  change p ∈ frontier ((interior X)ᶜ)
  rwa [hf]

include hb hex hvmem in
/-- Every actual piece containing a target boundary point has a unique
outgoing raw dart there. This identifies actual corner ownership with
face membership, and remains true after retention. -/
theorem corner_owner_iff (hX : IsClosed X)
    (hclosed : ∀ i, IsClosed (P i)) (hcover : (⋃ i, P i) = X)
    (p : Plane) (hp : p ∈ frontier X) (hpV : p ∈ V) (i : A) :
    p ∈ P i ↔ ∃ d : Occurrence n s, D.start d=p ∧ d.1=some i := by
  have hsub : P i ⊆ X := by
    intro x hx
    rw [← hcover]
    exact mem_iUnion.mpr ⟨i,hx⟩
  constructor
  · intro h
    have hfront : p ∈ frontier (P i) := by
      change p ∈ closure (P i) ∧ p ∉ interior (P i)
      exact ⟨subset_closure h,fun hi => hp.2 (interior_mono hsub hi)⟩
    obtain ⟨d,ho,hd⟩ := incident_owner D V hb hex hvmem (some i) p hpV hfront
    exact ⟨d,hd,ho⟩
  · rintro ⟨d,hd,ho⟩
    have hf := cell_boundary V hb hex d (endpoint_membership D V hex d).1.1
    rw [hd,ho] at hf
    change p ∈ frontier (P i) at hf
    rw [(hclosed i).frontier_eq] at hf
    exact hf.1

/-- On a neighborhood of a uniquely owned target point the piece
equals the whole target. One lemma supplies both the short-side rays
for the acute cone and the local angle condition. -/
theorem unique_owner_germ (hclosed : ∀ i, IsClosed (P i))
    (hcover : (⋃ i, P i) = X) (p : Plane) (i : A)
    (hown : ∀ j, p ∈ P j ↔ j=i) :
    ∃ U : Set Plane, IsOpen U ∧ p ∈ U ∧
      ∀ x ∈ U, x ∈ P i ↔ x ∈ X := by
  classical
  obtain ⟨U,hU,hp,h⟩ := finite_closed_localization (Finset.univ : Finset A)
    P (fun j _ => hclosed j) p
  refine ⟨U,hU,hp,fun x hx => ?_⟩
  rw [← hcover]
  constructor
  · intro hi
    exact mem_iUnion.mpr ⟨i,hi⟩
  · intro hi
    have hj : x ∈ ⋃ j ∈ (Finset.univ : Finset A), P j := by simpa using hi
    obtain ⟨j,_,hj,hxj⟩ := (h x hx).mp hj
    have hj' := (hown j).mp hj
    rwa [hj'] at hxj

end
end PolygonDissection.CellKernelCornerBridge
end

section
-- Source: PolygonDissection/InteriorScope.lean
-- import hoisted: import PolygonDissection.ProblemNormalizationClosure
-- import hoisted: import PolygonDissection.TargetSimpleTriangle
-- import hoisted: import PolygonDissection.TargetSimpleSquare
-- import hoisted: import PolygonDissection.SimplePolygonLocal

/-! Scope lemmas for the unchanged dissection predicates. -/
namespace PolygonDissection.InteriorScope
open Set ProblemStatement ProblemNormalization TargetCornerOwnership TargetSimpleTriangle
noncomputable section

def core (P : Set Plane) := closure (interior P)

lemma core_subset {P : Set Plane} (hc : IsClosed P) : core P ⊆ P :=
  closure_minimal interior_subset hc

lemma core_interior {P : Set Plane} (hc : IsClosed P) : interior (core P) = interior P :=
  (interior_mono (core_subset hc)).antisymm (interior_maximal subset_closure isOpen_interior)

lemma core_cover {ι : Type*} [Finite ι] (P : ι → Set Plane) (hc : ∀ i, IsClosed (P i))
    {T : Set Plane} (hT : core T = T) (cover : (⋃ i, P i) = T) :
    (⋃ i, core (P i)) = T := by
  have hd : Dense (⋂ i, (frontier (P i))ᶜ) := by
    apply dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl)
    intro i x
    rw [closure_compl, interior_frontier (hc i)]
    simp
  have hs : interior T ∩ (⋂ i, (frontier (P i))ᶜ) ⊆ ⋃ i, interior (P i) := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cover ▸ interior_subset hx.1)
    exact mem_iUnion.mpr ⟨i, self_diff_frontier (P i) ▸ ⟨hi, mem_iInter.mp hx.2 i⟩⟩
  apply Subset.antisymm
  · rw [← cover]
    exact iUnion_mono fun i => core_subset (hc i)
  · rw [← hT]
    change closure (interior T) ⊆ ⋃ i, closure (interior (P i))
    rw [← closure_iUnion_of_finite]
    exact closure_minimal ((hd.open_subset_closure_inter isOpen_interior).trans
      (closure_mono hs)) isClosed_closure

def motionHomeo (f : RigidMotion) : Plane ≃ₜ Plane :=
  scaleHomeomorph f.toEquiv 1 one_ne_zero (fun x y => by simpa using f.preserves x y)

lemma image_core (f : RigidMotion) (P : Set Plane) :
    f.toEquiv '' core P = core (f.toEquiv '' P) := by
  let F := motionHomeo f
  change F '' closure (interior P) = closure (interior (F '' P))
  rw [F.image_closure, F.image_interior]

lemma regular_shared_iff {kind : Set Plane → Prop} (reg : ∀ P, kind P → core P = P)
    (T S : Set Plane) (n : ℕ) :
    SharedBoundaryDissection kind T S n ↔ CommonDissection kind T S n := by
  constructor
  · rintro ⟨P,f,h,ht,hs,dt,ds⟩
    exact ⟨P,f,h,ht,hs,fun i j hij => (dt hij).mono_left interior_subset,
      fun i j hij => (ds hij).mono_left interior_subset⟩
  · rintro ⟨P,f,h,ht,hs,dt,ds⟩
    refine ⟨P,f,h,ht,hs,?_,?_⟩
    · intro i j hij
      rw [← reg _ (h i)]
      exact (dt hij).closure_left isOpen_interior
    · intro i j hij
      have hr : core ((f i).toEquiv '' P i) = (f i).toEquiv '' P i := by
        rw [← image_core, reg _ (h i)]
      rw [← hr]
      exact (ds hij).closure_left isOpen_interior

/-- The open exterior of the triangle is the connected union of three
overlapping open barycentric half-planes. -/
theorem triangle_exterior (a : ℝ) (ha : 0 < a) : IsConnected (triangle a)ᶜ := by
  let U (i : Fin 3) := {p : Plane | coord a p i < 0}
  have eq : (triangle a)ᶜ = ⋃ i, U i := by
    ext p
    simp [mem_iff_coord a ha, U]
  have cv (i : Fin 3) : Convex ℝ (U i) := by
    intro p hp q hq s t hs ht hst
    change coord a (s • p + t • q) i < 0
    rw [show s = 1-t by linarith, coord_segment]
    change coord a p i < 0 at hp
    change coord a q i < 0 at hq
    by_cases hz : t = 0
    · simpa [hz] using hp
    · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (by linarith) hp.le)
        (mul_neg_of_pos_of_neg (lt_of_le_of_ne ht (Ne.symm hz)) hq)
  have coords (s t : ℝ) :
      coord a (s*a+t*(a/2),t*TargetCornerGeometry.height a) = ![1-s-t,s,t] := by
    simp [coord, ha.ne', (TargetCornerGeometry.height_pos ha).ne']
  have meet (i j : Fin 3) : ((U i) ∩ (U j)).Nonempty := by
    have test (s t : ℝ) (hi : (![1-s-t,s,t] : Fin 3 → ℝ) i < 0)
        (hj : (![1-s-t,s,t] : Fin 3 → ℝ) j < 0) : ((U i) ∩ (U j)).Nonempty :=
      ⟨_, by change coord a _ i < 0; rwa [coords], by change coord a _ j < 0; rwa [coords]⟩
    fin_cases i <;> fin_cases j
    all_goals first
      | solve | apply test (-1) (-1) <;> norm_num
      | solve | apply test 3 (-1) <;> norm_num
      | solve | apply test (-1) 3 <;> norm_num
  rw [eq]
  exact ⟨(meet 0 0).imp (fun x hx => mem_iUnion.mpr ⟨0,hx.1⟩),
    IsPreconnected.iUnion_of_reflTransGen (fun i => (cv i).isPreconnected)
      (fun i j => .single (meet i j))⟩

/-- Each other connected interior reaches the exterior through its own
anchor. Taking the complement of the closed core keeps the passage open. -/
theorem anchored_complement {ι : Type*} {P : ι → Set Plane} {T : Set Plane}
    (reg : ∀ j, core (P j) = P j) (conn : ∀ j, IsPreconnected (interior (P j)))
    (cover : (⋃ j, P j) = T)
    (dis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (extc : IsConnected Tᶜ) (i : ι)
    (anchor : ∀ j, j ≠ i → ∃ x ∈ P j, x ∉ P i ∧ x ∉ interior T) :
    IsConnected (P i)ᶜ := by
  let E := (interior T)ᶜ ∩ (P i)ᶜ
  have subT : P i ⊆ T := cover ▸ subset_iUnion P i
  have sub : Tᶜ ⊆ E := fun x hx => ⟨fun h => hx (interior_subset h), fun h => hx (subT h)⟩
  have ec : IsConnected E := extc.subset_closure sub (by rw [closure_compl]; exact inter_subset_left)
  let part (j : ι) := E ∪ (P j \ P i)
  have pc (j : ι) : IsPreconnected (part j) := by
    by_cases h : j = i
    · simpa [part,h] using ec.isPreconnected
    have dj : Disjoint (interior (P j)) (P i) := by
      rw [← reg i]
      exact (dis h).closure_right isOpen_interior
    have jc := (conn j).subset_closure (t := P j \ P i)
      (fun x hx => ⟨interior_subset hx, dj.subset_compl_right hx⟩)
      (by change P j \ P i ⊆ core (P j); rw [reg]; exact diff_subset)
    obtain ⟨x,hx,hxi,hxt⟩ := anchor j h
    exact ec.isPreconnected.union x ⟨hxt,hxi⟩ ⟨hx,hxi⟩ jc
  have allparts : (⋃ j, part j) = (P i)ᶜ := by
    ext x
    constructor
    · rintro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact hj.elim (fun he => he.2) (fun he => he.2)
    · intro hx
      by_cases hT : x ∈ T
      · obtain ⟨j,hj⟩ := mem_iUnion.mp (cover ▸ hT)
        exact mem_iUnion.mpr ⟨j, Or.inr ⟨hj,hx⟩⟩
      · exact mem_iUnion.mpr ⟨i, Or.inl (sub hT)⟩
  obtain ⟨x,hx⟩ := ec.nonempty
  exact ⟨⟨x,hx.2⟩, allparts ▸ isPreconnected_iUnion
    ⟨x, mem_iInter.mpr (fun j => (show x ∈ part j from Or.inl hx))⟩ pc⟩

/-- A proper subset of a common boundary of two connected complementary
domains cannot separate them. No polygon or embedded graph is needed. -/
theorem minimal_separator {X : Type*} [TopologicalSpace X] {A C : Set X}
    (closed : IsClosed A) (regular : closure (interior A) = A)
    (inside : IsPreconnected (interior A)) (outside : IsPreconnected Aᶜ)
    (sub : C ⊆ frontier A) (separates : ¬ IsPreconnected Cᶜ) : C = frontier A := by
  apply sub.antisymm
  intro p hp
  by_contra miss
  have pin : p ∈ closure (interior A) := by rw [regular]; exact closed.closure_eq ▸ hp.1
  have pout : p ∈ closure Aᶜ := by rw [closure_compl]; exact hp.2
  have ins {U : Set X} (h : IsPreconnected U) (hx : p ∈ closure U) :
      IsPreconnected (insert p U) :=
    h.subset_closure (subset_insert _ _) (insert_subset hx subset_closure)
  let W := insert p (interior A) ∪ insert p Aᶜ
  have wc : IsPreconnected W := (ins inside pin).union p (by simp) (by simp) (ins outside pout)
  apply separates
  apply wc.subset_closure
  · intro z hz hc
    rcases hz with (he | hi) | (he | ho)
    · exact miss (he ▸ hc)
    · exact (sub hc).2 hi
    · exact miss (he ▸ hc)
    · exact ho (closed.closure_eq ▸ (sub hc).1)
  · intro z _
    by_cases hz : z ∈ A
    · exact closure_mono (show interior A ⊆ W from
        (subset_insert _ _).trans subset_union_left) (by rwa [regular])
    · exact subset_closure (show z ∈ W from Or.inr (Or.inr hz))

/-- From the normalized original witness, preserving the indices and
motions, recover both exact covers and both connected sides of every core. -/
theorem normalized_cores {n : ℕ} (hn : n ≤ 3) {P : Fin n → Set Plane} {f : Fin n → RigidMotion}
    (hp : ∀ i, InteriorConnectedPolygon (P i))
    (ht : (⋃ i, P i) = triangle unitAreaSide) (hs : (⋃ i, (f i).toEquiv '' P i) = square 1)
    (dt : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (ds : Pairwise (fun i j => Disjoint (interior ((f i).toEquiv '' P i))
      (interior ((f j).toEquiv '' P j)))) :
    (⋃ i, core (P i)) = triangle unitAreaSide ∧
    (⋃ i, (f i).toEquiv '' core (P i)) = square 1 ∧
    Pairwise (fun i j => Disjoint (core (P i)) (interior (core (P j)))) ∧
    Pairwise (fun i j => Disjoint ((f i).toEquiv '' core (P i))
      (interior ((f j).toEquiv '' core (P j)))) ∧
    ∀ i, IsConnected (interior (core (P i))) ∧ IsConnected (core (P i))ᶜ ∧
      IsCompact (core (P i)) ∧ core (core (P i)) = core (P i) ∧
      frontier (core (P i)) ⊆ frontier (P i) := by
  have pos : 0 < unitAreaSide := by unfold unitAreaSide; positivity
  have cl (i) := (hp i).1.1.isClosed
  have imcl (i) : IsClosed ((f i).toEquiv '' P i) := (motionHomeo (f i)).isClosedMap _ (cl i)
  have rt := core_cover P cl (SimplePolygonLocal.simple_polygon_regular_closed _
    (simple_triangle _ pos)) ht
  have rs := core_cover _ imcl (SimplePolygonLocal.simple_polygon_regular_closed _
    TargetSimpleSquare.simple_unit_square) hs
  simp_rw [← image_core] at rs
  obtain ⟨_,e,he⟩ := corner_owners hn (fun i => core (P i)) f rt rs
  have reg (i) : core (core (P i)) = core (P i) :=
    congrArg closure (core_interior (cl i))
  refine ⟨rt,rs,?_,?_,?_⟩
  · intro i j hij
    rw [core_interior (cl j)]
    exact (dt hij).closure_left isOpen_interior
  · intro i j hij
    rw [image_core, image_core, core_interior (imcl j)]
    exact (ds hij).closure_left isOpen_interior
  · intro i
    have con (j) : IsConnected (interior (core (P j))) := core_interior (cl j) ▸ (hp j).2
    refine ⟨con i, anchored_complement reg (fun j => (con j).isPreconnected) rt ?_
      (triangle_exterior _ pos) i ?_, (hp i).1.1.of_isClosed_subset isClosed_closure
      (core_subset (cl i)), reg i, ?_⟩
    · simpa only [core_interior, cl] using dt
    · intro j hj
      let k := e.symm j
      have ej : e k = j := e.apply_symm_apply j
      exact ⟨_, (he k j).mpr ej, fun h => hj (ej.symm.trans ((he k i).mp h)),
        (TargetCornerGeometry.triangle_corner_frontier pos k).2⟩
    · intro x hx
      exact ⟨(closure_mono (core_subset (cl i))) hx.1, fun h =>
        hx.2 ((core_interior (cl i)).symm ▸ h)⟩

end
end PolygonDissection.InteriorScope

#print axioms PolygonDissection.InteriorScope.normalized_cores
#print axioms PolygonDissection.InteriorScope.minimal_separator
#print axioms PolygonDissection.InteriorScope.regular_shared_iff
end

section
-- Source: PolygonDissection/TargetSideSupport.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.TargetCornerGeometry
-- import hoisted: import PolygonDissection.CellOrientation
-- import hoisted: import PolygonDissection.CellKernelOrders

/-! Supporting-line geometry for the actual exterior boundary.
This is independent of a numbered kernel or a choice of raw boundary
representation. Draft pending build. -/
namespace PolygonDissection.TargetSideSupport
open Set GeometricSubdivision
open ProblemStatement (square)
open AffineSectorTransport CellOrientation

noncomputable section

/-- The midpoint of a boundary segment of a square is on a supporting
line. Strict inequalities would put it in an explicit open rectangle. -/
theorem square_frontier_side (s : ℝ) (p : Plane)
    (hp : p ∈ frontier (square s)) :
    p.1=0 ∨ p.1=s ∨ p.2=0 ∨ p.2=s := by
  have hc : IsClosed (square s) := by
    change IsClosed {p : Plane | 0≤p.1 ∧ p.1≤s ∧ 0≤p.2 ∧ p.2≤s}
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le continuous_snd continuous_const)))
  rw [hc.frontier_eq] at hp
  by_contra hn
  push_neg at hn
  have h := hp.1
  change 0≤p.1 ∧ p.1≤s ∧ 0≤p.2 ∧ p.2≤s at h
  let U : Set Plane := {x | 0<x.1 ∧ x.1<s ∧ 0<x.2 ∧ x.2<s}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const)))
  have hsub : U ⊆ square s := by
    intro x hx
    exact ⟨hx.1.le,hx.2.1.le,hx.2.2.1.le,hx.2.2.2.le⟩
  have hm : p∈U := ⟨lt_of_le_of_ne h.1 hn.1.symm,
    lt_of_le_of_ne h.2.1 hn.2.1,
    lt_of_le_of_ne h.2.2.1 hn.2.2.1.symm,
    lt_of_le_of_ne h.2.2.2 hn.2.2.2⟩
  exact hp.2 (interior_maximal hsub hU hm)

/-- A straight boundary cell cannot cross a genuine corner in its
relative interior. One active affine constraint at the midpoint
forces both endpoints onto that same side. -/
theorem square_midpoint_side (s : ℝ) (a b : Plane)
    (ha : a∈square s) (hb : b∈square s)
    (hm : edgePoint a b (1/2)∈frontier (square s)) :
    (a.1=0 ∧ b.1=0) ∨ (a.1=s ∧ b.1=s) ∨
    (a.2=0 ∧ b.2=0) ∨ (a.2=s ∧ b.2=s) := by
  change 0≤a.1 ∧ a.1≤s ∧ 0≤a.2 ∧ a.2≤s at ha
  change 0≤b.1 ∧ b.1≤s ∧ 0≤b.2 ∧ b.2≤s at hb
  rcases square_frontier_side s _ hm with h|h|h|h
  · left
    change a.1+(1/2:ℝ)*(b.1-a.1)=0 at h
    exact ⟨by linarith [ha.1,hb.1],by linarith [ha.1,hb.1]⟩
  · right; left
    change a.1+(1/2:ℝ)*(b.1-a.1)=s at h
    exact ⟨by linarith [ha.2.1,hb.2.1],by linarith [ha.2.1,hb.2.1]⟩
  · right; right; left
    change a.2+(1/2:ℝ)*(b.2-a.2)=0 at h
    exact ⟨by linarith [ha.2.2.1,hb.2.2.1],by linarith [ha.2.2.1,hb.2.2.1]⟩
  · right; right; right
    change a.2+(1/2:ℝ)*(b.2-a.2)=s at h
    exact ⟨by linarith [ha.2.2.2,hb.2.2.2],by linarith [ha.2.2.2,hb.2.2.2]⟩

/-- An exterior-oriented cell has the whole convex target on its right.
Local orientation suffices: interpolate toward any target point,
using convexity and the openness of the existing left-side germ.
No global boundary winding or circle homeomorphism. -/
theorem convex_target_right (X P : Set Plane) (a b q : Plane)
    (hX : Convex ℝ X) (hdis : Disjoint X (interior P))
    (hm : edgePoint a b (1/2)∈X) (hq : q∈X)
    (hleft : SideAt P a b (edgePoint a b (1/2)) true) :
    signedLine a b q≤0 := by
  let p := edgePoint a b (1/2)
  obtain ⟨U,hU,hp,hside⟩ := hleft
  have hc : Continuous (edgePoint p q) :=
    (continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.mul continuous_const))
  have hopen : IsOpen ((edgePoint p q) ⁻¹' U) := hU.preimage hc
  have hzero : (0:ℝ)∈(edgePoint p q) ⁻¹' U := by
    change edgePoint p q 0∈U
    simpa [edgePoint,p] using hp
  obtain ⟨e,he,heU⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  let t := min (e/2) (1/2:ℝ)
  have ht : 0<t := lt_min (by linarith) (by norm_num)
  have hte : t<e := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ht1 : t≤1 := le_trans (min_le_right _ _) (by norm_num)
  have hzU : edgePoint p q t∈U := by
    apply heU
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
    exact hte
  have hzX : edgePoint p q t∈X := by
    have h := hX hm hq (show 0≤1-t by linarith) ht.le
      (show 1-t+t=1 by ring)
    have heq : (1-t) • p + t • q = edgePoint p q t := by
      apply Prod.ext
      · change (1-t)*p.1+t*q.1=p.1+t*(q.1-p.1)
        ring
      · change (1-t)*p.2+t*q.2=p.2+t*(q.2-p.2)
        ring
    rw [heq] at h
    exact h
  have hnot : edgePoint p q t∉interior P :=
    fun hz => Set.disjoint_left.mp hdis hzX hz
  have hline : signedLine a b (edgePoint p q t)≤0 := by
    apply le_of_not_gt
    intro hh
    exact hnot ((hside _ hzU).mpr hh)
  have hscale : signedLine a b (edgePoint p q t)=t*signedLine a b q := by
    dsimp [p,signedLine,det,edgePoint]
    ring
  rw [hscale] at hline
  by_contra! hn
  exact (not_lt_of_ge hline) (mul_pos ht hn)

/-- Once endpoints are on a square side, the sign against the centre
determines the clockwise order, with strict progress on that side. -/
theorem square_clockwise (a b : Plane) (hne : a≠b)
    (hside : (a.1=0 ∧ b.1=0) ∨ (a.1=1 ∧ b.1=1) ∨
      (a.2=0 ∧ b.2=0) ∨ (a.2=1 ∧ b.2=1))
    (h : signedLine a b (1/2,1/2)≤0) :
    (a.1=0 ∧ b.1=0 ∧ a.2<b.2) ∨
    (a.1=1 ∧ b.1=1 ∧ b.2<a.2) ∨
    (a.2=0 ∧ b.2=0 ∧ b.1<a.1) ∨
    (a.2=1 ∧ b.2=1 ∧ a.1<b.1) := by
  rcases hside with hs|hs|hs|hs
  · left
    have hd : a.2≠b.2 := fun he => hne (Prod.ext (hs.1.trans hs.2.symm) he)
    simp only [signedLine,det,hs.1,hs.2] at h
    exact ⟨hs.1,hs.2,by rcases lt_or_gt_of_ne hd with hh|hh <;> linarith⟩
  · right; left
    have hd : a.2≠b.2 := fun he => hne (Prod.ext (hs.1.trans hs.2.symm) he)
    simp only [signedLine,det,hs.1,hs.2] at h
    exact ⟨hs.1,hs.2,by rcases lt_or_gt_of_ne hd with hh|hh <;> linarith⟩
  · right; right; left
    have hd : a.1≠b.1 := fun he => hne (Prod.ext he (hs.1.trans hs.2.symm))
    simp only [signedLine,det,hs.1,hs.2] at h
    exact ⟨hs.1,hs.2,by rcases lt_or_gt_of_ne hd with hh|hh <;> linarith⟩
  · right; right; right
    have hd : a.1≠b.1 := fun he => hne (Prod.ext he (hs.1.trans hs.2.symm))
    simp only [signedLine,det,hs.1,hs.2] at h
    exact ⟨hs.1,hs.2,by rcases lt_or_gt_of_ne hd with hh|hh <;> linarith⟩


/-- The four actual corner points, independently of the raw indexing. -/
def SquareCorner (p : Plane) : Prop :=
  (p.1=0 ∨ p.1=1) ∧ (p.2=0 ∨ p.2=1)

def CWStep (a b : Plane) : Prop :=
    (a.1=0 ∧ b.1=0 ∧ a.2<b.2) ∨
    (a.1=1 ∧ b.1=1 ∧ b.2<a.2) ∨
    (a.2=0 ∧ b.2=0 ∧ b.1<a.1) ∨
    (a.2=1 ∧ b.2=1 ∧ a.1<b.1)

/-- Two successive clockwise side segments can change supporting side
only at a true corner. This composes through artificial raw vertices. -/
theorem cw_trans_noncorner (a b c : Plane) (hab : CWStep a b)
    (hbc : CWStep b c) (hm : ¬ SquareCorner b) : CWStep a c := by
  rcases hab with h|h|h|h <;> rcases hbc with k|k|k|k
  · exact Or.inl ⟨h.1,k.2.1,lt_trans h.2.2 k.2.2⟩
  · exfalso
    linarith [h.2.1,k.1]
  · exact (hm ⟨Or.inl h.2.1,Or.inl k.1⟩).elim
  · exact (hm ⟨Or.inl h.2.1,Or.inr k.1⟩).elim
  · exfalso
    linarith [h.2.1,k.1]
  · exact Or.inr (Or.inl ⟨h.1,k.2.1,lt_trans k.2.2 h.2.2⟩)
  · exact (hm ⟨Or.inr h.2.1,Or.inl k.1⟩).elim
  · exact (hm ⟨Or.inr h.2.1,Or.inr k.1⟩).elim
  · exact (hm ⟨Or.inl k.1,Or.inl h.2.1⟩).elim
  · exact (hm ⟨Or.inr k.1,Or.inl h.2.1⟩).elim
  · exact Or.inr (Or.inr (Or.inl ⟨h.1,k.2.1,lt_trans k.2.2 h.2.2⟩))
  · exfalso
    linarith [h.2.1,k.1]
  · exact (hm ⟨Or.inl k.1,Or.inr h.2.1⟩).elim
  · exact (hm ⟨Or.inr k.1,Or.inr h.2.1⟩).elim
  · exfalso
    linarith [h.2.1,k.1]
  · exact Or.inr (Or.inr (Or.inr (⟨h.1,k.2.1,lt_trans h.2.2 k.2.2⟩)))

open CellOwnerWitness CellFaceOrder DirectedCells CellIncidence
open CellKernelIntervals CellKernelMarking CellKernelFaces CellKernelOrders

variable {A : Type*} [Fintype A]
  {n : Option A → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : Option A → Set Plane}

/-- Midpoint belongs to the actual cell regardless of its orientation. -/
theorem directed_midpoint_mem (D : Data n v s Q) (d : Occurrence n s) :
    edgePoint (D.start d) (D.finish d) (1/2) ∈ occurrenceSet v s d := by
  let u := lower d.2.2
  let w := upper d.2.2
  have hw : u<w := d.2.2.property.1
  refine ⟨(u+w)/2,⟨by linarith,by linarith⟩,?_⟩
  unfold Data.start Data.finish directedStart directedEnd
  cases h : D.forward d.1
  · simp only [h,Bool.false_eq_true,if_false]
    change edgePoint (v d.1 d.2.1) (v d.1 (ProblemStatement.next d.2.1)) ((u+w)/2) =
      edgePoint (edgePoint (v d.1 d.2.1) (v d.1 (ProblemStatement.next d.2.1)) w)
        (edgePoint (v d.1 d.2.1) (v d.1 (ProblemStatement.next d.2.1)) u) (1/2)
    rw [midpoint_raw,add_comm w u]
  · simp only [h,if_true]
    change edgePoint (v d.1 d.2.1) (v d.1 (ProblemStatement.next d.2.1)) ((u+w)/2) =
      edgePoint (edgePoint (v d.1 d.2.1) (v d.1 (ProblemStatement.next d.2.1)) u)
        (edgePoint (v d.1 d.2.1) (v d.1 (ProblemStatement.next d.2.1)) w) (1/2)
    rw [midpoint_raw]

/-- Supply clockwise progress from the actual square raw data. -/
theorem raw_square_clockwise
    (D : Data n v s Q) (V : Finset Plane)
    (hb : ∀ i, frontier (Q i)= ⋃ j, ProblemStatement.edge (v i) j)
    (hex : ∀ i j t, t ∈ s i j ↔ 0≤t ∧ t≤1 ∧
      edgePoint (v i j) (v i (ProblemStatement.next j)) t∈V)
    (hfront : frontier (Q none)=frontier (square 1))
    (hdis : Disjoint (square 1) (interior (Q none)))
    (hclosed : IsClosed (square 1)) (hconv : Convex ℝ (square 1))
    (d : Occurrence n s) (ho : d.1=none) :
    CWStep (D.start d) (D.finish d) := by
  have hf := cell_boundary V hb hex d
  rw [ho,hfront] at hf
  have hm := hf (directed_midpoint_mem D d)
  have hst := hf (endpoint_membership D V hex d).1.1
  have hfn := hf (endpoint_membership D V hex d).2.1
  rw [hclosed.frontier_eq] at hst hfn
  have hmem := hm
  rw [hclosed.frontier_eq] at hmem
  have hg := D.left_germ d.1 d.2
  change SideAt (Q d.1) (D.start d) (D.finish d)
    (edgePoint (D.start d) (D.finish d) (1/2)) true at hg
  rw [ho] at hg
  have hr := convex_target_right (square 1) (Q none) (D.start d) (D.finish d)
    (1/2,1/2) hconv hdis hmem.1 (by norm_num [square]) hg
  exact square_clockwise _ _ (D.nondegenerate d.1 d.2)
    (square_midpoint_side 1 _ _ hst.1 hfn.1 hm) hr

/-- Suppression of degree-two vertices preserves the actual geometric
side direction because every genuine corner is retained. -/
theorem square_run_clockwise (D : Data n v s Q) (R : Plane → Prop)
    (hcorner : ∀ p, SquareCorner p → R p)
    (hraw : ∀ d, d.1=none → CWStep (D.start d) (D.finish d))
    {u w : Occurrence n s} {k : ℕ} (h : Run D R u w k)
    (hu : u.1=none) : CWStep (D.start u) (D.finish w) := by
  induction h with
  | single u => exact hraw u hu
  | @step u w k hmid tail ih =>
    have h' := ih (show (D.phi u).1=none from hu)
    rw [D.phi_endpoint] at h'
    exact cw_trans_noncorner _ _ _ (hraw u hu) h'
      (fun hc => hmid (hcorner _ hc))

/-- The very same exterior word used for leaf numbering advances
counterclockwise along one true square side at every step. -/
theorem square_word_clockwise_reverse (D : Data n v s Q) (corners : Finset Plane)
    (hcorner : ∀ p, SquareCorner p → p∈corners)
    (hhit : ∀ i, ∃ b : FaceCell (s i), keep D corners (D.start ⟨i,b⟩))
    (hraw : ∀ d, d.1=none → CWStep (D.start d) (D.finish d))
    (a : Retained D (keep D corners)) (ha : a.val.1=none)
    (j : Fin (faceSet D (keep D corners) none).card) :
    let k : Fin (faceSet D (keep D corners) none).card :=
      ⟨(j.val+1)%(faceSet D (keep D corners) none).card,
        Nat.mod_lt _ (Finset.card_pos.mpr ⟨a,(mem_faceSet D (keep D corners) none a).mpr ha⟩)⟩
    let e := reverseFaceOrder D (keep D corners) hhit (keep_degree_two D corners) none a ha
    CWStep (D.start (e k).val.val) (D.start (e j).val.val) := by
  try dsimp only
  let k : Fin (faceSet D (keep D corners) none).card :=
    ⟨(j.val+1)%(faceSet D (keep D corners) none).card,
      Nat.mod_lt _ (Finset.card_pos.mpr ⟨a,(mem_faceSet D (keep D corners) none a).mpr ha⟩)⟩
  let e := reverseFaceOrder D (keep D corners) hhit (keep_degree_two D corners) none a ha
  let u := (e k).val
  have ho : u.val.1=none := (mem_faceSet D (keep D corners) none u).mp (e k).property
  have hrun := square_run_clockwise D (keep D corners)
    (fun p hp => Or.inl (hcorner p hp)) hraw (interval_spec D (keep D corners) hhit u.val).1 ho
  have hs := reverseFaceOrder_step D (keep D corners) hhit (keep_degree_two D corners) none a ha j
  have he : (CellKernelFaces.next D (keep D corners) hhit u).val =
      D.phi (intervalLast D (keep D corners) hhit u.val) :=
    kernel_successor D (keep D corners) hhit u
  have hfin : D.start (e j).val.val = D.finish (intervalLast D (keep D corners) hhit u.val) := by
    change CellKernelFaces.next D (keep D corners) hhit u = (e j).val at hs
    rw [← hs,he,D.phi_endpoint]
  change CWStep (D.start u.val) (D.start (e j).val.val)
  rw [hfin]
  exact hrun


/-- Counterclockwise perimeter coordinate anchored at (0,0).
It is only used on the boundary; no continuity at the wrap is asserted. -/
def squareKey (p : Plane) : ℝ :=
  if p.2=0 then p.1 else if p.1=1 then 1+p.2
  else if p.2=1 then 3-p.1 else 4-p.2

theorem key_bottom (p : Plane) (h : p.2=0) : squareKey p=p.1 := by
  simp [squareKey,h]

theorem key_right (p : Plane) (h : p.1=1) : squareKey p=1+p.2 := by
  by_cases h0 : p.2=0 <;> simp [squareKey,h,h0]

theorem key_top (p : Plane) (h : p.2=1) : squareKey p=3-p.1 := by
  by_cases h1 : p.1=1 <;> norm_num [squareKey,h,h1]

theorem key_left (p : Plane) (h : p.1=0) (h0 : p.2≠0) :
    squareKey p=4-p.2 := by
  by_cases h1 : p.2=1 <;> norm_num [squareKey,h,h0,h1]

/-- Every counterclockwise side step strictly increases the perimeter
coordinate unless its endpoint is the chosen wrap corner. -/
theorem key_increases (p q : Plane) (hp : p∈square 1) (hq : q∈square 1)
    (h : CWStep q p) (hn : q≠(0,0)) : squareKey p<squareKey q := by
  change 0≤p.1 ∧ p.1≤1 ∧ 0≤p.2 ∧ p.2≤1 at hp
  rcases h with h|h|h|h
  · have hq0 : q.2≠0 := fun he => hn (Prod.ext h.1 he)
    have hp0 : p.2≠0 := by
      intro he
      have hqpos : 0≤q.2 := hq.2.2.1
      linarith [h.2.2]
    rw [key_left p h.2.1 hp0,key_left q h.1 hq0]
    linarith [h.2.2]
  · rw [key_right p h.2.1,key_right q h.1]
    linarith [h.2.2]
  · rw [key_bottom p h.2.1,key_bottom q h.1]
    exact h.2.2
  · rw [key_top p h.2.1,key_top q h.1]
    linarith [h.2.2]

/-- A simple cyclic boundary list with the above side-step property,
anchored at the origin, is in strictly increasing geometric perimeter
order before wrapping. This avoids comparing two rotation systems. -/
theorem square_keys_strict {m : ℕ} (p : Fin m → Plane)
    (hm : 0 < m) (hanchor : p ⟨0,hm⟩=(0,0))
    (hinj : Function.Injective p)
    (hmem : ∀ i, p i∈square 1)
    (hstep : ∀ (i : Fin m) (hi : i.val+1< m), CWStep (p ⟨i.val+1,hi⟩) (p i)) :
    StrictMono (fun i => squareKey (p i)) := by

  have hs (i : Fin m) (hj : i.val+1< m) :
      squareKey (p i)<squareKey (p ⟨i.val+1,hj⟩) := by
    have hn : p ⟨i.val+1,hj⟩≠(0,0) := by
      intro he
      have he' : (⟨i.val+1,hj⟩ : Fin m)=⟨0,hm⟩ :=
        hinj (he.trans hanchor.symm)
      have hv := congrArg Fin.val he'
      change i.val+1=0 at hv
      omega
    exact key_increases _ _ (hmem _) (hmem _) (hstep i hj) hn
  intro i j hij
  have hij' : i.val<j.val := hij
  have hc (d : Nat) (hd : i.val+d+1< m) :
      squareKey (p i)<squareKey (p ⟨i.val+d+1,hd⟩) := by
    induction d with
    | zero => simpa only [Nat.add_zero] using hs i (by omega)
    | succ d ih =>
      have hprev : i.val+d+1< m := by omega
      have hnext := hs ⟨i.val+d+1,hprev⟩ (by
        change i.val+d+1+1< m
        omega)
      exact lt_trans (ih hprev) hnext
  let d := j.val-i.val-1
  have hd : i.val+d+1< m := by dsimp [d]; omega
  have he : (⟨i.val+d+1,hd⟩ : Fin m)=j := by
    apply Fin.ext
    dsimp [d]
    omega
  simpa only [he] using hc d hd


/-- Actual exterior-word order, not an independently sorted list.
The origin anchor and injective start/owner map suffice to transfer
the scalar monotonicity to the existing numbering. -/
theorem actual_square_word_keys_strict (D : Data n v s Q) (corners : Finset Plane)
    (hcorner : ∀ p, SquareCorner p → p∈corners)
    (hhit : ∀ i, ∃ b : FaceCell (s i), keep D corners (D.start ⟨i,b⟩))
    (hraw : ∀ d, d.1=none → CWStep (D.start d) (D.finish d))
    (hmem : ∀ d, d.1=none → D.start d∈square 1)
    (a : Retained D (keep D corners)) (ha : a.val.1=none)
    (hanchor : D.start a.val=(0,0)) :
    StrictMono (fun j : Fin (faceSet D (keep D corners) none).card =>
      squareKey (D.start (reverseFaceOrder D (keep D corners) hhit
        (keep_degree_two D corners) none a ha j).val.val)) := by
  let e := reverseFaceOrder D (keep D corners) hhit (keep_degree_two D corners) none a ha
  have hm : 0<(faceSet D (keep D corners) none).card :=
    Finset.card_pos.mpr ⟨a,(mem_faceSet D (keep D corners) none a).mpr ha⟩
  have hzero : (e ⟨0,hm⟩).val=a := by
    exact FiniteCycleOrder.numbering_zero _ _ _ _ _
  have ho (j : Fin (faceSet D (keep D corners) none).card) :
      (e j).val.val.1=none :=
    (mem_faceSet D (keep D corners) none (e j).val).mp (e j).property
  apply square_keys_strict (fun j => D.start (e j).val.val) hm
  · rw [hzero,hanchor]
  · intro i j hij
    apply e.injective
    apply Subtype.ext
    apply Subtype.ext
    exact CellKernelCount.same_start_owner D _ _ hij ((ho i).trans (ho j).symm)
  · intro i
    exact hmem _ (ho i)
  · intro i hi
    have h := square_word_clockwise_reverse D corners hcorner hhit hraw a ha i
    try dsimp only at h
    have he : (⟨(i.val+1)%(faceSet D (keep D corners) none).card,Nat.mod_lt _ hm⟩ :
      Fin (faceSet D (keep D corners) none).card)=⟨i.val+1,hi⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi)
    rw [he] at h
    exact h

theorem square_corner_keys :
    squareKey (0,0)=0 ∧ squareKey (1,0)=1 ∧
    squareKey (1,1)=2 ∧ squareKey (0,1)=3 := by
  norm_num [squareKey]

end
end PolygonDissection.TargetSideSupport
end

section
-- Source: PolygonDissection/InteriorScopeArrangement.lean
-- import hoisted: import PolygonDissection.InteriorScope
-- import hoisted: import Mathlib.Analysis.Normed.Operator.Banach

namespace PolygonDissection.InteriorScope
open Set ProblemStatement
noncomputable section

private theorem supporting_form (a b : Plane) :
    ∃ l : Plane →L[ℝ] ℝ, Function.Surjective l ∧ l b = l a := by
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  by_cases h : b.1 = a.1
  · exact ⟨X,fun t => ⟨(t,0),rfl⟩,h⟩
  · let m := (b.2-a.2)/(b.1-a.1)
    refine ⟨Y-m • X,fun t => ⟨(0,t),?_⟩,?_⟩
    · change t-m*0=t; ring
    · change b.2-m*b.1=a.2-m*a.1
      dsimp [m]
      field_simp [sub_ne_zero.mpr h]
      ring

/-- The core of a polygonal set is a finite union of compact convex
sets. The complementary open chambers need not be bounded. -/
private theorem chambers {P : Set Plane} (cl : IsClosed P) {n : ℕ}
    (a b : Fin n → Plane) (bd : frontier P = ⋃ i, segment ℝ (a i) (b i)) :
    ∃ C : (Fin n → Bool) → Set Plane,
      (∀ s, Convex ℝ (C s)) ∧
      core P = ⋃ s : {s // C s ⊆ interior P}, closure (C s) ∧
      closure Pᶜ = ⋃ s : {s // C s ⊆ Pᶜ}, closure (C s) := by
  classical
  choose l surj eq using fun i => supporting_form (a i) (b i)
  let side (i : Fin n) (s : Bool) : Set Plane :=
    if s then {x | l i x < l i (a i)} else {x | l i (a i) < l i x}
  let C (s : Fin n → Bool) := ⋂ i, side i (s i)
  have cv (s) : Convex ℝ (C s) := by
    apply convex_iInter
    intro i
    cases e : s i <;> simp only [side, Bool.false_eq_true, ↓reduceIte]
    · exact convex_halfSpace_gt (l i).toLinearMap.isLinear _
    · exact convex_halfSpace_lt (l i).toLinearMap.isLinear _
  have same (i) {z} (hz : z ∈ segment ℝ (a i) (b i)) : l i z = l i (a i) := by
    obtain ⟨u,v,_,_,hu,rfl⟩ := hz
    simp only [map_add, map_smul, eq, smul_eq_mul]
    rw [← add_mul, hu, one_mul]
  have dich (s) : C s ⊆ interior P ∨ C s ⊆ Pᶜ := by
    apply RegularClosedFromSectors.side_dichotomy P _ cl (cv s).isPreconnected
    apply disjoint_left.mpr
    intro z hz hf
    obtain ⟨i,hi⟩ := mem_iUnion.mp (bd ▸ hf)
    have ne := mem_iInter.mp hz i
    have eqv := same i hi
    cases e : s i <;> simp [side,e,eqv] at ne
  let D := ⋂ i, (l i) ⁻¹' ({l i (a i)} : Set ℝ)ᶜ
  have dense : Dense D := by
    apply dense_iInter_of_isOpen (fun i => isClosed_singleton.isOpen_compl.preimage (l i).continuous)
    intro i
    exact (dense_compl_singleton _).preimage ((l i).isOpenMap (surj i))
  have cover (x) (hx : x ∈ D) : ∃ s, x ∈ C s := by
    refine ⟨fun i => decide (l i x < l i (a i)), mem_iInter.mpr fun i => ?_⟩
    have ne : l i x ≠ l i (a i) := mem_iInter.mp hx i
    rcases lt_or_gt_of_ne ne with h | h <;> simp [side,h,not_lt_of_gt h]
  have decompose (U : Set Plane) (op : IsOpen U)
      (uniform : ∀ s, C s ⊆ U ∨ Disjoint (C s) U) :
      closure U = ⋃ s : {s // C s ⊆ U}, closure (C s) := by
    rw [← closure_iUnion_of_finite]
    apply Subset.antisymm
    · apply closure_minimal _ isClosed_closure
      apply (dense.open_subset_closure_inter op).trans
      apply closure_mono
      rintro x ⟨hu,hx⟩
      obtain ⟨s,hs⟩ := cover x hx
      rcases uniform s with inc | dis
      · exact mem_iUnion.mpr ⟨⟨s,inc⟩,hs⟩
      · exact (disjoint_left.mp dis hs hu).elim
    · exact closure_mono (iUnion_subset fun s => s.property)
  refine ⟨C,cv,decompose _ isOpen_interior (fun s => (dich s).imp_right fun out =>
    disjoint_left.mpr fun _ hx hi => out hx (interior_subset hi)),?_⟩
  exact decompose _ cl.isOpen_compl fun s => (dich s).symm.imp_right fun inn =>
    disjoint_left.mpr fun _ hx ho => ho (interior_subset (inn hx))

/-- A nonempty closed convex part of a segment is a segment, including
singletons. Take extrema in parameter space, so vertical edges work too. -/
theorem segment_clip (p q : Plane) (S : Set Plane) (closed : IsClosed S) (cv : Convex ℝ S)
    (hne : (segment ℝ p q ∩ S).Nonempty) :
    ∃ x y, segment ℝ p q ∩ S = segment ℝ x y := by
  let f := AffineMap.lineMap p q (k := ℝ)
  let T := Icc (0 : ℝ) 1 ∩ f ⁻¹' S
  have cont : Continuous f := by
    change Continuous (AffineMap.lineMap p q : ℝ → Plane)
    change Continuous (fun t : ℝ => AffineMap.lineMap p q t)
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have co : Convex ℝ T := (convex_Icc _ _).inter (cv.affine_preimage f)
  have cp : IsCompact T := isCompact_Icc.inter_right (closed.preimage cont)
  have im : f '' T = segment ℝ p q ∩ S := by
    rw [segment_eq_image_lineMap, ← image_inter_preimage]
  obtain ⟨x,hx,hmin⟩ := cp.exists_isMinOn (im ▸ hne).of_image (f := id) continuous_id.continuousOn
  obtain ⟨y,hy,hmax⟩ := cp.exists_isMaxOn ⟨x,hx⟩ (f := id) continuous_id.continuousOn
  have eqT : T = segment ℝ x y := by
    apply Subset.antisymm _ (co.segment_subset hx hy)
    intro t ht
    apply Icc_subset_segment
    exact ⟨hmin ht,hmax ht⟩
  exact ⟨f x,f y, by rw [← im,eqT,image_segment]⟩

/-- No finite-segment conclusion is inferred merely from inclusion in
the old frontier. Each pair of incident chamber closures clips an actual
input segment to a closed convex interval. -/
theorem polygonal_core {P : Set Plane} (cl : IsClosed P) (bd : PolygonalBoundary P) :
    PolygonalBoundary (core P) := by
  classical
  obtain ⟨n,a,b,boundary⟩ := bd
  obtain ⟨C,cv,inside,outside⟩ := chambers cl a b boundary
  let I := {s : Fin n → Bool // C s ⊆ interior P}
  let O := {s : Fin n → Bool // C s ⊆ Pᶜ}
  let cut (t : Fin n × I × O) := closure (C t.2.1) ∩ closure (C t.2.2)
  let part (t : Fin n × I × O) := segment ℝ (a t.1) (b t.1) ∩ cut t
  have front : frontier (core P) = core P ∩ closure Pᶜ := by
    rw [(show IsClosed (core P) from isClosed_closure).frontier_eq, core_interior cl, closure_compl]
    rfl
  have orig : frontier (core P) ⊆ frontier P := by
    rw [front,frontier_eq_closure_inter_closure]
    exact inter_subset_inter_left _ ((core_subset cl).trans subset_closure)
  let J := {t : Fin n × I × O // (part t).Nonempty}
  have pieces : frontier (core P) = ⋃ j : J, part j := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp (boundary ▸ orig hx)
      rw [front,inside,outside] at hx
      obtain ⟨s,hs⟩ := mem_iUnion.mp hx.1
      obtain ⟨t,ht⟩ := mem_iUnion.mp hx.2
      have mem : x ∈ part (i,s,t) := ⟨hi,hs,ht⟩
      exact mem_iUnion.mpr ⟨⟨_,x,mem⟩,mem⟩
    · intro h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      rw [front,inside,outside]
      exact ⟨mem_iUnion.mpr ⟨j.val.2.1,hj.2.1⟩,mem_iUnion.mpr ⟨j.val.2.2,hj.2.2⟩⟩
  have clip (j : J) : ∃ x y, part j = segment ℝ x y :=
    segment_clip _ _ _ (isClosed_closure.inter isClosed_closure)
      ((cv _).closure.inter (cv _).closure) j.property
  choose x y eq using clip
  let e := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J,x ∘ e,y ∘ e,?_⟩
  rw [pieces]
  simp_rw [eq]
  exact (e.surjective.iUnion_comp (fun j => segment ℝ (x j) (y j))).symm

end
end PolygonDissection.InteriorScope
#print axioms PolygonDissection.InteriorScope.polygonal_core
end

section
-- Source: PolygonDissection/InteriorScopeCycle.lean
-- import hoisted: import PolygonDissection.InteriorScope
-- import hoisted: import PolygonDissection.RayParityPlane
-- import hoisted: import Mathlib.Topology.LocallyConstant.Basic
-- import hoisted: import Mathlib.Algebra.Field.ZMod

namespace PolygonDissection.InteriorScope
open Set ProblemStatement LocalPolygonGeometry GeometricSubdivision RayParityPlane RayParityAlgebra
noncomputable section

/-- A nonzero mod-two circulation separates at any isolated midpoint of
an edge with nonzero coefficient. No regularity or owner data are used. -/
theorem even_separates {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (c : ℝ) (pt : V → Plane) (u v : E → V) (w : E → ZMod 2)
    (ord : ∀ e, shearX c (pt (u e)) < shearX c (pt (v e)))
    (even : ∀ x, incidence u v w x = 0) (e : E) (nonzero : w e ≠ 0)
    (isolated : ∀ d, d ≠ e → edgePoint (pt (u e)) (pt (v e)) (1/2) ∉
      edgeSet (pt (u d)) (pt (v d))) :
    ¬ IsPreconnected (⋃ d, edgeSet (pt (u d)) (pt (v d)))ᶜ := by
  let edge (d : E) := edgeSet (pt (u d)) (pt (v d))
  let D := (⋃ d, edge d)ᶜ
  let p := edgePoint (pt (u e)) (pt (v e)) (1/2)
  let N := (⋃ d : {j // j ≠ e}, edge d)ᶜ
  have hp : p ∈ N := fun h => by
    obtain ⟨d,hd⟩ := mem_iUnion.mp h
    exact isolated _ d.property hd
  have op : IsOpen N := (isClosed_iUnion_of_finite fun d => edgeSet_isClosed _ _).isOpen_compl
  obtain ⟨t,ht,hm,hp',cross⟩ := midpoint_cross c pt u v w ord e p rfl isolated N op hp
  have center : p ∈ edge e := ⟨1/2, ⟨by norm_num,by norm_num⟩, rfl⟩
  have off (s : ℝ) (hs : s ≠ 0) (hn : transverse c p s ∈ N) : transverse c p s ∈ D := by
    intro h
    obtain ⟨d,hd⟩ := mem_iUnion.mp h
    by_cases eq : d = e
    · subst d
      have h1 := ((mem_edge_iff c _ _ _ (ord e)).mp hd).2.2
      have h2 := ((mem_edge_iff c _ _ _ (ord e)).mp center).2.2
      rw [transverse_shearX, ← h2] at h1
      change p.2 + s = p.2 at h1
      exact hs (by linarith)
    · exact hn (mem_iUnion.mpr ⟨⟨d,eq⟩,hd⟩)
  intro connected
  letI : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp connected
  have lc : IsLocallyConstant (fun x : D => planeValue c pt u v w x.val) := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro x
    obtain ⟨U,ho,hx,hu⟩ := plane_value_locally_constant c pt u v w ord even x.val
      (fun d hd => x.property (mem_iUnion.mpr ⟨d,hd⟩))
    exact ⟨Subtype.val ⁻¹' U,ho.preimage continuous_subtype_val,hx,fun y hy => hu _ hy⟩
  have eq := lc.apply_eq_of_preconnectedSpace ⟨_,off (-t) (neg_ne_zero.mpr ht.ne') hm⟩
    ⟨_,off t ht.ne' hp'⟩
  exact nonzero (cross ▸ sub_eq_zero.mpr eq)

theorem cycle_separates {n : ℕ} (hn : 3 ≤ n) (pt : Fin n → Plane)
    (inj : Function.Injective pt)
    (meet : ∀ i j, i ≠ j → ∀ x ∈ edge pt i ∩ edge pt j,
      (x = pt i ∨ x = pt (next i)) ∧ (x = pt j ∨ x = pt (next j))) :
    ¬ IsPreconnected (⋃ i, edge pt i)ᶜ := by
  classical
  have neq (i : Fin n) : pt i ≠ pt (next i) :=
    fun h => SimplePolygonLocal.next_ne_self hn i (inj h.symm)
  obtain ⟨c,hc⟩ := exists_nonvertical pt (fun i => pt (next i)) neq
  let forward (i : Fin n) := shearX c (pt i) < shearX c (pt (next i))
  let u (i : Fin n) := if forward i then i else next i
  let v (i : Fin n) := if forward i then next i else i
  have ord (i) : shearX c (pt (u i)) < shearX c (pt (v i)) := by
    by_cases h : forward i
    · simp only [u,v,if_pos h]; exact h
    · simpa [u,v,h] using lt_of_le_of_ne (le_of_not_gt h) (hc i).symm
  have identical (i) : edgeSet (pt (u i)) (pt (v i)) = edge pt i := by
    rw [SimplePolygonLocal.edgeSet_eq_segment]
    by_cases h : forward i <;> simp [u,v,h,edge,segment_symm ℝ (pt (next i)) (pt i)]
  have even (a : Fin n) : incidence u v (fun _ => 1) a = 0 := by
    unfold incidence
    have row (i : Fin n) : (if v i = a then (1 : ZMod 2) else 0) - (if u i = a then 1 else 0) =
        (if next i = a then 1 else 0) - (if i = a then 1 else 0) := by
      by_cases h : forward i <;> simp [u,v,h,sub_eq_add_neg,ZMod.neg_eq_self_mod_two,add_comm]
    simp only [one_mul,row,Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    simpa only [← SimplePolygonLocal.rotate_eq_next] using
      (Equiv.sum_comp (finRotate n) (fun i => if i = a then (1 : ZMod 2) else 0))
  let e : Fin n := ⟨0,by omega⟩
  let p := edgePoint (pt (u e)) (pt (v e)) (1/2)
  have mid : p ∈ edge pt e := (identical e) ▸
    (show p ∈ edgeSet _ _ from ⟨1/2, ⟨by norm_num,by norm_num⟩, rfl⟩)
  have lx : shearX c (pt (u e)) < shearX c p ∧ shearX c p < shearX c (pt (v e)) := by
    dsimp [p]; rw [shear_edgePoint]; constructor <;> linarith [ord e]
  have outside (d) (hd : d ≠ e) : p ∉ edgeSet (pt (u d)) (pt (v d)) := by
    rw [identical]
    intro hit
    rcases (meet e d hd.symm p ⟨mid,hit⟩).1 with h | h <;>
      have eq := congrArg (shearX c) h <;> by_cases f : forward e <;>
      simp only [u,v,f,if_true,if_false] at lx <;> linarith [lx.1,lx.2]
  simpa only [identical] using even_separates c pt u v (fun _ => 1) ord even e one_ne_zero outside

/-- Finding one embedded circuit in the frontier suffices. -/
theorem simpleBoundary_of_cycle {A : Set Plane} (closed : IsClosed A) (reg : core A = A)
    (inside : IsPreconnected (interior A)) (outside : IsPreconnected Aᶜ)
    {n : ℕ} (hn : 3 ≤ n) (pt : Fin n → Plane) (inj : Function.Injective pt)
    (sub : (⋃ i, edge pt i) ⊆ frontier A)
    (meet : ∀ i j, i ≠ j → ∀ x ∈ edge pt i ∩ edge pt j,
      (x = pt i ∨ x = pt (next i)) ∧ (x = pt j ∨ x = pt (next j))) :
    SimpleBoundary A :=
  ⟨n,hn,pt,inj,(minimal_separator closed reg inside outside sub (cycle_separates hn pt inj meet)).symm,meet⟩

end
end PolygonDissection.InteriorScope
#print axioms PolygonDissection.InteriorScope.simpleBoundary_of_cycle
end

section
-- Source: PolygonDissection/InteriorScopeNormalization.lean
-- import hoisted: import PolygonDissection.InteriorScope

namespace PolygonDissection.InteriorScope
open Set ProblemStatement ProblemNormalization
noncomputable section

theorem image_interiorConnectedPolygon {P : Set Plane} (h : InteriorConnectedPolygon P)
    (f : Plane ≃ Plane) {k : ℝ} (nz : k ≠ 0) (law : ScaleLaw f k) :
    InteriorConnectedPolygon (f '' P) := by
  let H := scaleHomeomorph f k nz law
  obtain ⟨⟨compact,conn,_,n,a,b,bd⟩,ins⟩ := h
  have inside : IsConnected (interior (H '' P)) := H.image_interior P ▸ ins.image H H.continuous.continuousOn
  refine ⟨⟨compact.image H.continuous,conn.image H H.continuous.continuousOn,
    inside.nonempty,n,f ∘ a,f ∘ b,?_⟩,inside⟩
  change frontier (H '' P) = _
  rw [← H.image_frontier,bd,image_iUnion]
  exact congrArg (fun K : Fin n → Set Plane => ⋃ i, K i)
    (funext fun i => image_segment_of_scaleLaw f k law (a i) (b i))

private theorem disjoint_image {P Q : Set Plane} (H : Plane ≃ₜ Plane)
    (d : Disjoint (interior P) (interior Q)) :
    Disjoint (interior (H '' P)) (interior (H '' Q)) := by
  rw [← H.image_interior,← H.image_interior, Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ hy
  exact Set.disjoint_left.mp d hx (H.injective.mem_set_image.mp hy)

private theorem transport {n : ℕ} {T S : Set Plane}
    (h : CommonDissection InteriorConnectedPolygon T S n)
    (L R : Plane ≃ Plane) {k : ℝ} (nz : k ≠ 0) (hl : ScaleLaw L k) (hr : ScaleLaw R k) :
    CommonDissection InteriorConnectedPolygon (L '' T) (R '' S) n := by
  obtain ⟨P,g,hkind,ht,hs,dt,ds⟩ := h
  let motion i := transportMotion L R k nz hl hr (g i)
  have im (i) : (motion i).toEquiv '' (L '' P i) = R '' ((g i).toEquiv '' P i) := by
    rw [image_image,image_image]
    apply congrArg (fun f : Plane → Plane => f '' P i)
    funext x; simp [motion,transportMotion]
  refine ⟨fun i => L '' P i,motion,fun i => image_interiorConnectedPolygon (hkind i) L nz hl,
    by rw [← ht,image_iUnion],?_,fun _ _ hij => disjoint_image (scaleHomeomorph L k nz hl) (dt hij),?_⟩
  · simp_rw [im]; rw [← hs,image_iUnion]
  · intro i j hij
    rw [im,im]; exact disjoint_image (scaleHomeomorph R k nz hr) (ds hij)

theorem general_of_normalized (normalized : NormalizedGoal InteriorConnectedPolygon) :
    interiorConnectedGoal := by
  rintro a s ha hs area T S ⟨f,rfl⟩ ⟨g,rfl⟩ ⟨n,hn,hd⟩
  have hc := inv_pos.mpr hs
  let D := dilation s⁻¹ hc.ne'
  let frame (u : RigidMotion) := u.toEquiv.symm.trans D
  have law (u : RigidMotion) : ScaleLaw (frame u) ((s⁻¹)^2) := by
    have hu : ScaleLaw u.toEquiv 1 := fun x y => by simpa using u.preserves x y
    change ScaleLaw (D ∘ u.toEquiv.symm) _
    simpa only [mul_one] using scaleLaw_comp u.toEquiv.symm D 1 ((s⁻¹)^2)
      (by simpa using scaleLaw_symm _ 1 one_ne_zero hu) (dilation_scale _ _)
  have image (u : RigidMotion) (P : Set Plane) : frame u '' (u.toEquiv '' P) = D '' P := by
    rw [image_image]; apply congrArg (fun k : Plane → Plane => k '' P); funext x; simp [frame]
  have h := transport hd (frame f) (frame g) (pow_ne_zero 2 hc.ne') (law f) (law g)
  rw [image,image] at h
  dsimp only [D] at h
  rw [dilation_triangle,normalized_side a s ha hs area,dilation_square s _ hs hc,inv_mul_cancel₀ hs.ne'] at h
  exact normalized ⟨n,hn,h⟩

end
end PolygonDissection.InteriorScope
#print axioms PolygonDissection.InteriorScope.general_of_normalized
end

section
-- Source: PolygonDissection/LeafRawBridge.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.LeafTrueEdges
-- import hoisted: import PolygonDissection.CellKernelCornerBridge

/-! Direct use of the common boundary witness and the existing interior-left
chart. No new subdivision. The true-corner predicate is intrinsic, and the
raw boundary witness need not be minimal. Pending target build. -/
namespace PolygonDissection.LeafRawBridge
open Set ProblemStatement ProblemNormalization LeafRigidCorners
open GeometricSubdivision LocalPolygonGeometry CellOrientation
noncomputable section

theorem mix_eq_edgePoint (a b : Plane) (t : ℝ) :
    mix a b t = edgePoint a b t := by
  apply Prod.ext <;> dsimp [mix,edgePoint] <;> ring

/-- At a nonvertex of the same simple boundary witness the existing
localization isolates exactly one segment, with strict parameter. -/
theorem straight_off_raw_vertices {n : ℕ} (P : Set Plane) (v : Fin n → Plane)
    (hn : 3 ≤ n) (hv : Function.Injective v)
    (hb : frontier P = ⋃ k, ProblemStatement.edge v k)
    (hs : ∀ i j, i ≠ j → ∀ x ∈ ProblemStatement.edge v i ∩ ProblemStatement.edge v j,
      (x = v i ∨ x = v (ProblemStatement.next i)) ∧
      (x = v j ∨ x = v (ProblemStatement.next j)))
    (p : Plane) (hp : p ∈ frontier P) (hnot : ∀ i, p ≠ v i) :
    locallyStraight P p := by
  let e := finRotate n
  have hb' : frontier P = ⋃ i, edgeSet (v i) (v (e i)) := by
    simp only [hb,e,ProblemStatement.edge,SimplePolygonLocal.rotate_eq_next,
      SimplePolygonLocal.edgeSet_eq_segment]
  have hs' : ∀ i j, i ≠ j →
      edgeSet (v i) (v (e i)) ∩ edgeSet (v j) (v (e j)) ⊆
        ({v i,v (e i)} : Set Plane) ∩ {v j,v (e j)} := by
    intro i j hij x hx
    simpa only [mem_inter_iff,mem_insert_iff,mem_singleton_iff,e,
      SimplePolygonLocal.rotate_eq_next] using
      hs i j hij x (by simpa only [ProblemStatement.edge,
        e,SimplePolygonLocal.edgeSet_eq_segment,SimplePolygonLocal.rotate_eq_next] using hx)
  obtain ⟨k,r,hr,hloc⟩ := local_boundary_off_vertices v e hs' p
    (hb' ▸ hp) hnot
  have hpk := (hloc p (Metric.mem_ball_self hr)).mp (hb' ▸ hp)
  obtain ⟨t,ht,he⟩ := hpk
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (fun h => hnot k (by
    rw [← he, ← h]
    simp [edgePoint]))
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 (fun h => hnot (e k) (by
    rw [← he,h]
    apply Prod.ext <;> dsimp [edgePoint] <;> ring))
  refine ⟨Metric.ball p r,Metric.isOpen_ball,Metric.mem_ball_self hr,
    v k,v (e k),?_,⟨t,ht0,ht1,?_⟩,?_⟩
  · intro h
    exact SimplePolygonLocal.next_ne_self hn k (by
      simpa only [e,SimplePolygonLocal.rotate_eq_next] using (hv h).symm)
  · rw [mix_eq_edgePoint]
    exact he.symm
  · ext x
    constructor
    · rintro ⟨hx,hxr⟩
      exact ⟨by rw [← SimplePolygonLocal.edgeSet_eq_segment]; exact
        (hloc x hxr).mp (hb' ▸ hx),hxr⟩
    · rintro ⟨hx,hxr⟩
      rw [← SimplePolygonLocal.edgeSet_eq_segment] at hx
      exact ⟨hb'.symm ▸ (hloc x hxr).mpr hx,hxr⟩

theorem trueCorner_is_raw_vertex {n : ℕ} (P : Set Plane) (v : Fin n → Plane)
    (hn : 3 ≤ n) (hv : Function.Injective v)
    (hb : frontier P = ⋃ k, ProblemStatement.edge v k)
    (hs : ∀ i j, i ≠ j → ∀ x ∈ ProblemStatement.edge v i ∩ ProblemStatement.edge v j,
      (x = v i ∨ x = v (ProblemStatement.next i)) ∧
      (x = v j ∨ x = v (ProblemStatement.next j)))
    (p : Plane) (hp : trueCorner P p) :
    ∃ k, v k = p := by
  classical
  by_contra h
  exact hp.2 (straight_off_raw_vertices P v hn hv hb hs p hp.1
    (fun k he => h ⟨k,he.symm⟩))

/-- Two interior-left occurrences with the same ordered endpoints cannot
have distinct owners in an interior-disjoint placement. -/
theorem same_direction_same_owner {A : Type*} (P : A → Set Plane)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (i j : A) (a b : Plane) (hab : a ≠ b)
    (hi : SideAt (P i) a b (edgePoint a b (1/2)) true)
    (hj : SideAt (P j) a b (edgePoint a b (1/2)) true) : i = j := by
  by_contra hn
  have h := left_germs_force_swap (P i) (P j) a b a b hab rfl
    (hdis hn) hi hj
  exact hab h.1

/-- With actual owner and start point, the existing raw occurrence type
has no duplicate. This is the same start injectivity as DirectedCells. -/
theorem raw_owner_start_injective {I : Type*}
    {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
    {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
    (D : DirectedCells.Data n v s Q)
    (a b : CellOwnerWitness.Occurrence n s)
    (ho : a.1 = b.1) (hp : D.start a = D.start b) : a = b := by
  rcases a with ⟨i,a⟩
  rcases b with ⟨j,b⟩
  change i = j at ho
  subst j
  exact congrArg (fun c : CellFaceOrder.FaceCell (s i) =>
    (⟨i,c⟩ : CellOwnerWitness.Occurrence n s))
    (D.start_injective i hp)

end
end PolygonDissection.LeafRawBridge
end

section
-- Source: PolygonDissection/TargetDiagonalEndpoint.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.TargetAcuteCone
-- import hoisted: import PolygonDissection.CellKernelCornerBridge

/-! Endpoint obstruction without normalizing the side vectors.
The local germ is the checked unique_owner_germ of the actual piece.
Draft pending target build and audit. -/
namespace PolygonDissection.TargetDiagonalEndpoint
open Set
open ProblemStatement TargetCornerOwnership TargetCornerGeometry TargetAcuteCone
open GeometricSubdivision
noncomputable section

/-- Squared-distance preservation also transports all affine
combinations of displacement vectors. No separate linear part of a
rigid motion is assumed. -/
theorem rigid_combo (f : RigidMotion) (p q r z : Plane) (u w : ℝ)
    (h : diff p z=combo (diff q z) (diff r z) u w) :
    diff (f.toEquiv p) (f.toEquiv z) =
      combo (diff (f.toEquiv q) (f.toEquiv z))
        (diff (f.toEquiv r) (f.toEquiv z)) u w := by
  let x := diff (f.toEquiv p) (f.toEquiv z)
  let e := diff (f.toEquiv q) (f.toEquiv z)
  let g := diff (f.toEquiv r) (f.toEquiv z)
  have hn : dot x x-2*u*dot x e-2*w*dot x g+
      u^2*dot e e+2*u*w*dot e g+w^2*dot g g=0 := by
    dsimp [x,e,g]
    simp only [rigid_dot]
    rw [h]
    unfold dot combo
    ring
  have hs : (x.1-(u*e.1+w*g.1))^2+(x.2-(u*e.2+w*g.2))^2=0 := by
    calc
      _ = dot x x-2*u*dot x e-2*w*dot x g+
          u^2*dot e e+2*u*w*dot e g+w^2*dot g g := by unfold dot; ring
      _ = 0 := hn
  have h₁ : (x.1-(u*e.1+w*g.1))^2=0 := by
    nlinarith [sq_nonneg (x.2-(u*e.2+w*g.2))]
  have h₂ : (x.2-(u*e.2+w*g.2))^2=0 := by
    nlinarith [sq_nonneg (x.1-(u*e.1+w*g.1))]
  change x = combo e g u w
  apply Prod.ext
  · change x.1 = u*e.1+w*g.1
    exact sub_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [pow_two] using h₁))
  · change x.2 = u*e.2+w*g.2
    exact sub_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [pow_two] using h₂))

/-- The numerical comparison needed by the unnormalized obstruction.
It is weaker than the exact squared side identity and is rational. -/
theorem normalized_side_upper : unitAreaSide^2 < 22/9 := by
  have h3 : 0<Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h3sq : (Real.sqrt 3)^2=(3:ℝ) := Real.sq_sqrt (by norm_num)
  have hs : 18/11 < Real.sqrt 3 := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0≤18/11+Real.sqrt 3 by linarith)]
  have hr : 0<Real.sqrt (Real.sqrt 3) := Real.sqrt_pos.2 h3
  have hprod : unitAreaSide^2*Real.sqrt 3=4 := by
    rw [← Real.sq_sqrt h3.le,← mul_pow]
    have h : unitAreaSide*Real.sqrt (Real.sqrt 3)=2 := by
      unfold unitAreaSide
      exact div_mul_cancel₀ _ hr.ne'
    rw [h]
    norm_num
  by_contra! hn
  have hle := mul_le_mul_of_nonneg_right hn h3.le
  rw [hprod] at hle
  linarith

/-- With the original length scale k, w=e+f and d=e-f satisfy
norm(w)^2=3k, norm(d)^2=k, dot(w,d)=0. The required projection
bound contradicts k<22/9. No unit-vector divisions or quartic root. -/
theorem scalar_obstruction (k x y u v : ℝ)
    (hk : 0<k) (hklt : k<22/9)
    (hx : 0≤x) (hy : 0≤y)
    (hw : x^2+y^2=3*k) (hd : u^2+v^2=k)
    (ho : x*u+y*v=0) (hu : u^2≤x^2) (hv : v^2≤y^2)
    (hb : x+y≤3*k/2) : False := by
  have h₁ : 3*u^2=y^2 := by
    have he : k*(3*u^2-y^2)=0 := by
      calc
        _ = (x^2+y^2)*u^2-y^2*(u^2+v^2) := by rw [hw,hd]; ring
        _ = (x*u+y*v)*(x*u-y*v) := by ring
        _ = 0 := by rw [ho,zero_mul]
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hk.ne')
  have h₂ : 3*v^2=x^2 := by
    have he : k*(3*v^2-x^2)=0 := by
      calc
        _ = (x^2+y^2)*v^2-x^2*(u^2+v^2) := by rw [hw,hd]; ring
        _ = (x*u+y*v)*(y*v-x*u) := by ring
        _ = 0 := by rw [ho,zero_mul]
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hk.ne')
  have hx2 : 3*k/4≤x^2 := by linarith
  have hy2 : 3*k/4≤y^2 := by linarith
  have hp : 27*k^2/16≤(x*y)^2 := by
    have hm := congrArg (fun z : ℝ => k*z) hw
    nlinarith [mul_nonneg (sub_nonneg.mpr hx2) (sub_nonneg.mpr hy2)]
  have hxy : 5*k/4≤x*y := by
    by_contra! hn
    have h0 := mul_nonneg hx hy
    have hbad := mul_pos (sub_pos.mpr hn) (show 0<5*k/4+x*y by linarith)
    nlinarith
  have hsum : 11*k/2≤(x+y)^2 := by nlinarith
  have hs : (x+y)^2≤(3*k/2)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb)
      (show 0≤3*k/2+(x+y) by linarith)]
  have hbad := mul_pos hk (sub_pos.mpr hklt)
  nlinarith [hsum.trans hs,hbad]

/-- A short point of either actual side belongs to the uniquely owned
piece. Only the open germ is used; the full side need not belong. -/
theorem short_side {a : ℝ} (z q : Plane)
    (hz : z∈triangle a) (hq : q∈triangle a)
    (P U : Set Plane) (hU : IsOpen U) (hzU : z∈U)
    (hgerm : ∀ x∈U, x∈triangle a → x∈P) :
    ∃ t : ℝ, 0<t ∧ t≤1 ∧ edgePoint z q t∈P := by
  have hc : Continuous (fun t : ℝ => edgePoint z q t) := by
    unfold edgePoint
    fun_prop
  have hopen : IsOpen ((fun t : ℝ => edgePoint z q t) ⁻¹' U) := hU.preimage hc
  have hzero : (0:ℝ) ∈ ((fun t : ℝ => edgePoint z q t) ⁻¹' U) := by
    simpa [edgePoint] using hzU
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  let t := min (ε/2) (1/2)
  have ht : 0<t := lt_min (by linarith) (by norm_num)
  have htl : t≤1 := (min_le_right _ _).trans (by norm_num)
  have htε : t<ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htu : edgePoint z q t∈U := hball (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
    exact htε)
  have he : edgePoint z q t=(1-t) • z+t • q := by
    apply Prod.ext <;> dsimp [edgePoint] <;> ring
  have htr : edgePoint z q t∈triangle a := by
    rw [he]
    exact (convex_convexHull ℝ _) hz hq (sub_nonneg.mpr htl) ht.le (by ring)
  exact ⟨t,ht,htl,hgerm _ htu htr⟩

/-- Positive short rays in the piece force the full transformed side
directions into the positive quadrant if the corner maps to (0,0). -/
theorem side_nonnegative {a : ℝ} (z q : Plane)
    (hz : z∈triangle a) (hq : q∈triangle a)
    (P U : Set Plane) (f : RigidMotion)
    (hU : IsOpen U) (hzU : z∈U)
    (hgerm : ∀ x∈U, x∈triangle a → x∈P)
    (hfit : f.toEquiv '' P⊆square 1)
    (h0 : f.toEquiv z=(0,0)) :
    0≤(diff (f.toEquiv q) (f.toEquiv z)).1 ∧
    0≤(diff (f.toEquiv q) (f.toEquiv z)).2 := by
  obtain ⟨t,ht,_,hp⟩ := short_side z q hz hq P U hU hzU hgerm
  have he : diff (edgePoint z q t) z=combo (diff q z) (diff z z) t 0 := by
    apply Prod.ext <;> unfold diff combo edgePoint <;> ring
  have hf := rigid_combo f _ q z z t 0 he
  have hm := hfit ⟨_,hp,rfl⟩
  change 0≤(f.toEquiv (edgePoint z q t)).1 ∧
    (f.toEquiv (edgePoint z q t)).1≤1 ∧
    0≤(f.toEquiv (edgePoint z q t)).2 ∧
    (f.toEquiv (edgePoint z q t)).2≤1 at hm
  have hx := congrArg Prod.fst hf
  have hy := congrArg Prod.snd hf
  simp only [diff,combo,h0,Prod.fst,Prod.snd,sub_zero,sub_self,mul_zero,add_zero] at hx hy ⊢
  constructor
  · by_contra! hn
    nlinarith [mul_neg_of_pos_of_neg ht hn,hm.1]
  · by_contra! hn
    nlinarith [mul_neg_of_pos_of_neg ht hn,hm.2.2.1]

set_option maxHeartbeats 2000000 in
/-- Exclude the exceptional endpoint case using the same actual germ
and cone coefficients. No angles or direction sort enter this proof. -/
theorem endpoint_zero_impossible (P U : Set Plane) (i : Fin 3)
    (f : RigidMotion) (hP : P⊆triangle unitAreaSide)
    (hfit : f.toEquiv '' P⊆square 1) (hU : IsOpen U)
    (hzU : corner unitAreaSide i∈U)
    (hgerm : ∀ x∈U, x∈triangle unitAreaSide → x∈P)
    (h0 : f.toEquiv (corner unitAreaSide i)=(0,0))
    (h1 : (1,1)∈f.toEquiv '' P) : False := by
  let a := unitAreaSide
  let z := corner a i
  let p := corner a (i+1)
  let q := corner a (i+2)
  let e := diff (f.toEquiv p) (f.toEquiv z)
  let g := diff (f.toEquiv q) (f.toEquiv z)
  let k := a^2
  have hk : 0<k := lt_trans (by norm_num) normalized_side_sq_gt_two
  have hklt : k<22/9 := normalized_side_upper
  have hd := corner_directions a i
  change dot (diff p z) (diff p z)=k ∧ dot (diff q z) (diff q z)=k ∧
    2*dot (diff p z) (diff q z)=k at hd
  have he : dot e e=k := (rigid_dot f p p z).trans hd.1
  have hg : dot g g=k := (rigid_dot f q q z).trans hd.2.1
  have heg : 2*dot e g=k := by
    change 2*dot (diff (f.toEquiv p) (f.toEquiv z)) (diff (f.toEquiv q) (f.toEquiv z))=k
    rw [rigid_dot]
    exact hd.2.2
  have hne : 0≤e.1 ∧ 0≤e.2 :=
    side_nonnegative z p (corner_mem a i) (corner_mem a (i+1))
      P U f hU hzU hgerm hfit h0
  have hng : 0≤g.1 ∧ 0≤g.2 :=
    side_nonnegative z q (corner_mem a i) (corner_mem a (i+2))
      P U f hU hzU hgerm hfit h0
  obtain ⟨x,hx,hfx⟩ := h1
  obtain ⟨r,s,hr,hs,hrs,hcone⟩ := corner_cone a i (hP hx)
  have hcomb : diff (f.toEquiv x) (f.toEquiv z)=combo e g r s :=
    rigid_combo f x p q z r s hcone
  have hone : (1,1)=combo e g r s := by
    change diff (f.toEquiv x) (f.toEquiv (corner a i))=_ at hcomb
    rw [hfx,h0] at hcomb
    simpa [diff] using hcomb
  have hbound : (e.1+g.1)+(e.2+g.2)≤3*k/2 := by
    have hproj : (e.1+g.1)+(e.2+g.2)=(3*k/2)*(r+s) := by
      calc
        _ = dot (combo e g 1 1) (1,1) := by unfold dot combo; ring
        _ = dot (combo e g 1 1) (combo e g r s) := congrArg (dot (combo e g 1 1)) hone
        _ = r*dot e e+s*dot g g+(r+s)*dot e g := by unfold dot combo; ring
        _ = _ := by
          rw [he,hg]
          nlinarith [congrArg (fun t : ℝ => (r+s)*t) heg]
    rw [hproj]
    simpa using mul_le_mul_of_nonneg_left hrs (show 0≤3*k/2 by positivity)
  apply scalar_obstruction k (e.1+g.1) (e.2+g.2) (e.1-g.1) (e.2-g.2)
    hk hklt (add_nonneg hne.1 hng.1) (add_nonneg hne.2 hng.2)
  · unfold dot at he hg heg
    nlinarith
  · unfold dot at he hg heg
    nlinarith
  · unfold dot at he hg
    nlinarith
  · nlinarith [mul_nonneg hne.1 hng.1]
  · nlinarith [mul_nonneg hne.2 hng.2]
  · exact hbound

end
end PolygonDissection.TargetDiagonalEndpoint
end

section
-- Source: PolygonDissection/TargetTriangleSides.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.TargetSideSupport

/-! The three affine support constraints of the actual triangle.
Reuse the verified barycentric containment and convex_target_right.
No change to the exterior numbering. Draft. -/
namespace PolygonDissection.TargetTriangleSides
open Set GeometricSubdivision AffineSectorTransport CellOrientation
open ProblemStatement (triangle)
open TargetCornerGeometry TargetCornerOwnership TargetSideSupport
noncomputable section

def leftSlack (p : Plane) : ℝ := Real.sqrt 3*p.1-p.2
def rightSlack (a : ℝ) (p : Plane) : ℝ := Real.sqrt 3*(a-p.1)-p.2

theorem bary_mem (a : ℝ) (p : Plane) (h : Bary a p) : p∈triangle a := by
  obtain ⟨r,s,t,hr,hs,ht,hsum,hx,hy⟩ := h
  have hc : Convex ℝ (triangle a) := convex_convexHull ℝ _
  have h0 := corner_mem a (0 : Fin 3)
  have h1 := corner_mem a (1 : Fin 3)
  have h2 := corner_mem a (2 : Fin 3)
  change (0,0) ∈ triangle a at h0
  change (a,0) ∈ triangle a at h1
  change (a/2,height a) ∈ triangle a at h2
  by_cases hz : r+s=0
  · have hr0 : r=0 := by linarith
    have hs0 : s=0 := by linarith
    have ht1 : t=1 := by linarith
    have hp : p=(a/2,height a) := by
      apply Prod.ext <;> simp [hx,hy,hs0,ht1]
    rw [hp]
    exact h2
  · have hpos : 0<r+s := lt_of_le_of_ne (add_nonneg hr hs) (Ne.symm hz)
    have hdiv : r/(r+s)+s/(r+s)=1 := by
      rw [← add_div,div_self hz]
    have hbase := hc h0 h1 (div_nonneg hr hpos.le)
      (div_nonneg hs hpos.le) hdiv
    have hmix := hc hbase h2 (add_nonneg hr hs) ht (by linarith)
    have he : (r+s) • ((r/(r+s)) • ((0,0):Plane)+(s/(r+s)) • ((a,0):Plane))+
        t • ((a/2,height a):Plane)=p := by
      apply Prod.ext
      · change (r+s)*(r/(r+s)*0+s/(r+s)*a)+t*(a/2)=p.1
        rw [hx]
        field_simp [hz] <;> ring
      · change (r+s)*(r/(r+s)*0+s/(r+s)*0)+t*height a=p.2
        rw [hy]
        ring
    rwa [he] at hmix

theorem mem_iff_slacks (a : ℝ) (ha : 0<a) (p : Plane) :
    p∈triangle a ↔ 0≤p.2 ∧ 0≤leftSlack p ∧ 0≤rightSlack a p := by
  have hk : 0<Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  constructor
  · intro hp
    obtain ⟨r,s,t,hr,hs,ht,hsum,hx,hy⟩ := triangle_bary a hp
    refine ⟨?_,?_,?_⟩
    · rw [hy]
      exact mul_nonneg ht (height_pos ha).le
    · unfold leftSlack
      rw [hx,hy]
      unfold height
      nlinarith [mul_nonneg hk.le (mul_nonneg hs ha.le)]
    · unfold rightSlack
      rw [hx,hy]
      unfold height
      have he : a-(s*a+t*(a/2))=r*a+t*(a/2) := by
        nlinarith [congrArg (fun x : ℝ => x*a) hsum]
      rw [he]
      nlinarith [mul_nonneg hk.le (mul_nonneg hr ha.le)]
  · rintro ⟨hy,hl,hr⟩
    let k := Real.sqrt 3
    let r := rightSlack a p/(k*a)
    let s := leftSlack p/(k*a)
    let t := p.2/height a
    have hka : k*a≠0 := (mul_pos hk ha).ne'
    have hh := height_pos ha
    apply bary_mem
    refine ⟨r,s,t,div_nonneg hr (mul_nonneg hk.le ha.le),
      div_nonneg hl (mul_nonneg hk.le ha.le),div_nonneg hy hh.le,?_,?_,?_⟩
    · dsimp [r,s,t,rightSlack,leftSlack,height,k]
      field_simp [hk.ne',ha.ne'] <;> ring
    · dsimp [s,t,leftSlack,height,k]
      field_simp [hk.ne',ha.ne'] <;> ring
    · dsimp [t]
      exact (div_mul_cancel₀ _ hh.ne').symm

theorem triangle_closed (a : ℝ) (ha : 0<a) : IsClosed (triangle a) := by
  have he : triangle a={p | 0≤p.2 ∧ 0≤leftSlack p ∧ 0≤rightSlack a p} :=
    Set.ext (mem_iff_slacks a ha)
  rw [he]
  exact (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_const ((continuous_const.mul continuous_fst).sub continuous_snd)).inter
      (isClosed_le continuous_const ((continuous_const.mul
        (continuous_const.sub continuous_fst)).sub continuous_snd)))

theorem frontier_slack (a : ℝ) (ha : 0<a) (p : Plane)
    (hp : p∈frontier (triangle a)) :
    p.2=0 ∨ leftSlack p=0 ∨ rightSlack a p=0 := by
  rw [(triangle_closed a ha).frontier_eq] at hp
  have hm := (mem_iff_slacks a ha p).mp hp.1
  by_contra hn
  push_neg at hn
  let U : Set Plane := {x | 0<x.2 ∧ 0<leftSlack x ∧ 0<rightSlack a x}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_const ((continuous_const.mul continuous_fst).sub continuous_snd)).inter
        (isOpen_lt continuous_const ((continuous_const.mul
          (continuous_const.sub continuous_fst)).sub continuous_snd)))
  have hsub : U⊆triangle a := fun x hx =>
    (mem_iff_slacks a ha x).mpr ⟨hx.1.le,hx.2.1.le,hx.2.2.le⟩
  exact hp.2 (interior_maximal hsub hU
    ⟨lt_of_le_of_ne hm.1 hn.1.symm,lt_of_le_of_ne hm.2.1 hn.2.1.symm,
      lt_of_le_of_ne hm.2.2 hn.2.2.symm⟩)

theorem midpoint_side (a : ℝ) (ha : 0<a) (p q : Plane)
    (hp : p∈triangle a) (hq : q∈triangle a)
    (hm : edgePoint p q (1/2)∈frontier (triangle a)) :
    (p.2=0 ∧ q.2=0) ∨ (leftSlack p=0 ∧ leftSlack q=0) ∨
      (rightSlack a p=0 ∧ rightSlack a q=0) := by
  have h1 := (mem_iff_slacks a ha p).mp hp
  have h2 := (mem_iff_slacks a ha q).mp hq
  rcases frontier_slack a ha _ hm with h|h|h
  · left
    change p.2+(1/2:ℝ)*(q.2-p.2)=0 at h
    exact ⟨by linarith [h1.1,h2.1],by linarith [h1.1,h2.1]⟩
  · right; left
    have he : leftSlack (edgePoint p q (1/2))=(leftSlack p+leftSlack q)/2 := by
      unfold leftSlack edgePoint
      ring
    rw [he] at h
    exact ⟨by linarith [h1.2.1,h2.2.1],by linarith [h1.2.1,h2.2.1]⟩
  · right; right
    have he : rightSlack a (edgePoint p q (1/2))=
        (rightSlack a p+rightSlack a q)/2 := by
      unfold rightSlack edgePoint
      ring
    rw [he] at h
    exact ⟨by linarith [h1.2.2,h2.2.2],by linarith [h1.2.2,h2.2.2]⟩

/-- Clockwise travel on the three genuine sides. -/
def CWStep (a : ℝ) (p q : Plane) : Prop :=
    (p.2=0 ∧ q.2=0 ∧ q.1<p.1) ∨
    (leftSlack p=0 ∧ leftSlack q=0 ∧ p.1<q.1) ∨
    (rightSlack a p=0 ∧ rightSlack a q=0 ∧ p.1<q.1)

theorem clockwise (a : ℝ) (ha : 0<a) (p q : Plane) (hne : p≠q)
    (hs : (p.2=0 ∧ q.2=0) ∨ (leftSlack p=0 ∧ leftSlack q=0) ∨
      (rightSlack a p=0 ∧ rightSlack a q=0))
    (h : signedLine p q (a/2,height a/3)≤0) :
    CWStep a p q := by
  have hk : 0<Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hh := height_pos ha
  rcases hs with hs|hs|hs
  · left
    have hx : p.1≠q.1 := fun he => hne (Prod.ext he (hs.1.trans hs.2.symm))
    have he : signedLine p q (a/2,height a/3)=(q.1-p.1)*(height a/3) := by
      unfold signedLine det
      try dsimp only
      rw [hs.1,hs.2]
      ring
    rw [he] at h
    refine ⟨hs.1,hs.2,?_⟩
    by_contra! hn
    have hp : 0<q.1-p.1 := sub_pos.mpr (lt_of_le_of_ne hn hx)
    exact (not_lt_of_ge h) (mul_pos hp (by positivity))
  · right; left
    have hp : p.2=Real.sqrt 3*p.1 := by unfold leftSlack at hs; linarith [hs.1]
    have hq : q.2=Real.sqrt 3*q.1 := by unfold leftSlack at hs; linarith [hs.2]
    have hx : p.1≠q.1 := fun he => hne (Prod.ext he (by rw [hp,hq,he]))
    have he : signedLine p q (a/2,height a/3)=-(q.1-p.1)*(height a*2/3) := by
      unfold signedLine det
      try dsimp only
      rw [hp,hq]
      unfold height
      ring
    rw [he] at h
    refine ⟨hs.1,hs.2,?_⟩
    by_contra! hn
    have hp' : 0< -(q.1-p.1) := by
      have : q.1<p.1 := lt_of_le_of_ne hn hx.symm
      linarith
    exact (not_lt_of_ge h) (mul_pos hp' (by positivity))
  · right; right
    have hp : p.2=Real.sqrt 3*(a-p.1) := by unfold rightSlack at hs; linarith [hs.1]
    have hq : q.2=Real.sqrt 3*(a-q.1) := by unfold rightSlack at hs; linarith [hs.2]
    have hx : p.1≠q.1 := fun he => hne (Prod.ext he (by rw [hp,hq,he]))
    have he : signedLine p q (a/2,height a/3)=-(q.1-p.1)*(height a*2/3) := by
      unfold signedLine det
      try dsimp only
      rw [hp,hq]
      unfold height
      ring
    rw [he] at h
    refine ⟨hs.1,hs.2,?_⟩
    by_contra! hn
    have hp' : 0< -(q.1-p.1) := by
      have : q.1<p.1 := lt_of_le_of_ne hn hx.symm
      linarith
    exact (not_lt_of_ge h) (mul_pos hp' (by positivity))

theorem centroid_mem (a : ℝ) : (a/2,height a/3)∈triangle a := by
  apply bary_mem
  refine ⟨1/3,1/3,1/3,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_⟩ <;> dsimp <;> ring

open CellOwnerWitness CellFaceOrder DirectedCells CellIncidence
variable {A : Type*} [Fintype A] {n : Option A → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ}
  {Q : Option A → Set Plane}

/-- The triangle side direction is derived from the original exterior
germ exactly as for the already checked square. -/
theorem raw_triangle_clockwise
    (D : Data n v s Q) (V : Finset Plane) (a : ℝ) (ha : 0<a)
    (hb : ∀ i, frontier (Q i)= ⋃ j, ProblemStatement.edge (v i) j)
    (hex : ∀ i j t, t ∈ s i j ↔ 0≤t ∧ t≤1 ∧
      edgePoint (v i j) (v i (ProblemStatement.next j)) t∈V)
    (hfront : frontier (Q none)=frontier (triangle a))
    (hdis : Disjoint (triangle a) (interior (Q none)))
    (d : Occurrence n s) (ho : d.1=none) :
    CWStep a (D.start d) (D.finish d) := by
  have hf := cell_boundary V hb hex d
  rw [ho,hfront] at hf
  have hm := hf (directed_midpoint_mem D d)
  have hst := hf (endpoint_membership D V hex d).1.1
  have hfn := hf (endpoint_membership D V hex d).2.1
  rw [(triangle_closed a ha).frontier_eq] at hst hfn
  have hmem := hm
  rw [(triangle_closed a ha).frontier_eq] at hmem
  have hg := D.left_germ d.1 d.2
  change SideAt (Q d.1) (D.start d) (D.finish d)
    (edgePoint (D.start d) (D.finish d) (1/2)) true at hg
  rw [ho] at hg
  have hr := convex_target_right (triangle a) (Q none) (D.start d) (D.finish d)
    (a/2,height a/3) (convex_convexHull ℝ _) hdis hmem.1 (centroid_mem a) hg
  exact clockwise a ha _ _ (D.nondegenerate d.1 d.2)
    (midpoint_side a ha _ _ hst.1 hfn.1 hm) hr

end
end PolygonDissection.TargetTriangleSides
end

section
-- Source: PolygonDissection/InteriorScopeBands.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.InteriorScopeArrangement
-- import hoisted: import PolygonDissection.RayParityPlane

namespace PolygonDissection.InteriorScope
open Set ProblemStatement
noncomputable section

/-- The bands of a finite sweep, ordered from left to right. -/
private structure Band (B : Finset ℝ) (l r : ℝ) : Prop where
  left : l ∈ B
  right : r ∈ B
  lt : l < r
  gap : ∀ t ∈ B, ¬ (l < t ∧ t < r)

private theorem Band.same {B : Finset ℝ} {a b c d x : ℝ}
    (p : Band B a b) (q : Band B c d) (hp : x ∈ Ioo a b) (hq : x ∈ Ioo c d) :
    a = c ∧ b = d := by
  have L := p.gap _ q.left
  have R := p.gap _ q.right
  have L' := q.gap _ p.left
  have R' := q.gap _ p.right
  rcases hp with ⟨_,_⟩; rcases hq with ⟨_,_⟩
  exact ⟨le_antisymm (le_of_not_gt fun g => L' ⟨g,by linarith⟩) (le_of_not_gt fun g => L ⟨g,by linarith⟩),
    le_antisymm (le_of_not_gt fun g => R ⟨by linarith,g⟩) (le_of_not_gt fun g => R' ⟨by linarith,g⟩)⟩

private theorem Band.inside {B : Finset ℝ} {l r a b x : ℝ} (band : Band B l r)
    (ha : a ∈ B) (hb : b ∈ B) (hx : x ∈ Ioo l r) (hu : x ∈ uIcc a b) :
    Icc l r ⊆ uIcc a b := by
  have ga := band.gap _ ha
  have gb := band.gap _ hb
  rcases le_total a b with h | h
  · rw [uIcc_of_le h] at hu ⊢
    exact Icc_subset_Icc (le_of_not_gt fun g => ga ⟨g,hu.1.trans_lt hx.2⟩)
      (le_of_not_gt fun g => gb ⟨hx.1.trans_le hu.2,g⟩)
  · rw [uIcc_of_ge h] at hu ⊢
    exact Icc_subset_Icc (le_of_not_gt fun g => gb ⟨g,hu.1.trans_lt hx.2⟩)
      (le_of_not_gt fun g => ga ⟨hx.1.trans_le hu.2,g⟩)

private theorem band_at {B : Finset ℝ} {a b x : ℝ} (ha : a ∈ B) (hb : b ∈ B)
    (hx : x ∈ uIcc a b) (miss : x ∉ B) : ∃ l r, Band B l r ∧ x ∈ Ioo l r := by
  let left := B.filter (· ≤ x)
  let right := B.filter (x ≤ ·)
  have low : left.Nonempty := by
    rcases le_total a b with h | h
    · exact ⟨a,Finset.mem_filter.mpr ⟨ha, (uIcc_of_le h ▸ hx).1⟩⟩
    · exact ⟨b,Finset.mem_filter.mpr ⟨hb, (uIcc_of_ge h ▸ hx).1⟩⟩
  have high : right.Nonempty := by
    rcases le_total a b with h | h
    · exact ⟨b,Finset.mem_filter.mpr ⟨hb,(uIcc_of_le h ▸ hx).2⟩⟩
    · exact ⟨a,Finset.mem_filter.mpr ⟨ha,(uIcc_of_ge h ▸ hx).2⟩⟩
  let l := left.max' low
  let r := right.min' high
  have hl := Finset.mem_filter.mp (left.max'_mem low)
  have hr := Finset.mem_filter.mp (right.min'_mem high)
  have lx : l < x := lt_of_le_of_ne hl.2 (fun eq => miss (eq ▸ hl.1))
  have xr : x < r := lt_of_le_of_ne hr.2 (fun eq => miss (eq.symm ▸ hr.1))
  refine ⟨l,r,⟨hl.1,hr.1,lx.trans xr,?_⟩,lx,xr⟩
  intro t ht between
  rcases le_total t x with h | h
  · exact (not_le_of_gt between.1) (Finset.le_max' left t (Finset.mem_filter.mpr ⟨ht,h⟩))
  · exact (not_le_of_gt between.2) (Finset.min'_le right t (Finset.mem_filter.mpr ⟨ht,h⟩))

/-- This graph is independent of dissection data. Vertices may include
isolated points; different unordered edges meet only at their ends. -/
structure SegmentGraph (K : Set Plane) where
  verts : Finset Plane
  graph : SimpleGraph verts
  support : K = (verts : Set Plane) ∪
    ⋃ (p : verts) (q : verts) (_ : graph.Adj p q), segment ℝ (p : Plane) (q : Plane)
  proper : ∀ {p q : verts}, graph.Adj p q → ∀ {z : verts},
    (z : Plane) ∈ segment ℝ (p : Plane) (q : Plane) → z = p ∨ z = q
  embedded : ∀ {p q r s : verts}, graph.Adj p q → graph.Adj r s →
    ∀ x ∈ segment ℝ (p : Plane) (q : Plane) ∩ segment ℝ (r : Plane) (s : Plane),
    (p = r ∧ q = s) ∨ (p = s ∧ q = r) ∨
      ((x = p ∨ x = q) ∧ (x = r ∨ x = s))

private theorem shear_injective_segment (L : Plane →ₗ[ℝ] ℝ) {p q : Plane}
    (hne : p = q ∨ L p ≠ L q) : InjOn L (segment ℝ p q) := by
  rcases hne with rfl | h
  · simp
  · intro x hx y hy eq
    rw [segment_eq_image] at hx hy
    obtain ⟨s,_,rfl⟩ := hx
    obtain ⟨t,_,rfl⟩ := hy
    simp only [map_add,map_smul,smul_eq_mul] at eq
    have he : (s-t)*(L q-L p) = 0 := by linarith only [eq]
    rw [mul_eq_zero] at he
    rw [sub_eq_zero.mp (he.resolve_right (sub_ne_zero.mpr h.symm))]

private theorem image_interval (L : Plane →ₗ[ℝ] ℝ) (p q : Plane) :
    L '' segment ℝ p q = uIcc (L p) (L q) := by
  rw [← segment_eq_uIcc]
  exact image_segment ℝ L.toAffineMap p q

theorem segment_graph {n : ℕ} (a b : Fin n → Plane) :
    Nonempty (SegmentGraph (⋃ i, segment ℝ (a i) (b i))) := by
  classical
  let S (i : Fin n) := segment ℝ (a i) (b i)
  let N := {i : Fin n // a i ≠ b i}
  obtain ⟨c,hc⟩ := RayParityPlane.exists_nonvertical (fun i : N => a i)
    (fun i : N => b i) (fun i => i.property)
  let L : Plane →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + c • LinearMap.snd ℝ ℝ ℝ
  have inj (i) : InjOn L (S i) := shear_injective_segment L
    (by by_cases h : a i = b i; exact Or.inl h; exact Or.inr (hc ⟨i,h⟩))
  let J := {ij : Fin n × Fin n // (S ij.1 ∩ S ij.2).Nonempty}
  choose start stop clips using fun ij : J => segment_clip (a ij.val.1) (b ij.val.1)
    (S ij.val.2) (by rw [show S ij.val.2 = segment ℝ (a ij.val.2) (b ij.val.2) from rfl, segment_eq_image]; exact (isCompact_Icc.image (by fun_prop)).isClosed) (convex_segment ..) ij.property
  let B := Finset.univ.image (L ∘ a) ∪ Finset.univ.image (L ∘ b) ∪
    Finset.univ.image (L ∘ start) ∪ Finset.univ.image (L ∘ stop)
  have marks (i) : L (a i) ∈ B ∧ L (b i) ∈ B := by
    simp [B,Finset.mem_image,Function.comp_def]
  have ends (j : J) : L (start j) ∈ B ∧ L (stop j) ∈ B := by
    simp [B,Finset.mem_image,Function.comp_def]
  let Vset := ⋃ i, S i ∩ L ⁻¹' (B : Set ℝ)
  have fin : Vset.Finite := finite_iUnion fun i =>
    (B.finite_toSet.subset (image_subset_iff.mpr (fun _ h => h.2))).of_finite_image
      ((inj i).mono inter_subset_left)
  let V := fin.toFinset
  have marked {x : Plane} : x ∈ V ↔ (∃ i, x ∈ S i) ∧ L x ∈ B := by
    simp [V,Vset,mem_iUnion,exists_and_right]
  let up (p q : ↥V) := Band B (L p) (L q) ∧ ∃ i, (p : Plane) ∈ S i ∧ (q : Plane) ∈ S i
  let G : SimpleGraph ↥V := SimpleGraph.fromRel up
  have supportUp {p q : ↥V} (h : up p q) : ∃ i, segment ℝ (p : Plane) (q : Plane) ⊆ S i := by
    obtain ⟨i,hp,hq⟩ := h.2
    exact ⟨i,(convex_segment ..).segment_subset hp hq⟩
  have pick {i : Fin n} {t : ℝ} (ht : t ∈ B) (h : t ∈ L '' S i) :
      ∃ p : ↥V, (p : Plane) ∈ S i ∧ L p = t := by
    obtain ⟨x,hx,rfl⟩ := h
    exact ⟨⟨x,marked.mpr ⟨⟨i,hx⟩,ht⟩⟩,hx,rfl⟩
  have onEnds {p q : ↥V} (h : up p q) {x} (hx : x ∈ segment ℝ (p : Plane) (q : Plane))
      (cut : L x ∈ B) : x = p ∨ x = q := by
    obtain ⟨i,hs⟩ := supportUp h
    have val := image_interval L p q ▸ mem_image_of_mem L hx
    rw [uIcc_of_le h.1.lt.le] at val
    have gap := h.1.gap _ cut
    have eq : L x = L p ∨ L x = L q := by
      by_cases e : L x = L p
      · exact Or.inl e
      · exact Or.inr (le_antisymm val.2 (le_of_not_gt fun g => gap ⟨lt_of_le_of_ne val.1 (Ne.symm e),g⟩))
    exact eq.imp (inj i (hs hx) (hs (left_mem_segment ..))) (inj i (hs hx) (hs (right_mem_segment ..)))
  have crossing {p q r s : ↥V} (h : up p q) (k : up r s) {x}
      (hx : x ∈ segment ℝ (p : Plane) (q : Plane)) (hy : x ∈ segment ℝ (r : Plane) (s : Plane))
      (uncut : L x ∉ B) : p = r ∧ q = s := by
    have inner {u v : ↥V} (H : up u v) (mem : x ∈ segment ℝ (u : Plane) v) :
        L x ∈ Ioo (L u) (L v) := by
      have inc := image_interval L u v ▸ mem_image_of_mem L mem
      rw [uIcc_of_le H.1.lt.le] at inc
      exact ⟨lt_of_le_of_ne inc.1 (fun e => uncut (e ▸ H.1.left)),
        lt_of_le_of_ne inc.2 (fun e => uncut (e.symm ▸ H.1.right))⟩
    obtain ⟨el,er⟩ := h.1.same k.1 (inner h hx) (inner k hy)
    obtain ⟨i,hi⟩ := supportUp h
    obtain ⟨j,hj⟩ := supportUp k
    let pair : J := ⟨(i,j),x,hi hx,hj hy⟩
    have eq : L '' (S i ∩ S j) = uIcc (L (start pair)) (L (stop pair)) := by
      rw [clips pair,image_interval]
    have inc := h.1.inside (ends pair).1 (ends pair).2 (inner h hx)
      (eq ▸ mem_image_of_mem L (show x ∈ S i ∩ S j from ⟨hi hx,hj hy⟩))
    have ident {v w : ↥V} (vi : (v : Plane) ∈ S i) (wj : (w : Plane) ∈ S j)
        (vv : L v = L w) (band : L v ∈ Icc (L p) (L q)) : v = w := by
      obtain ⟨z,hz,ze⟩ := (eq.symm ▸ inc band : L v ∈ L '' (S i ∩ S j))
      exact Subtype.ext ((inj i vi hz.1 ze.symm).trans (inj j hz.2 wj (ze.trans vv)))
    exact ⟨ident (hi (left_mem_segment ..)) (hj (left_mem_segment ..)) el ⟨le_rfl,h.1.lt.le⟩,
      ident (hi (right_mem_segment ..)) (hj (right_mem_segment ..)) er ⟨h.1.lt.le,le_rfl⟩⟩
  refine ⟨⟨V,G,?_,?_,?_⟩⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      by_cases ht : L x ∈ B
      · exact Or.inl (marked.mpr ⟨⟨i,hi⟩,ht⟩)
      right
      have val := image_interval L (a i) (b i) ▸ mem_image_of_mem L hi
      obtain ⟨l,r,band,hrange⟩ := band_at (marks i).1 (marks i).2 val ht
      have inc := band.inside (marks i).1 (marks i).2 hrange val
      rw [← image_interval] at inc
      obtain ⟨p,hp,lp⟩ := pick band.left (inc ⟨le_rfl,band.lt.le⟩)
      obtain ⟨q,hq,lq⟩ := pick band.right (inc ⟨band.lt.le,le_rfl⟩)
      have hu : up p q := ⟨lp.symm ▸ lq.symm ▸ band,i,hp,hq⟩
      have adj : G.Adj p q := ⟨fun eq => hu.1.lt.ne (congrArg (fun z : ↥V => L z) eq), Or.inl hu⟩
      have mem : L x ∈ L '' segment ℝ (p : Plane) q := by
        rw [image_interval,lp,lq,uIcc_of_le band.lt.le]; exact ⟨hrange.1.le,hrange.2.le⟩
      obtain ⟨z,hz,ze⟩ := mem
      have zx := inj i ((convex_segment ..).segment_subset hp hq hz) hi ze
      exact mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨adj,zx ▸ hz⟩⟩⟩
    · rintro (hv | h)
      · exact mem_iUnion.mpr (marked.mp hv).1
      obtain ⟨p,h⟩ := mem_iUnion.mp h
      obtain ⟨q,h⟩ := mem_iUnion.mp h
      obtain ⟨adj,hx⟩ := mem_iUnion.mp h
      rcases adj.2 with pq | qp
      · obtain ⟨i,hs⟩ := supportUp pq; exact mem_iUnion.mpr ⟨i,hs hx⟩
      · obtain ⟨i,hs⟩ := supportUp qp; exact mem_iUnion.mpr ⟨i,hs (segment_symm ℝ (p : Plane) (q : Plane) ▸ hx)⟩
  · intro p q adj z hz
    have cut := (marked.mp z.property).2
    rcases adj.2 with pq | qp
    · exact (onEnds pq hz cut).imp Subtype.ext Subtype.ext
    · exact ((onEnds qp (segment_symm ℝ (p : Plane) (q : Plane) ▸ hz) cut).imp Subtype.ext Subtype.ext).symm
  · intro p q r s adj other x hx
    by_cases cut : L x ∈ B
    · have either {p q : ↥V} (h : G.Adj p q) (hz : x ∈ segment ℝ (p : Plane) q) :
          x = p ∨ x = q := by
        rcases h.2 with up | down
        · exact onEnds up hz cut
        · exact (onEnds down (segment_symm ℝ (p : Plane) (q : Plane) ▸ hz) cut).symm
      exact Or.inr (Or.inr ⟨either adj hx.1,either other hx.2⟩)
    · rcases adj.2 with pq | qp <;> rcases other.2 with rs | sr
      · exact Or.inl (crossing pq rs hx.1 hx.2 cut)
      · exact Or.inr (Or.inl (crossing pq sr hx.1 (segment_symm ℝ (r : Plane) (s : Plane) ▸ hx.2) cut))
      · exact Or.inr (Or.inl (crossing qp rs (segment_symm ℝ (p : Plane) (q : Plane) ▸ hx.1) hx.2 cut).symm)
      · exact Or.inl (crossing qp sr (segment_symm ℝ (p : Plane) (q : Plane) ▸ hx.1) (segment_symm ℝ (r : Plane) (s : Plane) ▸ hx.2) cut).symm

end
end PolygonDissection.InteriorScope

#print axioms PolygonDissection.InteriorScope.segment_graph
end

section
-- Source: PolygonDissection/InteriorScopeCircuit.lean
-- import hoisted: import PolygonDissection.InteriorScopeCycle

namespace PolygonDissection.InteriorScope
open ProblemStatement

/-- Stop a walk with no immediate reversal at its first repeated vertex. -/
theorem finite_circuit {V : Type*} [Finite V] (G : SimpleGraph V) (start : V)
    (forward : ∀ p skip, ∃ q, G.Adj p q ∧ q ≠ skip) :
    ∃ n, 3 ≤ n ∧ ∃ w : Fin n → V, Function.Injective w ∧ ∀ i, G.Adj (w i) (w (next i)) := by
  classical
  choose succ step fresh using forward
  let state : ℕ → V × V := Nat.rec (start,succ start start)
    (fun _ e => (e.2,succ e.2 e.1))
  let v (n : ℕ) := (state n).1
  have adj (n : ℕ) : G.Adj (v n) (v (n+1)) := by
    cases n with
    | zero => exact step _ _
    | succ n => exact step _ _
  have back (n : ℕ) : v (n+2) ≠ v n := fresh _ _
  have repeatAt : ∃ t : ℕ, ∃ s < t, v s = v t := by
    obtain ⟨i,j,h,e⟩ := Finite.exists_ne_map_eq_of_infinite v
    rcases lt_or_gt_of_ne h with h | h
    · exact ⟨j,i,h,e⟩
    · exact ⟨i,j,h,e.symm⟩
  let t := Nat.find repeatAt
  obtain ⟨s,hst,eq⟩ := Nat.find_spec repeatAt
  change s < t at hst
  change v s = v t at eq
  have uniq {a b : ℕ} (ha : a < t) (hb : b < t) (e : v a = v b) : a = b := by
    rcases lt_trichotomy a b with h | h | h
    · exact False.elim (Nat.find_min repeatAt hb ⟨a,h,e⟩)
    · exact h
    · exact False.elim (Nat.find_min repeatAt ha ⟨b,h,e.symm⟩)
  let n := t-s
  have hn : 3 ≤ n := by
    have h1 : t ≠ s+1 := fun e => (adj s).ne (e ▸ eq)
    have h2 : t ≠ s+2 := fun e => back s (e ▸ eq.symm)
    dsimp [n]; omega
  let w (i : Fin n) := v (s+i.val)
  refine ⟨n,hn,w,?_,?_⟩
  · intro i j e
    have hi := i.isLt; have hj := j.isLt
    dsimp [n] at hi hj
    exact Fin.ext (Nat.add_left_cancel (uniq (by omega) (by omega) e))
  · intro i
    have hi := i.isLt
    by_cases h : i.val+1 < n
    · change G.Adj (v (s+i.val)) (v (s+(i.val+1)%n))
      rw [Nat.mod_eq_of_lt h,← Nat.add_assoc]; exact adj _
    · have e : i.val+1 = n := by omega
      change G.Adj (v (s+i.val)) (v (s+(i.val+1)%n))
      rw [e,Nat.mod_self,Nat.add_zero,eq]
      have last : t = s+i.val+1 := by dsimp [n] at e; omega
      rw [last]; exact adj _

end PolygonDissection.InteriorScope
#print axioms PolygonDissection.InteriorScope.finite_circuit
end

section
-- Source: PolygonDissection/LeafCornerOccurrences.lean
-- import hoisted: import PolygonDissection.LeafRawBridge

/-! Intrinsic corners on the same directed subdivision witness.
The subtype is not a second subdivision or a new numbering. -/
namespace PolygonDissection.LeafCornerOccurrences
open Set ProblemStatement LeafRigidCorners LeafRawBridge
open CellOwnerWitness CellFaceOrder DirectedCells GeometricSubdivision
noncomputable section

variable {A : Type*} {n : A → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : A → Set Plane}
variable (D : Data n v s Q)

abbrev Corner := {d : Occurrence n s // trueCorner (Q d.1) (D.start d)}

theorem corner_occurrence (V : Finset Plane)
    (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
      (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
      (x = v i l ∨ x = v i (ProblemStatement.next l)))
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V)
    (i : A) (p : Plane) (hp : trueCorner (Q i) p) :
    ∃! d : Occurrence n s, d.1 = i ∧ D.start d = p := by
  obtain ⟨k,hk⟩ := trueCorner_is_raw_vertex (Q i) (v i)
    (hn i) (hv i) (hb i) (hs i) p hp
  have hpV : p ∈ V := hk ▸ hvmem i k
  obtain ⟨d,hd,he⟩ := CellIncidence.incident_owner D V hb hex hvmem i p hpV hp.1
  refine ⟨d,⟨hd,he⟩,?_⟩
  intro b h
  exact raw_owner_start_injective D b d (h.1.trans hd.symm) (h.2.trans he.symm)

theorem corner_point_injective :
    Function.Injective (fun d : Corner D => (d.val.1,D.start d.val)) := by
  intro a b h
  apply Subtype.ext
  exact raw_owner_start_injective D a.val b.val
    (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Coordinate representation, with the owner retained even when distinct
pieces have a corner at the same point. -/
abbrev IntrinsicCorner (Q : A → Set Plane) :=
  {ip : A × Plane // trueCorner (Q ip.1) ip.2}

def cornerCoordinates (d : Corner D) : IntrinsicCorner Q :=
  ⟨(d.val.1,D.start d.val),d.property⟩

theorem cornerCoordinates_bijective (V : Finset Plane)
    (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
      (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
      (x = v i l ∨ x = v i (ProblemStatement.next l)))
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V) :
    Function.Bijective (cornerCoordinates D) := by
  constructor
  · intro a b h
    exact corner_point_injective D (congrArg Subtype.val h)
  · rintro ⟨⟨i,p⟩,hp⟩
    obtain ⟨d,⟨hd,he⟩,_⟩ := corner_occurrence D V hn hv hb hs hex hvmem i p hp
    have hcorner : trueCorner (Q d.1) (D.start d) := by
      rw [hd,he]
      exact hp
    refine ⟨⟨d,hcorner⟩,?_⟩
    apply Subtype.ext
    exact Prod.ext hd he

end
end PolygonDissection.LeafCornerOccurrences
end

section
-- Source: PolygonDissection/LeafRigidOrientation.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.LeafRawBridge
-- import hoisted: import PolygonDissection.CellOrientation

/-! Derive the orientation of the actual RigidMotion from its existing
distance axiom and the verified interpolation law. No new orientation
assumption on a dissection; no complex angle API needed here. -/
namespace PolygonDissection.LeafRigidOrientation
open Set ProblemStatement ProblemNormalization LeafRigidCorners LeafRawBridge
open AffineSectorTransport hiding Plane
open CellOrientation GeometricSubdivision
noncomputable section

def colX (f : RigidMotion) : Plane := f.toEquiv (1,0) - f.toEquiv (0,0)
def colY (f : RigidMotion) : Plane := f.toEquiv (0,1) - f.toEquiv (0,0)
def orientation (f : RigidMotion) : ℝ := det (colX f) (colY f)

theorem coordinate_affine (f : RigidMotion) (p : Plane) :
    f.toEquiv p = affine (f.toEquiv (0,0)) (colX f) (colY f) p := by
  have hx : (2*p.1,0) = mix (0,0) (1,0) (2*p.1) := by
    apply Prod.ext <;> simp [mix]
  have hy : (0,2*p.2) = mix (0,0) (0,1) (2*p.2) := by
    apply Prod.ext <;> simp [mix]
  have hp : p = mix (2*p.1,0) (0,2*p.2) (1/2) := by
    apply Prod.ext <;> dsimp [mix] <;> ring
  have h := rigid_preserves_mix f (2*p.1,0) (0,2*p.2) (1/2)
  rw [← hp] at h
  have hx' := rigid_preserves_mix f (0,0) (1,0) (2*p.1)
  have hy' := rigid_preserves_mix f (0,0) (0,1) (2*p.2)
  rw [← hx] at hx'
  rw [← hy] at hy'
  rw [hx',hy'] at h
  apply Prod.ext
  · have he := congrArg Prod.fst h
    dsimp [mix,affine,colX,colY] at he ⊢
    linarith only [he]
  · have he := congrArg Prod.snd h
    dsimp [mix,affine,colX,colY] at he ⊢
    linarith only [he]

theorem orthonormal (f : RigidMotion) :
    (colX f).1^2 + (colX f).2^2 = 1 ∧
    (colY f).1^2 + (colY f).2^2 = 1 ∧
    (colX f).1*(colY f).1 + (colX f).2*(colY f).2 = 0 := by
  have hx := f.preserves (1,0) (0,0)
  have hy := f.preserves (0,1) (0,0)
  have hd := f.preserves (1,0) (0,1)
  norm_num [sqDist] at hx hy hd
  dsimp [colX,colY]
  refine ⟨?_,?_,?_⟩
  · nlinarith only [hx]
  · nlinarith only [hy]
  · nlinarith only [hx,hy,hd]

theorem orientation_sq (f : RigidMotion) : orientation f ^ 2 = 1 := by
  obtain ⟨hx,hy,hxy⟩ := orthonormal f
  unfold orientation det
  calc
    _ = ((colX f).1^2+(colX f).2^2)*((colY f).1^2+(colY f).2^2) -
        ((colX f).1*(colY f).1+(colX f).2*(colY f).2)^2 := by ring
    _ = 1 := by rw [hx,hy,hxy]; norm_num

theorem orientation_cases (f : RigidMotion) :
    orientation f = 1 ∨ orientation f = -1 := by
  have h := orientation_sq f
  have he : (orientation f-1)*(orientation f+1) = 0 := by nlinarith
  rcases mul_eq_zero.mp he with h | h
  · left; linarith
  · right; linarith

theorem signedLine_image (f : RigidMotion) (a b z : Plane) :
    signedLine (f.toEquiv a) (f.toEquiv b) (f.toEquiv z) =
      orientation f * signedLine a b z := by
  rw [coordinate_affine f a,coordinate_affine f b,coordinate_affine f z]
  unfold signedLine orientation det affine
  ring

theorem sideAt_image (f : RigidMotion) (P : Set Plane)
    (a b p : Plane) (h : SideAt P a b p true) :
    SideAt (f.toEquiv '' P) (f.toEquiv a) (f.toEquiv b) (f.toEquiv p)
      (decide (orientation f = 1)) := by
  classical
  let H := scaleHomeomorph f.toEquiv 1 one_ne_zero (rigid_scale f)
  obtain ⟨U,hU,hp,hside⟩ := h
  refine ⟨H '' U,H.isOpenMap U hU,⟨p,hp,rfl⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  change H z ∈ interior (H '' P) ↔ _
  rw [← H.image_interior,H.injective.mem_set_image]
  change z ∈ interior P ↔
    (if decide (orientation f = 1) then
      0 < signedLine (f.toEquiv a) (f.toEquiv b) (f.toEquiv z)
      else signedLine (f.toEquiv a) (f.toEquiv b) (f.toEquiv z) < 0)
  rw [signedLine_image]
  rcases orientation_cases f with he | he
  · simpa [he,show (-1 : ℝ) ≠ 1 by norm_num] using hside z hz
  · simpa [he,show (-1 : ℝ) ≠ 1 by norm_num] using hside z hz

/-- At a common strict sample, an interior-left oriented segment
cannot have an orientation inconsistent with the determinant.
This consumes the old SideAt predicate, not a new orientation witness. -/
theorem matching_orientation (f : RigidMotion) (P : Set Plane)
    (a b : Plane) (t : ℝ) (hne : a ≠ b)
    (hP : SideAt P a b (edgePoint a b t) true)
    (hQ : SideAt (f.toEquiv '' P) (f.toEquiv a) (f.toEquiv b)
      (f.toEquiv (edgePoint a b t)) true) :
    orientation f = 1 := by
  have h := sideAt_image f P a b (edgePoint a b t) hP
  have hp : f.toEquiv (edgePoint a b t) =
      edgePoint (f.toEquiv a) (f.toEquiv b) t := by
    simp only [← LeafRawBridge.mix_eq_edgePoint,rigid_preserves_mix]
  rw [hp] at h hQ
  have hh := sideAt_unique _ _ _ t
    (fun he => hne (f.toEquiv.injective he)) _ _ h hQ
  exact of_decide_eq_true hh

/-- Positive rescaling of a ray preserves the exact local side
predicate at any common sample point. -/
theorem sideAt_scale (P : Set Plane) (a b c z : Plane)
    (k : ℝ) (hk : 0 < k)
    (hx : c.1-a.1 = k*(b.1-a.1))
    (hy : c.2-a.2 = k*(b.2-a.2))
    (l : Bool) (h : SideAt P a b z l) : SideAt P a c z l := by
  obtain ⟨U,hU,hz,hs⟩ := h
  refine ⟨U,hU,hz,?_⟩
  intro w hw
  have he : signedLine a c w = k*signedLine a b w := by
    unfold signedLine det
    try dsimp only
    rw [hx,hy]
    ring
  rw [he]
  cases l
  · exact (hs w hw).trans (mul_neg_iff_pos_left hk).symm
  · exact (hs w hw).trans (mul_pos_iff_of_pos_left hk).symm

/-- Compare an actual source outgoing segment with either target ray.
The target ray can have a different length and subdivision. Its
outward side bit is true for outgoing and false for reversed incoming. -/
theorem matched_ray_orientation (f : RigidMotion) (P Q : Set Plane)
    (hPQ : f.toEquiv '' P = Q) (a b c : Plane)
    (hne : a ≠ b) (k : ℝ) (hk : 0 < k)
    (hx : c.1-(f.toEquiv a).1 = k*((f.toEquiv b).1-(f.toEquiv a).1))
    (hy : c.2-(f.toEquiv a).2 = k*((f.toEquiv b).2-(f.toEquiv a).2))
    (hP : ∀ t : ℝ, 0 < t → t < 1 →
      SideAt P a b (edgePoint a b t) true)
    (l : Bool)
    (hQ : ∀ t : ℝ, 0 < t → t < 1 →
      SideAt Q (f.toEquiv a) c (edgePoint (f.toEquiv a) c t) l) :
    decide (orientation f = 1) = l := by
  classical
  let t := min 1 k / 2
  have ht : 0 < t := half_pos (lt_min zero_lt_one hk)
  have ht1 : t < 1 := by
    have hh := min_le_left (1:ℝ) k
    dsimp [t]
    linarith
  have htk : t < k := by
    have hh := min_le_right (1:ℝ) k
    dsimp [t]
    linarith
  have hu : 0 < t/k := div_pos ht hk
  have hu1 : t/k < 1 := (div_lt_one hk).mpr htk
  have hpoint : f.toEquiv (edgePoint a b t) =
      edgePoint (f.toEquiv a) c (t/k) := by
    rw [← mix_eq_edgePoint,rigid_preserves_mix,mix_eq_edgePoint]
    apply Prod.ext
    · dsimp [edgePoint]
      rw [hx]
      field_simp [hk.ne'] <;> ring
    · dsimp [edgePoint]
      rw [hy]
      field_simp [hk.ne'] <;> ring
  have hs := sideAt_image f P a b (edgePoint a b t) (hP t ht ht1)
  rw [hPQ,hpoint] at hs
  have hs' := sideAt_scale Q (f.toEquiv a) (f.toEquiv b) c _
    k hk hx hy _ hs
  have hc : f.toEquiv a ≠ c := by
    intro h
    have h0 : f.toEquiv a = f.toEquiv b := by
      apply Prod.ext
      · rw [← h] at hx
        have hh : k*((f.toEquiv b).1-(f.toEquiv a).1)=0 := by linarith only [hx]
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hk.ne')).symm
      · rw [← h] at hy
        have hh : k*((f.toEquiv b).2-(f.toEquiv a).2)=0 := by linarith only [hy]
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hk.ne')).symm
    exact hne (f.toEquiv.injective h0)
  exact sideAt_unique Q _ _ (t/k) hc _ _ hs' (hQ _ hu hu1)

end
end PolygonDissection.LeafRigidOrientation
end

section
-- Source: PolygonDissection/Research/Filling/Chambers.lean
-- import hoisted: import PolygonDissection.InteriorScopeArrangement

/-! # From a finite cover of a boundary to actual segments -/
namespace PolygonDissection.Research.Filling
open Set ProblemStatement InteriorScope
open scoped Classical Topology
noncomputable section

variable {A F H G U V : Set Plane} {x y p : Plane}

/-- A finite segment cover permits gaps, missing points and isolated
points. There is no closedness condition on the set being covered. -/
def SegmentCover (S : Set Plane) : Prop :=
  ∃ n : ℕ, ∃ a b : Fin n → Plane, S ⊆ ⋃ i, segment ℝ (a i) (b i)

theorem SegmentCover.mono (b : SegmentCover A) (sub : F ⊆ A) : SegmentCover F := by
  obtain ⟨n,a,b,h⟩ := b
  exact ⟨n,a,b,sub.trans h⟩

theorem of_boundary (b : PolygonalBoundary A) : SegmentCover (frontier A) := by
  obtain ⟨n,a,b,h⟩ := b
  exact ⟨n,a,b,h.subset⟩

theorem line_coord (a b : Plane) :
    ∃ l : Plane →L[ℝ] ℝ, Function.Surjective l ∧ ∀ z ∈ segment ℝ a b, l z = l a := by
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  obtain ⟨l,s,e⟩ : ∃ l : Plane →L[ℝ] ℝ, Function.Surjective l ∧ l a = l b := by
    by_cases h : a.1 = b.1
    · exact ⟨X,fun t => ⟨(t,0),rfl⟩,h⟩
    let m := (a.2-b.2)/(a.1-b.1)
    refine ⟨Y-m • X,fun t => ⟨(0,t),?_⟩,?_⟩
    · change t-m*0=t; ring
    change a.2-m*a.1=b.2-m*b.1
    dsimp [m]
    field_simp [sub_ne_zero.mpr h]
    ring
  refine ⟨l,s,?_⟩
  rintro z ⟨u,v,_,_,h,rfl⟩
  rw [map_add,map_smul,map_smul,← e,← add_smul,h,one_smul]


/-- The open cells of the supporting lines suffice up to closure.
Use them both for the interior and for the exterior, which can be
unbounded. -/
theorem chambers (op : IsOpen U) (b : SegmentCover (frontier U)) :
    ∃ C : Set (Set Plane), C.Finite ∧ (∀ V ∈ C, Convex ℝ V ∧ V ⊆ U) ∧
      closure U = ⋃ V : C, closure V.val := by
  obtain ⟨n,a,b,bd⟩ := b
  choose l onto line using fun i => line_coord (a i) (b i)
  let side (i : Fin n) (s : Bool) : Set Plane :=
    if s then {x | l i x < l i (a i)} else {x | l i (a i) < l i x}
  let cell (s : Fin n → Bool) := ⋂ i, side i (s i)
  have cv (s) : Convex ℝ (cell s) := by
    apply convex_iInter
    intro i
    unfold side
    split
    · exact convex_halfSpace_lt (l i).toLinearMap.isLinear _
    exact convex_halfSpace_gt (l i).toLinearMap.isLinear _
  let C := {V ∈ range cell | V ⊆ U}
  have fin : C.Finite := (finite_range cell).subset fun _ h => h.1
  refine ⟨C,fin,?_,?_⟩
  · rintro _ ⟨⟨s,rfl⟩,t⟩
    exact ⟨cv s,t⟩
  let D := ⋂ i, l i ⁻¹' ({l i (a i)} : Set ℝ)ᶜ
  have dense : Dense D := by
    apply dense_iInter_of_isOpen (fun i => isClosed_singleton.isOpen_compl.preimage
      (l i).continuous)
    exact fun i => (dense_compl_singleton _).preimage ((l i).isOpenMap (onto i))
  letI := fin.fintype
  rw [← closure_iUnion_of_finite]
  apply Subset.antisymm _ (closure_mono (iUnion_subset fun v => v.property.2))
  apply closure_minimal _ isClosed_closure
  apply (dense.open_subset_closure_inter op).trans
  apply closure_mono
  rintro z ⟨hz,off⟩
  let s := fun i => decide (l i z < l i (a i))
  have m : z ∈ cell s := by
    apply mem_iInter.mpr
    intro i
    have ne : l i z ≠ l i (a i) := mem_iInter.mp off i
    rcases lt_or_gt_of_ne ne with h | h <;> simp [side,s,h,not_lt_of_gt h]
  have dis : Disjoint (cell s) (frontier Uᶜ) := by
    rw [frontier_compl,Set.disjoint_left]
    intro y hy t
    obtain ⟨i,e⟩ := mem_iUnion.mp (bd t)
    have q := mem_iInter.mp hy i
    cases h : s i <;> simp [side,h,line i _ e] at q
  have sub := (RegularClosedFromSectors.side_dichotomy Uᶜ _ op.isClosed_compl
    (cv s).isPreconnected dis).resolve_left (fun a => interior_subset (a m) hz)
  rw [compl_compl] at sub
  exact mem_iUnion.mpr ⟨⟨_,⟨s,rfl⟩,sub⟩,m⟩

/-- For a regular closed set, mere containment of the frontier in
a finite union of segments implies equality with such a union. -/
theorem SegmentCover.polygonal (b : SegmentCover (frontier A)) (reg : core A = A) :
    PolygonalBoundary A := by
  obtain ⟨I,fi,ci,inside⟩ := chambers isOpen_interior (b.mono frontier_interior_subset)
  have cl : IsClosed A := reg ▸ (show IsClosed (core A) from isClosed_closure)
  obtain ⟨O,fo,co,outside⟩ := chambers cl.isOpen_compl (by rwa [frontier_compl])
  have e : frontier A = (⋃ z : I, closure z.val) ∩ (⋃ z : O, closure z.val) := by
    rw [← inside,← outside,frontier_eq_closure_inter_closure,cl.closure_eq]
    exact congrArg (· ∩ closure Aᶜ) reg.symm
  obtain ⟨n,p,q,h⟩ := b
  letI := fi.fintype
  letI := fo.fintype
  let part (t : Fin n × I × O) :=
    segment ℝ (p t.1) (q t.1) ∩ (closure t.2.1.val ∩ closure t.2.2.val)
  let J := {t : Fin n × I × O // (part t).Nonempty}
  have cut : frontier A = ⋃ j : J, part j := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨i,m⟩ := mem_iUnion.mp (h hz)
      obtain ⟨x,u⟩ := mem_iUnion.mp (e.subset hz).1
      obtain ⟨y,v⟩ := mem_iUnion.mp (e.subset hz).2
      have w : z ∈ part (i,x,y) := ⟨m,u,v⟩
      exact mem_iUnion.mpr ⟨⟨_,z,w⟩,w⟩
    exact iUnion_subset fun j z hz => e.symm.subset
      ⟨mem_iUnion.mpr ⟨j.val.2.1,hz.2.1⟩,mem_iUnion.mpr ⟨j.val.2.2,hz.2.2⟩⟩
  have clip (j : J) : ∃ x y, part j = segment ℝ x y :=
    segment_clip _ _ _ (isClosed_closure.inter isClosed_closure)
      ((ci _ j.val.2.1.property).1.closure.inter
        (co _ j.val.2.2.property).1.closure) j.property
  choose a d eq using clip
  let g := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J,a ∘ g,d ∘ g,?_⟩
  rw [cut]
  simp_rw [eq]
  exact (g.surjective.iUnion_comp (fun j => segment ℝ (a j) (d j))).symm

theorem regular_closure (op : IsOpen U) : core (closure U) = closure U :=
  (core_subset isClosed_closure).antisymm
    (closure_mono (interior_maximal subset_closure op))

theorem SegmentCover.polygonal_closure (b : SegmentCover (frontier U)) (op : IsOpen U) :
    PolygonalBoundary (closure U) :=
  (b.mono frontier_closure_subset).polygonal (regular_closure op)

theorem SegmentCover.polygonal_core (b : SegmentCover (frontier A)) :
    PolygonalBoundary (core A) :=
  (b.mono frontier_interior_subset).polygonal_closure isOpen_interior

end
end PolygonDissection.Research.Filling
end

section
-- Source: PolygonDissection/RigidRayAction.lean
-- import hoisted: import PolygonDissection.TargetDiagonalEndpoint
-- import hoisted: import PolygonDissection.DirectedAngle

/-! The actual RigidMotion acts on difference vectors by a unit
complex multiplier, with or without conjugation. Use the already
verified affine combination and polarization lemmas. Draft. -/
namespace PolygonDissection.RigidRayAction
open ProblemStatement TargetAcuteCone TargetDiagonalEndpoint DirectedAngle
open scoped ComplexConjugate
noncomputable section

def displacement (x p : Plane) : ℂ := ⟨x.1-p.1,x.2-p.2⟩

/-- Orthogonal columns of unit length differ by a signed quarter turn. -/
theorem columns (a b c d : ℝ)
    (hu : a^2+b^2=1) (hv : c^2+d^2=1) (ho : a*c+b*d=0) :
    (c = -b ∧ d = a) ∨ (c = b ∧ d = -a) := by
  let e := a*d-b*c
  have he : e^2=1 := by
    calc
      e^2 = (a^2+b^2)*(c^2+d^2)-(a*c+b*d)^2 := by dsimp [e]; ring
      _ = 1 := by rw [hu,hv,ho]; norm_num
  have hc : c = -e*b := by
    calc
      c = c*(a^2+b^2) := by rw [hu,mul_one]
      _ = a*(a*c+b*d)-b*e := by dsimp [e]; ring
      _ = -e*b := by rw [ho]; ring
  have hd : d = e*a := by
    calc
      d = d*(a^2+b^2) := by rw [hu,mul_one]
      _ = b*(a*c+b*d)+a*e := by dsimp [e]; ring
      _ = e*a := by rw [ho]; ring
  have hfactor : (e-1)*(e+1)=0 := by nlinarith only [he]
  rcases mul_eq_zero.mp hfactor with h|h
  · have h' : e=1 := by linarith
    exact Or.inl ⟨by rw [hc,h']; ring,by rw [hd,h']; ring⟩
  · have h' : e=-1 := by linarith
    exact Or.inr ⟨by rw [hc,h']; ring,by rw [hd,h']; ring⟩

/-- One common multiplier and reflection bit work for all endpoints
at the chosen base point. This is derived from the original distance
law, rather than an extra orientation assumption. -/
theorem action_at (f : RigidMotion) (p : Plane) :
    ∃ q : ℂ, ‖q‖=1 ∧
      ((∀ x : Plane, displacement (f.toEquiv x) (f.toEquiv p)=
        q*displacement x p) ∨
       (∀ x : Plane, displacement (f.toEquiv x) (f.toEquiv p)=
        q*conj (displacement x p))) := by
  let e : Plane := (p.1+1,p.2)
  let g : Plane := (p.1,p.2+1)
  let U := diff (f.toEquiv e) (f.toEquiv p)
  let V := diff (f.toEquiv g) (f.toEquiv p)
  have hu : U.1^2+U.2^2=1 := by
    have h := rigid_dot f e e p
    change U.1*U.1+U.2*U.2=dot (diff e p) (diff e p) at h
    dsimp [dot,diff,e] at h
    nlinarith
  have hv : V.1^2+V.2^2=1 := by
    have h := rigid_dot f g g p
    change V.1*V.1+V.2*V.2=dot (diff g p) (diff g p) at h
    dsimp [dot,diff,g] at h
    nlinarith
  have ho : U.1*V.1+U.2*V.2=0 := by
    have h := rigid_dot f e g p
    change U.1*V.1+U.2*V.2=dot (diff e p) (diff g p) at h
    dsimp [dot,diff,e,g] at h
    nlinarith
  let q : ℂ := ⟨U.1,U.2⟩
  have hq : ‖q‖=1 := by
    rw [Complex.norm_def,Complex.normSq_apply]
    change Real.sqrt (U.1*U.1+U.2*U.2)=1
    rw [show U.1*U.1+U.2*U.2=1 by nlinarith only [hu],Real.sqrt_one]
  have hlin (x : Plane) : diff (f.toEquiv x) (f.toEquiv p)=
      combo U V (x.1-p.1) (x.2-p.2) := by
    apply rigid_combo f x e g p
    apply Prod.ext <;> dsimp [diff,combo,e,g] <;> ring
  refine ⟨q,hq,?_⟩
  rcases columns U.1 U.2 V.1 V.2 hu hv ho with h|h
  · left
    intro x
    have hx := congrArg Prod.fst (hlin x)
    have hy := congrArg Prod.snd (hlin x)
    change (f.toEquiv x).1-(f.toEquiv p).1 =
      (x.1-p.1)*U.1+(x.2-p.2)*V.1 at hx
    change (f.toEquiv x).2-(f.toEquiv p).2 =
      (x.1-p.1)*U.2+(x.2-p.2)*V.2 at hy
    rw [h.1] at hx
    rw [h.2] at hy
    apply Complex.ext
    · change (f.toEquiv x).1-(f.toEquiv p).1 =
        U.1*(x.1-p.1)-U.2*(x.2-p.2)
      linarith only [hx]
    · change (f.toEquiv x).2-(f.toEquiv p).2 =
        U.1*(x.2-p.2)+U.2*(x.1-p.1)
      linarith only [hy]
  · right
    intro x
    have hx := congrArg Prod.fst (hlin x)
    have hy := congrArg Prod.snd (hlin x)
    change (f.toEquiv x).1-(f.toEquiv p).1 =
      (x.1-p.1)*U.1+(x.2-p.2)*V.1 at hx
    change (f.toEquiv x).2-(f.toEquiv p).2 =
      (x.1-p.1)*U.2+(x.2-p.2)*V.2 at hy
    rw [h.1] at hx
    rw [h.2] at hy
    apply Complex.ext
    · change (f.toEquiv x).1-(f.toEquiv p).1 =
        U.1*(x.1-p.1)-U.2*(-(x.2-p.2))
      linarith only [hx]
    · change (f.toEquiv x).2-(f.toEquiv p).2 =
        U.1*(-(x.2-p.2))+U.2*(x.1-p.1)
      linarith only [hy]

/-- Numerical angle transport once the two actual boundary rays
have been matched in the proper orientation. Radial lengths may
differ on the two common subdivisions. -/
theorem turn_matched (q u v U V : ℂ) (hq : q≠0) (hu : u≠0) (hv : v≠0)
    (h : (∃ a b : ℝ, 0<a ∧ 0<b ∧ U=(a:ℂ)*(q*u) ∧ V=(b:ℂ)*(q*v)) ∨
      (∃ a b : ℝ, 0<a ∧ 0<b ∧ U=(a:ℂ)*(q*conj v) ∧ V=(b:ℂ)*(q*conj u))) :
    turn U V=turn u v := by
  rcases h with ⟨a,b,ha,hb,hU,hV⟩|⟨a,b,ha,hb,hU,hV⟩
  · rw [hU,hV,turn_positive_scale _ _ a b ha hb,turn_mul q u v hq hu hv]
  · rw [hU,hV,turn_positive_scale _ _ a b ha hb,
      turn_mul q (conj v) (conj u) hq (by simpa using hv) (by simpa using hu),
      turn_conj u v]

end
end PolygonDissection.RigidRayAction
end

section
-- Source: PolygonDissection/LeafCongruenceTransport.lean
-- import hoisted: import PolygonDissection.LeafCornerOccurrences

/-! Transport actual intrinsic edge occurrences, independently of how
either placement was subdivided. Ordered endpoints are an intermediate
representation: the final edge occurrence must identify endpoint swap
or use its actual interior-left orientation. -/
namespace PolygonDissection.LeafCongruenceTransport
open Set ProblemStatement LeafRigidCorners LeafTrueEdges
open LeafCornerOccurrences
noncomputable section

variable {A : Type*}

abbrev OrderedEdge (Q : A → Set Plane) :=
  {e : A × (Plane × Plane) // trueEdge (Q e.1) e.2.1 e.2.2}

def edgeMap (Q : A → Set Plane) (f : A → RigidMotion) (e : OrderedEdge Q) :
    OrderedEdge (fun i => (f i).toEquiv '' Q i) :=
  ⟨(e.val.1,((f e.val.1).toEquiv e.val.2.1,(f e.val.1).toEquiv e.val.2.2)),
    (trueEdge_image_iff (f e.val.1) (Q e.val.1) _ _).mpr e.property⟩

theorem edgeMap_bijective (Q : A → Set Plane) (f : A → RigidMotion) :
    Function.Bijective (edgeMap Q f) := by
  constructor
  · rintro ⟨⟨i,a,b⟩,he⟩ ⟨⟨j,c,d⟩,hf⟩ h
    have hv := congrArg Subtype.val h
    change (i,((f i).toEquiv a,(f i).toEquiv b)) =
      (j,((f j).toEquiv c,(f j).toEquiv d)) at hv
    have hij : i = j := congrArg Prod.fst hv
    subst j
    have ha := (f i).toEquiv.injective (congrArg (fun z : A × (Plane × Plane) => z.2.1) hv)
    have hb := (f i).toEquiv.injective (congrArg (fun z : A × (Plane × Plane) => z.2.2) hv)
    subst c
    subst d
    rfl
  · rintro ⟨⟨i,a,b⟩,he⟩
    let x := (f i).toEquiv.symm a
    let y := (f i).toEquiv.symm b
    have h : trueEdge (Q i) x y := by
      apply (trueEdge_image_iff (f i) (Q i) x y).mp
      simpa only [x,y,Equiv.apply_symm_apply] using he
    refine ⟨⟨(i,x,y),h⟩,?_⟩
    apply Subtype.ext
    change (i,((f i).toEquiv x,(f i).toEquiv y)) = (i,(a,b))
    simp [x,y]

theorem edgeMap_length (Q : A → Set Plane) (f : A → RigidMotion) (e : OrderedEdge Q) :
    sqDist (edgeMap Q f e).val.2.1 (edgeMap Q f e).val.2.2 =
      sqDist e.val.2.1 e.val.2.2 :=
  (f e.val.1).preserves _ _

def edgeSwap (Q : A → Set Plane) (e : OrderedEdge Q) : OrderedEdge Q := by
  refine ⟨(e.val.1,(e.val.2.2,e.val.2.1)),?_⟩
  obtain ⟨hne,ha,hb,hseg,hend⟩ := e.property
  refine ⟨hne.symm,hb,ha,?_,?_⟩
  · rw [segment_symm]
    exact hseg
  · intro x hx hc
    rw [segment_symm] at hx
    exact (hend x hx hc).symm

theorem edgeSwap_involutive (Q : A → Set Plane) :
    Function.Involutive (edgeSwap Q) := by
  intro e
  apply Subtype.ext
  rfl

theorem edgeSwap_free (Q : A → Set Plane) (e : OrderedEdge Q) :
    edgeSwap Q e ≠ e := by
  intro h
  exact e.property.1 (congrArg (fun d : OrderedEdge Q => d.val.2.1) h).symm

theorem edgeMap_swap (Q : A → Set Plane) (f : A → RigidMotion) (e : OrderedEdge Q) :
    edgeMap Q f (edgeSwap Q e) =
      edgeSwap (fun i => (f i).toEquiv '' Q i) (edgeMap Q f e) := by
  apply Subtype.ext
  rfl

end
end PolygonDissection.LeafCongruenceTransport
end

section
-- Source: PolygonDissection/LeafOverlapGeometry.lean
-- import hoisted: import PolygonDissection.LeafCornerOccurrences

/-! A complete overlap needs only one point outside the common vertices
for owner uniqueness. No transport of a straight germ along the entire
true edge is needed in this argument. -/
namespace PolygonDissection.LeafOverlapGeometry
open Set ProblemStatement LeafTrueEdges LeafCornerOccurrences
open CellOwnerWitness DirectedCells GeometricSubdivision
noncomputable section

theorem segment_avoids_finite (V : Finset Plane) (a b : Plane) (hab : a ≠ b) :
    ∃ p ∈ segment ℝ a b, p ∉ V := by
  classical
  by_contra h
  have hsub : edgePoint a b '' Ioo (0 : ℝ) 1 ⊆ (V : Set Plane) := by
    rintro p ⟨t,ht,rfl⟩
    by_contra hn
    apply h
    refine ⟨edgePoint a b t,?_,hn⟩
    rw [← SimplePolygonLocal.edgeSet_eq_segment]
    exact ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩
  have hf : (edgePoint a b '' Ioo (0 : ℝ) 1).Finite := V.finite_toSet.subset hsub
  have hi : (Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
  exact hi (hf.of_finite_image (edgePoint_injective a b hab).injOn)

variable {A : Type*} {n : A → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : A → Set Plane}
variable (D : Data n v s Q)

/-- Oriented true edges indexed by their outgoing true corner.
The terminal corner will be supplied by the true-face interval. -/
theorem opposite_owner_unique (V : Finset Plane)
    (hc : ∀ i, IsClosed (Q i))
    (htwo : ∀ x ∉ V, ∀ i j k, i ≠ j → x ∈ Q i → x ∈ Q j →
      x ∈ Q k → k = i ∨ k = j)
    (q : Corner D → Plane)
    (he : ∀ d, trueEdge (Q d.val.1) (D.start d.val) (q d))
    (a b c : Corner D)
    (hab : a.val.1 ≠ b.val.1) (hac : a.val.1 ≠ c.val.1)
    (hb : D.start b.val = q a ∧ q b = D.start a.val)
    (hc' : D.start c.val = q a ∧ q c = D.start a.val) :
    b = c := by
  obtain ⟨x,hx,hxV⟩ := segment_avoids_finite V (D.start a.val) (q a) (he a).1
  have hxA : x ∈ frontier (Q a.val.1) := (he a).2.2.2.1 hx
  have hxB : x ∈ frontier (Q b.val.1) := by
    apply (he b).2.2.2.1
    rw [hb.1,hb.2,segment_symm]
    exact hx
  have hxC : x ∈ frontier (Q c.val.1) := by
    apply (he c).2.2.2.1
    rw [hc'.1,hc'.2,segment_symm]
    exact hx
  rw [(hc _).frontier_eq] at hxA hxB hxC
  have ho := htwo x hxV _ _ _ hab hxA.1 hxB.1 hxC.1
  apply Subtype.ext
  exact LeafRawBridge.raw_owner_start_injective D b.val c.val
    ((ho.resolve_left hac.symm).symm) (hb.1.trans hc'.1.symm)

end
end PolygonDissection.LeafOverlapGeometry
end

section
-- Source: PolygonDissection/LeafTrueRuns.lean
-- import hoisted: import PolygonDissection.LeafCornerOccurrences
-- import hoisted: import PolygonDissection.CellKernelIntervals

/-! Stop the retained raw face traversal at the next intrinsic corner of
the SAME owner. A flat corner of one piece may be a branch of the whole
cut graph. No degree-two hypothesis or twin reversal is used here. -/
namespace PolygonDissection.LeafTrueRuns
open Set ProblemStatement LeafRigidCorners LeafCornerOccurrences
open CellOwnerWitness CellFaceOrder DirectedCells CellKernelIntervals
noncomputable section

variable {A : Type*} [Fintype A] {n : A → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ}
  {Q : A → Set Plane}
variable (D : Data n v s Q)

theorem trueRun_exists (a : Corner D) :
    ∃ l k, Run D (trueCorner (Q a.val.1)) a.val l k ∧
      trueCorner (Q a.val.1) (D.finish l) := by
  rcases a with ⟨⟨i,a⟩,ha⟩
  change trueCorner (Q i) (D.start ⟨i,a⟩) at ha
  let p := (D.face i).symm a
  obtain ⟨m,hm⟩ := D.reaches i a p
  apply exists_interval_of_iterate D (trueCorner (Q i)) ⟨i,a⟩ m
  rw [phi_iterate,hm,← D.phi_endpoint ⟨i,p⟩]
  change trueCorner (Q i) (D.start ⟨i,D.face i ((D.face i).symm a)⟩)
  simpa only [Equiv.apply_symm_apply] using ha

def trueLast (a : Corner D) : Occurrence n s :=
  Classical.choose (trueRun_exists D a)

def trueSteps (a : Corner D) : ℕ :=
  Classical.choose (Classical.choose_spec (trueRun_exists D a))

theorem trueRun_spec (a : Corner D) :
    Run D (trueCorner (Q a.val.1)) a.val (trueLast D a) (trueSteps D a) ∧
      trueCorner (Q a.val.1) (D.finish (trueLast D a)) :=
  Classical.choose_spec (Classical.choose_spec (trueRun_exists D a))

theorem trueRun_unique (a : Corner D) (l : Occurrence n s) (k : ℕ)
    (hr : Run D (trueCorner (Q a.val.1)) a.val l k)
    (hf : trueCorner (Q a.val.1) (D.finish l)) :
    l = trueLast D a ∧ k = trueSteps D a :=
  interval_unique D (trueCorner (Q a.val.1)) hr hf
    (trueRun_spec D a).1 (trueRun_spec D a).2

def nextTrue (a : Corner D) : Corner D := by
  refine ⟨D.phi (trueLast D a),?_⟩
  have ho := run_owner D (trueCorner (Q a.val.1)) (trueRun_spec D a).1
  change trueCorner (Q (trueLast D a).1) (D.start (D.phi (trueLast D a)))
  rw [← ho,D.phi_endpoint]
  exact (trueRun_spec D a).2

theorem nextTrue_owner (a : Corner D) :
    (nextTrue D a).val.1 = a.val.1 := by
  change (trueLast D a).1 = a.val.1
  exact (run_owner D (trueCorner (Q a.val.1)) (trueRun_spec D a).1).symm

theorem nextTrue_point (a : Corner D) :
    D.start (nextTrue D a).val = D.finish (trueLast D a) :=
  D.phi_endpoint (trueLast D a)

end
end PolygonDissection.LeafTrueRuns
end

section
-- Source: PolygonDissection/RigidRayGerm.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.RigidRayAction
-- import hoisted: import PolygonDissection.CellAngleArc

/-! Interior-side information distinguishes the two incident rays
under a rigid motion. The homeomorphism is the existing
scaleHomeomorph of the same rigid map; no second motion is chosen.
Draft pending verification. -/
namespace PolygonDissection.RigidRayGerm
open Set ProblemStatement CellOrientation GeometricSubdivision
open AffineSectorTransport (det)
open TargetAcuteCone TargetDiagonalEndpoint RigidRayAction
open scoped ComplexConjugate
noncomputable section

/-- The signed line test is preserved for a rotation, reversed for
a reflection. This uses the same displacement action for all rays. -/
theorem signedLine_action (f : RigidMotion) (p : Plane) (q : ℂ) (hq : ‖q‖=1)
    (reflect : Bool)
    (ha : ∀ x : Plane, displacement (f.toEquiv x) (f.toEquiv p) =
      q*(if reflect then conj (displacement x p) else displacement x p))
    (a z : Plane) :
    signedLine (f.toEquiv p) (f.toEquiv a) (f.toEquiv z) =
      (if reflect then -1 else 1)*signedLine p a z := by
  have hq' := Complex.sq_norm q
  rw [hq,Complex.normSq_apply] at hq'
  have hunit : q.re*q.re+q.im*q.im=1 := by linarith
  have ax := congrArg Complex.re (ha a)
  have ay := congrArg Complex.im (ha a)
  have zx := congrArg Complex.re (ha z)
  have zy := congrArg Complex.im (ha z)
  cases reflect
  · simp only [Bool.false_eq_true,if_false,displacement,Complex.mul_re,
      Complex.mul_im] at ax ay zx zy
    unfold signedLine det
    try dsimp only
    rw [ax,ay,zx,zy]
    calc
      _ = (q.re*q.re+q.im*q.im)*
          ((a.1-p.1)*(z.2-p.2)-(a.2-p.2)*(z.1-p.1)) := by ring
      _ = _ := by rw [hunit]; norm_num
  · simp only [if_true,displacement,Complex.mul_re,Complex.mul_im,
      Complex.conj_re,Complex.conj_im] at ax ay zx zy
    unfold signedLine det
    try dsimp only
    rw [ax,ay,zx,zy]
    calc
      _ = -(q.re*q.re+q.im*q.im)*
          ((a.1-p.1)*(z.2-p.2)-(a.2-p.2)*(z.1-p.1)) := by ring
      _ = _ := by rw [hunit]; norm_num

theorem edgePoint_image (f : RigidMotion) (a b : Plane) (t : ℝ) :
    f.toEquiv (edgePoint a b t)=edgePoint (f.toEquiv a) (f.toEquiv b) t := by
  have h := rigid_combo f (edgePoint a b t) b b a t 0 (by
    apply Prod.ext <;> dsimp [diff,combo,edgePoint] <;> ring)
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  apply Prod.ext <;> dsimp [diff,combo,edgePoint] at * <;> linarith

/-- Map a germ by the actual rigid homeomorphism. The Boolean is
XORed with reflection; reflection does not preserve the left bit. -/
theorem sideAt_image (H : Plane ≃ₜ Plane) (P : Set Plane) (a b p : Plane)
    (l reflect : Bool)
    (hline : ∀ z, signedLine (H a) (H b) (H z) =
      (if reflect then -1 else 1)*signedLine a b z)
    (h : SideAt P a b p l) :
    SideAt (H '' P) (H a) (H b) (H p) (Bool.xor l reflect) := by
  obtain ⟨U,hU,hp,hs⟩ := h
  refine ⟨H '' U,H.isOpenMap _ hU,⟨p,hp,rfl⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  rw [← H.image_interior,H.injective.mem_set_image,hline]
  cases l <;> cases reflect <;> simp only [Bool.xor,false_and,true_and,
    Bool.not_false,Bool.not_true,if_true,if_false,Bool.false_eq_true,
    one_mul,neg_one_mul,neg_pos,neg_lt_zero] <;> exact hs z hz

/-- Two positive radial representatives of one ray have the same
interior-side bit, even if their far endpoints are different. This
uses the existing sideAt_unique on a common strict parameter. -/
theorem same_ray_side_unique (P : Set Plane) (a b c : Plane)
    (hab : a≠b) (k : ℝ) (hk : 0<k)
    (hx : c.1-a.1=k*(b.1-a.1))
    (hy : c.2-a.2=k*(b.2-a.2))
    (l m : Bool)
    (hl : ∀ t : ℝ, 0<t → t<1 → SideAt P a b (edgePoint a b t) l)
    (hm : ∀ t : ℝ, 0<t → t<1 → SideAt P a c (edgePoint a c t) m) :
    l=m := by
  let t := min k 1/2
  have ht : 0<t := half_pos (lt_min hk zero_lt_one)
  have ht1 : t<1 := by
    have h := min_le_right k (1:ℝ)
    dsimp [t]; linarith
  have htk : t<k := by
    have h := min_le_left k (1:ℝ)
    dsimp [t]; linarith
  have hw : 0<t/k := div_pos ht hk
  have hw1 : t/k<1 := (div_lt_one hk).mpr htk
  have hc : edgePoint a c (t/k)=edgePoint a b t := by
    have he : t/k*k=t := div_mul_cancel₀ t hk.ne'
    apply Prod.ext
    · change a.1+t/k*(c.1-a.1)=a.1+t*(b.1-a.1)
      rw [hx,← mul_assoc,he]
    · change a.2+t/k*(c.2-a.2)=a.2+t*(b.2-a.2)
      rw [hy,← mul_assoc,he]
  have hline (z : Plane) : signedLine a c z=k*signedLine a b z := by
    unfold signedLine det
    try dsimp only
    rw [hx,hy]; ring
  obtain ⟨U,hU,hp,hs⟩ := hm _ hw hw1
  rw [hc] at hp
  have hg : SideAt P a b (edgePoint a b t) m := by
    refine ⟨U,hU,hp,?_⟩
    intro z hz
    have he := hs z hz
    rw [hline] at he
    cases m
    · exact he.trans (mul_neg_iff_pos_left hk)
    · exact he.trans (mul_pos_iff_of_pos_left hk)
  exact sideAt_unique P a b t hab l m (hl _ ht ht1) hg

/-- A mapped ray is assigned to the correct target ray by the germ
bit, not by an independent corner-order or angle assumption. -/
theorem match_by_side (P : Set Plane) (a b u v : Plane) (hab : a≠b)
    (l : Bool)
    (hb : ∀ t : ℝ, 0<t → t<1 → SideAt P a b (edgePoint a b t) l)
    (hu : ∀ t : ℝ, 0<t → t<1 → SideAt P a u (edgePoint a u t) true)
    (hv : ∀ t : ℝ, 0<t → t<1 → SideAt P a v (edgePoint a v t) false)
    (h : ∃ c : Plane, (c=u ∨ c=v) ∧ ∃ k : ℝ, 0<k ∧
      c.1-a.1=k*(b.1-a.1) ∧ c.2-a.2=k*(b.2-a.2)) :
    ∃ k : ℝ, 0<k ∧
      displacement (if l then u else v) a=(k:ℂ)*displacement b a := by
  obtain ⟨c,hc,k,hk,hx,hy⟩ := h
  rcases hc with hc|hc
  · subst c
    have he := same_ray_side_unique P a b u hab k hk hx hy l true hb hu
    subst l
    refine ⟨k,hk,?_⟩
    apply Complex.ext
    · simpa [displacement,Complex.mul_re] using hx
    · simpa [displacement,Complex.mul_im] using hy
  · subst c
    have he := same_ray_side_unique P a b v hab k hk hx hy l false hb hv
    subst l
    refine ⟨k,hk,?_⟩
    apply Complex.ext
    · simpa [displacement,Complex.mul_re] using hx
    · simpa [displacement,Complex.mul_im] using hy


/-- Whole strict-ray germ after mapping with the same rigid motion. -/
theorem mapped_ray_side (f : RigidMotion) (H : Plane ≃ₜ Plane)
    (hH : ∀ x, H x=f.toEquiv x)
    (P : Set Plane) (p a : Plane) (q : ℂ) (hq : ‖q‖=1)
    (reflect l : Bool)
    (ha : ∀ x : Plane, displacement (f.toEquiv x) (f.toEquiv p) =
      q*(if reflect then conj (displacement x p) else displacement x p))
    (hside : ∀ t : ℝ, 0<t → t<1 → SideAt P p a (edgePoint p a t) l) :
    ∀ t : ℝ, 0<t → t<1 →
      SideAt (H '' P) (H p) (H a) (edgePoint (H p) (H a) t) (Bool.xor l reflect) := by
  intro t ht ht1
  have hline (z : Plane) : signedLine (H p) (H a) (H z)=
      (if reflect then -1 else 1)*signedLine p a z := by
    simp only [hH]
    exact signedLine_action f p q hq reflect ha a z
  have hg := sideAt_image H P p a (edgePoint p a t) l reflect hline (hside t ht ht1)
  have he : H (edgePoint p a t)=edgePoint (H p) (H a) t := by
    simp only [hH]
    exact edgePoint_image f p a t
  rw [he] at hg
  exact hg

/-- Both actual oriented sector rays are transported together.
The only matching premise is that each mapped boundary segment has
one of the two target rays, with positive radial factor; the order
is derived from the germs and the actual rigid motion. -/
theorem congruent_sector (f : RigidMotion) (H : Plane ≃ₜ Plane)
    (hH : ∀ x, H x=f.toEquiv x)
    (P : Set Plane) (p a b u v : Plane)
    (ha : p≠a) (hb : p≠b)
    (hleft : ∀ t : ℝ, 0<t → t<1 → SideAt P p a (edgePoint p a t) true)
    (hright : ∀ t : ℝ, 0<t → t<1 → SideAt P p b (edgePoint p b t) false)
    (hu : ∀ t : ℝ, 0<t → t<1 →
      SideAt (H '' P) (H p) u (edgePoint (H p) u t) true)
    (hv : ∀ t : ℝ, 0<t → t<1 →
      SideAt (H '' P) (H p) v (edgePoint (H p) v t) false)
    (hmatch : ∀ x : Plane, (x=a ∨ x=b) →
      ∃ c : Plane, (c=u ∨ c=v) ∧ ∃ k : ℝ, 0<k ∧
        c.1-(H p).1=k*((H x).1-(H p).1) ∧
        c.2-(H p).2=k*((H x).2-(H p).2)) :
    DirectedAngle.turn (displacement u (H p)) (displacement v (H p)) =
      DirectedAngle.turn (displacement a p) (displacement b p) := by
  have hne (x : Plane) (hx : p≠x) : displacement x p≠0 := by
    intro h
    apply hx
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    apply Prod.ext
    · change x.1-p.1=0 at h1
      linarith
    · change x.2-p.2=0 at h2
      linarith
  obtain ⟨q,hq,hact⟩ := action_at f p
  have hqne : q≠0 := by intro h; rw [h,norm_zero] at hq; norm_num at hq
  apply turn_matched q _ _ _ _ hqne (hne a ha) (hne b hb)
  rcases hact with hrot|href
  · have hact' : ∀ x : Plane, displacement (f.toEquiv x) (f.toEquiv p) =
        q*(if false then conj (displacement x p) else displacement x p) := by
      simpa using hrot
    have hA := mapped_ray_side f H hH P p a q hq false true hact' hleft
    have hB := mapped_ray_side f H hH P p b q hq false false hact' hright
    obtain ⟨k,hk,hk'⟩ := match_by_side (H '' P) (H p) (H a) u v
      (fun h => ha (H.injective h)) true (by simpa using hA) hu hv
      (hmatch a (Or.inl rfl))
    obtain ⟨j,hj,hj'⟩ := match_by_side (H '' P) (H p) (H b) u v
      (fun h => hb (H.injective h)) false (by simpa using hB) hu hv
      (hmatch b (Or.inr rfl))
    left
    refine ⟨k,j,hk,hj,?_,?_⟩
    · simpa only [if_true,hH,hrot] using hk'
    · simpa only [Bool.false_eq_true,if_false,hH,hrot] using hj'
  · have hact' : ∀ x : Plane, displacement (f.toEquiv x) (f.toEquiv p) =
        q*(if true then conj (displacement x p) else displacement x p) := by
      simpa using href
    have hA := mapped_ray_side f H hH P p a q hq true true hact' hleft
    have hB := mapped_ray_side f H hH P p b q hq true false hact' hright
    obtain ⟨k,hk,hk'⟩ := match_by_side (H '' P) (H p) (H a) u v
      (fun h => ha (H.injective h)) false (by simpa using hA) hu hv
      (hmatch a (Or.inl rfl))
    obtain ⟨j,hj,hj'⟩ := match_by_side (H '' P) (H p) (H b) u v
      (fun h => hb (H.injective h)) true (by simpa using hB) hu hv
      (hmatch b (Or.inr rfl))
    right
    refine ⟨j,k,hj,hk,?_,?_⟩
    · simpa only [if_true,hH,href] using hj'
    · simpa only [Bool.false_eq_true,if_false,hH,href] using hk'

end
end PolygonDissection.RigidRayGerm
end

section
-- Source: PolygonDissection/TargetExteriorAngles.lean
-- import hoisted: import PolygonDissection.TargetTriangleSides
-- import hoisted: import PolygonDissection.RigidRayAction

/-! Numerical exterior angles using clockwise boundary side progress.
Phase arithmetic uses the same DirectedAngle.turn as the VD weights.
No new angular notion and no full boundary rotation system. Draft. -/
namespace PolygonDissection.TargetExteriorAngles
open AffineSectorTransport GeometricSubdivision
open TargetCornerGeometry TargetCornerOwnership
open DirectedAngle RigidRayAction
open scoped Real
noncomputable section
local instance (p : Plane) : Decidable (TargetSideSupport.SquareCorner p) := Classical.propDecidable _

def cis (t : ℝ) : ℂ := ⟨Real.cos t,Real.sin t⟩

theorem cis_phase (t : ℝ) : (Complex.arg (cis t) : Real.Angle)=(t : Real.Angle) := by
  have h := Complex.arg_cos_add_sin_mul_I_coe_angle (t : Real.Angle)
  simp only [Real.Angle.cos_coe,Real.Angle.sin_coe] at h
  have he : cis t=(Real.cos t : ℂ)+(Real.sin t : ℂ)*Complex.I := by
    apply Complex.ext <;> simp only [cis,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,sub_zero,zero_add,add_zero]
  rw [he]
  exact h

theorem turn_of_phase (u v : ℂ) (s t a : ℝ)
    (hu : (Complex.arg u : Real.Angle)=(s : Real.Angle))
    (hv : (Complex.arg v : Real.Angle)=(t : Real.Angle))
    (ha : 0≤a ∧ a<2*Real.pi)
    (h : (t : Real.Angle)-(s : Real.Angle)=(a : Real.Angle)) :
    turn u v=a := by
  apply eq_of_phase (turn_range _ _) ha
  rwa [turn_coe,hu,hv]

theorem phase_scale (u : ℂ) (r : ℝ) (hr : 0<r) :
    (Complex.arg ((r:ℂ)*u) : Real.Angle)=Complex.arg u := by
  rw [Complex.arg_real_mul u hr]

/-- For an angle on the 30-degree grid the phase arithmetic is an
ordinary integer congruence. No numerical approximation of pi. -/
theorem grid_turn (u v : ℂ) (i j k l : ℤ)
    (hu : (Complex.arg u : Real.Angle)=((i:ℝ)*(Real.pi/6) : ℝ))
    (hv : (Complex.arg v : Real.Angle)=((j:ℝ)*(Real.pi/6) : ℝ))
    (hk : 0≤k ∧ k<12) (he : j-i=k+12*l) :
    turn u v=(k:ℝ)*(Real.pi/6) := by
  have hk0 : (0:ℝ)≤(k:ℝ) := by exact_mod_cast hk.1
  have hk12 : (k:ℝ)<12 := by exact_mod_cast hk.2
  apply turn_of_phase u v ((i:ℝ)*(Real.pi/6)) ((j:ℝ)*(Real.pi/6))
    ((k:ℝ)*(Real.pi/6)) hu hv
    ⟨mul_nonneg hk0 (by positivity),by
      have h := mul_lt_mul_of_pos_right hk12 (show 0<Real.pi/6 by positivity)
      linarith⟩
  rw [← Real.Angle.coe_sub,Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  refine ⟨l,?_⟩
  have he' : (j:ℝ)-(i:ℝ)=(k:ℝ)+12*(l:ℝ) := by exact_mod_cast he
  calc
    (j:ℝ)*(Real.pi/6)-(i:ℝ)*(Real.pi/6)-(k:ℝ)*(Real.pi/6) =
      ((j:ℝ)-(i:ℝ)-(k:ℝ))*(Real.pi/6) := by ring
    _ = _ := by rw [he']; ring

/-- Canonical directions of the exterior (clockwise) square traversal,
in the same units used by component demands. -/
theorem square_step_phase (p q : Plane)
    (h : TargetSideSupport.CWStep p q) :
    ((p.1=0 ∧ q.1=0 ∧ p.2<q.2) ∧
      (Complex.arg (displacement q p) : Real.Angle)=((3:ℝ)*(Real.pi/6) : ℝ)) ∨
    ((p.1=1 ∧ q.1=1 ∧ q.2<p.2) ∧
      (Complex.arg (displacement q p) : Real.Angle)=((-3:ℝ)*(Real.pi/6) : ℝ)) ∨
    ((p.2=0 ∧ q.2=0 ∧ q.1<p.1) ∧
      (Complex.arg (displacement q p) : Real.Angle)=((6:ℝ)*(Real.pi/6) : ℝ)) ∨
    ((p.2=1 ∧ q.2=1 ∧ p.1<q.1) ∧
      (Complex.arg (displacement q p) : Real.Angle)=((0:ℝ)*(Real.pi/6) : ℝ)) := by
  rcases h with h|h|h|h
  · left
    refine ⟨h,?_⟩
    have he : displacement q p=((q.2-p.2:ℝ):ℂ)*cis (Real.pi/2) := by
      apply Complex.ext <;>
        simp [displacement,cis,Complex.mul_re,Complex.mul_im,h.1,h.2.1,
          Real.cos_pi_div_two,Real.sin_pi_div_two]
    rw [he,phase_scale _ _ (sub_pos.mpr h.2.2),cis_phase]
    congr 1
    ring
  · right; left
    refine ⟨h,?_⟩
    have he : displacement q p=((p.2-q.2:ℝ):ℂ)*cis (-(Real.pi/2)) := by
      apply Complex.ext <;>
        simp [displacement,cis,Complex.mul_re,Complex.mul_im,h.1,h.2.1,
          Real.cos_neg,Real.sin_neg,Real.cos_pi_div_two,Real.sin_pi_div_two] <;> ring
    rw [he,phase_scale _ _ (sub_pos.mpr h.2.2),cis_phase]
    congr 1
    ring
  · right; right; left
    refine ⟨h,?_⟩
    have he : displacement q p=((p.1-q.1:ℝ):ℂ)*cis Real.pi := by
      apply Complex.ext <;>
        simp [displacement,cis,Complex.mul_re,Complex.mul_im,h.1,h.2.1,
          Real.cos_pi,Real.sin_pi] <;> ring
    rw [he,phase_scale _ _ (sub_pos.mpr h.2.2),cis_phase]
    congr 1
    ring
  · right; right; right
    refine ⟨h,?_⟩
    have he : displacement q p=((q.1-p.1:ℝ):ℂ)*cis 0 := by
      apply Complex.ext <;>
        simp [displacement,cis,Complex.mul_re,Complex.mul_im,h.1,h.2.1]
    rw [he,phase_scale _ _ (sub_pos.mpr h.2.2),cis_phase]
    simp

/-- Canonical directions of the clockwise equilateral triangle.
On both sloping sides x strictly increases. -/
theorem triangle_step_phase (a : ℝ) (p q : Plane)
    (h : TargetTriangleSides.CWStep a p q) :
    ((p.2=0 ∧ q.2=0 ∧ q.1<p.1) ∧
      (Complex.arg (displacement q p) : Real.Angle)=((6:ℝ)*(Real.pi/6) : ℝ)) ∨
    ((TargetTriangleSides.leftSlack p=0 ∧ TargetTriangleSides.leftSlack q=0 ∧ p.1<q.1) ∧
      (Complex.arg (displacement q p) : Real.Angle)=((2:ℝ)*(Real.pi/6) : ℝ)) ∨
    ((TargetTriangleSides.rightSlack a p=0 ∧ TargetTriangleSides.rightSlack a q=0 ∧ p.1<q.1) ∧
      (Complex.arg (displacement q p) : Real.Angle)=((-2:ℝ)*(Real.pi/6) : ℝ)) := by
  rcases h with h|h|h
  · left
    refine ⟨h,?_⟩
    have he : displacement q p=((p.1-q.1:ℝ):ℂ)*cis Real.pi := by
      apply Complex.ext <;>
        simp [displacement,cis,Complex.mul_re,Complex.mul_im,h.1,h.2.1,
          Real.cos_pi,Real.sin_pi] <;> ring
    rw [he,phase_scale _ _ (sub_pos.mpr h.2.2),cis_phase]
    congr 1
    ring
  · right; left
    refine ⟨h,?_⟩
    have hp : p.2=Real.sqrt 3*p.1 := by
      have he := h.1
      unfold TargetTriangleSides.leftSlack at he
      linarith
    have hq : q.2=Real.sqrt 3*q.1 := by
      have he := h.2.1
      unfold TargetTriangleSides.leftSlack at he
      linarith
    have he : displacement q p=((2*(q.1-p.1):ℝ):ℂ)*cis (Real.pi/3) := by
      apply Complex.ext <;>
        simp [displacement,cis,Complex.mul_re,Complex.mul_im,hp,hq,
          Real.cos_pi_div_three,Real.sin_pi_div_three] <;> ring
    rw [he,phase_scale _ _ (mul_pos (by norm_num) (sub_pos.mpr h.2.2)),cis_phase]
    congr 1
    ring
  · right; right
    refine ⟨h,?_⟩
    have hp : p.2=Real.sqrt 3*(a-p.1) := by
      have he := h.1
      unfold TargetTriangleSides.rightSlack at he
      linarith
    have hq : q.2=Real.sqrt 3*(a-q.1) := by
      have he := h.2.1
      unfold TargetTriangleSides.rightSlack at he
      linarith
    have he : displacement q p=((2*(q.1-p.1):ℝ):ℂ)*cis (-(Real.pi/3)) := by
      apply Complex.ext <;>
        simp [displacement,cis,Complex.mul_re,Complex.mul_im,hp,hq,
          Real.cos_neg,Real.sin_neg,Real.cos_pi_div_three,Real.sin_pi_div_three] <;> ring
    rw [he,phase_scale _ _ (mul_pos (by norm_num) (sub_pos.mpr h.2.2)),cis_phase]
    congr 1
    ring

/-- Reversing an incoming boundary vector adds six 30-degree units. -/
theorem reverse_phase (p q : Plane) (i : ℤ) (hne : p≠q)
    (h : (Complex.arg (displacement q p) : Real.Angle)=((i:ℝ)*(Real.pi/6) : ℝ)) :
    (Complex.arg (displacement p q) : Real.Angle)=(((i+6:ℤ):ℝ)*(Real.pi/6) : ℝ) := by
  have hne' : displacement q p≠0 := by
    intro h
    apply hne
    have hx := congrArg Complex.re h
    have hy := congrArg Complex.im h
    apply Prod.ext
    · change q.1-p.1=0 at hx
      linarith
    · change q.2-p.2=0 at hy
      linarith
  have he : displacement p q= -displacement q p := by
    apply Complex.ext <;> simp [displacement] <;> ring
  rw [he,Complex.arg_neg_coe_angle hne',h,← Real.Angle.coe_add]
  congr 1
  push_cast
  ring

/-- The actual exterior sector is between the outgoing ray and the
reverse incoming ray. If both side phases are supplied, it suffices
to know their clockwise transition modulo the grid. -/
theorem exterior_grid_angle (p a b : Plane) (i j k l : ℤ)
    (ha : a≠p)
    (hi : (Complex.arg (displacement p a) : Real.Angle)=((i:ℝ)*(Real.pi/6) : ℝ))
    (hj : (Complex.arg (displacement b p) : Real.Angle)=((j:ℝ)*(Real.pi/6) : ℝ))
    (hk : 0≤k ∧ k<12) (hij : i+6-j=k+12*l) :
    turn (displacement b p) (displacement a p)=(k:ℝ)*(Real.pi/6) :=
  grid_turn _ _ j (i+6) k l hj (reverse_phase a p i ha hi) hk hij


/-- The two actual adjacent clockwise boundary cells give the exterior
angle of the square: 9 grid units at a true target corner and 6 on
an ordinary side. The corner is identified geometrically, not by
a presumed cyclic index. -/
theorem square_exterior (a p b : Plane)
    (ha : a∈ProblemStatement.square 1)
    (hp : p∈ProblemStatement.square 1)
    (hb : b∈ProblemStatement.square 1)
    (hne : a≠p)
    (hi : TargetSideSupport.CWStep a p)
    (hj : TargetSideSupport.CWStep p b) :
    turn (displacement b p) (displacement a p) =
      (if TargetSideSupport.SquareCorner p then 9 else 6)*(Real.pi/6) := by
  classical
  have h1 := square_step_phase a p hi
  have h2 := square_step_phase p b hj
  change 0≤a.1 ∧ a.1≤1 ∧ 0≤a.2 ∧ a.2≤1 at ha
  change 0≤p.1 ∧ p.1≤1 ∧ 0≤p.2 ∧ p.2≤1 at hp
  change 0≤b.1 ∧ b.1≤1 ∧ 0≤b.2 ∧ b.2≤1 at hb
  rcases h1 with h|h|h|h <;> rcases h2 with k|k|k|k
  · have hn : ¬ TargetSideSupport.SquareCorner p := by
      intro hc
      rcases hc.2 with hc|hc <;> linarith [h.1.1,h.1.2.1,h.1.2.2,k.1.1,k.1.2.1,k.1.2.2,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2]
    rw [if_neg hn]
    have hh := exterior_grid_angle p a b (3) (3) 6 0 hne
      (by simpa using h.2) (by simpa using k.2) (by norm_num) (by norm_num)
    simpa using hh
  · exfalso
    linarith [h.1.1,h.1.2.1,h.1.2.2,k.1.1,k.1.2.1,k.1.2.2,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2]
  · exfalso
    linarith [h.1.1,h.1.2.1,h.1.2.2,k.1.1,k.1.2.1,k.1.2.2,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2]
  · have hc : TargetSideSupport.SquareCorner p :=
      ⟨Or.inl h.1.2.1,Or.inr k.1.1⟩
    rw [if_pos hc]
    have hh := exterior_grid_angle p a b (3) (0) 9 (0) hne
      (by simpa using h.2) (by simpa using k.2) (by norm_num) (by norm_num)
    simpa using hh
  · exfalso
    linarith [h.1.1,h.1.2.1,h.1.2.2,k.1.1,k.1.2.1,k.1.2.2,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2]
  · have hn : ¬ TargetSideSupport.SquareCorner p := by
      intro hc
      rcases hc.2 with hc|hc <;> linarith [h.1.1,h.1.2.1,h.1.2.2,k.1.1,k.1.2.1,k.1.2.2,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2]
    rw [if_neg hn]
    have hh := exterior_grid_angle p a b (-3) (-3) 6 0 hne
      (by simpa using h.2) (by simpa using k.2) (by norm_num) (by norm_num)
    simpa using hh
  · have hc : TargetSideSupport.SquareCorner p :=
      ⟨Or.inr h.1.2.1,Or.inl k.1.1⟩
    rw [if_pos hc]
    have hh := exterior_grid_angle p a b (-3) (6) 9 (-1) hne
      (by simpa using h.2) (by simpa using k.2) (by norm_num) (by norm_num)
    simpa using hh
  · exfalso
    linarith [h.1.1,h.1.2.1,h.1.2.2,k.1.1,k.1.2.1,k.1.2.2,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2]
  · have hc : TargetSideSupport.SquareCorner p :=
      ⟨Or.inl k.1.1,Or.inl h.1.2.1⟩
    rw [if_pos hc]
    have hh := exterior_grid_angle p a b (6) (3) 9 (0) hne
      (by simpa using h.2) (by simpa using k.2) (by norm_num) (by norm_num)
    simpa using hh
  · exfalso
    linarith [h.1.1,h.1.2.1,h.1.2.2,k.1.1,k.1.2.1,k.1.2.2,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2]
  · have hn : ¬ TargetSideSupport.SquareCorner p := by
      intro hc
      rcases hc.1 with hc|hc <;> linarith [h.1.1,h.1.2.1,h.1.2.2,k.1.1,k.1.2.1,k.1.2.2,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2]
    rw [if_neg hn]
    have hh := exterior_grid_angle p a b (6) (6) 6 0 hne
      (by simpa using h.2) (by simpa using k.2) (by norm_num) (by norm_num)
    simpa using hh
  · exfalso
    linarith [h.1.1,h.1.2.1,h.1.2.2,k.1.1,k.1.2.1,k.1.2.2,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2]
  · exfalso
    linarith [h.1.1,h.1.2.1,h.1.2.2,k.1.1,k.1.2.1,k.1.2.2,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2]
  · have hc : TargetSideSupport.SquareCorner p :=
      ⟨Or.inr k.1.1,Or.inr h.1.2.1⟩
    rw [if_pos hc]
    have hh := exterior_grid_angle p a b (0) (-3) 9 (0) hne
      (by simpa using h.2) (by simpa using k.2) (by norm_num) (by norm_num)
    simpa using hh
  · exfalso
    linarith [h.1.1,h.1.2.1,h.1.2.2,k.1.1,k.1.2.1,k.1.2.2,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2]
  · have hn : ¬ TargetSideSupport.SquareCorner p := by
      intro hc
      rcases hc.1 with hc|hc <;> linarith [h.1.1,h.1.2.1,h.1.2.2,k.1.1,k.1.2.1,k.1.2.2,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2]
    rw [if_neg hn]
    have hh := exterior_grid_angle p a b (0) (0) 6 0 hne
      (by simpa using h.2) (by simpa using k.2) (by norm_num) (by norm_num)
    simpa using hh

/-- The triangle's three target vertices, with the exact existing
corner numbering. -/
theorem triangle_corner_iff (a : ℝ) (p : Plane) :
    (∃ i : Fin 3, p=corner a i) ↔
      p=(0,0) ∨ p=(a,0) ∨ p=(a/2,height a) := by
  constructor
  · rintro ⟨i,hi⟩
    fin_cases i <;> simp [corner,height] at hi ⊢ <;> tauto
  · rintro (h|h|h)
    · exact ⟨0,by simpa [corner] using h⟩
    · exact ⟨1,by simpa [corner] using h⟩
    · exact ⟨2,by simpa [corner,height] using h⟩

theorem left_bounds (a : ℝ) (ha : 0<a) (p : Plane)
    (hp : p∈ProblemStatement.triangle a) (h : TargetTriangleSides.leftSlack p=0) :
    0≤p.1 ∧ p.1≤a/2 := by
  have hmem := (TargetTriangleSides.mem_iff_slacks a ha p).mp hp
  have hk : 0<Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  unfold TargetTriangleSides.leftSlack at h
  unfold TargetTriangleSides.rightSlack at hmem
  refine ⟨(triangle_bounds ha hp).1,?_⟩
  by_contra! hn
  have hneg : Real.sqrt 3*(a-2*p.1)<0 := mul_neg_of_pos_of_neg hk (by linarith)
  nlinarith [hmem.2.2,hneg]

theorem right_bounds (a : ℝ) (ha : 0<a) (p : Plane)
    (hp : p∈ProblemStatement.triangle a) (h : TargetTriangleSides.rightSlack a p=0) :
    a/2≤p.1 ∧ p.1≤a := by
  have hmem := (TargetTriangleSides.mem_iff_slacks a ha p).mp hp
  have hk : 0<Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  unfold TargetTriangleSides.rightSlack at h
  unfold TargetTriangleSides.leftSlack at hmem
  refine ⟨?_,(triangle_bounds ha hp).2.1⟩
  by_contra! hn
  have hneg : Real.sqrt 3*(2*p.1-a)<0 := mul_neg_of_pos_of_neg hk (by linarith)
  nlinarith [hmem.2.1,hneg]

theorem base_left_point (p : Plane) (hy : p.2=0)
    (hl : TargetTriangleSides.leftSlack p=0) : p=(0,0) := by
  unfold TargetTriangleSides.leftSlack at hl
  rw [hy,sub_zero] at hl
  have hk : Real.sqrt 3≠0 := (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<3)).ne'
  exact Prod.ext ((mul_eq_zero.mp hl).resolve_left hk) hy

theorem base_right_point (a : ℝ) (p : Plane) (hy : p.2=0)
    (hr : TargetTriangleSides.rightSlack a p=0) : p=(a,0) := by
  unfold TargetTriangleSides.rightSlack at hr
  rw [hy,sub_zero] at hr
  have hk : Real.sqrt 3≠0 := (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<3)).ne'
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left hk)).symm hy

theorem left_right_point (a : ℝ) (p : Plane)
    (hl : TargetTriangleSides.leftSlack p=0)
    (hr : TargetTriangleSides.rightSlack a p=0) : p=(a/2,height a) := by
  unfold TargetTriangleSides.leftSlack at hl
  unfold TargetTriangleSides.rightSlack at hr
  have hk : Real.sqrt 3≠0 := (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<3)).ne'
  have he : Real.sqrt 3*(2*p.1-a)=0 := by nlinarith only [hl,hr]
  have hx : 2*p.1-a=0 := (mul_eq_zero.mp he).resolve_left hk
  have hx' : p.1=a/2 := by linarith
  apply Prod.ext
  · exact hx'
  · unfold height
    rw [hx'] at hl
    linarith

/-- At an actual triangle target corner the exterior sector is 10
units; at a side point it is 6. Both directions are supplied by the
same exterior face, not independent angular witnesses. -/
theorem triangle_exterior (s : ℝ) (hs : 0<s) (a p b : Plane)
    (ha : a∈ProblemStatement.triangle s) (hp : p∈ProblemStatement.triangle s)
    (hb : b∈ProblemStatement.triangle s) (hne : a≠p)
    (hi : TargetTriangleSides.CWStep s a p)
    (hj : TargetTriangleSides.CWStep s p b) :
    turn (displacement b p) (displacement a p) =
      (if (∃ i : Fin 3, p=corner s i) then 10 else 6)*(Real.pi/6) := by
  classical
  have h1 := triangle_step_phase s a p hi
  have h2 := triangle_step_phase s p b hj
  have ha' := triangle_bounds hs ha
  have hb' := triangle_bounds hs hb
  rcases h1 with h|h|h <;> rcases h2 with k|k|k
  · have hn : ¬ ∃ i : Fin 3, p=corner s i := by
      intro hc
      rcases (triangle_corner_iff s p).mp hc with hc|hc|hc
      · have hx := congrArg Prod.fst hc
        dsimp at hx
        linarith [k.1.2.2,hb'.1]
      · have hx := congrArg Prod.fst hc
        dsimp at hx
        linarith [h.1.2.2,ha'.2.1]
      · have hy := congrArg Prod.snd hc
        dsimp at hy
        have hh := height_pos hs
        linarith [h.1.2.1]
    rw [if_neg hn]
    have hh := exterior_grid_angle p a b (6) (6) 6 0 hne
      (by simpa using h.2) (by simpa using k.2) (by norm_num) (by norm_num)
    simpa using hh
  · have hc := base_left_point p h.1.2.1 k.1.1
    have hm : ∃ i : Fin 3, p=corner s i :=
      ⟨0,by simpa [corner,height] using hc⟩
    rw [if_pos hm]
    have hh := exterior_grid_angle p a b (6) (2) 10 (0) hne
      (by simpa using h.2) (by simpa using k.2) (by norm_num) (by norm_num)
    simpa using hh
  · have hc := base_right_point s p h.1.2.1 k.1.1
    have hx := congrArg Prod.fst hc
    dsimp at hx
    exfalso
    linarith [ha'.2.1,h.1.2.2]
  · have hc := base_left_point p k.1.1 h.1.2.1
    have hx := congrArg Prod.fst hc
    dsimp at hx
    exfalso
    linarith [ha'.1,h.1.2.2]
  · have hA := left_bounds s hs a ha h.1.1
    have hB := left_bounds s hs b hb k.1.2.1
    have hn : ¬ ∃ i : Fin 3, p=corner s i := by
      intro hc
      rcases (triangle_corner_iff s p).mp hc with hc|hc|hc <;>
        have hx := congrArg Prod.fst hc <;>
        dsimp at hx <;> linarith [hs,hA.1,hA.2,hB.1,hB.2,h.1.2.2,k.1.2.2]
    rw [if_neg hn]
    have hh := exterior_grid_angle p a b (2) (2) 6 0 hne
      (by simpa using h.2) (by simpa using k.2) (by norm_num) (by norm_num)
    simpa using hh
  · have hc := left_right_point s p h.1.2.1 k.1.1
    have hm : ∃ i : Fin 3, p=corner s i :=
      ⟨2,by simpa [corner,height] using hc⟩
    rw [if_pos hm]
    have hh := exterior_grid_angle p a b (2) (-2) 10 (0) hne
      (by simpa using h.2) (by simpa using k.2) (by norm_num) (by norm_num)
    simpa using hh
  · have hc := base_right_point s p k.1.1 h.1.2.1
    have hm : ∃ i : Fin 3, p=corner s i :=
      ⟨1,by simpa [corner,height] using hc⟩
    rw [if_pos hm]
    have hh := exterior_grid_angle p a b (-2) (6) 10 (-1) hne
      (by simpa using h.2) (by simpa using k.2) (by norm_num) (by norm_num)
    simpa using hh
  · have hc := left_right_point s p k.1.1 h.1.2.1
    have hx := congrArg Prod.fst hc
    dsimp at hx
    have hA := right_bounds s hs a ha h.1.1
    exfalso
    linarith [hA.1,h.1.2.2]
  · have hA := right_bounds s hs a ha h.1.1
    have hB := right_bounds s hs b hb k.1.2.1
    have hn : ¬ ∃ i : Fin 3, p=corner s i := by
      intro hc
      rcases (triangle_corner_iff s p).mp hc with hc|hc|hc <;>
        have hx := congrArg Prod.fst hc <;>
        dsimp at hx <;> linarith [hs,hA.1,hA.2,hB.1,hB.2,h.1.2.2,k.1.2.2]
    rw [if_neg hn]
    have hh := exterior_grid_angle p a b (-2) (-2) 6 0 hne
      (by simpa using h.2) (by simpa using k.2) (by norm_num) (by norm_num)
    simpa using hh

end
end PolygonDissection.TargetExteriorAngles
end

section
-- Source: PolygonDissection/CellProjectedAreaReadout.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.AreaSuccessorPrune
-- import hoisted: import PolygonDissection.LeafTrueRuns

/-! The projected area telescope reads the actual raw permutation
and its first returns for each owner. Its geometric premise is
collinearity after the scalar map at a skipped join. -/
namespace PolygonDissection.CellProjectedAreaReadout

open ProblemStatement OrientedArea CellOwnerWitness CellFaceOrder DirectedCells
open CellKernelIntervals
open scoped BigOperators Classical
noncomputable section

variable {I : Type*} [Fintype I] {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
variable {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
variable (D : Data n v s Q) (R : I → Plane → Prop)
variable (hit : ∀ i, ∃ d : FaceCell (s i), R i (D.start ⟨i,d⟩))

include hit in
theorem first_exists (a : Occurrence n s) :
    ∃ l k, Run D (R a.1) a l k ∧ R a.1 (D.finish l) := by
  rcases a with ⟨i,b⟩
  obtain ⟨c,hc⟩ := hit i
  let last := (D.face i).symm c
  obtain ⟨m,hm⟩ := D.reaches i b last
  apply exists_interval_of_iterate D (R i) ⟨i,b⟩ m
  rw [phi_iterate,hm,← D.phi_endpoint ⟨i,last⟩]
  change R i (D.start ⟨i,D.face i ((D.face i).symm c)⟩)
  simpa only [Equiv.apply_symm_apply] using hc

def firstLast (a : Occurrence n s) : Occurrence n s :=
  (first_exists D R hit a).choose

def firstFinish (a : Occurrence n s) : Plane := D.finish (firstLast D R hit a)

theorem first_spec (a : Occurrence n s) :
    ∃ k, Run D (R a.1) a (firstLast D R hit a) k ∧ R a.1 (firstFinish D R hit a) :=
  (first_exists D R hit a).choose_spec

theorem finish_of_stop (a : Occurrence n s) (h : R (D.phi a).1 (D.start (D.phi a))) :
    firstFinish D R hit a = D.start (D.phi a) := by
  have own : (D.phi a).1 = a.1 := by cases a <;> rfl
  have hf : R a.1 (D.finish a) := by simpa only [own,D.phi_endpoint] using h
  obtain ⟨k,hr,hs⟩ := first_spec D R hit a
  have eq := (interval_unique D (R a.1) hr hs (Run.single a) hf).1
  rw [firstFinish, eq, D.phi_endpoint]

theorem finish_of_skip (a : Occurrence n s) (h : ¬ R (D.phi a).1 (D.start (D.phi a))) :
    firstFinish D R hit a = firstFinish D R hit (D.phi a) := by
  have own : (D.phi a).1 = a.1 := by cases a <;> rfl
  have hf : ¬ R a.1 (D.finish a) := by simpa only [own,D.phi_endpoint] using h
  obtain ⟨k,hr,hs⟩ := first_spec D R hit a
  obtain ⟨j,ht,hu⟩ := first_spec D R hit (D.phi a)
  have eq := (interval_unique D (R a.1) hr hs (Run.step hf ht) hu).1
  exact congrArg D.finish eq

theorem finish_at_true_corner (a : LeafCornerOccurrences.Corner D)
    (hR : R a.val.1 = LeafRigidCorners.trueCorner (Q a.val.1)) :
    firstFinish D R hit a.val = D.start (LeafTrueRuns.nextTrue D a).val := by
  obtain ⟨k,hr,hs⟩ := first_spec D R hit a.val
  rw [hR] at hr hs
  have he := (LeafTrueRuns.trueRun_unique D a _ k hr hs).1
  rw [firstFinish,he,LeafTrueRuns.nextTrue_point]

variable {K : Type*} [Field K] [CharZero K]

theorem raw_sum_zero [Fintype (Occurrence n s)] (project : Plane → Point K) :
    (∑ a : Occurrence n s, wedge (project (D.start a)) (project (D.start (D.phi a)))) = 0 := by
  let A (a : Occurrence n s) := wedge (project (D.start a)) (project (D.start (D.phi a)))
  let e : Equiv.Perm (Occurrence n s) :=
    ⟨D.twin, D.twin, D.twin_involutive, D.twin_involutive⟩
  have h (a : Occurrence n s) : A (e a) = - A a := by
    change wedge (project (D.start (D.twin a))) (project (D.start (D.phi (D.twin a)))) =
      -wedge (project (D.start a)) (project (D.start (D.phi a)))
    have hp : D.start (D.twin a) = D.finish a := (D.twin_reverse a).1
    have hq : D.finish (D.twin a) = D.start a := (D.twin_reverse a).2
    simp only [D.phi_endpoint,hp,hq]
    exact wedge_swap _ _
  have he : (∑ a, A a) = -(∑ a, A a) := calc
    _ = ∑ a, A (e a) := (Equiv.sum_comp e A).symm
    _ = ∑ a, - A a := Finset.sum_congr rfl (fun a _ => h a)
    _ = _ := Finset.sum_neg_distrib A
  have hz : 2 * (∑ a, A a) = 0 := by rw [two_mul, eq_neg_iff_add_eq_zero.mp he]
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

theorem first_stop_sum_zero [Fintype (Occurrence n s)] (project : Plane → Point K)
    (hcol : ∀ a : Occurrence n s, ¬ R (D.phi a).1 (D.start (D.phi a)) →
      wedge (delta (project (D.start (D.phi a))) (project (D.start a)))
        (delta (project (firstFinish D R hit a)) (project (D.start a))) = 0) :
    (∑ a : Occurrence n s, if R a.1 (D.start a) then
      wedge (project (D.start a)) (project (firstFinish D R hit a)) else 0) = 0 := by
  classical
  let stop (a : Occurrence n s) := decide (R a.1 (D.start a))
  have ht := AreaSuccessorPrune.wedge_prune D.phi stop
    (fun a => project (D.start a)) (fun a => project (firstFinish D R hit a))
    (fun a h => congrArg project (finish_of_stop D R hit a (of_decide_eq_true h)))
    (fun a h => congrArg project (finish_of_skip D R hit a (of_decide_eq_false h)))
    (fun a h => hcol a (of_decide_eq_false h))
  simpa only [raw_sum_zero D project, stop, decide_eq_true_eq] using ht.symm

end
end PolygonDissection.CellProjectedAreaReadout

#print axioms PolygonDissection.CellProjectedAreaReadout.first_stop_sum_zero
end

section
-- Source: PolygonDissection/LeafLocalStops.lean
-- import hoisted: import PolygonDissection.LeafTrueRuns

/-! Local owner-specific stops used by the actual retained boundary readout. -/
namespace PolygonDissection.LeafSynchronizedStops
open ProblemStatement LeafRigidCorners LeafCornerOccurrences LeafTrueRuns
open CellOwnerWitness CellFaceOrder DirectedCells CellKernelCount
open CellKernelIntervals CellKernelRetained
noncomputable section

variable {I : Type*} [Fintype I] {n : I → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ}
  {Q : I → Set Plane} (D : Data n v s Q)

/-- Only the owner of this particular run must satisfy the predicate
implication. Other owners and other parts of the plane are irrelevant. -/
theorem run_change (P R : Plane → Prop) (i : I)
    (himp : ∀ d : Occurrence n s, d.1 = i →
      R (D.finish d) → P (D.finish d))
    {a l : Occurrence n s} {k : ℕ}
    (h : Run D P a l k) (ho : a.1 = i) : Run D R a l k := by
  induction h with
  | single a => exact Run.single a
  | @step a l k hmid tail ih =>
    exact Run.step (fun hr => hmid (himp a ho hr)) (ih ho)

section LocalStops

variable (K : Plane → Prop)
variable (hhit : ∀ i, ∃ a : FaceCell (s i), K (D.start ⟨i,a⟩))

/-- In an augmented retained partition, keep every true corner of
each real owner. The reverse implication is not required: a retained
T-junction may be flat for one of its incident owners. -/
theorem retained_true_run (a : Retained D K)
    (hkeep : ∀ d : Occurrence n s, d.1 = a.val.1 →
      trueCorner (Q d.1) (D.start d) → K (D.start d)) :
    Run D (trueCorner (Q a.val.1)) a.val
      (intervalLast D K hhit a.val) (intervalSteps D K hhit a.val) := by
  apply run_change D K (trueCorner (Q a.val.1)) a.val.1
    _ (interval_spec D K hhit a.val).1 rfl
  intro d hd ht
  rw [← D.phi_endpoint d] at ht ⊢
  apply hkeep (D.phi d) hd
  change trueCorner (Q d.1) (D.start (D.phi d))
  rwa [hd]

/-- The test for a single interval, not a global synchronized-stop
hypothesis. At an omitted ordinary interval the two endpoint stops
are true for that owner. Then first-return uniqueness identifies it
with the actual true edge, even if other intervals meet flat T's. -/
theorem retained_is_true (a : Retained D K)
    (hkeep : ∀ d : Occurrence n s, d.1 = a.val.1 →
      trueCorner (Q d.1) (D.start d) → K (D.start d))
    (ha : trueCorner (Q a.val.1) (D.start a.val))
    (hb : trueCorner (Q a.val.1) (D.finish (intervalLast D K hhit a.val))) :
    trueLast D (⟨a.val,ha⟩ : Corner D) = intervalLast D K hhit a.val := by
  exact (trueRun_unique D ⟨a.val,ha⟩ _ _
    (retained_true_run D K hhit a hkeep) hb).1.symm

end LocalStops
end
end PolygonDissection.LeafSynchronizedStops
end
