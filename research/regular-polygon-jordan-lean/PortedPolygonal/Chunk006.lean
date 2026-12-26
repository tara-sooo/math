-- MODIFIED source layout / imports for Lean 4.32.2 by the RegularJordan port.
-- Based on Kaito Ariga, kanicoro0/regular-polygon-dissection, 757b4a18eea87584707afe09edc34cd3d36325cd.
-- Apache-2.0. See the vendor license and attribution.
import Mathlib.Analysis.Convex.Topology
import PortedPolygonal.Chunk000
import PortedPolygonal.Chunk001
import PortedPolygonal.Chunk002
import PortedPolygonal.Chunk004
import PortedPolygonal.Chunk005

section
-- Source: PolygonDissection/LeafStraightRuns.lean
-- import hoisted: import PolygonDissection.LeafTrueRuns
-- import hoisted: import PolygonDissection.CellEdgeGraph

/-! A locally straight part of the boundary cannot turn back on itself.
The direction law is derived from the original exact subdivision, not
from a classified kernel, angle type, or additional dissection premise. -/
namespace PolygonDissection.LeafStraightRuns
open Set ProblemStatement ProblemNormalization LeafRigidCorners LeafRawBridge
open GeometricSubdivision LocalPolygonGeometry CellOwnerWitness CellFaceOrder
open DirectedCells CellIncidence CellEdgeGraph
noncomputable section

/-- A ray contained in the boundary has a sufficiently short initial
part in every open neighborhood of its base. -/
theorem short_ray (p a : Plane) (U : Set Plane) (hU : IsOpen U) (hp : p ∈ U) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ edgePoint p a t ∈ U := by
  have hc : Continuous (edgePoint p a) :=
    (continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.mul continuous_const))
  have ho := hU.preimage hc
  have hz : (0 : ℝ) ∈ edgePoint p a ⁻¹' U := by
    change edgePoint p a 0 ∈ U
    simpa [edgePoint] using hp
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp ho 0 hz
  let t := min ε 1 / 2
  have ht : 0 < t := half_pos (lt_min hε zero_lt_one)
  have hte : t < ε := by
    have h := min_le_left ε (1 : ℝ)
    dsimp [t] at *
    linarith
  have ht1 : t < 1 := by
    have h := min_le_right ε (1 : ℝ)
    dsimp [t] at *
    linarith
  refine ⟨t,ht,ht1,hball ?_⟩
  simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht] using hte

/-- Every incident boundary segment at a locally straight point has
its direction in the line of the local straightness witness. -/
theorem ray_on_local_line (P : Set Plane) (p a c d : Plane)
    (U : Set Plane) (hU : IsOpen U) (hpU : p ∈ U)
    (r : ℝ) (hp : p = edgePoint c d r)
    (hlocal : frontier P ∩ U = segment ℝ c d ∩ U)
    (ha : edgeSet p a ⊆ frontier P) :
    ∃ k : ℝ, a.1-p.1 = k*(d.1-c.1) ∧ a.2-p.2 = k*(d.2-c.2) := by
  obtain ⟨t,ht,ht1,htU⟩ := short_ray p a U hU hpU
  have hx : edgePoint p a t ∈ frontier P ∩ U :=
    ⟨ha ⟨t,⟨ht.le,ht1.le⟩,rfl⟩,htU⟩
  rw [hlocal,← SimplePolygonLocal.edgeSet_eq_segment] at hx
  obtain ⟨u,_,he⟩ := hx.1
  have hp1 := congrArg Prod.fst hp
  have hp2 := congrArg Prod.snd hp
  have he1 := congrArg Prod.fst he
  have he2 := congrArg Prod.snd he
  dsimp [edgePoint] at hp1 hp2 he1 he2
  refine ⟨(u-r)/t,?_,?_⟩
  · field_simp [ne_of_gt ht]
    nlinarith only [hp1,he1]
  · field_simp [ne_of_gt ht]
    nlinarith only [hp2,he2]

/-- Two nondegenerate rays in a locally straight frontier, with
disjoint relative interiors, necessarily point in opposite directions. -/
theorem straight_no_backtrack (P : Set Plane) (a p b : Plane)
    (ha : a ≠ p) (hb : b ≠ p) (hflat : locallyStraight P p)
    (hpa : edgeSet p a ⊆ frontier P) (hpb : edgeSet p b ⊆ frontier P)
    (hdis : ∀ t u : ℝ, 0 < t → t < 1 → 0 < u → u < 1 →
      edgePoint p a t ≠ edgePoint p b u) :
    ∃ k : ℝ, 0 < k ∧
      b.1-p.1 = k*(p.1-a.1) ∧ b.2-p.2 = k*(p.2-a.2) := by
  obtain ⟨U,hU,hpU,c,d,_,⟨r,_,_,hr⟩,hlocal⟩ := hflat
  rw [mix_eq_edgePoint] at hr
  obtain ⟨x,hx1,hx2⟩ := ray_on_local_line P p a c d U hU hpU r hr hlocal hpa
  obtain ⟨y,hy1,hy2⟩ := ray_on_local_line P p b c d U hU hpU r hr hlocal hpb
  have hx : x ≠ 0 := by
    intro h
    apply ha
    rw [h] at hx1 hx2
    apply Prod.ext <;> linarith
  have hy : y ≠ 0 := by
    intro h
    apply hb
    rw [h] at hy1 hy2
    apply Prod.ext <;> linarith
  let q := y/x
  have hq : q ≠ 0 := div_ne_zero hy hx
  have h1 : b.1-p.1 = q*(a.1-p.1) := by
    rw [hy1,hx1]
    dsimp [q]
    field_simp [hx] <;> ring
  have h2 : b.2-p.2 = q*(a.2-p.2) := by
    rw [hy2,hx2]
    dsimp [q]
    field_simp [hx] <;> ring
  have hneg : q < 0 := by
    by_contra hn
    have hpos : 0 < q := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hq)
    let t := min 1 q / 2
    have ht : 0 < t := half_pos (lt_min zero_lt_one hpos)
    have ht1 : t < 1 := by
      have h := min_le_left (1 : ℝ) q
      dsimp [t] at *
      linarith
    have htq : t < q := by
      have h := min_le_right (1 : ℝ) q
      dsimp [t] at *
      linarith
    have hu : 0 < t/q := div_pos ht hpos
    have hu1 : t/q < 1 := (div_lt_one hpos).mpr htq
    apply hdis t (t/q) ht ht1 hu hu1
    apply Prod.ext
    · change p.1+t*(a.1-p.1) = p.1+(t/q)*(b.1-p.1)
      rw [h1]
      field_simp [hq] <;> ring
    · change p.2+t*(a.2-p.2) = p.2+(t/q)*(b.2-p.2)
      rw [h2]
      field_simp [hq] <;> ring
  refine ⟨-q,neg_pos.mpr hneg,?_,?_⟩
  · rw [h1]
    ring
  · rw [h2]
    ring

section Actual
variable {I : Type*} {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
variable (D : Data n v s Q)

/-- A nontrue junction in the actual directed face has a positive
forward displacement ratio. A flat point may be a global branch. -/
theorem raw_flat_forward (V : Finset Plane)
    (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
      (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
      (x = v i l ∨ x = v i (ProblemStatement.next l)))
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V)
    (e : Occurrence n s) (hf : ¬ trueCorner (Q e.1) (D.finish e)) :
    ∃ k : ℝ, 0 < k ∧
      (D.finish (D.phi e)).1-(D.finish e).1 = k*((D.finish e).1-(D.start e).1) ∧
      (D.finish (D.phi e)).2-(D.finish e).2 = k*((D.finish e).2-(D.start e).2) := by
  let a := D.start e
  let p := D.finish e
  let b := D.finish (D.phi e)
  have hpa : edgeSet p a = occurrenceSet v s e := by
    rw [occurrence_support D e]
    dsimp [p,a]
    rw [SimplePolygonLocal.edgeSet_eq_segment,SimplePolygonLocal.edgeSet_eq_segment,segment_symm]
  have hpb : edgeSet p b = occurrenceSet v s (D.phi e) := by
    rw [occurrence_support D (D.phi e),D.phi_endpoint]
  have ha : a ≠ p := D.nondegenerate e.1 e.2
  have hbne : b ≠ p := by
    intro h
    exact D.nondegenerate (D.phi e).1 (D.phi e).2
      ((D.phi_endpoint e).trans h.symm)
  have hp : p ∈ frontier (Q e.1) := by
    apply cell_boundary V hb hex e
    rw [← hpa]
    exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [edgePoint]⟩
  have hflat : locallyStraight (Q e.1) p := by
    by_contra hh
    exact hf ⟨hp,hh⟩
  apply straight_no_backtrack (Q e.1) a p b ha hbne hflat
  · rw [hpa]
    exact cell_boundary V hb hex e
  · rw [hpb]
    exact cell_boundary V hb hex (D.phi e)
  · intro t u ht ht1 hu hu1 he
    let z := edgePoint p b u
    have hzB : z ∈ occurrenceSet v s (D.phi e) := by
      rw [← hpb]
      exact ⟨u,⟨hu.le,hu1.le⟩,rfl⟩
    have hzA : z ∈ occurrenceSet v s e := by
      rw [← hpa]
      exact ⟨t,⟨ht.le,ht1.le⟩,he⟩
    have hzV : z ∉ V := by
      intro hz
      have hh : z ∈ occurrenceSet v s (D.phi e) ∩ (V : Set Plane) := ⟨hzB,hz⟩
      rw [cell_endpoints D V hex (D.phi e),D.phi_endpoint] at hh
      rcases mem_insert_iff.mp hh with h | h
      · have h0 : u = 0 := edgePoint_injective p b hbne.symm
          (by simpa [z,p,edgePoint] using h)
        linarith
      · have h1 : u = 1 := edgePoint_injective p b hbne.symm
          (by simpa [z,b,edgePoint] using mem_singleton_iff.mp h)
        linarith
    have heq := same_owner_eq V hn hv hs hex hvmem e (D.phi e) rfl z hzV hzA hzB
    exact ha (by
      have hh := D.phi_endpoint e
      rw [← heq] at hh
      exact hh)

end Actual
end
end PolygonDissection.LeafStraightRuns
end

section
-- Source: PolygonDissection/LeafTruePermutation.lean
-- import hoisted: import PolygonDissection.LeafTrueRuns

/-! First return on true corners of a face. The proof compares
forward blocks using the injectivity of the raw permutation, without
reconstructing reverse blocks or assuming global degree two. -/
namespace PolygonDissection.LeafTruePermutation
open Set ProblemStatement LeafRigidCorners LeafCornerOccurrences LeafTrueRuns
open CellOwnerWitness CellFaceOrder DirectedCells CellKernelIntervals
noncomputable section

variable {I : Type*} [Fintype I] {n : I → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ}
  {Q : I → Set Plane}
variable (D : Data n v s Q)

theorem run_internal_not_retained (R : Plane → Prop)
    {a l : Occurrence n s} {k : ℕ} (h : Run D R a l k) :
    ∀ j : ℕ, 0 < j → j ≤ k →
      ¬ R (D.start (((D.phi : Occurrence n s → Occurrence n s)^[j]) a)) := by
  induction h with
  | single a =>
    intro j hj hk
    omega
  | @step a l k hmid tail ih =>
    intro j hj hk
    cases j with
    | zero => omega
    | succ j =>
      rw [Function.iterate_succ_apply]
      by_cases hz : j = 0
      · subst j
        change ¬ R (D.start (D.phi a))
        rw [D.phi_endpoint]
        exact hmid
      · exact ih j (by omega) (by omega)

/-- Two blocks starting at retained points and ending at the same
raw cell must have the same start. No assumption on the last finish. -/
theorem retained_start_unique (R : Plane → Prop)
    {a b l : Occurrence n s} {k m : ℕ}
    (ha : R (D.start a)) (hb : R (D.start b))
    (h : Run D R a l k) (g : Run D R b l m) : a = b := by
  have H : ∀ {x y : Occurrence n s} {u w : ℕ},
      R (D.start x) → Run D R x l u → Run D R y l w →
      u ≤ w → x = y := by
    intro x y u w hx hr hs huw
    have hu := run_iterate D R hr
    have hw := run_iterate D R hs
    have hinj : Function.Injective
        ((D.phi : Occurrence n s → Occurrence n s)^[u]) :=
      D.phi.injective.iterate u
    have he : x = ((D.phi : Occurrence n s → Occurrence n s)^[w-u]) y := by
      apply hinj
      rw [hu,← Function.iterate_add_apply]
      have hsum : u + (w-u) = w := by omega
      rw [hsum,hw]
    by_cases hz : u = w
    · simpa [hz] using he
    · exact False.elim ((run_internal_not_retained D R hs (w-u)
        (by omega) (by omega)) (he ▸ hx))
  rcases le_total k m with hkm | hmk
  · exact H ha h g hkm
  · exact (H hb g h hmk).symm

theorem nextTrue_injective : Function.Injective (nextTrue D) := by
  intro a b h
  have hl : trueLast D a = trueLast D b := by
    apply D.phi.injective
    exact congrArg Subtype.val h
  have ho : a.val.1 = b.val.1 :=
    (nextTrue_owner D a).symm.trans
      ((congrArg (fun c : Corner D => c.val.1) h).trans (nextTrue_owner D b))
  have hg := (trueRun_spec D b).1
  rw [← ho,← hl] at hg
  apply Subtype.ext
  exact retained_start_unique D (trueCorner (Q a.val.1))
    a.property (ho.symm ▸ b.property) (trueRun_spec D a).1 hg

theorem nextTrue_bijective : Function.Bijective (nextTrue D) := by
  classical
  letI : Fintype (Corner D) := Fintype.ofFinite _
  exact ⟨nextTrue_injective D,
    Finite.surjective_of_injective (nextTrue_injective D)⟩

def truePerm : Equiv.Perm (Corner D) :=
  Equiv.ofBijective (nextTrue D) (nextTrue_bijective D)

end
end PolygonDissection.LeafTruePermutation
end

section
-- Source: PolygonDissection/TargetActualAngle.lean
-- import hoisted: import PolygonDissection.TargetExteriorAngles
-- import hoisted: import PolygonDissection.CellAngularFiber

/-! Actual exterior angular values on the SAME raw vertex fiber
used for local angle sums and the later VD demand. Draft. -/
namespace PolygonDissection.TargetActualAngle
open Set AffineSectorTransport GeometricSubdivision
open CellOwnerWitness CellFaceOrder DirectedCells CellIncidence
open CellAngularFiber DirectedAngle RigidRayAction
open TargetCornerOwnership TargetExteriorAngles
noncomputable section
local instance (p : Plane) : Decidable (TargetSideSupport.SquareCorner p) := Classical.propDecidable _

variable {A : Type*} [Fintype A]
  {n : Option A → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : Option A → Set Plane}
  (D : Data n v s Q)

/-- The two rays of the exterior sector use the actual previous and
current face cells, with the previous one reversed. -/
theorem sector_eq_boundary_turn (p : Plane) (d : Fiber D p) :
    sectorAngle D p d =
      turn (displacement (D.finish d.val) p)
        (displacement (D.start (D.phi.symm d.val)) p) := by
  have he : (ccw D p d).val=D.twin (D.phi.symm d.val) := rfl
  change turn (displacement (D.finish d.val) (D.start d.val))
    (displacement (D.finish (ccw D p d).val) (D.start (ccw D p d).val))=_
  have h1 : D.start (D.twin (D.phi.symm d.val))=D.finish (D.phi.symm d.val) :=
    (D.twin_reverse _).1
  have h2 : D.finish (D.twin (D.phi.symm d.val))=D.start (D.phi.symm d.val) :=
    (D.twin_reverse _).2
  have h3 : D.finish (D.phi.symm d.val)=D.start d.val := by
    rw [← D.phi_endpoint (D.phi.symm d.val),Equiv.apply_symm_apply]
  rw [he,h1,h2,h3,d.property]

theorem exterior_neighbors (V : Finset Plane) (X : Set Plane)
    (hb : ∀ i, frontier (Q i)=⋃ j, ProblemStatement.edge (v i) j)
    (hex : ∀ i j t, t ∈ s i j ↔ 0≤t ∧ t≤1 ∧
      edgePoint (v i j) (v i (ProblemStatement.next j)) t∈V)
    (hfront : frontier (Q none)=frontier X) (hclosed : IsClosed X)
    (p : Plane) (d : Fiber D p) (ho : d.val.1=none) :
    (D.phi.symm d.val).1=none ∧
      D.finish (D.phi.symm d.val)=p ∧
      D.start (D.phi.symm d.val)∈X ∧ p∈X ∧ D.finish d.val∈X ∧
      D.start (D.phi.symm d.val)≠p := by
  let e := D.phi.symm d.val
  have he : e.1=none := ho
  have hp : D.finish e=p := by
    rw [← D.phi_endpoint e]
    change D.start (D.phi (D.phi.symm d.val))=p
    rw [Equiv.apply_symm_apply,d.property]
  have hf := cell_boundary V hb hex e
  rw [he,hfront] at hf
  have hg := cell_boundary V hb hex d.val
  rw [ho,hfront] at hg
  have hA := hf (endpoint_membership D V hex e).1.1
  have hP := hg (endpoint_membership D V hex d.val).1.1
  have hB := hg (endpoint_membership D V hex d.val).2.1
  rw [hclosed.frontier_eq] at hA hP hB
  rw [d.property] at hP
  refine ⟨he,hp,hA.1,hP.1,hB.1,?_⟩
  exact fun h => D.nondegenerate e.1 e.2 (h.trans hp.symm)

/-- The actual square exterior sector is the complementary angle
of the target interior. Values use 30-degree units, just as the
existing LeafComponentBalance demand. -/
theorem raw_square_angle (V : Finset Plane)
    (hb : ∀ i, frontier (Q i)=⋃ j, ProblemStatement.edge (v i) j)
    (hex : ∀ i j t, t ∈ s i j ↔ 0≤t ∧ t≤1 ∧
      edgePoint (v i j) (v i (ProblemStatement.next j)) t∈V)
    (hfront : frontier (Q none)=frontier (ProblemStatement.square 1))
    (hdis : Disjoint (ProblemStatement.square 1) (interior (Q none)))
    (hclosed : IsClosed (ProblemStatement.square 1))
    (hconv : Convex ℝ (ProblemStatement.square 1))
    (p : Plane) (d : Fiber D p) (ho : d.val.1=none) :
    sectorAngle D p d =
      (if TargetSideSupport.SquareCorner p then 9 else 6)*(Real.pi/6) := by
  obtain ⟨he,hp,hA,hP,hB,hne⟩ :=
    exterior_neighbors D V _ hb hex hfront hclosed p d ho
  have hi := TargetSideSupport.raw_square_clockwise D V hb hex hfront hdis
    hclosed hconv (D.phi.symm d.val) he
  have hj := TargetSideSupport.raw_square_clockwise D V hb hex hfront hdis
    hclosed hconv d.val ho
  rw [hp] at hi
  rw [d.property] at hj
  rw [sector_eq_boundary_turn]
  exact square_exterior _ _ _ hA hP hB hne hi hj

theorem raw_triangle_angle (V : Finset Plane) (a : ℝ) (ha : 0<a)
    (hb : ∀ i, frontier (Q i)=⋃ j, ProblemStatement.edge (v i) j)
    (hex : ∀ i j t, t ∈ s i j ↔ 0≤t ∧ t≤1 ∧
      edgePoint (v i j) (v i (ProblemStatement.next j)) t∈V)
    (hfront : frontier (Q none)=frontier (ProblemStatement.triangle a))
    (hdis : Disjoint (ProblemStatement.triangle a) (interior (Q none)))
    (p : Plane) (d : Fiber D p) (ho : d.val.1=none) :
    sectorAngle D p d =
      (if (∃ i : Fin 3, p=corner a i) then 10 else 6)*(Real.pi/6) := by
  obtain ⟨he,hp,hA,hP,hB,hne⟩ :=
    exterior_neighbors D V _ hb hex hfront (TargetTriangleSides.triangle_closed a ha) p d ho
  have hi := TargetTriangleSides.raw_triangle_clockwise D V a ha hb hex hfront hdis
    (D.phi.symm d.val) he
  have hj := TargetTriangleSides.raw_triangle_clockwise D V a ha hb hex hfront hdis d.val ho
  rw [hp] at hi
  rw [d.property] at hj
  rw [sector_eq_boundary_turn]
  exact triangle_exterior a ha _ _ _ hA hP hB hne hi hj

end
end PolygonDissection.TargetActualAngle
end

section
-- Source: PolygonDissection/LeafRayUniqueness.lean
-- import hoisted: import PolygonDissection.LeafStraightRuns

/-! Intrinsic maximality on a ray. No subdivision or angle data. -/
namespace PolygonDissection.LeafRayUniqueness
open Set ProblemStatement LeafRigidCorners LeafTrueEdges
open GeometricSubdivision LocalPolygonGeometry
noncomputable section

theorem trueEdge_same_ray (P : Set Plane) (a b c : Plane)
    (hb : trueEdge P a b) (hc : trueEdge P a c)
    (k : ℝ) (hk : 0 < k)
    (hx : c.1-a.1 = k*(b.1-a.1))
    (hy : c.2-a.2 = k*(b.2-a.2)) : b = c := by
  rcases lt_trichotomy k 1 with hlt | he | hgt
  · have hm : c ∈ segment ℝ a b := by
      rw [← SimplePolygonLocal.edgeSet_eq_segment]
      refine ⟨k,⟨hk.le,hlt.le⟩,?_⟩
      apply Prod.ext
      · change a.1+k*(b.1-a.1) = c.1
        linarith
      · change a.2+k*(b.2-a.2) = c.2
        linarith
    rcases hb.2.2.2.2 c hm hc.2.2.1 with h | h
    · exact (hc.1 h.symm).elim
    · exact h.symm
  · rw [he,one_mul] at hx hy
    apply Prod.ext <;> linarith
  · have hm : b ∈ segment ℝ a c := by
      rw [← SimplePolygonLocal.edgeSet_eq_segment]
      refine ⟨1/k,⟨div_nonneg zero_le_one hk.le,(div_le_one hk).mpr hgt.le⟩,?_⟩
      apply Prod.ext
      · change a.1+1/k*(c.1-a.1) = b.1
        rw [hx]
        field_simp [ne_of_gt hk] <;> ring
      · change a.2+1/k*(c.2-a.2) = b.2
        rw [hy]
        field_simp [ne_of_gt hk] <;> ring
    rcases hc.2.2.2.2 b hm hb.2.2.1 with h | h
    · exact (hb.1 h.symm).elim
    · exact h

end
end PolygonDissection.LeafRayUniqueness
end

section
-- Source: PolygonDissection/LeafTrueCycle.lean
-- import hoisted: import PolygonDissection.LeafTruePermutation

/-! Propagate a predicate through true corners of one actual owner.
The raw face is already known to be one cycle. Skip its flat
occurrences by the existing first-return theorem; no extra cycle
enumeration or true-edge geometry is needed. -/
namespace PolygonDissection.LeafTrueCycle
open ProblemStatement LeafRigidCorners LeafCornerOccurrences LeafTrueRuns
open CellOwnerWitness CellFaceOrder DirectedCells CellKernelIntervals
open LeafTruePermutation
noncomputable section

variable {A : Type*} [Fintype A] {n : A → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ}
  {Q : A → Set Plane} (D : Data n v s Q)

theorem prefix_good (P : Corner D → Prop)
    (hstep : ∀ a, P a → P (nextTrue D a)) (a : Corner D)
    (ha : P a) (m : ℕ) :
    ∃ b : Corner D, ∃ k, P b ∧
      Run D (trueCorner (Q b.val.1)) b.val
        (((D.phi : Occurrence n s → Occurrence n s)^[m]) a.val) k := by
  induction m with
  | zero => exact ⟨a,0,ha,Run.single _⟩
  | succ m ih =>
    obtain ⟨b,k,hb,hr⟩ := ih
    let d := ((D.phi : Occurrence n s → Occurrence n s)^[m]) a.val
    change Run D (trueCorner (Q b.val.1)) b.val d k at hr
    rw [Function.iterate_succ_apply']
    change ∃ c : Corner D, ∃ l, P c ∧
      Run D (trueCorner (Q c.val.1)) c.val (D.phi d) l
    by_cases h : trueCorner (Q b.val.1) (D.finish d)
    · have he := (trueRun_unique D b d k hr h).1
      rw [he]
      exact ⟨nextTrue D b,0,hstep b hb,Run.single _⟩
    · exact ⟨b,k+1,hb,run_snoc D _ hr h⟩

/-- A property preserved by nextTrue holds at every true corner of
the same owner once it holds at any one true corner. -/
theorem owner_propagate (P : Corner D → Prop)
    (hstep : ∀ a, P a → P (nextTrue D a))
    (a b : Corner D) (ho : a.val.1 = b.val.1) (ha : P a) : P b := by
  have hreach : ∃ m, ((D.phi : Occurrence n s → Occurrence n s)^[m]) a.val = b.val := by
    rcases a with ⟨⟨i,x⟩,hx⟩
    rcases b with ⟨⟨j,y⟩,hy⟩
    change i = j at ho
    subst j
    obtain ⟨m,hm⟩ := D.reaches i x y
    exact ⟨m,by rw [phi_iterate,hm]⟩
  obtain ⟨m,hm⟩ := hreach
  obtain ⟨c,k,hc,hr⟩ := prefix_good D P hstep a ha m
  rw [hm] at hr
  have he : c.val.1 = b.val.1 := run_owner D _ hr
  have hb : trueCorner (Q c.val.1) (D.start b.val) := he.symm ▸ b.property
  have hcb : c = b := Subtype.ext
    (retained_start_unique D (trueCorner (Q c.val.1))
      c.property hb hr (Run.single b.val))
  exact hcb ▸ hc

end
end PolygonDissection.LeafTrueCycle
end

section
-- Source: PolygonDissection/LeafTrueRunSegments.lean
-- import hoisted: import PolygonDissection.LeafStraightRuns

/-! The first retained true-corner run is an intrinsic true edge.
Every step is on the same original raw face. Positive displacement
and the absence of intermediate true corners are proved together. -/
namespace PolygonDissection.LeafTrueRunSegments
open Set ProblemStatement LeafRigidCorners LeafRawBridge LeafTrueEdges
open GeometricSubdivision LocalPolygonGeometry CellOwnerWitness CellFaceOrder
open DirectedCells CellIncidence CellEdgeGraph CellKernelIntervals
open LeafCornerOccurrences LeafTrueRuns LeafStraightRuns
noncomputable section

/-- Positive continuation gives an exact covering of the long chord
by the two constituent segments (only this inclusion is needed). -/
theorem positive_join_cover (a p b : Plane) (k : ℝ) (hk : 0 < k)
    (hx : b.1-p.1 = k*(p.1-a.1))
    (hy : b.2-p.2 = k*(p.2-a.2)) :
    edgeSet a b ⊆ edgeSet a p ∪ edgeSet p b := by
  have hx' : b.1-a.1 = (1+k)*(p.1-a.1) := by
    calc
      b.1-a.1 = (b.1-p.1)+(p.1-a.1) := by ring
      _ = _ := by rw [hx]; ring
  have hy' : b.2-a.2 = (1+k)*(p.2-a.2) := by
    calc
      b.2-a.2 = (b.2-p.2)+(p.2-a.2) := by ring
      _ = _ := by rw [hy]; ring
  rintro z ⟨t,ht,rfl⟩
  let u := (1+k)*t
  have hu0 : 0 ≤ u := mul_nonneg (by linarith) ht.1
  have huk : u ≤ 1+k := by
    dsimp [u]
    nlinarith [mul_nonneg hk.le (sub_nonneg.mpr ht.2)]
  by_cases hu : u ≤ 1
  · left
    refine ⟨u,⟨hu0,hu⟩,?_⟩
    apply Prod.ext
    · change a.1+u*(p.1-a.1) = a.1+t*(b.1-a.1)
      rw [hx']
      dsimp [u]
      ring
    · change a.2+u*(p.2-a.2) = a.2+t*(b.2-a.2)
      rw [hy']
      dsimp [u]
      ring
  · right
    have hq0 : 0 ≤ (u-1)/k := div_nonneg (by linarith) hk.le
    have hq1 : (u-1)/k ≤ 1 := (div_le_one hk).mpr (by linarith)
    refine ⟨(u-1)/k,⟨hq0,hq1⟩,?_⟩
    apply Prod.ext
    · change p.1+(u-1)/k*(b.1-p.1) = a.1+t*(b.1-a.1)
      rw [hx,hx']
      dsimp [u]
      field_simp [ne_of_gt hk] <;> ring
    · change p.2+(u-1)/k*(b.2-p.2) = a.2+t*(b.2-a.2)
      rw [hy,hy']
      dsimp [u]
      field_simp [ne_of_gt hk] <;> ring

section Actual
variable {I : Type*} [Fintype I] {n : I → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ}
  {Q : I → Set Plane}
variable (D : Data n v s Q) (V : Finset Plane)
variable (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
variable (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
variable (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
  (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
  (x = v i l ∨ x = v i (ProblemStatement.next l)))
variable (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
  edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
variable (hvmem : ∀ i k, v i k ∈ V)

include hn hv hb hs hex hvmem in
theorem raw_trueCorner_endpoint (a : Occurrence n s) (p : Plane)
    (hp : p ∈ edgeSet (D.start a) (D.finish a))
    (hc : trueCorner (Q a.1) p) :
    p = D.start a ∨ p = D.finish a := by
  obtain ⟨k,hk⟩ := trueCorner_is_raw_vertex (Q a.1) (v a.1)
    (hn a.1) (hv a.1) (hb a.1) (hs a.1) p hc
  have hpV : p ∈ V := hk ▸ hvmem a.1 k
  have hmem : p ∈ occurrenceSet v s a ∩ (V : Set Plane) :=
    ⟨(occurrence_support D a).symm ▸ hp,hpV⟩
  rw [cell_endpoints D V hex a] at hmem
  simpa only [mem_insert_iff,mem_singleton_iff] using hmem

include hn hv hb hs hex hvmem in
/-- Strong induction invariant on the existing raw face block:
the displacement is a positive multiple of the first cell, the
chord is contained in the frontier, and true corners can occur only
at its endpoints. No retained-kernel degree condition is used. -/

theorem trueRun_chord (i : I) {a l : Occurrence n s} {m : ℕ}
    (h : Run D (trueCorner (Q i)) a l m) (ho : a.1 = i) :
    ∃ c : ℝ, 0 < c ∧
      (D.finish l).1-(D.start a).1 = c*((D.finish a).1-(D.start a).1) ∧
      (D.finish l).2-(D.start a).2 = c*((D.finish a).2-(D.start a).2) ∧
      edgeSet (D.start a) (D.finish l) ⊆ frontier (Q i) ∧
      ∀ p ∈ edgeSet (D.start a) (D.finish l), trueCorner (Q i) p →
        p = D.start a ∨ p = D.finish l := by
  induction h with
  | single a =>
    refine ⟨1,zero_lt_one,by ring,by ring,?_,?_⟩
    · rw [← occurrence_support D a,← ho]
      exact cell_boundary V hb hex a
    · intro p hp hc
      exact raw_trueCorner_endpoint D V hn hv hb hs hex hvmem a p hp (ho.symm ▸ hc)
  | @step a l m hmid tail ih =>
    have ho' : (D.phi a).1 = i := ho
    obtain ⟨c,hc,hx,hy,hsub,hend⟩ := ih ho'
    rw [D.phi_endpoint] at hx hy hsub hend
    have hf : ¬ trueCorner (Q a.1) (D.finish a) := by
      rw [ho]
      exact hmid
    obtain ⟨r,hr,hx',hy'⟩ := raw_flat_forward D V hn hv hb hs hex hvmem a hf
    have Hx : (D.finish l).1-(D.finish a).1 =
        (c*r)*((D.finish a).1-(D.start a).1) := by
      rw [hx,hx']
      ring
    have Hy : (D.finish l).2-(D.finish a).2 =
        (c*r)*((D.finish a).2-(D.start a).2) := by
      rw [hy,hy']
      ring
    have hcover := positive_join_cover (D.start a) (D.finish a) (D.finish l)
      (c*r) (mul_pos hc hr) Hx Hy
    refine ⟨1+c*r,by linarith [mul_pos hc hr],?_,?_,?_,?_⟩
    · calc
        (D.finish l).1-(D.start a).1 =
          ((D.finish l).1-(D.finish a).1)+((D.finish a).1-(D.start a).1) := by ring
        _ = _ := by rw [Hx]; ring
    · calc
        (D.finish l).2-(D.start a).2 =
          ((D.finish l).2-(D.finish a).2)+((D.finish a).2-(D.start a).2) := by ring
        _ = _ := by rw [Hy]; ring
    · intro p hp
      rcases hcover hp with hp' | hp'
      · rw [← occurrence_support D a] at hp'
        rw [← ho]
        exact cell_boundary V hb hex a hp'
      · exact hsub hp'
    · intro p hp htrue
      rcases hcover hp with hp' | hp'
      · rcases raw_trueCorner_endpoint D V hn hv hb hs hex hvmem a p hp'
          (ho.symm ▸ htrue) with he | he
        · exact Or.inl he
        · exact False.elim (hmid (he ▸ htrue))
      · rcases hend p hp' htrue with he | he
        · exact False.elim (hmid (he ▸ htrue))
        · exact Or.inr he

include hn hv hb hs hex hvmem in
/-- Nonreturn also holds when either endpoint is flat for its owner. -/
theorem trueRun_nonreturn {a l : Occurrence n s} {k : ℕ}
    (h : Run D (trueCorner (Q a.1)) a l k) : D.start a ≠ D.finish l := by
  obtain ⟨c,hc,hx,hy,_,_⟩ := trueRun_chord D V hn hv hb hs hex hvmem a.1 h rfl
  intro he
  rw [← he, sub_self] at hx hy
  have hx0 := sub_eq_zero.mp ((mul_eq_zero.mp hx.symm).resolve_left (ne_of_gt hc))
  have hy0 := sub_eq_zero.mp ((mul_eq_zero.mp hy.symm).resolve_left (ne_of_gt hc))
  exact D.nondegenerate a.1 a.2 (Prod.ext hx0.symm hy0.symm)

include hn hv hb hs hex hvmem in
theorem nextTrue_edge (a : Corner D) :
    trueEdge (Q a.val.1) (D.start a.val) (D.start (nextTrue D a).val) := by
  rw [nextTrue_point]
  obtain ⟨c,hc,hx,hy,hsub,hend⟩ :=
    trueRun_chord D V hn hv hb hs hex hvmem a.val.1 (trueRun_spec D a).1 rfl
  refine ⟨?_,a.property,(trueRun_spec D a).2,?_,?_⟩
  · intro h
    have hx0 : (D.finish a.val).1 = (D.start a.val).1 := by
      have h0 : c*((D.finish a.val).1-(D.start a.val).1) = 0 := by
        rw [← hx,← h]
        ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (ne_of_gt hc))
    have hy0 : (D.finish a.val).2 = (D.start a.val).2 := by
      have h0 : c*((D.finish a.val).2-(D.start a.val).2) = 0 := by
        rw [← hy,← h]
        ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (ne_of_gt hc))
    exact D.nondegenerate a.val.1 a.val.2 (Prod.ext hx0.symm hy0.symm)
  · rw [← SimplePolygonLocal.edgeSet_eq_segment]
    exact hsub
  · rw [← SimplePolygonLocal.edgeSet_eq_segment]
    exact hend

end Actual
end
end PolygonDissection.LeafTrueRunSegments

#print axioms PolygonDissection.LeafTrueRunSegments.trueRun_nonreturn
end

section
-- Source: PolygonDissection/CellBoundaryTrueReadout.lean
-- import hoisted: import PolygonDissection.CellBoundaryChain
-- import hoisted: import PolygonDissection.CellKernelFaces
-- import hoisted: import PolygonDissection.LeafLocalStops
-- import hoisted: import PolygonDissection.LeafTrueRunSegments

/-! Actual retained face -> intrinsic true successor, for the existing
shortFinish correction (zero, one, or two consecutive flat stops).
This is a narrow unbuilt adapter, not another boundary-chain theorem.
Stage into PolygonDissection only after the cited imports are available. -/
namespace PolygonDissection.CellBoundaryTrueReadout
open Set ProblemStatement LeafRigidCorners LeafCornerOccurrences LeafTrueRuns
open CellOwnerWitness CellFaceOrder DirectedCells CellIncidence
open CellKernelCount CellKernelIntervals CellKernelFaces LeafSynchronizedStops
open scoped BigOperators
noncomputable section

variable {A : Type*} [Fintype A]
  {n : Option A → ℕ} {v : ∀ i, Fin (n i) → AffineSectorTransport.Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : Option A → Set AffineSectorTransport.Plane}
variable (D : Data n v s Q) (K : AffineSectorTransport.Plane → Prop)
variable (hhit : ∀ i, ∃ b : FaceCell (s i), K (D.start ⟨i,b⟩))
variable (hdeg : ∀ d, ¬ K (D.start d) → degree D (D.start d)=2)
variable (hkeep : ∀ d : Occurrence n s, d.1 ≠ none →
  trueCorner (Q d.1) (D.start d) → K (D.start d))

local notation "H" => Retained D K
local notation "L" => intervalLast D K hhit
local notation "N" => CellKernelFaces.next D K hhit

def facePerm : Equiv.Perm H :=
  Equiv.ofBijective N (next_bijective D K hhit hdeg)

theorem perm_apply (a : H) : facePerm D K hhit hdeg a = N a := rfl

theorem next_raw (a : H) : (N a).val = D.phi (L a.val) :=
  kernel_successor D K hhit a

theorem next_point (a : H) : D.start (N a).val = D.finish (L a.val) := by
  rw [next_raw D K hhit,D.phi_endpoint]

def stop (a : H) : Bool := by
  classical
  exact decide (a.val.1=none ∨ trueCorner (Q a.val.1) (D.start a.val))

theorem stop_real (a : H) (hr : a.val.1≠none) :
    stop D K a=true ↔ trueCorner (Q a.val.1) (D.start a.val) := by
  classical
  simp [stop,hr]

include hkeep in
theorem first_run (a : H) (hr : a.val.1≠none) :
    Run D (trueCorner (Q a.val.1)) a.val (L a.val)
      (intervalSteps D K hhit a.val) := by
  apply retained_true_run D K hhit a
  intro d ho ht
  exact hkeep d (by rwa [ho]) ht

include hkeep in
/-- Extend through a flat retained stop using the already defined
true-run relation. No direction/metric fact is used here. -/
theorem extend_run (a b : H) (hr : a.val.1≠none)
    (ho : b.val.1=a.val.1)
    {l : Occurrence n s} {k : ℕ}
    (h : Run D (trueCorner (Q a.val.1)) a.val l k)
    (hn : D.phi l=b.val)
    (hf : ¬ trueCorner (Q a.val.1) (D.start b.val)) :
    ∃ m, Run D (trueCorner (Q a.val.1)) a.val (L b.val) m := by
  have hb := first_run D K hhit hkeep b (by rwa [ho])
  rw [ho] at hb
  have hflat : ¬ trueCorner (Q a.val.1) (D.finish l) := by
    rw [← D.phi_endpoint l,hn]
    exact hf
  have h' := run_snoc D _ h hflat
  rw [hn] at h'
  exact ⟨_,run_concat D _ h' hb⟩

include hkeep hdeg in
/-- A passing owner's two K intervals have three different endpoints,
without recovering the old three-port star. The nonreturn premise is
supplied by the positive multiplier in LeafTrueRunSegments.trueRun_chord
and D.nondegenerate, even when either endpoint itself is flat.
Only the two selected arms are involved. -/
theorem flat_neighbors_distinct
    (hnever : ∀ (a l : Occurrence n s) (k : ℕ),
      Run D (trueCorner (Q a.1)) a l k → D.start a ≠ D.finish l)
    (f : H) (hr : f.val.1≠none)
    (hf : ¬ trueCorner (Q f.val.1) (D.start f.val)) :
    let p := (facePerm D K hhit hdeg).symm f
    let b := N f
    D.start p.val ≠ D.start f.val ∧
    D.start f.val ≠ D.start b.val ∧
    D.start p.val ≠ D.start b.val := by
  let p := (facePerm D K hhit hdeg).symm f
  let b := N f
  have hn : N p=f := (facePerm D K hhit hdeg).apply_symm_apply f
  have ho : f.val.1=p.val.1 := by
    have h := next_owner D K hhit p
    rwa [hn] at h
  have hpr : p.val.1≠none := fun h => hr (ho.trans h)
  have hp := first_run D K hhit hkeep p hpr
  have hq := first_run D K hhit hkeep f hr
  have hpf : D.start f.val=D.finish (L p.val) := by
    rw [← hn,next_point D K hhit]
  have hfb : D.start b.val=D.finish (L f.val) := next_point D K hhit f
  have hraw : D.phi (L p.val)=f.val :=
    (next_raw D K hhit p).symm.trans (congrArg Subtype.val hn)
  have hflat : ¬ trueCorner (Q p.val.1) (D.start f.val) := by
    rwa [← ho]
  obtain ⟨k,hk⟩ := extend_run D K hhit hkeep p f hpr ho hp hraw hflat
  refine ⟨?_,?_,?_⟩
  · rw [hpf]
    exact hnever _ _ _ hp
  · rw [hfb]
    exact hnever _ _ _ hq
  · rw [hfb]
    exact hnever _ _ _ hk

include hdeg in
/-- The two neighbors of an interior retained dart have internal
ports. For the flat correction this rules out the zero-port old
corners without recovering all three arms of the old star. -/
theorem interior_neighbors_have_ports (d : H)
    (hi : ¬ onExterior D (D.start d.val)) :
    0 < ports D (D.start ((facePerm D K hhit hdeg).symm d).val) ∧
      0 < ports D (D.start (N d).val) := by
  classical
  let a := (facePerm D K hhit hdeg).symm d
  have hnext : N a = d := (facePerm D K hhit hdeg).apply_symm_apply d
  have hraw := (next_raw D K hhit a).symm.trans (congrArg Subtype.val hnext)
  have hd : d.val.1 ≠ none := fun h => hi ⟨d.val, rfl, h⟩
  have hL : (L a.val).1 ≠ none := by
    have h : (D.phi (L a.val)).1 = d.val.1 :=
      congrArg (fun x : Occurrence n s => x.1) hraw
    change (L a.val).1 = d.val.1 at h
    rwa [h]
  have htL : (D.twin (L a.val)).1 ≠ none := by
    intro h
    apply hi
    refine ⟨D.twin (L a.val), ?_, h⟩
    rw [CellEdgeGraph.twin_start, ← D.phi_endpoint, hraw]
  have hports (p : AffineSectorTransport.Plane) (e : Occurrence n s)
      (hp : D.start e = p) (he : e.1 ≠ none) (hte : (D.twin e).1 ≠ none) :
      0 < ports D p := by
    unfold ports
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    refine ⟨e, @Finset.mem_univ _ (Fintype.ofFinite _) e, ?_⟩
    rw [if_pos ⟨hp, he, hte⟩]
    decide
  have ha := CellKernelConnectivity.block_owners D K hdeg
    (interval_spec D K hhit a.val).1
  refine ⟨hports _ a.val rfl (ha.1.symm ▸ hL) (ha.2.symm ▸ htL), ?_⟩
  have ht : (D.twin d.val).1 ≠ none := by
    intro h
    exact hi ⟨D.rho d.val, D.rho_start d.val, h⟩
  have hb := CellKernelConnectivity.block_owners D K hdeg
    (interval_spec D K hhit d.val).1
  apply hports _ (D.twin (L d.val))
  · rw [CellEdgeGraph.twin_start, next_point D K hhit]
  · exact hb.2 ▸ ht
  · rw [D.twin_involutive]
    exact hb.1 ▸ hd

section ActualTwoArms

open Set GeometricSubdivision
local notation "Plane" => AffineSectorTransport.Plane
variable (V : Finset Plane)
variable (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
variable (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
variable (hs : ∀ i k l, k ≠ l →
    ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
      (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
      (x = v i l ∨ x = v i (ProblemStatement.next l)))
variable (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
  edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
variable (hvmem : ∀ i k, v i k ∈ V)

include hn hv hb hs hex hvmem hkeep hdeg in
theorem actual_flat_neighbors_distinct (f : H) (hr : f.val.1 ≠ none)
    (hf : ¬ trueCorner (Q f.val.1) (D.start f.val)) :
    let p := (facePerm D K hhit hdeg).symm f
    let b := N f
    D.start p.val ≠ D.start f.val ∧
    D.start f.val ≠ D.start b.val ∧
    D.start p.val ≠ D.start b.val :=
  flat_neighbors_distinct D K hhit hdeg hkeep
    (fun _ _ _ h => LeafTrueRunSegments.trueRun_nonreturn D V hn hv hb hs hex hvmem h)
    f hr hf

end ActualTwoArms

/-- First true stop identifies the actual intrinsic true successor. -/
theorem read_run (a b : H) (ha : trueCorner (Q a.val.1) (D.start a.val))
    (ho : (N b).val.1=a.val.1)
    {k : ℕ} (h : Run D (trueCorner (Q a.val.1)) a.val (L b.val) k)
    (ht : trueCorner (Q (N b).val.1) (D.start (N b).val)) :
    D.start (nextTrue D (⟨a.val,ha⟩ : Corner D)).val =
      D.start (N b).val := by
  rw [ho,next_point D K hhit] at ht
  have he := (trueRun_unique D (⟨a.val,ha⟩ : Corner D) _ _ h ht).1
  rw [nextTrue_point,← he,next_point D K hhit]

include hkeep hdeg in
/-- The geometric first-return identity needed by the EXISTING
shortFinish telescope; works with two consecutive flat stops as well
as the one-flat Pair33 pilot. -/
theorem read_shortFinish (a : H) (hr : a.val.1≠none)
    (ha : trueCorner (Q a.val.1) (D.start a.val))
    (hthree : ∀ c : H, stop D K (N c)=false →
      stop D K (N (N c))=false → stop D K (N (N (N c)))=true) :
    D.start (nextTrue D (⟨a.val,ha⟩ : Corner D)).val =
      CellBoundaryChain.shortFinish (facePerm D K hhit hdeg)
        (fun c : H => D.start c.val) (stop D K) a := by
  let b := N a
  let c := N b
  let d := N c
  have hb : b.val.1=a.val.1 := next_owner D K hhit a
  have hc : c.val.1=a.val.1 := (next_owner D K hhit b).trans hb
  have hd : d.val.1=a.val.1 := (next_owner D K hhit c).trans hc
  have hbr : b.val.1≠none := by rwa [hb]
  have hcr : c.val.1≠none := by rwa [hc]
  have hdr : d.val.1≠none := by rwa [hd]
  have hrun := first_run D K hhit hkeep a hr
  cases hs : stop D K b with
  | true =>
    have ht := (stop_real D K b hbr).mp hs
    have he := read_run D K hhit a a ha hb hrun ht
    simpa only [CellBoundaryChain.shortFinish,perm_apply,show N a=b from rfl,
      hs,if_true] using he
  | false =>
    have hf : ¬ trueCorner (Q a.val.1) (D.start b.val) := by
      rw [← hb]
      intro ht
      have hh := (stop_real D K b hbr).mpr ht
      rw [hs] at hh
      contradiction
    obtain ⟨k,hk⟩ := extend_run D K hhit hkeep a b hr hb hrun
      (next_raw D K hhit a).symm hf
    cases hs' : stop D K c with
    | true =>
      have ht := (stop_real D K c hcr).mp hs'
      have he := read_run D K hhit a b ha hc hk ht
      simpa only [CellBoundaryChain.shortFinish,perm_apply,show N a=b from rfl,
        show N b=c from rfl,hs,hs',Bool.false_eq_true,if_false,if_true] using he
    | false =>
      have hf' : ¬ trueCorner (Q a.val.1) (D.start c.val) := by
        rw [← hc]
        intro ht
        have hh := (stop_real D K c hcr).mpr ht
        rw [hs'] at hh
        contradiction
      obtain ⟨k',hk'⟩ := extend_run D K hhit hkeep a c hr hc hk
        (next_raw D K hhit b).symm hf'
      have hs'' : stop D K d=true := hthree a hs hs'
      have ht := (stop_real D K d hdr).mp hs''
      have he := read_run D K hhit a c ha hd hk' ht
      simpa only [CellBoundaryChain.shortFinish,perm_apply,show N a=b from rfl,
        show N b=c from rfl,hs,hs',Bool.false_eq_true,if_false] using he

abbrev RealTrue := {c : Corner D // c.val.1≠none}
abbrev KeptTrue := {a : H // a.val.1≠none ∧
  trueCorner (Q a.val.1) (D.start a.val)}

/-- Same raw occurrence, hence no selected-leaf enumeration. -/
def trueStartEquiv : RealTrue D ≃ KeptTrue D K where
  toFun c := ⟨⟨c.val.val,hkeep c.val.val c.property c.val.property⟩,
    c.property,c.val.property⟩
  invFun a := ⟨⟨a.val.val,a.property.2⟩,a.property.1⟩
  left_inv c := Subtype.ext (Subtype.ext rfl)
  right_inv a := Subtype.ext (Subtype.ext rfl)

variable {M : Type*} [AddCommMonoid M]
variable (W : AffineSectorTransport.Plane → AffineSectorTransport.Plane → M)

include hkeep hdeg in
theorem true_sum [Fintype (RealTrue D)] [Fintype (KeptTrue D K)]
    (hthree : ∀ c : H, stop D K (N c)=false →
      stop D K (N (N c))=false → stop D K (N (N (N c)))=true) :
    (∑ c : RealTrue D, W (D.start c.val.val) (D.start (nextTrue D c.val).val)) =
    ∑ a : KeptTrue D K, W (D.start a.val.val)
      (CellBoundaryChain.shortFinish (facePerm D K hhit hdeg)
        (fun c : H => D.start c.val) (stop D K) a.val) := by
  apply Fintype.sum_equiv (trueStartEquiv D K hkeep)
  intro c
  let a := (trueStartEquiv D K hkeep) c
  change W (D.start a.val.val) (D.start (nextTrue D (⟨a.val.val,a.property.2⟩ :
    Corner D)).val) = W (D.start a.val.val)
      (CellBoundaryChain.shortFinish (facePerm D K hhit hdeg)
        (fun c : H => D.start c.val) (stop D K) a.val)
  rw [read_shortFinish D K hhit hdeg hkeep a.val a.property.1 a.property.2 hthree]

end
end PolygonDissection.CellBoundaryTrueReadout

#print axioms PolygonDissection.CellBoundaryTrueReadout.flat_neighbors_distinct
#print axioms PolygonDissection.CellBoundaryTrueReadout.read_shortFinish

#print axioms PolygonDissection.CellBoundaryTrueReadout.actual_flat_neighbors_distinct

#print axioms PolygonDissection.CellBoundaryTrueReadout.interior_neighbors_have_ports
end

section
-- Source: PolygonDissection/LeafIncidentRays.lean
-- import hoisted: import PolygonDissection.LeafTrueRunSegments
-- import hoisted: import PolygonDissection.LeafRayUniqueness

/-! The local boundary of the same owner has precisely the two
incident directed cells. This does not use the global vertex degree. -/
namespace PolygonDissection.LeafIncidentRays
open Set ProblemStatement LeafRigidCorners LeafTrueEdges LeafRawBridge
open GeometricSubdivision LocalPolygonGeometry CellOwnerWitness CellFaceOrder
open DirectedCells CellIncidence CellEdgeGraph LeafStraightRuns
noncomputable section

variable {I : Type*} [Fintype I] {n : I → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ}
  {Q : I → Set Plane}
variable (D : Data n v s Q) (V : Finset Plane)
variable (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
  edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)

include hex in
theorem incident_same_owner (d e : Occurrence n s)
    (ho : e.1 = d.1) (hp : D.start d ∈ occurrenceSet v s e) :
    e = d ∨ e = D.phi.symm d := by
  have hm : D.start d ∈ occurrenceSet v s e ∩ (V : Set Plane) :=
    ⟨hp,(endpoint_membership D V hex d).1.2⟩
  rw [cell_endpoints D V hex e] at hm
  rcases mem_insert_iff.mp hm with h | h
  · exact Or.inl (raw_owner_start_injective D e d ho h.symm)
  · have he : D.phi e = d :=
      raw_owner_start_injective D (D.phi e) d ho
        ((D.phi_endpoint e).trans (mem_singleton_iff.mp h).symm)
    exact Or.inr (by rw [← he, Equiv.symm_apply_apply])

variable (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
variable (hvmem : ∀ i k, v i k ∈ V)

include hex hb hvmem in
theorem incident_neighborhood (d : Occurrence n s) :
    ∃ U : Set Plane, IsOpen U ∧ D.start d ∈ U ∧
      ∀ x ∈ U, x ∈ frontier (Q d.1) →
        x ∈ occurrenceSet v s d ∨ x ∈ occurrenceSet v s (D.phi.symm d) := by
  classical
  letI : Fintype (Occurrence n s) := Fintype.ofFinite _
  let S := Finset.univ.filter (fun e : Occurrence n s => e.1 = d.1)
  obtain ⟨U,hU,hp,hlocal⟩ := finite_closed_localization S
    (occurrenceSet v s) (fun e _ => by
      rw [occurrence_support D e]
      exact edgeSet_isClosed _ _) (D.start d)
  refine ⟨U,hU,hp,?_⟩
  intro x hx hfront
  obtain ⟨e,he,hmem⟩ := LocalRotationCover.boundary_cell_cover Q n v s V hb hex hvmem d.1 x hfront
  have heS : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
  obtain ⟨f,hf,hfp,hfx⟩ :=
    (hlocal x hx).mp (mem_iUnion₂.mpr ⟨e,heS,hmem⟩)
  rcases incident_same_owner D V hex d f (Finset.mem_filter.mp hf).2 hfp with h | h
  · exact Or.inl (h ▸ hfx)
  · exact Or.inr (h ▸ hfx)

include hex hb hvmem in
/-- A nonzero segment starting at a boundary vertex has one of the
two incident rays, even if its far endpoint is not a raw vertex. -/
theorem boundary_segment_ray (d : Occurrence n s) (b : Plane)
    (hne : b ≠ D.start d)
    (hseg : edgeSet (D.start d) b ⊆ frontier (Q d.1)) :
    ∃ c : Plane, (c = D.finish d ∨ c = D.start (D.phi.symm d)) ∧
      ∃ k : ℝ, 0 < k ∧
        b.1-(D.start d).1 = k*(c.1-(D.start d).1) ∧
        b.2-(D.start d).2 = k*(c.2-(D.start d).2) := by
  obtain ⟨U,hU,hp,hlocal⟩ := incident_neighborhood D V hex hb hvmem d
  let p := D.start d
  obtain ⟨t,ht,ht1,htU⟩ := short_ray p b U hU hp
  have hz : edgePoint p b t ∈ frontier (Q d.1) :=
    hseg ⟨t,⟨ht.le,ht1.le⟩,rfl⟩
  have hback : D.finish (D.phi.symm d) = p := by
    rw [← D.phi_endpoint (D.phi.symm d),Equiv.apply_symm_apply]
  have H (c : Plane) (hc : edgePoint p b t ∈ edgeSet p c) :
      ∃ k : ℝ, 0 < k ∧ b.1-p.1 = k*(c.1-p.1) ∧
        b.2-p.2 = k*(c.2-p.2) := by
    obtain ⟨u,hu,he⟩ := hc
    have hu0 : 0 < u := by
      by_contra hn
      have hzero : u = 0 := le_antisymm (le_of_not_gt hn) hu.1
      subst u
      have he' : edgePoint p b t = edgePoint p b 0 := by
        simpa [edgePoint] using he.symm
      exact (ne_of_gt ht) (edgePoint_injective p b hne.symm he')
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    dsimp [edgePoint] at hx hy
    refine ⟨u/t,div_pos hu0 ht,?_,?_⟩
    · field_simp [ne_of_gt ht]
      nlinarith only [hx]
    · field_simp [ne_of_gt ht]
      nlinarith only [hy]
  rcases hlocal _ htU hz with h | h
  · rw [occurrence_support D d] at h
    exact ⟨D.finish d,Or.inl rfl,H _ h⟩
  · rw [occurrence_support D (D.phi.symm d),hback,
      SimplePolygonLocal.edgeSet_eq_segment,segment_symm,
      ← SimplePolygonLocal.edgeSet_eq_segment] at h
    exact ⟨D.start (D.phi.symm d),Or.inr rfl,H _ h⟩

end
end PolygonDissection.LeafIncidentRays
end

section
-- Source: PolygonDissection/LeafAngleSupply.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.CellAngularCircle
-- import hoisted: import PolygonDissection.RigidRayGerm
-- import hoisted: import PolygonDissection.CellAngleAccounting
-- import hoisted: import PolygonDissection.LeafIncidentRays
-- import hoisted: import PolygonDissection.LeafCornerOccurrences

/-! Joint geometry/leaf interface. Imports the original leaf definitions
at their exact source blobs. No replacement of trueCorner, Corner,
raw edges, or the actual rigid maps. Unbuilt integration draft. -/
namespace PolygonDissection.LeafAngleSupply
open Set GeometricSubdivision LocalPolygonGeometry
open CellOwnerWitness CellFaceOrder DirectedCells CellIncidence CellEdgeGraph
open CellOrientation CellAngleArc CellAngularFiber CellAngularCircle
open LeafRigidCorners LeafRawBridge LeafStraightRuns LeafTrueRunSegments
open LeafIncidentRays LeafCornerOccurrences
open DirectedAngle CellAngleAccounting RigidRayAction RigidRayGerm
open ProblemNormalization
noncomputable section
open scoped BigOperators

variable {I : Type*} [Fintype I] {n : I → ℕ}
  {v : ∀ i, Fin (n i) → AffineSectorTransport.Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ}
  {Q : I → Set AffineSectorTransport.Plane}
variable (D : Data n v s Q) (V : Finset AffineSectorTransport.Plane)
local notation "Plane" => AffineSectorTransport.Plane

variable (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
variable (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
variable (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩
    ProblemStatement.edge (v i) l,
    (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
    (x = v i l ∨ x = v i (ProblemStatement.next l)))
variable (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
    edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
variable (hvmem : ∀ i k, v i k ∈ V)
variable (hc : ∀ i, IsClosed (Q i))
variable (hreg : ∀ i, closure (interior (Q i))=Q i)
variable (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))

def rawAngle (d : Occurrence n s) : ℝ :=
  sectorAngle D (D.start d) ⟨d,rfl⟩

theorem prev_finish (d : Occurrence n s) :
    D.finish (D.phi.symm d)=D.start d := by
  rw [← D.phi_endpoint (D.phi.symm d),Equiv.apply_symm_apply]

theorem rawAngle_turn (d : Occurrence n s) :
    rawAngle D d=turn (displacement (D.finish d) (D.start d))
      (displacement (D.start (D.phi.symm d)) (D.start d)) := by
  unfold rawAngle sectorAngle
  rw [ccw_twin_prev D (D.start d) ⟨d,rfl⟩]
  change turn (displacement (D.finish d) (D.start d))
    (displacement (D.finish (D.twin (D.phi.symm d)))
      (D.start (D.twin (D.phi.symm d))))=_
  have h1 : D.start (D.twin (D.phi.symm d))=D.finish (D.phi.symm d) :=
    (D.twin_reverse _).1
  have h2 : D.finish (D.twin (D.phi.symm d))=D.start (D.phi.symm d) :=
    (D.twin_reverse _).2
  rw [h1,h2,prev_finish]

include hn hv hb hs hex hvmem hc hreg hdis in
/-- Discharge the neighborhood, left germ and raw avoidance premises
from the same exact witness used by LeafIncidentRays. -/
theorem full_local_sum (p : Plane) [Fintype (Fiber D p)] [Nonempty (Fiber D p)] :
    (∑ d : Fiber D p, sectorAngle D p d)=2*Real.pi := by
  exact actual_fiber_angle_sum D p
    (directed_left_all D V hn hv hb hs hex hc hreg) hc hdis
    (incident_neighborhood D V hex hb hvmem)
    (interior_avoids_raw V hb hex hc hreg hdis)

theorem displacement_ne (p a : Plane) (hne : p≠a) : displacement a p≠0 := by
  intro h
  have hx := congrArg Complex.re h
  have hy := congrArg Complex.im h
  apply hne
  apply Prod.ext
  · change a.1-p.1=0 at hx
    exact (sub_eq_zero.mp hx).symm
  · change a.2-p.2=0 at hy
    exact (sub_eq_zero.mp hy).symm

include hn hv hb hs hex hvmem in
/-- At a flat raw occurrence the existing leaf direction law gives
opposite outward rays. The converse uses the same local frontier
and the already proved positive_join_cover, not a new corner notion. -/
theorem flat_iff (d : Occurrence n s) :
    ¬ trueCorner (Q d.1) (D.start d) ↔ rawAngle D d=Real.pi := by
  let e := D.phi.symm d
  let p := D.start d
  let a := D.start e
  let b := D.finish d
  have hp : D.finish e=p := prev_finish D d
  have he : D.phi e=d := D.phi.apply_symm_apply d
  have ho : e.1=d.1 := rfl
  have hap : a≠p := by
    change D.start e≠p
    rw [← hp]
    exact D.nondegenerate e.1 e.2
  have hpb : p≠b := D.nondegenerate d.1 d.2
  have hfront : p∈frontier (Q d.1) :=
    cell_boundary V hb hex d (endpoint_membership D V hex d).1.1
  rw [rawAngle_turn]
  change ¬ trueCorner (Q d.1) p ↔ turn (displacement b p) (displacement a p)=Real.pi
  rw [turn_pi_iff_opposite _ _ (displacement_ne p b hpb) (displacement_ne p a hap.symm)]
  constructor
  · intro hf
    have hf' : ¬ trueCorner (Q e.1) (D.finish e) := by rwa [ho,hp]
    obtain ⟨k,hk,hx,hy⟩ := raw_flat_forward D V hn hv hb hs hex hvmem e hf'
    rw [he,hp] at hx hy
    change b.1-p.1=k*(p.1-a.1) at hx
    change b.2-p.2=k*(p.2-a.2) at hy
    refine ⟨k⁻¹,inv_pos.mpr hk,?_⟩
    apply Complex.ext
    · simp only [displacement,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        Complex.neg_re,Complex.neg_im,zero_mul,sub_zero]
      rw [hx]
      field_simp [hk.ne'] <;> ring
    · simp only [displacement,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.neg_re,Complex.neg_im,zero_mul,add_zero]
      rw [hy]
      field_simp [hk.ne'] <;> ring
  · rintro ⟨k,hk,h⟩
    have hx := congrArg Complex.re h
    have hy := congrArg Complex.im h
    simp only [displacement,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.neg_re,Complex.neg_im,zero_mul,sub_zero,add_zero] at hx hy
    have hx' : a.1-p.1=k*(p.1-b.1) := by linarith [hx]
    have hy' : a.2-p.2=k*(p.2-b.2) := by linarith [hy]
    have hden : 0<1+k := by linarith
    let t := k/(1+k)
    have ht : 0<t := div_pos hk hden
    have ht1 : t<1 := (div_lt_one hden).mpr (by linarith)
    have hmix : p=ProblemNormalization.mix a b t := by
      rw [mix_eq_edgePoint]
      apply Prod.ext
      · change p.1=a.1+t*(b.1-a.1)
        dsimp [t]
        field_simp [hden.ne'] <;> linarith only [hx']
      · change p.2=a.2+t*(b.2-a.2)
        dsimp [t]
        field_simp [hden.ne'] <;> linarith only [hy']
    have hab : a≠b := by
      intro h'
      have h'' : p=a := by
        rw [← h'] at hmix
        simpa [mix_eq_edgePoint,edgePoint] using hmix
      exact hap h''.symm
    have hcover : edgeSet a b ⊆ edgeSet a p ∪ edgeSet p b := by
      apply positive_join_cover a p b k⁻¹ (inv_pos.mpr hk)
      · have he' : p.1-a.1=k*(b.1-p.1) := by linarith only [hx']
        rw [he']
        field_simp [hk.ne'] <;> ring
      · have he' : p.2-a.2=k*(b.2-p.2) := by linarith only [hy']
        rw [he']
        field_simp [hk.ne'] <;> ring
    have hpm : p∈segment ℝ a b := by
      rw [← SimplePolygonLocal.edgeSet_eq_segment]
      exact ⟨t,⟨ht.le,ht1.le⟩,by rw [← mix_eq_edgePoint,← hmix]⟩
    have hA : edgeSet a p ⊆ segment ℝ a b := by
      rw [SimplePolygonLocal.edgeSet_eq_segment]
      exact (_root_.convex_segment (𝕜 := ℝ) a b).segment_subset (left_mem_segment ℝ a b) hpm
    have hB : edgeSet p b ⊆ segment ℝ a b := by
      rw [SimplePolygonLocal.edgeSet_eq_segment]
      exact (_root_.convex_segment (𝕜 := ℝ) a b).segment_subset hpm (right_mem_segment ℝ a b)
    obtain ⟨U,hU,hpU,hlocal⟩ := incident_neighborhood D V hex hb hvmem d
    have hsa : occurrenceSet v s e=edgeSet a p := by rw [occurrence_support,hp]
    have hsb : occurrenceSet v s d=edgeSet p b := occurrence_support D d
    have hl : locallyStraight (Q d.1) p := by
      refine ⟨U,hU,hpU,a,b,hab,⟨t,ht,ht1,hmix⟩,?_⟩
      ext x
      constructor
      · rintro ⟨hf,hU'⟩
        rcases hlocal x hU' hf with hx|hx
        · exact ⟨hB (hsb ▸ hx),hU'⟩
        · exact ⟨hA (hsa ▸ hx),hU'⟩
      · rintro ⟨hx,hU'⟩
        have hx' : x∈edgeSet a b := by rwa [SimplePolygonLocal.edgeSet_eq_segment]
        rcases hcover hx' with h|h
        · have hf := cell_boundary V hb hex e (hsa.symm ▸ h)
          rw [ho] at hf
          exact ⟨hf,hU'⟩
        · exact ⟨cell_boundary V hb hex d (hsb.symm ▸ h),hU'⟩
    exact fun htrue => htrue.2 hl

include hn hv hb hs hex hvmem in
theorem true_iff (d : Occurrence n s) :
    trueCorner (Q d.1) (D.start d) ↔ rawAngle D d≠Real.pi := by
  classical
  simpa only [not_not] using not_congr (flat_iff D V hn hv hb hs hex hvmem d)

include hn hv hb hs hex hc hreg in
theorem outward_right_germ (d : Occurrence n s) (t : ℝ) (ht : 0<t) (ht1 : t<1) :
    SideAt (Q d.1) (D.start d) (D.start (D.phi.symm d))
      (edgePoint (D.start d) (D.start (D.phi.symm d)) t) false := by
  let e := D.phi.symm d
  have h := directed_left_all D V hn hv hb hs hex hc hreg e (1-t)
    (by linarith) (by linarith)
  have h' := sideAt_reverse (Q e.1) (D.start e) (D.finish e) _ true h
  have he : edgePoint (D.start e) (D.finish e) (1-t)=
      edgePoint (D.finish e) (D.start e) t := by
    apply Prod.ext <;> dsimp [edgePoint] <;> ring
  rw [he,show D.finish e=D.start d from prev_finish D d] at h'
  exact h'

/-- The intrinsic corner angle is selected by the already existing
coordinate equivalence, not a fresh angular matching. -/
def cornerAngle (x : Corner D) : ℝ := rawAngle D x.val


include hb hex in
/-- Both actual outward segments lie on the frontier of their owner. -/
theorem raw_boundary_rays (d : Occurrence n s) :
    edgeSet (D.start d) (D.finish d) ⊆ frontier (Q d.1) ∧
    edgeSet (D.start d) (D.start (D.phi.symm d)) ⊆ frontier (Q d.1) := by
  constructor
  · rw [← occurrence_support D d]
    exact cell_boundary V hb hex d
  · rw [SimplePolygonLocal.edgeSet_eq_segment,segment_symm,
      ← SimplePolygonLocal.edgeSet_eq_segment,← prev_finish D d,
      ← occurrence_support D (D.phi.symm d)]
    exact cell_boundary V hb hex (D.phi.symm d)

include hb hex hvmem in
/-- Reuse the leaf boundary-ray localization for both images of the
original rays. This supplies the unordered candidate premise of
RigidRayGerm.congruent_sector. The actual target ray order is derived
there from the side germs, not assumed here. -/
theorem mapped_candidate (d : Occurrence n s)
    (f : ProblemStatement.RigidMotion) (P : Set Plane) (p x : Plane)
    (howner : Q d.1=f.toEquiv '' P) (hp : D.start d=f.toEquiv p)
    (hne : p≠x) (hseg : edgeSet p x ⊆ frontier P) :
    ∃ c : Plane, (c=D.finish d ∨ c=D.start (D.phi.symm d)) ∧
      ∃ k : ℝ, 0<k ∧
        c.1-(f.toEquiv p).1=k*((f.toEquiv x).1-(f.toEquiv p).1) ∧
        c.2-(f.toEquiv p).2=k*((f.toEquiv x).2-(f.toEquiv p).2) := by
  let H := scaleHomeomorph f.toEquiv 1 one_ne_zero (rigid_scale f)
  have hfront : f.toEquiv '' frontier P=frontier (Q d.1) := by
    rw [howner]
    exact H.image_frontier P
  have hseg' : edgeSet (D.start d) (f.toEquiv x) ⊆ frontier (Q d.1) := by
    rw [hp,SimplePolygonLocal.edgeSet_eq_segment,
      ← image_segment_of_scaleLaw f.toEquiv 1 (rigid_scale f) p x]
    rw [← hfront]
    apply Set.image_mono
    rwa [← SimplePolygonLocal.edgeSet_eq_segment]
  obtain ⟨c,hc,k,hk,hx,hy⟩ := boundary_segment_ray D V hex hb hvmem d
    (f.toEquiv x) (fun h => hne (f.toEquiv.injective (hp.symm.trans h.symm))) hseg'
  rw [hp] at hx hy
  refine ⟨c,hc,k⁻¹,inv_pos.mpr hk,?_,?_⟩
  · rw [hx]
    field_simp [hk.ne'] <;> try ring
  · rw [hy]
    field_simp [hk.ne'] <;> try ring

end
end PolygonDissection.LeafAngleSupply
end

section
-- Source: PolygonDissection/LeafTrueEdgeCoverage.lean
-- import hoisted: import PolygonDissection.LeafIncidentRays
-- import hoisted: import PolygonDissection.LeafTruePermutation
-- import hoisted: import PolygonDissection.LeafCongruenceTransport

namespace PolygonDissection.LeafTrueEdgeCoverage
open Set ProblemStatement LeafRigidCorners LeafRawBridge LeafTrueEdges
open GeometricSubdivision LocalPolygonGeometry CellOwnerWitness CellFaceOrder
open DirectedCells CellIncidence CellEdgeGraph CellKernelIntervals
open LeafCornerOccurrences LeafTrueRuns LeafStraightRuns LeafTrueRunSegments
open LeafIncidentRays LeafRayUniqueness LeafTruePermutation
noncomputable section

variable {I : Type*} [Fintype I] {n : I → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ}
  {Q : I → Set Plane}
variable (D : Data n v s Q) (V : Finset Plane)
variable (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
variable (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
variable (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
  (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
  (x = v i l ∨ x = v i (ProblemStatement.next l)))
variable (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
  edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
variable (hvmem : ∀ i k, v i k ∈ V)


include hn hv hb hs hex hvmem in
theorem run_last_ratio (i : I) {a l : Occurrence n s} {m : ℕ}
    (h : Run D (trueCorner (Q i)) a l m) (ho : a.1 = i) :
    ∃ c : ℝ, 0 < c ∧
      (D.finish l).1-(D.start a).1 = c*((D.finish l).1-(D.start l).1) ∧
      (D.finish l).2-(D.start a).2 = c*((D.finish l).2-(D.start l).2) := by
  induction h with
  | single a => exact ⟨1,zero_lt_one,by ring,by ring⟩
  | @step a l m hmid tail ih =>
    obtain ⟨c,hc,hx,hy⟩ := ih ho
    obtain ⟨q,hq,hqx,hqy,_,_⟩ :=
      trueRun_chord D V hn hv hb hs hex hvmem i tail ho
    have hf : ¬ trueCorner (Q a.1) (D.finish a) := by rw [ho]; exact hmid
    obtain ⟨r,hr,hrx,hry⟩ := raw_flat_forward D V hn hv hb hs hex hvmem a hf
    rw [D.phi_endpoint] at hx hy hqx hqy
    have Hx : c*((D.finish l).1-(D.start l).1) =
        (q*r)*((D.finish a).1-(D.start a).1) := by
      rw [← hx,hqx,hrx]
      ring
    have Hy : c*((D.finish l).2-(D.start l).2) =
        (q*r)*((D.finish a).2-(D.start a).2) := by
      rw [← hy,hqy,hry]
      ring
    have hqr := mul_pos hq hr
    refine ⟨c+c/(q*r),add_pos hc (div_pos hc hqr),?_,?_⟩
    · have hfirst : (D.finish a).1-(D.start a).1 =
          (c/(q*r))*((D.finish l).1-(D.start l).1) := by
        field_simp [ne_of_gt hq,ne_of_gt hr]
        nlinarith only [Hx]
      calc
        _ = ((D.finish l).1-(D.finish a).1)+
            ((D.finish a).1-(D.start a).1) := by ring
        _ = _ := by rw [hx,hfirst]; ring
    · have hfirst : (D.finish a).2-(D.start a).2 =
          (c/(q*r))*((D.finish l).2-(D.start l).2) := by
        field_simp [ne_of_gt hq,ne_of_gt hr]
        nlinarith only [Hy]
      calc
        _ = ((D.finish l).2-(D.finish a).2)+
            ((D.finish a).2-(D.start a).2) := by ring
        _ = _ := by rw [hy,hfirst]; ring

include hn hv hb hs hex hvmem in
theorem trueEdge_from_corner (a : Corner D) (b : Plane)
    (he : trueEdge (Q a.val.1) (D.start a.val) b) :
    b = D.start (nextTrue D a).val ∨
      b = D.start ((truePerm D).symm a).val := by
  obtain ⟨z,hz,k,hk,hx,hy⟩ :=
    boundary_segment_ray D V hex hb hvmem a.val b he.1.symm
      (by rw [SimplePolygonLocal.edgeSet_eq_segment]; exact he.2.2.2.1)
  rcases hz with hz | hz
  · subst z
    obtain ⟨c,hc,hcx,hcy,_,_⟩ := trueRun_chord D V hn hv hb hs hex hvmem
      a.val.1 (trueRun_spec D a).1 rfl
    rw [← nextTrue_point D a] at hcx hcy
    exact Or.inl (trueEdge_same_ray _ _ _ _ he
      (nextTrue_edge D V hn hv hb hs hex hvmem a) (c/k) (div_pos hc hk)
      (by rw [hcx,hx]; field_simp [ne_of_gt hk] <;> ring)
      (by rw [hcy,hy]; field_simp [ne_of_gt hk] <;> ring))
  · subst z
    let p := (truePerm D).symm a
    have hp : nextTrue D p = a := (truePerm D).apply_symm_apply a
    have ho : p.val.1 = a.val.1 := (nextTrue_owner D p).symm.trans
      (congrArg (fun x : Corner D => x.val.1) hp)
    have hl : trueLast D p = D.phi.symm a.val := by
      apply D.phi.injective
      rw [Equiv.apply_symm_apply]
      exact congrArg Subtype.val hp
    have hfin : D.finish (trueLast D p) = D.start a.val := by
      rw [← nextTrue_point D p,hp]
    obtain ⟨c,hc,hcx,hcy⟩ := run_last_ratio D V hn hv hb hs hex hvmem
      p.val.1 (trueRun_spec D p).1 rfl
    rw [hfin,hl] at hcx hcy
    have hpe := nextTrue_edge D V hn hv hb hs hex hvmem p
    rw [hp,ho] at hpe
    have hrev : trueEdge (Q a.val.1) (D.start a.val) (D.start p.val) :=
      (LeafCongruenceTransport.edgeSwap Q
        ⟨(a.val.1,(D.start p.val,D.start a.val)),hpe⟩).property
    have hrevx : (D.start p.val).1-(D.start a.val).1 =
        c*((D.start (D.phi.symm a.val)).1-(D.start a.val).1) := by
      linarith only [hcx]
    have hrevy : (D.start p.val).2-(D.start a.val).2 =
        c*((D.start (D.phi.symm a.val)).2-(D.start a.val).2) := by
      linarith only [hcy]
    exact Or.inr (trueEdge_same_ray _ _ _ _ he hrev (c/k) (div_pos hc hk)
      (by rw [hrevx,hx]; field_simp [ne_of_gt hk] <;> ring)
      (by rw [hrevy,hy]; field_simp [ne_of_gt hk] <;> ring))

include hn hv hs hex hvmem in
theorem raw_incident_rays_distinct (d : Occurrence n s)
    (k : ℝ) (hk : 0 < k)
    (hx : (D.start (D.phi.symm d)).1-(D.start d).1 =
      k*((D.finish d).1-(D.start d).1))
    (hy : (D.start (D.phi.symm d)).2-(D.start d).2 =
      k*((D.finish d).2-(D.start d).2)) : False := by
  let p := D.start d
  let b := D.finish d
  let a := D.start (D.phi.symm d)
  let t := min 1 k / 2
  have ht : 0 < t := half_pos (lt_min zero_lt_one hk)
  have ht1 : t < 1 := by
    have h := min_le_left (1 : ℝ) k
    dsimp [t]
    linarith
  have htk : t < k := by
    have h := min_le_right (1 : ℝ) k
    dsimp [t]
    linarith
  have hu : 0 < t/k := div_pos ht hk
  have hu1 : t/k < 1 := (div_lt_one hk).mpr htk
  have he : edgePoint p b t = edgePoint p a (t/k) := by
    apply Prod.ext
    · change p.1+t*(b.1-p.1) = p.1+(t/k)*(a.1-p.1)
      change a.1-p.1 = k*(b.1-p.1) at hx
      rw [hx]
      field_simp [ne_of_gt hk] <;> ring
    · change p.2+t*(b.2-p.2) = p.2+(t/k)*(a.2-p.2)
      change a.2-p.2 = k*(b.2-p.2) at hy
      rw [hy]
      field_simp [ne_of_gt hk] <;> ring
  let z := edgePoint p b t
  have hz : z ∈ occurrenceSet v s d := by
    rw [occurrence_support D d]
    exact ⟨t,⟨ht.le,ht1.le⟩,rfl⟩
  have hback : D.finish (D.phi.symm d) = p := by
    rw [← D.phi_endpoint (D.phi.symm d),Equiv.apply_symm_apply]
  have hz' : z ∈ occurrenceSet v s (D.phi.symm d) := by
    rw [occurrence_support D (D.phi.symm d),hback,
      SimplePolygonLocal.edgeSet_eq_segment,segment_symm,
      ← SimplePolygonLocal.edgeSet_eq_segment]
    exact ⟨t/k,⟨hu.le,hu1.le⟩,he.symm⟩
  have hne : p ≠ b := D.nondegenerate d.1 d.2
  have hzV : z ∉ V := by
    intro h
    have hm : z ∈ occurrenceSet v s d ∩ (V : Set Plane) := ⟨hz,h⟩
    rw [cell_endpoints D V hex d] at hm
    rcases mem_insert_iff.mp hm with h | h
    · have h0 : t = 0 := edgePoint_injective p b hne
        (by simpa [z,p,edgePoint] using h)
      linarith
    · have h1 : t = 1 := edgePoint_injective p b hne
        (by simpa [z,b,edgePoint] using mem_singleton_iff.mp h)
      linarith
  have ho : d.1 = (D.phi.symm d).1 := by
    have H : (D.phi (D.phi.symm d)).1 = (D.phi.symm d).1 := rfl
    simpa only [Equiv.apply_symm_apply] using H
  have hd := same_owner_eq V hn hv hs hex hvmem d (D.phi.symm d) ho z hzV hz hz'
  exact hne (by rw [← hd] at hback; exact hback.symm)

include hn hv hb hs hex hvmem in
theorem nextTrue_no_two_cycle (a : Corner D) :
    nextTrue D (nextTrue D a) ≠ a := by
  intro h
  let b := nextTrue D a
  have hb' : nextTrue D b = a := h
  have hl : trueLast D b = D.phi.symm a.val := by
    apply D.phi.injective
    rw [Equiv.apply_symm_apply]
    exact congrArg Subtype.val hb'
  have hf : D.finish (trueLast D b) = D.start a.val := by
    rw [← nextTrue_point D b,hb']
  obtain ⟨c,hc,hx,hy,_,_⟩ := trueRun_chord D V hn hv hb hs hex hvmem
    a.val.1 (trueRun_spec D a).1 rfl
  rw [← nextTrue_point D a] at hx hy
  obtain ⟨q,hq,hqx,hqy⟩ := run_last_ratio D V hn hv hb hs hex hvmem
    b.val.1 (trueRun_spec D b).1 rfl
  rw [hf,hl] at hqx hqy
  have hqx' : (D.start b.val).1-(D.start a.val).1 =
      q*((D.start (D.phi.symm a.val)).1-(D.start a.val).1) := by
    linarith only [hqx]
  have hqy' : (D.start b.val).2-(D.start a.val).2 =
      q*((D.start (D.phi.symm a.val)).2-(D.start a.val).2) := by
    linarith only [hqy]
  change (D.start b.val).1-(D.start a.val).1 = _ at hx
  change (D.start b.val).2-(D.start a.val).2 = _ at hy
  apply raw_incident_rays_distinct D V hn hv hs hex hvmem a.val (c/q) (div_pos hc hq)
  · field_simp [ne_of_gt hq]
    nlinarith only [hx,hqx']
  · field_simp [ne_of_gt hq]
    nlinarith only [hy,hqy']

end
end PolygonDissection.LeafTrueEdgeCoverage

end

section
-- Source: PolygonDissection/LeafActualCongruence.lean
-- import hoisted: import PolygonDissection.LeafGeometricPairing
-- import hoisted: import PolygonDissection.LeafTrueEdgeCoverage

/-! The unordered edge enumeration is a *derived* interface on
the raw witness. Its target-side uniqueness is precisely what
permits congruence to be lifted without a new choice of geometry. -/
namespace PolygonDissection.LeafActualCongruence
open Set ProblemStatement LeafRigidCorners LeafTrueEdges
open GeometricSubdivision LocalPolygonGeometry CellOwnerWitness CellFaceOrder
open DirectedCells LeafRawBridge LeafCornerOccurrences LeafTrueRuns
open LeafTruePermutation LeafTrueRunSegments LeafTrueEdgeCoverage
noncomputable section

def sameEnds {P : Type*} (a b c d : P) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem sameEnds_symm {P : Type*} {a b c d : P}
    (h : sameEnds a b c d) : sameEnds c d a b := by
  rcases h with ⟨h,h'⟩ | ⟨h,h'⟩
  · exact Or.inl ⟨h.symm,h'.symm⟩
  · exact Or.inr ⟨h'.symm,h.symm⟩

theorem sameEnds_trans {P : Type*} {a b c d x y : P}
    (h : sameEnds a b c d) (g : sameEnds c d x y) :
    sameEnds a b x y := by
  rcases h with ⟨h,h'⟩ | ⟨h,h'⟩ <;>
    rcases g with ⟨g,g'⟩ | ⟨g,g'⟩
  · exact Or.inl ⟨h.trans g,h'.trans g'⟩
  · exact Or.inr ⟨h.trans g,h'.trans g'⟩
  · exact Or.inr ⟨h.trans g',h'.trans g⟩
  · exact Or.inl ⟨h.trans g',h'.trans g⟩

structure EdgeSystem {A : Type*} (Q : A → Set Plane) (X : Type*) where
  owner : X → A
  p : X → Plane
  q : X → Plane
  edge : ∀ x, trueEdge (Q (owner x)) (p x) (q x)
  covers : ∀ i a b, trueEdge (Q i) a b →
    ∃ x, owner x = i ∧ sameEnds (p x) (q x) a b
  unique : ∀ x y, owner x = owner y →
    sameEnds (p x) (q x) (p y) (q y) → x = y

section Raw
variable {I : Type*} [Fintype I] {n : I → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ}
  {Q : I → Set Plane}
variable (D : Data n v s Q) (V : Finset Plane)
variable (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
variable (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
variable (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
  (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
  (x = v i l ∨ x = v i (ProblemStatement.next l)))
variable (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
  edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
variable (hvmem : ∀ i k, v i k ∈ V)

include hn hv hb hs hex hvmem in
def rawEdges : EdgeSystem Q (Corner D) where
  owner x := x.val.1
  p x := D.start x.val
  q x := D.start (nextTrue D x).val
  edge := nextTrue_edge D V hn hv hb hs hex hvmem
  covers := by
    intro i a b he
    obtain ⟨d,⟨hd,ha⟩,_⟩ := corner_occurrence D V hn hv hb hs hex hvmem i a he.2.1
    have hc : trueCorner (Q d.1) (D.start d) := by rw [hd,ha]; exact he.2.1
    let x : Corner D := ⟨d,hc⟩
    have he' : trueEdge (Q x.val.1) (D.start x.val) b := by
      change trueEdge (Q d.1) (D.start d) b
      rw [hd,ha]
      exact he
    have hx := trueEdge_from_corner D V hn hv hb hs hex hvmem x b he'
    rcases hx with hx | hx
    · exact ⟨x,hd,Or.inl ⟨ha,hx.symm⟩⟩
    · let y := (truePerm D).symm x
      have hnext : nextTrue D y = x := (truePerm D).apply_symm_apply x
      have ho : y.val.1 = i := (nextTrue_owner D y).symm.trans
        ((congrArg (fun z : Corner D => z.val.1) hnext).trans hd)
      exact ⟨y,ho,Or.inr ⟨hx.symm,by rw [hnext]; exact ha⟩⟩
  unique := by
    intro x y ho h
    rcases h with h | h
    · apply Subtype.ext
      exact raw_owner_start_injective D x.val y.val ho h.1
    · have hxy : nextTrue D x = y := by
        apply Subtype.ext
        exact raw_owner_start_injective D _ _ ((nextTrue_owner D x).trans ho) h.2
      have hyx : nextTrue D y = x := by
        apply Subtype.ext
        exact raw_owner_start_injective D _ _ ((nextTrue_owner D y).trans ho.symm) h.1.symm
      exact False.elim (nextTrue_no_two_cycle D V hn hv hb hs hex hvmem x
        (by rw [hxy,hyx]))

end Raw

section Congruence
variable {A X Y : Type*} {Q R : A → Set Plane}
variable (E : EdgeSystem Q X) (F : EdgeSystem R Y)
variable (f : A → RigidMotion)
variable (hf : ∀ i, (f i).toEquiv '' Q i = R i)

def congrMatch (x : X) (y : Y) : Prop :=
  F.owner y = E.owner x ∧
  sameEnds ((f (E.owner x)).toEquiv (E.p x))
    ((f (E.owner x)).toEquiv (E.q x)) (F.p y) (F.q y)

include hf in
theorem match_exists (x : X) : ∃ y, congrMatch E F f x y := by
  have he := (trueEdge_image_iff (f (E.owner x)) (Q (E.owner x)) _ _).mpr (E.edge x)
  rw [hf] at he
  obtain ⟨y,ho,hy⟩ := F.covers _ _ _ he
  exact ⟨y,ho,sameEnds_symm hy⟩

theorem match_right_unique {x : X} {y z : Y}
    (hy : congrMatch E F f x y) (hz : congrMatch E F f x z) : y = z :=
  F.unique y z (hy.1.trans hz.1.symm) (sameEnds_trans (sameEnds_symm hy.2) hz.2)

theorem match_left_unique {x z : X} {y : Y}
    (hx : congrMatch E F f x y) (hz : congrMatch E F f z y) : x = z := by
  have ho : E.owner x = E.owner z := hx.1.symm.trans hz.1
  have he := sameEnds_trans hx.2 (sameEnds_symm hz.2)
  rw [← ho] at he
  apply E.unique x z ho
  rcases he with h | h
  · exact Or.inl ⟨(f (E.owner x)).toEquiv.injective h.1,
      (f (E.owner x)).toEquiv.injective h.2⟩
  · exact Or.inr ⟨(f (E.owner x)).toEquiv.injective h.1,
      (f (E.owner x)).toEquiv.injective h.2⟩

include hf in
theorem match_surj (y : Y) : ∃ x, congrMatch E F f x y := by
  let i := F.owner y
  let a := (f i).toEquiv.symm (F.p y)
  let b := (f i).toEquiv.symm (F.q y)
  have he : trueEdge (Q i) a b := by
    apply (trueEdge_image_iff (f i) (Q i) a b).mp
    rw [hf]
    simpa only [a,b,Equiv.apply_symm_apply] using F.edge y
  obtain ⟨x,ho,hx⟩ := E.covers i a b he
  refine ⟨x,ho.symm,?_⟩
  change sameEnds ((f (E.owner x)).toEquiv (E.p x))
    ((f (E.owner x)).toEquiv (E.q x)) (F.p y) (F.q y)
  rw [ho]
  rcases hx with h | h
  · exact Or.inl ⟨by rw [h.1]; exact (f i).toEquiv.apply_symm_apply _,
      by rw [h.2]; exact (f i).toEquiv.apply_symm_apply _⟩
  · exact Or.inr ⟨by rw [h.1]; exact (f i).toEquiv.apply_symm_apply _,
      by rw [h.2]; exact (f i).toEquiv.apply_symm_apply _⟩

def matchFun (x : X) : Y := Classical.choose (match_exists E F f hf x)

theorem matchFun_spec (x : X) :
    congrMatch E F f x (matchFun E F f hf x) :=
  Classical.choose_spec (match_exists E F f hf x)

def congrEquiv : X ≃ Y := Equiv.ofBijective (matchFun E F f hf) (by
  constructor
  · intro x z h
    have hz := matchFun_spec E F f hf z
    rw [← h] at hz
    exact match_left_unique E F f (matchFun_spec E F f hf x) hz
  · intro y
    obtain ⟨x,hx⟩ := match_surj E F f hf y
    exact ⟨x,match_right_unique E F f (matchFun_spec E F f hf x) hx⟩)

def congrReverse (x : X) : Bool := by
  classical
  exact decide ((f (E.owner x)).toEquiv (E.p x) = F.q (congrEquiv E F f hf x))

theorem congrEquiv_length (x : X) :
    sqDist (F.p (congrEquiv E F f hf x)) (F.q (congrEquiv E F f hf x)) =
      sqDist (E.p x) (E.q x) := by
  have h := (matchFun_spec E F f hf x).2
  change sameEnds ((f (E.owner x)).toEquiv (E.p x))
    ((f (E.owner x)).toEquiv (E.q x)) (F.p (congrEquiv E F f hf x))
    (F.q (congrEquiv E F f hf x)) at h
  rcases h with h | h
  · rw [← h.1,← h.2]
    exact (f (E.owner x)).preserves _ _
  · rw [← h.2,← h.1]
    rw [(f (E.owner x)).preserves]
    unfold sqDist
    ring

theorem congrEquiv_endpoints (x : X) :
    if congrReverse E F f hf x then
      (f (E.owner x)).toEquiv (E.p x) = F.q (congrEquiv E F f hf x) ∧
      (f (E.owner x)).toEquiv (E.q x) = F.p (congrEquiv E F f hf x)
    else
      (f (E.owner x)).toEquiv (E.p x) = F.p (congrEquiv E F f hf x) ∧
      (f (E.owner x)).toEquiv (E.q x) = F.q (congrEquiv E F f hf x) := by
  classical
  have h := (matchFun_spec E F f hf x).2
  change sameEnds ((f (E.owner x)).toEquiv (E.p x))
    ((f (E.owner x)).toEquiv (E.q x)) (F.p (congrEquiv E F f hf x))
    (F.q (congrEquiv E F f hf x)) at h
  unfold congrReverse
  rcases h with h | h
  · have hn : (f (E.owner x)).toEquiv (E.p x) ≠ F.q (congrEquiv E F f hf x) := by
      rw [h.1]
      exact (F.edge _).1
    rw [show decide ((f (E.owner x)).toEquiv (E.p x) = F.q (congrEquiv E F f hf x)) = false from decide_eq_false hn]
    exact h
  · simp [h.1,h.2]

end Congruence
end
end PolygonDissection.LeafActualCongruence
end

section
-- Source: PolygonDissection/LeafAngleCongruence.lean
-- import hoisted: import PolygonDissection.LeafAngleSupply

/-! The two actual raw representatives of a congruent owner-tagged
corner have the same numerical angle. No independent corner pairing
or choice of rigid motion. Draft on the integration snapshot. -/
namespace PolygonDissection.LeafAngleCongruence
open Set GeometricSubdivision LocalPolygonGeometry
open CellOwnerWitness CellFaceOrder DirectedCells CellIncidence
open CellAngleArc CellOrientation LeafAngleSupply LeafRigidCorners
open RigidRayAction RigidRayGerm ProblemNormalization
noncomputable section
local notation "Plane" => AffineSectorTransport.Plane

variable {I J : Type*} [Fintype I] [Fintype J]
  {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
  {n' : J → ℕ} {v' : ∀ i, Fin (n' i) → Plane}
  {s' : ∀ i, Fin (n' i) → Finset ℝ} {Q' : J → Set Plane}

theorem raw_congruent_angle
    (D : Data n v s Q) (E : Data n' v' s' Q')
    (V W : Finset Plane)
    (hb : ∀ i, frontier (Q i)=⋃ j, ProblemStatement.edge (v i) j)
    (hex : ∀ i j t, t∈s i j ↔ 0≤t ∧ t≤1 ∧
      edgePoint (v i j) (v i (ProblemStatement.next j)) t∈V)
    (hb' : ∀ i, frontier (Q' i)=⋃ j, ProblemStatement.edge (v' i) j)
    (hex' : ∀ i j t, t∈s' i j ↔ 0≤t ∧ t≤1 ∧
      edgePoint (v' i j) (v' i (ProblemStatement.next j)) t∈W)
    (hvmem' : ∀ i j, v' i j∈W)
    (d : Occurrence n s) (e : Occurrence n' s')
    (f : ProblemStatement.RigidMotion)
    (howner : Q' e.1=f.toEquiv '' Q d.1)
    (hp : E.start e=f.toEquiv (D.start d))
    (hl : ∀ t : ℝ, 0<t → t<1 →
      SideAt (Q d.1) (D.start d) (D.finish d)
        (edgePoint (D.start d) (D.finish d) t) true)
    (hr : ∀ t : ℝ, 0<t → t<1 →
      SideAt (Q d.1) (D.start d) (D.start (D.phi.symm d))
        (edgePoint (D.start d) (D.start (D.phi.symm d)) t) false)
    (hl' : ∀ t : ℝ, 0<t → t<1 →
      SideAt (Q' e.1) (E.start e) (E.finish e)
        (edgePoint (E.start e) (E.finish e) t) true)
    (hr' : ∀ t : ℝ, 0<t → t<1 →
      SideAt (Q' e.1) (E.start e) (E.start (E.phi.symm e))
        (edgePoint (E.start e) (E.start (E.phi.symm e)) t) false) :
    rawAngle E e=rawAngle D d := by
  let H := scaleHomeomorph f.toEquiv 1 one_ne_zero (rigid_scale f)
  have hH : ∀ x, H x=f.toEquiv x := fun _ => rfl
  have hne : D.start d≠D.start (D.phi.symm d) := by
    rw [← prev_finish D d]
    exact (D.nondegenerate (D.phi.symm d).1 (D.phi.symm d).2).symm
  have hseg := raw_boundary_rays D V hb hex d
  have hm (x : Plane) (hx : x=D.finish d ∨ x=D.start (D.phi.symm d)) :
      ∃ c : Plane, (c=E.finish e ∨ c=E.start (E.phi.symm e)) ∧
        ∃ k : ℝ, 0<k ∧
          c.1-(H (D.start d)).1=k*((H x).1-(H (D.start d)).1) ∧
          c.2-(H (D.start d)).2=k*((H x).2-(H (D.start d)).2) := by
    rcases hx with hx|hx
    · subst x
      exact mapped_candidate E W hb' hex' hvmem' e f (Q d.1)
        (D.start d) (D.finish d) howner hp (D.nondegenerate d.1 d.2) hseg.1
    · subst x
      exact mapped_candidate E W hb' hex' hvmem' e f (Q d.1)
        (D.start d) (D.start (D.phi.symm d)) howner hp hne hseg.2
  have hL : ∀ t : ℝ, 0<t → t<1 →
      SideAt (H '' Q d.1) (H (D.start d)) (E.finish e)
        (edgePoint (H (D.start d)) (E.finish e) t) true := by
    simpa only [hH,← hp,← howner] using hl'
  have hR : ∀ t : ℝ, 0<t → t<1 →
      SideAt (H '' Q d.1) (H (D.start d)) (E.start (E.phi.symm e))
        (edgePoint (H (D.start d)) (E.start (E.phi.symm e)) t) false := by
    simpa only [hH,← hp,← howner] using hr'
  have h := congruent_sector f H hH (Q d.1) (D.start d)
    (D.finish d) (D.start (D.phi.symm d)) (E.finish e)
    (E.start (E.phi.symm e)) (D.nondegenerate d.1 d.2) hne hl hr hL hR hm
  rw [rawAngle_turn,rawAngle_turn]
  simpa only [hH,← hp] using h

end
end PolygonDissection.LeafAngleCongruence
end

section
-- Source: PolygonDissection/LeafAngleDemand.lean
-- import hoisted: import PolygonDissection.LeafAngleSupply
-- import hoisted: import PolygonDissection.TargetActualAngle

/-! Local demand on the actual owner-tagged true sectors. The same
raw angles used in the joint congruence theorem are used here.
This is a supplier for the existing LeafComponentBalance, not a
second VD graph or component definition. Unbuilt. -/
namespace PolygonDissection.LeafAngleDemand
open Set GeometricSubdivision LocalPolygonGeometry
open CellOwnerWitness CellFaceOrder DirectedCells CellKernelCount
open CellAngularFiber CellAngleAccounting LeafAngleSupply LeafRigidCorners
open scoped BigOperators
noncomputable section
local notation "Plane" => AffineSectorTransport.Plane

variable {A : Type*} [Fintype A] {n : Option A → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ}
  {Q : Option A → Set Plane}
variable (D : Data n v s Q) (V : Finset Plane)
variable (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
variable (hb : ∀ i, frontier (Q i)=⋃ j, ProblemStatement.edge (v i) j)
variable (hs : ∀ i k l, k≠l → ∀ x∈ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
  (x=v i k ∨ x=v i (ProblemStatement.next k)) ∧
  (x=v i l ∨ x=v i (ProblemStatement.next l)))
variable (hex : ∀ i j t, t∈s i j ↔ 0≤t ∧ t≤1 ∧
  edgePoint (v i j) (v i (ProblemStatement.next j)) t∈V)
variable (hvmem : ∀ i j, v i j∈V)

def trueSectors (p : Plane) [Fintype (Fiber D p)] : Finset (Fiber D p) := by
  classical
  exact Finset.univ.filter (fun d => d.val.1≠none ∧ trueCorner (Q d.val.1) p)

theorem mem_trueSectors (p : Plane) [Fintype (Fiber D p)] (d : Fiber D p) :
    d∈trueSectors D p ↔ d.val.1≠none ∧ trueCorner (Q d.val.1) p := by
  classical
  simp [trueSectors]

theorem angle_on_fiber (p : Plane) (d : Fiber D p) :
    rawAngle D d.val=sectorAngle D p d := by
  rcases d with ⟨d,hd⟩
  subst p
  rfl

include hn hv hb hs hex hvmem in
theorem omitted_real_flat (p : Plane) [Fintype (Fiber D p)]
    (d : Fiber D p) (hd : d∉trueSectors D p) (ho : d.val.1≠none) :
    sectorAngle D p d=Real.pi := by
  have h : ¬ trueCorner (Q d.val.1) (D.start d.val) := by
    rw [d.property]
    intro hh
    exact hd ((mem_trueSectors D p d).mpr ⟨ho,hh⟩)
  rw [← angle_on_fiber]
  exact (flat_iff D V hn hv hb hs hex hvmem d.val).mp h

include hn hv hb hs hex hvmem in
/-- Interior demand, including vertices whose true-sector set is
empty. The fiber is the actual raw one, with no artificial degree
or corner count assumption. -/
theorem interior_demand (p : Plane) [Fintype (Fiber D p)]
    (hreal : ∀ d : Fiber D p, d.val.1≠none)
    (hsum : ∑ d : Fiber D p, sectorAngle D p d=2*Real.pi) :
    (∑ d∈trueSectors D p, shifted (sectorAngle D p d)) =
      12-6*(Fintype.card (Fiber D p) : ℝ) :=
  interior_budget (sectorAngle D p) (trueSectors D p)
    (fun d hd => omitted_real_flat D V hn hv hb hs hex hvmem p d hd (hreal d)) hsum

include hn hv hb hs hex hvmem in
/-- The unique exterior dart is excluded from the true-real sum.
Every other omitted sector is flat; the integer supply follows
from the checked accounting theorem without enumerating them. -/
theorem exterior_demand (p : Plane) [Fintype (Fiber D p)]
    (e : Fiber D p) (he : e.val.1=none) (k : ℤ)
    (hk : sectorAngle D p e=(k:ℝ)*(Real.pi/6))
    (hsum : ∑ d : Fiber D p, sectorAngle D p d=2*Real.pi) :
    (∑ d∈trueSectors D p, shifted (sectorAngle D p d)) =
      ((18-6*(Fintype.card (Fiber D p) : ℤ)-k : ℤ):ℝ) := by
  apply exterior_grid_budget (sectorAngle D p) (trueSectors D p) e
    (fun hh => ((mem_trueSectors D p e).mp hh).1 he) k hk _ hsum
  intro d hd hne
  apply omitted_real_flat D V hn hv hb hs hex hvmem p d hd
  intro h
  apply hne
  apply Subtype.ext
  exact same_start_owner D d.val e.val (d.property.trans e.property.symm) (h.trans he.symm)


include hn hv hb hs hex hvmem in
/-- One common integer-demand formula at every actual raw vertex.
The boundary side correction vanishes; only genuine target corners
have a nonzero correction. The same marker as the finite profile is
used, rather than computing a second compact numbering. -/
theorem target_demand (p : Plane) [Fintype (Fiber D p)]
    (mark : Bool) (c : ℤ)
    (hmark : mark=true → onExterior D p)
    (hgrid : ∀ e : Fiber D p, e.val.1=none →
      sectorAngle D p e=((6+(if mark then c else 0) : ℤ):ℝ)*(Real.pi/6))
    (hsum : ∑ d : Fiber D p, sectorAngle D p d=2*Real.pi) :
    (∑ d∈trueSectors D p, shifted (sectorAngle D p d)) =
      ((12-6*(degree D p : ℤ)-(if mark then c else 0) : ℤ):ℝ) := by
  classical
  have hcard : degree D p=Fintype.card (Fiber D p) := by
    rw [degree_eq_card,Nat.card_eq_fintype_card]
  by_cases h : onExterior D p
  · obtain ⟨d,hd,ho⟩ := h
    have he := exterior_demand D V hn hv hb hs hex hvmem p ⟨d,hd⟩ ho
      (6+(if mark then c else 0)) (hgrid ⟨d,hd⟩ ho) hsum
    rw [he,hcard]
    push_cast
    ring
  · have hm : mark=false := by
      cases mark
      · rfl
      · exact (h (hmark rfl)).elim
    have he := interior_demand D V hn hv hb hs hex hvmem p
      (fun d hd => h ⟨d.val,d.property,hd⟩) hsum
    rw [he,hcard,hm]
    push_cast
    simp

variable (hc : ∀ i, IsClosed (Q i))
variable (hreg : ∀ i, closure (interior (Q i))=Q i)
variable (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))

include hn hv hb hs hex hvmem hc hreg hdis in
theorem square_demand (p : Plane) (hp : p∈V)
    [Fintype (Fiber D p)] [Nonempty (Fiber D p)]
    (mark : Bool) (hmark : mark=true ↔ TargetSideSupport.SquareCorner p)
    (hfront : frontier (Q none)=frontier (ProblemStatement.square 1))
    (hdisX : Disjoint (ProblemStatement.square 1) (interior (Q none)))
    (hclosed : IsClosed (ProblemStatement.square 1))
    (hconv : Convex ℝ (ProblemStatement.square 1)) :
    (∑ d∈trueSectors D p, shifted (sectorAngle D p d)) =
      ((12-6*(degree D p : ℤ)-(if mark then 3 else 0) : ℤ):ℝ) := by
  apply target_demand D V hn hv hb hs hex hvmem p mark 3
  · intro hm
    have h := hmark.mp hm
    apply (exterior_iff_frontier D V hb hex hvmem p hp).mpr
    rw [hfront]
    exact TargetCornerGeometry.square_corner_frontier (by norm_num) p h.1 h.2
  · intro e he
    have h := TargetActualAngle.raw_square_angle D V hb hex hfront hdisX
      hclosed hconv p e he
    cases hm : mark
    · have hn' : ¬ TargetSideSupport.SquareCorner p := by
        intro hh
        have hh' := hmark.mpr hh
        simp [hm] at hh'
      simpa [hm,hn'] using h
    · have hh := hmark.mp hm
      simpa [hm,hh] using h
  · exact full_local_sum D V hn hv hb hs hex hvmem hc hreg hdis p

include hn hv hb hs hex hvmem hc hreg hdis in
theorem triangle_demand (p : Plane) (hp : p∈V)
    [Fintype (Fiber D p)] [Nonempty (Fiber D p)]
    (a : ℝ) (ha : 0<a)
    (mark : Bool) (hmark : mark=true ↔ ∃ i : Fin 3, p=TargetCornerOwnership.corner a i)
    (hfront : frontier (Q none)=frontier (ProblemStatement.triangle a))
    (hdisX : Disjoint (ProblemStatement.triangle a) (interior (Q none))) :
    (∑ d∈trueSectors D p, shifted (sectorAngle D p d)) =
      ((12-6*(degree D p : ℤ)-(if mark then 4 else 0) : ℤ):ℝ) := by
  apply target_demand D V hn hv hb hs hex hvmem p mark 4
  · intro hm
    obtain ⟨i,hi⟩ := hmark.mp hm
    apply (exterior_iff_frontier D V hb hex hvmem p hp).mpr
    rw [hfront,hi]
    exact TargetCornerGeometry.triangle_corner_frontier ha i
  · intro e he
    have h := TargetActualAngle.raw_triangle_angle D V a ha hb hex hfront hdisX p e he
    cases hm : mark
    · have hn' : ¬ ∃ i : Fin 3, p=TargetCornerOwnership.corner a i := by
        intro hh
        have hh' := hmark.mpr hh
        simp [hm] at hh'
      simpa [hm,hn'] using h
    · have hh := hmark.mp hm
      simpa [hm,hh] using h
  · exact full_local_sum D V hn hv hb hs hex hvmem hc hreg hdis p


include hn hv hb hs hex hvmem in
/-- A vanishing centered demand cannot have exactly one true sector.
This removes a second geometric flatness/count case split at
ordinary vertices: the unique nonzero weight could not sum to zero. -/
theorem zero_demand_not_singleton (p : Plane) [Fintype (Fiber D p)]
    (hz : (∑ d∈trueSectors D p, shifted (sectorAngle D p d))=0) :
    (trueSectors D p).card≠1 := by
  classical
  intro hone
  obtain ⟨d,hd⟩ := Finset.card_eq_one.mp hone
  have hm : d∈trueSectors D p := by rw [hd]; simp
  have htrue := ((mem_trueSectors D p d).mp hm).2
  rw [hd,Finset.sum_singleton] at hz
  unfold shifted at hz
  have ha : sectorAngle D p d/(Real.pi/6)=6 := by linarith
  have hpi := (div_eq_iff (show Real.pi/6≠0 by positivity)).mp ha
  have hflat : sectorAngle D p d=Real.pi := by linarith
  have hraw : trueCorner (Q d.val.1) (D.start d.val) := by
    rw [d.property]
    exact htrue
  exact ((true_iff D V hn hv hb hs hex hvmem d.val).mp hraw)
    ((angle_on_fiber D p d).trans hflat)

include hn hv hb hs hex hvmem in
/-- At an unmarked degree-two vertex with zero demand, the number
of actual true real sectors is zero or two. In particular, every
such vertex actually present in the VD graph has degree two. -/
theorem ordinary_true_degree (p : Plane) [Fintype (Fiber D p)]
    (hdegree : degree D p=2)
    (hz : (∑ d∈trueSectors D p, shifted (sectorAngle D p d))=0) :
    (trueSectors D p).card=0 ∨ (trueSectors D p).card=2 := by
  have hcard : Fintype.card (Fiber D p)=2 := by
    rw [degree_eq_card,Nat.card_eq_fintype_card] at hdegree
    exact hdegree
  have hle := Finset.card_le_univ (trueSectors D p)
  have hne := zero_demand_not_singleton D V hn hv hb hs hex hvmem p hz
  omega

include hn hv hb hs hex hvmem in
/-- If that ordinary vertex is on the exterior, its exterior dart
does not count as a true real sector. Thus the true-sector set is
empty, so no VD endpoint is lost in suppressing it. -/
theorem ordinary_side_empty (p : Plane) [Fintype (Fiber D p)]
    (e : Fiber D p) (he : e.val.1=none) (hdegree : degree D p=2)
    (hz : (∑ d∈trueSectors D p, shifted (sectorAngle D p d))=0) :
    (trueSectors D p).card=0 := by
  classical
  have hcard : Fintype.card (Fiber D p)=2 := by
    rw [degree_eq_card,Nat.card_eq_fintype_card] at hdegree
    exact hdegree
  have hs' : trueSectors D p ⊆ Finset.univ.erase e := by
    intro d hd
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    intro hh
    subst d
    exact ((mem_trueSectors D p e).mp hd).1 he
  have hle := Finset.card_le_card hs'
  rw [Finset.card_erase_of_mem (Finset.mem_univ e),Finset.card_univ,hcard] at hle
  rcases ordinary_true_degree D V hn hv hb hs hex hvmem p hdegree hz with h|h
  · exact h
  · omega


/-- If two distinct sectors are at least pi, the entire raw fiber
contains exactly those two, both flat. This is the only angular
inequality needed to count retained sectors at branches. -/
theorem two_large_sectors {H : Type*} [Fintype H] (a : H → ℝ)
    (hpos : ∀ d, 0<a d) (hsum : ∑ d, a d=2*Real.pi)
    (e d : H) (hne : d≠e) (he : Real.pi≤a e) (hd : Real.pi≤a d) :
    Fintype.card H=2 ∧ a e=Real.pi ∧ a d=Real.pi := by
  classical
  let T := (Finset.univ : Finset H).erase e
  let R := T.erase d
  have hT : d∈T := by simp [T,hne]
  have h1 := Finset.sum_erase_add (s := (Finset.univ : Finset H)) a (Finset.mem_univ e)
  have h2 := Finset.sum_erase_add (s := T) a hT
  change (∑ x∈T, a x)+a e=∑ x : H, a x at h1
  change (∑ x∈R, a x)+a d=∑ x∈T, a x at h2
  have hn : 0≤∑ x∈R, a x := Finset.sum_nonneg (fun x _ => (hpos x).le)
  have hz : (∑ x∈R, a x)=0 := by linarith
  have hR : R=∅ := by
    by_contra h
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr h
    have hx' := Finset.single_le_sum (f := a) (fun y _ => (hpos y).le) hx
    linarith [hpos x]
  have hTc : T.card=1 := by
    have h := Finset.card_erase_of_mem hT
    change R.card=T.card-1 at h
    rw [hR,Finset.card_empty] at h
    have hp : 0<T.card := Finset.card_pos.mpr ⟨d,hT⟩
    omega
  have hcard := Finset.card_erase_of_mem (Finset.mem_univ e)
  change T.card=Fintype.card H-1 at hcard
  refine ⟨by omega,by linarith,by linarith⟩

include hn hv hb hs hex hvmem in
/-- The existing positive-angle exclusion gives the pointwise
true stop at every retained exterior occurrence, not merely its
degree. No enumeration of the surrounding fiber is needed. -/
theorem retained_exterior_true (p : Plane) [Fintype (Fiber D p)]
    (e d : Fiber D p) (he : e.val.1=none) (hd : d.val.1≠none)
    (hpos : ∀ x : Fiber D p, 0<sectorAngle D p x)
    (hsum : ∑ x : Fiber D p, sectorAngle D p x=2*Real.pi)
    (hlarge : Real.pi≤sectorAngle D p e)
    (hret : Real.pi<sectorAngle D p e ∨ 3≤degree D p) :
    trueCorner (Q d.val.1) p := by
  classical
  by_contra hf
  have hraw : ¬ trueCorner (Q d.val.1) (D.start d.val) := by
    rw [d.property]
    exact hf
  have hangle : sectorAngle D p d=Real.pi :=
    (angle_on_fiber D p d).symm.trans
      ((flat_iff D V hn hv hb hs hex hvmem d.val).mp hraw)
  have hne : d≠e := by
    intro h
    exact hd (h ▸ he)
  have h := two_large_sectors (sectorAngle D p) hpos hsum e d hne hlarge hangle.ge
  rcases hret with hret|hret
  · exact (ne_of_gt hret) h.2.1
  · rw [degree_eq_card,Nat.card_eq_fintype_card,h.1] at hret
    omega

/-- At an interior triple there cannot be two distinct flat
sectors. The corresponding real-flat raw occurrence is unique
via flat_iff; no angle integrality or global rotation is used. -/
theorem flat_sector_unique (p : Plane) [Fintype (Fiber D p)]
    (hdegree : degree D p=3)
    (hpos : ∀ x : Fiber D p, 0<sectorAngle D p x)
    (hsum : ∑ x : Fiber D p, sectorAngle D p x=2*Real.pi)
    (e d : Fiber D p)
    (he : sectorAngle D p e=Real.pi)
    (hd : sectorAngle D p d=Real.pi) : d=e := by
  classical
  by_contra hn
  have h := two_large_sectors (sectorAngle D p) hpos hsum e d hn he.ge hd.ge
  rw [degree_eq_card,Nat.card_eq_fintype_card,h.1] at hdegree
  omega


include hn hv hb hs hex hvmem in
/-- At every retained exterior vertex all real sectors are true.
The alternatives are a strict target corner or at least one port.
The formula uses the existing raw degree, not another kernel. -/
theorem retained_exterior_degree (p : Plane) [Fintype (Fiber D p)]
    (e : Fiber D p) (he : e.val.1=none)
    (hpos : ∀ d : Fiber D p, 0<sectorAngle D p d)
    (hsum : ∑ d : Fiber D p, sectorAngle D p d=2*Real.pi)
    (hlarge : Real.pi≤sectorAngle D p e)
    (hret : Real.pi<sectorAngle D p e ∨ 3≤degree D p) :
    (trueSectors D p).card=degree D p-1 := by
  classical
  have hcard : degree D p=Fintype.card (Fiber D p) := by
    rw [degree_eq_card,Nat.card_eq_fintype_card]
  have hset : trueSectors D p=(Finset.univ : Finset (Fiber D p)).erase e := by
    ext d
    rw [mem_trueSectors,Finset.mem_erase]
    simp only [Finset.mem_univ,and_true]
    constructor
    · intro h hde
      subst d
      exact h.1 he
    · intro hd
      have ho : d.val.1≠none := by
        intro h
        apply hd
        apply Subtype.ext
        exact same_start_owner D d.val e.val (d.property.trans e.property.symm) (h.trans he.symm)
      exact ⟨ho,retained_exterior_true D V hn hv hb hs hex hvmem p e d he ho
        hpos hsum hlarge hret⟩
  rw [hset,Finset.card_erase_of_mem (Finset.mem_univ e),Finset.card_univ,← hcard]

include hn hv hb hs hex hvmem in
/-- At an interior triple the flat type needs only an existential
flat-sector mark. At most one sector is flat (indeed at most one
is >= pi). Convex/reflex both have three true corners. -/
theorem interior_triple_degree (p : Plane) [Fintype (Fiber D p)]
    (hreal : ∀ d : Fiber D p, d.val.1≠none)
    (hdegree : degree D p=3)
    (hpos : ∀ d : Fiber D p, 0<sectorAngle D p d)
    (hsum : ∑ d : Fiber D p, sectorAngle D p d=2*Real.pi)
    (flat : Bool) (hflat : flat=true ↔ ∃ d : Fiber D p, sectorAngle D p d=Real.pi) :
    (trueSectors D p).card=if flat then 2 else 3 := by
  classical
  have hcard : Fintype.card (Fiber D p)=3 := by
    rw [degree_eq_card,Nat.card_eq_fintype_card] at hdegree
    exact hdegree
  have hmem (d : Fiber D p) :
      d∈trueSectors D p ↔ sectorAngle D p d≠Real.pi := by
    rw [mem_trueSectors,← angle_on_fiber]
    have ht := true_iff D V hn hv hb hs hex hvmem d.val
    rw [d.property] at ht
    rw [ht]
    exact and_iff_right (hreal d)
  cases hf : flat
  · have hnone (d : Fiber D p) : sectorAngle D p d≠Real.pi := by
      intro he
      have h := hflat.mpr ⟨d,he⟩
      simp [hf] at h
    have hs' : trueSectors D p=Finset.univ := by
      ext d
      simp [hmem,hnone]
    simp [hf,hs',hcard]
  · obtain ⟨e,he⟩ := hflat.mp hf
    have hs' : trueSectors D p=(Finset.univ : Finset (Fiber D p)).erase e := by
      ext d
      rw [hmem,Finset.mem_erase]
      simp only [Finset.mem_univ,and_true]
      constructor
      · intro hd h
        exact hd (h ▸ he)
      · intro hd h
        exact hd (flat_sector_unique D p hdegree hpos hsum e d he h)
    simp only [Bool.true_eq, if_true, hs', Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ, hcard]


/-! Pointwise consequences of the existing degree and demand
suppliers. These are consumed by the real retained boundary chain,
not a new local angle calculation. Unbuilt. -/

/-- A single local budget determines whether the old vertex is
neutral. With a genuine target marker c>0, a raw degree >=2
and mark=0 are the only way to have zero demand. -/
theorem demand_zero_iff_ordinary (p : Plane)
    [Fintype (Fiber D p)] (mark : Bool) (c : ℤ) (hc : 0<c)
    (hdegree : 2≤degree D p)
    (hb : (∑ d∈trueSectors D p, shifted (sectorAngle D p d)) =
      ((12-6*(degree D p : ℤ)-(if mark then c else 0) : ℤ):ℝ)) :
    (∑ d∈trueSectors D p, shifted (sectorAngle D p d))=0 ↔
      degree D p=2 ∧ mark=false := by
  rw [hb]
  constructor
  · intro h
    have hz : (12-6*(degree D p : ℤ)-(if mark then c else 0) : ℤ)=0 := by
      exact_mod_cast h
    cases hm : mark
    · simp [hm] at hz
      exact ⟨by omega,rfl⟩
    · simp [hm] at hz
      omega
  · rintro ⟨hd,hm⟩
    norm_num [hd,hm]

theorem true_sector_exists_of_demand_ne_zero (p : Plane)
    [Fintype (Fiber D p)]
    (h : (∑ d∈trueSectors D p, shifted (sectorAngle D p d)) ≠ 0) :
    ∃ d : Fiber D p, d.val.1≠none ∧ trueCorner (Q d.val.1) p := by
  classical
  by_contra hn
  have he : trueSectors D p=∅ := by
    by_contra hne
    obtain ⟨d,hd⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    exact hn ⟨d,(mem_trueSectors D p d).mp hd⟩
  apply h
  rw [he]
  simp

include hn hv hb hs hex hvmem in
/-- An ordinary exterior degree-two point cannot be added by a
real true corner. In particular K=R there for the existing
CellBoundaryChain.augmented, once the zero demand is supplied. -/
theorem ordinary_side_no_true (p : Plane) [Fintype (Fiber D p)]
    (e d : Fiber D p) (he : e.val.1=none) (hd : d.val.1≠none)
    (hdegree : degree D p=2)
    (hz : (∑ x∈trueSectors D p, shifted (sectorAngle D p x))=0) :
    ¬ trueCorner (Q d.val.1) p := by
  classical
  intro ht
  have hm := (mem_trueSectors D p d).mpr ⟨hd,ht⟩
  have hcard := ordinary_side_empty D V hn hv hb hs hex hvmem p e he hdegree hz
  have hpos := Finset.card_pos.mpr ⟨d,hm⟩
  omega

include hn hv hb hs hex hvmem in
/-- At a degree-two point having at least one true real sector,
every outgoing dart is a true real sector. This includes the
ordinary bends added to K and excludes all flat occurrences there. -/
theorem ordinary_true_all (p : Plane) [Fintype (Fiber D p)]
    (hdegree : degree D p=2)
    (hz : (∑ d∈trueSectors D p, shifted (sectorAngle D p d))=0)
    (e : Fiber D p) (he : e.val.1≠none)
    (ht : trueCorner (Q e.val.1) p) (d : Fiber D p) :
    d.val.1≠none ∧ trueCorner (Q d.val.1) p := by
  classical
  have hm := (mem_trueSectors D p e).mpr ⟨he,ht⟩
  have hpos := Finset.card_pos.mpr ⟨e,hm⟩
  have hcase := ordinary_true_degree D V hn hv hb hs hex hvmem p hdegree hz
  have htwo : (trueSectors D p).card=2 := by omega
  have hc : Fintype.card (Fiber D p)=2 := by
    rw [degree_eq_card,Nat.card_eq_fintype_card] at hdegree
    exact hdegree
  have hall : trueSectors D p=(Finset.univ : Finset (Fiber D p)) := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,hc,htwo]
  apply (mem_trueSectors D p d).mp
  rw [hall]
  exact Finset.mem_univ _



/-- Positivity on the actual fiber follows from the checked ray
injectivity and the checked nonfixed local rotation. -/
theorem sector_pos (p : Plane)
    (hinj : Function.Injective (angleKey D p)) (d : Fiber D p) :
    0<sectorAngle D p d := by
  exact DirectedAngle.turn_pos_of_different_rays
    (fun he => ccw_ne D p d (hinj he.symm))

/-- The old point test is exactly the nonzero demand test at a
raw vertex when the marker denotes an actual target corner. -/
theorem keep_iff_nonzero (corners : Finset Plane) (p : Plane)
    [Fintype (Fiber D p)] (d : Fiber D p) (c : ℤ) (hc : 0 < c)
    (h : (∑ x ∈ trueSectors D p, shifted (sectorAngle D p x)) =
      ((12 - 6 * (degree D p : ℤ) - (if p ∈ corners then c else 0) : ℤ) : ℝ)) :
    CellKernelMarking.keep D corners p ↔
      (∑ x ∈ trueSectors D p, shifted (sectorAngle D p x)) ≠ 0 := by
  have hdeg := degree_ge_two D p d.val d.property
  have hz := demand_zero_iff_ordinary D p (decide (p ∈ corners)) c hc hdeg (by simpa using h)
  by_cases hp : p ∈ corners
  · simp only [CellKernelMarking.keep, hp, true_or, true_iff]
    intro he
    have hm := (hz.mp he).2
    simp [hp] at hm
  · have he : (∑ x ∈ trueSectors D p, shifted (sectorAngle D p x)) = 0 ↔
        degree D p = 2 := by simpa [hp] using hz
    simp only [CellKernelMarking.keep, hp, false_or, ne_eq, he]
    omega

include hn hv hb hs hex hvmem in
/-- At an exterior point any real true sector forces old retention.
Thus augmenting by true corners adds no exterior stops. -/
theorem keep_of_exterior_true (corners : Finset Plane) (p : Plane)
    [Fintype (Fiber D p)] (e d : Fiber D p)
    (he : e.val.1 = none) (hd : d.val.1 ≠ none) (ht : trueCorner (Q d.val.1) p)
    (c : ℤ) (hc : 0 < c)
    (h : (∑ x ∈ trueSectors D p, shifted (sectorAngle D p x)) =
      ((12 - 6 * (degree D p : ℤ) - (if p ∈ corners then c else 0) : ℤ) : ℝ)) :
    CellKernelMarking.keep D corners p := by
  by_contra hn'
  have hdeg : degree D p = 2 := by
    rw [← e.property]
    exact CellKernelMarking.keep_degree_two D corners e.val (by rwa [e.property])
  have hz : (∑ x ∈ trueSectors D p, shifted (sectorAngle D p x)) = 0 :=
    not_ne_iff.mp (fun hne => hn' ((keep_iff_nonzero D corners p e c hc h).mpr hne))
  exact ordinary_side_no_true D V hn hv hb hs hex hvmem p e d he hd hdeg hz ht

end
end PolygonDissection.LeafAngleDemand

#print axioms PolygonDissection.LeafAngleDemand.interior_triple_degree
#print axioms PolygonDissection.LeafAngleDemand.retained_exterior_degree
#print axioms PolygonDissection.LeafAngleDemand.ordinary_side_no_true
#print axioms PolygonDissection.LeafAngleDemand.ordinary_true_all

#print axioms PolygonDissection.LeafAngleDemand.keep_iff_nonzero
#print axioms PolygonDissection.LeafAngleDemand.keep_of_exterior_true
end

section
-- Source: PolygonDissection/LeafActualPairing.lean
-- import hoisted: import PolygonDissection.LeafActualCongruence
-- import hoisted: import PolygonDissection.LeafOverlapGeometry

/-! Both geometric involutions, their reversal bits and the length
invariant on one and the same edge enumeration. -/
namespace PolygonDissection.LeafActualPairing
open Set ProblemStatement LeafTrueEdges LeafActualCongruence
open LeafGeometricPairing LeafPairTransport LeafSlotPairing LeafOverlapGeometry
noncomputable section
variable {A X Y : Type*} {Q R : A → Set Plane}
variable (E : EdgeSystem Q X) (F : EdgeSystem R Y)

theorem opposite_other_owner {x y : X}
    (h : E.p x = E.q y ∧ E.q x = E.p y) :
    E.owner x ≠ E.owner y := by
  intro ho
  have he := E.unique x y ho (Or.inr h)
  exact (E.edge x).1 (by simpa only [he] using h.1)

theorem opposite_unique (V : Finset Plane)
    (hc : ∀ i, IsClosed (Q i))
    (htwo : ∀ z ∉ V, ∀ i j k, i ≠ j → z ∈ Q i → z ∈ Q j → z ∈ Q k →
      k = i ∨ k = j)
    (a b c : X) (hb : E.p a = E.q b ∧ E.q a = E.p b)
    (hd : E.p a = E.q c ∧ E.q a = E.p c) : b = c := by
  obtain ⟨z,hz,hzV⟩ := segment_avoids_finite V (E.p a) (E.q a) (E.edge a).1
  have hza : z ∈ frontier (Q (E.owner a)) := (E.edge a).2.2.2.1 hz
  have hzb : z ∈ frontier (Q (E.owner b)) := by
    apply (E.edge b).2.2.2.1
    rw [← hb.2,← hb.1,segment_symm]
    exact hz
  have hzc : z ∈ frontier (Q (E.owner c)) := by
    apply (E.edge c).2.2.2.1
    rw [← hd.2,← hd.1,segment_symm]
    exact hz
  rw [(hc _).frontier_eq] at hza hzb hzc
  have ho := htwo z hzV _ _ _ (opposite_other_owner E hb) hza.1 hzb.1 hzc.1
  exact E.unique b c ((ho.resolve_left (opposite_other_owner E hd).symm).symm)
    (Or.inl ⟨hb.2.symm.trans hd.2,hb.1.symm.trans hd.1⟩)

variable (V W : Finset Plane)
variable (hQ : ∀ i, IsClosed (Q i)) (hR : ∀ i, IsClosed (R i))
variable (htQ : ∀ z ∉ V, ∀ i j k, i ≠ j → z ∈ Q i → z ∈ Q j → z ∈ Q k →
      k = i ∨ k = j)
variable (htR : ∀ z ∉ W, ∀ i j k, i ≠ j → z ∈ R i → z ∈ R j → z ∈ R k →
      k = i ∨ k = j)

def p : X ⊕ Y → Plane := starts E.p F.p
def q : X ⊕ Y → Plane := starts E.q F.q

include hQ hR htQ htR in
theorem combined_opposite_unique (a b c : X ⊕ Y)
    (h : opposite (p E F) (q E F) placement a b)
    (g : opposite (p E F) (q E F) placement a c) : b = c := by
  cases a <;> cases b <;> cases c <;>
    simp only [opposite,placement,p,q,starts,Bool.false_eq_true,Bool.true_eq_false,
      true_and,false_and] at h g
  all_goals try contradiction
  · exact congrArg Sum.inl (opposite_unique E V hQ htQ _ _ _ h g)
  · exact congrArg Sum.inr (opposite_unique F W hR htR _ _ _ h g)

variable (f : A → RigidMotion)
variable (hf : ∀ i, (f i).toEquiv '' Q i = R i)

def C : X ⊕ Y → X ⊕ Y := across (congrEquiv E F f hf)
def revC : X ⊕ Y → Bool :=
  acrossReverse (congrEquiv E F f hf) (congrReverse E F f hf)
def I : X ⊕ Y → X ⊕ Y := overlap (p E F) (q E F) placement

include hQ hR htQ htR in
theorem actual_leaf_pairing [Fintype X] [Fintype Y] :
    ∃ partner : Leaf (I E F) → Leaf (I E F),
    ∃ reverse : Leaf (I E F) → Bool,
      (∀ a, partner a ≠ a) ∧ Function.Involutive partner ∧
      (∀ a, reverse (partner a) = reverse a) ∧
      (∀ a, sqDist (p E F (partner a).val) (q E F (partner a).val) =
        sqDist (p E F a.val) (q E F a.val)) ∧
      (∀ a b, Reach (lift (C E F f hf) (revC E F f hf))
        (lift (I E F) (exactReverse (I E F))) (a.val,b)
        ((partner a).val,Bool.xor b (reverse a))) := by
  exact pairing_with_length (C E F f hf) (revC E F f hf) (p E F) (q E F) placement
    (across_involutive _) (across_free _) (across_reverse _ _)
    (across_length _ _ _ _ _ (congrEquiv_length E F f hf))
    (combined_opposite_unique E F V W hQ hR htQ htR)

end
end PolygonDissection.LeafActualPairing
end

section
-- Source: PolygonDissection/LeafRealAngleFiber.lean
-- import hoisted: import PolygonDissection.LeafAngleDemand
-- import hoisted: import PolygonDissection.LeafAngleCongruence

/-! The local retained angular fiber and the real intrinsic corners
are the same individuals. This adapter uses the existing coordinate
bijection, including its inverse; it does not choose another raw
occurrence or create a new subdivision. The exterior owner is none. -/
namespace PolygonDissection.LeafRealAngleFiber
open scoped BigOperators
open Set ProblemStatement CellOwnerWitness CellFaceOrder DirectedCells
open LeafRigidCorners LeafCornerOccurrences CellAngularFiber LeafAngleSupply LeafAngleDemand CellAngleAccounting
noncomputable section

variable {A : Type*} [Fintype A]
  {n : Option A → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : Option A → Set Plane}
variable (D : Data n v s Q)
variable (e : Corner D ≃ IntrinsicCorner Q)
variable (he : ∀ d, e d = cornerCoordinates D d)

abbrev RealCorner := IntrinsicCorner (fun i : A => Q (some i))

def liftCorner (c : RealCorner (Q := Q)) : IntrinsicCorner Q :=
  ⟨(some c.val.1,c.val.2),c.property⟩

def raw (c : RealCorner (Q := Q)) : Corner D :=
  e.symm (liftCorner c)

include he in
theorem raw_coordinates (c : RealCorner (Q := Q)) :
    (raw D e c).val.1 = some c.val.1 ∧ D.start (raw D e c).val = c.val.2 := by
  have h := e.apply_symm_apply (liftCorner c)
  change e (raw D e c) = liftCorner c at h
  rw [he] at h
  have h' := congrArg (fun z : IntrinsicCorner Q => z.val) h
  exact ⟨congrArg Prod.fst h',congrArg Prod.snd h'⟩

theorem raw_injective : Function.Injective (raw D e) := by
  intro a b h
  have h' := e.symm.injective h
  have h'' := congrArg (fun z : IntrinsicCorner Q => z.val) h'
  apply Subtype.ext
  have hh : (some a.val.1, a.val.2) = (some b.val.1, b.val.2) := h''
  have hpos : a.val.2 = b.val.2 := congrArg (fun z : Option A × Plane => z.2) hh
  exact Prod.ext (Option.some.inj (congrArg Prod.fst hh)) hpos

include he in
/-- Restrict the old coordinate equivalence to one point and real
owners. The image is exactly the retained fiber, not just a subset. -/
theorem raw_covers_kept (p : Plane) (d : Fiber D p) (hd : d.val.1 ≠ none ∧ trueCorner (Q d.val.1) p) :
    ∃ c : RealCorner (Q := Q), c.val.2 = p ∧ (raw D e c).val = d.val := by
  cases hown : d.val.1 with
  | none => exact False.elim (hd.1 hown)
  | some i =>
    have hc : trueCorner (Q (some i)) p := by simpa [hown] using hd.2
    let c : RealCorner (Q := Q) := ⟨(i,p),hc⟩
    let d' : Corner D := ⟨d.val,by rw [d.property]; exact hd.2⟩
    refine ⟨c,rfl,?_⟩
    have hh : raw D e c = d' := by
      apply e.injective
      change e (e.symm (liftCorner c)) = e d'
      rw [Equiv.apply_symm_apply,he]
      apply Subtype.ext
      exact Prod.ext hown.symm d.property.symm
    exact congrArg Subtype.val hh

variable [Fintype (RealCorner (Q := Q))]

include he in
/-- Arbitrary weight reindexing: use once with centered angular
weights and once with the constant one to obtain the exact degree.
No geometric angle theorem is invoked by this enumeration step. -/
theorem sum_at_point {M : Type*} [AddCommMonoid M] (p : Plane)
    [Fintype (Fiber D p)] (w : Occurrence n s → M) :
    (∑ c : RealCorner (Q := Q), if c.val.2 = p then w (raw D e c).val else 0) =
      ∑ d ∈ trueSectors D p, w d.val := by
  classical
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun c hc =>
    (⟨(raw D e c).val,(raw_coordinates D e he c).2.trans
      (Finset.mem_filter.mp hc).2⟩ : Fiber D p))
  · intro c hc
    have hco := raw_coordinates D e he c
    apply (mem_trueSectors D p _).mpr
    constructor
    · rw [hco.1]
      simp
    · change trueCorner (Q (raw D e c).val.1) p
      have hpos := hco.2.trans (Finset.mem_filter.mp hc).2
      exact hpos ▸ (raw D e c).property
  · intro a ha b hb h
    apply raw_injective D e
    apply Subtype.ext
    exact congrArg (fun d : Fiber D p => d.val) h
  · intro d hd
    obtain ⟨c,hp,hraw⟩ := raw_covers_kept D e he p d ((mem_trueSectors D p d).mp hd)
    refine ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,?_⟩
    exact Subtype.ext hraw
  · intro c hc
    rfl

def realAngle (c : RealCorner (Q := Q)) : ℝ :=
  rawAngle D (raw D e c).val / (Real.pi/6)

include he in
/-- Reindex the already supplied centered demand, not a second
local balance calculation. Normalized angles use the same rawAngle
as LeafAngleCongruence and CellAngleAccounting. -/
theorem local_centered_sum (p : Plane) [Fintype (Fiber D p)] :
    (∑ c : RealCorner (Q := Q), if c.val.2=p then realAngle D e c-6 else 0) =
      ∑ d ∈ trueSectors D p, shifted (sectorAngle D p d) := by
  classical
  change (∑ c : RealCorner (Q := Q), if c.val.2=p then
    shifted (rawAngle D (raw D e c).val) else 0) = _
  rw [sum_at_point D e he p (fun d => shifted (rawAngle D d))]
  apply Finset.sum_congr rfl
  intro d _
  rw [angle_on_fiber]

include he in
/-- The same reindexing supplies degree independently of the weight
sum; a flat T-junction is not erased from the demand. -/
theorem local_degree (p : Plane) [Fintype (Fiber D p)] :
    (∑ c : RealCorner (Q := Q), if c.val.2=p then (1:Nat) else 0) =
      (trueSectors D p).card := by
  classical
  rw [sum_at_point D e he p (fun _ => (1:Nat))]
  simp


/- A coordinate equivalence obtained from the original raw
subdivision. The real-owner restriction is the same one used for
the actual VD edge labels. -/
section ActualEquiv
open GeometricSubdivision LocalPolygonGeometry

def actualEquiv (V : Finset Plane)
    (hn : ∀ i, 3≤n i) (hv : ∀ i, Function.Injective (v i))
    (hb : ∀ i, frontier (Q i)=⋃ j, ProblemStatement.edge (v i) j)
    (hs : ∀ i k l, k≠l → ∀ x∈ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
      (x=v i k ∨ x=v i (ProblemStatement.next k)) ∧
      (x=v i l ∨ x=v i (ProblemStatement.next l)))
    (hex : ∀ i j t, t∈s i j ↔ 0≤t ∧ t≤1 ∧
      edgePoint (v i j) (v i (ProblemStatement.next j)) t∈V)
    (hvmem : ∀ i j, v i j∈V) : Corner D ≃ IntrinsicCorner Q :=
  Equiv.ofBijective (cornerCoordinates D)
    (cornerCoordinates_bijective D V hn hv hb hs hex hvmem)

end ActualEquiv

section Congruence
open GeometricSubdivision LocalPolygonGeometry CellOrientation
open LeafAngleCongruence

variable {n' : Option A → ℕ} {v' : ∀ i, Fin (n' i) → Plane}
  {s' : ∀ i, Fin (n' i) → Finset ℝ} {Q' : Option A → Set Plane}
variable (D' : Data n' v' s' Q') (e' : Corner D' ≃ IntrinsicCorner Q')
variable (he' : ∀ d, e' d=cornerCoordinates D' d)

include he he' in
/-- The two numerical reads for matching intrinsic corners agree.
The match uses the actual owner and position, not raw dart numbers
or a separately chosen correspondence of angles. -/
theorem realAngle_congruent
    (V W : Finset Plane)
    (hb : ∀ i, frontier (Q i)=⋃ j, ProblemStatement.edge (v i) j)
    (hex : ∀ i j t, t∈s i j ↔ 0≤t ∧ t≤1 ∧
      edgePoint (v i j) (v i (ProblemStatement.next j)) t∈V)
    (hb' : ∀ i, frontier (Q' i)=⋃ j, ProblemStatement.edge (v' i) j)
    (hex' : ∀ i j t, t∈s' i j ↔ 0≤t ∧ t≤1 ∧
      edgePoint (v' i j) (v' i (ProblemStatement.next j)) t∈W)
    (hvmem' : ∀ i j, v' i j∈W)
    (c : RealCorner (Q := Q)) (c' : RealCorner (Q := Q'))
    (f : ProblemStatement.RigidMotion)
    (howner : c'.val.1=c.val.1)
    (hpiece : Q' (some c.val.1)=f.toEquiv '' Q (some c.val.1))
    (hp : c'.val.2=f.toEquiv c.val.2)
    (hl : ∀ d : Occurrence n s, ∀ t : ℝ, 0<t → t<1 →
      SideAt (Q d.1) (D.start d) (D.finish d)
        (edgePoint (D.start d) (D.finish d) t) true)
    (hr : ∀ d : Occurrence n s, ∀ t : ℝ, 0<t → t<1 →
      SideAt (Q d.1) (D.start d) (D.start (D.phi.symm d))
        (edgePoint (D.start d) (D.start (D.phi.symm d)) t) false)
    (hl' : ∀ d : Occurrence n' s', ∀ t : ℝ, 0<t → t<1 →
      SideAt (Q' d.1) (D'.start d) (D'.finish d)
        (edgePoint (D'.start d) (D'.finish d) t) true)
    (hr' : ∀ d : Occurrence n' s', ∀ t : ℝ, 0<t → t<1 →
      SideAt (Q' d.1) (D'.start d) (D'.start (D'.phi.symm d))
        (edgePoint (D'.start d) (D'.start (D'.phi.symm d)) t) false) :
    realAngle D' e' c'=realAngle D e c := by
  let d := (raw D e c).val
  let d' := (raw D' e' c').val
  have h1 := raw_coordinates D e he c
  have h2 := raw_coordinates D' e' he' c'
  have hown : Q' d'.1=f.toEquiv '' Q d.1 := by
    change Q' (raw D' e' c').val.1=f.toEquiv '' Q (raw D e c).val.1
    rw [h1.1,h2.1,howner,hpiece]
  have hpos : D'.start d'=f.toEquiv (D.start d) := by
    change D'.start (raw D' e' c').val=f.toEquiv (D.start (raw D e c).val)
    rw [h1.2,h2.2,hp]
  have h := raw_congruent_angle D D' V W hb hex hb' hex' hvmem'
    d d' f hown hpos (hl d) (hr d) (hl' d') (hr' d')
  unfold realAngle
  change rawAngle D' d'/(Real.pi/6)=rawAngle D d/(Real.pi/6)
  rw [h]

end Congruence

end
end PolygonDissection.LeafRealAngleFiber
end

section
-- Source: PolygonDissection/LeafRealPieces.lean
-- import hoisted: import PolygonDissection.LeafActualCongruence

/-! Restrict the derived true-edge enumeration to the actual pieces.
The exterior face in the common subdivision is never assumed congruent
between triangle and square. Restriction does not change endpoint data
or produce a new subdivision. -/
namespace PolygonDissection.LeafRealPieces
open Set ProblemStatement LeafActualCongruence
noncomputable section

variable {A B X : Type*} {Q : B → Set Plane}
variable (E : EdgeSystem Q X) (ι : A → B)

abbrev RealEdges := {x : X // ∃ i : A, E.owner x = ι i}

def realOwner (x : RealEdges E ι) : A := Classical.choose x.property

theorem realOwner_spec (x : RealEdges E ι) :
    E.owner x.val = ι (realOwner E ι x) :=
  Classical.choose_spec x.property

def restrictEdges (hi : Function.Injective ι) :
    EdgeSystem (fun i => Q (ι i)) (RealEdges E ι) where
  owner := realOwner E ι
  p x := E.p x.val
  q x := E.q x.val
  edge := by
    intro x
    rw [← realOwner_spec E ι x]
    exact E.edge x.val
  covers := by
    intro i a b h
    obtain ⟨x,hx,he⟩ := E.covers (ι i) a b h
    let z : RealEdges E ι := ⟨x,⟨i,hx⟩⟩
    refine ⟨z,?_,he⟩
    apply hi
    exact (realOwner_spec E ι z).symm.trans hx
  unique := by
    intro x y ho he
    apply Subtype.ext
    apply E.unique x.val y.val ?_ he
    rw [realOwner_spec E ι x,realOwner_spec E ι y,ho]

/-- In particular the exterior owner none is not in the domain of C. -/
theorem some_injective (A : Type*) :
    Function.Injective (Option.some : A → Option A) := by
  intro a b h
  exact Option.some.inj h

def piecesOnly {A X : Type*} {Q : Option A → Set Plane}
    (E : EdgeSystem Q X) :
    EdgeSystem (fun i : A => Q (some i)) (RealEdges E Option.some) :=
  restrictEdges E Option.some (some_injective A)

end
end PolygonDissection.LeafRealPieces
end

section
-- Source: PolygonDissection/Research/EndpointGeometry/Boundary.lean
-- import hoisted: import PolygonDissection.LeafActualCongruence
-- import hoisted: import Mathlib.Analysis.Convex.Topology

/-! # Boundary or interior along a chord of a convex host -/
namespace PolygonDissection.Research.EndpointGeometry
open Set ProblemStatement LeafActualCongruence

theorem chord_dichotomy {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] {H : Set V} (conv : Convex ℝ H)
    {a b : V} (ha : a ∈ H) (hb : b ∈ H) :
    segment ℝ a b ⊆ frontier H ∨ openSegment ℝ a b ⊆ interior H := by
  classical
  by_cases has : ∃ z ∈ segment ℝ a b, z ∈ interior H
  · obtain ⟨z,hz,hi⟩ := has
    rw [segment_eq_image_lineMap] at hz
    exact Or.inr ((openSegment_subset_union a b (image_subset_range _ _ hz)).trans
      (insert_subset_iff.mpr ⟨hi, union_subset (conv.openSegment_self_interior_subset_interior ha hi)
        (conv.openSegment_interior_self_subset_interior hi hb)⟩))
  · exact Or.inl fun z hz => ⟨subset_closure (conv.segment_subset ha hb hz),
      fun hi => has ⟨z,hz,hi⟩⟩

/-- This applies to all actual true edges, including leaves that contain
other owners' vertices in their relative interiors. -/
theorem trueEdge_dichotomy {A X : Type*} {Q : A → Set Plane} (E : EdgeSystem Q X)
    {H : Set Plane} (conv : Convex ℝ H) (closedPieces : ∀ i, IsClosed (Q i))
    (cover : (⋃ i, Q i) = H) (x : X) :
    segment ℝ (E.p x) (E.q x) ⊆ frontier H ∨
      openSegment ℝ (E.p x) (E.q x) ⊆ interior H := by
  have sub : Q (E.owner x) ⊆ H := cover ▸ subset_iUnion Q _
  exact chord_dichotomy conv (sub ((closedPieces _).frontier_subset (E.edge x).2.1.1))
    (sub ((closedPieces _).frontier_subset (E.edge x).2.2.1.1))

/-- The two alternatives are exclusive. A midpoint suffices, even when
the global vertex set contains that midpoint. -/
theorem trueEdge_outer_iff {A X : Type*} {Q : A → Set Plane} (E : EdgeSystem Q X)
    {H : Set Plane} (conv : Convex ℝ H) (closedPieces : ∀ i, IsClosed (Q i))
    (cover : (⋃ i, Q i) = H) (x : X) :
    segment ℝ (E.p x) (E.q x) ⊆ frontier H ↔
      ¬ openSegment ℝ (E.p x) (E.q x) ⊆ interior H := by
  constructor
  · intro edge inside
    have hm : (1/2 : ℝ) • E.p x + (1/2 : ℝ) • E.q x ∈ openSegment ℝ (E.p x) (E.q x) :=
      ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
    exact (edge (openSegment_subset_segment ℝ _ _ hm)).2 (inside hm)
  · exact (trueEdge_dichotomy E conv closedPieces cover x).resolve_right

end PolygonDissection.Research.EndpointGeometry
end

section
-- Source: PolygonDissection/LeafBoundaryRawReadout.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.CellBoundaryTrueReadout
-- import hoisted: import PolygonDissection.LeafRealPieces
-- import hoisted: import PolygonDissection.LeafAngleDemand

/-! The missing reindexing between the actual EdgeSystem used by C
and the SAME raw-corner sum used by CellBoundaryTrueReadout.
No new true-edge enumeration or choice of an orientation.
Stage alongside the existing geometry adapter, not as a replacement. -/
namespace PolygonDissection.LeafBoundaryRawReadout
open Set ProblemStatement LeafRigidCorners LeafCornerOccurrences LeafTrueRuns
open LeafActualCongruence LeafRealPieces CellBoundaryTrueReadout
open GeometricSubdivision CellOwnerWitness CellFaceOrder DirectedCells
open CellKernelCount CellKernelIntervals
open scoped BigOperators
noncomputable section
open scoped Classical

variable {A : Type*} [Fintype A]
  {n : Option A → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : Option A → Set Plane}
variable (D : Data n v s Q)
variable (E : EdgeSystem Q (Corner D))
variable (ho : ∀ c, E.owner c = c.val.1)
variable (hp : ∀ c, E.p c = D.start c.val)
variable (hq : ∀ c, E.q c = D.start (nextTrue D c).val)

abbrev Real := RealEdges E (Option.some : A → Option A)

def realTrueEquiv : Real D E ≃ RealTrue D where
  toFun x := ⟨x.val,by
    obtain ⟨i,hi⟩ := x.property
    rw [← ho x.val,hi]
    simp⟩
  invFun c := ⟨c.val,by
    cases h : c.val.val.1 with
    | none => exact (c.property h).elim
    | some i => exact ⟨i,(ho c.val).trans h⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

variable {M : Type*} [AddCommMonoid M]
variable (W : Plane → Plane → M)
variable [Fintype (Real D E)] [Fintype (RealTrue D)]

include ho hp hq in
theorem edge_sum :
    (∑ x : Real D E, W ((piecesOnly E).p x) ((piecesOnly E).q x)) =
      ∑ c : RealTrue D, W (D.start c.val.val)
        (D.start (nextTrue D c.val).val) := by
  apply Fintype.sum_equiv (realTrueEquiv D E ho)
  intro x
  change W (E.p x.val) (E.q x.val) =
    W (D.start x.val.val) (D.start (nextTrue D x.val).val)
  rw [hp,hq]

variable (K : Plane → Prop)
variable (hhit : ∀ i, ∃ b : FaceCell (s i), K (D.start ⟨i,b⟩))
variable (hdeg : ∀ d, ¬ K (D.start d) → degree D (D.start d)=2)
variable (hkeep : ∀ d : Occurrence n s, d.1 ≠ none →
  trueCorner (Q d.1) (D.start d) → K (D.start d))

local notation "H" => Retained D K
local notation "N" => CellKernelFaces.next D K hhit

variable [retainedFintype : Fintype (Retained D K)] [Fintype (KeptTrue D K)]

include ho hp hq hkeep hdeg in
/-- The exact true-edge sum on the actual real EdgeSystem equals
the real-stop term of the existing retained successor correction.
No leaf occurrence list appears. The short readout hypothesis
is supplied by the at-most-two actual flat occurrences. -/
theorem real_stop_sum
    (hthree : ∀ c : H, stop D K (N c)=false →
      stop D K (N (N c))=false → stop D K (N (N (N c)))=true) :
    (∑ x : Real D E, W ((piecesOnly E).p x) ((piecesOnly E).q x)) =
      ∑ a ∈ (@Finset.univ H retainedFintype), if a.val.1=none then 0 else if stop D K a then
        W (D.start a.val)
          (CellBoundaryChain.shortFinish (facePerm D K hhit hdeg)
            (fun c : H => D.start c.val) (stop D K) a)
        else 0 := by
  classical
  rw [edge_sum D E ho hp hq W,
    true_sum D K hhit hdeg hkeep W hthree]
  let P := fun a : H => a.val.1≠none ∧
    trueCorner (Q a.val.1) (D.start a.val)
  let G := fun a : H => W (D.start a.val)
    (CellBoundaryChain.shortFinish (facePerm D K hhit hdeg)
      (fun c : H => D.start c.val) (stop D K) a)
  have hsub : (∑ a : KeptTrue D K, G a.val) =
      ∑ a ∈ Finset.univ.filter P, G a := by
    symm
    apply Finset.sum_bij (fun a ha => (⟨a,(Finset.mem_filter.mp ha).2⟩ : KeptTrue D K))
    · intro a ha
      exact Finset.mem_univ _
    · intro a ha b hb h
      exact congrArg Subtype.val h
    · intro a ha
      exact ⟨a.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.property⟩,Subtype.ext rfl⟩
    · intro a ha
      rfl
  change (∑ a : KeptTrue D K, G a.val) =
    ∑ a ∈ (@Finset.univ H retainedFintype), if a.val.1=none then 0 else if stop D K a then G a else 0
  rw [hsub,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases he : a.val.1=none
  · simp [P,he]
  · by_cases ht : trueCorner (Q a.val.1) (D.start a.val)
    · simp [P,he,ht,(stop_real D K a he).mpr ht]
    · have hs : stop D K a=false := by
        cases hs : stop D K a
        · rfl
        · exact False.elim (ht ((stop_real D K a he).mp hs))
      simp [P,he,ht,hs]

/-- An augmentation with no new exterior stops preserves every
exterior interval, including both endpoints and its actual owner. -/
theorem exterior_intervalLast_eq
    (R : Plane → Prop) (hR : ∀ i, ∃ b : FaceCell (s i), R (D.start ⟨i,b⟩))
    (hsub : ∀ p, R p → K p)
    (hold : ∀ d : Occurrence n s, d.1 = none → K (D.start d) → R (D.start d))
    (a : H) (ha : a.val.1 = none) :
    intervalLast D K hhit a.val = intervalLast D R hR a.val := by
  have lift {b l : Occurrence n s} {k : ℕ} (hr : Run D R b l k)
      (hb : b.1 = none) : Run D K b l k := by
    induction hr with
    | single b => exact Run.single b
    | @step b l k hmid tail ih =>
      apply Run.step _ (ih hb)
      intro hk
      exact hmid (by
        rw [← D.phi_endpoint]
        exact hold (D.phi b) hb (by rwa [D.phi_endpoint]))
  have h := interval_spec D R hR a.val
  have h' := interval_spec D K hhit a.val
  exact (interval_unique D K h'.1 h'.2 (lift h.1 ha) (hsub _ h.2)).1

/-- On the exterior the augmentation test reduces to old retention.
The angle budget needs to be supplied only at the exterior dart. -/
theorem keep_of_augmented_exterior
    (corners : Finset Plane) (c : ℤ) (hc : 0 < c)
    (V : Finset Plane) (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
      (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
      (x = v i l ∨ x = v i (ProblemStatement.next l)))
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V)
    (e : Occurrence n s) (he : e.1 = none)
    [Fintype (CellAngularFiber.Fiber D (D.start e))]
    (hbudget :
      (∑ x ∈ LeafAngleDemand.trueSectors D (D.start e),
        CellAngleAccounting.shifted (CellAngularFiber.sectorAngle D (D.start e) x)) =
      ((12 - 6 * (degree D (D.start e) : ℤ) - (if D.start e ∈ corners then c else 0) : ℤ) : ℝ)) :
    CellBoundaryChain.augmented D corners (D.start e) →
      CellKernelMarking.keep D corners (D.start e) := by
  rintro (h | ⟨d, hp, hd, ht⟩)
  · exact h
  · exact LeafAngleDemand.keep_of_exterior_true D V hn hv hb hs hex hvmem corners
      (D.start e) ⟨e, rfl⟩ ⟨d, hp⟩ he hd ht c hc hbudget

/-- Any non-stop dart of the augmented system already starts at an
old retained point. In particular new ordinary bends cannot
contribute to the flat correction. -/
theorem keep_of_augmented_nonstop
    (corners : Finset Plane) (c : ℤ) (hc : 0 < c)
    (V : Finset Plane) (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
      (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
      (x = v i l ∨ x = v i (ProblemStatement.next l)))
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V)
    (a : Retained D (CellBoundaryChain.augmented D corners))
    [Fintype (CellAngularFiber.Fiber D (D.start a.val))]
    (hbudget :
      (∑ x ∈ LeafAngleDemand.trueSectors D (D.start a.val),
        CellAngleAccounting.shifted (CellAngularFiber.sectorAngle D (D.start a.val) x)) =
      ((12 - 6 * (degree D (D.start a.val) : ℤ) -
        (if D.start a.val ∈ corners then c else 0) : ℤ) : ℝ))
    (hstop : stop D (CellBoundaryChain.augmented D corners) a = false) :
    CellKernelMarking.keep D corners (D.start a.val) := by
  by_contra h
  have hd := CellKernelMarking.keep_degree_two D corners a.val h
  have hmark : D.start a.val ∉ corners := fun hm => h (Or.inl hm)
  have hz : (∑ x ∈ LeafAngleDemand.trueSectors D (D.start a.val),
      CellAngleAccounting.shifted (CellAngularFiber.sectorAngle D (D.start a.val) x)) = 0 := by
    rw [hbudget]
    norm_num [hd, hmark]
  rcases a.property with hk | ⟨d, hp, hr, ht⟩
  · exact h hk
  · have ht' := LeafAngleDemand.ordinary_true_all D V hn hv hb hs hex hvmem
      (D.start a.val) hd hz ⟨d,hp⟩ hr ht ⟨a.val,rfl⟩
    exact Bool.noConfusion (((stop_real D (CellBoundaryChain.augmented D corners) a ht'.1).mpr
      ht'.2).symm.trans hstop)

section ModTwo

variable (w : Plane → Plane → ZMod 2)

def outerWeight : ZMod 2 :=
  ∑ a ∈ (@Finset.univ H retainedFintype), if a.val.1=none then
    CellBoundaryChain.intervalWeight D K hhit id w a else 0

def flatWeight : ZMod 2 :=
  ∑ a ∈ (@Finset.univ H retainedFintype), if stop D K a then 0 else
    CellBoundaryChain.correction w
      (D.start ((facePerm D K hhit hdeg).symm a).val)
      (D.start a.val)
      (CellBoundaryChain.shortFinish (facePerm D K hhit hdeg)
        (fun c : H => D.start c.val) (stop D K) a)

include ho hp hq hkeep hdeg in
/-- Consume the existing actual reversal cancellation and successor
telescope, after reindexing only the SAME raw true starts. The result
is the actual EdgeSystem boundary identity for one placement, with
all exterior occurrences retained and one term per flat occurrence.
The symmetric weight can be the tagged actual VD anchor indicator.
No exact leaf count or I matching is used. -/
theorem true_eq_outer_add_flat
    (hw : ∀ a b, w a b=w b a)
    (hthree : ∀ c : H, stop D K (N c)=false →
      stop D K (N (N c))=false → stop D K (N (N (N c)))=true) :
    (∑ x : Real D E, w ((piecesOnly E).p x) ((piecesOnly E).q x)) =
      outerWeight D K hhit w + flatWeight D K hhit hdeg w := by
  classical
  let p := fun a : H => D.start a.val
  let e := facePerm D K hhit hdeg
  let t := CellBoundaryChain.shortFinish e p (stop D K)
  let C := CellBoundaryChain.intervalWeight D K hhit id w
  let O := outerWeight D K hhit w
  let F := flatWeight D K hhit hdeg w
  let B := ∑ x : Real D E, w ((piecesOnly E).p x) ((piecesOnly E).q x)
  have hc (a : H) : C a = w (p a) (p (e a)) := by
    change w (D.start a.val) (D.finish (intervalLast D K hhit a.val)) =
      w (D.start a.val) (D.start (N a).val)
    rw [next_point D K hhit]
  have hsplit : (∑ a : H, C a) =
      (∑ a ∈ (@Finset.univ H retainedFintype), if a.val.1=none then 0 else C a) + O := by
    unfold O outerWeight
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a.val.1=none <;> simp [ha,C]
  have hzero : (∑ a : H, C a)=0 := by
    rw [hsplit]
    have h := CellBoundaryChain.real_eq_exterior D K hhit hdeg id w hw
    change (∑ a ∈ (@Finset.univ H retainedFintype), if a.val.1=none then 0 else C a)=O at h
    rw [h,CellBoundaryChain.double_zero]
  have hout (a : H) (ha : a.val.1=none) :
      stop D K a=true ∧ w (p a) (t a)=C a := by
    have hn : (N a).val.1=none := (CellKernelFaces.next_owner D K hhit a).trans ha
    have hs : stop D K (e a)=true := by
      change stop D K (N a)=true
      simp [stop,hn]
    refine ⟨by simp [stop,ha],?_⟩
    change w (p a) (CellBoundaryChain.shortFinish e p (stop D K) a)=C a
    rw [CellBoundaryChain.shortFinish_stop e p (stop D K) a hs, hc]
  have hb : B = ∑ a ∈ (@Finset.univ H retainedFintype), if a.val.1=none then 0 else
      if stop D K a then w (p a) (t a) else 0 :=
    real_stop_sum D E ho hp hq w K hhit hdeg hkeep hthree
  have hall : (∑ a ∈ (@Finset.univ H retainedFintype), if stop D K a then w (p a) (t a) else 0)=B+O := by
    rw [hb]
    unfold O outerWeight
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a.val.1=none
    · obtain ⟨hs,he⟩ := hout a ha
      simp [ha,hs,he,C]
    · simp [ha,C]
  have ht := CellBoundaryChain.correction_at_flat e p (stop D K) w hthree
  change (∑ a ∈ (@Finset.univ H retainedFintype), if stop D K a then w (p a) (t a) else 0)=
    (∑ a : H, w (p a) (p (e a)))+F at ht
  simp_rw [← hc] at ht
  rw [hall,hzero,zero_add] at ht
  change B=O+F
  calc
    B = (B+O)+O := by rw [add_assoc,CellBoundaryChain.double_zero,add_zero]
    _ = F+O := by rw [ht]
    _ = O+F := add_comm _ _

/-- With exactly one flat occurrence, the two-flat hypothesis
in shortFinish is vacuous: two successive flat darts would
force a fixed point of next at the flat occurrence. -/
theorem one_flat_three (d : H)
    (hu : ∀ a : H, stop D K a=false → a=d)
    (hne : N d ≠ d) :
    ∀ c : H, stop D K (N c)=false →
      stop D K (N (N c))=false → stop D K (N (N (N c)))=true := by
  intro c h1 h2
  have he := hu (N c) h1
  have he' := hu (N (N c)) h2
  exact (hne (by simpa only [he] using he')).elim

/-- No global face-cycle enumeration: the actual unique flat
dart contributes once, with its actual predecessor and successor.
Both selected arm landing points are then supplied by geometry. -/
theorem one_flat_weight (d : H)
    (hd : stop D K d=false)
    (hu : ∀ a : H, stop D K a=false → a=d)
    (hne : N d ≠ d) :
    flatWeight D K hhit hdeg w =
      CellBoundaryChain.correction w
        (D.start ((facePerm D K hhit hdeg).symm d).val)
        (D.start d.val) (D.start (N d).val) := by
  classical
  have ht : stop D K (N d)=true := by
    cases he : stop D K (N d)
    · exact (hne (hu _ he)).elim
    · rfl
  unfold flatWeight
  rw [Finset.sum_eq_single d]
  · rw [hd]
    simp only [Bool.false_eq_true,if_false]
    rw [CellBoundaryChain.shortFinish_stop _ _ _ d ht] <;> rfl
  · intro a _ ha
    have hs : stop D K a=true := by
      cases he : stop D K a
      · exact (ha (hu a he)).elim
      · rfl
    simp [hs]
  · simp

/-- On a no-flat placement every real retained occurrence is
a stop, so the correction sum vanishes. -/
theorem no_flat_weight (h : ∀ a : H, stop D K a=true) :
    flatWeight D K hhit hdeg w=0 := by
  simp [flatWeight,h]

include hdeg in
/-- A symmetric exterior weight which is a vertex coboundary
has zero total. The exterior permutation is the restriction of
the SAME face successor (owner preserved). No word, cardinality,
cyclic numbering, or endpoint-pair deduplication is required. -/
theorem outer_zero_of_potential (g : Plane → ZMod 2)
    (hpot : ∀ a : H, a.val.1=none →
      w (D.start a.val) (D.finish (intervalLast D K hhit a.val)) =
        g (D.start a.val)+g (D.finish (intervalLast D K hhit a.val))) :
    outerWeight D K hhit w = 0 := by
  classical
  let e := facePerm D K hhit hdeg
  let G : H → ZMod 2 := fun a =>
    if a.val.1=none then g (D.start a.val) else 0
  have he (a : H) : (e a).val.1=a.val.1 :=
    CellKernelFaces.next_owner D K hhit a
  have hp (a : H) : D.start (e a).val =
      D.finish (intervalLast D K hhit a.val) :=
    next_point D K hhit a
  calc
    outerWeight D K hhit w = ∑ a : H, (G a+G (e a)) := by
      unfold outerWeight
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a.val.1=none
      · simp [CellBoundaryChain.intervalWeight,G,ha,he a,hp a,hpot a ha]
      · simp [G,ha,he a]
    _ = (∑ a : H, G a)+(∑ a : H, G (e a)) := Finset.sum_add_distrib
    _ = 0 := by rw [Equiv.sum_comp e G,CellBoundaryChain.double_zero]

theorem outer_zero_of_pointwise
    (hz : ∀ a : H, a.val.1=none →
      w (D.start a.val) (D.finish (intervalLast D K hhit a.val))=0) :
    outerWeight D K hhit w=0 := by
  classical
  unfold outerWeight
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : a.val.1=none
  · simp [ha,CellBoundaryChain.intervalWeight,hz a ha]
  · simp [ha]

include hdeg in
/-- For an anchor indicator that takes value one at every target corner,
alternating corner/noncorner incidence cancels the exterior sum. -/
theorem outer_zero_of_corner_alternation
    (corner : Plane → Prop) (χ : Plane → ZMod 2)
    (hχ : ∀ p, corner p → χ p = 1)
    (hinc : ∀ a : H, a.val.1 = none →
      let p := D.start a.val
      let q := D.finish (intervalLast D K hhit a.val)
      (corner p ∧ ¬ corner q) ∨ (¬ corner p ∧ corner q)) :
    outerWeight D K hhit (fun p q => χ p * χ q) = 0 := by
  classical
  apply outer_zero_of_potential D K hhit hdeg _ (fun p => if corner p then 0 else χ p)
  intro a ha
  obtain h | h := hinc a ha
  · simp [h.1, h.2, hχ _ h.1]
  · simp [h.1, h.2, hχ _ h.2]

/-- When the anchor misses every target corner, meeting a corner at
either endpoint is sufficient for a zero exterior contribution. -/
theorem outer_zero_of_corner_incidence
    (corner : Plane → Prop) (χ : Plane → ZMod 2)
    (hχ : ∀ p, corner p → χ p = 0)
    (hinc : ∀ a : H, a.val.1 = none →
      corner (D.start a.val) ∨ corner (D.finish (intervalLast D K hhit a.val))) :
    outerWeight D K hhit (fun p q => χ p * χ q) = 0 := by
  apply outer_zero_of_pointwise D K hhit
  intro a ha
  obtain h | h := hinc a ha
  · rw [hχ _ h, zero_mul]
  · rw [hχ _ h, mul_zero]

include ho hp hq hkeep hdeg in
theorem true_sum_zero_of_corner_alternation
    (corner : Plane → Prop) (χ : Plane → ZMod 2)
    (hχ : ∀ p, corner p → χ p = 1)
    (hinc : ∀ a : H, a.val.1 = none →
      let p := D.start a.val
      let q := D.finish (intervalLast D K hhit a.val)
      (corner p ∧ ¬ corner q) ∨ (¬ corner p ∧ corner q))
    (hstop : ∀ a : H, stop D K a = true) :
    (∑ x : Real D E, χ ((piecesOnly E).p x) * χ ((piecesOnly E).q x)) = 0 := by
  have hthree (c : H) : stop D K (N c) = false →
      stop D K (N (N c)) = false → stop D K (N (N (N c))) = true :=
    fun h _ => by simpa only [hstop, Bool.true_eq_false] using h
  rw [true_eq_outer_add_flat D E ho hp hq K hhit hdeg hkeep _
      (fun p q => mul_comm (χ p) (χ q)) hthree,
    outer_zero_of_corner_alternation D K hhit hdeg corner χ hχ hinc,
    no_flat_weight D K hhit hdeg _ hstop, zero_add]

include ho hp hq hkeep hdeg in
theorem true_sum_eq_flat_of_corner_incidence
    (corner : Plane → Prop) (χ : Plane → ZMod 2)
    (hχ : ∀ p, corner p → χ p = 0)
    (hinc : ∀ a : H, a.val.1 = none →
      corner (D.start a.val) ∨ corner (D.finish (intervalLast D K hhit a.val)))
    (d : H) (hd : stop D K d = false)
    (hu : ∀ a : H, stop D K a = false → a = d) (hne : N d ≠ d) :
    (∑ x : Real D E, χ ((piecesOnly E).p x) * χ ((piecesOnly E).q x)) =
      CellBoundaryChain.correction (fun p q => χ p * χ q)
        (D.start ((facePerm D K hhit hdeg).symm d).val)
        (D.start d.val) (D.start (N d).val) := by
  rw [true_eq_outer_add_flat D E ho hp hq K hhit hdeg hkeep _
      (fun p q => mul_comm (χ p) (χ q)) (one_flat_three D K hhit d hu hne),
    outer_zero_of_corner_incidence D K hhit corner χ hχ hinc, zero_add,
    one_flat_weight D K hhit hdeg _ d hd hu hne]

include ho hp hq hhit hkeep hdeg in
/-- Exterior incidence can be supplied on the old retained graph. -/
theorem true_sum_zero_of_old_corner_alternation
    (R : Plane → Prop) (hR : ∀ i, ∃ b : FaceCell (s i), R (D.start ⟨i,b⟩))
    (hsub : ∀ p, R p → K p)
    (hold : ∀ d : Occurrence n s, d.1 = none → K (D.start d) → R (D.start d))
    (corner : Plane → Prop) (χ : Plane → ZMod 2)
    (hχ : ∀ p, corner p → χ p = 1)
    (hinc : ∀ a : Retained D R, a.val.1 = none →
      let p := D.start a.val
      let q := D.finish (intervalLast D R hR a.val)
      (corner p ∧ ¬ corner q) ∨ (¬ corner p ∧ corner q))
    (hstop : ∀ a : H, stop D K a = true) :
    (∑ x : Real D E, χ ((piecesOnly E).p x) * χ ((piecesOnly E).q x)) = 0 := by
  apply true_sum_zero_of_corner_alternation D E ho hp hq K hhit hdeg hkeep corner χ hχ _ hstop
  intro a ha
  try dsimp only
  rw [exterior_intervalLast_eq D K hhit R hR hsub hold a ha]
  exact hinc ⟨a.val, hold a.val ha a.property⟩ ha

include ho hp hq hkeep hdeg in
theorem true_sum_eq_flat_of_old_corner_incidence
    (R : Plane → Prop) (hR : ∀ i, ∃ b : FaceCell (s i), R (D.start ⟨i,b⟩))
    (hsub : ∀ p, R p → K p)
    (hold : ∀ d : Occurrence n s, d.1 = none → K (D.start d) → R (D.start d))
    (corner : Plane → Prop) (χ : Plane → ZMod 2)
    (hχ : ∀ p, corner p → χ p = 0)
    (hinc : ∀ a : Retained D R, a.val.1 = none →
      corner (D.start a.val) ∨ corner (D.finish (intervalLast D R hR a.val)))
    (d : H) (hd : stop D K d = false)
    (hu : ∀ a : H, stop D K a = false → a = d) (hne : N d ≠ d) :
    (∑ x : Real D E, χ ((piecesOnly E).p x) * χ ((piecesOnly E).q x)) =
      CellBoundaryChain.correction (fun p q => χ p * χ q)
        (D.start ((facePerm D K hhit hdeg).symm d).val)
        (D.start d.val) (D.start (N d).val) := by
  apply true_sum_eq_flat_of_corner_incidence D E ho hp hq K hhit hdeg hkeep corner χ hχ _ d hd hu hne
  intro a ha
  rw [exterior_intervalLast_eq D K hhit R hR hsub hold a ha]
  exact hinc ⟨a.val, hold a.val ha a.property⟩ ha

end ModTwo

end
end PolygonDissection.LeafBoundaryRawReadout

#print axioms PolygonDissection.LeafBoundaryRawReadout.true_eq_outer_add_flat
#print axioms PolygonDissection.LeafBoundaryRawReadout.one_flat_weight
#print axioms PolygonDissection.LeafBoundaryRawReadout.outer_zero_of_potential
#print axioms PolygonDissection.LeafBoundaryRawReadout.outer_zero_of_pointwise

#print axioms PolygonDissection.LeafBoundaryRawReadout.outer_zero_of_corner_alternation
#print axioms PolygonDissection.LeafBoundaryRawReadout.outer_zero_of_corner_incidence

#print axioms PolygonDissection.LeafBoundaryRawReadout.true_sum_zero_of_corner_alternation
#print axioms PolygonDissection.LeafBoundaryRawReadout.true_sum_eq_flat_of_corner_incidence

#print axioms PolygonDissection.LeafBoundaryRawReadout.exterior_intervalLast_eq

#print axioms PolygonDissection.LeafBoundaryRawReadout.true_sum_zero_of_old_corner_alternation
#print axioms PolygonDissection.LeafBoundaryRawReadout.true_sum_eq_flat_of_old_corner_incidence

#print axioms PolygonDissection.LeafBoundaryRawReadout.keep_of_augmented_exterior

#print axioms PolygonDissection.LeafBoundaryRawReadout.keep_of_augmented_nonstop
end

section
-- Source: PolygonDissection/LeafVertexProjection.lean
-- import hoisted: import PolygonDissection.LeafActualPairing

/-! Projection of the actual endpoint-slot reach to the vertex graph.
A graph edge is one congruent true corner, not one true edge.
In particular no kernel number, J, boundary root or direction phase
is used for preservation of component membership. -/
namespace PolygonDissection.LeafVertexProjection
open Set ProblemStatement LeafRigidCorners LeafTrueEdges LeafActualCongruence
open LeafGeometricPairing LeafActualPairing LeafPairTransport LeafSlotPairing
noncomputable section

abbrev TaggedVertex := Bool × Plane

variable {A X Y : Type*} {Q R : A → Set Plane}
variable (E : EdgeSystem Q X) (F : EdgeSystem R Y)
variable (f : A → RigidMotion)
variable (hf : ∀ i, (f i).toEquiv '' Q i = R i)

def slotVertex (d : (X ⊕ Y) × Bool) : TaggedVertex :=
  (placement d.1, if d.2 then q E F d.1 else p E F d.1)

/-- The VD graph retains the owner/true-corner witness in its edge
existential. Geometric vertex equality is tagged by placement. -/
def vertexAdj (Q : A → Set Plane) (f : A → RigidMotion)
    (u v : TaggedVertex) : Prop :=
  ∃ i a, trueCorner (Q i) a ∧
    ((u = (false,a) ∧ v = (true,(f i).toEquiv a)) ∨
     (v = (false,a) ∧ u = (true,(f i).toEquiv a)))

theorem vertexAdj_symm : Symmetric (vertexAdj Q f) := by
  rintro u v ⟨i,a,h,he⟩
  exact ⟨i,a,h,he.symm⟩

abbrev vertexReach (Q : A → Set Plane) (f : A → RigidMotion) :=
  Relation.ReflTransGen (vertexAdj Q f)

theorem congr_slot_forward (x : X) (b : Bool) :
    vertexAdj Q f (slotVertex E F (Sum.inl x,b))
      (slotVertex E F (lift (C E F f hf) (revC E F f hf) (Sum.inl x,b))) := by
  have h := congrEquiv_endpoints E F f hf x
  cases hr : congrReverse E F f hf x <;> simp [hr] at h
  · cases b
    · refine ⟨E.owner x,E.p x,(E.edge x).2.1,Or.inl ⟨rfl,?_⟩⟩
      simpa [slotVertex,lift,C,revC,across,acrossReverse,placement,p,q,starts,hr] using
        congrArg (fun a : Plane => (true,a)) h.1.symm
    · refine ⟨E.owner x,E.q x,(E.edge x).2.2.1,Or.inl ⟨rfl,?_⟩⟩
      simpa [slotVertex,lift,C,revC,across,acrossReverse,placement,p,q,starts,hr] using
        congrArg (fun a : Plane => (true,a)) h.2.symm
  · cases b
    · refine ⟨E.owner x,E.p x,(E.edge x).2.1,Or.inl ⟨rfl,?_⟩⟩
      simpa [slotVertex,lift,C,revC,across,acrossReverse,placement,p,q,starts,hr] using
        congrArg (fun a : Plane => (true,a)) h.1.symm
    · refine ⟨E.owner x,E.q x,(E.edge x).2.2.1,Or.inl ⟨rfl,?_⟩⟩
      simpa [slotVertex,lift,C,revC,across,acrossReverse,placement,p,q,starts,hr] using
        congrArg (fun a : Plane => (true,a)) h.2.symm

theorem congr_slot_adj (d : (X ⊕ Y) × Bool) :
    vertexAdj Q f (slotVertex E F d)
      (slotVertex E F (lift (C E F f hf) (revC E F f hf) d)) := by
  rcases d with ⟨a,b⟩
  cases a with
  | inl x => exact congr_slot_forward E F f hf x b
  | inr y =>
    let d : (X ⊕ Y) × Bool := (Sum.inr y,b)
    let L := lift (C E F f hf) (revC E F f hf)
    have hi : Function.Involutive L :=
      lift_involutive _ _ (across_involutive _) (across_reverse _ _)
    have h := congr_slot_forward E F f hf ((congrEquiv E F f hf).symm y)
      (Bool.xor b (congrReverse E F f hf ((congrEquiv E F f hf).symm y)))
    change vertexAdj Q f (slotVertex E F (L d)) (slotVertex E F (L (L d))) at h
    rw [hi d] at h
    exact vertexAdj_symm f h

theorem overlap_slot_vertex (d : (X ⊕ Y) × Bool) :
    slotVertex E F (lift (I E F) (exactReverse (I E F)) d) =
      slotVertex E F d := by
  classical
  rcases d with ⟨a,b⟩
  by_cases ha : I E F a = a
  · rw [(exactLift_fixed (I E F) (a,b)).mpr ha]
  · have h : ∃ c, opposite (p E F) (q E F) placement a c := by
      by_contra hn
      apply ha
      unfold I overlap
      rw [dif_neg hn]
    have he : opposite (p E F) (q E F) placement a (I E F a) := by
      unfold I overlap
      rw [dif_pos h]
      exact Classical.choose_spec h
    cases b <;> simp [slotVertex,lift,exactReverse,ha,← he.1,← he.2.1,← he.2.2]

theorem reach_to_vertex {d e : (X ⊕ Y) × Bool}
    (h : Reach (lift (C E F f hf) (revC E F f hf))
      (lift (I E F) (exactReverse (I E F))) d e) :
    vertexReach Q f (slotVertex E F d) (slotVertex E F e) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    rcases hbc with he | he
    · rw [he]
      exact ih.tail (congr_slot_adj E F f hf b)
    · rw [he,overlap_slot_vertex]
      exact ih

def metricLength (a : X ⊕ Y) : ℝ := Real.sqrt (sqDist (p E F a) (q E F a))

theorem metricLength_pos (a : X ⊕ Y) : 0 < metricLength E F a := by
  have h : p E F a ≠ q E F a := by
    cases a with
    | inl x => exact (E.edge x).1
    | inr y => exact (F.edge y).1
  apply Real.sqrt_pos.2
  unfold sqDist
  by_contra hn
  have hx : (p E F a).1 = (q E F a).1 := by
    by_contra hne
    have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    linarith [sq_nonneg ((p E F a).2-(q E F a).2)]
  have hy : (p E F a).2 = (q E F a).2 := by
    by_contra hne
    have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    linarith [sq_nonneg ((p E F a).1-(q E F a).1)]
  exact h (Prod.ext hx hy)

include hf in
/-- All length, involution and endpoint-component constraints below
come from the same actual matching. Tree return and the identification
with the chosen compact source remain separate obligations. -/
theorem actual_leaf_data [Fintype X] [Fintype Y]
    (V W : Finset Plane)
    (hQ : ∀ i, IsClosed (Q i)) (hR : ∀ i, IsClosed (R i))
    (htQ : ∀ z ∉ V, ∀ i j k, i ≠ j → z ∈ Q i → z ∈ Q j → z ∈ Q k →
      k = i ∨ k = j)
    (htR : ∀ z ∉ W, ∀ i j k, i ≠ j → z ∈ R i → z ∈ R j → z ∈ R k →
      k = i ∨ k = j) :
    ∃ partner : Leaf (I E F) → Leaf (I E F),
    ∃ reverse : Leaf (I E F) → Bool,
      (∀ a, partner a ≠ a) ∧ Function.Involutive partner ∧
      (∀ a, reverse (partner a) = reverse a) ∧
      (∀ a, 0 < metricLength E F a.val ∧
        metricLength E F (partner a).val = metricLength E F a.val) ∧
      (∀ a b, vertexReach Q f (slotVertex E F (a.val,b))
        (slotVertex E F ((partner a).val,Bool.xor b (reverse a)))) := by
  obtain ⟨p',r,hfree,hi,hr,hl,hreach⟩ :=
    actual_leaf_pairing E F V W hQ hR htQ htR f hf
  refine ⟨p',r,hfree,hi,hr,?_,?_⟩
  · intro a
    exact ⟨metricLength_pos E F a.val,congrArg Real.sqrt (hl a)⟩
  · intro a b
    exact reach_to_vertex E F f hf (hreach a b)

end
end PolygonDissection.LeafVertexProjection

end

section
-- Source: PolygonDissection/LeafActualVD.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.LeafVertexProjection

/-! The VD edge is the owner-tagged T corner; the S corner is
normalized by the actual inverse rigid motion. Distinct corners at
one point remain distinct parallel edge occurrences. The finite
graph is the range of these labels, not an enumeration of paths. -/
namespace PolygonDissection.LeafActualVD
open Set ProblemStatement LeafRigidCorners LeafTrueEdges LeafActualCongruence
open LeafGeometricPairing LeafActualPairing LeafPairTransport LeafSlotPairing
open LeafVertexProjection
noncomputable section

variable {A X Y : Type*} {Q R : A → Set Plane}
variable (E : EdgeSystem Q X) (F : EdgeSystem R Y)
variable (f : A → RigidMotion)
variable (hf : ∀ i, (f i).toEquiv '' Q i = R i)

abbrev Slot (X Y : Type*) := (X ⊕ Y) × Bool

def label : Slot X Y → A × Plane
  | (Sum.inl x,b) => (E.owner x,if b then E.q x else E.p x)
  | (Sum.inr y,b) => (F.owner y,
      (f (F.owner y)).toEquiv.symm (if b then F.q y else F.p y))

def endVertex (e : A × Plane) (b : Bool) : TaggedVertex :=
  if b then (true,(f e.1).toEquiv e.2) else (false,e.2)

theorem slotVertex_label (d : Slot X Y) :
    slotVertex E F d = endVertex f (label E F f d) (placement d.1) := by
  rcases d with ⟨a,b⟩
  cases a <;> cases b <;>
    simp [slotVertex,endVertex,label,placement,p,q,starts]

include hf in
theorem label_corner (d : Slot X Y) :
    trueCorner (Q (label E F f d).1) (label E F f d).2 := by
  rcases d with ⟨a,b⟩
  cases a with
  | inl x =>
    cases b
    · exact (E.edge x).2.1
    · exact (E.edge x).2.2.1
  | inr y =>
    cases b
    · change trueCorner (Q (F.owner y)) ((f (F.owner y)).toEquiv.symm (F.p y))
      apply (trueCorner_image_iff (f (F.owner y)) _ _).mp
      rw [hf,Equiv.apply_symm_apply]
      exact (F.edge y).2.1
    · change trueCorner (Q (F.owner y)) ((f (F.owner y)).toEquiv.symm (F.q y))
      apply (trueCorner_image_iff (f (F.owner y)) _ _).mp
      rw [hf,Equiv.apply_symm_apply]
      exact (F.edge y).2.2.1

abbrev Cs := lift (C E F f hf) (revC E F f hf)
abbrev Is := lift (I E F) (exactReverse (I E F))

theorem Cs_involutive : Function.Involutive (Cs E F f hf) :=
  lift_involutive _ _ (across_involutive _) (across_reverse _ _)

theorem Cs_placement (d : Slot X Y) :
    placement (Cs E F f hf d).1 = !placement d.1 := by
  rcases d with ⟨a,b⟩
  cases a <;> rfl

theorem Cs_label_forward (x : X) (b : Bool) :
    label E F f (Cs E F f hf (Sum.inl x,b)) =
      label E F f (Sum.inl x,b) := by
  let y := congrEquiv E F f hf x
  have ho : F.owner y = E.owner x := (matchFun_spec E F f hf x).1
  have he := congrEquiv_endpoints E F f hf x
  cases hr : congrReverse E F f hf x <;> simp [hr] at he
  · cases b
    · simp only [Cs,lift,C,revC,across,acrossReverse,hr,label]
      change (F.owner y,(f (F.owner y)).toEquiv.symm (F.p y)) =
        (E.owner x,E.p x)
      rw [ho,← he.1,Equiv.symm_apply_apply]
    · simp only [Cs,lift,C,revC,across,acrossReverse,hr,label]
      change (F.owner y,(f (F.owner y)).toEquiv.symm (F.q y)) =
        (E.owner x,E.q x)
      rw [ho,← he.2,Equiv.symm_apply_apply]
  · cases b
    · simp only [Cs,lift,C,revC,across,acrossReverse,hr,label]
      change (F.owner y,(f (F.owner y)).toEquiv.symm (F.q y)) =
        (E.owner x,E.p x)
      rw [ho,← he.1,Equiv.symm_apply_apply]
    · simp only [Cs,lift,C,revC,across,acrossReverse,hr,label]
      change (F.owner y,(f (F.owner y)).toEquiv.symm (F.p y)) =
        (E.owner x,E.q x)
      rw [ho,← he.2,Equiv.symm_apply_apply]

theorem Cs_label (d : Slot X Y) :
    label E F f (Cs E F f hf d) = label E F f d := by
  rcases d with ⟨a,b⟩
  cases a with
  | inl x => exact Cs_label_forward E F f hf x b
  | inr y =>
    let d : Slot X Y := (Sum.inr y,b)
    have h := Cs_label_forward E F f hf ((congrEquiv E F f hf).symm y)
      (Bool.xor b (congrReverse E F f hf ((congrEquiv E F f hf).symm y)))
    change label E F f (Cs E F f hf (Cs E F f hf d)) =
      label E F f (Cs E F f hf d) at h
    rw [Cs_involutive E F f hf d] at h
    exact h.symm

/-- Nonfixed I moves at the same vertex to a different owner.
This is strictly stronger than preservation of the vertex component;
it ensures a different VD edge even for parallel edges. -/
theorem Is_label_ne (d : Slot X Y) (hn : Is E F d ≠ d) :
    label E F f (Is E F d) ≠ label E F f d := by
  classical
  rcases d with ⟨a,b⟩
  have ha : I E F a ≠ a := fun h => hn ((exactLift_fixed (I E F) (a,b)).mpr h)
  have hex : ∃ c, opposite (p E F) (q E F) placement a c := by
    by_contra h
    apply ha
    unfold I overlap
    rw [dif_neg h]
  have he : opposite (p E F) (q E F) placement a (I E F a) := by
    unfold I overlap
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  intro h
  have hown := congrArg Prod.fst h
  cases a with
  | inl x =>
    cases hI : I E F (Sum.inl x) with
    | inl y =>
      have he' : E.p x = E.q y ∧ E.q x = E.p y := by
        simpa [opposite,hI,placement,p,q,starts] using he
      have ho : E.owner y = E.owner x := by
        simpa [Is,lift,hI,label] using hown
      exact opposite_other_owner E he' ho.symm
    | inr y => simp [opposite,hI,placement] at he
  | inr x =>
    cases hI : I E F (Sum.inr x) with
    | inl y => simp [opposite,hI,placement] at he
    | inr y =>
      have he' : F.p x = F.q y ∧ F.q x = F.p y := by
        simpa [opposite,hI,placement,p,q,starts] using he
      have ho : F.owner y = F.owner x := by
        simpa [Is,lift,hI,label] using hown
      exact opposite_other_owner F he' ho.symm

abbrev V := Set.range (slotVertex E F)
abbrev Edge := Set.range (label E F f)

def vertex (d : Slot X Y) : V E F := ⟨_,d,rfl⟩
def edge (d : Slot X Y) : Edge E F f := ⟨_,d,rfl⟩

instance [Finite X] [Finite Y] : Finite (V E F) :=
  Finite.of_surjective (vertex E F) (by rintro ⟨x,d,rfl⟩; exact ⟨d,rfl⟩)
instance [Finite X] [Finite Y] : Finite (Edge E F f) :=
  Finite.of_surjective (edge E F f) (by rintro ⟨x,d,rfl⟩; exact ⟨d,rfl⟩)

include hf in
theorem endVertex_mem (e : Edge E F f) (b : Bool) :
    endVertex f e.val b ∈ Set.range (slotVertex E F) := by
  obtain ⟨d,hd⟩ := e.property
  by_cases h : placement d.1 = b
  · exact ⟨d,by rw [slotVertex_label,hd,h]⟩
  · refine ⟨Cs E F f hf d,?_⟩
    rw [slotVertex_label,Cs_label,hd,Cs_placement]
    have hb : (! (placement d.1)) = b := by
      cases b <;> cases hp : placement d.1 <;> simp_all
    rw [hb]

def src (e : Edge E F f) : V E F :=
  ⟨_,endVertex_mem E F f hf e false⟩
def dst (e : Edge E F f) : V E F :=
  ⟨_,endVertex_mem E F f hf e true⟩

theorem C_ends (d : Slot X Y) :
    (vertex E F d = src E F f hf (edge E F f d) ∧
      vertex E F (Cs E F f hf d) = dst E F f hf (edge E F f d)) ∨
    (vertex E F d = dst E F f hf (edge E F f d) ∧
      vertex E F (Cs E F f hf d) = src E F f hf (edge E F f d)) := by
  have h := slotVertex_label E F f d
  have hc := slotVertex_label E F f (Cs E F f hf d)
  rw [Cs_label,Cs_placement] at hc
  cases hp : placement d.1
  · exact Or.inl ⟨Subtype.ext (by simpa [hp,vertex,src,dst,edge] using h),
      Subtype.ext (by simpa [hp,vertex,src,dst,edge] using hc)⟩
  · exact Or.inr ⟨Subtype.ext (by simpa [hp,vertex,src,dst,edge] using h),
      Subtype.ext (by simpa [hp,vertex,src,dst,edge] using hc)⟩

theorem I_vertex (d : Slot X Y) :
    vertex E F (Is E F d) = vertex E F d :=
  Subtype.ext (overlap_slot_vertex E F d)

theorem I_edge_ne (d : Slot X Y) (h : Is E F d ≠ d) :
    edge E F f (Is E F d) ≠ edge E F f d :=
  fun he => Is_label_ne E F f d h (congrArg Subtype.val he)

end
end PolygonDissection.LeafActualVD
end

section
-- Source: PolygonDissection/LeafVDCornerCoverage.lean
-- import hoisted: import PolygonDissection.LeafActualVD
-- import hoisted: import PolygonDissection.LeafRealPieces

/-! The finite VD edge labels are exactly intrinsic true corners
in one placement, not the two endpoint slots incident to each corner.
This prevents double counting in degree and angle sums. -/
namespace PolygonDissection.LeafVDCornerCoverage
open Set ProblemStatement LeafRigidCorners LeafTrueEdges LeafActualCongruence
open LeafCornerOccurrences LeafRealPieces LeafActualVD
noncomputable section

variable {A X Y : Type*} {Q R : A → Set Plane}
variable (E : EdgeSystem Q X) (F : EdgeSystem R Y)
variable (f : A → RigidMotion)
variable (hf : ∀ i, (f i).toEquiv '' Q i = R i)

def edgeCorner (e : Edge E F f) : IntrinsicCorner Q := by
  refine ⟨e.val,?_⟩
  obtain ⟨d,hd⟩ := e.property
  rw [← hd]
  exact label_corner E F f hf d

theorem edgeCorner_bijective
    (hstart : ∀ i p, trueCorner (Q i) p → ∃ x, E.owner x = i ∧ E.p x = p) :
    Function.Bijective (edgeCorner E F f hf) := by
  constructor
  · intro a b h
    exact Subtype.ext (congrArg (fun c : IntrinsicCorner Q => c.val) h)
  · rintro ⟨⟨i,p⟩,hp⟩
    obtain ⟨x,hi,hp'⟩ := hstart i p hp
    refine ⟨edge E F f (Sum.inl x,false),?_⟩
    exact Subtype.ext (Prod.ext hi hp')

def cornerEquiv
    (hstart : ∀ i p, trueCorner (Q i) p → ∃ x, E.owner x = i ∧ E.p x = p) :
    Edge E F f ≃ IntrinsicCorner Q :=
  Equiv.ofBijective (edgeCorner E F f hf) (edgeCorner_bijective E F f hf hstart)

theorem restricted_starts {B : Type*} {P : B → Set Plane} {Z : Type*}
    (G : EdgeSystem P Z) (ι : A → B) (hi : Function.Injective ι)
    (hstart : ∀ i p, trueCorner (P i) p → ∃ x, G.owner x = i ∧ G.p x = p)
    (i : A) (p : Plane) (hp : trueCorner (P (ι i)) p) :
    ∃ x, (restrictEdges G ι hi).owner x = i ∧ (restrictEdges G ι hi).p x = p := by
  obtain ⟨x,hx,hp'⟩ := hstart (ι i) p hp
  let z : RealEdges G ι := ⟨x,⟨i,hx⟩⟩
  refine ⟨z,?_,hp'⟩
  apply hi
  exact (realOwner_spec G ι z).symm.trans hx

section Raw
open GeometricSubdivision LocalPolygonGeometry CellOwnerWitness CellFaceOrder DirectedCells
variable {B : Type*} [Fintype B] {n : B → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ}
  {P : B → Set Plane}
variable (D : Data n v s P) (V : Finset Plane)
variable (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
variable (hb : ∀ i, frontier (P i) = ⋃ k, ProblemStatement.edge (v i) k)
variable (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
  (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
  (x = v i l ∨ x = v i (ProblemStatement.next l)))
variable (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
  edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
variable (hvmem : ∀ i k, v i k ∈ V)

theorem raw_starts (i : B) (p : Plane) (hp : trueCorner (P i) p) :
    ∃ x, (rawEdges D V hn hv hb hs hex hvmem).owner x = i ∧
      (rawEdges D V hn hv hb hs hex hvmem).p x = p := by
  obtain ⟨d,⟨hi,hd⟩,_⟩ := corner_occurrence D V hn hv hb hs hex hvmem i p hp
  have hc : trueCorner (P d.1) (D.start d) := by rw [hi,hd]; exact hp
  exact ⟨⟨d,hc⟩,hi,hd⟩

end Raw
end
end PolygonDissection.LeafVDCornerCoverage
end

section
-- Source: PolygonDissection/Research/LeafTransport/Actual.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.LeafTransport.Projection
-- import hoisted: import PolygonDissection.Research.LeafTransport.SlotWords
-- import hoisted: import PolygonDissection.Research.LeafTransport.LocalWalk
-- import hoisted: import PolygonDissection.LeafActualVD
-- import hoisted: import PolygonDissection.LeafVDComponent

/-! # Specialization to the two geometric true-edge systems
The owner, directed motion and corner occurrence are read from the very same slot. -/
namespace PolygonDissection.Research.LeafTransport.Actual
open ProblemStatement LeafTrueEdges LeafActualCongruence LeafActualPairing LeafGeometricPairing
open LeafPairTransport LeafSlotPairing LeafVertexProjection LeafActualVD AlternatingLeaf
noncomputable section

variable {A X Y : Type*} {Q R : A → Set Plane} (E : EdgeSystem Q X) (F : EdgeSystem R Y)
    (f : A → RigidMotion) (hf : ∀ i, (f i).toEquiv '' Q i = R i)

/-- The letter records which piece acted and which shore the departing slot occupied. -/
abbrev letter := ownerLetter f (fun d : Slot X Y => (label E F f d).1)
  (fun d => placement d.1)

theorem cross_position (d : Slot X Y) :
    letter E F f d (slotVertex E F d).2 = (slotVertex E F (Cs E F f hf d)).2 := by
  rw [slotVertex_label E F f d, slotVertex_label E F f (Cs E F f hf d),
    Cs_label, Cs_placement]
  cases h : placement d.1 <;> simp [letter, ownerLetter, endVertex, h]

theorem prefix_position (a : Slot X Y) (n : ℕ) :
    evalWord (letter E F f) (crossings (Cs E F f hf) (Is E F) a n) (slotVertex E F a).2 =
      (slotVertex E F (alt (Cs E F f hf) (Is E F) a n)).2 := by
  simpa using LeafTransport.prefix_position (Cs E F f hf) (Is E F)
    (fun d => (slotVertex E F d).2) (fun d => [d]) (letter E F f)
    (cross_position E F f hf) (fun d => congrArg Prod.snd (overlap_slot_vertex E F d)) a n

/-- Local geometric uniqueness of the exact opposite gives an involution on both endpoint bits. -/
theorem join_involutive
    (hu : ∀ a b c, opposite (p E F) (q E F) placement a b →
      opposite (p E F) (q E F) placement a c → b = c) : Function.Involutive (Is E F) := by
  have hI := overlap_involutive (p E F) (q E F) placement hu
  exact lift_involutive _ _ hI (exactReverse_invariant _ hI)

/-- A local pairing J on the free *slots* may act at a new owner. Only
point preservation is required for the word equation. Each block expands
back to the original geometric letters, including the source/target shore. -/
theorem eliminated_position [Finite X] [Finite Y]
    (hI : Function.Involutive (Is E F))
    (h : UniqueOther (Cs E F f hf) (Is E F))
    (J : Leaf (Is E F) → Leaf (Is E F)) (hJ : Function.Involutive J)
    (h₂ : UniqueOther (partner (Cs E F f hf) (Is E F) h) J)
    (join : ∀ x, (slotVertex E F (J x).val).2 = (slotVertex E F x.val).2) (a : Leaf J) :
    let c := Cs E F f hf
    let i := Is E F
    let m := partner c i h
    let inner := fun x : Leaf i => crossings c i x.val
      (hit c i (Cs_involutive E F f hf) hI x.val x.property)
    let t := hit m J (partner_involutive c i (Cs_involutive E F f hf) hI h) hJ a.val a.property
    evalWord (letter E F f) ((crossings m J a.val t).flatMap inner) (slotVertex E F a.val.val).2 =
      (slotVertex E F (partner m J h₂ a).val.val).2 :=
  eliminated_word _ _ (Cs_involutive E F f hf) hI h J hJ h₂ a (fun d => (slotVertex E F d).2)
    (letter E F f) (cross_position E F f hf)
    (fun d => congrArg Prod.snd (overlap_slot_vertex E F d)) join

/-- Project the actual first-hit route. The two shore tags exclude loops, and
the existing owner-sensitive join lemma excludes immediate return on an edge. -/
theorem corner_nonbacktracking [Finite X] [Finite Y]
    (hI : Function.Involutive (Is E F)) (a : Leaf (Is E F)) (k : ℕ)
    (hk : hit (Cs E F f hf) (Is E F) (Cs_involutive E F f hf) hI a.val a.property = 2*k+1) :
    CornerTree.Nonbacktracking
      (CornerTree.flagRoute (src E F f hf) (dst E F f hf) (vertex E F) (edge E F f)
        (Cs E F f hf) (Is E F) (C_ends E F f hf) (I_vertex E F) a.val (k+1)) := by
  apply CornerTree.firstHit_nonbacktracking _ _ _ _ _ _ _ _ _ hI _ _ (I_edge_ne E F f) a k hk
  · intro e h
    exact Bool.noConfusion (show false = true from congrArg (fun z : V E F => z.val.1) h)
  · exact fun d => Subtype.ext (Cs_label E F f hf d)

/-- For the actual flags, the projected first-hit itinerary is the unique
nonbacktracking walk between the first flag and its partner whenever their
corner component has rank zero. Other components may contain cycles. -/
theorem unique_corner_route [Finite X] [Finite Y]
    (hI : Function.Involutive (Is E F)) (a : Leaf (Is E F))
    (ht : LeafVDComponent.rank (src E F f hf) (dst E F f hf) (vertex E F a.val) = 0) :
    let c := Cs E F f hf
    let i := Is E F
    let t := hit c i (Cs_involutive E F f hf) hI a.val a.property
    let G := CornerTree.subdivision (src E F f hf) (dst E F f hf)
    ∃! w : G.Walk (.inl (vertex E F a.val)) (.inl (vertex E F (alt c i a.val t))),
      CornerTree.Nonbacktracking w := by
  try dsimp only
  let t := hit (Cs E F f hf) (Is E F) (Cs_involutive E F f hf) hI a.val a.property
  let k := t/2
  have odd := (hit_spec (Cs E F f hf) (Is E F) (Cs_involutive E F f hf) hI a.val a.property).1
  change t % 2 = 1 at odd
  have eq : t = 2*k+1 := by dsimp [k]; omega
  let w := CornerTree.flagRoute (src E F f hf) (dst E F f hf) (vertex E F) (edge E F f)
    (Cs E F f hf) (Is E F) (C_ends E F f hf) (I_vertex E F) a.val (k+1)
  have dest : vertex E F (alt (Cs E F f hf) (Is E F) a.val (2*(0+(k+1)))) =
      vertex E F (alt (Cs E F f hf) (Is E F) a.val t) := by
    rw [Nat.zero_add,join_step,I_vertex,eq]
  have nb : CornerTree.Nonbacktracking (w.copy rfl (congrArg Sum.inl dest)) := by
    simpa only [CornerTree.Nonbacktracking, SimpleGraph.Walk.length_copy,
      SimpleGraph.Walk.getVert_copy] using corner_nonbacktracking E F f hf hI a k eq
  refine ⟨_,nb,fun q hq => CornerTree.walk_unique_at_rank_zero _ _ _ ht .refl ?_ q _ hq nb⟩
  exact LeafVDComponent.slot_reach_mem _ _ _ _ _ _ _ (C_ends E F f hf)
    (I_vertex E F) .refl (reach_alt _ _ a.val t)

end
end PolygonDissection.Research.LeafTransport.Actual
end

section
-- Source: PolygonDissection/LeafVDAngleBalance.lean
-- import hoisted: import PolygonDissection.LeafVDCornerCoverage
-- import hoisted: import PolygonDissection.LeafRealAngleFiber
-- import hoisted: import PolygonDissection.LeafAngleCongruence
-- import hoisted: import PolygonDissection.LeafComponentRestriction
-- import hoisted: import PolygonDissection.IntegralAngleFlow

/-! Numeric angle consumer of the existing actual VD graph.
Angle values are supplied by LeafRealAngleFiber.realAngle on each
placement's real-owner restriction of the SAME raw witness.
No direction group, phase, J, or finite boundary root appears here. -/
namespace PolygonDissection.LeafVDAngleBalance
open Set ProblemStatement LeafRigidCorners LeafCornerOccurrences
open LeafActualCongruence LeafActualVD LeafVDCornerCoverage
open LeafComponentBalance
open scoped BigOperators
noncomputable section

variable {A X Y : Type*} {Q R : A → Set Plane}
variable (E : EdgeSystem Q X) (F : EdgeSystem R Y)
variable (f : A → RigidMotion)
variable (hf : ∀ i, (f i).toEquiv '' Q i = R i)

def cornerImage (c : IntrinsicCorner Q) : IntrinsicCorner R := by
  refine ⟨(c.val.1,(f c.val.1).toEquiv c.val.2),?_⟩
  rw [← hf]
  exact (trueCorner_image_iff (f c.val.1) _ _).mpr c.property

def cornerPreimage (c : IntrinsicCorner R) : IntrinsicCorner Q := by
  refine ⟨(c.val.1,(f c.val.1).toEquiv.symm c.val.2),?_⟩
  apply (trueCorner_image_iff (f c.val.1) _ _).mp
  rw [hf,Equiv.apply_symm_apply]
  exact c.property

def intrinsicCongr : IntrinsicCorner Q ≃ IntrinsicCorner R where
  toFun := cornerImage f hf
  invFun := cornerPreimage f hf
  left_inv c := by
    apply Subtype.ext
    exact Prod.ext rfl ((f c.val.1).toEquiv.symm_apply_apply _)
  right_inv c := by
    apply Subtype.ext
    exact Prod.ext rfl ((f c.val.1).toEquiv.apply_symm_apply _)

variable (hstart : ∀ i p, trueCorner (Q i) p → ∃ x, E.owner x = i ∧ E.p x = p)

def Tcorner : Edge E F f ≃ IntrinsicCorner Q :=
  cornerEquiv E F f hf hstart

def Scorner : Edge E F f ≃ IntrinsicCorner R :=
  (Tcorner E F f hf hstart).trans (intrinsicCongr f hf)

variable (angleT : IntrinsicCorner Q → ℝ) (angleS : IntrinsicCorner R → ℝ)

def weight (e : Edge E F f) : ℝ := angleT (edgeCorner E F f hf e)-6

theorem weight_at_S
    (hang : ∀ c, angleS (intrinsicCongr f hf c) = angleT c)
    (e : Edge E F f) :
    weight E F f hf angleT e = angleS (Scorner E F f hf hstart e)-6 := by
  change angleT (edgeCorner E F f hf e)-6 =
    angleS (intrinsicCongr f hf (edgeCorner E F f hf e))-6
  rw [hang]

theorem src_value (e : Edge E F f) :
    (src E F f hf e).val = (false,(Tcorner E F f hf hstart e).val.2) := rfl

theorem dst_value (e : Edge E F f) :
    (dst E F f hf e).val = (true,(Scorner E F f hf hstart e).val.2) := rfl

variable [Fintype (Edge E F f)] [Fintype (V E F)]
variable [Fintype (IntrinsicCorner Q)] [Fintype (IntrinsicCorner R)]

include hstart in
/-- The demand sums each actual corner once at the vertex, through
the actual VD edge bijection. Two slots per corner do not enter. -/
theorem demand_at_T (z : V E F) (hz : z.val.1 = false) :
    demand (src E F f hf) (dst E F f hf) (weight E F f hf angleT) z =
      ∑ c : IntrinsicCorner Q,
        if c.val.2 = z.val.2 then angleT c - 6 else 0 := by
  classical
  unfold demand
  rw [← (Tcorner E F f hf hstart).sum_comp]
  apply Finset.sum_congr rfl
  intro e _
  have hs : src E F f hf e = z ↔
      (Tcorner E F f hf hstart e).val.2 = z.val.2 := by
    constructor
    · intro h
      exact congrArg (fun x : V E F => x.val.2) h
    · intro h
      exact Subtype.ext (Prod.ext hz.symm h)
  have hd : dst E F f hf e ≠ z := by
    intro he
    have h := congrArg (fun x : V E F => x.val.1) he
    change true = z.val.1 at h
    simp [hz] at h
  simp only [hs, hd, if_false, sub_zero]
  rfl

include hstart in
theorem demand_at_S (hang : ∀ c, angleS (intrinsicCongr f hf c) = angleT c)
    (z : V E F) (hz : z.val.1 = true) :
    demand (src E F f hf) (dst E F f hf) (weight E F f hf angleT) z =
      -(∑ c : IntrinsicCorner R,
        if c.val.2 = z.val.2 then angleS c - 6 else 0) := by
  classical
  unfold demand
  rw [← Finset.sum_neg_distrib,← (Scorner E F f hf hstart).sum_comp]
  apply Finset.sum_congr rfl
  intro e _
  have hd : dst E F f hf e = z ↔
      (Scorner E F f hf hstart e).val.2 = z.val.2 := by
    constructor
    · intro h
      exact congrArg (fun x : V E F => x.val.2) h
    · intro h
      exact Subtype.ext (Prod.ext hz.symm h)
  have hs : src E F f hf e ≠ z := by
    intro he
    have h := congrArg (fun x : V E F => x.val.1) he
    change false = z.val.1 at h
    simp [hz] at h
  rw [weight_at_S E F f hf hstart angleT angleS hang]
  simp [hs,hd]

include hstart in
/-- The two raw local balances have already been computed on the
same intrinsic corners. Apply the sign convention once, at the VD
vertex, rather than separately in the compact and tree arguments. -/
theorem demand_of_local (hang : ∀ c, angleS (intrinsicCongr f hf c) = angleT c)
    (b : V E F → ℤ)
    (hT : ∀ z : V E F, z.val.1 = false →
      (∑ c : IntrinsicCorner Q, if c.val.2 = z.val.2 then angleT c-6 else 0) = (b z : ℝ))
    (hS : ∀ z : V E F, z.val.1 = true →
      (∑ c : IntrinsicCorner R, if c.val.2 = z.val.2 then angleS c-6 else 0) = -(b z : ℝ)) :
    ∀ z, demand (src E F f hf) (dst E F f hf) (weight E F f hf angleT) z =
      (b z : ℝ) := by
  intro z
  cases hz : z.val.1
  · rw [demand_at_T E F f hf hstart angleT z hz,hT z hz]
  · rw [demand_at_S E F f hf hstart angleT angleS hang z hz,hS z hz,neg_neg]

end

section Component
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (u v : E → V) (r : V)

/-- Explicit sign bridge. FiniteSemantics uses T-positive/S-negative;
ReducedIncidence.boundary is destination minus source. -/
theorem boundary_eq_neg_demand (w : E → ℝ) (x : {x : V // x ≠ r}) :
    ReducedIncidence.boundary (K := ℝ) r u v w x =
      - demand u v w x.val := by
  classical
  rw [ReducedIncidence.boundary_apply]
  unfold demand
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring

/-- One local integer balance feeds BOTH the component equation and
the tree angle integrality lemma. This theorem is applied to the
component subtypes of LeafVDComponent, not to the full graph. -/
theorem tree_angle_of_demand (hc : ∀ x, Relation.ReflTransGen
    (ReducedIncidence.Adj u v) r x)
    (htree : Fintype.card E + 1 = Fintype.card V)
    (angle : E → ℝ) (b : V → ℤ)
    (hb : ∀ x, demand u v (fun e => angle e-6) x = (b x : ℝ)) :
    ∀ e, ∃ k : ℤ, angle e = (k : ℝ) := by
  obtain ⟨z,hz⟩ := AngleFlowBridge.forest_integral r u v hc htree
    (fun x => -b x.val) (fun e => angle e-6) (by
      intro x
      rw [boundary_eq_neg_demand,hb]
      push_cast
      rfl)
  intro e
  refine ⟨z e+6,?_⟩
  push_cast
  linarith [hz e]

/-- Common consumer of one global angle-demand equation. The same
component subtypes, edge weights and rank supply both the compact
balance/rank conditions and the forest integrality implication. -/
theorem component_angle_supply
    [Fintype (LeafVDComponent.CV u v r)] [Fintype (LeafVDComponent.CE u v r)]
    (angle : E → ℝ) (b : V → ℤ)
    (hb : ∀ x, demand u v (fun e => angle e-6) x = (b x : ℝ)) :
    (∑ x : LeafVDComponent.CV u v r, b x.val) = 0 ∧
    2*(LeafVDComponent.rank u v r : ℤ) =
      2+∑ x : LeafVDComponent.CV u v r, ((LeafTreeSupport.degree u v x.val : ℤ)-2) ∧
    (LeafVDComponent.rank u v r = 0 →
      ∀ e : LeafVDComponent.CE u v r, ∃ k : ℤ, angle e.val = (k : ℝ)) := by
  classical
  have h := LeafComponentRestriction.component_supply u v r (fun e => angle e-6) b hb
  refine ⟨h.1,h.2,?_⟩
  intro hr
  exact tree_angle_of_demand (LeafVDComponent.src u v r) (LeafVDComponent.dst u v r)
    (LeafVDComponent.base u v r) (LeafVDComponent.connected u v r)
    ((LeafVDComponent.rank_zero_iff u v r).mp hr) (fun e => angle e.val)
    (fun x => b x.val) (fun x =>
      (LeafComponentRestriction.demand_restrict u v r (fun e => angle e - 6) x).trans (hb x.val))

end Component
end PolygonDissection.LeafVDAngleBalance
end
