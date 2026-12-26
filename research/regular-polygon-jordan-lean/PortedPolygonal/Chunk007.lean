-- MODIFIED source layout / imports for Lean 4.32.2 by the RegularJordan port.
-- Based on Kaito Ariga, kanicoro0/regular-polygon-dissection, 757b4a18eea87584707afe09edc34cd3d36325cd.
-- Apache-2.0. See the vendor license and attribution.
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import PortedPolygonal.Chunk000
import PortedPolygonal.Chunk001
import PortedPolygonal.Chunk004
import PortedPolygonal.Chunk005
import PortedPolygonal.Chunk006

section
-- Source: PolygonDissection/LeafActualAngleBridge.lean
-- import hoisted: import PolygonDissection.LeafVDAngleBalance

/-! Final readout adapter for the two existing raw witnesses.
Use the joint angle supplier, the existing intrinsic corner correspondence
and the existing VD edge labels. This file contains no angle geometry,
new matching, independent numbering, or duplicate incidence proof. -/
namespace PolygonDissection.LeafActualAngleBridge
open Set ProblemStatement GeometricSubdivision LocalPolygonGeometry
open CellOwnerWitness CellFaceOrder DirectedCells CellOrientation CellAngleArc
open LeafRigidCorners LeafCornerOccurrences LeafRealAngleFiber
open LeafAngleSupply LeafAngleCongruence LeafAngleDemand CellAngleAccounting
open CellAngularFiber LeafActualCongruence LeafActualVD LeafVDAngleBalance
open scoped BigOperators
noncomputable section

/-- The actual VD vertex set is precisely the set of tagged
points with a true corner in some piece. This identification
uses either endpoint of the existing true edges. -/
theorem tagged_mem_iff_true
    {B X Y : Type*} {P Q : B → Set Plane}
    (E : EdgeSystem P X) (F : EdgeSystem Q Y)
    (hE : ∀ i p, trueCorner (P i) p → ∃ x, E.owner x = i ∧ E.p x = p)
    (hF : ∀ i p, trueCorner (Q i) p → ∃ y, F.owner y = i ∧ F.p y = p)
    (side : Bool) (p : Plane) :
    (side, p) ∈ LeafActualVD.V E F ↔
      ∃ i, trueCorner ((if side then Q else P) i) p := by
  constructor
  · rintro ⟨⟨x | y, e⟩, h⟩
    · have h' : (false, if e then E.q x else E.p x) = (side, p) := h
      obtain ⟨hs, hp⟩ := Prod.mk.inj h'
      subst side
      refine ⟨E.owner x, ?_⟩
      rw [← hp]
      cases e
      · exact (E.edge x).2.1
      · exact (E.edge x).2.2.1
    · have h' : (true, if e then F.q y else F.p y) = (side, p) := h
      obtain ⟨hs, hp⟩ := Prod.mk.inj h'
      subst side
      refine ⟨F.owner y, ?_⟩
      rw [← hp]
      cases e
      · exact (F.edge y).2.1
      · exact (F.edge y).2.2.1
  · rintro ⟨i, h⟩
    cases side
    · obtain ⟨x, _, hp⟩ := hE i p h
      exact ⟨(Sum.inl x, false), Prod.ext rfl hp⟩
    · obtain ⟨y, _, hp⟩ := hF i p h
      exact ⟨(Sum.inr y, false), Prod.ext rfl hp⟩

variable {A : Type*} [Fintype A]
  {n : Option A → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : Option A → Set Plane}
  {n' : Option A → ℕ} {v' : ∀ i, Fin (n' i) → Plane}
  {s' : ∀ i, Fin (n' i) → Finset ℝ} {R : Option A → Set Plane}
variable (D : Data n v s Q) (D' : Data n' v' s' R)
variable (e : Corner D ≃ IntrinsicCorner Q)
variable (e' : Corner D' ≃ IntrinsicCorner R)
variable (he : ∀ d, e d = cornerCoordinates D d)
variable (he' : ∀ d, e' d = cornerCoordinates D' d)
variable (f : A → RigidMotion)
variable (hf : ∀ i, (f i).toEquiv '' Q (some i) = R (some i))

include he he' in
/-- The two selected raw darts correspond under precisely the rigid
map used in the actual VD edge label. Do not transport an entire
true edge merely to get its angle. -/
theorem actual_corner_angle_congr
    (V W : Finset Plane)
    (hb : ∀ i, frontier (Q i)=⋃ j, ProblemStatement.edge (v i) j)
    (hex : ∀ i j t, t∈s i j ↔ 0≤t ∧ t≤1 ∧
      edgePoint (v i j) (v i (ProblemStatement.next j)) t∈V)
    (hb' : ∀ i, frontier (R i)=⋃ j, ProblemStatement.edge (v' i) j)
    (hex' : ∀ i j t, t∈s' i j ↔ 0≤t ∧ t≤1 ∧
      edgePoint (v' i j) (v' i (ProblemStatement.next j)) t∈W)
    (hvmem' : ∀ i j, v' i j∈W)
    (hL : ∀ (d : Occurrence n s) (t : ℝ), 0<t → t<1 →
      SideAt (Q d.1) (D.start d) (D.finish d)
        (edgePoint (D.start d) (D.finish d) t) true)
    (hR : ∀ (d : Occurrence n s) (t : ℝ), 0<t → t<1 →
      SideAt (Q d.1) (D.start d) (D.start (D.phi.symm d))
        (edgePoint (D.start d) (D.start (D.phi.symm d)) t) false)
    (hL' : ∀ (d : Occurrence n' s') (t : ℝ), 0<t → t<1 →
      SideAt (R d.1) (D'.start d) (D'.finish d)
        (edgePoint (D'.start d) (D'.finish d) t) true)
    (hR' : ∀ (d : Occurrence n' s') (t : ℝ), 0<t → t<1 →
      SideAt (R d.1) (D'.start d) (D'.start (D'.phi.symm d))
        (edgePoint (D'.start d) (D'.start (D'.phi.symm d)) t) false)
    (c : RealCorner (Q := Q)) :
    realAngle D' e' (intrinsicCongr f hf c) = realAngle D e c := by
  let c' := intrinsicCongr f hf c
  let d := (raw D e c).val
  let d' := (raw D' e' c').val
  have h := raw_coordinates D e he c
  have h' := raw_coordinates D' e' he' c'
  have ho : R d'.1 = (f c.val.1).toEquiv '' Q d.1 := by
    change R (raw D' e' c').val.1 =
      (f c.val.1).toEquiv '' Q (raw D e c).val.1
    rw [h.1,h'.1]
    change R (some c.val.1) = (f c.val.1).toEquiv '' Q (some c.val.1)
    exact (hf c.val.1).symm
  have hp : D'.start d' = (f c.val.1).toEquiv (D.start d) := by
    change D'.start (raw D' e' c').val =
      (f c.val.1).toEquiv (D.start (raw D e c).val)
    rw [h.2,h'.2]
    rfl
  have hang := raw_congruent_angle D D' V W hb hex hb' hex' hvmem'
    d d' (f c.val.1) ho hp (hL d) (hR d) (hL' d') (hR' d')
  change rawAngle D' d' / (Real.pi/6) = rawAngle D d / (Real.pi/6)
  rw [hang]

include he in
/-- The local centered sum and the retained degree are read from the
same actual raw fiber, through its existing coordinate equivalence.
The geometric integer supplier is LeafAngleDemand; do not repeat
its flat/exterior calculation. -/
theorem read_local (p : Plane)
    [Fintype (RealCorner (Q := Q))] [Fintype (Fiber D p)]
    (b : ℤ) (h : (∑ d ∈ trueSectors D p, shifted (sectorAngle D p d)) = (b : ℝ)) :
    (∑ c : RealCorner (Q := Q), if c.val.2 = p then realAngle D e c - 6 else 0) =
      (b : ℝ) ∧
    (∑ c : RealCorner (Q := Q), if c.val.2 = p then (1:ℕ) else 0) =
      (trueSectors D p).card :=
  ⟨(local_centered_sum D e he p).trans h,local_degree D e he p⟩

include he in
/-- Presence in the true-sector fiber is tested without choosing a
particular outgoing edge or identifying any two owners. -/
theorem trueSectors_nonempty_iff (p : Plane) [Fintype (Fiber D p)] :
    (trueSectors D p).Nonempty ↔ ∃ i : A, trueCorner (Q (some i)) p := by
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨hne, ht⟩ := (mem_trueSectors D p d).mp hd
    cases ho : d.val.1 with
    | none => exact (hne ho).elim
    | some i => exact ⟨i, ho ▸ ht⟩
  · rintro ⟨i, hi⟩
    let c : IntrinsicCorner Q := ⟨(some i, p),hi⟩
    let d := e.symm c
    have h := he d
    change e (e.symm c) = cornerCoordinates D d at h
    rw [e.apply_symm_apply] at h
    have hv := congrArg (fun a : IntrinsicCorner Q => a.val) h.symm
    have hp : D.start d.val = p := congrArg Prod.snd hv
    have ho : d.val.1 = some i := congrArg Prod.fst hv
    refine ⟨⟨d.val,hp⟩,(mem_trueSectors D p _).mpr ⟨?_,?_⟩⟩
    · change d.val.1 ≠ none
      rw [ho]
      exact Option.some_ne_none _
    · change trueCorner (Q d.val.1) p
      exact hp ▸ d.property

/- The old VDAngleBalance consumer takes normalized angles. Use
the two actual readouts as these very functions and transfer the
joint raw sums, with one placement sign. -/
section VD
variable {X Y : Type*}
variable (E : EdgeSystem (fun i : A => Q (some i)) X)
variable (F : EdgeSystem (fun i : A => R (some i)) Y)
variable (hstart : ∀ i p, trueCorner (Q (some i)) p → ∃ x, E.owner x = i ∧ E.p x = p)
variable [Fintype (Edge E F f)] [Fintype (LeafActualVD.V E F)]
variable [Fintype (RealCorner (Q := Q))] [Fintype (RealCorner (Q := R))]
variable [∀ p : Plane, Fintype (Fiber D p)]
variable [∀ p : Plane, Fintype (Fiber D' p)]

include he he' hstart in
theorem demand_from_raw
    (hang : ∀ c : RealCorner (Q := Q),
      realAngle D' e' (intrinsicCongr f hf c) = realAngle D e c)
    (b : LeafActualVD.V E F → ℤ)
    (hT : ∀ z : LeafActualVD.V E F, z.val.1 = false →
      (∑ d ∈ trueSectors D z.val.2, shifted (sectorAngle D z.val.2 d)) = (b z : ℝ))
    (hS : ∀ z : LeafActualVD.V E F, z.val.1 = true →
      (∑ d ∈ trueSectors D' z.val.2, shifted (sectorAngle D' z.val.2 d)) = -(b z : ℝ)) :
    ∀ z, LeafComponentBalance.demand (src E F f hf) (dst E F f hf)
      (weight E F f hf (realAngle D e)) z = (b z : ℝ) := by
  apply demand_of_local E F f hf hstart (realAngle D e) (realAngle D' e') hang b
  · intro z hz
    exact (local_centered_sum D e he z.val.2).trans (hT z hz)
  · intro z hz
    exact (local_centered_sum D' e' he' z.val.2).trans (hS z hz)

include he hstart in
/-- Degree readout uses the SAME edge bijection as the demand.
This adds only the constant-one instance of the existing reindexing. -/
theorem degree_T (z : LeafActualVD.V E F) (hz : z.val.1 = false) :
    LeafTreeSupport.degree (src E F f hf) (dst E F f hf) z =
      (trueSectors D z.val.2).card := by
  classical
  rw [← local_degree D e he z.val.2]
  unfold LeafTreeSupport.degree
  rw [← (Tcorner E F f hf hstart).sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  have hs : src E F f hf a = z ↔
      (Tcorner E F f hf hstart a).val.2 = z.val.2 := by
    constructor
    · intro h
      exact congrArg (fun v : LeafActualVD.V E F => v.val.2) h
    · intro h
      apply Subtype.ext
      exact Prod.ext hz.symm h
  have hd : dst E F f hf a ≠ z := by
    intro h
    have hh := congrArg (fun v : LeafActualVD.V E F => v.val.1) h
    change true = z.val.1 at hh
    simp [hz] at hh
  simp [hs,hd]

include he' hstart in
theorem degree_S (z : LeafActualVD.V E F) (hz : z.val.1 = true) :
    LeafTreeSupport.degree (src E F f hf) (dst E F f hf) z =
      (trueSectors D' z.val.2).card := by
  classical
  rw [← local_degree D' e' he' z.val.2]
  unfold LeafTreeSupport.degree
  rw [← (Scorner E F f hf hstart).sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  have hd : dst E F f hf a = z ↔
      (Scorner E F f hf hstart a).val.2 = z.val.2 := by
    constructor
    · intro h
      exact congrArg (fun v : LeafActualVD.V E F => v.val.2) h
    · intro h
      apply Subtype.ext
      exact Prod.ext hz.symm h
  have hs : src E F f hf a ≠ z := by
    intro h
    have hh := congrArg (fun v : LeafActualVD.V E F => v.val.1) h
    change false = z.val.1 at hh
    simp [hz] at hh
  simp [hs,hd]

end VD
end
end PolygonDissection.LeafActualAngleBridge

#print axioms PolygonDissection.LeafActualAngleBridge.actual_corner_angle_congr
#print axioms PolygonDissection.LeafActualAngleBridge.demand_from_raw
#print axioms PolygonDissection.LeafActualAngleBridge.degree_T
#print axioms PolygonDissection.LeafActualAngleBridge.degree_S

#print axioms PolygonDissection.LeafActualAngleBridge.tagged_mem_iff_true

#print axioms PolygonDissection.LeafActualAngleBridge.trueSectors_nonempty_iff
end

section
-- Source: PolygonDissection/LeafRawPlacement.lean
-- import hoisted: import PolygonDissection.LeafActualAngleBridge
-- import hoisted: import PolygonDissection.CellKernelMarking

/-! The exact subdivision, true-edge system and angular readouts
share one raw witness of a placement. The constructor uses the
existing connected subdivision of a simple-polygon partition. -/
namespace PolygonDissection.LeafRawPlacement

open Set ProblemStatement CommonEdgeOwners CellOwnerWitness CellFaceOrder
open DirectedCells CellIncidence GeometricSubdivision LeafCornerOccurrences
open LeafActualCongruence LeafRealPieces LeafRealAngleFiber LeafVDCornerCoverage
noncomputable section

variable {A : Type*} [Fintype A]

structure Raw (Q : Option A → Set Plane) where
  n : Option A → ℕ
  v : ∀ i, Fin (n i) → Plane
  s : ∀ i, Fin (n i) → Finset ℝ
  data : Data n v s Q
  vertices : Finset Plane
  size : ∀ i, 3 ≤ n i
  distinct : ∀ i, Function.Injective (v i)
  boundary : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k
  intersections : ∀ i k l, k ≠ l →
    ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
      (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
      (x = v i l ∨ x = v i (ProblemStatement.next l))
  exactParams : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
    edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ vertices
  vertex_mem : ∀ i k, v i k ∈ vertices
  start_range : Set.range data.start = (vertices : Set Plane)
  rotation : ∀ a b, data.start a = data.start b → ∃ m : ℕ,
    ((data.rho : Occurrence n s → Occurrence n s)^[m]) a = b
  kernel_count : Fintype.card A = 3 →
    CellKernelCount.bCount data vertices + CellKernelCount.qCount data vertices = 4
  connected : ∀ a b, Relation.ReflTransGen
    (fun p q => ∃ d, data.start d = p ∧ data.finish d = q)
    (data.start a) (data.start b)

theorem exists_raw (X : Set Plane) (P : A → Set Plane)
    (hX : SimplePolygon X) (hP : ∀ i, SimplePolygon (P i))
    (hcover : (⋃ i, P i) = X)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    Nonempty (Raw (withExterior X P)) := by
  classical
  obtain ⟨n,v,s,D,_,vertices,_,hn,hv,hb,hs,hex,hmem,_,hrange,hrot,hreach,_,_,_,_,hcount⟩ :=
    CellKernelCount.dissection_euler_surplus X P hX hP hcover hdis
  exact ⟨⟨n,v,s,D,vertices,hn,hv,hb,hs,hex,hmem,hrange,hrot,hcount,hreach⟩⟩

namespace Raw
variable {Q : Option A → Set Plane} (w : Raw Q)

def edges : EdgeSystem Q (Corner w.data) :=
  rawEdges w.data w.vertices w.size w.distinct w.boundary w.intersections w.exactParams w.vertex_mem

def cornerEquivalence : Corner w.data ≃ IntrinsicCorner Q :=
  actualEquiv w.data w.vertices w.size w.distinct w.boundary w.intersections w.exactParams w.vertex_mem

theorem corner_coordinates (d : Corner w.data) :
    w.cornerEquivalence d = cornerCoordinates w.data d := rfl

theorem piece_start (i : A) (p : Plane) (hp : LeafRigidCorners.trueCorner (Q (some i)) p) :
    ∃ d, (piecesOnly w.edges).owner d = i ∧ (piecesOnly w.edges).p d = p :=
  restricted_starts w.edges Option.some (some_injective A)
    (raw_starts w.data w.vertices w.size w.distinct w.boundary w.intersections
      w.exactParams w.vertex_mem) i p hp

theorem fiber_nonempty (p : Plane) (hp : p ∈ w.vertices) :
    Nonempty (CellAngularFiber.Fiber w.data p) := by
  have he : p ∈ Set.range w.data.start := by rw [w.start_range]; exact hp
  obtain ⟨d,hd⟩ := he
  exact ⟨⟨d,hd⟩⟩

theorem keep_hits (corners : Finset Plane) (hcorner : ∃ p ∈ corners, p ∈ w.vertices) :
    ∀ i, ∃ d : FaceCell (w.s i), CellKernelMarking.keep w.data corners (w.data.start ⟨i,d⟩) :=
  CellKernelMarking.keep_hits w.data corners w.vertices w.size w.boundary w.exactParams
    w.vertex_mem w.start_range w.connected hcorner

open LeafAngleDemand CellAngularFiber CellAngleAccounting CellKernelCount
open scoped BigOperators

theorem triangle_budget {P : A → Set Plane} (a : ℝ) (ha : 0 < a)
    (w : Raw (withExterior (triangle a) P))
    (hX : SimplePolygon (triangle a)) (hP : ∀ i, SimplePolygon (P i))
    (hcover : (⋃ i, P i) = triangle a)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (p : Plane) (hp : p ∈ w.vertices) [Fintype (Fiber w.data p)]
    (mark : Bool) (hmark : mark = true ↔ ∃ i : Fin 3, p = TargetCornerOwnership.corner a i) :
    (∑ d ∈ trueSectors w.data p, shifted (sectorAngle w.data p d)) =
      ((12 - 6 * (degree w.data p : ℤ) - (if mark then 4 else 0) : ℤ) : ℝ) := by
  letI : Nonempty (Fiber w.data p) := w.fiber_nonempty p hp
  obtain ⟨hc,hreg,_,hpair⟩ := withExterior_data (triangle a) P hX hP hcover hdis
  have hext := exterior_data (triangle a) hX.1.isClosed
    (SimplePolygonLocal.simple_polygon_regular_closed _ hX)
  have hdisX : Disjoint (triangle a) (interior (withExterior (triangle a) P none)) := by
    change Disjoint _ (interior ((interior (triangle a))ᶜ))
    rw [hext.1]
    exact disjoint_compl_right
  exact triangle_demand w.data w.vertices w.size w.distinct w.boundary w.intersections
    w.exactParams w.vertex_mem hc hreg hpair p hp a ha mark hmark hext.2.2 hdisX

theorem square_budget {P : A → Set Plane} (w : Raw (withExterior (square 1) P))
    (hX : SimplePolygon (square 1)) (hP : ∀ i, SimplePolygon (P i))
    (hcover : (⋃ i, P i) = square 1)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (p : Plane) (hp : p ∈ w.vertices) [Fintype (Fiber w.data p)]
    (mark : Bool) (hmark : mark = true ↔ TargetSideSupport.SquareCorner p) :
    (∑ d ∈ trueSectors w.data p, shifted (sectorAngle w.data p d)) =
      ((12 - 6 * (degree w.data p : ℤ) - (if mark then 3 else 0) : ℤ) : ℝ) := by
  letI : Nonempty (Fiber w.data p) := w.fiber_nonempty p hp
  obtain ⟨hc,hreg,_,hpair⟩ := withExterior_data (square 1) P hX hP hcover hdis
  have hext := exterior_data (square 1) hX.1.isClosed
    (SimplePolygonLocal.simple_polygon_regular_closed _ hX)
  have hdisX : Disjoint (square 1) (interior (withExterior (square 1) P none)) := by
    change Disjoint _ (interior ((interior (square 1))ᶜ))
    rw [hext.1]
    exact disjoint_compl_right
  have hsq : square 1 = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    ext x
    simp only [square, mem_setOf_eq, mem_prod, mem_Icc]
    tauto
  have hconv : Convex ℝ (square 1) := by
    rw [hsq]
    exact (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)
  exact square_demand w.data w.vertices w.size w.distinct w.boundary w.intersections
    w.exactParams w.vertex_mem hc hreg hpair p hp mark hmark hext.2.2 hdisX
    hX.1.isClosed hconv

/-- The true-angle functions are congruent for the same rigid maps
that act on the piece edge systems. The exterior has no matching. -/
theorem angles_congruent {Q R : Option A → Set Plane} (t : Raw Q) (s : Raw R)
    (hQt : ∀ i, IsClosed (Q i)) (hQr : ∀ i, closure (interior (Q i)) = Q i)
    (hSt : ∀ i, IsClosed (R i)) (hSr : ∀ i, closure (interior (R i)) = R i)
    (f : A → RigidMotion) (hf : ∀ i, (f i).toEquiv '' Q (some i) = R (some i))
    (c : RealCorner (Q := Q)) :
    realAngle s.data s.cornerEquivalence (LeafVDAngleBalance.intrinsicCongr f hf c) =
      realAngle t.data t.cornerEquivalence c :=
  LeafActualAngleBridge.actual_corner_angle_congr t.data s.data
    t.cornerEquivalence s.cornerEquivalence t.corner_coordinates s.corner_coordinates f hf
    t.vertices s.vertices t.boundary t.exactParams s.boundary s.exactParams s.vertex_mem
    (CellAngleArc.directed_left_all t.data t.vertices t.size t.distinct t.boundary
      t.intersections t.exactParams hQt hQr)
    (LeafAngleSupply.outward_right_germ t.data t.vertices t.size t.distinct t.boundary
      t.intersections t.exactParams hQt hQr)
    (CellAngleArc.directed_left_all s.data s.vertices s.size s.distinct s.boundary
      s.intersections s.exactParams hSt hSr)
    (LeafAngleSupply.outward_right_germ s.data s.vertices s.size s.distinct s.boundary
      s.intersections s.exactParams hSt hSr) c

end Raw
end
end PolygonDissection.LeafRawPlacement

#print axioms PolygonDissection.LeafRawPlacement.exists_raw
#print axioms PolygonDissection.LeafRawPlacement.Raw.piece_start

#print axioms PolygonDissection.LeafRawPlacement.Raw.triangle_budget
#print axioms PolygonDissection.LeafRawPlacement.Raw.square_budget

#print axioms PolygonDissection.LeafRawPlacement.Raw.angles_congruent
end

section
-- Source: PolygonDissection/LeafProjectedArea.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.CellProjectedAreaReadout
-- import hoisted: import PolygonDissection.LeafRawPlacement
-- import hoisted: import PolygonDissection.LeafTrueRunSegments

/-! A first-stop run has one direction before and after projection
when its first raw dart has a direction over the smaller field.
The two real scale factors are projected separately. -/
namespace PolygonDissection.LeafProjectedArea

open ProblemStatement OrientedArea CellOwnerWitness LeafRawPlacement LeafRigidCorners
open GeometricSubdivision CellFaceOrder CellKernelIntervals DirectedCells
open CellProjectedAreaReadout
open scoped BigOperators Classical
noncomputable section

variable (K : Subfield ℝ) (ℓ : ℝ →ₗ[K] K)

def project (p : Plane) : Point K := (ℓ p.1, ℓ p.2)

theorem project_delta (p q : Plane) (v : Point K) (t : ℝ)
    (hx : q.1 - p.1 = (v.1 : ℝ) * t) (hy : q.2 - p.2 = (v.2 : ℝ) * t) :
    delta (project K ℓ q) (project K ℓ p) = (v.1 * ℓ t, v.2 * ℓ t) := by
  have h (x : K) : ℓ ((x : ℝ) * t) = x * ℓ t := by
    change ℓ (x • t) = x • ℓ t
    exact map_smul ℓ x t
  apply Prod.ext
  · change ℓ q.1 - ℓ p.1 = v.1 * ℓ t
    rw [← map_sub, hx, h]
  · change ℓ q.2 - ℓ p.2 = v.2 * ℓ t
    rw [← map_sub, hy, h]

variable {A : Type*} [Fintype A] {Q : Option A → Set Plane} (w : Raw Q)

local notation "R" => (fun i p => trueCorner (Q i) p)

/-- A closed raw face cannot be one straight run. This gives a
true-corner stop for every owner, including the exterior. -/
theorem true_owner_hits (i : Option A) :
    ∃ d : FaceCell (w.s i), trueCorner (Q i) (w.data.start ⟨i,d⟩) := by
  classical
  by_contra hn
  let j : Fin (w.n i) := ⟨0,by have h := w.size i; omega⟩
  have h0 : 0 ∈ w.s i j := (w.exactParams i j 0).mpr
    ⟨by norm_num,by norm_num,by simpa [edgePoint] using w.vertex_mem i j⟩
  have h1 : 1 ∈ w.s i j := (w.exactParams i j 1).mpr
    ⟨by norm_num,by norm_num,by simpa [edgePoint] using w.vertex_mem i (ProblemStatement.next j)⟩
  obtain ⟨u,hu,v,hv,_,_,hUV,hgap⟩ :=
    GeometricSubdivision.exists_consecutive_cell (w.s i j) h0 h1 0 (by norm_num) (by norm_num)
  let a : FaceCell (w.s i) := ⟨j,⟨(⟨u,hu⟩,⟨v,hv⟩),hUV,hgap⟩⟩
  let last := (w.data.face i).symm a
  obtain ⟨m,hm⟩ := w.data.reaches i a last
  have hrun (d : FaceCell (w.s i)) (k : ℕ) :
      Run w.data (trueCorner (Q i)) ⟨i,d⟩
        ⟨i,((w.data.face i : FaceCell (w.s i) → FaceCell (w.s i))^[k]) d⟩ k := by
    induction k generalizing d with
    | zero => exact Run.single _
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      apply Run.step _ (ih (w.data.face i d))
      rw [← w.data.phi_endpoint ⟨i,d⟩]
      exact fun hh => hn ⟨w.data.face i d,hh⟩
  have he : w.data.start ⟨i,a⟩ = w.data.finish ⟨i,last⟩ := by
    rw [← w.data.phi_endpoint ⟨i,last⟩]
    change w.data.start ⟨i,a⟩ = w.data.start ⟨i,w.data.face i ((w.data.face i).symm a)⟩
    rw [Equiv.apply_symm_apply]
  have hf : Run w.data (trueCorner (Q i)) ⟨i,a⟩ ⟨i,last⟩ m := hm ▸ hrun a m
  exact LeafTrueRunSegments.trueRun_nonreturn w.data w.vertices w.size w.distinct w.boundary
    w.intersections w.exactParams w.vertex_mem (a := ⟨i,a⟩) (l := ⟨i,last⟩) hf he

theorem true_stop_sum_zero_of_skips
    [Fintype (Occurrence w.n w.s)]
    (hdir : ∀ a : Occurrence w.n w.s, ¬ R (w.data.phi a).1 (w.data.start (w.data.phi a)) → ∃ v : Point K, ∃ t : ℝ,
      (w.data.finish a).1 - (w.data.start a).1 = (v.1 : ℝ) * t ∧
      (w.data.finish a).2 - (w.data.start a).2 = (v.2 : ℝ) * t) :
    (∑ a : Occurrence w.n w.s, if trueCorner (Q a.1) (w.data.start a) then
      wedge (project K ℓ (w.data.start a)) (project K ℓ (firstFinish w.data R (true_owner_hits w) a)) else 0) = 0 := by
  apply first_stop_sum_zero w.data R (true_owner_hits w) (project K ℓ)
  intro a hskip
  obtain ⟨v,t,hx,hy⟩ := hdir a hskip
  obtain ⟨k,hr,_⟩ := first_spec w.data R (true_owner_hits w) a
  obtain ⟨c,_,hcx,hcy,_,_⟩ := LeafTrueRunSegments.trueRun_chord
    w.data w.vertices w.size w.distinct w.boundary w.intersections w.exactParams w.vertex_mem
    a.1 hr rfl
  have hLong := project_delta K ℓ (w.data.start a) (firstFinish w.data R (true_owner_hits w) a) v (c*t)
    (by change (w.data.finish (firstLast w.data R (true_owner_hits w) a)).1 - (w.data.start a).1 = _
        rw [hcx,hx]; ring)
    (by change (w.data.finish (firstLast w.data R (true_owner_hits w) a)).2 - (w.data.start a).2 = _
        rw [hcy,hy]; ring)
  rw [w.data.phi_endpoint, hLong, project_delta K ℓ _ _ v t hx hy]
  unfold wedge
  try dsimp only
  ring

theorem true_stop_sum_zero
    [Fintype (Occurrence w.n w.s)]
    (hdir : ∀ a : Occurrence w.n w.s, ∃ v : Point K, ∃ t : ℝ,
      (w.data.finish a).1 - (w.data.start a).1 = (v.1 : ℝ) * t ∧
      (w.data.finish a).2 - (w.data.start a).2 = (v.2 : ℝ) * t) :
    (∑ a : Occurrence w.n w.s, if trueCorner (Q a.1) (w.data.start a) then
      wedge (project K ℓ (w.data.start a)) (project K ℓ (firstFinish w.data R (true_owner_hits w) a)) else 0) = 0 :=
  true_stop_sum_zero_of_skips K ℓ w (fun a _ => hdir a)

/-- No choice of clockwise orientation is needed for nonzero
triangle area. Every fixed-point-free order of its three stops
has the same nonzero magnitude up to sign. -/
theorem three_stop_sum_ne_zero {F : Type*} [Field F]
    (perm : Equiv.Perm (Fin 3)) (hfix : ∀ i, perm i ≠ i)
    (p : Fin 3 → Point F) (hzero : p 0 = (0,0))
    (hdet : wedge (p 1) (p 2) ≠ 0) :
    (∑ i, wedge (p i) (p (perm i))) ≠ 0 := by
  have h01 : perm 0 ≠ perm 1 := perm.injective.ne (by decide)
  have h02 : perm 0 ≠ perm 2 := perm.injective.ne (by decide)
  have h12 : perm 1 ≠ perm 2 := perm.injective.ne (by decide)
  have h0 := hfix 0
  have h1 := hfix 1
  have h2 := hfix 2
  have hb0 := (perm 0).isLt
  have hb1 := (perm 1).isLt
  have hb2 := (perm 2).isLt
  have horder : (perm 0 = 1 ∧ perm 1 = 2 ∧ perm 2 = 0) ∨
      (perm 0 = 2 ∧ perm 2 = 1 ∧ perm 1 = 0) := by
    simp only [Fin.ext_iff] at h01 h02 h12 h0 h1 h2 ⊢
    norm_num at h0 h1 h2 ⊢
    omega
  have hl (q : Point F) : wedge (p 0) q = 0 := by rw [hzero]; simp [wedge]
  have hr (q : Point F) : wedge q (p 0) = 0 := by rw [hzero]; simp [wedge]
  rcases horder with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
  · simpa only [Fin.sum_univ_three, ha,hb,hc,hl,hr,zero_add,add_zero] using hdet
  · rw [Fin.sum_univ_three,ha,hb,hc,hl,hr,zero_add,zero_add,wedge_swap]
    exact neg_ne_zero.mpr hdet

end
end PolygonDissection.LeafProjectedArea

#print axioms PolygonDissection.LeafProjectedArea.true_owner_hits
#print axioms PolygonDissection.LeafProjectedArea.true_stop_sum_zero
#print axioms PolygonDissection.LeafProjectedArea.three_stop_sum_ne_zero
end

section
-- Source: PolygonDissection/LeafRawPair.lean
-- import hoisted: import PolygonDissection.LeafRawPlacement
-- import hoisted: import PolygonDissection.TargetSimpleSquare
-- import hoisted: import PolygonDissection.TargetSimpleTriangle
-- import hoisted: import PolygonDissection.ProblemNormalizationTransport

namespace PolygonDissection.LeafRawPair

open Set ProblemStatement TargetCornerOwnership LeafRawPlacement CommonEdgeOwners
noncomputable section

/-- A real normalized dissection supplies both raw arrangements on
the same three pieces and their actual rigid motions. -/
theorem exists_of_normalized
    (h : AtMostThree SimplePolygon (triangle unitAreaSide) (square 1)) :
    ∃ P : Fin 3 → Set Plane, ∃ f : Fin 3 → RigidMotion,
      ∃ t : Raw (withExterior (triangle unitAreaSide) P),
      ∃ s : Raw (withExterior (square 1) (fun i => (f i).toEquiv '' P i)),
      (∀ i, SimplePolygon (P i)) ∧
      (⋃ i, P i) = triangle unitAreaSide ∧
      (⋃ i, (f i).toEquiv '' P i) = square 1 ∧
      Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))) ∧
      Pairwise (fun i j => Disjoint
        (interior ((f i).toEquiv '' P i)) (interior ((f j).toEquiv '' P j))) ∧
      (∀ c : LeafRealAngleFiber.RealCorner
          (Q := withExterior (triangle unitAreaSide) P),
        LeafRealAngleFiber.realAngle s.data s.cornerEquivalence
          (LeafVDAngleBalance.intrinsicCongr f (fun _ => rfl) c) =
        LeafRealAngleFiber.realAngle t.data t.cornerEquivalence c) := by
  obtain ⟨n, hn, P, f, hp, ht, hs, hdt, hds⟩ := h
  have hn' := (corner_owners hn P f ht hs).1
  subst n
  let Q (i : Fin 3) := (f i).toEquiv '' P i
  have hq (i : Fin 3) : SimplePolygon (Q i) := by
    apply ProblemNormalization.simplePolygon_image (f i).toEquiv 1 one_ne_zero _ (hp i)
    intro a b
    rw [one_mul]
    exact (f i).preserves a b
  have hside : 0 < unitAreaSide := by
    unfold unitAreaSide
    exact div_pos (by norm_num) (Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num)))
  have htriangle := TargetSimpleTriangle.simple_triangle unitAreaSide hside
  obtain ⟨t⟩ := exists_raw (triangle unitAreaSide) P htriangle hp ht hdt
  have hsquare := TargetSimpleSquare.simple_unit_square
  obtain ⟨s⟩ := exists_raw (square 1) Q hsquare hq hs hds
  obtain ⟨hCt,hRt,_,_⟩ := withExterior_data (triangle unitAreaSide) P htriangle hp ht hdt
  obtain ⟨hCs,hRs,_,_⟩ := withExterior_data (square 1) Q hsquare hq hs hds
  exact ⟨P,f,t,s,hp,ht,hs,hdt,hds,t.angles_congruent s hCt hRt hCs hRs f (fun _ => rfl)⟩

end
end PolygonDissection.LeafRawPair

#print axioms PolygonDissection.LeafRawPair.exists_of_normalized
end

section
-- Source: PolygonDissection/LeafRawVertexProfile.lean
-- import hoisted: import PolygonDissection.LeafRawPlacement

/-! Local profile data read from the actual raw witnesses. -/
namespace PolygonDissection.LeafRawPlacement.Raw

open Set ProblemStatement GeometricSubdivision CellOwnerWitness CellFaceOrder
open DirectedCells CellKernelCount CellAngularFiber CellAngleAccounting LeafAngleDemand
open LeafActualAngleBridge LeafRealPieces LeafRigidCorners
open scoped BigOperators
noncomputable section

variable {A : Type*} [Fintype A] {Q : Option A → Set Plane} (w : Raw Q)

abbrev budget (corners : Finset Plane) (c : ℤ) (p : Plane) : ℤ :=
  12 - 6 * (degree w.data p : ℤ) - (if p ∈ corners then c else 0)

theorem start_frontier (d : Occurrence w.n w.s) :
    w.data.start d ∈ frontier (Q d.1) := by
  apply (LeafAngleSupply.raw_boundary_rays w.data w.vertices w.boundary w.exactParams d).1
  rw [SimplePolygonLocal.edgeSet_eq_segment]
  exact left_mem_segment ℝ _ _

theorem sector_present (p : Plane) [Fintype (Fiber w.data p)] :
    (trueSectors w.data p).Nonempty ↔ ∃ i : A, trueCorner (Q (some i)) p :=
  trueSectors_nonempty_iff w.data w.cornerEquivalence w.corner_coordinates p

/-- Every old vertex labels a real true-corner position. An actual
VD position omitted from the old graph has zero balance and degree two. -/
theorem old_profile (corners : Finset Plane) (c : ℤ) (hc : 0 < c)
    (p : Plane) [Fintype (Fiber w.data p)] (hp : p ∈ w.vertices)
    (h : (∑ d ∈ trueSectors w.data p, shifted (sectorAngle w.data p d)) =
      (w.budget corners c p : ℝ)) :
    (CellKernelMarking.keep w.data corners p → ∃ i : A, trueCorner (Q (some i)) p) ∧
    ((∃ i : A, trueCorner (Q (some i)) p) → ¬ CellKernelMarking.keep w.data corners p →
      w.budget corners c p = 0 ∧ (trueSectors w.data p).card = 2) := by
  classical
  obtain ⟨d⟩ := w.fiber_nonempty p hp
  have hk := keep_iff_nonzero w.data corners p d c hc h
  constructor
  · intro ho
    apply (w.sector_present p).mp
    by_contra hn
    exact hk.mp ho (by rw [Finset.not_nonempty_iff_eq_empty.mp hn]; simp)
  · intro ht ho
    have hz : (∑ d ∈ trueSectors w.data p, shifted (sectorAngle w.data p d)) = 0 :=
      not_ne_iff.mp (fun hne => ho (hk.mpr hne))
    have hdegree : degree w.data p = 2 := by
      rw [← d.property]
      exact CellKernelMarking.keep_degree_two w.data corners d.val (by rwa [d.property])
    have hcount := ordinary_true_degree w.data w.vertices w.size w.distinct w.boundary
      w.intersections w.exactParams w.vertex_mem p hdegree hz
    have hpos := Finset.card_pos.mpr ((w.sector_present p).mpr ht)
    exact ⟨by exact_mod_cast h.symm.trans hz, by omega⟩

/-- If only one piece contains an exterior marked point, its raw
degree is two and its real true-sector count is one. -/
theorem unique_owner_profile (corners : Finset Plane) (c : ℤ) (hc : 0 < c)
    (p : Plane) [Fintype (Fiber w.data p)] (hp : p ∈ w.vertices) (hm : p ∈ corners)
    (i : A) (hclosed : ∀ j : A, IsClosed (Q (some j)))
    (howner : ∀ j : A, p ∈ Q (some j) → j = i)
    (h : (∑ d ∈ trueSectors w.data p, shifted (sectorAngle w.data p d)) =
      (w.budget corners c p : ℝ)) :
    degree w.data p = 2 ∧ (trueSectors w.data p).card = 1 := by
  classical
  have owner (d : Fiber w.data p) : d.val.1 ∈ ({none, some i} : Finset (Option A)) := by
    cases he : d.val.1 with
    | none => simp [he]
    | some j =>
      have hf : p ∈ frontier (Q (some j)) := by
        simpa only [he, d.property] using w.start_frontier d.val
      have hj := howner j ((hclosed j).frontier_subset hf)
      simp [he, hj]
  have inj : Function.Injective (fun d : Fiber w.data p => d.val.1) := by
    intro a b hab
    exact Subtype.ext (same_start_owner w.data a.val b.val (a.property.trans b.property.symm) hab)
  have hi := Fintype.card_le_of_injective (fun d : Fiber w.data p =>
    (⟨d.val.1, owner d⟩ : ↥({none, some i} : Finset (Option A))))
    (fun _ _ he => inj (congrArg Subtype.val he))
  have hcard : Fintype.card (Fiber w.data p) ≤ 2 := by
    rw [Fintype.card_coe] at hi
    simpa using hi
  obtain ⟨d⟩ := w.fiber_nonempty p hp
  have hlo := degree_ge_two w.data p d.val d.property
  have hdegree : degree w.data p = 2 := by
    rw [degree_eq_card, Nat.card_eq_fintype_card] at hlo ⊢
    change 2 ≤ Fintype.card (Fiber w.data p) at hlo
    change Fintype.card (Fiber w.data p) = 2
    omega
  have ht := (w.old_profile corners c hc p hp h).1 (Or.inl hm)
  apply And.intro hdegree
  apply le_antisymm
  · apply Finset.card_le_one.mpr
    intro a ha b hb
    have hne (d : Fiber w.data p) (hd : d ∈ trueSectors w.data p) :
        d.val.1 = some i := by
      have ht := ((mem_trueSectors w.data p d).mp hd).1
      simpa [ht] using owner d
    exact inj ((hne a ha).trans (hne b hb).symm)
  · exact Finset.card_pos.mpr ((w.sector_present p).mpr ht)

end
end PolygonDissection.LeafRawPlacement.Raw

#print axioms PolygonDissection.LeafRawPlacement.Raw.old_profile
#print axioms PolygonDissection.LeafRawPlacement.Raw.unique_owner_profile
end

section
-- Source: PolygonDissection/LeafTrueEdgeSide.lean
-- import hoisted: import PolygonDissection.LeafRawPlacement
-- import hoisted: import PolygonDissection.LeafRigidOrientation

/-! Read the determinant sign on the same genuine edge even when the
two raw subdivisions of that edge have different first and last cells. -/
namespace PolygonDissection.LeafTrueEdgeSide

open Set ProblemStatement ProblemNormalization LeafRawPlacement LeafRigidOrientation
open LeafCornerOccurrences LeafTrueRuns CellOrientation GeometricSubdivision
open LeafActualCongruence
noncomputable section

def Germ (P : Set Plane) (a b : Plane) (left : Bool) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
    SideAt P a b (edgePoint a b t) left

private theorem germ_of_chord {P : Set Plane} {a b c : Plane} {l : Bool}
    {k : ℝ} (hk : 0 < k)
    (hx : c.1-a.1 = k*(b.1-a.1)) (hy : c.2-a.2 = k*(b.2-a.2))
    (h : ∀ t : ℝ, 0 < t → t < 1 → SideAt P a b (edgePoint a b t) l) :
    Germ P a c l := by
  refine ⟨k⁻¹,inv_pos.mpr hk,fun t ht hu => ?_⟩
  have htk : t*k < 1 := (lt_div_iff₀ hk).mp (by simpa only [one_div] using hu)
  have he : edgePoint a c t = edgePoint a b (t*k) := by
    apply Prod.ext <;> dsimp [edgePoint] <;> first | rw [hx]; ring | rw [hy]; ring
  rw [he]
  exact sideAt_scale P a b c _ k hk hx hy l (h _ (mul_pos ht hk) htk)

private theorem image_side {P U : Set Plane} (f : RigidMotion)
    (hf : f.toEquiv '' P = U) {a b : Plane} (hn : a ≠ b) {l : Bool}
    (hs : Germ P a b true) (ht : Germ U (f.toEquiv a) (f.toEquiv b) l) :
    decide (orientation f = 1) = l := by
  obtain ⟨r,hr,gs⟩ := hs
  obtain ⟨s,hs,gt⟩ := ht
  let t := min r s / 2
  have ht0 := half_pos (lt_min hr hs)
  have hl : t < r := lt_of_lt_of_le (half_lt_self (lt_min hr hs)) (min_le_left _ _)
  have hm : t < s := lt_of_lt_of_le (half_lt_self (lt_min hr hs)) (min_le_right _ _)
  have hh := sideAt_image f P a b (edgePoint a b t) (gs t ht0 hl)
  rw [hf,← LeafRawBridge.mix_eq_edgePoint,rigid_preserves_mix,LeafRawBridge.mix_eq_edgePoint] at hh
  exact sideAt_unique _ _ _ t (fun h => hn (f.toEquiv.injective h)) _ _ hh (gt t ht0 hm)

variable {A : Type*} [Fintype A] {Q : Option A → Set Plane} (w : Raw Q)
variable (closed : ∀ i, IsClosed (Q i)) (regular : ∀ i, closure (interior (Q i)) = Q i)

include closed regular in
theorem endpoint_germs (x : Corner w.data) :
    Germ (Q x.val.1) (w.edges.p x) (w.edges.q x) true ∧
    Germ (Q x.val.1) (w.edges.q x) (w.edges.p x) false := by
  let a := x.val
  let l := trueLast w.data x
  have run := (trueRun_spec w.data x).1
  obtain ⟨k,hk,hx,hy,_,_⟩ := LeafTrueRunSegments.trueRun_chord w.data w.vertices
    w.size w.distinct w.boundary w.intersections w.exactParams w.vertex_mem _ run rfl
  obtain ⟨m,hm,mx,my⟩ := LeafTrueEdgeCoverage.run_last_ratio w.data w.vertices
    w.size w.distinct w.boundary w.intersections w.exactParams w.vertex_mem _ run rfl
  change Germ (Q a.1) (w.data.start a) (w.data.start (nextTrue w.data x).val) true ∧
    Germ (Q a.1) (w.data.start (nextTrue w.data x).val) (w.data.start a) false
  rw [nextTrue_point]
  constructor
  · apply germ_of_chord (b := w.data.finish a) hk hx hy
    exact CellAngleArc.directed_left_all w.data w.vertices w.size w.distinct w.boundary
      w.intersections w.exactParams closed regular a
  · apply germ_of_chord (b := w.data.start l) hm
    · change (w.data.start a).1 - (w.data.finish l).1 = m * ((w.data.start l).1 - (w.data.finish l).1)
      linarith only [mx]
    · change (w.data.start a).2 - (w.data.finish l).2 = m * ((w.data.start l).2 - (w.data.finish l).2)
      linarith only [my]
    intro t ht ht1
    have h := CellAngleArc.directed_left_all w.data w.vertices w.size w.distinct w.boundary
      w.intersections w.exactParams closed regular l (1-t) (by linarith) (by linarith)
    have hr := sideAt_reverse _ _ _ _ true h
    have he : edgePoint (w.data.start l) (w.data.finish l) (1-t) =
        edgePoint (w.data.finish l) (w.data.start l) t := by
      apply Prod.ext <;> dsimp [edgePoint] <;> ring
    rw [he] at hr
    have ho : a.1 = l.1 := CellKernelIntervals.run_owner w.data _ run
    rw [ho]
    exact hr

variable {U : Option A → Set Plane} (s : Raw U)

include closed regular in
theorem oriented_ends (x : Corner w.data) (y : Corner s.data) (f : RigidMotion)
    (closed' : ∀ i, IsClosed (U i)) (regular' : ∀ i, closure (interior (U i)) = U i)
    (hf : f.toEquiv '' Q x.val.1 = U y.val.1)
    (he : sameEnds (f.toEquiv (w.edges.p x)) (f.toEquiv (w.edges.q x))
      (s.edges.p y) (s.edges.q y)) :
    (s.edges.p y,s.edges.q y) = if orientation f = 1 then
      (f.toEquiv (w.edges.p x),f.toEquiv (w.edges.q x)) else
      (f.toEquiv (w.edges.q x),f.toEquiv (w.edges.p x)) := by
  classical
  have hx := (endpoint_germs w closed regular x).1
  have hy := endpoint_germs s closed' regular' y
  have hn := (w.edges.edge x).1
  rcases he with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · have h := image_side f hf hn hx (hp ▸ hq ▸ hy.1)
    rw [if_pos (of_decide_eq_true h),hp,hq]
  · have h := image_side f hf hn hx (hp ▸ hq ▸ hy.2)
    rw [if_neg (of_decide_eq_false h),hp,hq]

end
end PolygonDissection.LeafTrueEdgeSide

#print axioms PolygonDissection.LeafTrueEdgeSide.oriented_ends
end

section
-- Source: PolygonDissection/Research/EndpointGeometry/Fan.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.LeafRawPlacement
-- import hoisted: import PolygonDissection.CellAngleAccounting

/-! # Neighbouring true sectors in the actual rotation at a vertex
In the full arrangement the exterior is a face. Crossing an interface rotates
one step. A flat receiving sector continues along its opposite ray once more. -/
namespace PolygonDissection.Research.EndpointGeometry
open Set ProblemStatement CommonEdgeOwners LeafRawPlacement LeafRigidCorners
open CellOwnerWitness DirectedCells CellAngularFiber LeafCornerOccurrences
noncomputable section
variable {A : Type*} [Fintype A] {Q : Option A → Set Plane} (w : Raw Q)
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s

abbrev RayUnique := ∀ p, Function.Injective (angleKey D p)

theorem rayUnique_of_raw (hc : ∀ i, IsClosed (Q i)) (hr : ∀ i, closure (interior (Q i)) = Q i)
    (hd : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j)))) : RayUnique w :=
  fun p => arg_injective_at_vertex D
    (CellAngleArc.directed_left_all D w.vertices w.size w.distinct w.boundary w.intersections
      w.exactParams hc hr) hd p

abbrev IsCorner (d : O) := trueCorner (Q d.1) (w.data.start d)

theorem same_ray (h : RayUnique w) {d e : O} (hs : w.data.start d = w.data.start e)
    (ha : (ray D d).arg = (ray D e).arg) : d = e :=
  congrArg Subtype.val (h (w.data.start e) (a₁ := ⟨d,hs⟩) (a₂ := ⟨e,rfl⟩) ha)

theorem flat_ray (d : O) :
    ¬ IsCorner w d ↔ ∃ k : ℝ, 0 < k ∧ ray D (w.data.rho.symm d) = (k : ℂ) * (-ray D d) :=
  (LeafAngleSupply.flat_iff D w.vertices w.size w.distinct w.boundary w.intersections
    w.exactParams w.vertex_mem d).trans
    (CellAngleAccounting.turn_pi_iff_opposite _ _ (ray_ne D _) (ray_ne D _))

/-- If the next sector is flat, the second neighbour is a different true
sector. The statement uses ray uniqueness, without a bound on the number of owners. -/
theorem across_flat (h : RayUnique w) (a : Corner D) (hf : ¬IsCorner w (w.data.rho a.val)) :
    IsCorner w (w.data.rho (w.data.rho a.val)) ∧ w.data.rho (w.data.rho a.val) ≠ a.val := by
  let x := a.val
  let y := w.data.rho x
  let z := w.data.rho y
  obtain ⟨k,hk,hy⟩ := (flat_ray w y).mp hf
  change ray D (w.data.rho.symm (w.data.rho x)) = _ at hy
  rw [Equiv.symm_apply_apply] at hy
  have diff : z ≠ x := by
    intro eq
    apply (flat_ray w x).mpr _ a.property
    have prev : w.data.rho.symm x = y := (w.data.rho.symm_apply_eq.mpr eq.symm)
    refine ⟨k⁻¹,inv_pos.mpr hk,?_⟩
    rw [prev,hy,Complex.ofReal_inv]
    have nz : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp <;> try ring
  refine ⟨?_,diff⟩
  by_contra hz
  obtain ⟨l,hl,he⟩ := (flat_ray w z).mp hz
  change ray D (w.data.rho.symm (w.data.rho y)) = _ at he
  rw [Equiv.symm_apply_apply] at he
  apply diff
  apply same_ray w h ((w.data.rho_start y).trans (w.data.rho_start x))
  have eq : ray D x = ((k*l : ℝ) : ℂ) * ray D z := by
    rw [hy,he,Complex.ofReal_mul]; ring
  rw [eq,Complex.arg_real_mul _ (mul_pos hk hl)]

/-- Clockwise neighbour after omitting straight sectors. -/
def nextSector (h : RayUnique w) (a : Corner D) : Corner D := by
  classical
  exact if t : IsCorner w (w.data.rho a.val) then ⟨_,t⟩
    else ⟨_,(across_flat w h a t).1⟩

theorem next_start (h : RayUnique w) (a : Corner D) :
    w.data.start (nextSector w h a).val = w.data.start a.val := by
  classical
  unfold nextSector
  split <;> simp only [w.data.rho_start]

theorem next_ne (h : RayUnique w) (a : Corner D) : nextSector w h a ≠ a := by
  classical
  unfold nextSector
  split
  · exact fun he => w.data.rho_ne _ (congrArg Subtype.val he)
  · exact fun he => (across_flat w h a ‹_›).2 (congrArg Subtype.val he)

theorem next_injective (h : RayUnique w) : Function.Injective (nextSector w h) := by
  classical
  intro a b he
  have eq := congrArg Subtype.val he
  unfold nextSector at eq
  split at eq <;> split at eq
  · exact Subtype.ext (w.data.rho.injective eq)
  · exact False.elim (‹¬ IsCorner w (w.data.rho b.val)› (w.data.rho.injective eq ▸ a.property))
  · exact False.elim (‹¬ IsCorner w (w.data.rho a.val)› ((w.data.rho.injective eq).symm ▸ b.property))
  · exact Subtype.ext (w.data.rho.injective (w.data.rho.injective eq))

def sectorPerm (h : RayUnique w) : Equiv.Perm (Corner D) :=
  Equiv.ofBijective _ ⟨next_injective w h, Finite.surjective_of_injective (next_injective w h)⟩

theorem next_owner_ne (h : RayUnique w) (a : Corner D) :
    ((sectorPerm w h a).val).1 ≠ a.val.1 := fun e =>
  next_ne w h a (Subtype.ext (LeafRawBridge.raw_owner_start_injective D _ _ e (next_start w h a)))

end
end PolygonDissection.Research.EndpointGeometry
end

section
-- Source: PolygonDissection/LeafRawKernelProfile.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.LeafRawVertexProfile

/-! The same-witness Euler budget fixes the old points for the local
one-interior-branch argument once three exterior ports are located. -/
namespace PolygonDissection.LeafRawPlacement.Raw

open Set ProblemStatement GeometricSubdivision CellOwnerWitness CellFaceOrder
open DirectedCells CellKernelCount CellKernelMarking
open scoped BigOperators
noncomputable section

variable {A : Type*} [Fintype A] {Q : Option A → Set Plane} (w : Raw Q)

def exteriorBranches : Finset ↥w.vertices := by
  classical
  exact Finset.univ.filter fun p => onExterior w.data p.val ∧ 0 < ports w.data p.val

def interiorBranches : Finset ↥w.vertices := by
  classical
  exact Finset.univ.filter fun p => ¬ onExterior w.data p.val ∧ degree w.data p.val = 3

theorem mem_exteriorBranches (p : ↥w.vertices) :
    p ∈ w.exteriorBranches ↔ onExterior w.data p.val ∧ 0 < ports w.data p.val := by
  classical
  simp [exteriorBranches]

theorem mem_interiorBranches (p : ↥w.vertices) :
    p ∈ w.interiorBranches ↔ ¬ onExterior w.data p.val ∧ degree w.data p.val = 3 := by
  classical
  simp [interiorBranches]

theorem interiorBranches_card : w.interiorBranches.card = qCount w.data w.vertices := by
  classical
  unfold interiorBranches qCount
  rw [Finset.card_filter]

theorem sum_exteriorBranches :
    ∑ p ∈ w.exteriorBranches, ports w.data p.val = bCount w.data w.vertices := by
  classical
  rw [exteriorBranches, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases ho : onExterior w.data p.val
  · by_cases hp : 0 < ports w.data p.val
    · simp [ho, hp]
    · have hz := Nat.eq_zero_of_not_pos hp
      simp [ho, hz]
  · simp [ho]

theorem one_interior_three_exterior (hthree : Fintype.card A = 3)
    (hq : qCount w.data w.vertices = 1) (hlo : 3 ≤ w.exteriorBranches.card) :
    w.exteriorBranches.card = 3 ∧ w.interiorBranches.card = 1 ∧
      ∀ p ∈ w.exteriorBranches, ports w.data p.val = 1 := by
  classical
  have hcount := w.kernel_count hthree
  have hs : ∑ p ∈ w.exteriorBranches, ports w.data p.val = 3 := by
    rw [w.sum_exteriorBranches]
    omega
  have hbound (p : ↥w.vertices) (hp : p ∈ w.exteriorBranches) : 1 ≤ ports w.data p.val :=
    (w.mem_exteriorBranches p).mp hp |>.2
  have hle := Finset.sum_le_sum (s := w.exteriorBranches) hbound
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hle
  rw [hs] at hle
  have hcard : w.exteriorBranches.card = 3 := le_antisymm hle hlo
  refine ⟨hcard, w.interiorBranches_card.trans hq, ?_⟩
  intro p hp
  have hl := hbound p hp
  have hn := Finset.sum_le_sum (s := w.exteriorBranches.erase p)
    (fun x hx => hbound x (Finset.mem_of_mem_erase hx))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hp, hcard] at hn
  have he := Finset.sum_erase_add (f := fun x : ↥w.vertices => ports w.data x.val) w.exteriorBranches hp
  rw [hs] at he
  try dsimp only at he
  omega

/-- The three classes of old vertices are disjoint when corners
are exterior and have degree two. This lists all old positions. -/
theorem old_iff_classes (corners : Finset Plane) (hthree : Fintype.card A = 3)
    (hc : ∀ p ∈ corners, onExterior w.data p ∧ degree w.data p = 2)
    (p : ↥w.vertices) :
    keep w.data corners p.val ↔ p.val ∈ corners ∨
      p ∈ w.exteriorBranches ∨ p ∈ w.interiorBranches := by
  rw [mem_exteriorBranches, mem_interiorBranches]
  unfold keep
  by_cases ho : onExterior w.data p.val
  · obtain ⟨d,hd,he⟩ := ho
    have ho' : onExterior w.data p.val := ⟨d,hd,he⟩
    have hp := exterior_ports w.data p.val d hd he
    have hh : (3 ≤ degree w.data p.val) ↔ 0 < ports w.data p.val := by omega
    simp only [ho', true_and, not_true_eq_false, false_and, or_false, hh]
  · have hh := degree_interior_le w.data p.val ho
    rw [hthree] at hh
    have hm : p.val ∉ corners := fun h => ho (hc _ h).1
    simp only [ho, hm, false_or, false_and, not_false_eq_true, true_and]
    omega

end
end PolygonDissection.LeafRawPlacement.Raw

#print axioms PolygonDissection.LeafRawPlacement.Raw.one_interior_three_exterior
#print axioms PolygonDissection.LeafRawPlacement.Raw.old_iff_classes
end

section
-- Source: PolygonDissection/LeafRawStopsProfile.lean
-- import hoisted: import PolygonDissection.LeafRawVertexProfile
-- import hoisted: import PolygonDissection.LeafBoundaryRawReadout

/-! A point added by augmentation gives only true stops. At an old
point an exceptional real stop must be an interior branch. -/
namespace PolygonDissection.LeafRawPlacement.Raw

open Set ProblemStatement CommonEdgeOwners CellOwnerWitness CellFaceOrder
open CellAngularFiber CellAngleAccounting LeafAngleDemand LeafRigidCorners
open CellKernelCount CellKernelMarking CellKernelIntervals CellBoundaryChain
open scoped BigOperators
noncomputable section

variable {A : Type*} [Fintype A] {Q : Option A → Set Plane} (w : Raw Q)

section Angles

variable (hclosed : ∀ i, IsClosed (Q i))
variable (hregular : ∀ i, closure (interior (Q i)) = Q i)
variable (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))

include hclosed hregular hdis in
theorem sector_positive (p : Plane) (d : Fiber w.data p) :
    0 < sectorAngle w.data p d := by
  apply sector_pos w.data p _ d
  exact arg_injective_at_vertex w.data
    (CellAngleArc.directed_left_all w.data w.vertices w.size w.distinct w.boundary
      w.intersections w.exactParams hclosed hregular) hdis p

include hclosed hregular hdis in
theorem sector_sum (p : Plane) [Fintype (Fiber w.data p)] (hp : p ∈ w.vertices) :
    ∑ d : Fiber w.data p, sectorAngle w.data p d = 2 * Real.pi := by
  letI : Nonempty (Fiber w.data p) := w.fiber_nonempty p hp
  exact LeafAngleSupply.full_local_sum w.data w.vertices w.size w.distinct w.boundary
    w.intersections w.exactParams w.vertex_mem hclosed hregular hdis p

end Angles

theorem start_mem_vertices (d : Occurrence w.n w.s) : w.data.start d ∈ w.vertices :=
  (CellIncidence.endpoint_membership w.data w.vertices w.exactParams d).1.2

theorem augmented_nonstop_is_interior
    (corners : Finset Plane) (c : ℤ) (hc : 0 < c)
    (hclosed : ∀ i, IsClosed (Q i))
    (hregular : ∀ i, closure (interior (Q i)) = Q i)
    (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))
    [∀ p : Plane, Fintype (Fiber w.data p)]
    (hbudget : ∀ p ∈ w.vertices,
      (∑ d ∈ trueSectors w.data p, shifted (sectorAngle w.data p d)) =
        (w.budget corners c p : ℝ))
    (hext : ∀ p (e : Fiber w.data p), e.val.1 = none →
      Real.pi ≤ sectorAngle w.data p e ∧
        (p ∈ corners → Real.pi < sectorAngle w.data p e))
    (a : Retained w.data (augmented w.data corners))
    (hstop : CellBoundaryTrueReadout.stop w.data (augmented w.data corners) a = false) :
    keep w.data corners (w.data.start a.val) ∧
      ¬ onExterior w.data (w.data.start a.val) := by
  classical
  have ho := LeafBoundaryRawReadout.keep_of_augmented_nonstop w.data corners c hc
    w.vertices w.size w.distinct w.boundary w.intersections w.exactParams w.vertex_mem
    a (hbudget _ (w.start_mem_vertices a.val)) hstop
  refine ⟨ho, ?_⟩
  intro he
  let p := w.data.start a.val
  have hp := w.start_mem_vertices a.val
  have hr : a.val.1 ≠ none := by
    intro hn
    simp [CellBoundaryTrueReadout.stop,hn] at hstop
  have hn : ¬ trueCorner (Q a.val.1) (w.data.start a.val) := by
    intro ht
    simp [CellBoundaryTrueReadout.stop,ht] at hstop
  obtain ⟨d,hd,hdo⟩ := he
  let e : Fiber w.data p := ⟨d,hd⟩
  have heta := hext p e hdo
  have htrue := retained_exterior_true w.data w.vertices w.size w.distinct w.boundary
    w.intersections w.exactParams w.vertex_mem p e ⟨a.val,rfl⟩ hdo hr
    (w.sector_positive hclosed hregular hdis p) (w.sector_sum hclosed hregular hdis p hp)
    heta.1 (ho.imp heta.2 id)
  exact hn htrue

end
end PolygonDissection.LeafRawPlacement.Raw

#print axioms PolygonDissection.LeafRawPlacement.Raw.augmented_nonstop_is_interior
end

section
-- Source: PolygonDissection/Research/EndpointGeometry/Flags.lean
-- import hoisted: import PolygonDissection.Research.EndpointGeometry.Fan
-- import hoisted: import PolygonDissection.LeafTrueEdgeSide

/-! # Pair endpoint occurrences before removing exterior and exact flags -/
namespace PolygonDissection.Research.EndpointGeometry
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTrueRuns LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber
noncomputable section
variable {A : Type*} [Fintype A] {Q : Option A → Set Plane} (w : Raw Q)
local notation "D" => w.data
abbrev Flag := Corner D × Bool

/-- Incoming at the end of a true edge is incoming at its next true corner. -/
def atCorner : Flag w ≃ Corner D × Bool where
  toFun f := (if f.2 then truePerm D f.1 else f.1, f.2)
  invFun f := (if f.2 then (truePerm D).symm f.1 else f.1, f.2)
  left_inv := by rintro ⟨x,b⟩; cases b <;> simp
  right_inv := by rintro ⟨x,b⟩; cases b <;> simp

def foot (f : Flag w) := if f.2 then w.edges.q f.1 else w.edges.p f.1

private def swapSides {T : Type*} (s : Equiv.Perm T) : T × Bool → T × Bool
  | (x,false) => (s x,true)
  | (x,true) => (s.symm x,false)

private theorem swap_twice {T : Type*} (s : Equiv.Perm T) : Function.Involutive (swapSides s) := by
  rintro ⟨x,b⟩; cases b <;> simp [swapSides]

def fullJoin (h : RayUnique w) (d : Flag w) : Flag w :=
  (atCorner w).symm (swapSides (sectorPerm w h) (atCorner w d))

theorem fullJoin_involutive (h : RayUnique w) : Function.Involutive (fullJoin w h) := by
  intro d
  simp only [fullJoin,Equiv.apply_symm_apply,swap_twice _ _,Equiv.symm_apply_apply]

theorem corner_foot (d : Flag w) : w.data.start ((atCorner w d).1.val) = foot w d := by
  rcases d with ⟨a,b⟩; cases b <;> rfl

theorem corner_owner (d : Flag w) : (atCorner w d).1.val.1 = w.edges.owner d.1 := by
  rcases d with ⟨a,b⟩; cases b
  · rfl
  · exact nextTrue_owner D a

theorem fullJoin_foot (h : RayUnique w) (d : Flag w) : foot w (fullJoin w h d) = foot w d := by
  rw [← corner_foot,← corner_foot,fullJoin,Equiv.apply_symm_apply]
  rcases atCorner w d with ⟨a,b⟩
  cases b
  · exact next_start w h a
  · exact (next_start w h ((sectorPerm w h).symm a)).symm.trans
      (congrArg (fun c : Corner D => w.data.start c.val) ((sectorPerm w h).apply_symm_apply a))

theorem fullJoin_owner_ne (h : RayUnique w) (d : Flag w) :
    w.edges.owner (fullJoin w h d).1 ≠ w.edges.owner d.1 := by
  rw [← corner_owner,← corner_owner,fullJoin,Equiv.apply_symm_apply]
  rcases atCorner w d with ⟨a,b⟩
  cases b
  · exact next_owner_ne w h a
  · have hn := next_owner_ne w h ((sectorPerm w h).symm a)
    rw [Equiv.apply_symm_apply] at hn
    exact hn.symm

def reverseEnds (x y : Corner D) := w.edges.p x = w.edges.q y ∧ w.edges.q x = w.edges.p y

def vector (a b : Plane) : ℂ := ⟨b.1-a.1,b.2-a.2⟩

theorem first_ray (x : Corner D) :
    (vector (w.edges.p x) (w.edges.q x)).arg = (ray D x.val).arg := by
  obtain ⟨k,hk,hx,hy,_,_⟩ := LeafTrueRunSegments.trueRun_chord D w.vertices w.size w.distinct
    w.boundary w.intersections w.exactParams w.vertex_mem _ (trueRun_spec D x).1 rfl
  have eq : vector (w.edges.p x) (w.edges.q x) = (k : ℂ) * ray D x.val := by
    change vector _ (w.data.start (nextTrue D x).val) = _
    rw [nextTrue_point]
    apply Complex.ext <;> simpa [vector,ray] using (by first | exact hx | exact hy)
  rw [eq,Complex.arg_real_mul _ hk]

theorem last_ray (x : Corner D) :
    (vector (w.edges.q x) (w.edges.p x)).arg = (ray D (w.data.twin (trueLast D x))).arg := by
  obtain ⟨k,hk,hx,hy⟩ := LeafTrueEdgeCoverage.run_last_ratio D w.vertices w.size w.distinct
    w.boundary w.intersections w.exactParams w.vertex_mem _ (trueRun_spec D x).1 rfl
  have eq : vector (w.edges.q x) (w.edges.p x) = (k : ℂ) * ray D (w.data.twin (trueLast D x)) := by
    change vector (w.data.start (nextTrue D x).val) (w.data.start x.val) = _
    rw [nextTrue_point]
    have hs : w.data.start (w.data.twin (trueLast D x)) = w.data.finish (trueLast D x) := (w.data.twin_reverse _).1
    have ht : w.data.finish (w.data.twin (trueLast D x)) = w.data.start (trueLast D x) := (w.data.twin_reverse _).2
    apply Complex.ext <;> simp [vector,ray,hs,ht] <;> linarith
  rw [eq,Complex.arg_real_mul _ hk]

private theorem exact_out (h : RayUnique w) {x y : Corner D} (e : reverseEnds w x y) :
    fullJoin w h (x,false) = (y,true) := by
  have eq : x.val = w.data.twin (trueLast D y) := by
    apply same_ray w h
    · exact e.1.trans ((nextTrue_point D y).trans (w.data.twin_reverse _).1.symm)
    · rw [← first_ray,← last_ray,e.1,e.2]
  have rot : w.data.rho x.val = (nextTrue D y).val := by
    rw [eq]; change w.data.phi (w.data.twin (w.data.twin _)) = _; rw [w.data.twin_involutive]; rfl
  have yes : IsCorner w (w.data.rho x.val) := rot ▸ (nextTrue D y).property
  have s : sectorPerm w h x = truePerm D y := by
    apply Subtype.ext
    change (nextSector w h x).val = _
    simp only [nextSector,dif_pos yes]; exact rot
  apply (atCorner w).injective
  simp only [fullJoin,Equiv.apply_symm_apply]
  change (sectorPerm w h x,true) = (truePerm D y,true)
  rw [s]

/-- The two flags of an exact reversed pair are already paired across the
shared raw ray. Removing exact pairs leaves every other orbit intact. -/
theorem fullJoin_exact (h : RayUnique w) {x y : Corner D} (e : reverseEnds w x y) (b : Bool) :
    fullJoin w h (x,b) = (y,!b) := by
  cases b
  · exact exact_out w h e
  · have he := exact_out w h (x := y) (y := x) ⟨e.2.symm,e.1.symm⟩
    rw [← he,fullJoin_involutive]; rfl

end
end PolygonDissection.Research.EndpointGeometry
end

section
-- Source: PolygonDissection/LeafRawTargetProfile.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.LeafRawKernelProfile
-- import hoisted: import PolygonDissection.LeafRawPair
-- import hoisted: import PolygonDissection.CellKernelCornerBridge

namespace PolygonDissection.LeafRawTargetProfile

open Set ProblemStatement CommonEdgeOwners TargetCornerOwnership TargetCornerGeometry
open LeafRawPlacement CellKernelCount CellAngularFiber CellKernelMarking
open LeafAngleDemand CellAngleAccounting CellOwnerWitness GeometricSubdivision
open scoped BigOperators
noncomputable section

theorem unit_side_pos : 0 < unitAreaSide := by
  unfold unitAreaSide
  exact div_pos (by norm_num) (Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num)))

def triangleCorners : Finset Plane := by
  classical
  exact Finset.univ.image (corner unitAreaSide)

def squareCorners : Finset Plane := by
  classical
  exact Finset.univ.image TargetSimpleSquare.corners

theorem mem_triangleCorners (p : Plane) :
    p ∈ triangleCorners ↔ ∃ i : Fin 3, p = corner unitAreaSide i := by
  classical
  simp only [triangleCorners, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

theorem mem_squareCorners (p : Plane) :
    p ∈ squareCorners ↔ TargetSideSupport.SquareCorner p := by
  classical
  simp only [squareCorners, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [TargetSimpleSquare.corners, TargetSideSupport.SquareCorner]
  · rintro ⟨hx,hy⟩
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact ⟨0,Prod.ext hx.symm hy.symm⟩
    · exact ⟨3,Prod.ext hx.symm hy.symm⟩
    · exact ⟨1,Prod.ext hx.symm hy.symm⟩
    · exact ⟨2,Prod.ext hx.symm hy.symm⟩

theorem triangle_corner_injective : Function.Injective (corner unitAreaSide) := by
  intro i j he
  by_contra hn
  have h := corner_dist unitAreaSide i j hn
  rw [he] at h
  simp [sqDist] at h
  linarith [normalized_side_sq_gt_two]

theorem triangleCorners_card : triangleCorners.card = 3 := by
  classical
  rw [triangleCorners, Finset.card_image_of_injective _ triangle_corner_injective]
  simp

theorem squareCorners_card : squareCorners.card = 4 := by
  classical
  have h : Function.Injective TargetSimpleSquare.corners := by
    intro i j he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    fin_cases i <;> fin_cases j <;>
      (try norm_num [TargetSimpleSquare.corners] at h₁) <;>
      (try norm_num [TargetSimpleSquare.corners] at h₂) <;>
      norm_num [TargetSimpleSquare.corners]
  rw [squareCorners, Finset.card_image_of_injective _ h]
  simp

variable {A : Type*} [Fintype A] {P : A → Set Plane}

theorem triangle_corner_raw (t : Raw (withExterior (triangle unitAreaSide) P))
    (p : Plane) (h : p ∈ triangleCorners) : p ∈ t.vertices ∧ onExterior t.data p := by
  obtain ⟨i,rfl⟩ := (mem_triangleCorners p).mp h
  exact CellKernelCornerBridge.extreme_on_exterior _ P t.data t.vertices
    t.boundary t.exactParams t.vertex_mem (TargetSimpleTriangle.simple_triangle _ unit_side_pos)
    _ (triangle_corner_frontier unit_side_pos i) (triangle_corner_extreme unit_side_pos i)

theorem square_corner_raw (s : Raw (withExterior (square 1) P))
    (p : Plane) (h : p ∈ squareCorners) : p ∈ s.vertices ∧ onExterior s.data p := by
  obtain ⟨hx,hy⟩ := (mem_squareCorners p).mp h
  exact CellKernelCornerBridge.extreme_on_exterior (square 1) P s.data s.vertices
    s.boundary s.exactParams s.vertex_mem TargetSimpleSquare.simple_unit_square
    p (square_corner_frontier (by norm_num) p hx hy) (square_extreme 1 p hx hy)

theorem triangle_budget (t : Raw (withExterior (triangle unitAreaSide) P))
    (hP : ∀ i, SimplePolygon (P i))
    (hcover : (⋃ i, P i) = triangle unitAreaSide)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (p : Plane) [Fintype (Fiber t.data p)] (hp : p ∈ t.vertices) :
    (∑ d ∈ trueSectors t.data p, shifted (sectorAngle t.data p d)) =
      (t.budget triangleCorners 4 p : ℝ) := by
  classical
  simpa only [Raw.budget, decide_eq_true_eq] using
    Raw.triangle_budget _ unit_side_pos t (TargetSimpleTriangle.simple_triangle _ unit_side_pos)
      hP hcover hdis p hp (decide (p ∈ triangleCorners))
      (by simpa only [decide_eq_true_eq] using mem_triangleCorners p)

theorem square_budget (s : Raw (withExterior (square 1) P))
    (hP : ∀ i, SimplePolygon (P i))
    (hcover : (⋃ i, P i) = square 1)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (p : Plane) [Fintype (Fiber s.data p)] (hp : p ∈ s.vertices) :
    (∑ d ∈ trueSectors s.data p, shifted (sectorAngle s.data p d)) =
      (s.budget squareCorners 3 p : ℝ) := by
  classical
  simpa only [Raw.budget, decide_eq_true_eq] using
    Raw.square_budget s TargetSimpleSquare.simple_unit_square hP hcover hdis p hp
      (decide (p ∈ squareCorners))
      (by simpa only [decide_eq_true_eq] using mem_squareCorners p)

/-- At a corner of the actual triangle placement the metric
one-owner theorem supplies the raw profile. -/
theorem triangle_corner_profile {P : Fin 3 → Set Plane}
    (t : Raw (withExterior (triangle unitAreaSide) P))
    (hP : ∀ i, SimplePolygon (P i))
    (hcover : (⋃ i, P i) = triangle unitAreaSide)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (f : Fin 3 → RigidMotion) (hs : (⋃ i, (f i).toEquiv '' P i) = square 1)
    (p : Plane) [Fintype (Fiber t.data p)] (hp : p ∈ triangleCorners) :
    degree t.data p = 2 ∧ (trueSectors t.data p).card = 1 := by
  have hv := (triangle_corner_raw t p hp).1
  obtain ⟨i,hi⟩ := (mem_triangleCorners p).mp hp
  obtain ⟨_, e, he⟩ := corner_owners (by omega) P f hcover hs
  exact t.unique_owner_profile triangleCorners 4 (by norm_num) p hv hp (e i)
    (fun j => (hP j).1.isClosed) (fun j hj => ((he i j).mp (hi ▸ hj)).symm)
    (triangle_budget t hP hcover hdis p hv)

end
end PolygonDissection.LeafRawTargetProfile

#print axioms PolygonDissection.LeafRawTargetProfile.triangle_corner_profile
#print axioms PolygonDissection.LeafRawTargetProfile.square_corner_raw
end

section
-- Source: PolygonDissection/Research/EndpointGeometry/Join.lean
-- import hoisted: import PolygonDissection.Research.EndpointGeometry.Flags
-- import hoisted: import PolygonDissection.LeafPairTransport

/-! # Remove exact piece pairs and cut the full pairing at the exterior face -/
namespace PolygonDissection.Research.EndpointGeometry
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafPairTransport
noncomputable section
variable {A : Type*} [Fintype A] {Q : Option A → Set Plane} (w : Raw Q) (h : RayUnique w)
local notation "D" => w.data
local notation "K" => fullJoin w h
def Exterior (d : Flag w) := w.edges.owner d.1 = none
def Exact (d : Flag w) := ¬ Exterior w d ∧
  ∃ y : Corner D, w.edges.owner y ≠ none ∧ reverseEnds w d.1 y

theorem exact_partner (d : Flag w) (hd : Exact w d) : Exact w (K d) := by
  obtain ⟨hr,y,hy,he⟩ := hd
  rcases d with ⟨x,b⟩
  rw [fullJoin_exact w h he b]
  exact ⟨hy,x,hr,he.2.symm,he.1.symm⟩

theorem exact_iff (d : Flag w) : Exact w (K d) ↔ Exact w d :=
  ⟨fun e => fullJoin_involutive w h d ▸ exact_partner w h _ e, exact_partner w h d⟩

abbrev Free := {d : Flag w // ¬ Exterior w d ∧ ¬ Exact w d}
abbrev Outside := {d : Flag w // Exterior w d}

/-- Only a pairing incident with the exterior true-corner flag is cut. -/
def localJoin (d : Free w) : Free w := by
  classical
  exact if ext : Exterior w (K d.val) then d else
    ⟨K d.val,ext,fun ex => d.property.2 ((exact_iff w h _).mp ex)⟩

theorem fixed_iff (d : Free w) : localJoin w h d = d ↔ Exterior w (K d.val) := by
  classical
  unfold localJoin
  split
  · simp [*]
  · refine ⟨fun eq => False.elim (fullJoin_owner_ne w h _ (congrArg (fun z : Free w => w.edges.owner z.val.1) eq)),
      fun ext => False.elim (‹¬ _› ext)⟩

theorem join_twice : Function.Involutive (localJoin w h) := by
  classical
  intro d
  by_cases ext : Exterior w (K d.val)
  · rw [(fixed_iff w h d).mpr ext,(fixed_iff w h d).mpr ext]
  · apply Subtype.ext
    simp only [localJoin,dif_neg ext,fullJoin_involutive w h d.val,dif_neg d.property.1]

theorem join_point (d : Free w) : foot w (localJoin w h d).val = foot w d.val := by
  classical
  unfold localJoin
  split
  · rfl
  · exact fullJoin_foot w h _

theorem join_owner (d : Free w) (move : localJoin w h d ≠ d) :
    w.edges.owner (localJoin w h d).val.1 ≠ w.edges.owner d.val.1 := by
  classical
  have hn := mt (fixed_iff w h d).mpr move
  simp only [localJoin,dif_neg hn]
  exact fullJoin_owner_ne w h _

private theorem mate_real (e : Outside w) : ¬ Exterior w (K e.val) := fun he =>
  fullJoin_owner_ne w h e.val (he.trans e.property.symm)

private def fromExterior (e : Outside w) : Free w :=
  ⟨K e.val,mate_real w h e,fun ex => ((exact_iff w h _).mp ex).1 e.property⟩

/-- Pointwise bijection, including at split host corners. No choice of a
piece to own a host corner is made. -/
def fixedEquivExterior : Leaf (localJoin w h) ≃ Outside w where
  toFun d := ⟨K d.val.val,(fixed_iff w h d.val).mp d.property⟩
  invFun e := ⟨fromExterior w h e,(fixed_iff w h _).mpr (by
    change Exterior w (K (K e.val)); rw [fullJoin_involutive]; exact e.property)⟩
  left_inv _ := Subtype.ext (Subtype.ext (fullJoin_involutive w h _))
  right_inv _ := Subtype.ext (fullJoin_involutive w h _)

theorem fixedEquiv_foot (d : Leaf (localJoin w h)) :
    foot w ((fixedEquivExterior w h) d).val = foot w d.val.val := fullJoin_foot w h _

end
end PolygonDissection.Research.EndpointGeometry
end

section
-- Source: PolygonDissection/Research/RowGraph/Motion.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Aligned
-- import hoisted: import PolygonDissection.Research.EndpointGeometry.Flags
-- import hoisted: import PolygonDissection.RigidRayAction
-- import hoisted: import PolygonDissection.RigidAffineColumns

/-! # Rigid transport of the projected edge contribution

The orientation convention is the one used by the true-edge matching.
A reflected edge is read in reverse. The translation is pulled back
to the first placement *before* applying the scalar projection.
-/
namespace PolygonDissection.Research.RowGraph
open scoped Classical BigOperators ComplexConjugate Real
noncomputable section

open ProblemStatement ProblemArea

/-- The affine map underlying the original metric isometry. -/
def asAffine (g : RigidMotion) : Plane →ᵃ[ℝ] Plane :=
  (AffineMap.const ℝ Plane (g.toEquiv (0,0))) +
    (linearColumns (g.toEquiv (1,0)-g.toEquiv (0,0))
      (g.toEquiv (0,1)-g.toEquiv (0,0))).toAffineMap

theorem coe_asAffine (g : RigidMotion) : (asAffine g : Plane → Plane) = g.toEquiv :=
  (funext (rigid_affine g)).symm

section
open EndpointGeometry GeometricSubdivision

theorem vector_add (a b c : Plane) : vector a b + vector b c = vector a c := by
  apply Complex.ext <;> simp [vector]

theorem vector_inj (a : Plane) : Function.Injective (vector a) := by
  intro b c h
  exact Prod.ext (sub_left_inj.mp (show b.1-a.1 = c.1-a.1 from congrArg Complex.re h))
    (sub_left_inj.mp (show b.2-a.2 = c.2-a.2 from congrArg Complex.im h))

theorem vector_norm (a b : Plane) : ‖vector a b‖ = Real.sqrt (sqDist a b) := by
  rw [Complex.norm_def,Complex.normSq_apply,sqDist]
  congr 1
  simp only [vector]; ring

theorem vector_edgePoint (a b : Plane) (t : ℝ) :
    vector a (edgePoint a b t) = (t : ℂ) * vector a b := by
  apply Complex.ext <;> simp [vector,edgePoint]

end

namespace Aligned
open ProblemStatement LeafRigidOrientation EndpointGeometry

def coord (p : Plane) : ℂ := ⟨p.1,p.2⟩

theorem coord_injective : Function.Injective coord :=
  fun _ _ h => Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)

theorem vector_diff (p q) : vector p q = coord q - coord p := rfl

theorem vector_ne {p q} (ne : p ≠ q) : vector p q ≠ 0 :=
  sub_ne_zero.mpr (coord_injective.ne ne.symm)

theorem vector_size (p q) : ‖vector p q‖ = Real.sqrt (sqDist p q) :=
  vector_norm p q

def axis (g : RigidMotion) := coord (colX g)
def origin (g : RigidMotion) := -coord (g.toEquiv.symm (0,0))

theorem axis_norm (g : RigidMotion) : ‖axis g‖ = 1 := by
  rw [Complex.norm_def,Complex.normSq_apply]
  change Real.sqrt ((colX g).1 * (colX g).1 + (colX g).2 * (colX g).2) = _
  rw [← sq,← sq,(orthonormal g).1,Real.sqrt_one]

theorem affine (g : RigidMotion) (p q : Plane) :
    vector (g.toEquiv p) (g.toEquiv q) =
      axis g * (if orientation g = 1 then vector p q else conj (vector p q)) := by
  obtain ⟨a,b,c⟩ := orthonormal g
  rw [coordinate_affine g p,coordinate_affine g q]
  rcases RigidRayAction.columns _ _ _ _ a b c with ⟨x,y⟩|⟨x,y⟩
  · have plus : orientation g = 1 := by
      unfold orientation AffineSectorTransport.det
      rw [x,y]
      nlinarith only [a]
    rw [if_pos plus]
    apply Complex.ext <;>
      simp only [vector,axis,coord,AffineSectorTransport.affine,Complex.mul_re,Complex.mul_im,
        x,y] <;> ring
  have minus : orientation g ≠ 1 := by
    unfold orientation AffineSectorTransport.det
    rw [x,y]
    nlinarith only [a]
  rw [if_neg minus]
  apply Complex.ext <;>
    simp only [vector,axis,coord,AffineSectorTransport.affine,Complex.mul_re,Complex.mul_im,
      Complex.conj_re,Complex.conj_im,x,y] <;> ring

theorem pulled (g : RigidMotion) (x : Plane) :
    coord (g.toEquiv x) = axis g *
      (if orientation g = 1 then coord x + origin g else conj (coord x + origin g)) := by
  have e := affine g (g.toEquiv.symm (0,0)) x
  rw [Equiv.apply_symm_apply,vector_diff,show coord (0,0) = 0 from rfl,sub_zero,vector_diff] at e
  exact e

variable {A : Subfield ℝ} (l : ℝ →ₗ[A] ℝ)

theorem edge_rotate {v : ℂ} (h : ‖v‖ = 1) (z w : ℂ) :
    edge l (v*z) (v*w) = edge l z w := by
  by_cases ne : w = z
  · simp [ne]
  rw [edge,← mul_sub,dir_mul h (sub_ne_zero.mpr ne),rotate l h,edge]

theorem edge_conj (z w : ℂ) : edge l (conj z) (conj w) = -edge l z w := by
  by_cases ne : w = z
  · simp [ne]
  rw [edge,← map_sub,dir_conj (sub_ne_zero.mpr ne),reflect,edge]

theorem edge_translate (z w t : ℂ) :
    edge l (z+t) (w+t) =
      edge l z w + form l (dir (w-z)) t w - form l (dir (w-z)) t z := by
  rw [edge,add_sub_add_right_eq_sub,translate,edge]

def value (p q : Plane) := edge l (coord p) (coord q)

def correction (p q : Plane) (t : ℂ) (x : Plane) :=
  form l (dir (vector p q)) t (coord x)

theorem same_corner {a b c : Plane} (h : a ≠ b)
    (mem : DirectedAngle.turn (vector b c) (vector b a) / π ∈ allowed A) (t : ℂ) :
    correction l a b t b = correction l b c t b := by
  have ht := change_frame l mem (dir (vector b c)) t (coord b)
  rw [div_mul_cancel₀ _ Real.pi_ne_zero,dir_turn,vector_diff,← neg_sub,← vector_diff,
    dir_neg (vector_ne h),opposite] at ht
  exact ht

end Aligned
open ProblemStatement LeafRigidOrientation Aligned
variable {A : Subfield ℝ} (l : ℝ →ₗ[A] ℝ)

/-- Project in the direction of the true edge, relative to a chosen origin. -/
def shifted (o p q : Plane) := Aligned.edge l (coord p - coord o) (coord q - coord o)

theorem shifted_zero : shifted l (0,0) = value l := by
  funext p q
  rw [shifted,show coord (0,0) = 0 from rfl,sub_zero,sub_zero]
  rfl

theorem oriented_shift (g : RigidMotion) (o : Plane) {p q r s : Plane}
    (ends : (r,s) = if orientation g = 1 then (g.toEquiv p,g.toEquiv q) else
      (g.toEquiv q,g.toEquiv p)) :
    shifted l o r s = shifted l (g.toEquiv.symm o) p q := by
  let t := g.toEquiv.symm o
  have pull (x) : coord (g.toEquiv x) - coord o =
      axis g * (if orientation g = 1 then coord x - coord t else conj (coord x - coord t)) := by
    have h := Aligned.affine g t x
    rw [show g.toEquiv t = o from g.toEquiv.apply_symm_apply _,vector_diff,vector_diff] at h
    exact h
  unfold shifted
  by_cases pos : orientation g = 1
  · rw [if_pos pos,Prod.mk.injEq] at ends
    rw [ends.1,ends.2,pull,pull,if_pos pos,if_pos pos,edge_rotate l (axis_norm _)]
  rw [if_neg pos,Prod.mk.injEq] at ends
  rw [ends.1,ends.2,pull,pull,if_neg pos,if_neg pos,edge_rotate l (axis_norm _),
    edge_conj,Aligned.reverse,neg_neg]

theorem Aligned.oriented (g : RigidMotion) {p q r s : Plane}
    (ends : (r,s) = if orientation g = 1 then (g.toEquiv p,g.toEquiv q) else
      (g.toEquiv q,g.toEquiv p)) :
    value l r s = value l p q + correction l p q (origin g) q - correction l p q (origin g) p := by
  rw [← shifted_zero,oriented_shift l g (0,0) ends,shifted_zero]
  unfold shifted value correction origin
  rw [vector_diff,sub_eq_add_neg (coord p),sub_eq_add_neg (coord q),edge_translate]

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/LeafRawTargetAngles.lean
-- import hoisted: import PolygonDissection.LeafRawTargetProfile
-- import hoisted: import PolygonDissection.LeafRawStopsProfile

namespace PolygonDissection.LeafRawTargetProfile

open Set ProblemStatement CommonEdgeOwners LeafRawPlacement
open CellAngularFiber CellKernelCount CellKernelMarking LeafAngleDemand
noncomputable section

variable {A : Type*} [Fintype A] {P : A → Set Plane}

/-- The corner test in the exterior-angle calculation is the
same test used by the old vertex and the VD budget. -/
theorem triangle_exterior_angle (t : Raw (withExterior (triangle unitAreaSide) P))
    (p : Plane) (e : Fiber t.data p) (he : e.val.1 = none) :
    sectorAngle t.data p e = (if p ∈ triangleCorners then 10 else 6)*(Real.pi/6) := by
  classical
  have hX := TargetSimpleTriangle.simple_triangle _ unit_side_pos
  have hext := exterior_data _ hX.1.isClosed
    (SimplePolygonLocal.simple_polygon_regular_closed _ hX)
  have hdisX : Disjoint (triangle unitAreaSide)
      (interior (withExterior (triangle unitAreaSide) P none)) := by
    change Disjoint _ (interior ((interior (triangle unitAreaSide))ᶜ))
    rw [hext.1]
    exact disjoint_compl_right
  have h := TargetActualAngle.raw_triangle_angle t.data t.vertices _ unit_side_pos
    t.boundary t.exactParams hext.2.2 hdisX p e he
  simpa only [mem_triangleCorners] using h

theorem triangle_exterior_sector (t : Raw (withExterior (triangle unitAreaSide) P))
    (p : Plane) (e : Fiber t.data p) (he : e.val.1 = none) :
    Real.pi ≤ sectorAngle t.data p e ∧
      (p ∈ triangleCorners → Real.pi < sectorAngle t.data p e) := by
  classical
  rw [triangle_exterior_angle t p e he]
  by_cases hm : p ∈ triangleCorners
  · rw [if_pos hm]; exact ⟨by linarith [Real.pi_pos],fun _ => by linarith [Real.pi_pos]⟩
  · rw [if_neg hm]; exact ⟨by linarith,fun h => (hm h).elim⟩

theorem square_exterior_angle (s : Raw (withExterior (square 1) P))
    (p : Plane) (e : Fiber s.data p) (he : e.val.1 = none) :
    sectorAngle s.data p e = (if p ∈ squareCorners then 9 else 6)*(Real.pi/6) := by
  classical
  have hX := TargetSimpleSquare.simple_unit_square
  have hext := exterior_data _ hX.1.isClosed
    (SimplePolygonLocal.simple_polygon_regular_closed _ hX)
  have hdisX : Disjoint (square 1) (interior (withExterior (square 1) P none)) := by
    change Disjoint _ (interior ((interior (square 1))ᶜ))
    rw [hext.1]
    exact disjoint_compl_right
  have hconv : Convex ℝ (square 1) := by
    rw [TargetSimpleSquare.square_eq_prod]
    exact (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)
  have h := TargetActualAngle.raw_square_angle s.data s.vertices s.boundary s.exactParams
    hext.2.2 hdisX hX.1.isClosed hconv p e he
  simpa only [mem_squareCorners] using h

theorem square_exterior_sector (s : Raw (withExterior (square 1) P))
    (p : Plane) (e : Fiber s.data p) (he : e.val.1 = none) :
    Real.pi ≤ sectorAngle s.data p e ∧
      (p ∈ squareCorners → Real.pi < sectorAngle s.data p e) := by
  classical
  rw [square_exterior_angle s p e he]
  by_cases hm : p ∈ squareCorners
  · rw [if_pos hm]; exact ⟨by linarith [Real.pi_pos],fun _ => by linarith [Real.pi_pos]⟩
  · rw [if_neg hm]; exact ⟨by linarith,fun h => (hm h).elim⟩

end
end PolygonDissection.LeafRawTargetProfile

#print axioms PolygonDissection.LeafRawTargetProfile.triangle_exterior_sector
#print axioms PolygonDissection.LeafRawTargetProfile.square_exterior_sector
end

section
-- Source: PolygonDissection/Research/EndpointGeometry/TwoShores.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.EndpointGeometry.Join
-- import hoisted: import PolygonDissection.Research.LeafTransport.Actual

/-! # The local geometric pairing on the very same slots as the fixed motions -/
namespace PolygonDissection.Research.EndpointGeometry
open Set ProblemStatement LeafRawPlacement LeafActualCongruence LeafRealPieces LeafCornerOccurrences
open LeafActualPairing LeafGeometricPairing LeafTrueEdges LeafPairTransport LeafSlotPairing
open LeafVertexProjection LeafActualVD
noncomputable section
variable {A : Type*} [Fintype A] {Q R : Option A → Set Plane}
variable (w : Raw Q) (v : Raw R) (hw : RayUnique w) (hv : RayUnique v)
abbrev Piece (t : Raw Q) := RealEdges t.edges Option.some
abbrev system (t : Raw Q) := piecesOnly t.edges
local notation "T" => system w
local notation "S" => system v

def realEdge {x : Corner w.data} (hr : w.edges.owner x ≠ none) : Piece w :=
  ⟨x,by cases he : w.edges.owner x with
        | none => exact (hr he).elim
        | some i => exact ⟨i,rfl⟩⟩

theorem real_ne (x : Piece w) : w.edges.owner x.val ≠ none := by
  obtain ⟨i,hi⟩ := x.property
  rw [hi]; simp

abbrev Unpaired (x : Piece w) := ¬∃ y : Piece w, reverseEnds w x.val y.val

private def pack (x : Piece w) (b : Bool) (hx : Unpaired w x) : Free w :=
  ⟨(x.val,b),real_ne w x,fun ⟨_,_,hy,e⟩ => hx ⟨realEdge w hy,e⟩⟩

private theorem unpack (d : Free w) : Unpaired w (realEdge w d.property.1) := by
  rintro ⟨y,he⟩
  exact d.property.2 ⟨d.property.1,y.val,real_ne w y,he⟩

include hw in
theorem opposite_unique_at {x y z : Piece w} (e : reverseEnds w x.val y.val)
    (f : reverseEnds w x.val z.val) : y = z := by
  have eq := (fullJoin_exact w hw e false).symm.trans (fullJoin_exact w hw f false)
  exact Subtype.ext (congrArg Prod.fst eq)

abbrev Opp := opposite (p T S) (q T S) placement

include hw hv in
theorem opposite_unique (a b c : Piece w ⊕ Piece v) (hab : Opp w v a b) (hac : Opp w v a c) : b = c := by
  cases a <;> cases b <;> cases c <;>
    simp only [Opp,opposite,placement,p,q,starts,Bool.false_eq_true,Bool.true_eq_false,
      true_and,false_and] at hab hac
  all_goals first | contradiction | exact congrArg Sum.inl (opposite_unique_at w hw hab hac)
                  | exact congrArg Sum.inr (opposite_unique_at v hv hab hac)

private theorem no_opp_left (x : Piece w) :
    (¬∃ y, Opp w v (.inl x) y) ↔ Unpaired w x := by
  apply not_congr
  constructor
  · rintro ⟨y|y,h⟩
    · exact ⟨y,h.2⟩
    · exact Bool.noConfusion h.1
  · rintro ⟨y,h⟩; exact ⟨.inl y,rfl,h⟩

private theorem no_opp_right (x : Piece v) :
    (¬∃ y, Opp w v (.inr x) y) ↔ Unpaired v x := by
  apply not_congr
  constructor
  · rintro ⟨y|y,h⟩
    · exact Bool.noConfusion h.1
    · exact ⟨y,h.2⟩
  · rintro ⟨y,h⟩; exact ⟨.inr y,rfl,h⟩

include hw hv in
private theorem raw_fixed (x : Piece w ⊕ Piece v) (b : Bool) :
    Is T S (x,b) = (x,b) ↔ ¬∃ y, Opp w v x y :=
  (exactLift_fixed _ _).trans (overlap_fixed_iff _ _ _
    (fun a => by cases a with
                 | inl x => exact ((system w).edge x).1
                 | inr x => exact ((system v).edge x).1) (opposite_unique w v hw hv) x)

/-- No independent numbering of free flags; forget only the proof of eligibility. -/
def unpackShores : Leaf (Is T S) ≃ Free w ⊕ Free v where
  toFun
    | ⟨(.inl x,b),fx⟩ => .inl (pack w x b ((no_opp_left w v x).mp ((raw_fixed w v hw hv _ b).mp fx)))
    | ⟨(.inr x,b),fx⟩ => .inr (pack v x b ((no_opp_right w v x).mp ((raw_fixed w v hw hv _ b).mp fx)))
  invFun
    | .inl d => ⟨(.inl (realEdge w d.property.1),d.val.2),
        (raw_fixed w v hw hv _ _).mpr ((no_opp_left w v _).mpr (unpack w d))⟩
    | .inr d => ⟨(.inr (realEdge v d.property.1),d.val.2),
        (raw_fixed w v hw hv _ _).mpr ((no_opp_right w v _).mpr (unpack v d))⟩
  left_inv := by rintro ⟨⟨x|x,b⟩,h⟩ <;> rfl
  right_inv := by rintro (x|x) <;> rfl

local notation "U" => unpackShores w v hw hv

def J (d : Leaf (Is T S)) := (unpackShores w v hw hv).symm ((U d).map (localJoin w hw) (localJoin v hv))

theorem J_involutive : Function.Involutive (J w v hw hv) := by
  intro d; apply (unpackShores w v hw hv).injective
  simp only [J,Equiv.apply_symm_apply]
  cases U d <;> simp [join_twice _ _ _]

theorem J_vertex (d : Leaf (Is T S)) :
    slotVertex T S (J w v hw hv d).val = slotVertex T S d.val := by
  obtain ⟨x|x,rfl⟩ := (unpackShores w v hw hv).symm.surjective d
  · simp only [J,Equiv.apply_symm_apply,Sum.map_inl]
    change (false, foot w (localJoin w hw x).val) = (false, foot w x.val)
    exact congrArg (fun p : Plane => (false,p)) (join_point w hw x)
  · simp only [J,Equiv.apply_symm_apply,Sum.map_inr]
    change (true, foot v (localJoin v hv x).val) = (true, foot v x.val)
    exact congrArg (fun p : Plane => (true,p)) (join_point v hv x)

abbrev pieceOwner (d : Leaf (Is T S)) : A := Sum.elim (system w).owner (system v).owner d.val.1

theorem J_owner (d : Leaf (Is T S)) (hn : J w v hw hv d ≠ d) :
    pieceOwner w v (J w v hw hv d) ≠ pieceOwner w v d := by
  obtain ⟨x|x,rfl⟩ := (unpackShores w v hw hv).symm.surjective d
  · simp only [J, Equiv.apply_symm_apply] at hn ⊢
    intro eq
    apply join_owner w hw x (fun e => hn (by rw [Sum.map_inl,e]))
    exact (realOwner_spec w.edges Option.some _).trans
      ((congrArg Option.some eq).trans (realOwner_spec w.edges Option.some _).symm)
  · simp only [J, Equiv.apply_symm_apply] at hn ⊢
    intro eq
    apply join_owner v hv x (fun e => hn (by rw [Sum.map_inr,e]))
    exact (realOwner_spec v.edges Option.some _).trans
      ((congrArg Option.some eq).trans (realOwner_spec v.edges Option.some _).symm)

end
end PolygonDissection.Research.EndpointGeometry
end

section
-- Source: PolygonDissection/Research/RowGraph/CommonNormal.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.VisualAngle
-- import hoisted: import PolygonDissection.Research.RowGraph.Motion

/-! # Moving a boundary a little to the left in a common coordinate frame -/
namespace PolygonDissection.Research.RowGraph.Secant
open ProblemStatement CellOrientation GeometricSubdivision LocalPolygonGeometry Aligned
open Set Filter
open scoped Classical Topology ComplexConjugate
noncomputable section

/-- Vertical translation for the horizontal functional `x ↦ (z * coord x).re`. -/
def shift (z : ℂ) (t : ℝ) (x : Plane) : Plane := x + t • (z.im,z.re)

theorem shift_near (z : ℂ) {x : Plane} {U : Set Plane} (o : IsOpen U) (m : x ∈ U) :
    ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), shift z t x ∈ U := by
  have c : Continuous (fun t => shift z t x) := by unfold shift; fun_prop
  exact (c.continuousWithinAt (s := Ioi 0)).eventually (o.eventually_mem (by simpa [shift] using m))

theorem offset (z : ℂ) (t : ℝ) (a b x : Plane) :
    signedLine a b (shift z t x) =
      signedLine a b x + t * (z * (coord b - coord a)).re := by
  simp [shift,signedLine,AffineSectorTransport.det,coord]
  ring

variable {P Q : Set Plane} {a b x : Plane} {l : Bool}

theorem on_line (h : x ∈ edgeSet a b) : signedLine a b x = 0 := by
  obtain ⟨t,_,rfl⟩ := h
  dsimp [signedLine,AffineSectorTransport.det,edgePoint]
  ring

theorem shifted_side (s : SideAt P a b x l) (line : signedLine a b x = 0)
    {z : ℂ} (h : 0 < (z * (coord b - coord a)).re) :
    ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), shift z t x ∈ interior P ↔ l = true := by
  obtain ⟨U,o,m,r⟩ := s
  filter_upwards [shift_near z o m,self_mem_nhdsWithin] with t ht (p : 0 < t)
  rw [r _ ht,offset,line,zero_add]
  split
  · exact iff_of_true (mul_pos p h) ‹_›
  · exact iff_of_false (not_lt.mpr (mul_pos p h).le) ‹_›

/-- Every sufficiently short displacement to the left of u lies inside. -/
def LeftGerm (P : Set Plane) (x : Plane) (u : ℂ) : Prop :=
  ∀ z : ℂ, 0 < (z*u).re → ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), shift z t x ∈ interior P

theorem germ (s : SideAt P a b x l) (line : signedLine a b x = 0) (ne : a ≠ b) :
    ∃ u : ℂ, u ≠ 0 ∧ LeftGerm P x u := by
  cases l
  · refine ⟨_,sub_ne_zero.mpr (coord_injective.ne ne),fun _ h => ?_⟩
    have e := shifted_side (sideAt_reverse _ _ _ _ _ s) (by rw [signedLine_reverse,line,neg_zero]) h
    exact e.mono fun _ hx => hx.mpr rfl
  refine ⟨_,sub_ne_zero.mpr (coord_injective.ne ne.symm),fun _ h => ?_⟩
  exact (shifted_side s line h).mono fun _ hx => hx.mpr rfl

variable {u v z : ℂ}

/-- Two incident open half-planes must point in opposite directions
if they belong to distinct chambers. -/
theorem LeftGerm.opposed (p : LeftGerm P x u) (q : LeftGerm Q x v)
    (d : Disjoint (interior P) (interior Q)) : (0:ℂ) ∈ segment ℝ u v := by
  by_contra e
  obtain ⟨z,h,k⟩ := common_frame e
  obtain ⟨_,i,j⟩ := ((p z h).and (q z k)).exists
  exact disjoint_left.mp d i j

theorem negative_other (h : (0:ℂ) ∈ segment ℝ u v)
    (m : v ≠ 0) (p : 0 < (z*u).re) : 0 < (-z*v).re := by
  obtain ⟨s,t,b,c,e,add⟩ := h
  have S : 0 < s := b.lt_of_ne (by
    intro q
    rw [← q] at e add
    exact m (by simpa [show t = 1 by linarith] using add))
  have a := congrArg (fun r : ℂ => (z*r).re) add
  simp only [mul_add,mul_smul_comm,Complex.add_re,Complex.smul_re,smul_eq_mul,mul_zero,Complex.zero_re] at a
  rw [neg_mul,Complex.neg_re,neg_pos]
  exact neg_of_mul_neg_right (show t*(z*v).re < 0 by linarith [mul_pos S p]) c

/-- Three pairwise disjoint interiors cannot all be locally
half-planes at one point. No chart common to all owners is needed. -/
theorem no_three {R : Set Plane} {w : ℂ}
    (p : LeftGerm P x u) (q : LeftGerm Q x v) (r : LeftGerm R x w)
    (a : u ≠ 0) (b : v ≠ 0) (c : w ≠ 0)
    (d : Disjoint (interior P) (interior Q))
    (e : Disjoint (interior P) (interior R))
    (f : Disjoint (interior Q) (interior R)) : False := by
  have y : 0 < (conj u * u).re := by
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re]
    exact Complex.normSq_pos.mpr a
  obtain ⟨_,i,j⟩ := ((q _ (negative_other (p.opposed q d) b y)).and
    (r _ (negative_other (p.opposed r e) c y))).exists
  exact disjoint_left.mp f i j

end
end PolygonDissection.Research.RowGraph.Secant
end

section
-- Source: PolygonDissection/Research/RowGraph/Cotangent.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Motion

/-! # The contribution of a regular clockwise circuit

Use the common turn and side length, without fixing a coordinate
system for the host. A centre computed separately at each side is
the same at the next side. No premise about the centre is needed.
-/
namespace PolygonDissection.Research.RowGraph
open scoped Classical BigOperators ComplexConjugate Real
noncomputable section

namespace Aligned

/-- The positive counterclockwise step of a regular j-gon. -/
def step (j : ℕ) := rot (2 / (j : ℝ) * π)

/-- Cotangent of the half angle, expressed in the field of the step. -/
def slope (z : ℂ) := (1 + z.re) / z.im

theorem step_pos {j : ℕ} (h : 3 ≤ j) : 0 < (step j).im := by
  rw [step,im_rot]
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  have t : (2:ℝ) < j := by exact_mod_cast (show 2 < j by omega)
  exact mul_lt_of_lt_one_left Real.pi_pos ((div_lt_one (by positivity)).mpr t)

theorem unit_sum {z : ℂ} (h : ‖z‖ = 1) : z.re*z.re + z.im*z.im = 1 := by
  rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,h,one_pow]

theorem numerator_pos {z : ℂ} (h : ‖z‖ = 1) (ne : z.im ≠ 0) : 0 < 1 + z.re := by
  nlinarith [unit_sum h,sq_pos_of_ne_zero ne]

theorem slope_pos {j : ℕ} (h : 3 ≤ j) : 0 < slope (step j) :=
  div_pos (numerator_pos (rot_norm _) (step_pos h).ne') (step_pos h)

theorem step_mem {A : Subfield ℝ} {j : ℕ} (h : 2 / (j : ℝ) ∈ allowed A) :
    slope (step j) ∈ A :=
  A.div_mem (A.add_mem A.one_mem h.1) h.2

/-- Vector from a clockwise side's start to its centre, in the
coordinates of that side. -/
def offset (z : ℂ) (L : ℝ) : ℂ := ⟨L/2,-(slope z/2)*L⟩

theorem offset_eq {z : ℂ} (h : ‖z‖ = 1) (nz : z.im ≠ 0) (L : ℝ) :
    offset z L - offset z L * conj z = (L : ℂ) := by
  have a : slope z * z.im = 1 + z.re := div_mul_cancel₀ _ nz
  have b : slope z * (1 - z.re) = z.im := by
    apply mul_right_cancel₀ nz
    rw [mul_right_comm,a]
    nlinarith only [unit_sum h]
  apply Complex.ext <;>
    simp only [offset,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,
      Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
  · linear_combination L / 2 * a
  linear_combination -L / 2 * b

variable {A : Subfield ℝ} (l : ℝ →ₗ[A] ℝ)

theorem centered {z : ℂ} (hz : slope z ∈ A) {L : ℝ} {u p q : ℂ} (hu : ‖u‖ = 1)
    (side : q-p = (L : ℂ) * u) :
    edge l (p - (p + offset z L * u)) (q - (p + offset z L * u)) =
      -(slope z / 2 * (l L)^2) := by
  have line : (q - (p + offset z L * u)) - (p - (p + offset z L * u)) = (L : ℂ) * u := by
    rw [sub_sub_sub_cancel_right,side]
  have t : conj u * (p - (p + offset z L * u)) = -offset z L := by
    rw [sub_add_cancel_left,mul_neg,mul_left_comm,unit_cancel hu,mul_one]
  have hs : slope z / 2 ∈ A := A.div_mem hz (by simpa only [one_add_one_eq_two] using A.add_mem A.one_mem A.one_mem)
  rw [horizontal l hu line,t,Complex.neg_im]
  simp only [offset,neg_mul,neg_neg,hom l hs,sq,mul_assoc]

/-- The centre may be chosen separately on each orbit of the
permutation. It is derived from the two local edge equations. -/
theorem circuit {X : Type*} [Fintype X] (σ : Equiv.Perm X) (p : X → ℂ) {j : ℕ}
    (hj : 3 ≤ j) (ok : 2 / (j : ℝ) ∈ allowed A) {L : ℝ}
    (len : ∀ i, ‖p (σ i) - p i‖ = L)
    (turn : ∀ i, dir (p (σ (σ i)) - p (σ i)) = conj (step j) * dir (p (σ i) - p i)) :
    ∑ i, edge l (p i) (p (σ i)) = -(Fintype.card X * (slope (step j) / 2 * (l L)^2)) := by
  let u (i) := dir (p (σ i) - p i)
  let c (i) := p i + offset (step j) L * u i
  have side (i) : p (σ i) - p i = (L : ℂ) * u i := by
    rw [← len i]
    exact (norm_dir_mul _).symm
  have next (i) : u (σ i) = conj (step j) * u i := turn i
  have same (i) : c (σ i) = c i := by
    unfold c
    rw [next,eq_add_of_sub_eq' (side i),← offset_eq (z := step j) (rot_norm _)
      (step_pos hj).ne' L]
    ring
  let F (i) := form l (u i) (-c i) (p i)
  have corr (i) : form l (u i) (-c i) (p (σ i)) = F (σ i) := by
    have ht := (allowed A).neg_mem ok
    have e := change_frame l ht (u i) (-c i) (p (σ i))
    rw [neg_mul,rot_neg] at e
    rw [show F (σ i) = form l (u (σ i)) (-c (σ i)) (p (σ i)) from rfl,next,same]
    exact e.symm
  have each (i) : edge l (p i) (p (σ i)) + F (σ i) - F i = -(slope (step j) / 2 * (l L)^2) := by
    have e := centered l (step_mem ok) (norm_dir _) (side i)
    change edge l (p i - c i) (p (σ i) - c i) = _ at e
    rw [sub_eq_add_neg,sub_eq_add_neg,edge_translate] at e
    rw [← corr]
    exact e
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => each i)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Equiv.sum_comp,add_sub_cancel_right,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_neg] at sum
  exact sum

end Aligned
end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/LeafProjectedTargetStops.lean
-- import hoisted: import PolygonDissection.LeafProjectedArea
-- import hoisted: import PolygonDissection.LeafRawTargetAngles

/-! The exterior contribution is supported on genuine target corners.
In the square the scalar projection kills every such term separately. -/
namespace PolygonDissection.LeafProjectedArea

open Set ProblemStatement CommonEdgeOwners LeafRawPlacement LeafRawTargetProfile
open CellOwnerWitness CellAngularFiber LeafRigidCorners LeafAngleSupply OrientedArea
open CellProjectedAreaReadout
noncomputable section

variable {A : Type*} [Fintype A] {P : A → Set Plane}

theorem square_stop_iff (s : Raw (withExterior (square 1) P))
    (d : Occurrence s.n s.s) (he : d.1 = none) :
    trueCorner (withExterior (square 1) P d.1) (s.data.start d) ↔
      s.data.start d ∈ squareCorners := by
  classical
  let p := s.data.start d
  have hX := TargetSimpleSquare.simple_unit_square
  have hEx := exterior_data _ hX.1.isClosed
    (SimplePolygonLocal.simple_polygon_regular_closed _ hX)
  have hDis : Disjoint (square 1) (interior (withExterior (square 1) P none)) := by
    change Disjoint _ (interior ((interior (square 1))ᶜ))
    rw [hEx.1]
    exact disjoint_compl_right
  have hConv : Convex ℝ (square 1) := by
    rw [TargetSimpleSquare.square_eq_prod]
    exact (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)
  have ha := TargetActualAngle.raw_square_angle s.data s.vertices s.boundary s.exactParams
    hEx.2.2 hDis hX.1.isClosed hConv p ⟨d,rfl⟩ he
  change rawAngle s.data d = _ at ha
  have hn := flat_iff s.data s.vertices s.size s.distinct s.boundary s.intersections
    s.exactParams s.vertex_mem d
  rw [ha] at hn
  by_cases hm : p ∈ squareCorners
  · have hh := (mem_squareCorners p).mp hm
    simp only [if_pos hh] at hn
    refine ⟨fun _ => hm, fun _ => ?_⟩
    by_contra ht
    have hf := hn.mp ht
    linarith [Real.pi_pos]
  · have hh : ¬ TargetSideSupport.SquareCorner p := fun h => hm ((mem_squareCorners p).mpr h)
    simp only [if_neg hh] at hn
    have hflat := hn.mpr (by ring)
    exact ⟨fun ht => (hflat ht).elim, fun ht => (hm ht).elim⟩

theorem triangle_stop_iff (t : Raw (withExterior (triangle unitAreaSide) P))
    (d : Occurrence t.n t.s) (he : d.1 = none) :
    trueCorner (withExterior (triangle unitAreaSide) P d.1) (t.data.start d) ↔
      t.data.start d ∈ triangleCorners := by
  classical
  let p := t.data.start d
  have hX := TargetSimpleTriangle.simple_triangle _ unit_side_pos
  have hEx := exterior_data _ hX.1.isClosed
    (SimplePolygonLocal.simple_polygon_regular_closed _ hX)
  have hDis : Disjoint (triangle unitAreaSide) (interior (withExterior (triangle unitAreaSide) P none)) := by
    change Disjoint _ (interior ((interior (triangle unitAreaSide))ᶜ))
    rw [hEx.1]
    exact disjoint_compl_right
  have ha := TargetActualAngle.raw_triangle_angle t.data t.vertices _ unit_side_pos
    t.boundary t.exactParams hEx.2.2 hDis p ⟨d,rfl⟩ he
  change rawAngle t.data d = _ at ha
  have hn := flat_iff t.data t.vertices t.size t.distinct t.boundary t.intersections
    t.exactParams t.vertex_mem d
  rw [ha] at hn
  by_cases hm : p ∈ triangleCorners
  · have hh := (mem_triangleCorners p).mp hm
    simp only [if_pos hh] at hn
    refine ⟨fun _ => hm, fun _ => ?_⟩
    by_contra ht
    have hf := hn.mp ht
    linarith [Real.pi_pos]
  · have hh : ¬ ∃ i : Fin 3, p = TargetCornerOwnership.corner unitAreaSide i :=
      fun h => hm ((mem_triangleCorners p).mpr h)
    simp only [if_neg hh] at hn
    have hflat := hn.mpr (by ring)
    exact ⟨fun ht => (hflat ht).elim, fun ht => (hm ht).elim⟩

theorem square_stop_wedge_zero (s : Raw (withExterior (square 1) P))
    (K : Subfield ℝ) (ℓ : ℝ →ₗ[K] K) (h1 : ℓ 1 = 0)
    (d : Occurrence s.n s.s) (he : d.1 = none)
    (ht : trueCorner (withExterior (square 1) P d.1) (s.data.start d)) (q : Plane) :
    wedge (project K ℓ (s.data.start d)) (project K ℓ q) = 0 := by
  obtain ⟨hx,hy⟩ := (mem_squareCorners _).mp ((square_stop_iff s d he).mp ht)
  obtain hx|hx := hx <;> obtain hy|hy := hy <;> simp [project,wedge,hx,hy,h1]

end
end PolygonDissection.LeafProjectedArea

#print axioms PolygonDissection.LeafProjectedArea.triangle_stop_iff
#print axioms PolygonDissection.LeafProjectedArea.square_stop_wedge_zero
end

section
-- Source: PolygonDissection/Research/RowGraph/Conjugates.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.RowGraph.Cotangent
-- import hoisted: import Mathlib.RingTheory.RootsOfUnity.Complex
-- import hoisted: import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
-- import hoisted: import Mathlib.RingTheory.AdjoinRoot

/-! # Comparing two embeddings of a cyclotomic field

Use a pair of embeddings into the complex numbers. There is no need to
extend their action to an automorphism of the ambient complex field.
-/
namespace PolygonDissection.Research.RowGraph
open Aligned
open scoped ComplexConjugate Real Classical
noncomputable section
namespace Conjugates
open Polynomial


variable {E : Type} [Field E] {i j : E →+* ℂ}

/-- A point of the graph of two embeddings. -/
def Links (i j : E →+* ℂ) (x y : ℂ) : Prop := ∃ a, i a = x ∧ j a = y

namespace Links
variable {x y u v : ℂ}

theorem unique (a : Links i j x y) (b : Links i j x v) : y = v := by
  obtain ⟨z,eq,rfl⟩ := a
  obtain ⟨w,eq',rfl⟩ := b
  exact congrArg j (i.injective (eq.trans eq'.symm))

theorem congr (a : Links i j x y) (l : x = u) (r : y = v) : Links i j u v := l ▸ r ▸ a

theorem nat (n : ℕ) : Links i j n n := ⟨n,map_natCast i _,map_natCast j _⟩
theorem one : Links i j 1 1 := ⟨1,map_one _,map_one _⟩
theorem two : Links i j 2 2 := ⟨2,map_ofNat _ _,map_ofNat _ _⟩

theorem add (a : Links i j x y) (b : Links i j u v) : Links i j (x+u) (y+v) := by
  obtain ⟨z,rfl,rfl⟩ := a
  obtain ⟨w,rfl,rfl⟩ := b
  exact ⟨z+w,map_add _ _ _,map_add _ _ _⟩

theorem sub (a : Links i j x y) (b : Links i j u v) : Links i j (x-u) (y-v) := by
  obtain ⟨z,rfl,rfl⟩ := a
  obtain ⟨w,rfl,rfl⟩ := b
  exact ⟨z-w,map_sub _ _ _,map_sub _ _ _⟩

theorem mul (a : Links i j x y) (b : Links i j u v) : Links i j (x*u) (y*v) := by
  obtain ⟨z,rfl,rfl⟩ := a
  obtain ⟨w,rfl,rfl⟩ := b
  exact ⟨z*w,map_mul _ _ _,map_mul _ _ _⟩

theorem div (a : Links i j x y) (b : Links i j u v) : Links i j (x/u) (y/v) := by
  obtain ⟨z,rfl,rfl⟩ := a
  obtain ⟨w,rfl,rfl⟩ := b
  exact ⟨z/w,map_div₀ _ _ _,map_div₀ _ _ _⟩

theorem pow (a : Links i j x y) (n : ℕ) : Links i j (x^n) (y^n) := by
  obtain ⟨z,rfl,rfl⟩ := a
  exact ⟨z^n,map_pow _ _ _,map_pow _ _ _⟩

theorem inv (a : Links i j x y) : Links i j x⁻¹ y⁻¹ := by
  obtain ⟨z,rfl,rfl⟩ := a
  exact ⟨z⁻¹,map_inv₀ _ _,map_inv₀ _ _⟩

theorem star_unit (a : Links i j x y) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    Links i j (conj x) (conj y) :=
  a.inv.congr (Complex.inv_eq_conj hx) (Complex.inv_eq_conj hy)

end Links

/-- Real numbers with a real image under the second embedding. -/
def realImage (i j : E →+* ℂ) : Subfield ℝ :=
  ((Complex.ofRealHom.fieldRange.comap j).map i).comap Complex.ofRealHom

/-- The real numbers on which both embeddings agree. -/
def fixed (i j : E →+* ℂ) : Subfield ℝ :=
  ((i.eqLocusField j).map i).comap Complex.ofRealHom

theorem mem_real {x : ℝ} : x ∈ realImage i j ↔ ∃ y : ℝ, Links i j x y := by
  constructor
  · rintro ⟨z,⟨y,e⟩,h⟩
    exact ⟨y,z,h,e.symm⟩
  rintro ⟨y,z,h,e⟩
  exact ⟨z,⟨y,e.symm⟩,h⟩

theorem mem_fixed {x : ℝ} : x ∈ fixed i j ↔ Links i j x x := by
  constructor
  · rintro ⟨z,e,h⟩
    exact ⟨z,h,(show i z = j z from e).symm.trans h⟩
  rintro ⟨z,h,e⟩
  exact ⟨z,h.trans e.symm,h⟩

theorem step_primitive {n : ℕ} (h : 0 < n) : IsPrimitiveRoot (step n) n := by
  convert Complex.isPrimitiveRoot_exp n h.ne' using 1
  rw [step,rot,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_natCast]
  congr 1
  ring

/-- Two embeddings of the same adjoined root. -/
theorem pair {n s : ℕ} (hn : 0 < n) (hs : s.Coprime n) :
    ∃ (E : Type) (_ : Field E) (i j : E →+* ℂ), Links i j (step n) (step n ^ s) := by
  let P := cyclotomic n ℚ
  have irr : Irreducible P := cyclotomic.irreducible_rat hn
  letI : Fact (Irreducible P) := ⟨irr⟩
  letI : NeZero (n : ℚ) := ⟨by positivity⟩
  have root (z : ℂ) (h : IsPrimitiveRoot z n) : aeval z P = 0 := by
    rw [show P = _ from h.minpoly_eq_cyclotomic_of_irreducible irr,minpoly.aeval]
  have a := root _ (step_primitive hn)
  have b := root _ ((step_primitive hn).pow_of_coprime _ hs)
  have aa : P.eval₂ (algebraMap ℚ ℂ) (step n) = 0 := by simpa only [aeval_def] using a
  have bb : P.eval₂ (algebraMap ℚ ℂ) (step n ^ s) = 0 := by simpa only [aeval_def] using b
  exact ⟨AdjoinRoot P,inferInstance,AdjoinRoot.lift (algebraMap ℚ ℂ) _ aa,
    AdjoinRoot.lift (algebraMap ℚ ℂ) _ bb,AdjoinRoot.root P,AdjoinRoot.lift_root aa,
    AdjoinRoot.lift_root bb⟩

theorem step_pow (n q : ℕ) : step n ^ q = rot (2 * (q:ℝ) / n * π) := by
  rw [step,rot,← Complex.exp_nat_mul,rot]
  push_cast
  congr 1
  ring

theorem step_reduce {m q : ℕ} (hq : 0 < q) : step (m*q) ^ q = step m := by
  rw [step_pow,step,Nat.cast_mul,mul_div_mul_right _ _ (by positivity : (q:ℝ) ≠ 0)]

theorem step_mod {n : ℕ} (hn : 0 < n) (q : ℕ) : step n ^ q = step n ^ (q % n) := by
  have := pow_mod_orderOf (step n) q
  rw [(step_primitive hn).eq_orderOf.symm] at this
  exact this.symm

@[simp] theorem step_four : step 4 = Complex.I := by
  apply Complex.ext <;> simp [step,show 2/(4:ℝ) * π = π/2 by ring]

namespace Links

theorem reduce {m n s : ℕ} (a : Links i j (step n) (step n ^ s))
    (hn : 0 < n) (d : m ∣ n) : Links i j (step m) (step m ^ s) := by
  obtain ⟨q,rfl⟩ := d
  have hq := Nat.pos_of_mul_pos_left hn
  have e := step_reduce (m := m) hq
  apply (a.pow q).congr e
  rw [← pow_mul,Nat.mul_comm s,pow_mul,e]

theorem fourth {w : ℂ} (a : Links i j Complex.I w) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ Links i j Complex.I ((ε : ℂ) * Complex.I) := by
  have e : w^2 = Complex.I^2 := by
    have h : Links i j (-1) (-1) := ⟨-1,by simp,by simp⟩
    rw [Complex.I_sq]
    exact ((a.pow 2).congr Complex.I_sq rfl).unique h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with rfl|rfl
  · exact ⟨1,.inl rfl,by simpa using a⟩
  exact ⟨-1,.inr rfl,by simpa using a⟩

variable {x y : ℂ} {ε : ℝ} (a : Links i j x y) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
  (sign : ε = 1 ∨ ε = -1) (hi : Links i j Complex.I ((ε:ℂ) * Complex.I))

include a hx hy in
theorem re : Links i j x.re y.re := by
  have f (z : ℂ) : (z + conj z) / 2 = (z.re : ℂ) := by
    rw [Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  exact ((a.add (a.star_unit hx hy)).div two).congr (f x) (f y)

include a hx hy sign hi

theorem im : Links i j x.im (↑(ε * y.im) : ℂ) := by
  have f (z : ℂ) : (z - conj z) / (2 * Complex.I) = (z.im : ℂ) := by
    rw [Complex.sub_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
    apply (div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)).mpr
    ring
  apply ((a.sub (a.star_unit hx hy)).div (two.mul hi)).congr (f x)
  rcases sign with rfl|rfl <;> simp [f,div_neg]

theorem cot : Links i j (slope x) (↑(ε * slope y) : ℂ) := by
  have b := (one.add (a.re hx hy)).div (a.im hx hy sign hi)
  rcases sign with rfl|rfl <;> simpa [Aligned.slope,div_neg] using b

omit a hx hy

include sign hi in
theorem real_turn {m : ℕ} {z : ℂ} (a : Links i j (step m) z) (hz : ‖z‖ = 1) :
    2 / (m:ℝ) ∈ allowed (realImage i j) :=
  ⟨mem_real.mpr ⟨_,a.re (rot_norm _) hz⟩,mem_real.mpr ⟨_,a.im (rot_norm _) hz sign hi⟩⟩

omit sign hi in
theorem fixed_turn {m : ℕ} (a : Links i j (step m) (step m))
    (hI : Links i j Complex.I Complex.I) : 2 / (m:ℝ) ∈ allowed (fixed i j) := by
  have b := a.im (rot_norm _) (rot_norm _) (ε := 1) (.inl rfl) (by simpa using hI)
  rw [one_mul] at b
  exact ⟨mem_fixed.mpr (a.re (rot_norm _) (rot_norm _)),mem_fixed.mpr b⟩

end Links

end Conjugates
end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/CornerShift.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.RowGraph.CommonNormal

/-! # One-sided germs, their transport and the two banks of an edge -/
namespace PolygonDissection.Research.RowGraph.Secant
open ProblemStatement CellOrientation GeometricSubdivision LocalPolygonGeometry Aligned
open Set Filter
open scoped Classical Topology ComplexConjugate
noncomputable section

open CellFaceOrder LeafStraightRuns SimplePolygonLocal
variable {z : ℂ} {a b c x y p : Plane} {U : Set Plane} {l : Bool}

theorem pullback {a b : Plane} {z : ℂ} (h : z ∈ segment ℝ (coord a) (coord b)) :
    (z.re,z.im) ∈ segment ℝ a b := by
  obtain ⟨x,y,hx,hy,add,rfl⟩ := h
  exact ⟨x,y,hx,hy,add,by ext <;> simp [coord]⟩

def horizontal (z : ℂ) (x : Plane) := (z * coord x).re

theorem rising (h : 0 < (z * (coord b - coord a)).re) :
    InjOn (horizontal z) (edgeSet a b) ∧
    ∀ x ∈ edgeSet a b, horizontal z x ∈ Icc (horizontal z a) (horizontal z b) := by
  have e (t) : horizontal z (edgePoint a b t) =
      horizontal z a + t * (z * (coord b - coord a)).re := by
    simp [horizontal,coord,edgePoint]
    ring
  constructor
  · rintro _ ⟨t,_,rfl⟩ _ ⟨s,_,rfl⟩ eq
    rw [e,e,add_right_inj] at eq
    rw [mul_right_cancel₀ h.ne' eq]
  rintro _ ⟨t,⟨p,q⟩,rfl⟩
  have g := mul_le_of_le_one_left h.le q
  rw [e]
  refine ⟨le_add_of_nonneg_right (mul_nonneg p h.le),?_⟩
  rw [mul_sub,Complex.sub_re] at g ⊢
  unfold horizontal
  linarith only [g]

/-- The two consecutive sides form a graph over a single axis. -/
theorem graph (h : 0 < (z * (coord b - coord a)).re)
    (k : 0 < (z * (coord c - coord b)).re) :
    InjOn (horizontal z) (edgeSet a b ∪ edgeSet b c) := by
  obtain ⟨p,u⟩ := rising h
  obtain ⟨q,v⟩ := rising k
  have cross {x y} (hx : x ∈ edgeSet a b) (hy : y ∈ edgeSet b c)
      (e : horizontal z x = horizontal z y) : x = y := by
    have m := (u _ hx).2
    have n := (v _ hy).1
    exact (p hx (by rw [edgeSet_eq_segment]; exact right_mem_segment ..)
      (le_antisymm m (n.trans_eq e.symm))).trans
      (q (by rw [edgeSet_eq_segment]; exact left_mem_segment ..) hy (le_antisymm n (e.symm.trans_le m)))
  rintro x (hx|hx) y (hy|hy) e
  · exact p hx hy e
  · exact cross hx hy e
  · exact (cross hy hx e.symm).symm
  exact q hx hy e

/-- A small upward translation of a connected part of a graph
misses the graph. In particular both ends stay on the same side. -/
theorem slide {P S U : Set Plane} (c : IsClosed P)
    (o : IsOpen U) (conv : Convex ℝ U) (hx : x ∈ U) (hy : y ∈ U)
    (sub : U ∩ frontier P ⊆ S) (inj : InjOn (horizontal z) S)
    (path : segment ℝ x y ⊆ S) (ne : z ≠ 0) :
    ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), shift z t x ∈ interior P ↔ shift z t y ∈ interior P := by
  filter_upwards [shift_near z o hx,shift_near z o hy,self_mem_nhdsWithin] with t h k (p : 0 < t)
  let C := segment ℝ (shift z t x) (shift z t y)
  have d : Disjoint C (frontier P) := by
    apply disjoint_left.mpr
    intro w hw m
    have e : C = (shift z t) '' segment ℝ x y := by
      simp only [C,shift,add_comm _ (t • _),segment_translate_image]
    have a := sub ⟨conv.segment_subset h k hw,m⟩
    rw [e] at hw
    obtain ⟨u,r,rfl⟩ := hw
    have f : shift z t u = u := inj a (path r) (by
      simp [horizontal,coord,shift]; ring)
    have g : t • (z.im,z.re) = (0 : Plane) := add_left_cancel (f.trans (add_zero u).symm)
    have b := (smul_eq_zero.mp g).resolve_left p.ne'
    exact ne (Complex.ext (congrArg Prod.snd b) (congrArg Prod.fst b))
  rcases RegularClosedFromSectors.side_dichotomy P C c (convex_segment ..).isPreconnected d with g|g
  · exact iff_of_true (g (left_mem_segment ..)) (g (right_mem_segment ..))
  exact iff_of_false (fun u => g (left_mem_segment ..) (interior_subset u))
    (fun u => g (right_mem_segment ..) (interior_subset u))

def flank (a b : Plane) (l : Bool) : Set Plane :=
  {x | if l then 0 < signedLine a b x else signedLine a b x < 0}

/-- The region contains a germ on one prescribed side of the line. -/
def HalfGerm (U : Set Plane) (a b : Plane) (l : Bool) (p : Plane) : Prop :=
  ∀ᶠ x in nhds p, x ∈ flank a b l → x ∈ U

theorem flank_convex (a b : Plane) (l : Bool) : Convex ℝ (flank a b l) := by
  intro x i y j s t hs ht e
  have d : signedLine a b (s • x + t • y) = s * signedLine a b x + t * signedLine a b y := by
    rw [show s = 1-t by linarith]
    simp [signedLine,AffineSectorTransport.det]; ring
  simp only [flank,mem_setOf,d] at i j ⊢
  by_cases h : 0 < s
  · cases l <;> simp only [Bool.false_eq_true,if_false,if_true] at i j ⊢ <;> nlinarith
  have u : s = 0 := by linarith
  simpa [u,show t = 1 by linarith] using j

theorem moving_off_line {z : ℂ} (l : Bool) (h : 0 < (z * (coord b - coord a)).re)
    (m : signedLine a b p = 0) :
    ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), shift (if l then z else -z) t p ∈ flank a b l := by
  filter_upwards [self_mem_nhdsWithin] with t (e : 0 < t)
  cases l <;> simp only [flank,mem_setOf,Bool.false_eq_true,if_false,if_true,offset,
    m,zero_add,neg_mul,Complex.neg_re,mul_neg,neg_lt_zero]
  all_goals exact mul_pos e h

theorem moving {z : ℂ} (l : Bool) (h : 0 < (z * (coord b - coord a)).re)
    (m : p ∈ edgeSet a b) :
    ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), shift (if l then z else -z) t p ∈ flank a b l :=
  moving_off_line l h (on_line m)

theorem normal (ne : a ≠ b) : ∃ z : ℂ, 0 < (z * (coord b - coord a)).re := by
  refine ⟨conj (coord b - coord a),?_⟩
  rw [mul_comm,Complex.mul_conj,Complex.ofReal_re]
  exact Complex.normSq_pos.mpr (sub_ne_zero.mpr (coord_injective.ne ne.symm))

theorem HalfGerm.dense_on_line (h : HalfGerm U a b l p) (ne : a ≠ b) (m : signedLine a b p = 0) :
    p ∈ closure (U ∩ flank a b l) := by
  obtain ⟨z,k⟩ := normal ne
  apply mem_closure_iff.mpr
  intro N o hp
  obtain ⟨W,f,g,x⟩ := mem_nhds_iff.mp (show {x | x ∈ flank a b l → x ∈ U} ∈ nhds p from h)
  obtain ⟨t,w,n,q⟩ := ((shift_near _ g x).and
    ((shift_near _ o hp).and (moving_off_line l k m))).exists
  exact ⟨_,n,f w q,q⟩

theorem HalfGerm.dense (h : HalfGerm U a b l p) (ne : a ≠ b) (m : p ∈ edgeSet a b) :
    p ∈ closure (U ∩ flank a b l) :=
  h.dense_on_line ne (on_line m)

/-- The trace of a half-plane germ contains a neighbourhood
on the whole line, in both directions from the base point. -/
theorem HalfGerm.both_ways (h : HalfGerm U a b l p) (ne : a ≠ b) :
    ∀ᶠ x in nhds p, signedLine a b x = 0 → x ∈ closure U :=
  Eventually.mono (Eventually.eventually_nhds h) fun _ hx m =>
    closure_mono inter_subset_left (HalfGerm.dense_on_line hx ne m)

theorem HalfGerm.disjoint (h : HalfGerm U a b l p) {V : Set Plane} (k : HalfGerm V a b l p)
    (ne : a ≠ b) (m : p ∈ edgeSet a b) (d : Disjoint U V) : False :=
  (show p ∉ closure ((U ∩ V) ∩ flank a b l) by simp [disjoint_iff_inter_eq_empty.mp d])
    (HalfGerm.dense (U := U ∩ V) (l := l) ((Eventually.and h k).mono
      (fun _ t y => ⟨t.1 y,t.2 y⟩)) ne m)

theorem local_flank_line (op : IsOpen U) {r : ℝ} (pos : 0 < r)
    (line : ∀ y ∈ Metric.ball p r ∩ frontier U, signedLine a b y = 0) (l : Bool) :
    HalfGerm U a b l p ∨ HalfGerm Uᶜ a b l p := by
  let S := Metric.ball p r ∩ flank a b l
  have d : closure U ∩ S ⊆ U := by
    rintro x ⟨near,m,hx⟩
    by_contra h
    have e := line _ ⟨m,near,fun z => h (interior_subset z)⟩
    cases l <;> simp [flank,e] at hx
  by_cases g : (S ∩ U).Nonempty
  · have z := ((convex_ball p r).inter (flank_convex a b l)).isPreconnected.subset_of_closure_inter_subset op g d
    exact .inl (Eventually.mono (Metric.ball_mem_nhds p pos) (fun _ h hx => z ⟨h,hx⟩))
  exact .inr (Eventually.mono (Metric.ball_mem_nhds p pos) (fun x h hx v => g ⟨x,⟨h,hx⟩,v⟩))

theorem local_flank (op : IsOpen U) {r : ℝ} (pos : 0 < r)
    (line : Metric.ball p r ∩ frontier U ⊆ edgeSet a b) (l : Bool) :
    HalfGerm U a b l p ∨ HalfGerm Uᶜ a b l p :=
  local_flank_line op pos (fun _ h => on_line (line h)) l

/-- The colour on one side cannot change along an open edge. -/
def Bank (U : Set Plane) (a b : Plane) (l : Bool) : Prop :=
  ∀ p ∈ openSegment ℝ a b, HalfGerm U a b l p

theorem uniform_line (op : IsOpen U) (ne : a ≠ b)
    (star : ∀ p ∈ openSegment ℝ a b,
      ∃ r > 0, ∀ y ∈ Metric.ball p r ∩ frontier U, signedLine a b y = 0)
    (l : Bool) : Bank U a b l ∨ Bank Uᶜ a b l := by
  let A := {p | HalfGerm U a b l p}
  let B := {p | HalfGerm Uᶜ a b l p}
  have cover : openSegment ℝ a b ⊆ A ∪ B := by
    intro p m
    obtain ⟨r,h,g⟩ := star p m
    exact local_flank_line op h g l
  by_cases first : (openSegment ℝ a b ∩ A).Nonempty
  · left
    intro p hp
    refine (cover hp).resolve_right fun k => ?_
    obtain ⟨x,hx,i,j⟩ := (convex_openSegment a b : Convex ℝ _).isPreconnected A B
      isOpen_setOf_eventually_nhds isOpen_setOf_eventually_nhds cover first ⟨p,hp,k⟩
    exact HalfGerm.disjoint i j ne (edgeSet_eq_segment .. ▸ openSegment_subset_segment ℝ a b hx)
      disjoint_compl_right
  exact .inr fun p m => (cover m).resolve_left fun k => first ⟨p,m,k⟩

theorem uniform (op : IsOpen U) (ne : a ≠ b)
    (star : ∀ p ∈ openSegment ℝ a b, ∃ r > 0, Metric.ball p r ∩ frontier U ⊆ edgeSet a b)
    (l : Bool) : Bank U a b l ∨ Bank Uᶜ a b l := by
  apply uniform_line op ne _ l
  intro p m
  obtain ⟨r,pos,h⟩ := star p m
  exact ⟨r,pos,fun _ y => on_line (h y)⟩

/-- The two one-sided traces also decide membership on the line. -/
theorem HalfGerm.sideAt {P : Set Plane} (u : HalfGerm (interior P) a b l p)
    (v : HalfGerm (interior P)ᶜ a b (!l) p) (ne : a ≠ b) : SideAt P a b p l := by
  obtain ⟨S,t,o,m⟩ := mem_nhds_iff.mp (Eventually.and u (Eventually.and v (v.both_ways ne)))
  refine ⟨S,o,m,fun y h => ⟨fun i => ?_,(t h).1⟩⟩
  have d := (t h).2
  have nz : signedLine a b y ≠ 0 := fun eq =>
    (closure_minimal (Subset.refl _) isOpen_interior.isClosed_compl (d.2 eq)) i
  have z : y ∉ flank a b (!l) := fun e => d.1 e i
  cases l <;> simp [flank] at z ⊢ <;> exact z.lt_of_ne (by first | exact nz | exact nz.symm)

theorem inside_point (t : ℝ) (h : 0 < t) (k : t < 1) :
    edgePoint a b t ∈ openSegment ℝ a b := by
  rw [openSegment_eq_image]
  exact ⟨t,⟨h,k⟩,by ext <;> simp [edgePoint] <;> ring⟩

theorem Bank.limit (h : Bank U a b l) (ne : a ≠ b) :
    segment ℝ a b ⊆ closure U := by
  rw [← closure_openSegment]
  exact closure_minimal (fun p m => closure_mono inter_subset_left
    ((h p m).dense ne (edgeSet_eq_segment .. ▸ openSegment_subset_segment ℝ a b m)))
    isClosed_closure

theorem Bank.conflict {V} (u : Bank U a b l) (v : Bank V a b l)
    (ne : a ≠ b) (d : Disjoint U V) : False := by
  obtain ⟨p,m⟩ := (show (openSegment ℝ a b).Nonempty from
    ⟨_,⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩⟩)
  exact (u p m).disjoint (v p m) ne (edgeSet_eq_segment .. ▸ openSegment_subset_segment ℝ a b m) d

theorem HalfGerm.approach {z : ℂ} {x : Plane} (h : HalfGerm U a b l x)
    (d : 0 < (z * (coord b - coord a)).re) (m : x ∈ segment ℝ a b) :
    ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), shift (if l then z else -z) t x ∈ interior U := by
  have o : IsOpen (flank a b l) := by
    have t : Continuous (signedLine a b) := by unfold signedLine AffineSectorTransport.det; fun_prop
    cases l
    · exact isOpen_lt t continuous_const
    exact isOpen_lt continuous_const t
  let W := {y | HalfGerm U a b l y}
  have k : IsOpen W := isOpen_setOf_eventually_nhds
  filter_upwards [shift_near _ k (show x ∈ W from h), moving l d
    (show x ∈ edgeSet a b by rwa [edgeSet_eq_segment])] with t a b
  exact mem_interior_iff_mem_nhds.mpr (Eventually.mp (o.mem_nhds b) a)

/-- Rephrase the neighbourhood predicate on each side of the edge. -/
theorem side_bank (l : Bool) {P : Set Plane} {s : Bool}
    (side : ∀ t, 0 < t → t < 1 → SideAt P a b (edgePoint a b t) s) :
    Bank (if s = l then interior P else (interior P)ᶜ) a b l := by
  intro p m
  rw [openSegment_eq_image] at m
  obtain ⟨t,⟨h,g⟩,rfl⟩ := m
  try dsimp only
  rw [show (1-t) • a + t • b = edgePoint a b t by ext <;> simp [edgePoint] <;> ring]
  obtain ⟨V,o,x,k⟩ := side _ h g
  filter_upwards [o.mem_nhds x] with y hy
  have i := k y hy
  intro m
  cases l <;> cases s <;> simp [flank,i] at m ⊢ <;> first | exact m | exact m.le

theorem Bank.mono {V : Set Plane} (h : Bank U a b l) (sub : U ⊆ V) : Bank V a b l := by
  intro z m
  filter_upwards [h z m] with x hx
  exact fun k => sub (hx k)

end
end PolygonDissection.Research.RowGraph.Secant
end

section
-- Source: PolygonDissection/LeafProjectedTriangleArea.lean
-- import hoisted: import PolygonDissection.LeafProjectedTargetStops
-- import hoisted: import PolygonDissection.LeafTruePermutation

/-! Exterior triangle nonzero area uses the three corner points and
nonreturn of each actual true run. No clockwise reindexing is needed. -/
namespace PolygonDissection.LeafProjectedArea

open Set ProblemStatement CommonEdgeOwners TargetCornerOwnership LeafRawPlacement LeafRawTargetProfile
open CellOwnerWitness CellKernelCount LeafCornerOccurrences LeafTrueRuns LeafTruePermutation
open OrientedArea
open scoped BigOperators
noncomputable section

variable {A : Type*} [Fintype A] {P : A → Set Plane}
variable (t : Raw (withExterior (triangle unitAreaSide) P))

abbrev Exterior := {d : Corner t.data // d.val.1 = none}

def exteriorDart (i : Fin 3) : Exterior t :=
  let hm := (mem_triangleCorners _).mpr ⟨i,rfl⟩
  let e := (triangle_corner_raw t _ hm).2
  let d := e.choose
  ⟨⟨d,(triangle_stop_iff t d e.choose_spec.2).mpr (e.choose_spec.1.symm ▸ hm)⟩,
    e.choose_spec.2⟩

theorem exteriorDart_start (i : Fin 3) :
    t.data.start (exteriorDart t i).val.val = corner unitAreaSide i :=
  ((triangle_corner_raw t _ ((mem_triangleCorners _).mpr ⟨i,rfl⟩)).2).choose_spec.1

def exteriorNumbering : Fin 3 ≃ Exterior t := Equiv.ofBijective (exteriorDart t) ⟨by
  intro i j h
  apply triangle_corner_injective
  rw [← exteriorDart_start t i,h,exteriorDart_start]
, by
  intro d
  obtain ⟨i,hi⟩ := (mem_triangleCorners _).mp
    ((triangle_stop_iff t d.val.val d.property).mp d.val.property)
  refine ⟨i,Subtype.ext (Subtype.ext ?_)⟩
  exact same_start_owner t.data _ _ ((exteriorDart_start t i).trans hi.symm)
    ((exteriorDart t i).property.trans d.property.symm)⟩

def exteriorNext (d : Exterior t) : Exterior t :=
  ⟨nextTrue t.data d.val,(nextTrue_owner t.data d.val).trans d.property⟩

def exteriorPerm : Equiv.Perm (Exterior t) :=
  let inj : Function.Injective (exteriorNext t) := fun _ _ h =>
    Subtype.ext (nextTrue_injective t.data (congrArg Subtype.val h))
  Equiv.ofBijective (exteriorNext t) ⟨inj, Finite.surjective_of_injective inj⟩

theorem exteriorNext_ne (d : Exterior t) : exteriorNext t d ≠ d := by
  intro he
  have hp := congrArg (fun e : Exterior t => t.data.start e.val.val) he
  change t.data.start (nextTrue t.data d.val).val = t.data.start d.val.val at hp
  rw [nextTrue_point] at hp
  exact LeafTrueRunSegments.trueRun_nonreturn t.data t.vertices t.size t.distinct t.boundary
    t.intersections t.exactParams t.vertex_mem (trueRun_spec t.data d.val).1 hp.symm

theorem triangle_exterior_sum_ne_zero {F : Type*} [Field F] [Fintype (Exterior t)]
    (proj : Plane → Point F) (hzero : proj (corner unitAreaSide 0) = (0,0))
    (hdet : wedge (proj (corner unitAreaSide 1)) (proj (corner unitAreaSide 2)) ≠ 0) :
    (∑ d : Exterior t, wedge (proj (t.data.start d.val.val))
      (proj (t.data.start (nextTrue t.data d.val).val))) ≠ 0 := by
  let e := exteriorNumbering t
  let g := exteriorPerm t
  let perm := e.trans (g.trans e.symm)
  have hmap (i : Fin 3) : e (perm i) = exteriorNext t (e i) := by
    change e (e.symm (g (e i))) = g (e i)
    rw [Equiv.apply_symm_apply]
  have hfix (i : Fin 3) : perm i ≠ i := by
    intro hi
    exact exteriorNext_ne t _ ((hmap i).symm.trans (congrArg e hi))
  have hp (i : Fin 3) : t.data.start (e i).val.val = corner unitAreaSide i :=
    exteriorDart_start t i
  have hn (i : Fin 3) :
      t.data.start (nextTrue t.data (e i).val).val = corner unitAreaSide (perm i) :=
    (congrArg (fun d : Exterior t => t.data.start d.val.val) (hmap i).symm).trans (hp (perm i))
  rw [← Equiv.sum_comp e
    (fun d : Exterior t => wedge (proj (t.data.start d.val.val))
      (proj (t.data.start (nextTrue t.data d.val).val)))]
  simpa only [hp,hn] using three_stop_sum_ne_zero perm hfix
    (fun i => proj (corner unitAreaSide i)) hzero hdet

/-- The scalar descent that sends the side length to one supplies
the determinant premise from the smaller field's square root of 3. -/
theorem triangle_projected_exterior_ne_zero [Fintype (Exterior t)]
    (K : Subfield ℝ) (ℓ : ℝ →ₗ[K] K) (u : K) (hu : (u : ℝ) = Real.sqrt 3)
    (hside : ℓ unitAreaSide = 1) :
    (∑ d : Exterior t, wedge (project K ℓ (t.data.start d.val.val))
      (project K ℓ (t.data.start (nextTrue t.data d.val).val))) ≠ 0 := by
  apply triangle_exterior_sum_ne_zero t (project K ℓ)
  · simp [project,corner]
  have hc (x : K) : ℓ ((x : ℝ) * unitAreaSide) = x := by
    change ℓ (x • unitAreaSide) = x
    rw [map_smul, hside, smul_eq_mul, mul_one]
  have htwo : ((2 : K) : ℝ) = 2 := map_natCast K.subtype 2
  have hy : Real.sqrt 3 * unitAreaSide / 2 = ((u/2 : K) : ℝ) * unitAreaSide := by
    rw [Subfield.coe_div, htwo, hu]
    ring
  have hproj : ℓ (Real.sqrt 3 * unitAreaSide / 2) = u/2 := by rw [hy,hc]
  have hu0 : u ≠ 0 := by
    intro h
    have hf : (u : ℝ) = 0 := by simp [h]
    rw [hu] at hf
    exact (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne' hf
  have hdet : u/2 ≠ 0 := div_ne_zero hu0 (by norm_num)
  simpa [project,wedge,corner,hside,hproj] using hdet

end
end PolygonDissection.LeafProjectedArea

#print axioms PolygonDissection.LeafProjectedArea.triangle_exterior_sum_ne_zero
#print axioms PolygonDissection.LeafProjectedArea.triangle_projected_exterior_ne_zero
end

section
-- Source: PolygonDissection/Research/EndpointGeometry/Corners.lean
-- import hoisted: import PolygonDissection.Research.EndpointGeometry.Join
-- import hoisted: import PolygonDissection.LeafProjectedTargetStops

/-! # Fixed flags over the corners of the host -/
namespace PolygonDissection.Research.EndpointGeometry
open Set ProblemStatement CommonEdgeOwners LeafRawPlacement LeafCornerOccurrences CellOwnerWitness
open LeafPairTransport LeafRawTargetProfile LeafProjectedArea CellKernelCount
noncomputable section
variable {A : Type*} [Fintype A] {Q : Option A → Set Plane} (w : Raw Q)

structure CornerProfile (C : Finset Plane) : Prop where
  stop : ∀ d, d.1 = none → (IsCorner w d ↔ w.data.start d ∈ C)
  cover : ∀ p ∈ C, ∃ d, w.data.start d = p ∧ d.1 = none

def outsideLabel {C : Finset Plane} (c : CornerProfile w C) (e : Outside w) : ↥C × Bool :=
  let a := (atCorner w e.val).1
  (⟨foot w e.val, corner_foot w e.val ▸ (c.stop a.val ((corner_owner w e.val).trans e.property)).mp a.property⟩,
    (atCorner w e.val).2)

theorem outsideLabel_bijective {C : Finset Plane} (c : CornerProfile w C) :
    Function.Bijective (outsideLabel w c) := by
  constructor
  · intro e f eq
    apply Subtype.ext
    apply (atCorner w).injective
    have bits := congrArg (fun z : ↥C × Bool => z.2) eq
    refine Prod.ext ?_ bits
    apply Subtype.ext
    apply LeafRawBridge.raw_owner_start_injective
    · exact ((corner_owner w e.val).trans e.property).trans ((corner_owner w f.val).trans f.property).symm
    · exact (corner_foot w e.val).trans
        ((congrArg (fun z : ↥C × Bool => z.1.val) eq).trans (corner_foot w f.val).symm)
  · rintro ⟨⟨p,hp⟩,b⟩
    obtain ⟨d,hs,he⟩ := c.cover p hp
    let a : Corner w.data := ⟨d,(c.stop d he).mpr (hs ▸ hp)⟩
    let f := (atCorner w).symm (a,b)
    have hf : atCorner w f = (a,b) := (atCorner w).apply_symm_apply _
    have ext : Exterior w f := by rw [Exterior,← corner_owner,hf]; exact he
    have bits := congrArg (fun z : Corner w.data × Bool => z.2) hf
    refine ⟨⟨f,ext⟩,Prod.ext (Subtype.ext ?_) bits⟩
    change foot w f = p
    rw [← corner_foot,hf]; exact hs

/-- The two labels are the incoming and outgoing exterior incidences. Their
real partners may belong to different pieces at the same physical corner. -/
def fixedLabels (h : RayUnique w) {C : Finset Plane} (c : CornerProfile w C) :
    Leaf (localJoin w h) ≃ ↥C × Bool :=
  (fixedEquivExterior w h).trans (Equiv.ofBijective _ (outsideLabel_bijective w c))

theorem fixedLabels_point (h : RayUnique w) {C : Finset Plane} (c : CornerProfile w C)
    (d : Leaf (localJoin w h)) : ((fixedLabels w h c d).1 : Plane) = foot w d.val.val :=
  fixedEquiv_foot w h d

/-- The actual fibre over one specified physical corner has two elements. -/
def fixedAtEquiv (h : RayUnique w) {C : Finset Plane} (c : CornerProfile w C) (p : ↥C) :
    {x : Leaf (localJoin w h) // foot w x.val.val = p.val} ≃ Bool := by
  let L := fixedLabels w h c
  refine { toFun := fun d => (L d.val).2
           invFun := fun b => ⟨L.symm (p,b),?_⟩
           left_inv := ?_
           right_inv := ?_ }
  · exact (fixedLabels_point w h c _).symm.trans
      (congrArg (fun z : ↥C × Bool => z.1.val) (L.apply_symm_apply (p,b)))
  · intro d
    apply Subtype.ext
    apply L.injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (Subtype.ext (d.property.symm.trans (fixedLabels_point w h c d.val).symm)) rfl
  · intro b
    exact congrArg (fun z : ↥C × Bool => z.2) (L.apply_symm_apply (p,b))

variable {P : A → Set Plane}
theorem triangle_profile (t : Raw (withExterior (triangle unitAreaSide) P)) :
    CornerProfile t triangleCorners :=
  ⟨triangle_stop_iff t, fun p hp => (triangle_corner_raw t p hp).2⟩

theorem square_profile (s : Raw (withExterior (square 1) P)) :
    CornerProfile s squareCorners :=
  ⟨square_stop_iff s, fun p hp => (square_corner_raw s p hp).2⟩

end
end PolygonDissection.Research.EndpointGeometry
end

section
-- Source: PolygonDissection/Research/RowGraph/AngularGerm.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.CornerShift
-- import hoisted: import PolygonDissection.CellAngularCircle

/-! # Local angular sectors at a boundary point

Only one oriented radial edge and local containment of the frontier
in two segments are needed. The region need not be closed, convex,
regular or bounded. Neither edge needs to be maximal.
-/
namespace PolygonDissection.Research.RowGraph.Secant
open CellAngularCircle CellOrientation EndpointGeometry GeometricSubdivision
open DirectedAngle ProblemStatement LocalPolygonGeometry Set Filter Aligned
open scoped Classical Topology Real
noncomputable section

variable {P : Set Plane} {p a b z : Plane} {u : ℂ} {r t : ℝ}

theorem radial_vector (p : Plane) (u : ℂ) (r t : ℝ) :
    vector p (circlePoint p u r t) = (r:ℂ) * Complex.exp (((u.arg + t : ℝ) : ℂ)*Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;> simp only [circlePoint,vector,add_sub_cancel_left,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_mul,add_zero,zero_add,sub_zero]

theorem radial_phase (p : Plane) (u : ℂ) (pos : 0 < r) (t : ℝ) :
    vector p (circlePoint p u r t) ≠ 0 ∧
    (turn u (vector p (circlePoint p u r t)) : Real.Angle) = (t : Real.Angle) := by
  rw [radial_vector]
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr pos.ne') (Complex.exp_ne_zero _),?_⟩
  have e := Complex.arg_mul_cos_add_sin_mul_I_coe_angle pos ((u.arg + t : ℝ) : Real.Angle)
  simp only [Real.Angle.cos_coe,Real.Angle.sin_coe] at e
  rw [turn_coe,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,e,Real.Angle.coe_add]
  abel

theorem radial_turn (p : Plane) (u : ℂ) (pos : 0 < r) (h : t ∈ Ico 0 (2*π)) :
    vector p (circlePoint p u r t) ≠ 0 ∧ turn u (vector p (circlePoint p u r t)) = t := by
  obtain ⟨q,e⟩ := radial_phase p u pos t
  exact ⟨q,eq_of_phase (turn_range ..) h e⟩

theorem ray_turn (ne : vector p z ≠ 0) (m : z ∈ edgeSet p a) :
    turn u (vector p z) = turn u (vector p a) := by
  obtain ⟨s,hs,rfl⟩ := m
  rw [vector_edgePoint] at ne ⊢
  have pos : 0 < s := hs.1.lt_of_ne (by rintro e; simp [← e] at ne)
  simp only [turn,Complex.arg_real_mul _ pos]

theorem radial_start (pa : p ≠ a) (r : ℝ) :
    circlePoint p (vector p a) r 0 = edgePoint p a (r / ‖vector p a‖) := by
  apply vector_inj p
  rw [radial_vector,vector_edgePoint,add_zero,Complex.ofReal_div]
  conv_rhs => rhs; rw [← Complex.norm_mul_exp_arg_mul_I (vector p a)]
  rw [← mul_assoc,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (vector_ne pa)))]

theorem radial_follow (p : Plane) (u v : ℂ) (r t : ℝ) :
    circlePoint p u r (turn u v + t) = circlePoint p v r t := by
  have e : ((u.arg + (turn u v + t) : ℝ) : Real.Angle) = ((v.arg + t : ℝ) : Real.Angle) := by
    rw [← add_assoc,Real.Angle.coe_add,turn_phase_add,Real.Angle.coe_add]
  have x := congrArg Real.Angle.cos e
  have y := congrArg Real.Angle.sin e
  simp only [Real.Angle.cos_coe,Real.Angle.sin_coe] at x y
  rw [circlePoint,circlePoint,x,y]

theorem radial_finish (p : Plane) (u v : ℂ) (r : ℝ) :
    circlePoint p u r (turn u v) = circlePoint p v r 0 := by
  simpa using radial_follow p u v r 0

/-- Both banks supply angular germs, with opposite senses of rotation.
Choose the radius first, then the angle. There is no assumption on
the rest of the boundary or on the second edge of the sector. -/
theorem Bank.sweep {l : Bool} (bank : Bank P p a l) (pa : p ≠ a) :
    ∀ᶠ r in nhdsWithin (0:ℝ) (Ioi 0), ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0),
      circlePoint p (vector p a) r (if l then t else -t) ∈ P := by
  let u := vector p a
  have un : 0 < ‖u‖ := norm_pos_iff.mpr (vector_ne pa)
  filter_upwards [Ioo_mem_nhdsGT un] with r ⟨hr,short⟩
  have d := bank _ (inside_point _ (div_pos hr un) ((div_lt_one un).mpr short))
  unfold HalfGerm at d
  rw [← radial_start pa] at d
  have c : Continuous (fun t => circlePoint p u r (if l then t else -t)) := by
    cases l
    · exact (circle_continuous ..).comp continuous_neg
    exact circle_continuous ..
  have e := c.continuousWithinAt (x := 0) (s := Ioi 0)
  have m := e.eventually (p := fun z => z ∈ flank p a l → z ∈ P) (by simpa using d)
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos,m] with t ⟨ht,k⟩ i
  let s := if l then t else -t
  have y : signedLine p a (circlePoint p u r s) =
      ‖u‖ * ‖vector p (circlePoint p u r s)‖ * Real.sin s := by
    rw [← show Real.sin (turn u (vector p (circlePoint p u r s))) = Real.sin s
      from congrArg Real.Angle.sin (radial_phase p u hr s).2,turn_det]
    rfl
  apply i
  have pos := mul_pos (mul_pos un (norm_pos_iff.mpr (radial_phase p u hr s).1))
    (Real.sin_pos_of_pos_of_lt_pi ht k)
  change if l then 0 < signedLine p a (circlePoint p u r s) else signedLine p a (circlePoint p u r s) < 0
  rw [y]
  cases l <;> simpa [s] using pos

/-- At each sufficiently small radius the whole open counterclockwise
arc, including the reflex case, lies inside. -/
theorem sector_germ (pa : p ≠ a)
    (near : ∀ᶠ z in nhds p, z ∈ frontier P → z ∈ edgeSet p a ∨ z ∈ edgeSet p b)
    (left : Bank P p a true) :
    ∀ᶠ r in nhdsWithin (0:ℝ) (Ioi 0),
      ∀ t, 0 < t → t < turn (vector p a) (vector p b) →
        circlePoint p (vector p a) r t ∈ interior P := by
  let u := vector p a
  let δ := turn u (vector p b)
  obtain ⟨η,e,ball⟩ := Metric.mem_nhds_iff.mp near
  filter_upwards [Ioo_mem_nhdsGT e,left.sweep pa] with r ⟨hr,small⟩ d
  intro t ht lt
  let γ := circlePoint p u r
  have key (s : ℝ) (h : s ∈ Ioo 0 δ) :=
    radial_turn p u hr (t := s) ⟨h.1.le,h.2.trans (turn_range _ _).2⟩
  have front (s : ℝ) (j : s ∈ Ioo 0 δ) : γ s ∉ frontier P := by
    intro f
    obtain ⟨ne,eq⟩ := key s j
    rcases ball (Metric.mem_ball.mpr ((circle_dist_le p u r s hr).trans_lt small)) f with l|l
    · exact j.1.ne (((turn_zero_iff u u).mpr rfl).symm.trans ((ray_turn ne l).symm.trans eq))
    exact j.2.ne (eq.symm.trans (ray_turn ne l))
  obtain ⟨s,j,i⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (show 0 < δ from ht.trans lt))).and d).exists
  have inside : γ s ∈ interior P := by
    by_contra no
    exact front s j ⟨subset_closure i,no⟩
  have arc := isPreconnected_Ioo.image (s := Ioo 0 δ) γ (circle_continuous ..).continuousOn
  refine arc.subset_of_closure_inter_subset isOpen_interior
    ⟨_,⟨s,j,rfl⟩,inside⟩ ?_ ⟨t,⟨ht,lt⟩,rfl⟩
  rintro z ⟨cl,⟨y,hy,rfl⟩⟩
  by_contra no
  exact front y hy ⟨closure_mono interior_subset cl,no⟩

/-- The corresponding side on the other segment cannot be occupied
by a disjoint set. Only the frontier of the first set is constrained. -/
theorem sector_exit {Q : Set Plane} (d : Disjoint P Q) (pa : p ≠ a) (pb : p ≠ b)
    (meet : ∀ x ∈ edgeSet p a, x ∈ edgeSet p b → x = p)
    (near : ∀ᶠ z in nhds p, z ∈ frontier P → z ∈ edgeSet p a ∨ z ∈ edgeSet p b)
    (start : Bank P p a true) (stop : Bank Q p b false) : False := by
  let u := vector p a
  let v := vector p b
  let δ := turn u v
  have ua : 0 < ‖u‖ := norm_pos_iff.mpr (vector_ne pa)
  have vb : 0 < ‖v‖ := norm_pos_iff.mpr (vector_ne pb)
  obtain ⟨r,⟨inside,leave⟩,⟨hr,x⟩,_,y⟩ := (((sector_germ pa near start).and (stop.sweep pb)).and
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT ua)).and
      (eventually_mem_set.mpr (Ioo_mem_nhdsGT vb)))).exists
  let γ := circlePoint p u r
  have last : γ δ = edgePoint p b (r / ‖v‖) :=
    (radial_finish p u v r).trans (radial_start pb r)
  have pos : 0 < δ := by
    refine (turn_range _ _).1.lt_of_ne fun e => ?_
    have a' : γ 0 ∈ edgeSet p a :=
      ⟨_,⟨(div_pos hr ua).le,((div_lt_one ua).mpr x).le⟩,(radial_start pa r).symm⟩
    have b' : γ δ ∈ edgeSet p b := ⟨_,⟨(div_pos hr vb).le,((div_lt_one vb).mpr y).le⟩,last.symm⟩
    apply (radial_turn p u hr (turn_range u u)).1
    rw [(turn_zero_iff u u).mpr rfl,show circlePoint p u r 0 = p from meet _ a' (e.symm ▸ b')]
    exact sub_self (coord p)
  obtain ⟨s,⟨h,k⟩,q⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT pos)).and leave).exists
  have i := inside (δ + -s) (by linarith) (by change _ < δ;linarith)
  rw [radial_follow] at i
  exact disjoint_left.mp d (interior_subset i) q

theorem Bank.reverse {l : Bool} (h : Bank P a b l) : Bank P b a (!l) := by
  intro z m
  rw [openSegment_symm] at m
  filter_upwards [h z m] with x hx
  intro k
  apply hx
  cases l <;> simpa [flank,signedLine_reverse a b] using k

/-- A chamber cannot change sides at a vertex of valence two.
The corner may point either way, or be flat. -/
theorem Bank.pass {U : Set Plane} {l : Bool} {c : Plane} (ab : a ≠ b) (cb : c ≠ b)
    (meet : ∀ x ∈ edgeSet a b, x ∈ edgeSet b c → x = b)
    {r : ℝ} (pos : 0 < r)
    (local' : Metric.ball b r ∩ frontier U ⊆ edgeSet a b ∪ edgeSet b c)
    (first : Bank U a b l) (second : Bank Uᶜ b c l) : False := by
  have e : edgeSet a b = edgeSet b a := by
    rw [SimplePolygonLocal.edgeSet_eq_segment, SimplePolygonLocal.edgeSet_eq_segment,segment_symm]
  rw [e] at meet local'
  have g : ∀ᶠ x in nhds b, x ∈ frontier U → x ∈ edgeSet b a ∨ x ∈ edgeSet b c :=
    Eventually.mono (Metric.ball_mem_nhds _ pos) fun _ m f => local' ⟨m,f⟩
  cases l
  · exact sector_exit disjoint_compl_right ab.symm cb.symm meet g first.reverse second
  apply sector_exit disjoint_compl_left cb.symm ab.symm (fun _ i j => meet _ j i) _ second first.reverse
  rw [frontier_compl]
  exact g.mono fun _ h f => (h f).symm

variable {c : Plane}

/-- The two edge germs agree. The argument works for flat and reflex corners. -/
theorem agree {P : Set Plane} {s t : Bool}
    (ab : a ≠ b) (cb : c ≠ b)
    (meet : ∀ x ∈ edgeSet a b, x ∈ edgeSet b c → x = b)
    {r : ℝ} (pos : 0 < r)
    (local' : Metric.ball b r ∩ frontier P ⊆ edgeSet a b ∪ edgeSet b c)
    (f : ∀ u, 0 < u → u < 1 → SideAt P a b (edgePoint a b u) s)
    (g : ∀ u, 0 < u → u < 1 → SideAt P b c (edgePoint b c u) t) : s = t := by
  by_contra h
  have first := side_bank s f
  have second := side_bank s g
  rw [if_pos rfl] at first
  rw [if_neg (Ne.symm h)] at second
  exact first.pass ab cb meet pos
    ((inter_subset_inter Subset.rfl frontier_interior_subset).trans local') second

end
end PolygonDissection.Research.RowGraph.Secant
end

section
-- Source: PolygonDissection/Research/RowGraph/SideTrace.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.CornerShift
-- import hoisted: import PolygonDissection.LeafAngleSupply

/-! # The inside of a straight boundary chain
The whole open segment inherits the inside at any one sample. The
two applications are a subdivided cell and a maximal true edge. -/
namespace PolygonDissection.Research.RowGraph.Secant
open ProblemStatement GeometricSubdivision LocalPolygonGeometry CellOrientation
open CellOwnerWitness DirectedCells CellIncidence CellEdgeGraph LeafRigidCorners
open LeafTrueRunSegments SimplePolygonLocal Set Filter
open scoped Classical Topology

variable {P : Set Plane} {a b c d p q x : Plane} {l : Bool}

theorem on_same_line (i : x ∈ edgeSet a b) (j : p ∈ edgeSet a b) (d : x ≠ p) :
    signedLine x p q = 0 ↔ signedLine a b q = 0 := by
  obtain ⟨t,_,rfl⟩ := i
  obtain ⟨s,_,rfl⟩ := j
  rw [signedLine_subsegment,mul_eq_zero,or_iff_right
    (sub_ne_zero.mpr (fun h => d (congrArg (edgePoint a b) h.symm)))]

theorem straight_line (ab : a ≠ b) (sub : segment ℝ a b ⊆ frontier P)
    (m : x ∈ openSegment ℝ a b) (flat : locallyStraight P x) :
    ∃ r > 0, ∀ y ∈ Metric.ball x r ∩ frontier (interior P), signedLine a b y = 0 := by
  obtain ⟨U,o,h,c,d,_,_,e⟩ := flat
  obtain ⟨r,t,u⟩ := Metric.isOpen_iff.mp o _ h
  have support {y} (hy : y ∈ U) (f : y ∈ frontier P) : y ∈ edgeSet c d :=
    (edgeSet_eq_segment ..).symm ▸ (show y ∈ segment ℝ c d ∩ U from e ▸ ⟨f,hy⟩).1
  have a' := openSegment_subset_segment ℝ a b m
  obtain ⟨z,v,b'⟩ := mem_closure_iff.mp
    (show x ∈ closure (openSegment ℝ x a) by rw [closure_openSegment];exact left_mem_segment ..)
    U o h
  have g := (convex_segment a b : Convex ℝ _).openSegment_subset a' (left_mem_segment ..) b'
  have ne : x ≠ z := by
    rintro rfl
    rw [left_mem_openSegment_iff] at b'
    exact ab (left_mem_openSegment_iff.mp (b' ▸ m))
  refine ⟨r,t,fun y k => ?_⟩
  rw [← on_same_line (edgeSet_eq_segment .. ▸ a') (edgeSet_eq_segment .. ▸ g) ne,
    on_same_line (support h (sub a')) (support v (sub g)) ne]
  exact on_line (support (u k.1) (frontier_interior_subset k.2))

theorem along_segment (ab : a ≠ b) (sub : segment ℝ a b ⊆ frontier P)
    (ends : ∀ x ∈ segment ℝ a b, trueCorner P x → x = a ∨ x = b)
    (m : p ∈ openSegment ℝ a b) (seed : SideAt P a b p l)
    (q) (n : q ∈ openSegment ℝ a b) : SideAt P a b q l := by
  have step (y) (g : y ∈ openSegment ℝ a b) := straight_line ab sub g (P := P)
    (by
      by_contra no
      have y' := openSegment_subset_segment ℝ a b g
      rcases ends y y' ⟨sub y',no⟩ with rfl|rfl
      · exact ab (left_mem_openSegment_iff.mp g)
      exact ab (right_mem_openSegment_iff.mp g))
  obtain ⟨W,o,h,k⟩ := seed
  have first : HalfGerm (interior P) a b l p := Eventually.mono (o.mem_nhds h) (fun x y => (k x y).mpr)
  have second : HalfGerm (interior P)ᶜ a b (!l) p := by
    filter_upwards [o.mem_nhds h] with x y i t
    have z := (k x y).mp t
    cases l <;> simp [flank] at i z <;> exact lt_asymm i z
  have e : p ∈ edgeSet a b := (edgeSet_eq_segment ..).symm ▸ openSegment_subset_segment ℝ a b m
  exact HalfGerm.sideAt
    (((uniform_line isOpen_interior ab step l).resolve_right fun bad =>
      first.disjoint (bad p m) ab e disjoint_compl_right) q n)
    (((uniform_line isOpen_interior ab step (!l)).resolve_left fun bad =>
      second.disjoint (bad p m) ab e disjoint_compl_left) q n) ab

variable {I : Type*} [Fintype I] {n : I → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
  (D : Data n v s Q) (V : Finset Plane)
  (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
  (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
  (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
    (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
    (x = v i l ∨ x = v i (ProblemStatement.next l)))
  (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
    edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
  (mem : ∀ i k, v i k ∈ V)

include hn hv hb hs hex mem in
theorem cell_left (a : Occurrence n s) (t : ℝ) (m : 0 < t) (u : t < 1) :
    SideAt (Q a.1) (D.start a) (D.finish a) (edgePoint (D.start a) (D.finish a) t) true := by
  refine along_segment (a := D.start a) (b := D.finish a) (D.nondegenerate _ _) ?_ ?_
    (inside_point (1/2) (by norm_num) (by norm_num))
    (D.left_germ a.1 a.2) _ (inside_point _ m u)
  · rw [← edgeSet_eq_segment,← occurrence_support D]
    exact cell_boundary V hb hex a
  rw [← edgeSet_eq_segment]
  exact raw_trueCorner_endpoint D V hn hv hb hs hex mem a

end PolygonDissection.Research.RowGraph.Secant
end

section
-- Source: PolygonDissection/Research/RowGraph/SignTransfer.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Conjugates
-- import hoisted: import PolygonDissection.Research.RowGraph.Conductor

/-! # Separating the side ratio by signs of conjugates

Keep a real number when its image by the second embedding is still
real. The cotangents transform with one common sign, coming from i.
After a square the side ratio cannot account for opposite signs.
-/
namespace PolygonDissection.Research.RowGraph
open Aligned
open scoped ComplexConjugate Real Classical
noncomputable section
namespace Conjugates
open UnitSigns

variable {m n s : ℕ}

theorem unit_power (m s : ℕ) : ‖step m ^ s‖ = 1 := by
  rw [norm_pow,step,rot_norm,one_pow]

theorem slope_sign (hm : 3 ≤ m) (co : s.Coprime m) :
    (Upper m s ∧ 0 < slope (step m ^ s)) ∨
    (¬ Upper m s ∧ slope (step m ^ s) < 0) := by
  obtain ⟨h1,h2⟩ := reduced_not_zero hm co
  have hm' : 0 < (m:ℝ) := by positivity
  have ht : (s%m:ℕ) < m := Nat.mod_lt _ (by omega)
  have unit := unit_power m s
  rw [step_mod (by omega),step_pow] at unit ⊢
  let z := rot (2 * (↑(s%m):ℝ) / m * π)
  rcases lt_or_gt_of_ne h2 with lo|hi
  · have h : (2:ℝ) * ↑(s%m) / m < 1 := (div_lt_one hm').mpr (by exact_mod_cast lo)
    have im : 0 < z.im := by
      unfold z
      rw [im_rot]
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (mul_lt_of_lt_one_left Real.pi_pos h)
    exact .inl ⟨lo,div_pos (numerator_pos unit im.ne') im⟩
  have h : (1:ℝ) < 2 * ↑(s%m) / m := (one_lt_div hm').mpr (by exact_mod_cast hi)
  have b : (2:ℝ) * ↑(s%m) / m < 2 := (div_lt_iff₀ hm').mpr
    (mul_lt_mul_of_pos_left (by exact_mod_cast ht) (by norm_num))
  have im : z.im < 0 := by
    unfold z
    rw [im_rot]
    rw [← neg_pos,← Real.sin_two_pi_sub]
    exact Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr (mul_lt_mul_of_pos_right b Real.pi_pos))
      (by linarith only [lt_mul_of_one_lt_left Real.pi_pos h])
  exact .inr ⟨not_lt.mpr hi.le,div_neg_of_pos_of_neg (numerator_pos unit im.ne) im⟩

variable {E : Type} [Field E] {i j : E →+* ℂ} {r t : ℝ}

theorem area_conjugate {ε : ℝ} (sign : ε = 1 ∨ ε = -1)
    (hi : Links i j Complex.I ((ε : ℂ) * Complex.I))
    (a : Links i j (step m) (step m ^ s)) (b : Links i j (step n) (step n ^ s))
    (c : Links i j r t) (area : m * slope (step m) = n * slope (step n) * r^2) :
    m * slope (step m ^ s) = n * slope (step n ^ s) * t^2 := by
  have p := (Links.nat m).mul (a.cot (rot_norm _) (unit_power _ _) sign hi)
  have q := ((Links.nat n).mul (b.cot (rot_norm _) (unit_power _ _) sign hi)).mul (c.pow 2)
  have area' : (m : ℂ) * ↑(slope (step m)) = n * ↑(slope (step n)) * (r:ℂ)^2 := by
    exact_mod_cast area
  have e := (p.congr area' rfl).unique q
  have d : m * (ε * slope (step m ^ s)) = n * (ε * slope (step n ^ s)) * t^2 := by
    exact_mod_cast e
  rcases sign with rfl|rfl <;> simpa using d

theorem opposite (hm : 3 ≤ m) (hn : 3 ≤ n) (cm : s.Coprime m) (cn : s.Coprime n)
    (diff : ¬(Upper m s ↔ Upper n s)) (t : ℝ) :
    m * slope (step m ^ s) ≠ n * slope (step n ^ s) * t^2 := by
  have p : 0 < (m:ℝ) := by positivity
  have q : 0 < (n:ℝ) := by positivity
  rcases slope_sign hm cm with ⟨u,x⟩|⟨u,x⟩ <;> rcases slope_sign hn cn with ⟨v,y⟩|⟨v,y⟩
  · exact (diff (iff_of_true u v)).elim
  · exact ((mul_nonpos_of_nonpos_of_nonneg
      (mul_neg_of_pos_of_neg q y).le (sq_nonneg t)).trans_lt (mul_pos p x)).ne'
  · exact ((mul_neg_of_pos_of_neg p x).trans_le
      (mul_nonneg (mul_pos q y).le (sq_nonneg t))).ne
  exact (diff (iff_of_false u v)).elim

/-- A field of rotations separating the scales whenever the upper
semicircles can be distinguished. No assumption on the ratio's sign. -/
theorem sign_separation (hm : 3 ≤ m) (hn : 3 ≤ n) (co : s.Coprime (4*(m*n)))
    (diff : ¬(Upper m s ↔ Upper n s))
    (area : m * slope (step m) = n * slope (step n) * r^2) :
    ∃ A : Subfield ℝ, 2 / (m:ℝ) ∈ allowed A ∧ 2 / (n:ℝ) ∈ allowed A ∧ r ∉ A := by
  have h : 0 < 4*(m*n) := by positivity
  obtain ⟨E,inst,i,j,z⟩ := pair h co
  have dm : m ∣ 4*(m*n) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have dn : n ∣ 4*(m*n) := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have a := z.reduce h dm
  have b := z.reduce h dn
  have k := z.reduce h (dvd_mul_right 4 (m*n))
  rw [step_four] at k
  obtain ⟨ε,sign,hi⟩ := k.fourth
  refine ⟨realImage i j,Links.real_turn sign hi a (unit_power _ _),
    Links.real_turn sign hi b (unit_power _ _),?_⟩
  intro mem
  obtain ⟨t,c⟩ := mem_real.mp mem
  exact opposite hm hn (co.of_dvd_right dm) (co.of_dvd_right dn) diff t
    (area_conjugate sign hi a b c area)

end Conjugates
end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/LeafProjectedFaceBalance.lean
-- import hoisted: import PolygonDissection.LeafProjectedTriangleArea
-- import hoisted: import PolygonDissection.ProjectedCyclicCongruence

/-! Projected area indexed by the owners and true corners of the actual
subdivision. An unsplit dart never needs a direction over the base field. -/
namespace PolygonDissection.LeafProjectedArea

open Set ProblemStatement OrientedArea LeafRawPlacement LeafRigidCorners CommonEdgeOwners
open CellOwnerWitness LeafCornerOccurrences LeafTrueRuns LeafTruePermutation CellProjectedAreaReadout
open scoped BigOperators Classical
noncomputable section

variable {A : Type*} [Fintype A] {Q : Option A → Set Plane}
variable (w : Raw Q) (K : Subfield ℝ) (ℓ : ℝ →ₗ[K] K)

abbrev FaceStops (i : Option A) := {d : Corner w.data // d.val.1 = i}

def faceValue (i : Option A) : K := by
  classical
  exact ∑ d : FaceStops w i, wedge (project K ℓ (w.data.start d.val.val))
    (project K ℓ (w.data.start (nextTrue w.data d.val).val))

def SkipDirections : Prop :=
  ∀ a : Occurrence w.n w.s,
    ¬ trueCorner (Q (w.data.phi a).1) (w.data.start (w.data.phi a)) →
    ∃ v : Point K, ∃ t : ℝ,
      (w.data.finish a).1 - (w.data.start a).1 = (v.1 : ℝ) * t ∧
      (w.data.finish a).2 - (w.data.start a).2 = (v.2 : ℝ) * t

theorem face_balance (hd : SkipDirections w K) :
    faceValue w K ℓ none + ∑ i, faceValue w K ℓ (some i) = 0 := by
  classical
  let R := fun i p => trueCorner (Q i) p
  let raw (a : Occurrence w.n w.s) := wedge (project K ℓ (w.data.start a))
    (project K ℓ (firstFinish w.data R (true_owner_hits w) a))
  let value (a : Corner w.data) := wedge (project K ℓ (w.data.start a.val))
    (project K ℓ (w.data.start (nextTrue w.data a).val))
  have he (a : Corner w.data) : value a = raw a.val := by
    simp only [raw,value,finish_at_true_corner w.data R (true_owner_hits w) a rfl]
  have hs := true_stop_sum_zero_of_skips K ℓ w hd
  rw [← Fintype.sum_option]
  change (∑ i, ∑ d : FaceStops w i, value d.val) = 0
  rw [Fintype.sum_fiberwise (fun a : Corner w.data => a.val.1) value]
  simp_rw [he]
  let ends := Finset.univ.filter (fun a : Occurrence w.n w.s => R a.1 (w.data.start a))
  rw [← Finset.sum_subtype ends (fun a => by simp [ends,R]) raw, Finset.sum_filter]
  exact hs

variable {P U : A → Set Plane}
variable (t : Raw (withExterior (triangle unitAreaSide) P))
variable (s : Raw (withExterior (square 1) U))

/-- A common orientation convention may differ between the placements.
Only the sum over the interiors is compared. -/
theorem impossible_of_balanced_faces
    (hT : faceValue t K ℓ none + ∑ i, faceValue t K ℓ (some i) = 0)
    (hS : faceValue s K ℓ none + ∑ i, faceValue s K ℓ (some i) = 0)
    (h1 : ℓ 1 = 0) (ha : ℓ unitAreaSide = 1) (u : K) (hu : (u : ℝ) = Real.sqrt 3)
    (scale : K) (hpieces : ∀ i : A,
      faceValue t K ℓ (some i) = scale * faceValue s K ℓ (some i)) : False := by
  classical
  have hz : faceValue s K ℓ none = 0 :=
    Finset.sum_eq_zero (fun d _ => square_stop_wedge_zero s K ℓ h1 d.val.val
      d.property d.val.property _)
  rw [hz,zero_add] at hS
  simp_rw [hpieces] at hT
  rw [← Finset.mul_sum,hS,mul_zero,add_zero] at hT
  exact triangle_projected_exterior_ne_zero t K ℓ u hu ha hT

theorem impossible_of_face_transport
    (ht : SkipDirections t K) (hs : SkipDirections s K)
    (h1 : ℓ 1 = 0) (ha : ℓ unitAreaSide = 1) (u : K) (hu : (u : ℝ) = Real.sqrt 3)
    (scale : K) (hpieces : ∀ i : A,
      faceValue t K ℓ (some i) = scale * faceValue s K ℓ (some i)) : False :=
  impossible_of_balanced_faces K ℓ t s (face_balance t K ℓ ht) (face_balance s K ℓ hs)
    h1 ha u hu scale hpieces

end
end PolygonDissection.LeafProjectedArea

#print axioms PolygonDissection.LeafProjectedArea.impossible_of_face_transport
end

section
-- Source: PolygonDissection/Research/EndpointGeometry/Germs.lean
-- import hoisted: import PolygonDissection.Research.EndpointGeometry.Corners

/-! # The incident directed ray of an endpoint flag -/
namespace PolygonDissection.Research.EndpointGeometry
open Set ProblemStatement CommonEdgeOwners LeafRawPlacement LeafCornerOccurrences LeafTrueRuns LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber LeafPairTransport LeafAngleDemand LeafRawTargetProfile
noncomputable section
variable {A : Type*} [Fintype A] {Q : Option A → Set Plane} (w : Raw Q)
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s

def fromCorner (a : Corner D) (b : Bool) : Flag w := (atCorner w).symm (a,b)
def germ (f : Flag w) : O :=
  let c := atCorner w f
  if c.2 then w.data.rho.symm c.1.val else c.1.val

theorem germ_fromCorner (a : Corner D) (b : Bool) :
    germ w (fromCorner w a b) = (if b then w.data.rho.symm a.val else a.val) := by
  simp [germ,fromCorner]

theorem germ_start (f : Flag w) : w.data.start (germ w f) = foot w f := by
  rw [← corner_foot]; unfold germ
  cases e : atCorner w f with
  | mk a b =>
    cases b
    · rfl
    · exact (w.data.rho_start (w.data.rho.symm a.val)).symm.trans
        (congrArg w.data.start (w.data.rho.apply_symm_apply a.val))

def far (f : Flag w) := if f.2 then w.edges.p f.1 else w.edges.q f.1

theorem far_ne (f : Flag w) : foot w f ≠ far w f := by
  rcases f with ⟨a,b⟩; cases b
  · exact (w.edges.edge a).1
  · exact (w.edges.edge a).1.symm

theorem germ_ray (f : Flag w) : (vector (foot w f) (far w f)).arg = (ray D (germ w f)).arg := by
  rcases f with ⟨a,b⟩; cases b
  · exact first_ray w a
  · have eq : germ w (a,true) = w.data.twin (trueLast D a) := by
      apply w.data.rho.injective
      change w.data.rho (w.data.rho.symm (nextTrue D a).val) = w.data.phi (w.data.twin (w.data.twin _))
      rw [Equiv.apply_symm_apply,w.data.twin_involutive]; rfl
    rw [eq]; exact last_ray w a

def AllTrueAt (p : Plane) := ∀ d : O, w.data.start d = p → IsCorner w d

private theorem direct (h : RayUnique w) (a : Corner D) (all : AllTrueAt w (w.data.start a.val)) :
    (sectorPerm w h a).val = w.data.rho a.val := by
  classical
  change (nextSector w h a).val = _
  simp only [nextSector,dif_pos (all _ (w.data.rho_start a.val))]

theorem fullJoin_germ (h : RayUnique w) (f : Flag w) (all : AllTrueAt w (foot w f)) :
    germ w (fullJoin w h f) = germ w f := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (atCorner w).symm.surjective f
  have hp := corner_foot w ((atCorner w).symm (a,b))
  rw [Equiv.apply_symm_apply] at hp
  rw [← hp] at all
  change germ w (fullJoin w h (fromCorner w a b)) = germ w (fromCorner w a b)
  rw [germ_fromCorner]
  unfold fullJoin fromCorner
  rw [Equiv.apply_symm_apply]
  cases b
  · change germ w (fromCorner w (sectorPerm w h a) true) = a.val
    rw [germ_fromCorner,direct w h a all]; simp
  · let c := (sectorPerm w h).symm a
    have eq : sectorPerm w h c = a := (sectorPerm w h).apply_symm_apply a
    have hs : w.data.start c.val = w.data.start a.val := by
      rw [← eq]; exact (next_start w h c).symm
    change germ w (fromCorner w c false) = w.data.rho.symm a.val
    rw [germ_fromCorner]; simp only [Bool.false_eq_true,if_false]
    exact w.data.rho.eq_symm_apply.mpr ((direct w h c (hs ▸ all)).symm.trans (congrArg Subtype.val eq))

theorem germ_bit_injective {e f : Flag w} (hg : germ w e = germ w f)
    (hb : (atCorner w e).2 = (atCorner w f).2) : e = f := by
  apply (atCorner w).injective
  refine Prod.ext (Subtype.ext ?_) hb
  simp only [germ,hb] at hg
  cases bit : (atCorner w f).2 <;> simp only [bit,Bool.false_eq_true,if_false,if_true] at hg
  · exact hg
  · exact w.data.rho.symm.injective hg

theorem fullJoin_bit (h : RayUnique w) (f : Flag w) :
    (atCorner w (fullJoin w h f)).2 = !(atCorner w f).2 := by
  simp only [fullJoin,Equiv.apply_symm_apply]
  rcases atCorner w f with ⟨a,b⟩; cases b <;> rfl

/-- At a vertex without straight sectors the only other flag on the same
directed ray is the full mate. -/
theorem mate_of_germ (h : RayUnique w) {e f : Flag w} (he : e ≠ f)
    (all : AllTrueAt w (foot w e)) (hg : germ w e = germ w f) : fullJoin w h e = f := by
  apply germ_bit_injective w ((fullJoin_germ w h e all).trans hg)
  rw [fullJoin_bit]
  have hn : (atCorner w e).2 ≠ (atCorner w f).2 := fun hb => he (germ_bit_injective w hg hb)
  cases h₁ : (atCorner w e).2 <;> cases h₂ : (atCorner w f).2 <;> simp_all

/-- A marked corner with exterior angle greater than π has no flat pieces,
even when the corner is split. -/
theorem allTrue_of_reflex_exterior {C : Finset Plane} (prof : CornerProfile w C)
    (hc : ∀ i, IsClosed (Q i)) (hr : ∀ i, closure (interior (Q i)) = Q i)
    (hd : Pairwise (fun i k => Disjoint (interior (Q i)) (interior (Q k))))
    {p : Plane} (hp : p ∈ C)
    (large : ∀ e : Fiber D p, e.val.1 = none → Real.pi < sectorAngle D p e) : AllTrueAt w p := by
  classical
  letI := Fintype.ofFinite (Fiber D p)
  obtain ⟨u,hu,he⟩ := prof.cover p hp
  let e : Fiber D p := ⟨u,hu⟩
  intro d hs
  by_cases ext : d.1 = none
  · exact (prof.stop d ext).mpr (hs ▸ hp)
  · have ang := large e he
    have corner := retained_exterior_true D w.vertices w.size w.distinct w.boundary w.intersections
      w.exactParams w.vertex_mem p e ⟨d,hs⟩ he ext (w.sector_positive hc hr hd p)
      (w.sector_sum hc hr hd p (hs ▸ w.start_mem_vertices d)) ang.le (.inl ang)
    change LeafRigidCorners.trueCorner (Q d.1) (w.data.start d)
    rw [hs]; exact corner

end
end PolygonDissection.Research.EndpointGeometry
end

section
-- Source: PolygonDissection/Research/RowGraph/FaceSum.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.AngularGerm
-- import hoisted: import PolygonDissection.Research.RowGraph.TangentTurn
-- import hoisted: import PolygonDissection.Research.RowGraph.Motion
-- import hoisted: import PolygonDissection.Research.RowGraph.SideTrace

/-! # Signed turning on the actual subdivided face cycles -/
namespace PolygonDissection.Research.RowGraph.Secant
open ProblemStatement GeometricSubdivision LocalPolygonGeometry CellOwnerWitness CellFaceOrder
open DirectedCells CellIncidence CellEdgeGraph CellAngularFiber CellAngularCircle
open LeafAngleSupply LeafIncidentRays DirectedAngle Aligned
open scoped Classical BigOperators Real
noncomputable section

variable {I : Type*} {n : I → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
  (D : Data n v s Q) (V : Finset Plane)
  (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
  (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
  (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
    (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
    (x = v i l ∨ x = v i (ProblemStatement.next l)))
  (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
    edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
  (mem : ∀ i k, v i k ∈ V)

def vertices (i : I) (x : FaceCell (s i)) := coord (D.start ⟨i,x⟩)

theorem finish (i : I) (x : FaceCell (s i)) :
    vertices D i (D.face i x) = coord (D.finish ⟨i,x⟩) :=
  congrArg coord (D.phi_endpoint ⟨i,x⟩)

theorem vertex_cycle (i) :
    (D.face i).IsCycleOn (↑(Finset.univ : Finset (FaceCell (s i)))) := by
  refine ⟨(D.face i).bijOn (by simp),?_⟩
  intro a _ b _
  obtain ⟨m,h⟩ := D.reaches i a b
  exact ⟨m,by rw [zpow_natCast,Equiv.Perm.coe_pow]; exact h⟩

include hn hv hs hex mem in
theorem cell_simple (i) : Simple (D.face i) (vertices D i) := by
  refine ⟨fun _ _ e => D.start_injective i (coord_injective e),fun j e => ?_,?_⟩
  · exact D.nondegenerate i j ((congrArg (fun t => D.start ⟨i,t⟩) e.symm).trans (D.phi_endpoint ⟨i,j⟩))
  intro j k ne z hj hk
  rw [finish] at hj hk
  let y : Plane := (z.re,z.im)
  have m (a) (h : z ∈ segment ℝ (vertices D i a) (coord (D.finish ⟨i,a⟩))) :
      y ∈ occurrenceSet v s ⟨i,a⟩ := by
    rw [occurrence_support D,SimplePolygonLocal.edgeSet_eq_segment]
    exact pullback h
  have hit : y ∈ V := by
    by_contra no
    exact ne (eq_of_heq (Sigma.mk.inj (same_owner_eq V hn hv hs hex mem ⟨i,j⟩ ⟨i,k⟩ rfl y no
      (m j hj) (m k hk))).2)
  have ends (a) (h : y ∈ occurrenceSet v s ⟨i,a⟩) :
      z = vertices D i a ∨ z = coord (D.finish ⟨i,a⟩) := by
    have b : y ∈ occurrenceSet v s ⟨i,a⟩ ∩ (V : Set Plane) := ⟨h,hit⟩
    rw [cell_endpoints D V hex,Set.mem_insert_iff,Set.mem_singleton_iff] at b
    exact b.imp (congrArg coord) (congrArg coord)
  rw [finish,finish]
  exact ⟨ends _ (m j hj),ends _ (m k hk)⟩

variable [Fintype I]

theorem curvature (i) (j : FaceCell (s i)) :
    π - rawAngle D ⟨i,j⟩ = bend (D.face i) (vertices D i) j := by
  rw [rawAngle_turn,bend,swing,neg_sub,finish]
  rfl

def curvatureSum (i) := ∑ j : FaceCell (s i), (π - rawAngle D ⟨i,j⟩)

include hn hv hb hs hex mem in
theorem total (i) : |curvatureSum D i| = 2 * π := by
  letI := face_nonempty D V hn hb hex mem i
  unfold curvatureSum
  simp_rw [curvature]
  exact (cell_simple D V hn hv hs hex mem i).total_turn (vertex_cycle D i)

/-- In a compact planar region a lower bound on the height
of the frontier is a lower bound on the whole region. -/
theorem floor_of_frontier {H : Set Plane} (c : IsCompact H) {y : ℝ}
    (bound : ∀ p ∈ frontier H, y ≤ p.2) (x : Plane) (m : x ∈ H) : y ≤ x.2 := by
  obtain ⟨p,h,l⟩ := c.exists_isMinOn (Set.nonempty_of_mem m) continuous_snd.continuousOn
  refine (bound p ?_).trans (l m)
  rw [c.isClosed.frontier_eq]
  refine ⟨h,fun a => ?_⟩
  obtain ⟨r,t,H⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp a)
  have z : (p.1,p.2-r/2) ∈ Metric.ball p r := by
    rwa [Metric.mem_ball,Prod.dist_eq,dist_self,Real.dist_eq,sub_right_comm,sub_self,zero_sub,
      abs_neg,abs_of_pos (by positivity),max_lt_iff,and_iff_right t,half_lt_self_iff]
  exact not_le.mpr (sub_lt_self _ (half_pos t)) (l (H z))

omit [Fintype I] in
include hb hex mem in
theorem min_at_start (i) (c : IsCompact (Q i)) (x : FaceCell (s i))
    (low : ∀ j, 0 ≤ (vertices D i j - vertices D i x).arg) :
    ∀ z ∈ Q i, (D.start ⟨i,x⟩).2 ≤ z.2 := by
  apply floor_of_frontier c
  have h (j) : (D.start ⟨i,x⟩).2 ≤ (v i j).2 := by
    have front : v i j ∈ frontier (Q i) := by
      rw [hb]
      exact Set.mem_iUnion.mpr ⟨j,left_mem_segment ..⟩
    obtain ⟨⟨l,d⟩,rfl,f⟩ := incident_owner D V hb hex mem i _ (mem i j) front
    have e := Complex.arg_nonneg_iff.mp (low d)
    rw [Complex.sub_im] at e
    rw [← f]
    exact sub_nonneg.mp e
  intro z hz
  rw [hb] at hz
  obtain ⟨j,a,b,ha,hb,e,rfl⟩ := Set.mem_iUnion.mp hz
  change _ ≤ a*(v i j).2 + b*(v i _).2
  have r := add_le_add (mul_le_mul_of_nonneg_left (h j) ha)
    (mul_le_mul_of_nonneg_left (h (ProblemStatement.next j)) hb)
  rwa [← add_mul,e,one_mul] at r

theorem prev_ray (d : Occurrence n s) :
    ray D (D.twin (D.phi.symm d)) =
      coord (D.start (D.phi.symm d)) - coord (D.start d) := by
  have a : D.start (D.twin (D.phi.symm d)) = D.finish (D.phi.symm d) := (D.twin_reverse _).1
  have b : D.finish (D.twin (D.phi.symm d)) = D.start (D.phi.symm d) := (D.twin_reverse _).2
  rw [ray,a,b,prev_finish]
  rfl

open Filter Topology Set

/-- A downward jump in the principal argument means exactly that
the positive sector contains the small rays just past π. One common
test direction suffices for all sectors at the vertex. -/
def below (p : Plane) (r ε : ℝ) : Plane :=
  (p.1 + r * Real.cos (π+ε),p.2 + r * Real.sin (π+ε))

include hn hv hb hs hex mem in
theorem wrap_germ (d : Occurrence n s)
    (bad : (ray D (D.twin (D.phi.symm d))).arg < (ray D d).arg) :
    ∀ᶠ r in nhdsWithin (0:ℝ) (Ioi 0), ∀ᶠ ε in nhdsWithin (0:ℝ) (Ioi 0), below (D.start d) r ε ∈ interior (Q d.1) := by
  let y := D.twin (D.phi.symm d)
  have e : D.start (D.twin (D.phi.symm d)) = D.start d :=
    ((D.twin_reverse _).1).trans (prev_finish D d)
  have corner : ∀ᶠ z in nhds (D.start d), z ∈ frontier (Q d.1) →
      z ∈ edgeSet (D.start d) (D.finish d) ∨ z ∈ edgeSet (D.start d) (D.finish y) := by
    obtain ⟨U,o,m,k⟩ := incident_neighborhood D V hex hb mem d
    filter_upwards [o.mem_nhds m] with z i f
    have t := k z i f
    rw [← D.twin_cell (D.phi.symm d),occurrence_support D,occurrence_support D,
      e] at t
    exact t
  have v : EndpointGeometry.vector (D.start d) (D.finish y) = ray D y := by
    unfold y
    rw [ray,e];rfl
  have left := side_bank true (cell_left D V hn hv hb hs hex mem d)
  rw [if_pos rfl] at left
  have g := sector_germ (show D.start d ≠ D.finish d from D.nondegenerate d.1 d.2)
    corner (left.mono interior_subset)
  rw [v] at g
  filter_upwards [g] with r inside
  let δ := turn (ray D d) (ray D y)
  have room : π - (ray D d).arg < δ := by
    unfold δ turn
    rw [if_pos bad]
    linarith [(Complex.arg_mem_Ioc (ray D y)).1]
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr room)] with ε ⟨e,h⟩
  have u : circlePoint (D.start d) (ray D d) r (π+ε-(ray D d).arg) ∈ interior (Q d.1) :=
    inside _ (by linarith [Complex.arg_le_pi (ray D d)]) (by change _ < δ;linarith)
  simpa only [circlePoint,add_sub_cancel,below] using u

include hn hv hb hs hex mem in
theorem low_order (d : Occurrence n s) (low : ∀ z ∈ Q d.1, (D.start d).2 ≤ z.2) :
    (ray D d).arg ≤ (ray D (D.twin (D.phi.symm d))).arg := by
  apply le_of_not_gt
  intro bad
  obtain ⟨r,pos,g⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ))).and
    (wrap_germ D V hn hv hb hs hex mem d bad)).exists
  obtain ⟨ε,⟨h,k⟩,m⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT Real.pi_pos)).and g).exists
  have e := low _ (interior_subset m)
  have a := mul_pos pos (Real.sin_pos_of_pos_of_lt_pi h k)
  simp only [below,add_comm π ε,Real.sin_add_pi,mul_neg] at e
  linarith

include hn hv hs hex mem in
theorem sign_at (i) (x : FaceCell (s i))
    (top : ∀ j, 0 ≤ (vertices D i j - vertices D i x).arg ∧
      (vertices D i j - vertices D i x).arg < π) :
    curvatureSum D i = if (ray D (D.twin (D.phi.symm ⟨i,x⟩))).arg < (ray D ⟨i,x⟩).arg
      then -(2 * π) else 2 * π := by
  have h := cell_simple D V hn hv hs hex mem i
  have a : ray D (D.twin (D.phi.symm ⟨i,x⟩)) =
      vertices D i ((D.face i).symm x) - vertices D i x := prev_ray D _
  have b : ray D ⟨i,x⟩ = vertices D i (D.face i x) - vertices D i x := by
    rw [finish]
    rfl
  unfold curvatureSum
  simp_rw [curvature]
  rw [h.fan (vertex_cycle D i) x,h.fan_value top,bend,swing,neg_sub,turn,a,b]
  split <;> ring

include hn hv hb hs hex mem in
theorem bounded (i) (c : IsCompact (Q i)) : curvatureSum D i = 2 * π := by
  letI := face_nonempty D V hn hb hex mem i
  obtain ⟨x,t⟩ := Simple.support (vertices D i)
  have a := low_order D V hn hv hb hs hex mem ⟨i,x⟩
    (min_at_start D V hb hex mem i c x fun j => (t j).1)
  rw [sign_at D V hn hv hs hex mem i x t,if_neg (not_lt.mpr a)]

end
end PolygonDissection.Research.RowGraph.Secant
end

section
-- Source: PolygonDissection/Research/RowGraph/PolygonDomains.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import Mathlib.GroupTheory.Perm.Fin
-- import hoisted: import Mathlib.Analysis.Normed.Module.Connected
-- import hoisted: import PolygonDissection.Research.RowGraph.Banks
-- import hoisted: import PolygonDissection.Research.RowGraph.Incidence
-- import hoisted: import PolygonDissection.Research.RowGraph.AngularGerm

/-! # One side along the whole cycle and at most two complementary domains -/
namespace PolygonDissection.Research.RowGraph.Secant
open ProblemStatement CellOrientation GeometricSubdivision LocalPolygonGeometry Aligned
open Set Filter LeafStraightRuns SimplePolygonLocal
open scoped Classical Topology ComplexConjugate
noncomputable section

variable {A F U V W : Set Plane} {a b : Plane}

theorem plane_rank : 1 < Module.rank ℝ Plane := by
  simp [Plane,one_add_one_eq_two]

/-- A proper open chamber with a nonempty open exterior has more
than countably many boundary points. -/
theorem frontier_escapes (o : IsOpen U) (u : U.Nonempty) (v : closure U ≠ univ)
    {S : Set Plane} (count : S.Countable) : ∃ x ∈ frontier U, x ∉ S := by
  by_contra! no
  have countFrontier : (frontier U).Countable := count.mono no
  have h := (Set.Countable.isConnected_compl_of_one_lt_rank plane_rank countFrontier).2
  have eq := o.frontier_eq
  obtain ⟨x,m⟩ := u
  have e := h.subset_of_closure_inter_subset o
    ⟨x,by simp [eq,m],m⟩ (by rw [eq]; intro y; simp;tauto)
  obtain ⟨y,g⟩ := nonempty_compl.mpr v
  exact g (subset_closure (e (fun f => g f.1)))

theorem HalfGerm.either {p : Plane} (op : IsOpen U) (n : a ≠ b) (hp : p ∈ closure U)
    (h : ∀ k, HalfGerm U a b k p ∨ HalfGerm Uᶜ a b k p) : ∃ k, HalfGerm U a b k p := by
  by_contra! no
  have m := (h _).resolve_left (no true)
  have t := (h _).resolve_left (no false)
  let W := {x | x ∈ flank a b true → x ∈ Uᶜ} ∩ {x | x ∈ flank a b false → x ∈ Uᶜ}
  have e : W ∈ nhds p := inter_mem m t
  obtain ⟨A,sub,o,w⟩ := mem_nhds_iff.mp e
  have zero (x) (h : x ∈ A ∩ U) : signedLine a b x = 0 := by
    rcases lt_trichotomy (signedLine a b x) 0 with s|s|s
    · exact ((sub h.1).2 s h.2).elim
    · exact s
    exact ((sub h.1).1 s h.2).elim
  obtain ⟨x,hx⟩ := mem_closure_iff.mp hp _ o w
  obtain ⟨z,d⟩ := normal n
  obtain ⟨r,g,(rpos : 0 < r)⟩ := ((shift_near z (o.inter op) hx).and
    (self_mem_nhdsWithin : ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), t ∈ Ioi 0)).exists
  have k := zero _ g
  rw [offset,zero _ hx,zero_add] at k
  exact (mul_pos rpos d).ne' k

variable {n : ℕ} {v : Fin n → Plane}

local notation "N" => ProblemStatement.next
local notation "E" => ProblemStatement.edge

/-- Every bounded open region whose frontier lies in this simple
polygon occupies the same side along every edge. It suffices that
the region miss a nonempty open set. -/
theorem bank_trace (op : IsOpen U) (u : U.Nonempty) (out : closure U ≠ univ)
    (hn : 3 ≤ n) (hv : Function.Injective v)
    (hb : frontier U ⊆ ⋃ k, E v k)
    (hs : ∀ k l, k ≠ l → ∀ x ∈ E v k ∩ E v l,
      (x = v k ∨ x = v (N k)) ∧ (x = v l ∨ x = v (N l))) :
    ∃ l : Bool, ∀ k, Bank U (v k) (v (N k)) l := by
  have ne (k) : v k ≠ v (N k) := hv.ne (next_ne_self hn k).symm
  have at_edge (k) (x) (m : x ∈ openSegment ℝ (v k) (v (N k))) :
      ∃ r > 0, Metric.ball x r ∩ frontier U ⊆ edgeSet (v k) (v (N k)) := by
    have g := Incidence.near (locallyFinite_of_finite (E v)) (fun i => by
      rw [ProblemStatement.edge,← edgeSet_eq_segment];exact edgeSet_isClosed ..) x
    obtain ⟨r,p,h⟩ := Metric.mem_nhds_iff.mp g
    refine ⟨r,p,fun y z => ?_⟩
    obtain ⟨i,t⟩ := mem_iUnion.mp (hb z.2)
    have e : k = i := by
      by_contra f
      rcases (hs k i f x ⟨openSegment_subset_segment ℝ _ _ m,h z.1 i t⟩).1 with rfl|rfl
      · exact ne _ (left_mem_openSegment_iff.mp m)
      exact ne _ (right_mem_openSegment_iff.mp m)
    rwa [← e,ProblemStatement.edge,← edgeSet_eq_segment] at t
  have decide (k) := uniform op (ne k) (at_edge k)
  obtain ⟨p,t,z⟩ := frontier_escapes op u out (countable_range v)
  obtain ⟨i,h⟩ := mem_iUnion.mp (hb t)
  have m : p ∈ openSegment ℝ (v i) (v (N i)) := by
    exact mem_openSegment_of_ne_left_right (fun e => z ⟨i,e⟩) (fun e => z ⟨_,e⟩) h
  obtain ⟨l,a⟩ := HalfGerm.either op (ne i) t.1 (fun l =>
    (decide i l).imp (fun h => h p m) (fun h => h p m))
  have seed := (decide i l).resolve_right (fun k => HalfGerm.disjoint a (k p m) (ne i)
    (by rwa [edgeSet_eq_segment]) disjoint_compl_right)
  let σ := finRotate n
  have e (k) : σ k = ProblemStatement.next k := rotate_eq_next k
  have simple (i j) (ij : i ≠ j) :
      edgeSet (v i) (v (σ i)) ∩ edgeSet (v j) (v (σ j)) ⊆
        ({v i,v (σ i)} : Set Plane) ∩ {v j,v (σ j)} := by
    simp only [e,edgeSet_eq_segment]
    intro x hx
    simpa only [mem_inter_iff,mem_insert_iff,mem_singleton_iff] using hs i j ij x hx
  have ne' (k) : σ k ≠ k := by rw [e];exact next_ne_self hn k
  refine ⟨l,fun j => along_cycle ((isCycle_finRotate_of_le (show 2 ≤ n by omega)).sameCycle
    (ne' i) (ne' j)) (P := fun k => Bank U (v k) (v (N k)) l) seed ?_⟩
  intro k _ first
  rw [show finRotate n k = N k from e k]
  apply (decide _ _).resolve_right
  intro second
  obtain ⟨r,rp,h⟩ := local_boundary_at_vertex v hv σ simple (σ k)
  rw [σ.symm_apply_apply] at h
  have n := ne' k
  have d : σ (σ k) ≠ k := by rw [e,e];exact next_next_ne_self hn k
  apply Bank.pass (ne k) (ne _).symm _ rp _ first second
  · simp only [← e]
    intro x hx hy
    obtain ⟨a,b⟩ := simple k (σ k) n.symm ⟨hx,hy⟩
    exact (mem_insert_iff.mp a).resolve_left fun e => hv.ne n.symm
      (e.symm.trans ((mem_insert_iff.mp b).resolve_right fun f => hv.ne d (f.symm.trans e)))
  · simp only [← e]
    intro x hx
    have m := hb hx.2
    simp only [ProblemStatement.edge,← e,← edgeSet_eq_segment] at m
    exact ((h x hx.1).mp m).symm

theorem edge_trace (b : SimpleBoundary A) (o : IsOpen U) (u : U.Nonempty)
    (proper : closure U ≠ univ) (f : frontier U ⊆ frontier A) : frontier A ⊆ closure U := by
  obtain ⟨n,h,v,i,e,s⟩ := b
  rw [e] at f ⊢
  obtain ⟨l,k⟩ := bank_trace o u proper h i f s
  exact iUnion_subset fun j => (k j).limit (i.ne (next_ne_self h j).symm)

/-- Regularity is a conclusion, even in the absence of a convexity
or connectedness assumption on the region. -/
theorem regular_closed (cl : IsClosed A) (b : SimpleBoundary A) (u : (interior A).Nonempty)
    (out : A ≠ univ) : closure (interior A) = A := by
  have le : closure (interior A) ⊆ A := closure_minimal interior_subset cl
  have h := edge_trace b isOpen_interior u
    (fun e => out (univ_subset_iff.mp (e ▸ le))) (frontier_interior_subset)
  refine le.antisymm fun x hx => ?_
  by_cases i : x ∈ interior A
  · exact subset_closure i
  exact h ⟨subset_closure hx,i⟩

theorem simple_regular (A : Set Plane) (s : SimplePolygon A) : closure (interior A) = A :=
  regular_closed s.1.isClosed s.2.2 s.2.1 s.1.ne_univ

private theorem proper (v : V.Nonempty) (op : IsOpen V) (d : Disjoint U V) :
    closure U ≠ univ := by
  obtain ⟨x,hx⟩ := v
  intro e
  obtain ⟨y,i,j⟩ := mem_closure_iff.mp (show x ∈ closure U by rw [e]; trivial) V op hx
  exact disjoint_left.mp d j i

/-- Complementary chambers of an embedded polygon: at most two.
Only containment of all three frontiers in the same cycle is needed. -/
theorem two_banks (s : SimpleBoundary A)
    (u : IsOpen U) (v : IsOpen V) (w : IsOpen W)
    (fu : frontier U ⊆ frontier A) (fv : frontier V ⊆ frontier A) (fw : frontier W ⊆ frontier A)
    (p : U.Nonempty) (q : V.Nonempty) (r : W.Nonempty)
    (d : Disjoint U W) (e : Disjoint V W) : (U ∩ V).Nonempty := by
  obtain ⟨n,h,f,i,g,s⟩ := s
  rw [g] at fu fv fw
  obtain ⟨a,x⟩ := bank_trace u p (proper r w d) h i fu s
  obtain ⟨b,y⟩ := bank_trace v q (proper r w e) h i fv s
  obtain ⟨c,z⟩ := bank_trace w r (proper p u d.symm) h i fw s
  let k : Fin n := ⟨0,by omega⟩
  have ne := i.ne (next_ne_self h k).symm
  have ac : a = !c := Bool.eq_not_of_ne (by rintro rfl;exact (x k).conflict (z k) ne d)
  have bc : b = !c := Bool.eq_not_of_ne (by rintro rfl;exact (y k).conflict (z k) ne e)
  rw [ac] at x
  rw [bc] at y
  exact not_disjoint_iff_nonempty_inter.mp ((x k).conflict (y k) ne)

theorem boundary_component (o : IsOpen U) (x : Plane) :
    frontier (connectedComponentIn U x) ⊆ frontier U := by
  rw [o.connectedComponentIn.frontier_eq,o.frontier_eq]
  rintro z ⟨a,b⟩
  refine ⟨closure_mono (connectedComponentIn_subset U x) a,fun zU => b ?_⟩
  obtain ⟨w,left,right⟩ := mem_closure_iff.mp a _ o.connectedComponentIn
    (mem_connectedComponentIn zU)
  rw [connectedComponentIn_eq right,← connectedComponentIn_eq left]
  exact mem_connectedComponentIn zU

/-- There is one interior domain. Applying this to the closed
exterior gives the other. -/
theorem domain (cl : IsClosed A) (s : SimpleBoundary A)
    (inside : (interior A).Nonempty) (out : A ≠ univ) : IsConnected (interior A) := by
  obtain ⟨x,hx⟩ := inside
  suffices connectedComponentIn (interior A) x = interior A by
    exact this ▸ (isConnected_connectedComponentIn_iff.mpr hx)
  refine Subset.antisymm (connectedComponentIn_subset _ _) fun y hy => ?_
  have e (z) : frontier (connectedComponentIn (interior A) z) ⊆ frontier A :=
    (boundary_component isOpen_interior z).trans frontier_interior_subset
  have d (z) : Disjoint (connectedComponentIn (interior A) z) Aᶜ :=
    disjoint_compl_right.mono_left ((connectedComponentIn_subset _ _).trans interior_subset)
  obtain ⟨a,u,v⟩ := two_banks s isOpen_interior.connectedComponentIn isOpen_interior.connectedComponentIn
    cl.isOpen_compl (e x) (e y) (frontier_compl A).subset
    ⟨x,mem_connectedComponentIn hx⟩ ⟨y,mem_connectedComponentIn hy⟩ (nonempty_compl.mpr out)
    (d x) (d y)
  rw [connectedComponentIn_eq u,← connectedComponentIn_eq v]
  exact mem_connectedComponentIn hy

/-- A constant inside bit on an embedded polygon. The closed set may
be unbounded. Consistency at flat vertices uses the same trace. -/
theorem orientation (P : Set Plane) {n : ℕ} (v : Fin n → Plane)
    (hn : 3 ≤ n) (hv : Function.Injective v)
    (hb : frontier P = ⋃ k, ProblemStatement.edge v k)
    (hs : ∀ k l, k ≠ l → ∀ x ∈ ProblemStatement.edge v k ∩ ProblemStatement.edge v l,
      (x = v k ∨ x = v (ProblemStatement.next k)) ∧
      (x = v l ∨ x = v (ProblemStatement.next l)))
    (hc : IsClosed P) (hr : closure (interior P) = P) :
    ∃ l : Bool, ∀ k t, 0 < t → t < 1 →
      SideAt P (v k) (v (ProblemStatement.next k))
        (edgePoint (v k) (v (ProblemStatement.next k)) t) l := by
  have f : (frontier P).Nonempty := by
    let k : Fin n := ⟨0,by omega⟩
    rw [hb]
    exact ⟨_,mem_iUnion.mpr ⟨k,left_mem_segment ℝ (v k) (v (ProblemStatement.next k))⟩⟩
  obtain ⟨p,q⟩ := nonempty_frontier_iff.mp f
  have u : (interior P).Nonempty := by rwa [← closure_nonempty_iff,hr]
  have sub : frontier (interior P) ⊆ ⋃ k, ProblemStatement.edge v k := hb ▸ frontier_interior_subset
  obtain ⟨l,z⟩ := bank_trace isOpen_interior u (by rwa [hr]) hn hv sub hs
  have dual : frontier Pᶜ ⊆ ⋃ k, ProblemStatement.edge v k := by rw [frontier_compl,hb]
  have miss : closure Pᶜ ≠ univ := by
    rw [closure_compl]
    exact compl_ne_univ.mpr u
  obtain ⟨r,y⟩ := bank_trace hc.isOpen_compl (nonempty_compl.mpr q) miss hn hv dual hs
  have diff : r = (!l) := by
    by_contra not
    have e : r = l := by cases r <;> cases l <;> simp_all
    subst r
    let i : Fin n := ⟨0,by omega⟩
    exact (z i).conflict (y i) (hv.ne (next_ne_self hn i).symm)
      (disjoint_compl_right.mono_left interior_subset)
  subst r
  refine ⟨l,fun i t h k => ?_⟩
  have a := inside_point (a := v i) (b := v (N i)) t h k
  exact (z i _ a).sideAt (Eventually.mono (y i _ a) fun _ w x g => w x (interior_subset g))
    (hv.ne (next_ne_self hn i).symm)

end
end PolygonDissection.Research.RowGraph.Secant
end

section
-- Source: PolygonDissection/Research/RowGraph/RegularFrame.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.SignTransfer

/-! # Regular polygons specified by their centre and one vertex

The radius vector is any nonzero complex number. Complex multiplication
is only a notation for a pair of real coordinates and a similarity.
The host is an ordinary convex hull in PD's plane.
-/
namespace PolygonDissection.Research.RowGraph.RegularHull
open ProblemStatement Aligned Conjugates
open scoped Classical BigOperators ComplexConjugate Real
noncomputable section

variable {n : ℕ} {c a : ℂ}

/-- The conversion back to PD's coordinate plane. -/
def pt (z : ℂ) : Plane := (z.re,z.im)

@[simp] theorem coord_pt (z : ℂ) : coord (pt z) = z := rfl
@[simp] theorem pt_coord (p : Plane) : pt (coord p) = p := rfl

def radial (a : ℂ) (i : Fin n) := a * step n ^ i.val
def vertex (c a : ℂ) (n : ℕ) (i : Fin n) := pt (c + radial a i)
def polygon (c a : ℂ) (n : ℕ) := convexHull ℝ (Set.range (vertex c a n))
def frame (c a : ℂ) (i : Fin n) (p : Plane) := (coord p - c) / radial a i
def sideLength (a : ℂ) (n : ℕ) := ‖a‖ * ‖step n - 1‖

theorem radial_norm (a : ℂ) (i : Fin n) : ‖radial a i‖ = ‖a‖ := by
  rw [radial,norm_mul,unit_power,mul_one]

theorem radial_ne (ha : a ≠ 0) (i : Fin n) : radial a i ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [radial_norm]; exact norm_ne_zero_iff.mpr ha)

theorem radial_next (a : ℂ) (i : Fin n) :
    radial a (ProblemStatement.next i) = radial a i * step n := by
  rw [radial,ProblemStatement.next,← step_mod (Nat.zero_lt_of_lt i.isLt),pow_succ,radial,mul_assoc]


theorem vertex_injective (ha : a ≠ 0) (c : ℂ) (n : ℕ) :
    Function.Injective (vertex c a n) := by
  intro i j h
  have hv := congrArg coord h
  simp only [vertex,coord_pt,radial,add_right_inj,mul_right_inj' ha] at hv
  exact Fin.ext ((step_primitive (Nat.zero_lt_of_lt i.isLt)).pow_inj i.isLt j.isLt hv)

theorem next_next (h : 3 ≤ n) (i : Fin n) :
    ProblemStatement.next (ProblemStatement.next i) ≠ i := by
  intro e
  have a := radial_next (1:ℂ) (ProblemStatement.next i)
  rw [e,radial_next,mul_assoc,← sq] at a
  have b := mul_left_cancel₀ (radial_ne (a:=1) one_ne_zero i) ((mul_one _).trans a)
  exact (not_le_of_gt (show 2 < n by omega))
    (Nat.le_of_dvd (by decide : 0 < 2)
      (((step_primitive (by omega : 0 < n)).pow_eq_one_iff_dvd _).mp b.symm))

theorem side_pos (ha : a ≠ 0) (h : 3 ≤ n) : 0 < sideLength a n :=
  mul_pos (norm_pos_iff.mpr ha)
    (norm_pos_iff.mpr (sub_ne_zero.mpr ((step_primitive (by omega : 0 < n)).ne_one (by omega))))

theorem frame_coord (ha : a ≠ 0) (c : ℂ) (i : Fin n) (p : Plane) :
    coord p = c + radial a i * frame c a i p := by
  rw [frame,mul_div_cancel₀ _ (radial_ne ha _)]
  abel

theorem frame_vertex (ha : a ≠ 0) (c : ℂ) (i : Fin n) :
    frame c a i (vertex c a n i) = 1 := by
  rw [frame,vertex,coord_pt,add_sub_cancel_left,div_self (radial_ne ha _)]

theorem frame_next_vertex (ha : a ≠ 0) (c : ℂ) (i : Fin n) :
    frame c a i (vertex c a n (ProblemStatement.next i)) = step n := by
  rw [frame,vertex,coord_pt,add_sub_cancel_left,radial_next,mul_div_cancel_left₀ _ (radial_ne ha _)]

theorem frame_next (c a : ℂ) (i : Fin n) (p : Plane) :
    frame c a (ProblemStatement.next i) p = conj (step n) * frame c a i p := by
  rw [frame,radial_next,frame,div_mul_eq_div_div,div_eq_mul_inv _ (step n),
    Complex.inv_eq_conj (z := step n) (rot_norm _),mul_comm]

theorem frame_unit (ha : a ≠ 0) (c : ℂ) (i j : Fin n) :
    ‖frame c a i (vertex c a n j)‖ = 1 := by
  rw [frame,vertex,coord_pt,add_sub_cancel_left,norm_div,radial_norm,radial_norm,
    div_self (norm_ne_zero_iff.mpr ha)]

theorem frame_root (ha : a ≠ 0) (c : ℂ) (i j : Fin n) :
    ∃ k < n, frame c a i (vertex c a n j) = step n ^ k := by
  have hn := Nat.zero_lt_of_lt i.isLt
  refine ⟨(n+j.val-i.val)%n,Nat.mod_lt _ hn,?_⟩
  rw [← step_mod hn,frame,vertex,coord_pt,add_sub_cancel_left,
    div_eq_iff (radial_ne ha _),radial,radial,mul_left_comm,← pow_add,
    Nat.sub_add_cancel (by omega),pow_add,(step_primitive hn).pow_eq_one,one_mul]

theorem coord_smul (r : ℝ) (p : Plane) : coord (r • p) = (r:ℂ) * coord p := by
  apply Complex.ext <;> simp [coord,Complex.mul_re,Complex.mul_im]

theorem coord_add (p q : Plane) : coord (p + q) = coord p + coord q := rfl

theorem coord_sum {ι : Type*} (S : Finset ι) (p : ι → Plane) :
    coord (∑ i ∈ S, p i) = ∑ i ∈ S, coord (p i) := by
  let F : Plane →+ ℂ := ⟨⟨coord,rfl⟩,coord_add⟩
  exact map_sum F _ _

theorem frame_affine (c a : ℂ) (i : Fin n) (p q : Plane)
    {r s : ℝ} (sum : r + s = 1) :
    frame c a i (r • p + s • q) = r • frame c a i p + s • frame c a i q := by
  rw [frame,coord_add,coord_smul,coord_smul,frame,frame,Complex.real_smul,Complex.real_smul]
  rw [show s = 1-r by linarith]
  push_cast
  ring

theorem continuous_coord : Continuous coord := by
  have eq : coord = fun p => (p.1:ℂ) + (p.2:ℂ) * Complex.I :=
    funext fun p => (Complex.re_add_im (coord p)).symm
  rw [eq]
  fun_prop

theorem continuous_frame (c a : ℂ) (i : Fin n) : Continuous (frame c a i) :=
  (continuous_coord.sub continuous_const).div_const _

end
end PolygonDissection.Research.RowGraph.RegularHull
end

section
-- Source: PolygonDissection/Research/RowGraph/Scale.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.SignTransfer

/-! # Separation of the side lengths of distinct regular polygons

The pairs (3,6) and (4,12) are exceptional for the sign argument. Use
two embeddings of the 24th cyclotomic field which agree at order 12
and have opposite values at an eighth root. The real fixed field
contains √3 but not √2.
-/
namespace PolygonDissection.Research.RowGraph
open Aligned
open scoped ComplexConjugate Real Classical
noncomputable section
namespace Conjugates
open UnitSigns

theorem eighth : step 8 ^ 13 = -step 8 := by
  rw [step_mod (by decide : 0 < 8)]
  have h : step 8 ^ 4 = -1 := by
    rw [step_pow]
    norm_num
  change step 8 ^ (4+1) = _
  rw [pow_succ,h,neg_one_mul]

theorem special :
    ∃ A : Subfield ℝ, (∀ d : ℕ, d ∣ 12 → 2 / (d:ℝ) ∈ allowed A) ∧
      Real.sqrt 3 ∈ A ∧ Real.sqrt 2 ∉ A := by
  have hn : 0 < 24 := by decide
  obtain ⟨E,inst,i,j,z⟩ := pair hn (by decide : Nat.Coprime 13 24)
  have h (d : ℕ) (hd : d ∣ 12) : Links i j (step d) (step d) := by
    have e := z.reduce hn (hd.trans (by decide : 12 ∣ 24))
    have pow := ((step_primitive (Nat.pos_of_dvd_of_pos hd (by decide))).pow_eq_one_iff_dvd 12).mpr hd
    rw [show 13 = 12+1 by rfl,pow_succ,pow,one_mul] at e
    exact e
  let A := fixed i j
  have turn (d : ℕ) (hd : d ∣ 12) : 2 / (d:ℝ) ∈ allowed A :=
    (h d hd).fixed_turn (by simpa using h 4 (by decide))
  refine ⟨A,turn,?_,?_⟩
  · have c : (step 12).re ∈ A := (turn 12 (by decide)).1
    rw [step,re_rot,show 2/(↑(12:ℕ):ℝ) * π = π/6 by push_cast; ring,
      Real.cos_pi_div_six] at c
    simpa using A.add_mem c c
  intro bad
  have e := z.reduce hn (by decide : 8 ∣ 24)
  rw [eighth] at e
  have f := e.re (rot_norm _) (by rw [norm_neg]; exact rot_norm _)
  have c : (step 8).re ∈ A := by
    rw [step,re_rot,show 2/(↑(8:ℕ):ℝ) * π = π/4 by push_cast; ring,Real.cos_pi_div_four]
    exact A.div_mem bad (by simpa only [one_add_one_eq_two] using A.add_mem A.one_mem A.one_mem)
  have k := Complex.ofReal_injective (f.unique (mem_fixed.mp c))
  rw [Complex.neg_re,step,re_rot,show 2/(↑(8:ℕ):ℝ) * π = π/4 by push_cast; ring,
    Real.cos_pi_div_four] at k
  linarith [show 0 < Real.sqrt 2 by positivity]

theorem no_root_two {A : Subfield ℝ} (bad : Real.sqrt 2 ∉ A)
    {x : ℝ} (hx : x ∈ A) (sq : x^2 = 2) : False := by
  have e := sq.trans (Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with eq|eq
  · exact bad (eq ▸ hx)
  exact bad (by simpa [eq] using A.neg_mem hx)

theorem three_six {r : ℝ}
    (area : (3:ℝ) * slope (step 3) = 6 * slope (step 6) * r^2) :
    (2 * Real.sqrt 3 * r)^2 = 2 := by
  have e : 3 * slope (step 3) = slope (step 6) := by
    simp only [Aligned.slope,step,re_rot,im_rot]
    push_cast
    rw [show 2/(3:ℝ)*π = π - π/3 by ring,show 2/(6:ℝ)*π = π/3 by ring,
      Real.sin_pi_sub,Real.cos_pi_sub,Real.cos_pi_div_three]
    ring
  have h : 1 = 6*r^2 := by
    apply mul_left_cancel₀ (slope_pos (by decide : 3 ≤ 6)).ne'
    linear_combination area - e
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]
  linarith

theorem four_twelve {r : ℝ}
    (area : (4:ℝ) * slope (step 4) = 12 * slope (step 12) * r^2) :
    ((3 + Real.sqrt 3) * r)^2 = 2 := by
  have a : slope (step 4) = 1 := by simp [Aligned.slope]
  have b : slope (step 12) = 2 + Real.sqrt 3 := by
    simp only [Aligned.slope,step,re_rot,im_rot]
    push_cast
    rw [show 2/(12:ℝ)*π = π/6 by ring,Real.cos_pi_div_six,Real.sin_pi_div_six]
    ring
  have t : (3 + Real.sqrt 3)^2 = 6 * (2 + Real.sqrt 3) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (3:ℝ) by norm_num)]
  rw [mul_pow,t]
  rw [a,b] at area
  linarith

theorem separation_lt {m n : ℕ} (hm : 3 ≤ m) (lt : m < n) {r : ℝ}
    (area : m * slope (step m) = n * slope (step n) * r^2) :
    ∃ A : Subfield ℝ, 2 / (m:ℝ) ∈ allowed A ∧ 2 / (n:ℝ) ∈ allowed A ∧ r ∉ A := by
  rcases classification hm lt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨s,co,diff⟩
  · obtain ⟨A,turn,h,k⟩ := special
    refine ⟨A,turn _ (by decide),turn _ (by decide),fun hr => ?_⟩
    have two : (2:ℝ) ∈ A := by simpa only [one_add_one_eq_two] using A.add_mem A.one_mem A.one_mem
    exact no_root_two k (A.mul_mem (A.mul_mem two h) hr) (three_six (by simpa using area))
  · obtain ⟨A,turn,h,k⟩ := special
    refine ⟨A,turn _ (by decide),turn _ (by decide),fun hr => ?_⟩
    have three : (3:ℝ) ∈ A := by simpa using SubfieldClass.ratCast_mem A (3 : ℚ)
    exact no_root_two k (A.mul_mem (A.add_mem three h) hr) (four_twelve (by simpa using area))
  exact sign_separation hm (by omega) co diff area

theorem normalize {a b L M : ℝ} (h : 0 < L) (e : a * L^2 = b * M^2) :
    a = b * (M/L)^2 := by
  rw [div_pow,← mul_div_assoc,← e,mul_div_cancel_right₀ _ (by positivity)]

/-- No field separation, irrationality or scale condition is assumed. -/
theorem separation {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (ne : m ≠ n)
    {L M : ℝ} (hL : 0 < L) (hM : 0 < M)
    (area : m * slope (step m) * L^2 = n * slope (step n) * M^2) :
    ∃ A : Subfield ℝ, 2 / (m:ℝ) ∈ allowed A ∧ 2 / (n:ℝ) ∈ allowed A ∧ M / L ∉ A := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact separation_lt hm lt (normalize hL area)
  obtain ⟨A,a,b,out⟩ := separation_lt hn gt (normalize hM area.symm)
  exact ⟨A,b,a,fun hr => out (by simpa using A.inv_mem hr)⟩

end Conjugates
end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/LeafProjectedRigidFaces.lean
-- import hoisted: import PolygonDissection.LeafProjectedFaceBalance
-- import hoisted: import PolygonDissection.LeafTrueEdgeSide

/-! Congruence of the projected owner sums follows from the original rigid
motion. Neither the exterior nor a numbering of the pieces is transported. -/
namespace PolygonDissection.LeafProjectedArea

open Set ProblemStatement LeafRawPlacement LeafRigidOrientation LeafActualCongruence
open LeafCornerOccurrences LeafTrueRuns LeafTruePermutation OrientedArea
open scoped BigOperators Classical
noncomputable section

variable {A : Type*} [Fintype A] {Q U : Option A → Set Plane}
variable (w : Raw Q) (s : Raw U)

/-- Restrict the existing genuine edge system to one specified face. -/
def onOwner (i : Option A) :
    EdgeSystem (fun _ : Unit => Q i) (FaceStops w i) where
  owner _ := ()
  p x := w.edges.p x.val
  q x := w.edges.q x.val
  edge x := by
    have he := w.edges.edge x.val
    change LeafTrueEdges.trueEdge (Q x.val.val.1) _ _ at he
    rwa [x.property] at he
  covers _ a b h := by
    obtain ⟨x,hx,he⟩ := w.edges.covers i a b h
    exact ⟨⟨x,hx⟩,rfl,he⟩
  unique x y _ h := Subtype.ext (w.edges.unique x.val y.val (x.property.trans y.property.symm) h)

def MatrixOver (K : Subfield ℝ) (f : RigidMotion) : Prop :=
  (colX f).1 ∈ K ∧ (colY f).1 ∈ K ∧ (colX f).2 ∈ K ∧ (colY f).2 ∈ K

theorem rigid_face_value (K : Subfield ℝ) (ℓ : ℝ →ₗ[K] K) (i j : Option A) (f : RigidMotion)
    (cw : ∀ k, IsClosed (Q k)) (rw' : ∀ k, closure (interior (Q k)) = Q k)
    (cs : ∀ k, IsClosed (U k)) (rs : ∀ k, closure (interior (U k)) = U k)
    (hf : f.toEquiv '' Q i = U j) (hm : MatrixOver K f) :
    faceValue s K ℓ j = faceValue w K ℓ i := by
  classical
  let E := onOwner w i
  let T := onOwner s j
  let e := congrEquiv E T (fun _ => f) (fun _ => hf)
  let n : Equiv.Perm (FaceStops w i) := (truePerm w.data).subtypeEquiv
    (fun x => by change x.val.1 = i ↔ (nextTrue w.data x).val.1 = i; rw [nextTrue_owner])
  let a : K := ⟨_,hm.1⟩
  let b : K := ⟨_,hm.2.1⟩
  let c : K := ⟨_,hm.2.2.1⟩
  let d : K := ⟨_,hm.2.2.2⟩
  let h := project K ℓ (f.toEquiv (0,0))
  have hp (x : Plane) : project K ℓ (f.toEquiv x) = affine a b c d h (project K ℓ x) := by
    have lin (k : K) (z : ℝ) : ℓ (z * (k : ℝ)) = k * ℓ z := by
      rw [mul_comm]; exact map_smul ℓ k z
    rw [coordinate_affine f x]
    apply Prod.ext
    · change ℓ ((f.toEquiv (0,0)).1 + x.1 * (a : ℝ) + x.2 * (b : ℝ)) = _
      simp [map_add,lin,affine,project,h]; ring
    · change ℓ ((f.toEquiv (0,0)).2 + x.1 * (c : ℝ) + x.2 * (d : ℝ)) = _
      simp [map_add,lin,affine,project,h]; ring
  let flip := decide (orientation f ≠ 1)
  apply ProjectedCyclicCongruence.signed_congruent_sum n e
    (fun x => project K ℓ (E.p x)) (fun y => project K ℓ (T.p y)) (fun y => project K ℓ (T.q y))
    a b c d h flip
  · apply Subtype.ext
    have he : (↑(a*d-b*c) : ℝ) = orientation f := by
      simp [a,b,c,d,orientation,AffineSectorTransport.det,mul_comm]
    rcases orientation_cases f with ho | ho
    · simpa only [flip,ho,ne_self_iff_false,decide_false,Bool.false_eq_true,if_false,
        Subfield.coe_one] using he.trans ho
    · have hn : orientation f ≠ 1 := by rw [ho]; norm_num
      simpa [flip,hn] using he.trans ho
  · intro x
    have hy := (matchFun_spec E T (fun _ => f) (fun _ => hf) x).2
    have owner : f.toEquiv '' Q x.val.val.1 = U (e x).val.val.1 := by
      rw [x.property,(e x).property,hf]
    have ends := LeafTrueEdgeSide.oriented_ends w cw rw' s x.val (e x).val f cs rs owner hy
    change (project K ℓ (s.edges.p (e x).val),project K ℓ (s.edges.q (e x).val)) = _
    rcases orientation_cases f with ho | ho
    · rw [if_pos ho] at ends
      simp only [flip,ho,ne_self_iff_false,decide_false,Bool.false_eq_true,if_false]
      exact Prod.ext ((congrArg (project K ℓ) (congrArg Prod.fst ends)).trans (hp _))
        ((congrArg (project K ℓ) (congrArg Prod.snd ends)).trans (hp _))
    · rw [if_neg (by rw [ho]; norm_num)] at ends
      have hfneg : flip = true := decide_eq_true (by rw [ho]; norm_num : orientation f ≠ 1)
      rw [if_pos hfneg]
      exact Prod.ext ((congrArg (project K ℓ) (congrArg Prod.fst ends)).trans (hp _))
        ((congrArg (project K ℓ) (congrArg Prod.snd ends)).trans (hp _))

end
end PolygonDissection.LeafProjectedArea

#print axioms PolygonDissection.LeafProjectedArea.rigid_face_value
end
