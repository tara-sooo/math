-- MODIFIED source layout / imports for Lean 4.32.2 by the RegularJordan port.
-- Based on Kaito Ariga, kanicoro0/regular-polygon-dissection, 757b4a18eea87584707afe09edc34cd3d36325cd.
-- Apache-2.0. See the vendor license and attribution.
import Mathlib.LinearAlgebra.AffineSpace.Combination
import PortedPolygonal.Chunk000
import PortedPolygonal.Chunk001
import PortedPolygonal.Chunk002
import PortedPolygonal.Chunk003
import PortedPolygonal.Chunk004
import PortedPolygonal.Chunk007
import PortedPolygonal.Chunk008
import PortedPolygonal.Chunk009

section
-- Source: PolygonDissection/Research/RowGraph/RimEnds.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.SplitSides

/-! # The actual intervals at the two ends of each host side

The first and the last interval are distinct exactly on split
sides. If all marks are already used to split sides, these intervals
exhaust all free edges. No maximal run data are assumed.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

namespace Tiling
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
variable (B : Tiling H P) (w : Raw (withExterior H P))
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "X" => Corner w.data

variable (h : RayUnique w)
local notation "σ" => follow w h
open Equiv.Perm

open Finset
local notation "F" => Loose w

def nearEnd (s : Side w) (b : Bool) : F :=
  if b then gap w h s else roll w h (gap w h s)

def extreme (s : Side w) (b : Bool) := if b then w.edges.p s.val else w.edges.q s.val

def seam (s : Side w) := w.edges.q (lead w h s)

def span (i : F) := Real.sqrt (sqDist (w.edges.p i.val) (w.edges.q i.val))

theorem start_end (s : Side w) : (nearEnd w h s false).val = σ s.val := roll_gap w h s

theorem end_start (s : Side w) : σ (nearEnd w h s true).val = s.val :=
  gap_follow w h s

theorem same_end (s : Side w) (b : Bool) : (σ).SameCycle s.val (nearEnd w h s b).val := by
  cases b
  · rw [start_end];exact sameCycle_apply_right.mpr .rfl
  exact sameCycle_inv_apply_right.mpr .rfl

theorem outer_foot (s : Side w) (b : Bool) :
    foot w ((nearEnd w h s b).val,b) = extreme w s b := by
  cases b
  · exact (gap_reset w h s).2
  exact (gap_reset w h s).1

theorem ends_ne (s : Side w) : extreme w s false ≠ extreme w s true :=
  (w.edges.edge s.val).1.symm

theorem split_iff (s : Side w) :
    s ∈ splitSides w h ↔ nearEnd w h s false ≠ nearEnd w h s true := by
  rw [mem_split,Ne,Ne]
  apply not_congr
  have e : nearEnd w h s false = nearEnd w h s true ↔
      σ (nearEnd w h s false).val = σ (nearEnd w h s true).val :=
    Subtype.ext_iff.trans (σ).injective.eq_iff.symm
  rw [end_start,start_end] at e
  exact e.symm

theorem single_end {s : Side w} (one : s ∉ splitSides w h) (b c) :
    nearEnd w h s b = nearEnd w h s c := by
  have e := not_not.mp (mt (split_iff w h s).mpr one)
  cases b <;> cases c <;> first | rfl | exact e | exact e.symm

include B

theorem extreme_corner (s : Side w) (b : Bool) : extreme w s b ∈ corners w := by
  cases b
  · exact B.corner_out w _ s.property
  exact B.corner_in w _ s.property

theorem near_unique {s t : Side w} {b c} (e : nearEnd w h s b = nearEnd w h t c) : s = t := by
  apply Subtype.ext
  apply B.exterior_unique w h _ s.property t.property
  have r := same_end w h s b
  rw [e] at r
  exact r.trans (same_end w h t c).symm

theorem seam_mark {s : Side w} (split : s ∈ splitSides w h) : seam w h s ∈ marks w :=
  (mem_marks w).mpr (B.real_mark w h (s := s) (sameCycle_apply_right.mpr .rfl)
    (lead_ne w h s) ((mem_split w h).mp split))

theorem seam_unique {s t : Side w} (hs : s ∈ splitSides w h) (ht : t ∈ splitSides w h)
    (e : seam w h s = seam w h t) : s = t := by
  have g {x} (p : x ∈ splitSides w h) :=
    (mem_links w h).mp (B.first_links w h (mem_image_of_mem (lead w h) p))
  exact lead_injective w h (B.real_mark_injective w h (g hs) (g ht) e)

variable (sat : (splitSides w h).card = (marks w).card)
include sat

theorem split_next {s : Side w} (p : s ∈ splitSides w h) :
    σ (nearEnd w h s false).val = (nearEnd w h s true).val := by
  apply (σ).injective
  rw [end_start,start_end]
  exact B.chain_two w h sat s p

theorem inner_foot {s : Side w} (p : s ∈ splitSides w h) (b : Bool) :
    foot w ((nearEnd w h s b).val,!b) = seam w h s := by
  cases b
  · exact congrArg w.edges.q (start_end w h s)
  change w.edges.p (nearEnd w h s true).val = _
  rw [← B.split_next w h sat p,follow_point,start_end]
  rfl

theorem every_interval (i : F) : ∃ s b, nearEnd w h s b = i := by
  obtain ⟨j,a,t⟩ := (B.rim_cycle w h).mp (B.all_rim w h sat i)
  let s : Side w := ⟨j,t⟩
  let x := nearEnd w h s false
  let y := nearEnd w h s true
  have step : σ x.val = j ∨ σ x.val = y.val := by
    by_cases sp : s ∈ splitSides w h
    · exact .inr (B.split_next w h sat sp)
    rw [show x.val = σ s.val from start_end w h s]
    exact .inl (not_not.mp (mt (mem_split w h).mpr sp))
  have options := along_cycle a.symm (P := fun z => z = j ∨ z = x.val ∨ z = y.val)
    (.inl rfl) (by
      rintro z _ (rfl|rfl|rfl)
      · exact .inr (.inl (start_end w h s).symm)
      · exact step.imp_right Or.inr
      exact .inl (end_start w h s))
  rcases options with e|e|e
  · exact (i.property.1 (e.symm ▸ t)).elim
  · exact ⟨s,false,Subtype.ext e.symm⟩
  exact ⟨s,true,Subtype.ext e.symm⟩

end Tiling

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/RimVisits.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.JointCount
-- import hoisted: import PolygonDissection.Research.RowGraph.RimBlocks

/-! # A boundary mark in a tree reaches a corner of the same host

At a shared point on an open side the straight link is in a row
meeting the exterior. At such a mark the convex chord lies in the
boundary. In a tree the link lies on an open path. Row
separation then tells which host its two ends belong to.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

theorem Wiring.block_cycle {I : Type*} [Fintype I] (W : Wiring I) {x y}
    (s : W.next.SameCycle x y) : W.block x = W.block y := by
  obtain ⟨n,rfl⟩ := s.exists_nat_pow_eq
  clear s
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,W.block_next,ih]

namespace Diagram
variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane} {f : K → RigidMotion}
variable (D : Diagram H G P Q f)
open LeafPairTransport LeafActualVD LeafVDComponent
variable {L M : ℝ} (p : 0 < L)
local notation "N" => D.wiring p
local notation "F" => Cut.Class (Wiring.cut (D.wiring p))


theorem rim_block₁ (i : Loose D.t) (m : (N).mark (.inl i)) (e : D.t.edges.q i.val ∈ frontier H) :
    ∃ d, (N).join d = d ∧ (N).block d.1 = (N).block (.inl i) ∧ (N).kind d.1 = false := by
  have rim := D.left.rim_at_mark D.t D.ht ((D.mark_left p i).mp m) e
  obtain ⟨a,link⟩ := (D.left.has_gap D.t D.ht i).mp rim
  let j := RowGraph.gap D.t D.ht a
  refine ⟨(.inl j,true),(D.fix₁ p j true).mpr ((join_fixed D.t D.ht _).mpr
    (missing_gap _ _ _)),?_,D.wire_kind p (.inl j,true)⟩
  symm
  apply (N).block_cycle
  change ((N).toTrack.next).SameCycle (.inl i) (.inl j)
  rw [D.wire_track,tracks,(Track.inl _ _).cycle]
  exact link

theorem rim_block₂ (i : Loose D.s) (m : (N).mark (.inr i)) (e : D.s.edges.q i.val ∈ frontier G) :
    ∃ d, (N).join d = d ∧ (N).block d.1 = (N).block (.inr i) ∧ (N).kind d.1 = true := by
  have rim := D.right.rim_at_mark D.s D.hs ((D.mark_right p i).mp m) e
  obtain ⟨a,link⟩ := (D.right.has_gap D.s D.hs i).mp rim
  let j := RowGraph.gap D.s D.hs a
  refine ⟨(.inr j,true),(D.fix₂ p j true).mpr ((join_fixed D.s D.hs _).mpr
    (missing_gap _ _ _)),?_,D.wire_kind p (.inr j,true)⟩
  symm
  apply (N).block_cycle
  change ((N).toTrack.next).SameCycle (.inr i) (.inr j)
  rw [D.wire_track,tracks,(Track.inr _ _).cycle]
  exact link

theorem joint_block {k : Bool} {i : D.Intervals} (m : (N).mark i)
    (j : D.site (i,true) ∈ D.joints k) :
    ∃ d, (N).join d = d ∧ (N).block d.1 = (N).block i ∧ (N).kind d.1 = k := by
  obtain ⟨s,e⟩ := (D.mem_joints _ _).mp j
  subst k
  cases i with
  | inl i =>
    change Joint H P (D.t.edges.q i.val) at e
    exact D.rim_block₁ p i m e.1
  | inr i =>
    change Joint G Q (D.s.edges.q i.val) at e
    exact D.rim_block₂ p i m e.1

/-- If the rows are separated, any path in a vertex tree detects
exactly the shores present in that tree. This includes paths starting
on an internal row. No bound on the number of pieces is needed. -/
theorem tree_shore (sep : (N).Separated) {C : D.Cluster} (tree : D.disk C)
    {c : F} (tag : D.tag p c = C) (k : Bool) :
    ((N).part ((N).district c)).Meets k ↔ 0 < (C.val ∩ D.hostSet k).card := by
  let col (t : F) := ((N).part ((N).district t)).Meets k
  have test d (h : (N).join d = d) : col ((N).cut.cls d) ↔ D.side (D.site d) = k := by
    rw [← D.wire_kind p d]
    change ((N).part ((N).block d.1)).Meets k ↔ _
    rw [Wiring.meets_iff]
    exact ⟨fun ⟨e,i,j,r⟩ => ((N).one_shore sep h j i.symm).trans r,fun r => ⟨d,rfl,h,r⟩⟩
  rw [← D.has_visit p]
  constructor
  · intro m
    have live := D.tree_open p c (tag.symm ▸ tree)
    rw [Wiring.is_closed] at live
    push_neg at live
    obtain ⟨d,h,hd⟩ := live
    have e := (test d hd).mp (h.symm ▸ (show col c from m))
    exact ⟨c,tag,((N).visit_iff c k).mpr ⟨d,h,hd,(D.wire_kind p d).trans e⟩⟩
  rintro ⟨t,ht,v⟩
  obtain ⟨d,h,hd,kd⟩ := ((N).visit_iff _ _).mp v
  have e : col c = col ((N).cut.cls d) := D.tree_paint p tree col (by
    intro i j fi fj ij
    exact propext (by rw [test i fi,test j fj,ij])) tag ((congrArg (D.tag p) h).trans ht)
  exact Eq.mpr e ((test _ hd).mpr ((D.wire_kind p d).symm.trans kd))

theorem no_mixed_tree (sep : (N).Separated) {C : D.Cluster} (mix : D.mixed C) :
    ¬ D.disk C := by
  intro tree
  obtain ⟨c,e,_⟩ := (D.visits_left p _).mpr mix.1
  exact sep _ ⟨(D.tree_shore p sep tree e false).mpr mix.1,
    (D.tree_shore p sep tree e true).mpr mix.2⟩

theorem joint_tree (sep : (N).Separated) {C : D.Cluster} (tree : D.disk C)
    {k : Bool} {x : D.V} (mem : x ∈ C.val) (j : x ∈ D.joints k) :
    0 < (C.val ∩ D.hostSet k).card := by
  rcases D.joint_type j with cor|mark
  · exact Finset.card_pos.mpr ⟨x,Finset.mem_inter.mpr ⟨mem,cor⟩⟩
  obtain ⟨i,⟨hi,rfl⟩,_⟩ := D.single_mark p x mark
  let c := (N).cut.cls (i,true)
  have tag : D.tag p c = C := (D.tag_eq p _ _).mpr mem
  obtain ⟨d,fd,bd,kd⟩ := D.joint_block p hi j
  exact (D.tree_shore p sep tree tag k).mp (((N).meets_iff _ _).mpr ⟨d,bd,fd,kd⟩)

end Diagram

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/Conditional.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.RimParity
-- import hoisted: import PolygonDissection.Research.RowGraph.Account

/-! # The sharp budget on the original pair of tilings

This step separates the two direction and area obligations from all
the incidence, order, mark and circuit arguments.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation
open LeafRealAngleFiber LeafVDAngleBalance LeafRealPieces LeafVertexProjection
open LeafTreeSupport CornerDeletion
open scoped BigOperators
namespace Diagram
variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane} {f : K → RigidMotion}
variable (D : Diagram H G P Q f)

open LeafPairTransport LeafActualVD LeafVDComponent
variable {L : ℝ} (p : 0 < L)
local notation "N" => D.wiring p
local notation "F" => Cut.Class (Wiring.cut (D.wiring p))
open Finset

/-- Some free endpoint lies over a component with positive cycle rank. -/
def Visible := ∃ a : D.Ports, ¬ D.disk (D.cluster (D.vertex a.val))

theorem visible_class (visible : D.Visible) : ∃ c : F, ¬ D.disk (D.tag p c) := by
  obtain ⟨a,notTree⟩ := visible
  obtain ⟨d,rfl⟩ := D.encode.surjective a
  exact ⟨(N).cut.cls d,notTree⟩

/-- When every original corner lies over a tree, visibility supplies
a closed circuit. If one has an odd mark count, at least two such
circuits lie over the very same cornerless component. No uniform
angle, length or row inequality is used. -/
theorem tree_alternative (visible : D.Visible) (tree : ∀ C, D.hit C → D.disk C) :
    (N).EvenCycles ∧ (N).Loop ∨ ∃ C, ¬D.hit C ∧ 2 ≤ D.oddLoops p C := by
  by_cases zero : (N).EvenCycles
  · obtain ⟨c,nd⟩ := D.visible_class p visible
    have h : ¬0 < D.r (D.tag p c) + D.sCount (D.tag p c) := fun t => nd (tree _ t)
    exact .inl ⟨zero,c,D.no_corners_closed p c (by omega) (by omega)⟩
  unfold Wiring.EvenCycles at zero
  push_neg at zero
  obtain ⟨c,hc,h⟩ := zero
  let C := D.tag p c
  have miss : ¬D.hit C := fun t => D.tree_open p c (tree _ t) hc
  have le : ((N).record c).odd ≤ D.returns p C :=
    in_fibre (D.tag p) (fun t => ((N).record t).odd) (x := c) rfl
  have par := (D.missed p miss).2.2
  refine .inr ⟨C,miss,?_⟩
  have eq : D.oddLoops p C = D.returns p C := by
    refine sum_congr rfl fun d hd => if_pos ?_
    simp only [Finset.mem_filter] at hd
    have e : D.tag p d = C := hd.2
    unfold hit at miss
    apply D.no_corners_closed p d <;> rw [e] <;> omega
  omega

variable {m n : ℕ} (a : Equiangular H m) (b : Equiangular G n)
variable (pay : Wiring.Pays (D.wiring p))
include pay

/-- If all original corners are on trees, visibility supplies a closed
circuit. Either a missed component has two odd circuits, or the row
inequality itself has two units to spare. -/
theorem all_on_trees (visible : D.Visible) (tree : ∀ C, D.hit C → D.disk C) :
    2 ≤ D.residue p ∨ ∃ C, ¬D.hit C ∧ 2 ≤ D.returns p C := by
  rcases D.tree_alternative p visible tree with ⟨even,c,hc⟩|⟨C,miss,two⟩
  · exact .inl (D.residue_closed p pay even c hc)
  exact .inr ⟨C,miss,two.trans (D.oddLoops_le p C)⟩

include a b
theorem combine (visible : D.Visible) :
    (m : ℤ) + n + 6 - W m n ≤ 4 * Fintype.card K := by
  obtain ⟨x,y,hx,hy,total,slack⟩ := coefficients m n
  let loss (C : D.Cluster) := (D.summary p C).defect m n x y
  have local' (C) := D.component_lower p a b hx hy total C
  have le (C) (_ : C ∈ (univ : Finset D.Cluster)) : D.floor C ≤ loss C := (local' C).1
  have nn (C) (hc : C ∈ (univ : Finset D.Cluster)) := (D.floor_nonneg C).trans (le C hc)
  have rows := D.residue_nonneg p pay
  have v := sum_le_sum le
  have r : (0 : ℝ) ≤ D.residue p := by exact_mod_cast rows
  let gap := 4 * (Fintype.card K : ℤ) - m - n - 4 + W m n
  have eq : ∑ C, loss C + D.residue p = (gap : ℝ) := D.decomposition p a b total
  by_contra! small
  have cap : (gap : ℝ) ≤ 1 := by exact_mod_cast (show gap ≤ 1 by unfold gap; omega)
  by_cases trees : ∀ C, D.hit C → D.disk C
  · rcases D.all_on_trees p pay visible trees with two|⟨C,miss,two⟩
    · have h : (2 : ℝ) ≤ D.residue p := by exact_mod_cast two
      linarith [sum_nonneg nn]
    have h : (2 : ℝ) ≤ D.returns p C := by exact_mod_cast two
    have lo : (D.returns p C : ℝ) ≤ loss C := D.missed_bound p miss
    linarith [single_le_sum nn (mem_univ C)]
  push_neg at trees
  obtain ⟨C,hit,nd⟩ := trees
  have lower : 1 ≤ ∑ i, D.floor i := by
    have l := single_le_sum (f := D.floor) (fun i _ => D.floor_nonneg i) (mem_univ C)
    rwa [floor,if_pos ⟨hit,nd⟩] at l
  have one : gap = 1 := by exact_mod_cast (show (gap : ℝ) = 1 by linarith)
  have sat := (sum_eq_sum_iff_of_le le).mp (by linarith)
  have w := ((local' C).2 (sat C (mem_univ C))).1 hit nd
  obtain ⟨odd,strict⟩ := odd_budget a.size b.size w one
  obtain ⟨sx,sy⟩ := slack strict
  have tight : D.residue p = 0 := by exact_mod_cast (show (D.residue p : ℝ) = 0 by linarith)
  apply odd
  rw [← D.left_size a]
  exact D.saturated_even p pay tight (fun i => ((local' i).2 (sat i (mem_univ i))).2 sx sy)

omit a b pay

theorem regular_bound {M : ℝ} (A : Regular H m L) (B : Regular G n M)
    (irr : Irrational (M / L)) (visible : D.Visible) :
    (m : ℤ) + n + 6 - W m n ≤ 4 * Fintype.card K :=
  D.combine A.pos A.toEquiangular B.toEquiangular
    ((D.wiring A.pos).pays (D.wiring_ordered A.toEquilateral B.toEquilateral) irr) visible

end Diagram

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/HexBudget.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Account

/-! # Euler budgets for triangle–hexagon and square–hexagon tilings

The local units are 60 and 30 degrees respectively. At equality
every component with a host corner is a tree, and every other
component has Euler characteristic zero.
-/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

variable {L M : ℝ} {m : ℕ}

theorem triangle_units (a : Equiangular H 3) (b : Equiangular G 6) (C : D.Cluster) :
    (D.r C + D.sCount C) % 3 = 0 ∧
      (D.r C + 4*D.sCount C + 3*D.eCount C) % 6 = 0 := by
  obtain ⟨_,eq⟩ := D.regular_units a b C 3 1 2 (by norm_num) (by norm_num)
  omega

theorem square_units (a : Equiangular H 4) (b : Equiangular G 6) (C : D.Cluster) :
    D.r C % 2 = 0 ∧ D.sCount C % 3 = 0 ∧
      (3*D.r C + 8*D.sCount C + 6*D.eCount C) % 12 = 0 := by
  obtain ⟨_,eq⟩ := D.regular_units a b C 6 3 4 (by norm_num) (by norm_num)
  omega

variable (a : Equiangular H m) (b : Equiangular G 6) (sizes : m = 3 ∨ m = 4)

def hexLoad (m : ℕ) (C : D.Cluster) : ℤ :=
  (m - 1 : ℤ) * D.r C + 2 * D.sCount C

include a b sizes

theorem load_lower (C : D.Cluster) :
    6 * chi D.source C.val ≤ D.hexLoad m C := by
  have t := D.chi_le C
  have e := D.disk_corners C
  unfold disk at e
  unfold hexLoad
  rcases sizes with rfl|rfl
  · have h := D.triangle_units a b C
    omega
  have h := D.square_units a b C
  omega

theorem load_sum (three : Fintype.card K = 3) :
    ∑ C, (D.hexLoad m C - 6 * chi D.source C.val) =
      3 * ((m:ℤ) + 2 - D.marks.card) := by
  have h := D.euler_marks
  rw [D.left_size a,D.right_size b,three] at h
  unfold hexLoad r sCount
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← Nat.cast_sum,← Nat.cast_sum,
    D.sum_card,D.sum_card,D.left_size a,D.right_size b,D.sum_chi]
  rcases sizes with rfl|rfl <;> omega

theorem hex_budget (three : Fintype.card K = 3) : D.marks.card ≤ m+2 := by
  have n := sum_nonneg (s := univ) (fun C _ => sub_nonneg.mpr (D.load_lower a b sizes C))
  rw [D.load_sum a b sizes three] at n
  omega

theorem loaded (three : Fintype.card K = 3) (full : D.marks.card = m+2) (C : D.Cluster) :
    D.hexLoad m C = 6 * chi D.source C.val ∧
      (D.hit C ↔ D.disk C) ∧ (¬ D.hit C → chi D.source C.val = 0) := by
  have z : ∑ C, (D.hexLoad m C - 6 * chi D.source C.val) = 0 := by
    rw [D.load_sum a b sizes three];omega
  have h := sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun C _ => sub_nonneg.mpr (D.load_lower a b sizes C))).mp z C (mem_univ _))
  refine ⟨h,⟨?_,D.disk_corners C⟩,?_⟩
  · unfold hit disk
    have k := D.chi_le C
    unfold hexLoad at h
    rcases sizes with rfl|rfl <;> omega
  unfold hit
  unfold hexLoad at h
  rcases sizes with rfl|rfl <;> omega

omit a b sizes in
theorem triangle_palette (a : Equiangular H 3) (b : Equiangular G 6)
    (three : Fintype.card K = 3) (full : D.marks.card = 5) (C : D.Cluster) :
    (D.disk C ∧ D.r C + D.sCount C = 3 ∧ (D.r C + D.eCount C) % 2 = 0) ∨
    (chi D.source C.val = 0 ∧ D.r C = 0 ∧ D.sCount C = 0 ∧ D.eCount C % 2 = 0) := by
  obtain ⟨l,h,g⟩ := D.loaded a b (.inl rfl) three full C
  have u := D.triangle_units a b C
  unfold hexLoad at l
  by_cases e : D.hit C
  · left
    have k := h.mp e
    unfold disk at *
    omega
  right
  have t := g e
  unfold hit at e
  omega

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/PureTrees.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.TreeLattice
-- import hoisted: import PolygonDissection.Research.RowGraph.JointBudget

/-! # The hexagonal branch and the square path -/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open Tiling EndpointGeometry LeafVDComponent


open LeafTreeSupport LeafComponentRestriction LeafRigidCorners
open scoped Real

local notation "deg" => degree D.source D.target
local notation "mass" => angleSum D.source D.target D.angle
local notation "inc" => incident D.source D.target

variable {B : D.Cluster} (tree : D.disk B)

variable (b : Equiangular G 6) (r : D.r B = 0) (clean : D.eCount B = 0)
include b r clean

theorem hex_mass {x} (h : x ∈ B.val) :
    mass x = if x ∈ D.rightSet then 2/3 else 2 := by
  have nl : x ∉ D.leftSet := fun l =>
    Nat.ne_of_gt (card_pos.mpr ⟨_,mem_inter.mpr ⟨h,l⟩⟩) r
  split
  · next y => rw [D.bipartite.corner x (.inr y),D.right_turn b x y];norm_num
  next y =>
    exact (D.bipartite.other x nl y).resolve_left (fun j =>
      Nat.ne_of_gt (card_pos.mpr ⟨_,mem_inter.mpr ⟨h,(D.mem_marks _).mpr ⟨nl,y,j⟩⟩⟩) clean)

include tree

/-- An unmarked hexagon triple has exactly one unit of surplus
on the other shore. No bound on the number of owners is needed. -/
theorem hex_branch (s : D.sCount B = 3) :
    ∃ x ∈ B.val, D.side x = false ∧ 3 ≤ deg x := by
  have eq := D.pure_surplus B true false (D.right_turn b) r
  unfold disk at tree
  change (B.val ∩ D.rightSet).card = 3 at s
  rw [tree,clean] at eq
  norm_num [hostSet,s] at eq
  by_contra! no
  have neg : ∑ x ∈ B.val, D.surplus false x ≤ 0 := by
    apply sum_nonpos
    intro x m
    have nl : x ∉ D.leftSet := fun y =>
      Nat.ne_of_gt (card_pos.mpr ⟨_,mem_inter.mpr ⟨m,y⟩⟩) r
    have nm : x ∉ D.marks := fun y =>
      Nat.ne_of_gt (card_pos.mpr ⟨_,mem_inter.mpr ⟨m,y⟩⟩) clean
    rw [surplus,shoreSurplus]
    split
    · next h =>
      have nr : x ∉ D.rightSet := fun y =>
        Bool.noConfusion (h.symm.trans ((D.mem_right _).mp y).1)
      rw [if_neg (not_or.mpr ⟨nl,not_or.mpr ⟨nr,nm⟩⟩)]
      have := no x m h
      omega
    exact le_rfl
  have one : (∑ x ∈ B.val, D.surplus false x : ℤ) = 1 := by exact_mod_cast eq
  omega

theorem hex_angles {x} (h : x ∈ B.val) (side : D.side x = false) (fork : 3 ≤ deg x) :
    mass x = 2 ∧ ∀ e, inc x e → D.angle e = 2/3 := by
  have off : x ∉ D.rightSet := fun y => Bool.noConfusion
    (side.symm.trans ((D.mem_right _).mp y).1)
  have full := D.hex_mass b r clean h
  rw [if_neg off] at full
  have local' (z) (m : z ∈ B.val) : ∃ n : ℤ, mass z = n * (2/3) := by
    rw [D.hex_mass b r clean m]
    split
    · exact ⟨1,by norm_num⟩
    exact ⟨3,by norm_num⟩
  have lo (e) (i : inc x e) : 2/3 ≤ D.angle e := by
    obtain ⟨n,t⟩ := D.angle_lattice tree local' h i
    have p : (0:ℤ) < n := by exact_mod_cast (show (0:ℝ) < n by linarith [D.angle_pos e])
    have q : (1:ℝ) ≤ n := by exact_mod_cast (show (1:ℤ) ≤ n by omega)
    linarith
  obtain ⟨l,u⟩ := D.angle_floor lo
  have m : (3:ℝ) ≤ deg x := by exact_mod_cast fork
  exact ⟨full,u (by linarith)⟩

omit b r clean

/-- Only the original corners in this component, on either shore,
are required to be right angles. -/
def RightAngled (C : D.Cluster) :=
  ∀ y ∈ C.val, y ∈ D.leftSet ∨ y ∈ D.rightSet → D.turn y = 1/2

variable (rt : D.RightAngled B)
include rt

theorem quarter_angles {x} (hx : x ∈ B.val) (e) (i : inc x e) :
    D.angle e = 1/2 ∨ D.angle e = 3/2 := by
  have local' (y) (m : y ∈ B.val) : ∃ z : ℤ, mass y = z * (1/2) := by
    by_cases f : y ∈ D.leftSet ∨ y ∈ D.rightSet
    · exact ⟨1,by rw [D.bipartite.corner _ f,rt y m f];norm_num⟩
    rcases D.bipartite.other _ (not_or.mp f).1 (not_or.mp f).2 with j|j
    · exact ⟨2,by rw [j];norm_num⟩
    exact ⟨4,by rw [j];norm_num⟩
  obtain ⟨z,h⟩ := D.angle_lattice tree local' hx i
  have p : 0 < z := by exact_mod_cast (show (0:ℝ) < z by linarith [D.angle_pos e])
  have q : z < 4 := by exact_mod_cast (show (z:ℝ) < 4 by linarith [D.angle_limit e])
  interval_cases z
  · left; norm_num at h ⊢;linarith
  · exact ((D.genuine e).1 (by norm_num at h;linarith)).elim
  right;norm_num at h ⊢;linarith

/-- A tree with only right-angled host corners has valences 1, 2 and 4.
All leaves are original corners. The statement allows any finite
number of owners. -/
theorem quarter_valence {x} (h : x ∈ B.val) :
    deg x + (if x ∈ D.leftSet ∪ D.rightSet then 1 else 0) =
      2 + if deg x = 4 then 2 else 0 := by
  obtain ⟨k,u⟩ := D.quarter_count (D.quarter_angles tree rt h)
  have p := D.bipartite.valence_pos x
  by_cases f : x ∈ D.leftSet ∪ D.rightSet
  · rw [D.bipartite.corner _ (mem_union.mp f),rt x h (mem_union.mp f)] at u
    have small : deg x + 2*k = 1 := by
      apply Nat.cast_injective (R := ℝ)
      rw [← u]
      norm_num
    rw [if_pos f]
    split <;> omega
  obtain ⟨l,r⟩ := not_or.mp (mt mem_union.mpr f)
  have even : deg x + 2*k = 2 ∨ deg x + 2*k = 4 := by
    rcases D.bipartite.other x l r with t|t
    · left; apply Nat.cast_injective (R := ℝ); rw [← u,t]; norm_num
    right; apply Nat.cast_injective (R := ℝ); rw [← u,t]; norm_num
  rw [if_neg f]
  split <;> omega

/-- Each four-valent site contributes two extra leaves, counted
on the two shores together. -/
theorem right_angle_count :
    D.r B + D.sCount B = 2 + 2 * (B.val.filter fun x => deg x = 4).card := by
  have all := sum_congr (s₁ := B.val) rfl (fun _ h => D.quarter_valence tree rt h)
  rw [sum_add_distrib,degree_total D.source D.target B.val (D.cluster_closed B),
    sum_boole,filter_mem_eq_inter,Nat.cast_id,sum_add_distrib,← sum_filter,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul] at all
  have dis : Disjoint (B.val ∩ D.leftSet) (B.val ∩ D.rightSet) := by
    refine disjoint_left.mpr fun x l r => ?_
    exact Bool.noConfusion (((D.mem_left x).mp (mem_inter.mp l).2).1.symm.trans
      ((D.mem_right x).mp (mem_inter.mp r).2).1)
  rw [inter_union_distrib_left,card_union_of_disjoint dis] at all
  unfold disk chi at tree
  unfold r sCount
  omega

omit tree rt in
theorem rightAngled_of_rectangle (a : Equiangular H 4) (s : D.sCount B = 0) :
    D.RightAngled B := by
  rintro y m (l|r)
  · rw [D.left_turn a y l]; norm_num
  exact (Nat.ne_of_gt (card_pos.mpr ⟨_,mem_inter.mpr ⟨m,r⟩⟩) s).elim

omit rt
variable (a : Equiangular H 4) (s : D.sCount B = 0)
include a s

theorem square_path (cap : Fintype.card K ≤ 3) : D.r B = 2 := by
  have no (x) (_ : x ∈ B.val) : deg x ≠ 4 := by have := D.owners_bound x; omega
  have h := D.right_angle_count tree (D.rightAngled_of_rectangle a s)
  rwa [s,add_zero,filter_eq_empty_iff.mpr no,card_empty,mul_zero,add_zero] at h

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/WholeRow.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.RimVisits
-- import hoisted: import PolygonDissection.Research.RowGraph.ClusterPaths

/-! # Unmarked blocks of an ordered wiring consist of whole sides -/
namespace PolygonDissection.Research.RowGraph
open ProblemStatement LeafPairTransport LeafActualVD LeafSlotPairing LeafGeometricPairing
open scoped Classical
noncomputable section

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I) {α : ℝ} (o : W.Ordered α)
include o

theorem unmarked {i : I} (free : ∀ j, W.block j = W.block i → ¬ W.mark j) :
    W.gap i ∧ W.next i = i ∧ W.len i = |if W.kind i then α else 1| := by
  obtain ⟨k,hk,g⟩ : ∃ k, W.next.SameCycle i k ∧ W.gap k := by
    by_contra! n
    obtain ⟨_,_,_,_,_,_,j,hj,m⟩ := o.folds i n
    exact free j (W.block_cycle hj).symm m
  have s {j} (h : W.next.SameCycle k j) : j = k := by
    have t := h.trans (Equiv.Perm.SameCycle.apply_right (Equiv.Perm.SameCycle.refl _ _))
    apply (o.rim k g j h).2
    by_contra n
    exact free j (W.block_cycle (hk.trans h)).symm
      ⟨(o.rim k g j h).1.trans (o.rim k g _ t).1.symm,n⟩
  have hi := s hk.symm
  subst k
  have e := s (Equiv.Perm.SameCycle.apply_right (Equiv.Perm.SameCycle.refl W.next i))
  exact ⟨g,e,by rw [Track.len,← o.reset i g,e]⟩

end Wiring
namespace Diagram
open LeafVDComponent CornerDeletion
variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

def slotLength (d : D.Slots) : ℝ :=
  Real.sqrt (sqDist (LeafActualPairing.p D.T D.S d.1)
    (LeafActualPairing.q D.T D.S d.1))

theorem slotLength_congruent (d) : D.slotLength (D.congruent d) = D.slotLength d :=
  congrArg Real.sqrt (across_length _ D.T.p D.T.q D.S.p D.S.q
    (LeafActualCongruence.congrEquiv_length D.T D.S f D.move) d.1)

theorem slotLength_coincident (d) : D.slotLength (D.coincident d) = D.slotLength d :=
  congrArg Real.sqrt (overlap_length _ _ _
    (EndpointGeometry.opposite_unique _ _ D.ht D.hs) d.1)

theorem constant_length {B : D.Cluster} (tree : D.disk B) {l : ℝ}
    (all : ∀ i b, D.cluster (D.site (i,b)) = B → D.physicalLength i = l)
    (d) (h : D.cluster (D.vertex d) = B) : D.slotLength d = l := by
  refine D.extend_tree_value tree D.slotLength l D.slotLength_congruent
    D.slotLength_coincident ?_ d h
  rintro ⟨i,b⟩ e
  rw [D.encode_val]
  exact all i b e

end Diagram

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/IntegralShare.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.RimBlocks
-- import hoisted: import PolygonDissection.Research.RowGraph.Conditional

/-! # Discreteness of the weights on a single shore

Only the case where the sum of the two separate budgets wins
needs this accounting. We distinguish the per-component charge
from the actual count of straight marks.
-/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section


theorem pure_share {j r t : ℕ} {z : ℤ} (hj : 3 ≤ j) (le : r ≤ j)
    (eq : 2 * ((r : ℝ) / j) = z) (par : (r - z - t : ℤ) % 2 = 0) :
    (j % 2 = 1 → 0 < r → r = j) ∧
      ∃ w : ℕ, A j * (r / (j:ℝ)) = w ∧ (w + t) % 2 = 0 := by
  have hj' : 0 < (j:ℝ) := by positivity
  have nn : 0 ≤ (r:ℝ) / j := by positivity
  have l : (r:ℝ) / j ≤ 1 := (div_le_one hj').mpr (by exact_mod_cast le)
  have h0 : (0:ℤ) ≤ z := by exact_mod_cast (show 0 ≤ (z:ℝ) by linarith)
  have h2 : z ≤ 2 := by exact_mod_cast (show (z:ℝ) ≤ 2 by linarith)
  have ac := A_cases hj
  rcases (show z = 0 ∨ z = 1 ∨ z = 2 by omega) with h|h|h
  · subst z
    have zero : (r : ℝ) / j = 0 := by push_cast at eq; linarith
    have r0 : r = 0 := by
      have := (div_eq_iff hj'.ne').mp zero
      simpa using this
    refine ⟨by omega,0,?_,by omega⟩
    rw [zero,mul_zero,Nat.cast_zero]
  · subst z
    have half : (r : ℝ) / j = 1/2 := by push_cast at eq; linarith
    have r2 : 2 * r = j := by
      rw [← mul_div_assoc,div_eq_iff hj'.ne',Int.cast_one,one_mul] at eq
      exact_mod_cast eq
    refine ⟨by omega,A j / 2,?_,by omega⟩
    have twice : (2:ℝ) * (↑(A j/2 : ℕ) : ℝ) = A j := by
      exact_mod_cast (show 2 * (A j / 2) = A j by omega)
    rw [half]
    linarith
  subst z
  have whole : (r : ℝ) / j = 1 := by push_cast at eq; linarith
  have rj : r = j := by
    rw [div_eq_iff hj'.ne',one_mul] at whole
    exact_mod_cast whole
  exact ⟨fun _ _ => rj,A j,by rw [whole,mul_one],by omega⟩

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open LeafPairTransport LeafActualVD LeafVDComponent
variable {L M : ℝ} (p : 0 < L)
local notation "N" => D.wiring p
local notation "F" => Cut.Class (Wiring.cut (D.wiring p))
variable {m n : ℕ} (a : Equiangular H m) (b : Equiangular G n)

def share (m n : ℕ) (C : D.Cluster) : ℝ :=
  A m * (D.r C / (m:ℝ)) + A n * (D.sCount C / (n:ℝ))

def loss (m n : ℕ) (C : D.Cluster) : ℝ :=
  D.share m n C - 2 * chi D.source C.val + D.due p C

def gap (m n : ℕ) (C : D.Cluster) : ℝ :=
  D.share m n C - 2 * chi D.source C.val + D.eCount C

theorem loss_eq (C : D.Cluster) :
    D.loss p m n C = (D.summary p C).defect m n (A m) (A n) := by
  rw [Region.defect,D.cost_eq,Int.cast_natCast]
  rfl

theorem no_cross {C : D.Cluster} (pure : ¬ D.mixed C) : D.crossing p C = 0 :=
  Nat.eq_zero_of_not_pos (fun e => pure (D.cross_corners p e))

theorem no_crossing (pure : D.separate) : (N).NoCrossing := by
  intro c
  have le : ((N).record c).crosses ≤ D.crossing p (D.tag p c) :=
    in_fibre _ (fun t => ((N).record t).crosses) rfl
  exact Nat.eq_zero_of_le_zero (le.trans_eq (D.no_cross p (pure _)))

theorem gap_loss (C) (pure : ¬ D.mixed C) :
    D.gap m n C = D.loss p m n C + ((D.eCount C : ℝ) - D.returns p C) := by
  rw [gap,loss,due,D.no_cross p pure,Nat.zero_div,zero_add]
  ring

include a b in
theorem pure_info {C : D.Cluster} (pure : ¬ D.mixed C) :
    (m % 2 = 1 → 0 < D.r C → D.r C = m) ∧
    (n % 2 = 1 → 0 < D.sCount C → D.sCount C = n) ∧
    ∃ w : ℕ, D.share m n C = w ∧ (w + D.eCount C) % 2 = 0 := by
  obtain ⟨z,e,h⟩ := D.component_angle a b C
  have lm : D.r C ≤ m := (Finset.card_le_card Finset.inter_subset_right).trans_eq (D.left_size a)
  have ln : D.sCount C ≤ n := (Finset.card_le_card Finset.inter_subset_right).trans_eq (D.right_size b)
  unfold mixed at pure
  by_cases zero : D.sCount C = 0
  · simp only [zero,Nat.cast_zero,zero_div,mul_zero,sub_zero] at e
    obtain ⟨odd,w,e',par⟩ := pure_share (t := D.eCount C) a.size lm e (by omega)
    exact ⟨odd,by omega,w,by simp [share,zero,e'],par⟩
  have nil : D.r C = 0 := by omega
  have ee : 2 * (D.sCount C / (n:ℝ)) = ((-z : ℤ) : ℝ) := by
    simp only [nil,Nat.cast_zero,zero_div,mul_zero,zero_sub] at e
    rw [Int.cast_neg,← e,neg_neg]
  obtain ⟨odd,w,e',par⟩ := pure_share (t := D.eCount C) b.size ln ee (by omega)
  exact ⟨by omega,odd,w,by simp [share,nil,e'],par⟩

theorem even_delta {w t : ℕ} {z : ℤ} (par : (w + t) % 2 = 0) :
    ∃ u : ℤ, (w:ℝ) - 2*z + t = 2*(u:ℝ) := by
  refine ⟨((w+t : ℤ)/2 - z),?_⟩
  exact_mod_cast (show (w:ℤ) - 2*z + t = 2*((w+t : ℤ)/2-z) by omega)

include a b

theorem even_gap {C} (pure : ¬ D.mixed C) : ∃ u : ℤ, D.gap m n C = 2 * (u:ℝ) := by
  obtain ⟨w,e,par⟩ := (D.pure_info a b pure).2.2
  rw [gap,e]
  exact even_delta par

theorem even_loss {C} (pure : ¬ D.mixed C) : ∃ u : ℤ, D.loss p m n C = 2 * (u:ℝ) := by
  obtain ⟨w,e,par⟩ := (D.pure_info a b pure).2.2
  have cr := D.no_cross p pure
  have h := D.marks_parity p C cr
  rw [loss,e,due,cr,Nat.zero_div,zero_add]
  exact even_delta (by omega)

variable (win : m.gcd n < W m n)
omit a b in
theorem total_share (win : m.gcd n < W m n) :
    (A m : ℝ) + A n = W m n := by
  exact_mod_cast (show A m + A n = W m n by unfold W at *; omega)

include win

theorem lower_loss (C) :
    0 ≤ D.loss p m n C ∧ (D.hit C → ¬D.disk C → 1 < D.loss p m n C) := by
  rw [loss_eq]
  obtain ⟨lo,sat⟩ := D.component_lower p a b le_rfl le_rfl (total_share win) C
  refine ⟨(D.floor_nonneg C).trans lo,fun h nd => ?_⟩
  have strict := lt_of_le_of_ne lo (fun eq => win.ne ((sat eq).1 h nd).symm)
  rwa [floor,if_pos ⟨h,nd⟩] at strict

theorem mixed_loss {C} (mix : D.mixed C) :
    (D.returns p C : ℝ) < D.loss p m n C ∧
      (¬D.disk C → 1 + (D.returns p C : ℝ) < D.loss p m n C) := by
  obtain ⟨_,e,_⟩ := D.component_angle a b C
  have heavy : 1 < D.share m n C :=
    (mixed_cost a.size b.size mix.1 mix.2 e le_rfl le_rfl (total_share win)).2 win
  rw [loss,due,Nat.cast_add]
  by_cases tree : D.disk C
  · have two := D.tree_two_crossings p tree mix.1 mix.2
    have one : 1 ≤ ((D.crossing p C / 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ D.crossing p C / 2 by omega)
    rw [show chi D.source C.val = 1 from tree,Int.cast_one]
    exact ⟨by linarith,fun no => (no tree).elim⟩
  have ub := D.chi_le C
  unfold disk at tree
  have np : (chi D.source C.val : ℝ) ≤ 0 := by
    exact_mod_cast (show chi D.source C.val ≤ 0 by omega)
  have nn : 0 ≤ ((D.crossing p C / 2 : ℕ) : ℝ) := by positivity
  exact ⟨by linarith,fun _ => by linarith⟩

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/RegularFan.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.WholeRow
-- import hoisted: import PolygonDissection.Research.RowGraph.JointBudget
-- import hoisted: import PolygonDissection.Research.RowGraph.Motion
-- import hoisted: import PolygonDissection.Research.RowGraph.SideChain

/-! # A regular orbit inside the host from a full fan of equal angles and lengths -/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

open LeafTreeSupport LeafRealAngleFiber CornerDeletion Aligned Tiling
open scoped Real
namespace Diagram
variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)
theorem slot_start (i : Piece D.t) : D.slotLength (.inl i,false) =
    Real.sqrt (sqDist (D.t.edges.p i.val) (D.t.edges.q i.val)) := rfl

variable {x : D.V} (s : D.side x = false)
include s

theorem regular_fan {t L : ℝ}
    (full : angleSum D.source D.target D.angle x = 2)
    (ang : ∀ e, incident D.source D.target x e → D.angle e = t)
    (len : ∀ d, D.vertex d = x → D.slotLength d = L) :
    ∃ u : ℂ, ‖u‖ = L ∧ ∀ n : ℕ, ∃ y ∈ H, vector (D.point x) y = rot (t*π)^n * u := by
  let p := D.point x
  let A := D.t.data
  let v (i : Fiber A p) := dir (ray A i.val)
  have active := D.active₁ x s
  have bound := D.left.omitted_bound D.t (active_vertex D.t active)
  rw [D.mass₁ _ s] at full
  have kept (i : Fiber A p) : i ∈ trueSectors A p := by
    by_contra n
    have low : 1 ≤ (omitted D.t p).card := Finset.card_pos.mpr ⟨i,Finset.mem_compl.mpr n⟩
    have k : (1:ℝ) ≤ (omitted D.t (D.point x)).card := by exact_mod_cast low
    linarith
  have turn (i : Fiber A p) : v (ccw A p i) = rot (t*π) * v i := by
    obtain ⟨c,hc,e⟩ := raw_covers_kept A D.t.cornerEquivalence D.t.corner_coordinates
      p i ((mem_trueSectors A p i).mp (kept i))
    obtain ⟨j,rfl⟩ := D.leftCorner.surjective c
    have h := ang j ((D.source_iff _ s j).mpr hc)
    rw [angle,e,angle_on_fiber,div_eq_iff Real.pi_ne_zero] at h
    rw [← h]
    exact (dir_turn _ _).symm
  have arm (i : Fiber A p) : ∃ y ∈ H, vector p y = (L:ℂ) * v i := by
    obtain ⟨ne,k⟩ := (sector_mem D.t i).mp (kept i)
    let c : Corner A := ⟨i.val,k⟩
    let a : Piece D.t := realEdge D.t (x := c) ne
    have here : D.vertex (.inl a,false) = x := D.ext_vertex s.symm i.property
    have size : ‖vector (D.t.edges.p c) (D.t.edges.q c)‖ = L := by
      rw [vector_size]
      exact (D.slot_start a).symm.trans (len (.inl a,false) here)
    obtain ⟨j,own⟩ := a.property
    refine ⟨D.t.edges.q c,D.left.piece_subset j
      (D.left.step_inside D.t (j := c) own (right_mem_segment ..)),?_⟩
    have f := norm_dir_mul (vector (D.t.edges.p c) (D.t.edges.q c))
    rw [size,dir,first_ray D.t c] at f
    exact (congrArg (fun z => vector z (D.t.edges.q c)) (show p = D.t.edges.p c from
      i.property.symm)).trans f.symm
  obtain ⟨i,_⟩ := active
  refine ⟨(L:ℂ)*v i,?_,?_⟩
  · have pos : 0 ≤ L := by
      obtain ⟨d,hd⟩ := x.property
      exact (Real.sqrt_nonneg _).trans_eq (len d (Subtype.ext hd))
    simp [norm_mul,v,abs_of_nonneg pos]
  intro n
  have a : v ((ccw A p)^[n] i) = rot (t*π)^n * v i := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply',turn,ih,pow_succ',mul_assoc]
  obtain ⟨y,m,h⟩ := arm ((ccw A p)^[n] i)
  exact ⟨y,m,h.trans (by rw [a];ring)⟩

end Diagram

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/Selection.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Conditional

/-! # Keeping only boundaries supported on trees

Under failure of visibility, a whole edge and each of its matches
belong to trees at both ends or at neither. This uses endpoint
transport, without an assumption that each piece has a free edge.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation
open LeafRealAngleFiber LeafVDAngleBalance LeafRealPieces LeafVertexProjection
open LeafTreeSupport CornerDeletion
open scoped BigOperators
namespace Diagram
variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane} {f : K → RigidMotion}
variable (D : Diagram H G P Q f)

open LeafPairTransport LeafSlotPairing LeafActualVD
open LeafActualCongruence LeafGeometricPairing
open scoped Real

abbrev AllEdges := Piece D.t ⊕ Piece D.s
def endGroup (x : D.AllEdges) (i : Bool) := D.cluster (D.vertex (x,i))

structure Selection (S : D.Cluster → Prop) : Prop where
  fixed : ∀ d : D.Ports, S (D.cluster (D.vertex d.val))
  both : ∀ x, S (D.endGroup x false) ↔ S (D.endGroup x true)

theorem select_all : D.Selection (fun _ => True) := ⟨fun _ => trivial,fun _ => Iff.rfl⟩

theorem select_trees (no : ¬ D.Visible) : D.Selection D.disk := by
  have fixed (d : D.Ports) : D.disk (D.cluster (D.vertex d.val)) :=
    Classical.byContradiction fun h => no ⟨d,h⟩
  have both (d : D.Slots) (tree : D.disk (D.cluster (D.vertex d))) :
      D.disk (D.cluster (D.vertex (flip d))) := by
    obtain ⟨a,r⟩ := D.tree_trace d tree
    have path : Reach D.congruent D.coincident (flip d) (flip a.val) :=
      map_reach _ _ _ _ flip (lift_flip _ _) (lift_flip _ _) r
    rw [← D.cluster_reach path]
    exact fixed ⟨flip a.val,(lift_flip D.cutEdge (exactReverse D.cutEdge) a.val).symm.trans
      (congrArg LeafSlotPairing.flip a.property)⟩
  exact ⟨fixed,fun x => ⟨both (x,false),both (x,true)⟩⟩

variable {S : D.Cluster → Prop} (sel : D.Selection S)

def selected (S : D.Cluster → Prop) (x : D.AllEdges) := S (D.endGroup x false)

abbrev matchEdge := congrEquiv D.T D.S f D.move

include sel in
theorem pick (x : D.AllEdges) (i : Bool) :
    D.selected S x ↔ S (D.endGroup x i) := by
  cases i
  · rfl
  exact sel.both x

include sel in
theorem select_match (x) :
    D.selected S (.inr (D.matchEdge x)) ↔ D.selected S (.inl x) := by
  let d : D.Slots := (.inl x,false)
  exact (D.pick sel _ (D.congruent d).2).trans (iff_of_eq (congrArg S (D.cluster_congruent d)))

include sel in
theorem select_cut (x) : D.selected S (D.cutEdge x) ↔ D.selected S x := by
  let d := (x,false)
  exact (D.pick sel _ (D.coincident d).2).trans
    (iff_of_eq (congrArg (S ∘ D.cluster) (I_vertex D.T D.S d)))

theorem cut_inv : Function.Involutive D.cutEdge :=
  overlap_involutive _ _ _ (EndpointGeometry.opposite_unique D.t D.s D.ht D.hs)

theorem cut_opposite {x} (ne : D.cutEdge x ≠ x) : Opp D.t D.s x (D.cutEdge x) := by
  change Opp _ _ x (LeafTrueEdges.overlap _ _ _ x)
  unfold LeafTrueEdges.overlap
  split
  · exact Classical.choose_spec _
  exact (ne (dif_neg ‹_›)).elim

include sel in
theorem select_free {x} (e : D.cutEdge x = x) : D.selected S x :=
  sel.fixed ⟨(x,false),(exactLift_fixed _ _).mpr e⟩

end Diagram

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/TreeReturns.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Conditional
-- import hoisted: import PolygonDissection.Research.RowGraph.PureTrees
-- import hoisted: import PolygonDissection.Research.RowGraph.RightBlocks

/-! # Odd returns and visibility over the vertex components -/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open Tiling EndpointGeometry LeafVDComponent

variable {L : ℝ} (p : 0 < L)
local notation "N" => D.wiring p
open LeafPairTransport
local notation "F" => Cut.Class (Wiring.cut (D.wiring p))

def squarePairs (C : D.Cluster) := D.r C / 2

theorem sum_square_pairs (sq : Equiangular H 4) (pairs : ∀ C, D.r C = 2 * D.squarePairs C) :
    ∑ C, D.squarePairs C = 2 := by
  have s : (∑ C, D.r C) = 4 := (D.sum_card _).trans (D.left_size sq)
  simp_rw [pairs,← mul_sum] at s
  omega

def squareEnds (C : D.Cluster) := D.atCluster p C (fun d => if 0 < d.visits false then d.odd else 0)

theorem sum_square_ends : ∑ C, D.squareEnds p C = (N).oddEnds false :=
  D.sum_clusters _ _

theorem sum_loops : ∑ C, D.oddLoops p C = (N).oddCycles :=
  D.sum_clusters _ _

theorem pure_returns (C) (s : D.sCount C = 0) :
    D.returns p C = D.squareEnds p C + D.oddLoops p C := by
  unfold returns squareEnds oddLoops atCluster fibre
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro c m
  simp only [mem_filter,mem_univ,true_and] at m
  have off : ((N).record c).visits true = 0 := Nat.eq_zero_of_not_pos fun t =>
    Nat.ne_of_gt ((D.visits_right p C).mp ⟨_,m,t⟩) s
  simp only [WalkData.Closed,off,and_true]
  split_ifs <;> omega

theorem disk_no_loops {C} (tr : D.disk C) : D.oddLoops p C = 0 := by
  apply sum_eq_zero
  intro c m
  simp only [mem_filter,mem_univ,true_and] at m
  have t : D.disk (D.tag p c) := by rw [m]; exact tr
  exact if_neg (D.tree_open p c t)

theorem mixed_cross : (∑ C, D.crossing p C) = 2 * (N).crossings := by
  have h (C) (_ : C ∈ (univ : Finset D.Cluster)) : 2 ∣ D.crossing p C :=
    Nat.dvd_of_mod_eq_zero (D.crossing_even p C)
  rw [Wiring.crossings,← D.sum_clusters]
  change _ = 2 * ((∑ C, D.crossing p C) / 2)
  have e := dvd_sum h
  omega

theorem meets_both (x : 0 < (N).crossings) : ∃ C, D.mixed C := by
  by_contra! n
  have no (C) (_ : C ∈ (univ : Finset D.Cluster)) : D.crossing p C = 0 :=
    Nat.eq_zero_of_not_pos (fun h => n C (D.cross_corners p h))
  have := D.mixed_cross p
  rw [sum_eq_zero no] at this
  omega

/-- Closed circuits contribute at least two when every host
corner belongs to a tree. -/
theorem tree_circuits (vis : D.Visible) (tr : ∀ C, D.hit C → D.disk C) :
    2 ≤ (N).reserve := by
  rcases D.tree_alternative p vis tr with ⟨even,loop⟩|⟨C,_,two⟩
  · exact (N).even_reserve even loop
  apply le_trans _ (N).cycle_reserve
  rw [← D.sum_loops]
  exact two.trans (single_le_sum (f := D.oddLoops p) (fun _ _ => Nat.zero_le _) (mem_univ C))

/-- If a component meets only the square, its number of odd
returns (including closed paths) has the parity of the number
of corner pairs. No tree or owner-count assumption is needed. -/
theorem square_parity (sq : Equiangular H 4)
    (C) (s : D.sCount C = 0) :
    D.r C = 2 * D.squarePairs C ∧
    (D.squareEnds p C + D.oddLoops p C) % 2 = D.squarePairs C % 2 := by
  have n : D.crossing p C = 0 := Nat.eq_zero_of_not_pos
    (fun pos => Nat.ne_of_gt (D.cross_corners p pos).2 s)
  have e := D.marks_parity p C n
  rw [D.pure_returns p C s] at e
  obtain ⟨_,h⟩ := D.component_units C 2 1 0
    (by intro x hx; rw [D.left_turn sq x (mem_inter.mp hx).2]; norm_num)
    (by rw [card_eq_zero.mp s]; simp)
  unfold squarePairs
  omega

/-- A single pair of square corners forces an odd return or an odd
closed circuit in its vertex component. -/
theorem odd_of_pair (sq : Equiangular H 4) (C) (s : D.sCount C = 0)
    (one : D.squarePairs C = 1) : 1 ≤ D.squareEnds p C + D.oddLoops p C := by
  have := (D.square_parity p sq C s).2
  omega

/-- In a tree, the odd contribution has to come from an open path. -/
theorem square_tree {C} (tr : D.disk C) (sq : Equiangular H 4)
    (s : D.sCount C = 0) (cap : Fintype.card K ≤ 3) :
    D.r C = 2 ∧ 1 ≤ D.squareEnds p C := by
  have r := D.square_path tr sq s cap
  have h := D.odd_of_pair p sq C s (by rw [squarePairs,r])
  rw [D.disk_no_loops p tr,add_zero] at h
  exact ⟨r,h⟩

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/BoundaryTransfer.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.RowGraph.BoundaryValue
-- import hoisted: import PolygonDissection.Research.RowGraph.Selection

/-! # Transporting projected area with arbitrary rigid motions

First sum the contributions as differences of potentials on rows.
Read the boundary values on all free edges. On exact pairs we may
use any antisymmetric correction. Under a common change of origin it
suffices to control exceptional angles on the selected cycles.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation
open LeafRealAngleFiber LeafVDAngleBalance LeafRealPieces LeafVertexProjection
open LeafTreeSupport CornerDeletion
open scoped BigOperators
open LeafDirectionalBoundary Aligned
open scoped ComplexConjugate

section
variable {K : Type*} [Fintype K] {Q : Option K → Set Plane} (w : Raw Q)
local notation "X" => Corner w.data
variable {A : Subfield ℝ} (l : ℝ →ₗ[A] ℝ)

/-- A potential may be chosen independently on each straight row.
Summing its differences over the *true* edges then gives zero, including
the exterior occurrences. No common subdivision of a row is needed. -/
theorem Charts.telescope {h : RayUnique w} (C : Charts w h) {G : Type*} [AddCommGroup G]
    (v : X → G) (F : Axis → Plane → G)
    (step : ∀ i, v i = F (C.line i) (w.edges.p i) - F (C.line i) (w.edges.q i)) :
    (∑ i : Side w, v i.val) + ∑ j : Piece w, v j.val = 0 := by
  let R (i) := F (C.line i) (w.edges.p i)
  have eq (i) : v i = R i - R (follow w h i) := by
    rw [step]
    unfold R
    rw [follow_point,← C.same i _ (Equiv.Perm.sameCycle_apply_right.mpr .rfl)]
  let u : {i : X // ¬w.edges.owner i = none} ≃ Piece w :=
    Equiv.subtypeEquivRight (fun i => by
      change w.edges.owner i ≠ none ↔ ∃ k, w.edges.owner i = some k
      cases w.edges.owner i <;> simp)
  rw [← Equiv.sum_comp u (fun j : Piece w => v j.val)]
  refine (Fintype.sum_subtype_add_sum_subtype (fun i => w.edges.owner i = none) v).trans ?_
  simp_rw [eq]
  rw [Finset.sum_sub_distrib,Equiv.sum_comp (follow w h) R,sub_self]

/-- In row coordinates the second coordinate is constant and the
projected area is its product with the difference of first coordinates. -/
theorem Charts.balance {h : RayUnique w} (C : Charts w h) (o : Plane) :
    edgeFace w (shifted l o) none +
      ∑ x : Piece w, shifted l o ((system w).p x) ((system w).q x) = 0 := by
  let F (A : Axis) (x : Plane) :=
    l (conj A.dir * (coord A.origin - coord o)).im * l (A.atPoint x)
  apply C.telescope w (fun i => shifted l o (w.edges.p i) (w.edges.q i)) F
  intro i
  let B := C.line i
  have im : (conj B.dir * (coord (w.edges.p i) - coord o)).im =
      (conj B.dir * (coord B.origin - coord o)).im := by
    apply sub_eq_zero.mp
    rw [← Complex.sub_im,← mul_sub,sub_sub_sub_cancel_right,
      show coord (w.edges.p i) - coord B.origin = _ from (C.along i).1]
    rw [mul_left_comm,unit_cancel B.unit,mul_one,Complex.ofReal_im]
  rw [shifted,Aligned.horizontal l B.unit (by
    rw [sub_sub_sub_cancel_right]
    exact B.difference (C.along i).1 (C.along i).2),im,map_sub]
  dsimp only [F,B]
  ring

end

namespace Diagram
variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane} {f : K → RigidMotion}
variable (D : Diagram H G P Q f)

open LeafPairTransport LeafSlotPairing LeafActualVD
open LeafActualCongruence LeafGeometricPairing
open scoped Real

variable {S : D.Cluster → Prop} (sel : D.Selection S)

include sel in
theorem step_selected (x : Piece D.t) :
    D.selected S (.inl (realStep D.t x)) ↔ D.selected S (.inl x) :=
  (sel.both (.inl x)).symm

theorem read_angle (x : Piece D.t) :
    D.angle (D.edge (.inl x,false)) = rawAngle D.t.data x.val.val / π := by
  let e := D.edge (.inl x,false)
  have eq : LeafRealAngleFiber.raw D.t.data D.t.cornerEquivalence (D.leftCorner e) = x.val := by
    apply D.t.cornerEquivalence.injective
    rw [LeafRealAngleFiber.raw,Equiv.apply_symm_apply,D.t.corner_coordinates]
    apply Subtype.ext
    exact Prod.ext (realOwner_spec D.t.edges Option.some x).symm rfl
  rw [angle,eq]

theorem match_oriented (x : Piece D.t) :
    let g := f (D.T.owner x)
    (D.S.p (D.matchEdge x),D.S.q (D.matchEdge x)) = if LeafRigidOrientation.orientation g = 1
      then (g.toEquiv (D.T.p x),g.toEquiv (D.T.q x))
      else (g.toEquiv (D.T.q x),g.toEquiv (D.T.p x)) := by
  let y := D.matchEdge x
  let g := f (D.T.owner x)
  have own : D.S.owner y = D.T.owner x := (matchFun_spec D.T D.S f D.move x).1
  have he : g.toEquiv '' withExterior H P x.val.val.1 = withExterior G Q y.val.val.1 := by
    have ex : x.val.val.1 = some (D.T.owner x) := realOwner_spec D.t.edges Option.some x
    have ey : y.val.val.1 = some (D.S.owner y) := realOwner_spec D.s.edges Option.some y
    rw [ex,ey,own]
    exact D.move _
  exact oriented_image D.t D.s g x.val y.val he (matchFun_spec D.T D.S f D.move x).2

variable {A : Subfield ℝ} (l : ℝ →ₗ[A] ℝ)

open Finset

/-- A correction is allowed to depend on the *individual* true edge.
It vanishes on the free edges and cancels on exact pairs. -/
theorem cancel_correction (v : D.AllEdges → ℝ)
    (zero : ∀ x, D.cutEdge x = x → v x = 0)
    (opp : ∀ x, D.cutEdge x ≠ x → v (D.cutEdge x) = -v x) :
    (∑ x, v (.inl x)) = ∑ y, v (.inr y) := by
  let g (x : D.AllEdges) := if placement x then -v x else v x
  have z {x} (e : D.cutEdge x = x) : g x = 0 := by simp [g,zero x e]
  have total : ∑ x, g x = 0 := by
    apply sum_involution (fun x _ => D.cutEdge x) _ (fun _ _ h => mt z h)
      (fun _ _ => mem_univ _) (fun x _ => D.cut_inv x)
    intro x _
    by_cases e : D.cutEdge x = x
    · simp [e,z e]
    dsimp only [g]
    rw [← (D.cut_opposite e).1,opp x e]
    split <;> simp
  rw [Fintype.sum_sum_type] at total
  change (∑ x, v (.inl x)) + (∑ y, -v (.inr y)) = 0 at total
  rwa [sum_neg_distrib,← sub_eq_add_neg,sub_eq_zero] at total

/-- An antisymmetric correction vanishing on free edges has equal
sums on both shores. There is no subdivision of an exact pair. -/
theorem full_cancellation (v : Plane → Plane → ℝ) (rev : ∀ p q, v q p = -v p q)
    (fixed : ∀ x, D.cutEdge x = x →
      v (LeafActualPairing.p D.T D.S x) (LeafActualPairing.q D.T D.S x) = 0) :
    (∑ x, v (D.T.p x) (D.T.q x)) = ∑ y, v (D.S.p y) (D.S.q y) := by
  apply D.cancel_correction (fun x => v (LeafActualPairing.p D.T D.S x)
    (LeafActualPairing.q D.T D.S x)) fixed
  intro x e
  rw [← (D.cut_opposite e).2.1,← (D.cut_opposite e).2.2,rev]

/-- Read the projected area in the chart of each placement. -/
def view (o : Bool → Plane) (x : D.AllEdges) :=
  shifted l (o (placement x)) (LeafActualPairing.p D.T D.S x) (LeafActualPairing.q D.T D.S x)

theorem view_reverse (o : Bool → Plane) (x : D.AllEdges) (e : D.cutEdge x ≠ x) :
    D.view l o (D.cutEdge x) = -D.view l o x := by
  obtain ⟨h,i,j⟩ := D.cut_opposite e
  unfold view
  rw [← h,← i,← j,shifted,shifted,Aligned.reverse]

/-- Any boundary readout with the correct values on free edges and
opposite values on exact pairs gives the same difference of areas. -/
theorem compare_boundary (o : Bool → Plane) (read : D.AllEdges → ℝ)
    (free : ∀ x, D.cutEdge x = x → read x = D.view l o x)
    (pairs : ∀ x, D.cutEdge x ≠ x → read (D.cutEdge x) = -read x)
    (eq : (∑ x, read (.inl x)) = ∑ y, read (.inr y)) :
    edgeFace D.t (shifted l (o false)) none = edgeFace D.s (shifted l (o true)) none := by
  have total := D.cancel_correction (fun x => D.view l o x - read x)
    (fun x h => sub_eq_zero.mpr (free x h).symm) (fun x h => by
      try dsimp only
      rw [D.view_reverse l o x h,pairs x h]; ring)
  rw [sum_sub_distrib,sum_sub_distrib,eq,sub_left_inj] at total
  have a : edgeFace D.t (shifted l (o false)) none + ∑ x, D.view l o (.inl x) = 0 :=
    D.axes₁.balance D.t l _
  have b : edgeFace D.s (shifted l (o true)) none + ∑ y, D.view l o (.inr y) = 0 :=
    D.axes₂.balance D.s l _
  rw [total] at a
  exact add_right_cancel (a.trans b.symm)

include sel in
/-- Selected cycles may contain exceptional angles provided the
corresponding owners send the first chosen origin to the second. -/
theorem selected_transfer (o : Bool → Plane)
    (meet : ∀ e : D.E, S (D.cluster (D.source e)) → D.angle e ∉ allowed A →
      (f e.val.1).toEquiv (o false) = o true) :
    edgeFace D.t (shifted l (o false)) none = edgeFace D.s (shifted l (o true)) none := by
  refine D.compare_boundary l o (fun x => if D.selected S x then D.view l o x else 0)
    (fun _ h => if_pos (D.select_free sel h)) ?_ ?_
  · intro x e
    simp only [D.select_cut sel,D.view_reverse l o x e]
    split <;> simp
  rw [← Equiv.sum_comp D.matchEdge]
  have shift := selected_origins D.t l (fun x => D.selected S (.inl x))
    (D.step_selected sel) (fun _ => -coord (o false))
    (fun i => -coord ((f i).toEquiv.symm (o true))) (by
      intro x h bad
      rw [← D.read_angle] at bad
      exact congrArg (fun a => -coord a) ((Equiv.eq_symm_apply _).mpr (meet (D.edge (.inl x,false)) h bad)))
  refine shift.trans ?_
  apply sum_congr rfl
  intro x _
  exact if_congr (D.select_match sel x).symm (oriented_shift l _ (o true) (D.match_oriented x)).symm rfl

include sel in
theorem exterior_transfer
    (angles : ∀ e, S (D.cluster (D.source e)) → D.angle e ∈ allowed A) :
    edgeFace D.t (value l) none = edgeFace D.s (value l) none := by
  rw [← shifted_zero]
  exact D.selected_transfer sel l (fun _ => (0,0)) (fun e h bad => (bad (angles _ h)).elim)

theorem usual_transfer (l : ℝ →ₗ[(⊤ : Subfield ℝ)] ℝ) :
    edgeFace D.t (value l) none = edgeFace D.s (value l) none :=
  D.exterior_transfer D.select_all l (fun _ _ => all_allowed _)

end Diagram

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/MixedBudget.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.IntegralShare

/-! # A mixed vertex component at equality would consume all row slack

The argument keeps components disjoint. A vertex component with a
corner and with positive cycle rank costs strictly more than one.
A mixed component costs strictly more than its odd returns. These
two charges can occur in the same component.
-/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open LeafPairTransport LeafActualVD LeafVDComponent
variable {L M : ℝ} (p : 0 < L)
local notation "N" => D.wiring p
local notation "F" => Cut.Class (Wiring.cut (D.wiring p))
variable {m n : ℕ} (a : Equiangular H m) (b : Equiangular G n)

theorem two_le_total {X A : Type*} [Fintype X] [AddCommMonoid A]
    [PartialOrder A] [IsOrderedAddMonoid A] (f : X → A) (zero : ∀ x, 0 ≤ f x)
    {u v : X} (ne : u ≠ v) : f u + f v ≤ ∑ x, f x := by
  rw [← sum_pair ne]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => zero x)

theorem small_odd {k : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (win : m.gcd n < W m n)
    (eq : m+n+6 = 4*k + W m n) : m % 2 = 1 ∨ n % 2 = 1 := by
  rw [W,max_eq_left (by unfold W at win; omega : m.gcd n ≤ A m + A n)] at eq
  have := A_cases hm
  have := A_cases hn
  omega

theorem returning (c : F) : ((N).record c).odd ≤ D.returns p (D.tag p c) :=
  in_fibre (D.tag p) (fun t => ((N).record t).odd) (x := c) rfl

include a b

theorem odd_side_mixed {T : D.Cluster} (mix : D.mixed T) {k : Bool}
    (odd : (D.hostSet k).card % 2 = 1) {c : F} (v : 0 < ((N).record c).visits k) :
    D.mixed (D.tag p c) := by
  by_contra pure
  have ne : D.tag p c ≠ T := fun e => pure (e.symm ▸ mix)
  have t : 0 < (T.val ∩ D.hostSet k).card := by
    cases k
    · exact mix.1
    exact mix.2
  have l := two_le_total (fun C : D.Cluster => (C.val ∩ D.hostSet k).card)
    (fun _ => Nat.zero_le _) ne
  rw [D.sum_card] at l
  have small : ((D.tag p c).val ∩ D.hostSet k).card < (D.hostSet k).card :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right t) l
  have own := D.pure_info a b pure
  cases k
  · change (D.leftSet.card % 2) = 1 at odd
    change D.r (D.tag p c) < D.leftSet.card at small
    rw [D.left_size a] at odd small
    exact small.ne (own.1 odd ((D.visits_left p _).mp ⟨c,rfl,v⟩))
  change (D.rightSet.card % 2) = 1 at odd
  change D.sCount (D.tag p c) < D.rightSet.card at small
  rw [D.right_size b] at odd small
  exact small.ne (own.2.1 odd ((D.visits_right p _).mp ⟨c,rfl,v⟩))

variable (win : m.gcd n < W m n) (eq : m + n + 6 = 4 * Fintype.card K + W m n)

include win eq

theorem balance :
    ∑ C, D.loss p m n C + D.residue p = 2 := by
  have e : 4*(Fintype.card K:ℤ) - m - n - 4 + W m n = 2 := by omega
  simp only [D.loss_eq,D.decomposition p a b (total_share win),e]
  norm_num

variable (pay : Wiring.Pays (D.wiring p))
include pay

theorem pure_disk {C : D.Cluster} (pure : ¬D.mixed C) (hit : D.hit C)
    {T} (mix : D.mixed T) : D.disk C := by
  by_contra nd
  obtain ⟨u,e⟩ := D.even_loss p a b pure
  have pos := (D.lower_loss p a b win C).2 hit nd
  have lo : (1:ℤ) ≤ u := by
    have f : (0:ℤ) < u := by exact_mod_cast (show 0 < (u:ℝ) by linarith)
    omega
  have low : (1:ℝ) ≤ u := by exact_mod_cast lo
  have nn := (D.mixed_loss p a b win mix).1
  have ne : C ≠ T := by rintro rfl; exact pure mix
  have l := two_le_total (D.loss p m n) (fun t => (D.lower_loss p a b win t).1) ne
  have r : (0:ℝ) ≤ D.residue p := by exact_mod_cast D.residue_nonneg p pay
  have t : 0 ≤ (D.returns p T : ℝ) := by positivity
  linarith [D.balance p a b win eq]

theorem no_slack {C : D.Cluster} (hit : D.hit C) (nd : ¬ D.disk C) :
    D.residue p = 0 ∧ ∑ T, D.loss p m n T = 2 := by
  have l := single_le_sum (f := D.loss p m n)
    (fun t _ => (D.lower_loss p a b win t).1) (mem_univ C)
  have h := (D.lower_loss p a b win C).2 hit nd
  have e := D.balance p a b win eq
  have small : D.residue p < 1 := by exact_mod_cast (show (D.residue p:ℝ) < 1 by linarith)
  have nonneg := D.residue_nonneg p pay
  have z : D.residue p = 0 := by omega
  exact ⟨z,by simpa [z] using e⟩

theorem no_odd {C : D.Cluster} (hit : D.hit C) (nd : ¬D.disk C)
    (T : D.Cluster) (type : ¬ D.hit T ∨ D.mixed T) : D.returns p T = 0 := by
  have total := (D.no_slack p a b win eq pay hit nd).2
  by_cases same : C = T
  · subst T
    have l := single_le_sum (f := D.loss p m n)
      (fun t _ => (D.lower_loss p a b win t).1) (mem_univ C)
    have h := (D.mixed_loss p a b win (type.resolve_left (not_not.mpr hit))).2 nd
    exact Nat.eq_zero_of_not_pos (fun pos => by
      have : (1:ℝ) ≤ D.returns p C := by exact_mod_cast pos
      linarith)
  have l := two_le_total (D.loss p m n) (fun t => (D.lower_loss p a b win t).1) same
  have h := (D.lower_loss p a b win C).2 hit nd
  have lo : (D.returns p T : ℝ) ≤ D.loss p m n T := by
    rcases type with miss|mix
    · rw [loss_eq]
      exact D.missed_bound p miss
    exact (D.mixed_loss p a b win mix).1.le
  have f : D.returns p T < 1 := by
    exact_mod_cast (show (D.returns p T : ℝ) < 1 by linarith)
  omega

theorem mixed_forces_cycle (vis : D.Visible) {T} (mix : D.mixed T) :
    ∃ C, D.hit C ∧ ¬ D.disk C := by
  by_contra! trees
  have strict : 0 < D.loss p m n T :=
    lt_of_le_of_lt (by positivity) (D.mixed_loss p a b win mix).1
  have nn (c) := (D.lower_loss p a b win c).1
  have eq' := D.balance p a b win eq
  rcases D.all_on_trees p pay vis trees with two|⟨C,miss,two⟩
  · have lo : (2:ℝ) ≤ D.residue p := by exact_mod_cast two
    linarith [single_le_sum (f := D.loss p m n) (fun t _ => nn t) (mem_univ T)]
  have ne : C ≠ T := fun e => miss (e.symm ▸ Nat.add_pos_left mix.1 _)
  have two' : (2:ℝ) ≤ D.returns p C := by exact_mod_cast two
  have lo : (D.returns p C:ℝ) ≤ D.loss p m n C := by
    rw [loss_eq]
    exact D.missed_bound p miss
  have r : (0:ℝ) ≤ D.residue p := by exact_mod_cast D.residue_nonneg p pay
  linarith [two_le_total _ nn ne]

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/TriangleAccount.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.TreeReturns

/-! # Three corners in one component and the remaining square trees -/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open Tiling EndpointGeometry LeafVDComponent

variable {L : ℝ} (p : 0 < L)
local notation "N" => D.wiring p
open LeafPairTransport
local notation "F" => Cut.Class (Wiring.cut (D.wiring p))


variable (a : Equiangular H 4) (b : Equiangular G 3) (three : Fintype.card K = 3)
    {U : D.Cluster} (tri : D.sCount U = 3)

/-- Every triangle corner is in the same vertex component. Every
component has an even number of square corners. -/
theorem triangle_cluster (A : Equiangular H 4) (B : Equiangular G 3) :
    (∃ U, D.sCount U = 3) ∧ ∀ C, D.r C = 2 * D.squarePairs C := by
  have units (C) : D.sCount C % 3 = 0 ∧ D.r C = 2 * D.squarePairs C := by
    obtain ⟨_,eq⟩ := D.regular_units A B C 6 3 2 (by norm_num) (by norm_num)
    unfold squarePairs
    omega
  refine ⟨?_,fun C => (units C).2⟩
  have sum : ∑ C, D.sCount C = 3 := (D.sum_card _).trans (D.right_size B)
  by_contra! n
  have zero (C) (_ : C ∈ (univ : Finset D.Cluster)) : D.sCount C = 0 := by
    have e := (single_le_sum (f := D.sCount) (s := univ)
      (fun _ _ => Nat.zero_le _) (mem_univ C)).trans_eq sum
    have := (units C).1
    specialize n C
    omega
  rw [sum_eq_zero zero] at sum
  contradiction

def branches (T : D.Cluster) := (univ.erase T).filter D.disk

local notation "V" => D.branches U

theorem in_branches {C} : C ∈ V ↔ C ≠ U ∧ D.disk C := by simp [branches]

/-- Charge one unit to each tree off the distinguished component.
The unspent amount on the distinguished component is kept even
when no equality statement is needed. -/
theorem branch_sum (w : D.Cluster → ℕ) (pos : ∀ C ∈ V, 1 ≤ w C) :
    (V).card + w U ≤ ∑ C, w C ∧
      ((V).card + w U = ∑ C, w C → ∀ C, C ≠ U → ¬D.disk C → w C = 0) := by
  have h (C) (m : C ∈ univ.erase U) : (if D.disk C then 1 else 0) ≤ w C := by
    split
    · exact pos C (mem_filter.mpr ⟨m,by assumption⟩)
    exact Nat.zero_le _
  have count : (V).card = ∑ C ∈ univ.erase U, if D.disk C then 1 else 0 := by
    simp [branches,sum_boole]
  rw [← sum_erase_add _ w (mem_univ U),count]
  refine ⟨Nat.add_le_add_right (sum_le_sum h) _,fun eq C ne nd => ?_⟩
  exact ((sum_eq_sum_iff_of_le h).mp (Nat.add_right_cancel eq) C
    (mem_erase.mpr ⟨ne,mem_univ _⟩)).symm.trans (if_neg nd)

include b tri

theorem off_triangle {C} (ne : C ≠ U) : D.sCount C = 0 := by
  have sum : ∑ B, D.sCount B = 3 := (D.sum_card _).trans (D.right_size b)
  have u := sum_erase_add _ D.sCount (mem_univ U)
  rw [sum,tri] at u
  exact sum_eq_zero_iff.mp (show ∑ B ∈ univ.erase U, D.sCount B = 0 by omega) C
    (mem_erase.mpr ⟨ne,mem_univ C⟩)

include a three

theorem branch_pair {C} (h : C ∈ V) :
    D.squarePairs C = 1 ∧ 1 ≤ D.squareEnds p C ∧
    ∃ x ∈ C.val, x ∈ D.marks ∧ D.side x = true := by
  obtain ⟨ne,tr⟩ := D.in_branches.mp h
  have off := D.off_triangle b tri ne
  obtain ⟨r,ret⟩ := D.square_tree p tr a off three.le
  refine ⟨by rw [squarePairs,r],ret,D.opposite_mark C false (D.left_turn a) off ?_⟩
  change (C.val ∩ D.hostSet false).card = 2 at r
  unfold disk at tr
  rw [r,tr]
  push_cast
  linarith [(Nat.cast_nonneg (α := ℝ) (D.eCount C))]

theorem branch_bound : (V).card + D.squareEnds p U ≤ (N).oddEnds false := by
  rw [← D.sum_square_ends]
  exact (D.branch_sum (D.squareEnds p) (fun _ h => (D.branch_pair p a b three tri h).2.1)).1

omit three in
theorem branch_size :
    (V).card + D.squarePairs U ≤ 2 ∧
      ((V).card + D.squarePairs U = 2 → ∀ C, C ≠ U → ¬D.disk C → D.r C = 0) := by
  have pairs := (D.triangle_cluster a b).2
  have pos (C) (h : C ∈ V) : 1 ≤ D.squarePairs C := by
    obtain ⟨ne,tr⟩ := D.in_branches.mp h
    have r := D.disk_corners C tr
    rw [pairs,D.off_triangle b tri ne] at r
    omega
  have l := D.branch_sum D.squarePairs pos
  rw [D.sum_square_pairs a pairs] at l
  exact ⟨l.1,fun eq C ne nd => by rw [pairs,l.2 eq C ne nd,Nat.mul_zero]⟩

omit tri in
theorem branch_marks (T : D.Cluster) :
    D.marks.card % 2 = 1 ∧ D.marks.card ≤ 3 + 2 * (D.branches T).card ∧
    (D.marks.card = 3 + 2 * (D.branches T).card →
      D.disk T ∧ ∀ C, ¬D.disk C → chi D.source C.val = 0) := by
  have e := D.euler_marks
  rw [D.left_size a,D.right_size b,three] at e
  let h (C : D.Cluster) := chi D.source C.val
  let g (C : D.Cluster) : ℤ := if D.disk C then 1 else 0
  have le (C) (_ : C ∈ univ.erase T) : h C ≤ g C := by
    have := D.chi_le C
    unfold h g disk
    split <;> omega
  have u := sum_erase_add _ h (mem_univ T)
  rw [show ∑ C, h C = euler D.V D.E from D.sum_chi] at u
  have count : ∑ C ∈ univ.erase T, g C = ((D.branches T).card : ℤ) := by
    rw [show g = fun C => if D.disk C then (1:ℤ) else 0 from rfl,sum_boole,branches]
  have t := sum_le_sum le
  have w : h T ≤ 1 := D.chi_le T
  refine ⟨by omega,by omega,fun f => ?_⟩
  have tr : h T = 1 := by omega
  refine ⟨tr,fun C nd => ?_⟩
  have ne : C ≠ T := fun l => nd (l.symm ▸ (show D.disk T from tr))
  exact ((sum_eq_sum_iff_of_le le).mp (by omega) _ (mem_erase.mpr ⟨ne,mem_univ C⟩)).trans
    (if_neg nd)

omit three in
theorem branch_parity (tr : D.disk U) (zero : D.squareEnds p U = 0) :
    ((N).oddEnds false + (N).oddCycles + D.squarePairs U) % 2 = 0 := by
  have par (C) (_ : C ∈ (univ : Finset D.Cluster)) :
      2 ∣ D.squareEnds p C + D.oddLoops p C + D.squarePairs C +
        (if C = U then D.squarePairs U else 0) := by
    split
    · next h =>
      rw [h,D.disk_no_loops p tr,zero]
      omega
    next h =>
      have t := (D.square_parity p a C (D.off_triangle b tri h)).2
      omega
  have e := dvd_sum par
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,D.sum_square_ends,D.sum_loops,
    D.sum_square_pairs a (D.triangle_cluster a b).2] at e
  simp only [sum_ite_eq',mem_univ,if_true] at e
  omega

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/PortDirections.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.RowGraph.PairInvariant
-- import hoisted: import PolygonDissection.Research.RowGraph.WireActual
-- import hoisted: import PolygonDissection.Research.RowGraph.BoundaryTransfer

/-! # Endpoint directions transported by the actual rigid motions -/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open EndpointGeometry LeafGeometricPairing LeafActualVD LeafSlotPairing
open LeafPairTransport LeafActualCongruence LeafRigidOrientation
open Aligned
open scoped ComplexConjugate

/-- The linear part, with its actual determinant sign. -/
def linear (g : RigidMotion) (z : ℂ) :=
  axis g * (if orientation g = 1 then z else conj z)

def mirror (g : RigidMotion) := decide (orientation g ≠ 1)

theorem linear_neg (g : RigidMotion) (z : ℂ) : linear g (-z) = -linear g z := by
  unfold linear
  split <;> simp

theorem transported_dir (g : RigidMotion) {x y : Plane} (h : x ≠ y) :
    dir (vector (g.toEquiv x) (g.toEquiv y)) = linear g (dir (vector x y)) := by
  rw [affine,linear]
  by_cases e : orientation g = 1
  · rw [if_pos e,if_pos e,dir_mul (axis_norm _) (vector_ne h)]
  rw [if_neg e,if_neg e,dir_mul (axis_norm _) (by simp [vector_ne h]),dir_conj (vector_ne h)]

def heading (x : D.AllEdges) :=
  dir (vector (LeafActualPairing.p D.T D.S x) (LeafActualPairing.q D.T D.S x))

/-- Unit vector pointing from a specified endpoint into the edge. -/
def away (d : D.Slots) := if d.2 then -D.heading d.1 else D.heading d.1

theorem away_norm (d) : ‖D.away d‖ = 1 := by unfold away;split <;> simp [heading]

theorem matched_bit (x : Piece D.t) :
    congrReverse D.T D.S f D.move x = mirror (f (D.T.owner x)) := by
  have ends := D.match_oriented x
  let g := f (D.T.owner x)
  change decide (g.toEquiv (D.T.p x) = D.S.q (D.matchEdge x)) = _
  try dsimp only at ends
  by_cases h : orientation (f (D.T.owner x)) = 1
  · rw [if_pos h,Prod.mk.injEq] at ends
    rw [ends.2]
    simp [g,mirror,h,(D.T.edge x).1]
  rw [if_neg h,Prod.mk.injEq] at ends
  rw [ends.2]
  simp [g,mirror,h]

theorem forward (x : Piece D.t) (b : Bool) :
    D.congruent (.inl x,b) = (.inr (D.matchEdge x),xor b (mirror (f (D.T.owner x)))) := by
  rw [← D.matched_bit];rfl

theorem image_ray (x : Piece D.t) (b : Bool) :
    D.away (D.congruent (.inl x,b)) = linear (f (D.T.owner x)) (D.away (.inl x,b)) := by
  have ends := D.match_oriented x
  try dsimp only at ends
  rw [D.forward]
  let g := f (D.T.owner x)
  change (if xor b (mirror g) then -dir (vector (D.S.p _) (D.S.q _)) else dir (vector (D.S.p _) (D.S.q _))) =
    linear g (if b then -dir (vector (D.T.p x) (D.T.q x)) else dir (vector (D.T.p x) (D.T.q x)))
  have n := (D.T.edge x).1
  by_cases h : orientation (f (D.T.owner x)) = 1
  · rw [if_pos h,Prod.mk.injEq] at ends
    cases b <;> simp [g,mirror,h,ends,transported_dir _ n,linear_neg]
  rw [if_neg h,Prod.mk.injEq] at ends
  have e := fun (p q : Plane) => (show vector p q = -vector q p by rw [vector_diff,vector_diff,neg_sub])
  have d : dir (vector (D.T.q x) (D.T.p x)) = -dir (vector (D.T.p x) (D.T.q x)) := by
    rw [e,dir_neg (vector_ne n)]
  cases b <;> simp [g,mirror,h,ends,transported_dir _ n.symm,d,linear_neg]

theorem opposite_heading {x y} (e : Opp D.t D.s x y) : D.heading y = -D.heading x := by
  have n : LeafActualPairing.p D.T D.S x ≠ LeafActualPairing.q D.T D.S x := by
    cases x with
    | inl x => exact (D.T.edge x).1
    | inr x => exact (D.S.edge x).1
  rw [heading,← e.2.1,← e.2.2,vector_diff,← neg_sub,← vector_diff,dir_neg (vector_ne n)]
  rfl

theorem exact_join (d : D.Slots) (ne : D.coincident d ≠ d) :
    placement (D.coincident d).1 = placement d.1 ∧ (D.coincident d).2 = !d.2 ∧
    D.away (D.coincident d) = D.away d := by
  obtain ⟨x,b⟩ := d
  have n : D.cutEdge x ≠ x := mt (exactLift_fixed _ (x,b)).mpr ne
  have e := D.cut_opposite n
  have s : D.coincident (x,b) = (D.cutEdge x,!b) := by
    change lift D.cutEdge (exactReverse D.cutEdge) (x,b) = _
    simp [lift,exactReverse,n]
  rw [s]
  exact ⟨e.1.symm,rfl,by cases b <;> simp [away,D.opposite_heading e]⟩

variable {L : ℝ} (p : 0 < L)
local notation "N" => D.wiring p

/-- A state on a visible port. The Boolean argument of v on each
shore is the xor of the physical endpoint and the transport state. -/
def readState {Y : Type*} (v : Bool → Bool → ℂ → Y) (d : D.Intervals × Bool) (b : Bool) :=
  let s := (D.encode d).val
  v (placement s.1) (xor s.2 b) (D.away s)

theorem readState_eq {Y : Type*} (v : Bool → Bool → ℂ → Y) (i : D.Intervals) (a b : Bool) :
    D.readState v (i,a) b =
      v (placement (D.base i).val) (xor a b) (if a then -D.heading (D.base i).val
        else D.heading (D.base i).val) := by
  rw [readState,D.encode_val]
  rfl

/-- It is enough to check a forward motion of each owner. Full
overlaps reverse the endpoint and the transport state together.
Inverse motions follow by symmetry on the very same slots. -/
theorem read_move {Y : Type*} (v : Bool → Bool → ℂ → Y)
    {R : Y → Y → Prop} (r : Equivalence R)
    (h : ∀ i a z, R (v false a z)
      (v true (!(xor a (mirror (f i)))) (linear (f i) z))) (d b) :
    R (D.readState v d b) (D.readState v ((N).move d) (!b)) := by
  let w (s : D.Slots) (t : Bool) := v (placement s.1) (xor s.2 t) (D.away s)
  have left (x : Piece D.t) (a t : Bool) :
      R (w (.inl x,a) t) (w (D.congruent (.inl x,a)) (!t)) := by
    dsimp only [w]
    rw [D.image_ray,D.forward]
    have eq (e : Bool) : xor (xor a e) (!t) = !(xor (xor a t) e) := by
      cases a <;> cases t <;> cases e <;> rfl
    simp only [placement,eq]
    exact h _ _ _
  have cross (s t) : R (w s t) (w (D.congruent s) (!t)) := by
    rcases s with ⟨x|y,a⟩
    · exact left _ _ _
    have e := left (D.matchEdge.symm y) (D.congruent (.inr y,a)).2 (!t)
    change R (w (D.congruent (.inr y,a)) _) (w (D.congruent (D.congruent (.inr y,a))) _) at e
    rw [D.congruent_inv _,Bool.not_not] at e
    exact r.symm e
  have twin (s t) (ne : D.coincident s ≠ s) : R (w s t) (w (D.coincident s) (!t)) := by
    obtain ⟨e₁,e₂,e₃⟩ := D.exact_join s ne
    dsimp only [w]
    rw [e₁,e₂,e₃,show xor (!s.2) (!t) = xor s.2 t by cases s.2 <;> cases t <;> rfl]
    exact r.refl _
  change R (w (D.encode d).val b) (w (D.encode ((N).move d)).val (!b))
  rw [D.wire_move]
  exact partner_invariant D.congruent_inv D.coincident_inv D.unique R r.refl (@r.trans)
    w cross twin (D.encode d) b

def bearing (i : D.Intervals) := D.heading (D.base i).val

theorem base_kind (i : D.Intervals) : placement (D.base i).val = (N).kind i := by
  rw [D.wire_track];cases i <;> rfl

theorem read_port {Y : Type*} (v : Bool → Bool → ℂ → Y) (i : D.Intervals) (a b : Bool) :
    D.readState v (i,a) b =
      v ((N).kind i) (xor a b) (if a then -D.bearing i else D.bearing i) := by
  rw [D.readState_eq,D.base_kind p]
  rfl

/-- An order-preserving match on the same shore requires both
orientation signs. No condition on the slopes is needed. -/
theorem two_signs {i j} {a : Bool} (s : (N).kind i = (N).kind j)
    (same : (N).move (i,a) = (j,a)) (b : Bool) : ∃ k, mirror (f k) = b := by
  by_contra! miss
  let v (k t : Bool) (_ : ℂ) := if k then t else !(xor t (!b))
  have m := D.read_move p v (R := Eq) (Equivalence.mk (fun _ => rfl) Eq.symm Eq.trans) (by
    intro k t z
    have e : mirror (f k) = !b := by
      have h := miss k
      cases b <;> cases w : mirror (f k) <;> simp_all
    simp [v,e]) (i,a) false
  rw [same,D.read_port p,D.read_port p,s] at m
  cases e : (N).kind j <;> cases a <;> cases b <;> simp [v,e] at m

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/Separated.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.MixedBudget

/-! # Equality separates both vertex components and row components

The Euler count uses the full set of vertex components. Visibility
is needed only when every corner lies on a tree.
-/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open LeafPairTransport LeafActualVD LeafVDComponent
variable {L M : ℝ} (p : 0 < L)
local notation "N" => D.wiring p
local notation "F" => Cut.Class (Wiring.cut (D.wiring p))
variable {m n : ℕ} (a : Equiangular H m) (b : Equiangular G n)

variable {α : ℝ} (o : (D.wiring p).Ordered α) (irr : Irrational α)
variable (win : m.gcd n < W m n) (eq : m + n + 6 = 4 * Fintype.card K + W m n)
variable (vis : D.Visible)
include a b win eq o irr vis

theorem separate_vertices : D.separate := by
  intro T mix
  have pay := (N).pays o irr
  obtain ⟨C,hit,nd⟩ := D.mixed_forces_cycle p a b win eq pay vis mix
  have no := D.no_odd p a b win eq pay hit nd
  have closed : (N).EvenCycles := by
    intro c hc
    apply Nat.eq_zero_of_le_zero
    apply (D.returning p c).trans
    rw [no _ (by
      by_cases h : D.hit (D.tag p c)
      · exact .inr (by
          by_contra pure
          exact D.tree_open p c (D.pure_disk p a b win eq pay pure h mix) hc)
      exact .inl h)]
  obtain ⟨k,odd⟩ : ∃ k, (D.hostSet k).card % 2 = 1 := by
    rcases small_odd a.size b.size win eq with l|r
    · exact ⟨false,by change D.leftSet.card % 2 = 1; rw [D.left_size a,l]⟩
    exact ⟨true,by change D.rightSet.card % 2 = 1; rw [D.right_size b,r]⟩
  have clean : (N).Clean k := by
    intro c hc
    exact Nat.eq_zero_of_le_zero ((D.returning p c).trans_eq (no _
      (.inr (D.odd_side_mixed p a b mix odd hc))))
  have zero := (D.no_slack p a b win eq pay hit nd).1
  have tight : (N).tally WalkData.charge = 2 * (N).tally WalkData.marks := by
    rw [← D.sum_due,D.tally_marks]
    rw [residue,← Nat.cast_sum] at zero
    omega
  have even := (N).tight_shore o irr clean closed tight
  rw [D.tally_visits] at even
  omega

theorem separate_rows : (N).Separated := by
  have pure := D.separate_vertices p a b o irr win eq vis
  by_contra mix
  have extra := (N).simultaneous o irr (D.no_crossing p pure) mix
  rw [← D.sum_due,D.tally_marks] at extra
  have two : 2 ≤ D.residue p := by
    rw [residue,← Nat.cast_sum]
    omega
  have pay := (N).pays o irr
  have e := D.balance p a b win eq
  have nn (c) (_ : c ∈ (univ : Finset D.Cluster)) := (D.lower_loss p a b win c).1
  have lo : (2:ℝ) ≤ D.residue p := by exact_mod_cast two
  have total := sum_nonneg nn
  have each (c) : D.loss p m n c = 0 :=
    le_antisymm (by linarith [single_le_sum nn (mem_univ c)]) (nn c (mem_univ _))
  have tree (c) (h : D.hit c) : D.disk c := by
    by_contra nd
    linarith [(D.lower_loss p a b win c).2 h nd,each c]
  have cycles : (N).EvenCycles := by
    intro c hc
    have miss : ¬ D.hit (D.tag p c) := fun h => D.tree_open p c (tree _ h) hc
    have le : (D.returns p (D.tag p c) : ℝ) ≤ D.loss p m n (D.tag p c) := by
      rw [loss_eq]
      exact D.missed_bound p miss
    rw [each] at le
    exact Nat.eq_zero_of_le_zero ((D.returning p c).trans (by exact_mod_cast le))
  have loops : (N).Loop := by
    obtain ⟨c,nd⟩ := D.visible_class p vis
    have miss : ¬0 < D.r (D.tag p c) + D.sCount (D.tag p c) := fun h => nd (tree _ h)
    exact ⟨c,D.no_corners_closed p _ (by omega) (by omega)⟩
  have four : 4 ≤ D.residue p := by
    rw [if_pos ⟨cycles,loops⟩] at extra
    rw [residue,← Nat.cast_sum]
    omega
  have : (4:ℝ) ≤ D.residue p := by exact_mod_cast four
  linarith

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/TreeProjection.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.BoundaryTransfer
-- import hoisted: import PolygonDissection.Research.RowGraph.HostArea
-- import hoisted: import PolygonDissection.Research.RowGraph.TreeLattice
-- import hoisted: import PolygonDissection.TargetScaleFunctional

/-! # Tree angles, scale separation and visibility

Restrict the genuine incidence diagram to a component, then use the
existing general tree cut theorem. All angles in the component are
controlled by the host turns and the straight angle. Neither a bound
on the number of pieces nor placement of an origin is needed.
-/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport
open scoped Classical BigOperators
noncomputable section


open LeafComponentBalance LeafVDComponent LeafComponentRestriction
open Aligned

theorem tree_subgroup {V E : Type*} [Fintype V] [Fintype E]
    (u v : E → V) (w : E → ℝ) (G : AddSubgroup ℝ)
    (hd : ∀ x, demand u v w x ∈ G)
    (e : E) (tree : rank u v (u e) = 0) : w e ∈ G :=
  tree_subgroup_on u v w G e tree (fun x _ => hd x)

/-- The target-scale functional is normalized at the actual lengths.
In particular we do not rescale the tilings. -/
theorem separate_lengths (A : Subfield ℝ) {L M : ℝ} (pos : 0 < L) (out : M / L ∉ A) :
    ∃ l : ℝ →ₗ[A] ℝ, l L = 0 ∧ l M = 1 := by
  obtain ⟨f,h,k⟩ := RationalAngleScales.target_functional A (M / L) out
  let l : ℝ →ₗ[A] ℝ :=
    { toFun := fun x => ↑(f (x/L))
      map_add' := fun x y => by rw [add_div,map_add,Subfield.coe_add]
      map_smul' := fun c x => by
        change (↑(f (((c : ℝ) * x)/L)) : ℝ) = (c:ℝ) * ↑(f (x/L))
        rw [mul_div_assoc]
        change (↑(f (c • (x/L))) : ℝ) = _
        rw [map_smul]
        rfl }
  exact ⟨l,by change (↑(f (L/L)) : ℝ) = 0; rw [div_self pos.ne',h]; rfl,
    by change (↑(f (M/L)) : ℝ) = 1; rw [k]; rfl⟩

end
end PolygonDissection.Research.RowGraph

namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation
open LeafRealAngleFiber LeafVDAngleBalance LeafRealPieces LeafVertexProjection
open LeafTreeSupport CornerDeletion
open scoped BigOperators
namespace Diagram
variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane} {f : K → RigidMotion}
variable (D : Diagram H G P Q f)

open LeafPairTransport LeafSlotPairing LeafActualVD
open LeafActualCongruence LeafGeometricPairing
open Aligned LeafDirectionalBoundary
open scoped Real

open LeafComponentBalance

variable {m n : ℕ} {L M : ℝ} (a : Regular H m L) (b : Regular G n M)
variable {A : Subfield ℝ} (ha : 2 / (m : ℝ) ∈ allowed A) (hb : 2 / (n : ℝ) ∈ allowed A)
include a b ha hb

theorem demand_allowed (x : D.V) : demand D.source D.target D.angle x ∈ allowed A := by
  have one := one_allowed A
  have sum : angleSum D.source D.target D.angle x ∈ allowed A := by
    by_cases p : x ∈ D.leftSet
    · rw [D.bipartite.corner _ (.inl p),D.left_turn a.toEquiangular x p]
      exact (allowed A).sub_mem one ha
    by_cases q : x ∈ D.rightSet
    · rw [D.bipartite.corner _ (.inr q),D.right_turn b.toEquiangular x q]
      exact (allowed A).sub_mem one hb
    rcases D.bipartite.other x p q with e|e
    · rwa [e]
    rw [e,← one_add_one_eq_two]
    exact (allowed A).add_mem one one
  rw [D.bipartite.demand_eq]
  split
  · exact (allowed A).neg_mem sum
  exact sum

theorem angle_allowed (e : D.E) (tree : D.disk (D.cluster (D.source e))) :
    D.angle e ∈ allowed A :=
  tree_subgroup D.source D.target D.angle (allowed A) (D.demand_allowed a b ha hb) e
    ((D.disk_iff _).mp tree)

/-- If the two projected areas agree for all scalar projections, the
side ratio belongs to their field of linearity. The origins of the
two projections are arbitrary. -/
theorem ratio_of_transfer (o : Bool → Plane)
    (transport : ∀ l : ℝ →ₗ[A] ℝ,
      edgeFace D.t (shifted l (o false)) none = edgeFace D.s (shifted l (o true)) none) :
    M / L ∈ A := by
  by_contra out
  obtain ⟨l,zero,one⟩ := separate_lengths A a.pos out
  have e := transport l
  rw [D.left.shifted_area D.t l _ a ha,D.right.shifted_area D.s l _ b hb,zero,one] at e
  have hn := b.size
  have pos : 0 < (n:ℝ) * (slope (Aligned.step n) / 2) := by
    have := slope_pos hn
    positivity
  simp only [sq,zero_mul,mul_zero,mul_one,neg_inj] at e
  exact pos.ne e

/-- No selected family can concentrate all of its exceptional angles
on owners that send a common point to a common point. -/
theorem exceptional_witness (out : M / L ∉ A) {S : D.Cluster → Prop} (sel : D.Selection S)
    (u v : Plane) : ∃ e : D.E, S (D.cluster (D.source e)) ∧ D.angle e ∉ allowed A ∧
      (f e.val.1).toEquiv u ≠ v := by
  by_contra no
  let o (k : Bool) := if k then v else u
  refine out (D.ratio_of_transfer a b ha hb o (fun l => D.selected_transfer sel l o ?_))
  exact fun e h g => Classical.byContradiction (fun t => no ⟨e,h,g,t⟩)

theorem visible_of_separation (out : M / L ∉ A) : D.Visible := by
  by_contra no
  obtain ⟨e,tr,bad,_⟩ := D.exceptional_witness a b ha hb out (D.select_trees no) 0 0
  exact bad (D.angle_allowed a b ha hb e tr)

include D in
theorem field_bound (out : M / L ∉ A) : (m : ℤ) + n + 6 - W m n ≤ 4 * Fintype.card K := by
  have irr : Irrational (M / L) := by
    rintro ⟨q,h⟩
    apply out
    rw [← h]
    exact SubfieldClass.ratCast_mem _ _
  exact D.regular_bound a b irr (D.visible_of_separation a b ha hb out)

omit ha hb
include D

/-- The ordinary area identity for the actual pair, derived by the same
boundary computation with the identity scalar operator. -/
theorem area_eq :
    m * slope (Aligned.step m) * L^2 = n * slope (Aligned.step n) * M^2 := by
  let id' : ℝ →ₗ[(⊤ : Subfield ℝ)] ℝ := LinearMap.id
  have e := D.usual_transfer id'
  rw [D.left.outer_area D.t id' a (all_allowed _),D.right.outer_area D.s id' b (all_allowed _)] at e
  change -((m:ℝ) * (slope (Aligned.step m) / 2 * L^2)) =
    -((n:ℝ) * (slope (Aligned.step n) / 2 * M^2)) at e
  linarith
end Diagram

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/Exceptional.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.TreeProjection
-- import hoisted: import Mathlib.LinearAlgebra.AffineSpace.Combination

/-! # Exceptional angles and common finite supports

At each endpoint of an exceptional incidence there must be a second
exceptional owner. If at most two owners occur, both take the whole
source support bijectively onto the target support. Thus they carry
one centroid to the other. The argument applies to selected components
and uses no total-angle formula for individual pieces.
-/
namespace PolygonDissection.Research.RowGraph
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section


/-- A rigid motion carries the centroid of a nonempty support to the
centroid of its image, regardless of orientation. -/
theorem rigid_centroid (g : RigidMotion) (X : Finset Plane) (h : X.Nonempty) :
    g.toEquiv (X.centroid ℝ id) = (X.image g.toEquiv).centroid ℝ id := by
  let A := asAffine g
  have eq : g.toEquiv = (A : Plane → Plane) := (coe_asAffine g).symm
  rw [eq,centroid_def,map_affineCombination X id _
    (sum_centroidWeights_eq_one_of_nonempty ℝ X h) A,← centroid_def]
  apply centroid_eq_of_inj_on_of_image_eq
  · exact fun _ _ _ _ e => (show Function.Injective A by rw [← eq]; exact g.toEquiv.injective) e
  · exact fun _ _ _ _ e => e
  simp

/-- One exceptional summand in a sum belonging to a subgroup
forces another one on the same fibre. -/
theorem second_summand {E G : Type*} [Fintype E] [AddCommGroup G]
    (w : E → G) {U : AddSubgroup G} (p : E → Prop) [DecidablePred p]
    (h : (∑ j, if p j then w j else 0) ∈ U) {e} (he : p e) (bad : w e ∉ U) :
    ∃ j, j ≠ e ∧ p j ∧ w j ∉ U := by
  by_contra! no
  rw [← add_sum_erase _ _ (mem_univ e),if_pos he] at h
  have rest : (∑ j ∈ univ.erase e, if p j then w j else 0) ∈ U := by
    apply U.sum_mem
    intro j hj
    split
    · exact no j (mem_erase.mp hj).1 ‹_›
    exact U.zero_mem
  exact bad (by simpa only [add_sub_cancel_right] using U.sub_mem h rest)

namespace Diagram
variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)
open LeafTreeSupport Aligned
variable {A : Subfield ℝ} {m n : ℕ} {L M : ℝ}
variable {U : AddSubgroup ℝ} {S : D.Cluster → Prop}

/-- Incidences on the selected components whose angles are outside U. -/
def exceptionalEdges (U : AddSubgroup ℝ) (S : D.Cluster → Prop) :=
  univ.filter fun e : D.E => S (D.cluster (D.source e)) ∧ D.angle e ∉ U

theorem mem_exceptionalEdges (e) : e ∈ D.exceptionalEdges U S ↔
    S (D.cluster (D.source e)) ∧ D.angle e ∉ U :=
  mem_filter.trans (and_iff_right (mem_univ _))

local notation "inc" => incident D.source D.target

theorem another_at (sums : ∀ x, demand D.source D.target D.angle x ∈ U)
    {x e} (he : e ∈ D.exceptionalEdges U S) (hx : inc x e) :
    ∃ j ∈ D.exceptionalEdges U S, inc x j ∧ D.owner e ≠ D.owner j := by
  obtain ⟨sel,bad⟩ := (D.mem_exceptionalEdges _).mp he
  have h := sums x
  rw [D.bipartite.demand_eq] at h
  have mass : angleSum D.source D.target D.angle x ∈ U := by
    split at h
    · exact U.neg_mem_iff.mp h
    exact h
  obtain ⟨j,ne,hj,b⟩ := second_summand D.angle (inc x) mass hx bad
  have eq (a) (ha : inc x a) : D.cluster (D.source a) = D.cluster x :=
    ha.elim (congrArg D.cluster) (fun g => (D.cluster_edge a).trans (congrArg D.cluster g))
  rw [eq e hx] at sel
  refine ⟨j,(D.mem_exceptionalEdges _).mpr (by rw [eq j hj]; exact ⟨sel,b⟩),hj,fun o => ne ?_⟩
  cases t : D.side x
  · exact D.leftCorner.injective (Subtype.ext (Prod.ext o.symm
      (((D.source_iff x t j).mp hj).trans ((D.source_iff x t e).mp hx).symm)))
  exact D.rightCorner.injective (Subtype.ext (Prod.ext o.symm
    (((D.target_iff x t j).mp hj).trans ((D.target_iff x t e).mp hx).symm)))

local notation "X" => fun e : D.E => D.point (D.source e)
local notation "Y" => fun e : D.E => D.point (D.target e)

/-- Every possible owner on a support with at most two labels
takes the full set of exceptional positions to the opposite one. -/
theorem two_support (sums : ∀ x, demand D.source D.target D.angle x ∈ U)
    {I : Finset K} (small : I.card ≤ 2)
    (cover : ∀ e ∈ D.exceptionalEdges U S, D.owner e ∈ I) {i : K} (hi : i ∈ I) :
    ((D.exceptionalEdges U S).image X).image (f i).toEquiv =
      (D.exceptionalEdges U S).image Y := by
  have full {e x} (he : e ∈ D.exceptionalEdges U S) (hx : inc x e) :
      ∃ j ∈ D.exceptionalEdges U S, inc x j ∧ D.owner j = i := by
    obtain ⟨j,hj,g,ne⟩ := D.another_at sums he hx
    have eq : {D.owner e,D.owner j} = I :=
      eq_of_subset_of_card_le (insert_subset (cover e he) (singleton_subset_iff.mpr (cover j hj)))
        (by rwa [card_pair ne])
    rw [← eq,mem_insert,mem_singleton] at hi
    exact hi.elim (fun h => ⟨e,he,hx,h.symm⟩) (fun h => ⟨j,hj,g,h.symm⟩)
  have step (e) (h : D.owner e = i) : (f i).toEquiv ((X) e) = (Y) e := by rw [← h]; rfl
  apply Subset.antisymm
  · rintro y h
    obtain ⟨_,hx,rfl⟩ := mem_image.mp h
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,g,o⟩ := full he (show inc (D.source e) e from .inl rfl)
    have p : (X) j = (X) e := (D.source_iff _ rfl j).mp g
    exact mem_image.mpr ⟨j,hj,(step _ o).symm.trans (congrArg (f i).toEquiv p)⟩
  intro y h
  obtain ⟨e,he,rfl⟩ := mem_image.mp h
  obtain ⟨j,hj,g,o⟩ := full he (show inc (D.target e) e from .inr rfl)
  have p : (Y) j = (Y) e := (D.target_iff _ rfl j).mp g
  exact mem_image.mpr ⟨_,mem_image_of_mem X hj,(step _ o).trans p⟩

/-- If all exposed paths are selected, then at least three different
owners occur outside the prescribed angle group on this selection. -/
theorem selected_exceptional (a : Regular H m L) (b : Regular G n M)
    (ha : 2 / (m:ℝ) ∈ allowed A) (hb : 2 / (n:ℝ) ∈ allowed A)
    (out : M/L ∉ A) (sel : D.Selection S) :
    3 ≤ ((D.exceptionalEdges (allowed A) S).image D.owner).card := by
  by_contra! no
  let B := D.exceptionalEdges (allowed A) S
  obtain ⟨e,hs,bad,miss⟩ := D.exceptional_witness a b ha hb out sel
    ((B.image X).centroid ℝ id) ((B.image Y).centroid ℝ id)
  have he : e ∈ B := (D.mem_exceptionalEdges _).mpr ⟨hs,bad⟩
  have transfer := D.two_support (D.demand_allowed a b ha hb)
    (show (B.image D.owner).card ≤ 2 from Nat.le_of_lt_succ no)
    (S := S) (fun _ h => mem_image_of_mem _ h) (mem_image_of_mem _ he)
  apply miss
  exact (rigid_centroid (f (D.owner e)) (B.image X) ⟨_,mem_image_of_mem _ he⟩).trans
    (congrArg (fun Z : Finset Plane => Z.centroid ℝ id) transfer)

/-- Pieces with at least one true corner outside the given subgroup. -/
def exceptional (U : AddSubgroup ℝ) : Finset K :=
  (D.exceptionalEdges U (fun _ => True)).image D.owner

theorem mem_exceptional {U : AddSubgroup ℝ} (i : K) :
    i ∈ D.exceptional U ↔ ∃ e, D.owner e = i ∧ D.angle e ∉ U := by
  simp only [exceptional,mem_image,mem_exceptionalEdges,true_and,and_comm]

theorem three_exceptional (a : Regular H m L) (b : Regular G n M)
    (ha : 2 / (m:ℝ) ∈ allowed A) (hb : 2 / (n:ℝ) ∈ allowed A) (out : M/L ∉ A) :
    3 ≤ (D.exceptional (allowed A)).card :=
  D.selected_exceptional a b ha hb out D.select_all

theorem exceptional_all (a : Regular H m L) (b : Regular G n M)
    (ha : 2 / (m:ℝ) ∈ allowed A) (hb : 2 / (n:ℝ) ∈ allowed A) (out : M/L ∉ A)
    (three : Fintype.card K = 3) :
    D.exceptional (allowed A) = univ :=
  eq_univ_of_card _ (le_antisymm (card_le_univ _) (three.symm ▸ D.three_exceptional a b ha hb out))

theorem quarter_turn (A : Subfield ℝ) : (1:ℝ)/2 ∈ allowed A := by
  rw [allowed_iff,show (1:ℝ)/2*Real.pi = Real.pi/2 by ring,
    Real.cos_pi_div_two,Real.sin_pi_div_two]
  exact ⟨A.zero_mem,A.one_mem⟩

end Diagram
end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/FreeArea.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.PortDirections
-- import hoisted: import PolygonDissection.Research.RowGraph.TreeProjection

/-! # Projected area only needs the directions of free true edges -/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open EndpointGeometry LeafGeometricPairing LeafActualVD LeafSlotPairing
open LeafPairTransport LeafActualCongruence LeafRigidOrientation
open Aligned
open scoped ComplexConjugate

open LeafDirectionalBoundary
variable {A : Subfield ℝ} (l : ℝ →ₗ[A] ℝ)

/-- Direction vector over the scalar field of the projection. -/
def over (A : Subfield ℝ) (v : ℂ) := v.re ∈ A ∧ v.im ∈ A

theorem aligned_eq {z : ℂ} (n : ‖z‖ = 1) (d : over A z) (x y : ℂ) :
    form l z x y = form l 1 x y := by
  rw [form,det_unit l (by rw [Complex.norm_conj,n]) (by rw [Complex.conj_re];exact d.1)
    (by rw [Complex.conj_im];exact A.neg_mem d.2),form,map_one,one_mul,one_mul]

theorem linear_form (g : RigidMotion) (h : over A (axis g)) (x y : ℂ) :
    form l 1 (linear g x) (linear g y) =
      if orientation g = 1 then form l 1 x y else -(form l 1 x y) := by
  unfold linear
  rw [form,form,map_one,one_mul,one_mul,one_mul,one_mul,det_unit l (axis_norm _) h.1 h.2]
  split
  · rfl
  simp only [det,Complex.conj_re,Complex.conj_im,map_neg,mul_neg,neg_mul,neg_sub]
  ring

def chartArea (p q : Plane) := form l 1 (coord p) (coord q)

theorem chart_motion (g : RigidMotion) (h : over A (axis g)) {p q r s : Plane}
    (ends : (r,s) = if orientation g = 1 then (g.toEquiv p,g.toEquiv q)
      else (g.toEquiv q,g.toEquiv p)) :
    chartArea l r s = chartArea l p q + form l 1 (origin g) (coord q)
      - form l 1 (origin g) (coord p) := by
  rw [chartArea,chartArea,← translate]
  have e (u : Plane) : coord (g.toEquiv u) = linear g (coord u + origin g) := pulled g _
  by_cases pos : orientation g = 1
  · rw [if_pos pos,Prod.mk.injEq] at ends
    rw [ends.1,ends.2,e,e,linear_form l g h,if_pos pos]
  rw [if_neg pos,Prod.mk.injEq] at ends
  rw [ends.1,ends.2,e,e,linear_form l g h,if_neg pos,Aligned.swap,neg_neg]

variable (axes : ∀ i, over A (axis (f i))) (free : ∀ x, D.cutEdge x = x → over A (D.heading x))

include axes
theorem chart_transfer :
    (∑ x, chartArea l (D.T.p x) (D.T.q x)) = ∑ y, chartArea l (D.S.p y) (D.S.q y) := by
  let g (x : Piece D.t) := form l 1 (origin (f (D.T.owner x))) (coord (D.T.p x))
  have eq (x : Piece D.t) : chartArea l (D.S.p (D.matchEdge x)) (D.S.q (D.matchEdge x)) =
      chartArea l (D.T.p x) (D.T.q x) + g (realStep D.t x) - g x := by
    dsimp only [g,T]
    rw [real_step_owner,real_step_point]
    exact chart_motion l _ (axes _) (D.match_oriented x)
  rw [← Equiv.sum_comp D.matchEdge,Finset.sum_congr rfl (fun x _ => eq x),sum_sub_distrib,
    sum_add_distrib,Equiv.sum_comp,add_sub_cancel_right]

include free
/-- Transfer between the two host boundaries. The comparison with
the aligned sum takes place after cancellation, so that only free
edges enter the field condition. -/
theorem free_transfer :
    edgeFace D.t (value l) none = edgeFace D.s (value l) none := by
  let o : Bool → Plane := fun _ => (0,0)
  let read (x : D.AllEdges) :=
    chartArea l (LeafActualPairing.p D.T D.S x) (LeafActualPairing.q D.T D.S x)
  rw [← shifted_zero]
  refine D.compare_boundary l o read ?_ ?_ (D.chart_transfer l axes)
  · intro x h
    rw [view,show o (placement x) = (0,0) from rfl,shifted_zero]
    exact (aligned_eq l (norm_dir _) (free x h) _ _).symm
  intro x h
  obtain ⟨_,r,s⟩ := D.cut_opposite h
  dsimp only [read,chartArea]
  rw [← r,← s,Aligned.swap]

theorem ratio_mem {m n : ℕ} {L M : ℝ}
    (a : Regular H m L) (b : Regular G n M)
    (ha : 2/(m:ℝ) ∈ allowed A) (hb : 2/(n:ℝ) ∈ allowed A) : M/L ∈ A := by
  apply D.ratio_of_transfer a b ha hb (fun _ => (0,0))
  intro g
  rw [shifted_zero]
  exact D.free_transfer g axes free

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/FromDissection.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Scale
-- import hoisted: import PolygonDissection.Research.RowGraph.TreeProjection
-- import hoisted: import PolygonDissection.ProblemNormalizationTransport

/-! # The general regular polygon bound for common dissections

The input on pieces in the last theorem is exactly
`ProblemStatement.CommonDissection ProblemStatement.SimplePolygon`.
All subdivision, graph, area and number-theoretic hypotheses have
been discharged for this class. The hosts need no normalization.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement
open scoped Classical
noncomputable section

variable {H G : Set Plane} {m n k : ℕ} {L M : ℝ}

namespace Diagram

variable {K : Type*} [Fintype K] {P Q : K → Set Plane} {f : K → RigidMotion}
    (D : Diagram H G P Q f) (a : Regular H m L) (b : Regular G n M) (ne : m ≠ n)
include D a b ne

theorem separated :
    ∃ A : Subfield ℝ, 2 / (m:ℝ) ∈ Aligned.allowed A ∧ 2 / (n:ℝ) ∈ Aligned.allowed A ∧
      M / L ∉ A :=
  Conjugates.separation a.size b.size ne a.pos b.pos (D.area_eq a b)

theorem scale_irrational : Irrational (M / L) := by
  obtain ⟨A,_,_,out⟩ := D.separated a b ne
  rintro ⟨q,h⟩
  exact out (h ▸ SubfieldClass.ratCast_mem A q)

theorem visible_of_regular : D.Visible := by
  obtain ⟨_,ha,hb,out⟩ := D.separated a b ne
  exact D.visible_of_separation a b ha hb out

theorem bound : (m : ℤ) + n + 6 - W m n ≤ 4 * Fintype.card K :=
  D.regular_bound a b (D.scale_irrational a b ne) (D.visible_of_regular a b ne)

end Diagram

/-- Two explicit tilings with a specified motion for each piece. -/
theorem regular_tiling_bound {K : Type*} [Fintype K] {P Q : K → Set Plane}
    (B : Tiling H P) (C : Tiling G Q) (f : K → RigidMotion)
    (hf : ∀ i, (f i).toEquiv '' P i = Q i) (a : Regular H m L) (b : Regular G n M)
    (ne : m ≠ n) : m + n + 6 ≤ 4 * Fintype.card K + W m n := by
  obtain ⟨D⟩ := Diagram.of_tilings B C hf
  have := D.bound a b ne
  omega

/-- Extract a single diagram from PD's statement of a dissection. -/
theorem diagram_of_dissection (p : SimplePolygon H) (q : SimplePolygon G)
    (u : Convex ℝ H) (v : Convex ℝ G) (d : CommonDissection SimplePolygon H G k) :
    ∃ (P Q : Fin k → Set Plane) (f : Fin k → RigidMotion), Nonempty (Diagram H G P Q f) := by
  obtain ⟨P,f,hp,cp,cq,dp,dq⟩ := d
  let Q := fun i => (f i).toEquiv '' P i
  have hq (i) : SimplePolygon (Q i) := by
    apply ProblemNormalization.simplePolygon_image (f i).toEquiv 1 one_ne_zero _ (hp i)
    intro x y
    rw [one_mul]
    exact (f i).preserves x y
  exact ⟨P,Q,f,Diagram.of_tilings ⟨p,u,hp,cp,dp⟩ ⟨q,v,hq,cq,dq⟩ (fun _ => rfl)⟩

/-- Unequal side counts, arbitrary positive scales and positions,
possibly nonconvex simple pieces, with reflections allowed. -/
theorem regular_polygon_bound (p : SimplePolygon H) (q : SimplePolygon G)
    (u : Convex ℝ H) (v : Convex ℝ G) (a : Regular H m L) (b : Regular G n M)
    (ne : m ≠ n) (d : CommonDissection SimplePolygon H G k) :
    m + n + 6 ≤ 4 * k + W m n := by
  obtain ⟨_,_,_,⟨D⟩⟩ := diagram_of_dissection p q u v d
  have h := D.bound a b ne
  rw [Fintype.card_fin] at h
  omega

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/MirrorPhase.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.PortDirections

/-! # Comparing orientations modulo one rotation -/
namespace PolygonDissection.Research.RowGraph
open ProblemStatement Aligned
open scoped Classical ComplexConjugate
noncomputable section

namespace Phase
variable {b c u z x y : ℂ}

/-- Quotient by the cyclic group generated by u, in equation form. -/
def Same (u x y : ℂ) := ∃ n : ℤ, x = u^n * y

theorem equiv (nu : ‖u‖ = 1) : Equivalence (Same u) := by
  have ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [nu];exact one_ne_zero)
  constructor
  · exact fun x => ⟨0,by simp⟩
  · rintro x y ⟨n,e⟩
    exact ⟨-n,by rw [e,← mul_assoc,← zpow_add₀ ne,neg_add_cancel,zpow_zero,one_mul]⟩
  rintro x y z ⟨n,rfl⟩ ⟨m,rfl⟩
  exact ⟨n+m,by rw [zpow_add₀ ne,mul_assoc]⟩

/-- b is an orientation-preserving reference, c an orientation-reversing one.
The comparison on the right shore is either the identity or their
relative reflection. Neither reference has a prescribed axis. -/
def read (b c : ℂ) (shore state : Bool) (z : ℂ) : ℂ :=
  if shore then (if state then b*c*conj z else z)
  else (if state then b*z else c*conj z)

theorem read_neg (b c : ℂ) (shore state : Bool) (z : ℂ) :
    read b c shore state (-z) = -read b c shore state z := by
  cases shore <;> cases state <;> simp [read]

variable (nb : ‖b‖ = 1) (nc : ‖c‖ = 1)
include nb nc

theorem read_norm (shore state : Bool) (z : ℂ) :
    ‖read b c shore state z‖ = ‖z‖ := by
  cases shore <;> cases state <;> simp [read,norm_mul,nb,nc]

open Diagram LeafRigidOrientation

theorem respects (nu : ‖u‖ = 1) (g : RigidMotion)
    (e : Same u (axis g) (if mirror g then c else b)) (a : Bool) (z : ℂ) :
    Same u (read b c false a z) (read b c true (!(xor a (mirror g))) (linear g z)) := by
  have ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [nu];exact one_ne_zero)
  obtain ⟨n,h⟩ := e
  have cu : conj (u^n) = (u^n)⁻¹ := (Complex.inv_eq_conj (by rw [norm_zpow,nu,one_zpow])).symm
  have h1 : u^n * (u^n)⁻¹ = 1 := mul_inv_cancel₀ (zpow_ne_zero _ ne)
  by_cases s : orientation g = 1
  · simp [mirror,s] at h ⊢
    cases a
    · refine ⟨n,?_⟩
      simp [read,linear,h,s,cu]
      calc
        _ = (u ^ n * (u ^ n)⁻¹) * (conj b * b) * (c * conj z) := by rw [h1,unit_cancel nb,one_mul,one_mul]
        _ = _ := by ring
    exact (equiv nu).symm ⟨n,by simp [read,linear,h,s,mul_assoc]⟩
  simp [mirror,s] at h ⊢
  cases a
  · exact (equiv nu).symm ⟨n,by simp [read,linear,h,s,mul_assoc]⟩
  refine ⟨n,?_⟩
  simp [read,linear,h,s,cu]
  calc
    _ = (u ^ n * (u ^ n)⁻¹) * (conj c * c) * (b * z) := by rw [h1,unit_cancel nc,one_mul,one_mul]
    _ = _ := by ring

omit nb nc

/-- Multiplication by a finite-order factor preserves finite order.
Cancellation in the ambient monoid is unnecessary. -/
theorem root_left {M : Type*} [CommMonoid M] {x y : M} (r : IsOfFinOrder y) :
    IsOfFinOrder (x * y) ↔ IsOfFinOrder x := by
  refine ⟨fun h => ?_,fun h => h.mul r⟩
  obtain ⟨n,hn,e⟩ := r.exists_pow_eq_one
  exact IsOfFinOrder.of_pow (by simpa only [mul_pow,e,mul_one] using h.pow (n := n)) hn.ne'

theorem root_right {M : Type*} [CommMonoid M] {x y : M} (r : IsOfFinOrder x) :
    IsOfFinOrder (x * y) ↔ IsOfFinOrder y := by
  rw [mul_comm];exact root_left r

theorem root_minus : IsOfFinOrder (-z) ↔ IsOfFinOrder z := by
  rw [← neg_one_mul,root_right (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨2,by decide,by norm_num⟩ : IsOfFinOrder (-1:ℂ))]

theorem root_bar : IsOfFinOrder (conj z) ↔ IsOfFinOrder z :=
  Function.Injective.isOfFinOrder_iff (f := (starRingEnd ℂ).toMonoidHom) (starRingEnd ℂ).injective

/-- Over a division monoid, including a field with its zero,
a nonzero integer exponent detects finite order. -/
theorem finite_zpow_iff {M : Type*} [DivisionMonoid M] {a : M}
    {n : ℤ} (ne : n ≠ 0) : IsOfFinOrder (a^n) ↔ IsOfFinOrder a := by
  rw [isOfFinOrder_iff_zpow_eq_one,isOfFinOrder_iff_zpow_eq_one]
  constructor
  · rintro ⟨m,h,t⟩
    exact ⟨n*m,mul_ne_zero ne h,by rw [zpow_mul,t]⟩
  rintro ⟨m,h,t⟩
  exact ⟨m,h,by rw [← zpow_mul,mul_comm,zpow_mul,t,one_zpow]⟩

theorem root_same (ru : IsOfFinOrder u) (e : Same u x y) :
    IsOfFinOrder x ↔ IsOfFinOrder y := by
  obtain ⟨n,rfl⟩ := e
  by_cases h : n = 0
  · simp [h]
  exact root_right ((finite_zpow_iff h).mpr ru)

theorem cyclic (h : ∃ n : ℤ, (-1:ℂ) = u^n) : IsOfFinOrder u := by
  obtain ⟨n,t⟩ := h
  have nz : n ≠ 0 := by rintro rfl;norm_num at t
  exact (finite_zpow_iff nz).mp (by rw [← t,root_minus]; exact .one)

/-- For a right-to-right match with equal bits, the product of the
two reference axes is rational in angle. -/
theorem reflection (ru : IsOfFinOrder u) (rx : IsOfFinOrder x) (ry : IsOfFinOrder y)
    (e : Same u (read b c true false x) (read b c true true y)) : IsOfFinOrder (b*c) := by
  exact (root_left (root_bar.mpr ry)).mp ((root_same ru e).mp rx)

theorem read_root (rb : IsOfFinOrder b) (rc : IsOfFinOrder c) (k a : Bool) :
    IsOfFinOrder (read b c k a z) ↔ IsOfFinOrder z := by
  cases k <;> cases a <;> simp [read,root_right rb,root_right rc,
    root_right (rb.mul rc),root_bar]

/-- On the right, rationality follows from the relative axis alone. -/
theorem right_root (rh : IsOfFinOrder (b*c)) (a : Bool) :
    IsOfFinOrder (read b c true a z) ↔ IsOfFinOrder z := by
  cases a <;> simp [read,root_right rh,root_bar]

theorem left_root (rh : IsOfFinOrder (b*c)) (rz : IsOfFinOrder z) (a : Bool)
    (h : IsOfFinOrder (read b c false a z)) : IsOfFinOrder b ∧ IsOfFinOrder c := by
  cases a
  · have t : IsOfFinOrder c := (root_left (root_bar.mpr rz)).mp h
    exact ⟨(root_left t).mp rh,t⟩
  have t : IsOfFinOrder b := (root_left rz).mp h
  exact ⟨t,(root_right t).mp rh⟩

include nc in
/-- Changing the state reflects both readings by the same rule. -/
theorem change (k : Bool) (z : ℂ) :
    read b c k true z = b*c * conj (read b c k false z) := by
  cases k
  · simp only [read,Bool.false_eq_true,if_false,if_true,map_mul,starRingEnd_self_apply]
    rw [show b*c*(conj c * z) = b * (conj c * c) * z by ring,unit_cancel nc,mul_one]
  rfl

include nc in
theorem state_iff (rh : IsOfFinOrder (b*c)) (k a : Bool) :
    IsOfFinOrder (read b c k a z) ↔ IsOfFinOrder (read b c k false z) := by
  cases a
  · rfl
  rw [change (b := b) nc,root_right rh,root_bar]

end Phase

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/SingleGap.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.RowGraph.Separated

/-! # The unique two-unit deficit at equality

The gap here uses every straight mark, unlike the cost used in
proving separation. No choice of a marked path is required.
-/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open LeafPairTransport LeafActualVD LeafVDComponent
variable {L M : ℝ} (p : 0 < L)
local notation "N" => D.wiring p
local notation "F" => Cut.Class (Wiring.cut (D.wiring p))
variable {m n : ℕ} (a : Equiangular H m) (b : Equiangular G n)

include a b

theorem share_pos {C} (hit : D.hit C) : 0 < D.share m n C := by
  have hm := a.size
  have hn := b.size
  have u : 0 < A m := by have := A_cases hm; omega
  have v : 0 < A n := by have := A_cases hn; omega
  unfold share
  unfold Diagram.hit at hit
  rcases Nat.add_pos_iff_pos_or_pos.mp hit with l|r <;> positivity

theorem gap_nonneg {C} (pure : ¬D.mixed C) : 0 ≤ D.gap m n C := by
  by_cases tree : D.disk C
  · have pos := D.share_pos a b (D.disk_corners C tree)
    obtain ⟨z,e⟩ := D.even_gap a b pure
    have lo : (-1:ℝ) < z := by
      rw [gap,show chi D.source C.val = 1 from tree,Int.cast_one] at e
      linarith [Nat.cast_nonneg (α := ℝ) (D.eCount C)]
    have nn : (0:ℤ) ≤ z := by
      have : (-1:ℤ) < z := by exact_mod_cast lo
      omega
    rw [e]
    positivity
  have le := D.chi_le C
  unfold disk at tree
  have np : (chi D.source C.val : ℝ) ≤ 0 := by
    exact_mod_cast (show chi D.source C.val ≤ 0 by omega)
  have sh : 0 ≤ D.share m n C := by unfold share; positivity
  rw [gap]
  linarith [Nat.cast_nonneg (α := ℝ) (D.eCount C)]

theorem gap_sum :
    ∑ C, D.gap m n C = ((4*(Fintype.card K:ℤ) - m - n - 4 + (A m + A n : ℕ) : ℤ):ℝ) := by
  have hm := a.size
  have hn := b.size
  have total : ∑ C, D.share m n C = (A m:ℝ) + A n := by
    simp only [share,r,sCount]
    rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_div,← sum_div,← Nat.cast_sum,← Nat.cast_sum,
      D.sum_card,D.sum_card,D.left_size a,D.right_size b,div_self (by positivity : (m:ℝ) ≠ 0),
      div_self (by positivity : (n:ℝ) ≠ 0),mul_one,mul_one]
  have e := D.euler_marks
  rw [D.left_size a,D.right_size b] at e
  have eq := congrArg (fun z : ℤ => (z:ℝ)) e
  try dsimp at eq
  simp only [gap,eCount,sum_add_distrib,sum_sub_distrib,total,← mul_sum,← Int.cast_sum,
    D.sum_chi,← Nat.cast_sum,D.sum_card]
  push_cast at eq ⊢
  linarith

variable (win : m.gcd n < W m n) (eq : m + n + 6 = 4 * Fintype.card K + W m n)

include win eq

theorem gap_two : ∑ C, D.gap m n C = 2 := by
  have w : W m n = A m + A n := by unfold W at *; omega
  rw [D.gap_sum a b,show 4*(Fintype.card K:ℤ) - m - n - 4 + (A m + A n : ℕ) = 2 by omega]
  norm_num

variable (pure : D.separate)
include pure

theorem gap_le (C : D.Cluster) : D.gap m n C ≤ 2 :=
  (single_le_sum (f := D.gap m n) (fun t _ => D.gap_nonneg a b (pure t))
    (mem_univ C)).trans_eq (D.gap_two a b win eq)

theorem gap_cases (C : D.Cluster) : D.gap m n C = 0 ∨ D.gap m n C = 2 := by
  have nn := D.gap_nonneg a b (pure C)
  have le := D.gap_le a b win eq pure C
  obtain ⟨z,e⟩ := D.even_gap a b (pure C)
  have lo : (0:ℤ) ≤ z := by exact_mod_cast (show (0:ℝ) ≤ z by linarith)
  have hi : z ≤ 1 := by exact_mod_cast (show (z:ℝ) ≤ 1 by linarith)
  rcases (show z = 0 ∨ z = 1 by omega) with h|h <;> simp [e,h]

theorem single_gap : ∃! C, D.gap m n C = 2 := by
  obtain ⟨C,h⟩ : ∃ C, D.gap m n C = 2 := by
    by_contra! no
    have z := sum_eq_zero (s := (univ : Finset D.Cluster))
      (fun c _ => (D.gap_cases a b win eq pure c).resolve_right (no c))
    linarith [D.gap_two a b win eq]
  refine ⟨C,h,?_⟩
  intro T hT
  by_contra ne
  have l := two_le_total (D.gap m n) (fun t => D.gap_nonneg a b (pure t)) ne
  linarith [D.gap_two a b win eq]

theorem nontree_marks {C} (hit : D.hit C) (nd : ¬D.disk C) :
    2 * (D.eCount C:ℝ) ≤ D.gap m n C := by
  have h := D.gap_le a b win eq pure C
  have pos := D.share_pos a b hit
  have le := D.chi_le C
  unfold disk at nd
  have np : (chi D.source C.val : ℝ) ≤ 0 := by
    exact_mod_cast (show chi D.source C.val ≤ 0 by omega)
  rw [gap] at h ⊢
  have lt : D.eCount C < 2 := by exact_mod_cast (show (D.eCount C:ℝ) < 2 by linarith)
  have gg := D.gap_cases a b win eq pure C
  rw [gap] at gg
  have one : (D.eCount C:ℝ) ≤ 1 := by exact_mod_cast (show D.eCount C ≤ 1 by omega)
  rcases gg with g|g <;> linarith [Nat.cast_nonneg (α := ℝ) (D.eCount C)]

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/Bearing.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.RowGraph.MirrorPhase
-- import hoisted: import PolygonDissection.Research.RowGraph.Site

/-! # The sign at a real junction and the two folds of an exterior row -/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

namespace Tiling
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
variable (B : Tiling H P) (w : Raw (withExterior H P))
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "X" => Corner w.data

variable (h : RayUnique w)
local notation "σ" => follow w h
open Equiv.Perm

open Aligned
local notation "Δ" => roll w h

theorem fold_dir (i : X) (e : Fold w h i) :
    dir (chord w (σ i)) = -dir (chord w i) := by
  obtain ⟨c,n,eq⟩ := fold_ratio w h i e
  rw [← dir_neg (chord_ne w _),show chord w (σ i) = ((-c:ℝ):ℂ) * -chord w i by
    rw [eq,Complex.ofReal_neg,neg_mul_neg]]
  exact congrArg rot (Complex.arg_real_mul _ (neg_pos.mpr n))

theorem straight_dir (i : X) (e : ¬Fold w h i) :
    dir (chord w (σ i)) = dir (chord w i) := by
  obtain ⟨c,n,eq⟩ := straight_ratio w h i e
  rw [eq]
  exact congrArg rot (Complex.arg_real_mul _ n)

include B
theorem gap_dir {i : Loose w} (e : Missing w h i) :
    dir (chord w (σ i.val)) = -dir (chord w i.val) :=
  fold_dir w h _ ((B.rim_fold w h ((B.rim_cycle w h).mpr
    ⟨σ i.val,sameCycle_apply_right.mpr .rfl,e⟩)).mpr (.inr e))

theorem roll_dir (i : Loose w) :
    dir (chord w (Δ i).val) =
      if Missing w h i ∨ ¬Fold w h i.val then dir (chord w i.val) else -dir (chord w i.val) := by
  rw [roll_val]
  by_cases e : Missing w h i
  · have t := (B.rim_fold w h (B.exterior_rim w e)).mpr (.inl e)
    rw [if_pos e,if_pos (Or.inl e),fold_dir w h _ t,B.gap_dir w h e,neg_neg]
  rw [if_neg e]
  by_cases t : Fold w h i.val
  · rw [if_neg (by tauto),fold_dir w h _ t]
  rw [if_pos (Or.inr t),straight_dir w h _ t]

end Tiling

open Aligned
/-- A choice of axes on the host plane only. No piece direction is
required in this hypothesis. -/
def RationalSides (H : Set Plane) : Prop :=
  ∀ ⦃x y⦄, trueEdge H x y → IsOfFinOrder (dir (vector x y))

theorem Tiling.rim_direction {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
    (B : Tiling H P) (w : Raw (withExterior H P)) (h : RayUnique w)
    (r : RationalSides H) {i : Loose w} (e : Missing w h i) : IsOfFinOrder (dir (chord w i.val)) := by
  have d : IsOfFinOrder (dir (chord w (follow w h i.val))) := r (B.true_side w e)
  rwa [B.gap_dir w h e,Phase.root_minus] at d

namespace Diagram

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open EndpointGeometry LeafGeometricPairing LeafActualVD LeafSlotPairing
open LeafPairTransport LeafActualCongruence LeafRigidOrientation
open Aligned
open scoped ComplexConjugate

variable {L : ℝ} (p : 0 < L)
local notation "N" => D.wiring p

theorem bearing_next (i : D.Intervals) :
    D.bearing ((N).next i) =
      if (N).gap i ∨ (N).mark i then D.bearing i else -D.bearing i := by
  rw [D.wire_track]
  cases i with
  | inl i =>
    rw [tracks,(Track.inl _ _).gap,(Track.inl _ _).mark,D.axes₁.gap_iff p,
      D.axes₁.mark_iff p D.left]
    exact (D.left.roll_dir D.t D.ht i).trans (by split_ifs <;> rfl)
  | inr i =>
    rw [tracks,(Track.inr _ _).gap,(Track.inr _ _).mark,D.axes₂.gap_iff p,
      D.axes₂.mark_iff p D.right]
    exact (D.right.roll_dir D.s D.hs i).trans (by split_ifs <;> rfl)

theorem shore_next (i : D.Intervals) : (N).kind ((N).next i) = (N).kind i := by
  rw [D.wire_track]; cases i <;> rfl

theorem phase_link (b c : ℂ) (i : D.Intervals) (a : Bool) (h : ¬(N).gap i) :
    D.readState (Phase.read b c) ((N).next i,false) (!a) =
      (if (N).mark i then -1 else 1) * D.readState (Phase.read b c) (i,true) a := by
  rw [D.read_port p,D.read_port p,D.shore_next,D.bearing_next]
  by_cases m : (N).mark i <;> simp [m,h,Phase.read_neg]

variable (a : RationalSides H) (b : RationalSides G)
include a b

theorem bearing_gap (i) (g : (N).gap i) : IsOfFinOrder (D.bearing i) := by
  rw [D.wire_track,tracks] at g
  cases i with
  | inl i =>
    rw [(Track.inl _ _).gap,D.axes₁.gap_iff p] at g
    exact D.left.rim_direction D.t D.ht a g
  | inr i =>
    rw [(Track.inr _ _).gap,D.axes₂.gap_iff p] at g
    exact D.right.rim_direction D.s D.hs b g

theorem bearing_fixed {d} (e : (N).join d = d) : IsOfFinOrder (D.bearing d.1) := by
  have g := ((N).join_eq d).mp e
  have s := D.bearing_gap p a b _ g
  rw [← (N).port_at d]
  cases d.2
  · rw [Track.port_false]
    try dsimp only
    rw [D.bearing_next,if_pos (Or.inl g)]
    exact s
  exact s

end Diagram

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/IntrinsicBound.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Convexity
-- import hoisted: import PolygonDissection.Research.RowGraph.FromDissection

/-! # Dissection bounds from intrinsic turns -/
namespace PolygonDissection.Research.RowGraph
open ProblemStatement
noncomputable section

variable {H G : Set Plane} {m n k : ℕ} {L M : ℝ}
    (p : SimplePolygon H) (q : SimplePolygon G)
include p q

/-- The vertex bound for equiangular polygons. Neither constant
side lengths nor convexity are part of the hypotheses. -/
theorem Equiangular.bound (a : Equiangular H m) (b : Equiangular G n)
    (d : CommonDissection SimplePolygon H G k) :
    m + n + 4 ≤ 4 * k + 2 * max (m.gcd n) (m.gcd 2 + n.gcd 2) := by
  obtain ⟨_,_,_,⟨D⟩⟩ := diagram_of_dissection p q (a.convex p) (b.convex q) d
  have h := D.vertex_bound a b
  rw [Fintype.card_fin] at h
  omega

/-- The original general bound from intrinsic data, including arbitrary
scales and placements. Convexity follows from the measured turns. -/
theorem Regular.bound (a : Regular H m L) (b : Regular G n M) (ne : m ≠ n)
    (d : CommonDissection SimplePolygon H G k) : m+n+6 ≤ 4*k + W m n :=
  regular_polygon_bound p q (a.toEquiangular.convex p) (b.toEquiangular.convex q) a b ne d

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/JointShare.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.SingleGap
-- import hoisted: import PolygonDissection.Research.RowGraph.JointBudget
-- import hoisted: import PolygonDissection.Research.RowGraph.RimVisits

/-! # Equality limits the number of physical contacts

Both orientations of the proof use the same diagram. In a component
containing corners only of the opposite shore, contact is impossible
on a tree. Off a tree it has to use one of the scarce marks.
-/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open LeafPairTransport LeafActualVD LeafVDComponent
variable {L M : ℝ} (p : 0 < L)
local notation "N" => D.wiring p
local notation "F" => Cut.Class (Wiring.cut (D.wiring p))
variable {m n : ℕ} (a : Equiangular H m) (b : Equiangular G n)

theorem share_side (k : Bool) {C : D.Cluster} (off : (C.val ∩ D.hostSet (!k)).card = 0) :
    D.share m n C =
      A (if k then n else m) * ((C.val ∩ D.hostSet k).card / ((if k then n else m : ℕ):ℝ)) := by
  cases k
  · change D.sCount C = 0 at off
    simp [share,off,hostSet,r]
  change D.r C = 0 at off
  simp [share,off,hostSet,sCount]

theorem other_marks (k : Bool) {C : D.Cluster} (off : (C.val ∩ D.hostSet k).card = 0) :
    (C.val ∩ D.joints k).card ≤ D.eCount C := by
  apply card_le_card
  intro x hx
  obtain ⟨mem,j⟩ := mem_inter.mp hx
  refine mem_inter.mpr ⟨mem,(D.joint_type j).resolve_left ?_⟩
  intro c
  exact Nat.ne_of_gt (card_pos.mpr ⟨x,mem_inter.mpr ⟨mem,c⟩⟩) off

variable (win : m.gcd n < W m n) (eq : m + n + 6 = 4 * Fintype.card K + W m n)

variable (pure : D.separate) (sep : (D.wiring p).Separated)
include a b win eq pure sep

theorem joint_share (k : Bool) (C : D.Cluster) :
    let j := if k then n else m
    2 * ((C.val ∩ D.joints k).card : ℝ) ≤
      (1 - (2 + (A j:ℝ)) / j) * (C.val ∩ D.hostSet k).card + D.gap m n C := by
  let j := if k then n else m
  change _ ≤ (1 - (2 + (A j:ℝ)) / j) * _ + _
  by_cases none : (C.val ∩ D.hostSet (!k)).card = 0
  · have turn : ∀ x ∈ D.hostSet k, D.turn x = 2 / (j:ℝ) := by
      cases k
      · exact D.left_turn a
      exact D.right_turn b
    apply le_trans (D.joint_budget C k turn none)
    rw [gap,D.share_side k none]
    unfold j
    exact le_of_eq (by ring)
  have h : D.hit C ∧ (C.val ∩ D.hostSet k).card = 0 := by
    have e := pure C
    unfold mixed at e
    unfold hit
    cases k
    · change D.sCount C ≠ 0 at none
      change _ ∧ D.r C = 0
      omega
    change D.r C ≠ 0 at none
    change _ ∧ D.sCount C = 0
    omega
  rw [h.2,Nat.cast_zero,mul_zero,zero_add]
  by_cases tree : D.disk C
  · have z : (C.val ∩ D.joints k).card = 0 := by
      by_contra ne
      obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
      exact Nat.ne_of_gt (D.joint_tree p sep tree (mem_inter.mp hx).1 (mem_inter.mp hx).2) h.2
    rw [z,Nat.cast_zero,mul_zero]
    exact D.gap_nonneg a b (pure C)
  apply le_trans _ (D.nontree_marks a b win eq pure h.1 tree)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (D.other_marks k h.2)) (by norm_num)

theorem joint_bound (k : Bool) :
    2 * (D.joints k).card + A (if k then n else m) ≤ (if k then n else m) := by
  let j := if k then n else m
  have size : (D.hostSet k).card = j := by
    cases k
    · exact D.left_size a
    exact D.right_size b
  have hj : 0 < (j:ℝ) := by
    have lo : 3 ≤ j := by cases k; exact a.size; exact b.size
    positivity
  have s := sum_le_sum (s := univ) (fun C _ => D.joint_share p a b win eq pure sep k C)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← Nat.cast_sum,← Nat.cast_sum,D.sum_card,D.sum_card,
    D.gap_two a b win eq,size] at s
  change 2 * ((D.joints k).card:ℝ) ≤ (1 - (2 + (A j:ℝ)) / j) * j + 2 at s
  rw [sub_mul,div_mul_cancel₀ _ hj.ne',one_mul] at s
  exact_mod_cast (show 2 * ((D.joints k).card:ℝ) + A j ≤ j by linarith)

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/RegularHull.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.CircularTurn
-- import hoisted: import PolygonDissection.Research.RowGraph.FromDissection

/-! # Applying the dissection bound to explicit regular polygons

The supporting-line description identifies the intrinsic sides in
both orientations. The result has no host, angle or scale hypotheses
besides the two nonzero radius vectors and the two polygon sizes.
-/
namespace PolygonDissection.Research.RowGraph.RegularHull
open ProblemStatement Aligned Conjugates
open scoped Classical BigOperators ComplexConjugate Real
noncomputable section

variable {n : ℕ} {c a : ℂ}

open EndpointGeometry LeafRigidCorners LeafTrueEdges DirectedAngle

variable (c)

theorem side_true (ha : a ≠ 0) (h : 3 ≤ n) (i : Fin n) :
    trueEdge (polygon c a n) (vertex c a n i) (vertex c a n (ProblemStatement.next i)) := by
  refine ⟨(vertex_injective ha c n).ne (SimplePolygonLocal.next_ne_self h i).symm,
    corner c ha h i,corner c ha h _,side c ha h i,?_⟩
  intro p hp hc
  obtain ⟨j,rfl⟩ := listed c ha h hc
  exact (vertex_on_wall ha h (edge_wall ha h i hp).2).imp
    (congrArg (vertex c a n)) (congrArg (vertex c a n))

theorem reverse {H : Set Plane} {p q : Plane} (e : trueEdge H p q) : trueEdge H q p := by
  refine ⟨e.1.symm,e.2.2.1,e.2.1,?_,?_⟩
  · rw [segment_symm]
    exact e.2.2.2.1
  rw [segment_symm]
  exact fun x hx h => (e.2.2.2.2 x hx h).symm

theorem adjacent (ha : a ≠ 0) (h : 3 ≤ n) (p q : Plane) :
    trueEdge (polygon c a n) p q ↔
      ∃ i : Fin n, (p = vertex c a n i ∧ q = vertex c a n (ProblemStatement.next i)) ∨
        (q = vertex c a n i ∧ p = vertex c a n (ProblemStatement.next i)) := by
  constructor
  · intro e
    obtain ⟨j,rfl⟩ := listed c ha h e.2.1
    obtain ⟨k,rfl⟩ := listed c ha h e.2.2.1
    obtain ⟨_,i,on⟩ := (frontier_iff ha h _).mp (e.2.2.2.1
      ⟨(1:ℝ)/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩)
    obtain ⟨v,w⟩ := both_on_wall ha h i (vertex_mem c a j) (vertex_mem c a k)
      (by norm_num : 0 < (1:ℝ)/2) (by norm_num : 0 < (1:ℝ)/2) (by norm_num) on
    refine ⟨i,?_⟩
    rcases vertex_on_wall ha h v with rfl|rfl <;>
      rcases vertex_on_wall ha h w with rfl|rfl
    · exact (e.1 rfl).elim
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩
    exact (e.1 rfl).elim
  rintro ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact side_true c ha h i
  exact reverse (side_true c ha h i)

theorem neighbors (ha : a ≠ 0) (h : 3 ≤ n) (i : Fin n) {p : Plane}
    (e : trueEdge (polygon c a n) (vertex c a n (ProblemStatement.next i)) p) :
    p = vertex c a n i ∨
    p = vertex c a n (ProblemStatement.next (ProblemStatement.next i)) := by
  obtain ⟨j,⟨e,eq⟩|⟨eq,e⟩⟩ := (adjacent c ha h _ _).mp e
  · have : ProblemStatement.next i = j := vertex_injective ha c n e
    exact .inr (by rw [eq,this])
  have eq' : i = j := (finRotate n).injective (by
    rw [SimplePolygonLocal.rotate_eq_next,SimplePolygonLocal.rotate_eq_next]
    exact vertex_injective ha c n e)
  exact .inl (by rw [eq,eq'])

theorem regular (ha : a ≠ 0) (h : 3 ≤ n) :
    Regular (polygon c a n) n (sideLength a n) where
  size := h
  count := count c ha h
  atCorner p q r e f ne := by
    obtain ⟨j,rfl⟩ := listed c ha h e.2.1
    obtain ⟨i,eq⟩ := (finRotate n).surjective j
    rw [SimplePolygonLocal.rotate_eq_next] at eq
    subst j
    rcases neighbors c ha h i e with rfl|rfl <;>
      rcases neighbors c ha h i (reverse f) with rfl|rfl
    · exact (ne rfl).elim
    · rw [back]
      change |turn _ (chord c a (ProblemStatement.next i)) - π| = _
      rw [turn_prev c ha h,add_sub_cancel_left,
        abs_of_pos (step_range h).1]
    · rw [back]
      change |turn (chord c a (ProblemStatement.next i)) _ - π| = _
      rw [turn_next c ha h,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos (step_range h).1]
    exact (ne rfl).elim
  pos := side_pos ha h
  length p q e := by
    rw [← vector_size]
    obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := (adjacent c ha h p q).mp e
    · exact chord_norm_eq c a i
    rw [back,norm_neg,chord_norm_eq]

theorem dissection_bound {m k : ℕ} {b : ℂ} (d : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hm : 3 ≤ m) (hn : 3 ≤ n) (ne : m ≠ n)
    (dis : CommonDissection SimplePolygon (polygon c a m) (polygon d b n) k) :
    m+n+6 ≤ 4*k + W m n :=
  regular_polygon_bound (simple c ha hm) (simple d hb hn) (convex ..) (convex ..)
    (regular c ha hm) (regular d hb hn) ne dis

end
end PolygonDissection.Research.RowGraph.RegularHull
end

section
-- Source: PolygonDissection/Research/RowGraph/Circumcircle.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.RegularHull
-- import hoisted: import PolygonDissection.Research.Filling.Domains
-- import hoisted: import PolygonDissection.Research.RowGraph.FaceCurvature

/-! # Recovering the circumcircle from intrinsic dissection data

Start at any oriented side. Reading the exterior boundary backwards
gives a progression with multiplier the positive root. The hull of
this progression is determined by its frontier in the simple host.
-/
namespace PolygonDissection.Research.RowGraph.RegularHull
open ProblemStatement Aligned Conjugates
open scoped Classical BigOperators ComplexConjugate Real
noncomputable section

variable {n : ℕ} {c a : ℂ}

open EndpointGeometry LeafRigidCorners LeafTrueEdges DirectedAngle

variable {X : Type*} {L : ℝ}

theorem unit_distance {u : ℂ} (hu : ‖u‖ = 1) :
    ‖u-1‖^2 = 2*(1-u.re) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,hu]
  simp
  ring

theorem disk_diameter {p q} (hp : p ∈ polygon c a n)
    (hq : q ∈ polygon c a n) : sqDist p q ≤ (2*‖a‖)^2 := by
  have bound : ‖vector p q‖ ≤ 2*‖a‖ := by
    rw [vector_diff,← sub_sub_sub_cancel_right (coord q) (coord p) c,two_mul]
    exact (norm_sub_le ..).trans (add_le_add (radial_distance hq) (radial_distance hp))
  have h := pow_le_pow_left₀ (norm_nonneg _) bound 2
  rw [vector_size,Real.sq_sqrt (by unfold sqDist; positivity)] at h
  exact h

theorem forward_step (h : 3 ≤ n) : step n - 1 ≠ 0 := by
  intro e
  have i := step_pos h
  rw [sub_eq_zero.mp e,Complex.one_im] at i
  exact (lt_irrefl _ i)

theorem reverse_step (σ : Equiv.Perm X) (z : X → ℂ)
    (len : ∀ i, ‖z (σ i) - z i‖ = L)
    (turn : ∀ i, dir (z (σ (σ i)) - z (σ i)) = conj (step n) * dir (z (σ i) - z i))
    (i : X) :
    z (σ.symm (σ.symm i)) - z (σ.symm i) = step n * (z (σ.symm i) - z i) := by
  have atStep (j : X) : step n * (z (σ (σ j)) - z (σ j)) = z (σ j) - z j := by
    have eq (x) : z (σ x) - z x = (L:ℂ) * dir (z (σ x) - z x) := by
      rw [← len x]
      exact (norm_dir_mul _).symm
    rw [eq (σ j),turn j]
    conv_rhs => rw [eq j]
    calc
      _ = (conj (step n) * step n) * (L:ℂ) * dir (z (σ j) - z j) := by ring
      _ = _ := by rw [unit_cancel (u := step n) (rot_norm _),one_mul]
  have h := atStep (σ.symm (σ.symm i))
  simp only [Equiv.apply_symm_apply] at h
  rw [← neg_sub (z (σ.symm i)),← h,← mul_neg,neg_sub]

theorem progression (h : 3 ≤ n) (σ : Equiv.Perm X) (z : X → ℂ)
    (len : ∀ i, ‖z (σ i) - z i‖ = L)
    (turn : ∀ i, dir (z (σ (σ i)) - z (σ i)) = conj (step n) * dir (z (σ i) - z i))
    (x : X) (pos : 0 < L) :
    ∃ c a : ℂ, a ≠ 0 ∧ sideLength a n = L ∧
      ∀ i : ℕ, z ((σ.symm ^ i) x) = c + a * step n ^ i := by
  let u := z (σ.symm x) - z x
  let b := u / (step n - 1)
  have mul : b * (step n - 1) = u := div_mul_cancel₀ _ (forward_step h)
  have size : sideLength b n = L := by
    rw [sideLength,← norm_mul,mul]
    dsimp [u]
    rw [← norm_neg,neg_sub,← len (σ.symm x),Equiv.apply_symm_apply]
  have ne : b ≠ 0 := by
    intro eq
    rw [sideLength,eq,norm_zero,zero_mul] at size
    exact pos.ne size
  have diff (i : ℕ) :
      z (σ.symm ((σ.symm ^ i) x)) - z ((σ.symm ^ i) x) = step n ^ i * u := by
    induction i with
    | zero => simp [u]
    | succ i ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,reverse_step σ z len turn,ih,pow_succ',mul_assoc]
  refine ⟨z x-b,b,ne,size,?_⟩
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,eq_add_of_sub_eq (diff i),ih,← mul,pow_succ]
    ring

/-- A clockwise walk suffices. We need neither convexity nor
the assertion that the walk already exhausts the boundary. -/
theorem canonical_of_sides {H : Set Plane} (s : SimplePolygon H) (h : 3 ≤ n)
    (a : Equilateral H L) (σ : Equiv.Perm X) (z : X → Plane)
    (side : ∀ i, trueEdge H (z i) (z (σ i)))
    (turn : ∀ i, dir (vector (z (σ i)) (z (σ (σ i)))) =
      conj (step n) * dir (vector (z i) (z (σ i)))) (x : X) :
    ∃ c b : ℂ, b ≠ 0 ∧ sideLength b n = L ∧ H = polygon c b n := by
  have length (i : X) : ‖coord (z (σ i)) - coord (z i)‖ = L :=
    (vector_size ..).trans (a.length _ _ (side i))
  obtain ⟨c,b,hb,len,prog⟩ := progression h σ (fun i => coord (z i)) length turn x a.pos
  refine ⟨c,b,hb,len,?_⟩
  have vert (i : Fin n) : vertex c b n i = z ((σ.symm ^ i.val) x) := by
    rw [← pt_coord (z _),prog]
    rfl
  have adj (i : Fin n) : vertex c b n (ProblemStatement.next i) =
      z (σ.symm ((σ.symm ^ i.val) x)) := by
    rw [← pt_coord (z _),← Equiv.Perm.mul_apply,← pow_succ',prog,pow_succ,
      vertex,radial_next,radial,mul_assoc]
  apply Filling.determined s (compact ..) ⟨_,center_inside c hb h⟩
  rw [frontier_eq c hb h]
  apply Set.iUnion_subset
  intro i
  rw [ProblemStatement.edge,vert,adj,segment_symm]
  simpa only [Equiv.apply_symm_apply] using
    (side (σ.symm ((σ.symm ^ i.val) x))).2.2.2.1

end
end PolygonDissection.Research.RowGraph.RegularHull

namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

open LeafRealPieces LeafTrueRuns LeafDirectionalBoundary LeafProjectedArea LeafActualCongruence
open Aligned RegularHull
open scoped ComplexConjugate Real

namespace Tiling
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
variable (B : Tiling H P) (w : Raw (withExterior H P))
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "X" => FaceStops w none
local notation "σ" => faceStep w none

include B w

theorem canonical {m : ℕ} {L : ℝ} (h : Regular H m L) :
    ∃ c a : ℂ, a ≠ 0 ∧ sideLength a m = L ∧ H = polygon c a m := by
  have pos : 0 < Fintype.card X := (B.face_count w h.toEquiangular).symm ▸
    (show 0 < m by have := h.size; omega)
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp pos
  exact canonical_of_sides B.host h.size h.toEquilateral σ (fun i => w.edges.p i.val)
    (fun i => B.true_side w i.property) (B.clockwise w h.toEquiangular) x

end Tiling

section
variable {H : Set Plane} {m : ℕ} {L : ℝ}

/-- Equal lengths turn the two weak inequalities into a recognition criterion. -/
theorem RegularHull.of_turnBound_le (s : SimplePolygon H) (size : 3 ≤ m)
    (count : Nat.card {p // trueCorner H p} ≤ m) (bound : TurnBound H m)
    (a : Equilateral H L) :
    ∃ c b : ℂ, b ≠ 0 ∧ sideLength b m = L ∧ H = polygon c b m := by
  obtain ⟨w,_,n,side,t⟩ := bound.exterior s (by omega) count
  obtain ⟨x⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card (FaceStops w none) by omega)).1
  exact canonical_of_sides s size a (faceStep w none) (fun j => w.edges.p j.val)
    side (fun j => clockwise_turn w j.val (t (faceStep w none j))) x

end

/-- An intrinsic regular host is exactly a convex hull of equally
spaced points, including the specified side length. -/
theorem RegularHull.characterization {H : Set Plane} {m : ℕ} {L : ℝ} (hm : 3 ≤ m) :
    SimplePolygon H ∧ Convex ℝ H ∧ RowGraph.Regular H m L ↔
      ∃ c a : ℂ, a ≠ 0 ∧ sideLength a m = L ∧ H = polygon c a m := by
  constructor
  · rintro ⟨s,_,r⟩
    exact RegularHull.of_turnBound_le s hm r.count.le r.turnBound r.toEquilateral
  rintro ⟨c,a,ha,rfl,rfl⟩
  exact ⟨simple c ha hm,convex c a m,regular c ha hm⟩

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/ClosedCorners.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.SideChain
-- import hoisted: import PolygonDissection.Research.RowGraph.RegularHull
-- import hoisted: import PolygonDissection.Research.RowGraph.FaceWalk

/-! # When a cycle exhausts the corners of a simple piece

An undirected subgraph of the true edges with two different
neighbours at each of its vertices is already the full boundary.
The argument uses the actual face permutation.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

namespace Tiling
open LeafTrueRuns
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
    (w : Raw (withExterior H P)) {i : K}
local notation "D" => w.data
local notation "X" => Corner w.data
local notation "τ" => truePerm w.data

theorem same_start {d e : X} (a : w.edges.owner d = w.edges.owner e)
    (b : w.edges.p d = w.edges.p e) : d = e :=
  Subtype.ext (LeafRawBridge.raw_owner_start_injective D _ _ a b)

theorem adjacent_edge {d : X} {z : Plane} (o : w.edges.owner d = some i)
    (e : trueEdge (P i) (w.edges.p d) z) :
    z = w.edges.q d ∨ z = w.edges.p ((τ).symm d) := by
  obtain ⟨j,own,h|h⟩ := w.edges.covers (some i) _ _ e
  · have := same_start w (own.trans o.symm) h.1
    exact Or.inl (this ▸ h.2.symm)
  have ej : τ j = d := same_start w ((nextTrue_owner _ _).trans (own.trans o.symm)) h.2
  rw [← ej,Equiv.symm_apply_apply]
  exact Or.inr h.1.symm

theorem two_neighbors {d : X} {u v : Plane} (o : w.edges.owner d = some i)
    (a : trueEdge (P i) (w.edges.p d) u) (b : trueEdge (P i) (w.edges.p d) v) (ne : u ≠ v) :
    w.edges.q d = u ∨ w.edges.q d = v := by
  rcases adjacent_edge w o a with f|f
  · exact Or.inl f.symm
  rcases adjacent_edge w o b with g|g
  · exact Or.inr g.symm
  exact (ne (f.trans g.symm)).elim

include w in
theorem closed_corners {R : Plane → Prop} (seed : ∃ x, R x)
    (two : ∀ x, R x → ∃ y z, y ≠ z ∧ R y ∧ R z ∧ trueEdge (P i) x y ∧ trueEdge (P i) x z)
    {p : Plane} (c : trueCorner (P i) p) : R p := by
  obtain ⟨x,hx⟩ := seed
  obtain ⟨_,_,_,_,_,e,_⟩ := two x hx
  obtain ⟨s,hs⟩ := (face_corners w (some i)).surjective ⟨x,e.2.1⟩
  obtain ⟨t,ht⟩ := (face_corners w (some i)).surjective ⟨p,c⟩
  have h : w.edges.p s.val = x := congrArg Subtype.val hs
  rw [← show w.edges.p t.val = p from congrArg Subtype.val ht]
  have start : R (w.edges.p s.val) := h.symm ▸ hx
  apply face_induction w (some i) (p := fun d => R (w.edges.p d.val)) _ (s := s) start t
  intro d hd
  obtain ⟨y,z,n,h₁,h₂,a,b⟩ := two _ hd
  change R (w.edges.q d.val)
  rcases two_neighbors w (d := d.val) d.property a b n with u|u
  · exact u ▸ h₁
  exact u ▸ h₂

include w in
theorem quadrilateral {a b c d x : Plane}
    (ab : trueEdge (P i) a b) (bc : trueEdge (P i) b c)
    (cd : trueEdge (P i) c d) (da : trueEdge (P i) d a)
    (ac : a ≠ c) (bd : b ≠ d) (v : trueCorner (P i) x) :
    x = a ∨ x = b ∨ x = c ∨ x = d := by
  apply closed_corners w (R := fun x => x = a ∨ x = b ∨ x = c ∨ x = d) ⟨a,.inl rfl⟩ _ v
  rintro _ (rfl|rfl|rfl|rfl)
  · exact ⟨b,d,bd,by simp,by simp,ab,RegularHull.reverse da⟩
  · exact ⟨a,c,ac,by simp,by simp,RegularHull.reverse ab,bc⟩
  · exact ⟨b,d,bd,by simp,by simp,RegularHull.reverse bc,cd⟩
  · exact ⟨a,c,ac,by simp,by simp,da,RegularHull.reverse cd⟩

end Tiling

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/Equality.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.JointShare
-- import hoisted: import PolygonDissection.Research.RowGraph.FromDissection

/-! # Physical equality conditions for common dissections

If the sum of the two individual weights is strictly greater than
the common divisor, equality forces both graphs to separate and
the exterior can change owner at only a bounded number of points.
-/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

variable {L M : ℝ} {m n : ℕ} (a : Regular H m L) (b : Regular G n M)
variable (ne : m ≠ n)
variable (win : m.gcd n < W m n) (eq : m + n + 6 = 4 * Fintype.card K + W m n)

include a b ne win eq

theorem equality :
    D.separate ∧ (D.wiring a.pos).Separated ∧ (∃! C, D.gap m n C = 2) ∧
      2 * (D.joints false).card + A m ≤ m ∧ 2 * (D.joints true).card + A n ≤ n := by
  have h := a.toEquiangular
  have g := b.toEquiangular
  have o := D.wiring_ordered a.toEquilateral b.toEquilateral
  have irr := D.scale_irrational a b ne
  have vis := D.visible_of_regular a b ne
  have v := D.separate_vertices a.pos h g o irr win eq vis
  have r := D.separate_rows a.pos h g o irr win eq vis
  exact ⟨v,r,D.single_gap h g win eq v,D.joint_bound a.pos h g win eq v r false,
    D.joint_bound a.pos h g win eq v r true⟩

include D in
theorem exterior_contacts :
    {z | Joint H P z}.Finite ∧ {z | Joint G Q z}.Finite ∧
      2 * {z | Joint H P z}.ncard + A m ≤ m ∧ 2 * {z | Joint G Q z}.ncard + A n ≤ n := by
  obtain ⟨_,_,_,l,r⟩ := D.equality a b ne win eq
  have left : {z | Joint H P z}.ncard = (D.joints false).card := D.contact_count false
  have right : {z | Joint G Q z}.ncard = (D.joints true).card := D.contact_count true
  rw [left,right]
  exact ⟨D.contact_finite false,D.contact_finite true,l,r⟩

end
end PolygonDissection.Research.RowGraph.Diagram

namespace PolygonDissection.Research.RowGraph
open ProblemStatement

/-- The number counts distinct points shared by two or more of the
given closed pieces on the original frontier, including split corners. -/
theorem regular_tiling_contacts {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} {m n : ℕ} {L M : ℝ} (B : Tiling H P) (C : Tiling G Q)
    (hf : ∀ i, (f i).toEquiv '' P i = Q i) (a : Regular H m L) (b : Regular G n M)
    (ne : m ≠ n) (win : m.gcd n < W m n) (eq : m + n + 6 = 4 * Fintype.card K + W m n) :
    {z | Joint H P z}.Finite ∧ {z | Joint G Q z}.Finite ∧
      2 * {z | Joint H P z}.ncard + A m ≤ m ∧ 2 * {z | Joint G Q z}.ncard + A n ≤ n := by
  obtain ⟨D⟩ := Diagram.of_tilings B C hf
  exact D.exterior_contacts a b ne win eq

end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/Passage.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Bearing

/-! # A common state invariant for a single match and a complete return -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)

/-- Either one matching, or the entire alternating path between
distinct ends. The first option also applies at an interior seam. -/
def Passage (d e : I × Bool) :=
  W.move d = e ∨ (W.join d = d ∧ W.join e = e ∧ e ≠ d ∧ W.cut.cls d = W.cut.cls e)

def Exposed (i : I) := ∃ a, W.join (i,a) = (i,a)

/-- A passage carrying equal endpoint bits between two exposed
intervals on a given shore. The transferred ports themselves need
not be exposed in the case of a direct match. -/
def SameOrder (k : Bool) := ∃ i j t, W.kind i = k ∧ W.kind j = k ∧ W.Exposed i ∧ W.Exposed j ∧
    W.Passage (i,t) (j,t)

theorem read_passage {Y : Type*} (v : I × Bool → Bool → Y)
    (m : ∀ d t, v d t = v (W.move d) (!t))
    (n : ∀ d t, W.join d ≠ d → v d t = v (W.join d) (!t))
    {d e} (h : W.Passage d e) (a : Bool) : v d a = v e (!a) := by
  rcases h with rfl|⟨f,g,ne,s⟩
  · exact m _ _
  let x : Leaf W.join := ⟨d,f⟩
  let y : Leaf W.join := ⟨e,g⟩
  have r := ((W.cut.leaf_class x y).mp s).resolve_left (fun q => ne (congrArg Subtype.val q))
  have k := partner_invariant W.move_inv W.join_inv W.cut.two Eq (fun _ => rfl)
    (@Eq.trans _) v m n x a
  exact k.trans (congrArg (fun z : Leaf W.join => v z.val (!a)) r.symm)

omit [Fintype I] in
theorem reversed {k} (no : ¬W.SameOrder k) {i}
    (hi : W.kind i = k) (hj : W.kind (W.swap i) = k)
    (ei : W.Exposed i) (ej : W.Exposed (W.swap i)) : W.flip i = true := by
  cases e : W.flip i
  · exact (no ⟨i,_,false,hi,hj,ei,ej,.inl (by simp [move,e])⟩).elim
  rfl

end Wiring

end
end PolygonDissection.Research.RowGraph

namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open EndpointGeometry LeafGeometricPairing LeafActualVD LeafSlotPairing
open LeafPairTransport LeafActualCongruence LeafRigidOrientation
open Aligned
open scoped ComplexConjugate

variable {L : ℝ} (p : 0 < L)
local notation "N" => D.wiring p

/-- A state ignoring the sign of the ray can be read along either
a single pair or a full path. In each case the state changes once. -/
theorem through_passage {Y : Type*} (v : Bool → Bool → ℂ → Y)
    (neg : ∀ k a z, v k a (-z) = v k a z)
    (motion : ∀ i a z, v false a z = v true (!(xor a (mirror (f i)))) (linear (f i) z))
    {i j t} (pass : (N).Passage (i,t) (j,t)) :
    v ((N).kind i) false (D.bearing i) = v ((N).kind j) true (D.bearing j) := by
  have link (d : D.Intervals × Bool) (a) (ne : (N).join d ≠ d) :
      D.readState v d a = D.readState v ((N).join d) (!a) := by
    rw [← (N).port_at d] at ne ⊢
    let s := (N).node d
    cases d.2 <;> rw [Track.join_port] at ne ⊢ <;>
      split at ne <;> first | contradiction | skip
    all_goals
      rw [if_neg ‹_›]
      simp only [Track.port,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true,
        D.read_port p,D.shore_next,D.bearing_next,Bool.false_xor,Bool.true_xor,Bool.not_not,neg]
      split <;> simp [neg]
  have e := (N).read_passage (D.readState v)
    (D.read_move p v (R := Eq) (Equivalence.mk (fun _ => rfl) Eq.symm Eq.trans) motion)
    link pass t
  rw [D.read_port p,D.read_port p] at e
  cases t <;> simpa [neg] using e

theorem passage_signs (ord : (N).SameOrder true) (b : Bool) : ∃ k, mirror (f k) = b := by
  obtain ⟨i,j,t,a,c,_,_,pass⟩ := ord
  by_contra! miss
  let v (k t : Bool) (_ : ℂ) := if k then t else !(xor t (!b))
  have m := D.through_passage p v (fun _ _ _ => rfl) (by
    intro k l z
    have e : mirror (f k) = !b := by
      have h := miss k
      cases b <;> cases w : mirror (f k) <;> simp_all
    simp [v,e]) pass
  simp [v,a,c] at m

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/SquareBudget.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.TreeReturns
-- import hoisted: import PolygonDissection.Research.RowGraph.HexBudget
-- import hoisted: import PolygonDissection.Research.RowGraph.JointShare

/-! # An integer budget for a square and a regular hexagon

On vertex components the numbers of square corners and hexagon
corners come in pairs and triples. The contribution below equals
half of the existing real-valued gap. -/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open Tiling EndpointGeometry LeafVDComponent

variable (a : Equiangular H 4) (b : Equiangular G 6) (three : Fintype.card K = 3)

def hexTriples (C : D.Cluster) := D.sCount C / 3
def allowance (C : D.Cluster) : ℤ :=
  ((D.squarePairs C + D.eCount C) / 2 : ℕ) + (D.hexTriples C : ℤ) - chi D.source C.val

include a b

theorem units46 (C : D.Cluster) :
    D.r C = 2 * D.squarePairs C ∧ D.sCount C = 3 * D.hexTriples C ∧
      2 * D.allowance C =
        D.squarePairs C + 2 * (D.hexTriples C : ℤ) + D.eCount C - 2 * chi D.source C.val := by
  have e := D.square_units a b C
  unfold allowance squarePairs hexTriples
  omega

theorem gap46 (C : D.Cluster) :
    D.gap 4 6 C = 2 * (D.allowance C : ℝ) := by
  obtain ⟨p,q,e⟩ := D.units46 a b C
  have t := congrArg (fun n : ℤ => (n : ℝ)) e
  rw [gap,share,p,q,show A 4 = 2 from rfl,show A 6 = 4 from rfl]
  push_cast at t ⊢
  linarith

theorem allowance_nonneg (C : D.Cluster) : 0 ≤ D.allowance C := by
  have d := D.units46 a b C
  have h := D.chi_le C
  have u := D.disk_corners C
  unfold disk at u
  omega

theorem pair_count : ∑ C, D.squarePairs C = 2 :=
  D.sum_square_pairs a fun C => (D.units46 a b C).1

theorem triple_count : ∑ C, D.hexTriples C = 2 := by
  have p : (∑ C, D.sCount C) = 6 := (D.sum_card D.rightSet).trans (D.right_size b)
  simp_rw [fun C => (D.units46 a b C).2.1,← mul_sum] at p
  omega

include three

theorem allowance_total : ∑ C, D.allowance C = 2 := by
  have e := D.euler_marks
  rw [D.left_size a,D.right_size b,three] at e
  have h := sum_congr (rfl : (univ : Finset D.Cluster) = univ)
    (fun C _ => (D.units46 a b C).2.2)
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    ← Nat.cast_sum,← Nat.cast_sum,← Nat.cast_sum,D.pair_count a b,D.triple_count a b,D.sum_chi,
    show ∑ C, D.eCount C = D.marks.card from D.sum_card _] at h
  omega

theorem allowance_le (C : D.Cluster) : D.allowance C ≤ 2 :=
  (single_le_sum (fun t _ => D.allowance_nonneg a b t) (mem_univ C)).trans_eq
    (D.allowance_total a b three)

theorem exhausted {B : D.Cluster} (all : D.allowance B = 2)
    {C : D.Cluster} (n : C ≠ B) : D.allowance C = 0 := by
  have z := sum_erase_add _ D.allowance (mem_univ B)
  rw [D.allowance_total a b three,all] at z
  have t := single_le_sum (fun t _ => D.allowance_nonneg a b t)
    (mem_erase.mpr ⟨n,mem_univ C⟩)
  exact le_antisymm (by omega) (D.allowance_nonneg a b C)

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/ContactBudget.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.SquareBudget

/-! # A side with three changes forces a mixed vertex component under separation -/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open Tiling EndpointGeometry LeafVDComponent

variable (a : Equiangular H 4) (b : Equiangular G 6) (three : Fintype.card K = 3)

variable {L : ℝ} (p : 0 < L)
local notation "N" => D.wiring p
variable (sep : (D.wiring p).Separated)

include a b

theorem own_side {C : D.Cluster} {k : Bool} (zero : (C.val ∩ D.hostSet (!k)).card = 0) :
    ((C.val ∩ D.joints k).card : ℤ) ≤ D.allowance C := by
  let j := if k then 6 else 4
  have turn : ∀ x ∈ D.hostSet k, D.turn x = 2 / (j:ℝ) := by
    cases k
    · exact D.left_turn a
    exact D.right_turn b
  have h := D.joint_budget C k turn zero
  have w := D.gap46 a b C
  rw [gap,D.share_side k zero] at w
  have g : ((C.val ∩ D.joints k).card : ℝ) ≤ (D.allowance C : ℝ) := by
    cases k <;> norm_num [j,A,Nat.gcd] at w h <;> linarith
  exact_mod_cast g

include three sep

theorem overrun {C : D.Cluster} (pure : ¬D.mixed C) {k : Bool}
    (ex : D.allowance C < ((C.val ∩ D.joints k).card : ℤ)) :
    D.allowance C = 2 ∧ (C.val ∩ D.hostSet k).card = 0 ∧
      0 < (C.val ∩ D.hostSet (!k)).card ∧ C.val ∩ D.marks = C.val ∩ D.joints k := by
  have opp : 0 < (C.val ∩ D.hostSet (!k)).card :=
    Nat.pos_of_ne_zero (fun e => (not_le_of_gt ex) (D.own_side a b e))
  have nil : (C.val ∩ D.hostSet k).card = 0 := by
    unfold mixed at pure
    cases k <;> simp only [hostSet,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true] at opp ⊢ <;> unfold r sCount at pure <;> omega
  have low := D.allowance_nonneg a b C
  have high := D.allowance_le a b three C
  have nd : ¬D.disk C := by
    intro tree
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (C.val ∩ D.joints k).card by omega)
    exact Nat.ne_of_gt (D.joint_tree p sep tree (mem_inter.mp hx).1 (mem_inter.mp hx).2) nil
  have count : 0 < D.r C + D.sCount C := by
    cases k <;> simp only [hostSet,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true] at opp <;> unfold r sCount <;> omega
  have e := D.units46 a b C
  have bound := D.chi_le C
  unfold disk at nd
  have sub : C.val ∩ D.joints k ⊆ C.val ∩ D.marks := by
    intro x h
    obtain ⟨m,hx⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨m,(D.joint_type hx).resolve_left
      (fun v => Nat.ne_of_gt (card_pos.mpr ⟨x,mem_inter.mpr ⟨m,v⟩⟩) nil)⟩
  have le := card_le_card sub
  unfold eCount at e
  exact ⟨by omega,nil,opp,(eq_of_subset_of_card_le sub (by omega)).symm⟩

theorem spent_no_joint {C : D.Cluster} (pure : ¬D.mixed C) (zero : D.allowance C = 0)
    (k : Bool) : (C.val ∩ D.joints k).card = 0 := by
  by_contra! n
  have g := D.overrun a b three p sep pure (k := k) (by omega)
  omega

theorem no_pure_excess (pure : D.separate) (k : Bool)
    (low : 2 ≤ (D.joints (!k)).card)
    (openOnly : (D.joints (!k)).card = 2 → D.joints (!k) ⊆ D.marks) :
    (D.joints k).card ≤ 2 := by
  by_contra! n
  obtain ⟨C,v⟩ : ∃ C : D.Cluster, D.allowance C < ((C.val ∩ D.joints k).card : ℤ) := by
    by_contra! h
    have g := sum_le_sum (s := univ) (fun C _ => h C)
    rw [← Nat.cast_sum,D.sum_card,D.allowance_total a b three] at g
    omega
  obtain ⟨spent,nil,_,exactly⟩ := D.overrun a b three p sep (pure C) v
  have all : D.joints (!k) ⊆ C.val := by
    intro x hx
    by_contra off
    have ne : D.cluster x ≠ C := mt (D.cluster_iff x C).mp off
    have z := D.spent_no_joint a b three p sep (pure _) (D.exhausted a b three spent ne) (!k)
    exact Nat.ne_of_gt (card_pos.mpr ⟨x,mem_inter.mpr ⟨(D.cluster_iff _ _).mp rfl,hx⟩⟩) z
  have u := D.own_side a b (C := C) (k := !k) (by rwa [Bool.not_not])
  rw [inter_eq_right.mpr all] at u
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (D.joints (!k)).card by omega)
  have m := mem_inter.mpr ⟨all hx,openOnly (by omega) hx⟩
  rw [exactly] at m
  have h := ((D.mem_joints _ _).mp hx).1.symm.trans
    ((D.mem_joints _ _).mp (mem_inter.mp m).2).1
  exact Bool.not_ne_self k h

theorem mixed_spent {C : D.Cluster} (mix : D.mixed C) :
    D.allowance C = 2 ∧ D.hexTriples C = 1 ∧ D.eCount C ≤ 1 ∧
      (D.eCount C = 1 → D.squarePairs C = 1) := by
  have h := D.chi_le C
  have n := D.no_mixed_tree p sep mix
  unfold mixed at mix
  unfold disk at n
  have u := D.units46 a b C
  have t := D.allowance_le a b three C
  omega

omit three sep in
theorem unspent {C : D.Cluster} (zero : D.allowance C = 0) :
    ¬ D.mixed C ∧ (D.hit C → D.disk C) ∧
    (0 < D.sCount C → D.eCount C = 0 ∧ D.sCount C = 3) ∧ D.eCount C ≤ 1 := by
  have h := D.chi_le C
  have u := D.units46 a b C
  have g := D.disk_corners C
  unfold disk at g
  unfold hit disk mixed
  omega

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/CornerUnits.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.SquareBudget

/-! # A sharp count of square pairs by tree shortage and odd square returns -/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open Tiling EndpointGeometry LeafVDComponent

variable (a : Equiangular H 4) (b : Equiangular G 6) (three : Fintype.card K = 3)

variable {L : ℝ} (p : 0 < L)
local notation "N" => D.wiring p
open LeafPairTransport
local notation "F" => Cut.Class (Wiring.cut (D.wiring p))

/-- The loss of one tree per pair or triple of original corners. -/
def shortage (C : D.Cluster) :=
  ((D.squarePairs C : ℤ) + D.hexTriples C - chi D.source C.val).toNat

def shortfall := ∑ C, D.shortage C

theorem shortage_le (C) : D.shortage C ≤ D.shortfall :=
  single_le_sum (f := D.shortage) (fun _ _ => Nat.zero_le _) (mem_univ _)

include a b

theorem shortage_eq (C) :
    (D.shortage C : ℤ) = D.squarePairs C + (D.hexTriples C : ℤ) - chi D.source C.val := by
  have h := D.chi_le C
  have q := D.units46 a b C
  have t := D.disk_corners C
  unfold disk at t
  unfold shortage
  omega

include three

theorem shortfall_eq : 2 * D.shortfall + D.marks.card = 6 := by
  have h : (D.shortfall : ℤ) = 4 - euler D.V D.E := by
    rw [shortfall,Nat.cast_sum]
    simp only [D.shortage_eq a b,sum_sub_distrib,sum_add_distrib,← Nat.cast_sum,
      D.pair_count a b,D.triple_count a b,D.sum_chi]
    norm_num
  have e := D.euler_marks
  rw [D.left_size a,D.right_size b,three] at e
  omega

theorem pairs_bound (C) : D.squarePairs C ≤ D.shortage C + D.squareEnds p C := by
  have q := D.shortage_eq a b C
  have l := D.chi_le C
  by_cases hi : 0 < D.hexTriples C
  · omega
  by_cases tr : D.disk C
  · have u := D.units46 a b C
    have z : D.sCount C = 0 := by omega
    have := D.square_tree p tr a z three.le
    omega
  unfold disk at tr
  omega

theorem pairs_total : 2 ≤ D.shortfall + (N).oddEnds false := by
  have e := sum_le_sum (s := univ) (fun C _ => D.pairs_bound a b three p C)
  rwa [sum_add_distrib,D.pair_count a b,D.sum_square_ends] at e

theorem pairs_exact (eq : D.shortfall + (N).oddEnds false = 2) (C) :
    D.squarePairs C = D.shortage C + D.squareEnds p C := by
  have e : ∑ C, D.squarePairs C = ∑ C, (D.shortage C + D.squareEnds p C) := by
    rw [sum_add_distrib,D.pair_count a b,D.sum_square_ends]
    exact eq.symm
  exact (sum_eq_sum_iff_of_le (fun B _ => D.pairs_bound a b three p B)).mp e C (mem_univ _)

theorem triples_exact (eq : D.shortfall + (N).oddEnds false = 2)
    (C) (t : 0 < D.sCount C) : D.disk C ∧ D.sCount C = 3 := by
  have v := D.pairs_exact a b three p eq C
  have u := D.units46 a b C
  have i := D.shortage_eq a b C
  have j := D.chi_le C
  unfold disk
  omega

theorem single_pair (bound : D.shortfall ≤ 1) (C) : D.squarePairs C ≤ 1 := by
  have k := D.shortage_le C
  have i := D.shortage_eq a b C
  have j := D.chi_le C
  have z := D.units46 a b C
  have g := D.square_path (B := C) (a := a) (cap := three.le)
  unfold disk at g
  omega

theorem pure_pairs (bound : D.shortfall ≤ 1) (pure : D.separate) :
    2 ≤ (N).oddEnds false + (N).oddCycles := by
  have le (C) (_ : C ∈ (univ : Finset D.Cluster)) :
      D.squarePairs C ≤ D.squareEnds p C + D.oddLoops p C := by
    have lo := D.single_pair a b three bound C
    by_cases one : D.squarePairs C = 1
    · have l := D.units46 a b C
      have r : 0 < D.r C := by omega
      have s := Nat.eq_zero_of_not_pos (fun t => pure C ⟨r,t⟩)
      exact one.trans_le (D.odd_of_pair p a C s one)
    omega
  have z := sum_le_sum le
  rwa [sum_add_distrib,D.sum_square_ends,D.sum_loops,D.pair_count a b] at z

omit three in
theorem mix_disk (bound : D.shortfall ≤ 1) (C) (mix : D.mixed C) :
    D.disk C ∧ ∀ B, D.hit B → D.disk B := by
  have u := D.units46 a b C
  have e := D.shortage_eq a b C
  have le := D.shortage_le C
  have hi := D.chi_le C
  unfold mixed at mix
  have t : D.disk C := by unfold disk;omega
  refine ⟨t,fun B hit => ?_⟩
  by_cases n : B = C
  · rwa [n]
  have total : D.shortage B + D.shortage C ≤ D.shortfall := by
    rw [← sum_pair n]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have i := D.shortage_eq a b B
  have g := D.units46 a b B
  have j := D.chi_le B
  unfold Diagram.hit at hit
  unfold disk
  omega

/-- A two-mark mixed block has crossing paths but no odd returns.
At equality the only possible non-tree containing a corner would
have to contain all four square corners. -/
theorem small_contradiction (vis : D.Visible) (two : D.marks.card = 2)
    (cross : 0 < (N).crossings) (odd : (N).tally WalkData.odd = 0) (z : (N).reserve = 0) :
    False := by
  have no := (N).odd_split
  have s := D.shortfall_eq a b three
  have eq : D.shortfall + (N).oddEnds false = 2 := by omega
  obtain ⟨C,mix⟩ := D.meets_both p cross
  have all (B) (hit : D.hit B) : D.disk B := by
    by_cases t : 0 < D.sCount B
    · exact (D.triples_exact a b three p eq B t).1
    have h : B ≠ C := fun e => t (e.symm ▸ mix.2)
    have total : D.squarePairs B + D.squarePairs C ≤ 2 := by
      rw [← D.pair_count a b,← sum_pair h]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    have g := D.units46 a b C
    have j := D.units46 a b B
    unfold mixed at mix
    unfold Diagram.hit at hit
    have r := D.odd_of_pair p a B (by omega) (by omega)
    have y : D.squareEnds p B ≤ (N).oddEnds false :=
      (single_le_sum (f := D.squareEnds p) (fun _ _ => Nat.zero_le _) (mem_univ B)).trans_eq
        (D.sum_square_ends p)
    have o : D.oddLoops p B ≤ (N).oddCycles :=
      (single_le_sum (f := D.oddLoops p) (fun _ _ => Nat.zero_le _) (mem_univ B)).trans_eq
        (D.sum_loops p)
    omega
  have := D.tree_circuits p vis all
  omega

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/DirectionBlocks.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.RimBlocks
-- import hoisted: import PolygonDissection.Research.RowGraph.Passage
-- import hoisted: import PolygonDissection.Research.RowGraph.CircuitProduct
-- import hoisted: import PolygonDissection.Research.RowGraph.ThreeElements

/-! # Rational directions from three actual motions and two orientation witnesses -/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open EndpointGeometry LeafGeometricPairing LeafActualVD LeafSlotPairing
open LeafPairTransport LeafActualCongruence LeafRigidOrientation
open Aligned
open scoped ComplexConjugate

variable {L : ℝ} (p : 0 < L)
local notation "N" => D.wiring p

open Phase
variable {u b c : ℂ}

/-- Two reference motions of opposite sign leave at most one new
rotation. Its coefficient is taken relative to the reference of
the same sign. -/
theorem three_axes (three : Fintype.card K = 3) (signs : ∀ e, ∃ k, mirror (f k) = e) :
    ∃ b c u : ℂ, ‖b‖ = 1 ∧ ‖c‖ = 1 ∧ ‖u‖ = 1 ∧
      ∀ k, Same u (axis (f k)) (if mirror (f k) then c else b) := by
  obtain ⟨i,plus⟩ := signs false
  obtain ⟨j,minus⟩ := signs true
  have ne : i ≠ j := by rintro rfl;rw [plus] at minus;contradiction
  obtain ⟨k,_,_,all⟩ := third_of_three three ne
  let t := if mirror (f k) then axis (f j) else axis (f i)
  have n : ‖t‖ = 1 := by unfold t;split <;> rw [axis_norm]
  refine ⟨_,_,axis (f k) / t,axis_norm (f i),axis_norm (f j),by rw [norm_div,axis_norm,n,div_one],?_⟩
  intro l
  rcases all l with rfl|rfl|rfl
  · exact ⟨0,by simp [plus]⟩
  · exact ⟨0,by simp [minus]⟩
  exact ⟨1,by rw [zpow_one]; exact (div_mul_cancel₀ _ (norm_ne_zero_iff.mp (by rw [n];simp))).symm⟩

variable (nb : ‖b‖ = 1) (nc : ‖c‖ = 1) (nu : ‖u‖ = 1)
    (axes : ∀ k, Same u (axis (f k)) (if mirror (f k) then c else b))

include nb nc nu axes
theorem move_phase (d a) :
    Same u (D.readState (Phase.read b c) d a)
      (D.readState (Phase.read b c) ((N).move d) (!a)) :=
  D.read_move p _ (Phase.equiv nu) (fun i => respects nb nc nu _ (axes i)) d a

theorem phase_rotation (odd : 0 < (N).oddCycles) : IsOfFinOrder u := by
  have nz (d a) : D.readState (Phase.read b c) d a ≠ 0 := by
    apply norm_ne_zero_iff.mp
    simp only [readState,read_norm nb nc,D.away_norm]
    exact one_ne_zero
  exact cyclic ((N).half_turn _ nz (norm_ne_zero_iff.mp (by rw [nu];exact one_ne_zero))
    (D.move_phase p nb nc nu axes) (D.phase_link p b c) odd)

variable (ru : IsOfFinOrder u) (rh : IsOfFinOrder (b*c))
local notation "φ" => Phase.read b c

omit nb nu axes in
include rh in
theorem phase_iff (d : D.Intervals × Bool) (a : Bool) :
    IsOfFinOrder (D.readState φ d a) ↔ IsOfFinOrder (φ ((N).kind d.1) false (D.bearing d.1)) := by
  obtain ⟨i,t⟩ := d
  rw [D.read_port p,state_iff nc rh]
  cases t <;> simp [read_neg,root_minus]

include ru rh
theorem phase_block (i j) (e : (N).block i = (N).block j) :
    IsOfFinOrder (φ ((N).kind i) false (D.bearing i)) ↔ IsOfFinOrder (φ ((N).kind j) false (D.bearing j)) := by
  have r := ((N).block_eq i j).mp e
  clear e
  induction r with
  | rel x y h =>
    rcases h with rfl|rfl
    · rw [D.shore_next,D.bearing_next]
      split
      · rfl
      rw [read_neg,root_minus]
    have a := root_same ru (D.move_phase p nb nc nu axes (x,false) false)
    rw [D.phase_iff p nc rh,D.phase_iff p nc rh] at a
    exact a
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ a b => exact a.trans b

variable (A : RationalSides H) (B : RationalSides G)
include A B

/-- A single communicating row fixes both absolute phases. -/
theorem mixed_axes {l} (mix : ((N).part l).Both) : IsOfFinOrder b ∧ IsOfFinOrder c := by
  obtain ⟨i,li,ei,hi⟩ := ((N).meets_iff _ _).mp mix.1
  obtain ⟨j,lj,ej,hj⟩ := ((N).meets_iff _ _).mp mix.2
  have t := D.phase_block p nb nc nu axes ru rh _ _ (li.trans lj.symm)
  rw [hi,hj,right_root rh] at t
  exact left_root rh (D.bearing_fixed p A B ei) false (t.mpr (D.bearing_fixed p A B ej))

theorem rooted_blocks (mix : ∃ l, ((N).part l).Both)
    (out : ∀ l, ((N).part l).Meets false ∨ ((N).part l).Meets true) :
    (∀ k, IsOfFinOrder (axis (f k))) ∧ ∀ x, D.cutEdge x = x → IsOfFinOrder (D.heading x) := by
  obtain ⟨l,hl⟩ := mix
  obtain ⟨rb,rc⟩ := D.mixed_axes p nb nc nu axes ru rh A B hl
  constructor
  · intro k
    apply (root_same ru (axes k)).mpr
    split
    · exact rc
    exact rb
  intro x e
  obtain ⟨i,h⟩ := D.base.surjective ⟨x,e⟩
  rw [← show (D.base i).val = x from congrArg Subtype.val h]
  have vis : ∃ a, ((N).part ((N).block i)).Meets a :=
    (out _).elim (fun h => ⟨_,h⟩) fun h => ⟨_,h⟩
  obtain ⟨a,s⟩ := vis
  obtain ⟨d,ld,ed,_⟩ := ((N).meets_iff _ _).mp s
  have t := D.phase_block p nb nc nu axes ru rh _ _ ld
  rw [read_root rb rc,read_root rb rc] at t
  exact t.mp (D.bearing_fixed p A B ed)

omit nb nc nu axes ru rh

/-- An odd closed circuit determines the order of the relative
rotation. A return only needs to preserve the order of two
exposed intervals. It may use arbitrarily many local joins. -/
theorem rational_of_passage (three : Fintype.card K = 3)
    (out : ∀ l, ((N).part l).Meets false ∨ ((N).part l).Meets true)
    (mix : ∃ l, ((N).part l).Both) (odd : 0 < (N).oddCycles) (ord : (N).SameOrder true) :
    (∀ k, IsOfFinOrder (axis (f k))) ∧ ∀ x, D.cutEdge x = x → IsOfFinOrder (D.heading x) := by
  obtain ⟨b,c,u,nb,nc,nu,axes⟩ := three_axes three (D.passage_signs p ord)
  have r := D.phase_rotation p nb nc nu axes odd
  obtain ⟨i,j,t,hi,hj,⟨s,ei⟩,⟨v,ej⟩,pass⟩ := ord
  have eq := D.through_passage (i := i) (j := j) (t := t) (Y := Prop) p
    (fun k a z => IsOfFinOrder (Phase.read b c k a z))
    (fun k a z => propext (by simp only [read_neg,root_minus]))
    (fun l a z => propext (root_same r (respects nb nc nu (f l) (axes l) a z))) pass
  rw [hi,hj] at eq
  change IsOfFinOrder (D.bearing i) = IsOfFinOrder (b*c * conj (D.bearing j)) at eq
  have rx := D.bearing_fixed (d := (i,s)) p A B ei
  have ry := D.bearing_fixed (d := (j,v)) p A B ej
  dsimp only at rx ry
  have h : IsOfFinOrder (b*c) := (root_left (x := b*c) (root_bar.mpr ry)).mp (Eq.mp eq rx)
  exact D.rooted_blocks p nb nc nu axes r h A B mix out

/-- Two order witnesses, with no group closure or word hypothesis.
Only the sides of the two hosts are required to have rational turns.
A full coincidence can have arbitrary direction. -/
theorem rational_directions (three : Fintype.card K = 3)
    (out : ∀ l, ((N).part l).Meets false ∨ ((N).part l).Meets true)
    (mix : ∃ l, ((N).part l).Both) (odd : 0 < (N).oddCycles)
    {i j} (hi : (N).kind i = true) (hj : (N).kind j = true)
    (ei : (N).join (i,false) = (i,false)) (ej : (N).join (j,false) = (j,false))
    (match' : (N).move (i,false) = (j,false)) :
    (∀ k, IsOfFinOrder (axis (f k))) ∧ ∀ x, D.cutEdge x = x → IsOfFinOrder (D.heading x) :=
  D.rational_of_passage p A B three out mix odd
    ⟨i,j,false,hi,hj,⟨_,ei⟩,⟨_,ej⟩,.inl match'⟩

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/FewContacts.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.SingleOwner
-- import hoisted: import PolygonDissection.Research.RowGraph.Equality

/-! # Small sides at equality

If equality is attainable with the two separate weights, each
exterior has enough room for two changes. This excludes the triangle,
square and hexagon. The pentagon then allows exactly two owners.
-/
namespace PolygonDissection.Research.RowGraph
open ProblemStatement
open scoped Classical
noncomputable section

variable {m n k : ℕ}

theorem W_comm (m n) : W m n = W n m := by rw [W,W,add_comm,Nat.gcd_comm m n]

theorem W_le (hm : 3 ≤ m) (n : ℕ) : W m n ≤ m + 2 := by
  have a : A m ≤ m - 2 := Nat.gcd_le_left _ (by omega)
  have b : A n ≤ 4 := Nat.gcd_le_right _ (by decide)
  have c : m.gcd n ≤ m := Nat.gcd_le_left _ (by omega)
  unfold W
  omega

theorem each_side_le (hm : 3 ≤ m) (hn : 3 ≤ n) (h : m+n+6 ≤ 4*k + W m n) :
    m + 4 ≤ 4*k ∧ n + 4 ≤ 4*k := by
  have l := W_le hm n
  have r := W_le hn m
  rw [W_comm] at r
  omega

theorem needs_three (hm : 3 ≤ m) (hn : 3 ≤ n) (ne : m ≠ n)
    (h : m+n+6 ≤ 4*k + W m n) : 3 ≤ k := by
  obtain ⟨l,r⟩ := each_side_le hm hn h
  by_contra! small
  rcases (show (m = 3 ∧ n = 4) ∨ (m = 4 ∧ n = 3) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · norm_num [W,A,Nat.gcd] at h
    omega
  norm_num [W,A,Nat.gcd] at h
  omega

theorem room (hm : 3 ≤ m) (h : 4 + A m ≤ m) : m = 5 ∨ 7 ≤ m := by
  have := A_cases hm
  omega

namespace Diagram
variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)
variable {L M : ℝ} (a : Regular H m L) (b : Regular G n M) (ne : m ≠ n)
include D a b ne

theorem three : 3 ≤ Fintype.card K :=
  needs_three a.size b.size ne (by have := D.bound a b ne; omega)

variable (win : m.gcd n < W m n) (eq : m+n+6 = 4 * Fintype.card K + W m n)
include win eq

theorem room_at_equality : (m = 5 ∨ 7 ≤ m) ∧ (n = 5 ∨ 7 ≤ n) := by
  have two : 1 < Fintype.card K := by have := D.three a b ne; omega
  obtain ⟨_,_,r,s⟩ := D.exterior_contacts a b ne win eq
  have p := D.left.joint_lower two
  have q := D.right.joint_lower two
  exact ⟨room a.size (by omega),room b.size (by omega)⟩

theorem owners_at_equality :
    2 * (Tiling.outerOwners D.t).card + A m ≤ m ∧
    2 * (Tiling.outerOwners D.s).card + A n ≤ n := by
  have two : 1 < Fintype.card K := by have := D.three a b ne; omega
  obtain ⟨_,_,r,s⟩ := D.exterior_contacts a b ne win eq
  have p := D.left.owners_le_contacts D.t two
  have q := D.right.owners_le_contacts D.s two
  omega

end Diagram

end
end PolygonDissection.Research.RowGraph
end
