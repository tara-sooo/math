-- MODIFIED source layout / imports for Lean 4.32.2 by the RegularJordan port.
-- Based on Kaito Ariga, kanicoro0/regular-polygon-dissection, 757b4a18eea87584707afe09edc34cd3d36325cd.
-- Apache-2.0. See the vendor license and attribution.
import PortedPolygonal.Chunk000
import PortedPolygonal.Chunk001
import PortedPolygonal.Chunk002
import PortedPolygonal.Chunk003
import PortedPolygonal.Chunk006
import PortedPolygonal.Chunk007
import PortedPolygonal.Chunk008

section
-- Source: PolygonDissection/Research/RowGraph/Roll.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Rim
-- import hoisted: import PolygonDissection.Research.EndpointGeometry.TwoShores

/-! # Delete paired edges and close each rim row across its own missing side

The artificial link below belongs to the *row*, not to the
physical corner. In particular it generally joins distinct points.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section


variable {K : Type*} [Fintype K] {Q : Option K → Set Plane} (w : Raw Q) (h : RayUnique w)
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "X" => Corner w.data
local notation "σ" => follow w h
open Equiv.Perm

/-- A free true edge, keeping the original owner and direction. -/
abbrev Loose := {i : X // ¬ Exterior w (i,true) ∧ ¬ Exact w (i,true)}

local notation "F" => Loose w

def looseFlag (x : F) (b : Bool) : Free w := ⟨(x.val,b),x.property⟩

def looseFlags : F × Bool ≃ Free w where
  toFun x := looseFlag w x.1 x.2
  invFun x := (⟨x.val.1,x.property⟩,x.val.2)
  left_inv _ := rfl
  right_inv _ := rfl

def looseEdges : F ≃ {i : Piece w // Unpaired w i} where
  toFun x := ⟨realEdge w x.property.1,fun ⟨y,r⟩ =>
    x.property.2 ⟨x.property.1,y.val,real_ne w y,r⟩⟩
  invFun x := ⟨x.val.val,real_ne w x.val,fun ⟨_,_,ne,r⟩ =>
    x.property ⟨realEdge w ne,r⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def Missing (x : F) := w.edges.owner (σ x.val) = none

theorem exact_step (x : X) : Exact w (σ x,true) ↔ Exact w (x,true) :=
  exact_iff w h (x,true)

theorem free_along {x y : X} (s : (σ).SameCycle x y) (hx : ¬Exact w (x,true)) :
    ¬ Exact w (y,true) :=
  along_cycle s (P := fun z => ¬ Exact w (z,true)) hx
    (fun i _ n a => n ((exact_step w h i).mp a))

def skip (x : F) : F :=
  if e : Missing w h x then
    ⟨σ (σ x.val),fun k => follow_owner w h _ (k.trans (Eq.symm e)),
      fun z => x.property.2 ((exact_step w h _).mp ((exact_step w h _).mp z))⟩
  else ⟨σ x.val,e,fun z => x.property.2 ((exact_step w h _).mp z)⟩

theorem skip_val (x : F) :
    (skip w h x).val = if Missing w h x then σ (σ x.val) else σ x.val := by
  unfold skip; split <;> rfl

theorem skip_injective : Function.Injective (skip w h) := by
  intro x y eq
  replace eq := congrArg Subtype.val eq
  rw [skip_val,skip_val] at eq
  apply Subtype.ext
  split_ifs at eq with a b b
  · exact (σ).injective ((σ).injective eq)
  · exact (y.property.1 (by rw [Exterior]; change w.edges.owner y.val = none
                            rw [← (σ).injective eq]; exact a)).elim
  · exact (x.property.1 (by rw [Exterior]; change w.edges.owner x.val = none
                            rw [(σ).injective eq]; exact b)).elim
  exact (σ).injective eq

def roll : Equiv.Perm F :=
  Equiv.ofBijective (skip w h) (Finite.injective_iff_bijective.mp (skip_injective w h))

local notation "Δ" => roll w h

theorem roll_val (x : F) :
    (Δ x).val = if Missing w h x then σ (σ x.val) else σ x.val := skip_val w h x

theorem roll_same (x : F) : (σ).SameCycle x.val (Δ x).val := by
  rw [roll_val]; split <;> simp only [sameCycle_apply_right, SameCycle.rfl]

theorem roll_cycle (x y : F) : (Δ).SameCycle x y ↔ (σ).SameCycle x.val y.val := by
  constructor
  · intro s
    exact along_cycle s (P := fun z => (σ).SameCycle x.val z.val) .rfl
      fun i _ hi => hi.trans (roll_same w h i)
  intro s
  let P (i : X) := ∀ z : F, z.val = i → (Δ).SameCycle x z
  have E : ∀ i, (σ).SameCycle x.val i → P i ∧ (w.edges.owner i = none → P (σ i)) := by
    intro i si
    apply along_cycle si
    · exact ⟨fun z e => (Subtype.ext e : z = x).symm ▸ SameCycle.rfl,
        fun ext => (x.property.1 ext).elim⟩
    intro j sj ih
    by_cases hj : w.edges.owner j = none
    · exact ⟨ih.2 hj,fun e => (follow_owner w h j (e.trans hj.symm)).elim⟩
    let z : F := ⟨j,hj,free_along w h sj x.property.2⟩
    have zz : (Δ).SameCycle x (Δ z) := sameCycle_apply_right.mpr (ih.1 z rfl)
    constructor
    · intro t et
      have n : ¬ Missing w h z := fun e => t.property.1
        (show w.edges.owner t.val = none from et.symm ▸ (show w.edges.owner (σ j) = none from e))
      have a : Δ z = t := Subtype.ext ((roll_val w h z).trans ((if_neg n).trans et.symm))
      exact a ▸ zz
    · intro e t et
      have a : Δ z = t := Subtype.ext ((roll_val w h z).trans
        ((if_pos (show Missing w h z from e)).trans et.symm))
      exact a ▸ zz
  exact (E y.val s).1 y rfl

/-- Exterior true edges, one per intrinsic side of the host. -/
abbrev Side := {i : X // w.edges.owner i = none}

theorem no_exact_exterior {e : X} (he : w.edges.owner e = none) :
    ¬ Exact w (e,true) := fun p => p.1 he

def gap : Side w ↪ F where
  toFun e := ⟨(σ).symm e.val,
    fun a => follow_owner w h ((σ).symm e.val) ((by
      rw [Equiv.apply_symm_apply]; exact e.property : w.edges.owner (σ ((σ).symm e.val)) = none).trans
        (Eq.symm a)),
    fun t => no_exact_exterior w e.property
      ((σ).apply_symm_apply e.val ▸ (exact_step w h _).mpr t)⟩
  inj' _ _ a := Subtype.ext ((σ).symm.injective (congrArg Subtype.val a))

theorem gap_follow (e : Side w) : σ (gap w h e).val = e.val := (σ).apply_symm_apply e.val

theorem missing_gap (e : Side w) : Missing w h (gap w h e) := by
  rw [Missing,gap_follow]; exact e.property

theorem range_gap (x : F) : x ∈ range (gap w h) ↔ Missing w h x := by
  refine ⟨?_,fun e => ⟨⟨σ x.val,e⟩,Subtype.ext ((σ).symm_apply_apply x.val)⟩⟩
  rintro ⟨e,rfl⟩
  exact missing_gap w h _

theorem roll_gap (e : Side w) : (Δ (gap w h e)).val = σ e.val := by
  rw [roll_val,if_pos (missing_gap w h e),gap_follow]

theorem roll_join {x : F} (nx : ¬Missing w h x) :
    (Δ x).val = σ x.val := by rw [roll_val,if_neg nx]

theorem join_fixed (x : F) :
    localJoin w h (looseFlag w x true) = looseFlag w x true ↔ Missing w h x :=
  fixed_iff w h _

theorem join_fixed_other (x : F) :
    localJoin w h (looseFlag w (Δ x) false) = looseFlag w (Δ x) false ↔ Missing w h x := by
  rw [fixed_iff]
  change w.edges.owner ((σ).symm (Δ x).val) = none ↔ _
  by_cases a : Missing w h x
  · rw [roll_val,if_pos a,Equiv.symm_apply_apply]
    exact .rfl
  · rw [roll_join w h a,Equiv.symm_apply_apply]
    exact iff_of_false x.property.1 a

theorem join_roll {x : F} (nx : ¬Missing w h x) :
    localJoin w h (looseFlag w x true) = looseFlag w (Δ x) false := by
  apply Subtype.ext
  rw [localJoin,dif_neg (show ¬ Exterior w (fullJoin w h (looseFlag w x true).val) from nx)]
  exact Prod.ext (roll_join w h nx).symm rfl

theorem gap_reset (e : Side w) : w.edges.q (gap w h e).val = w.edges.p e.val ∧
    w.edges.p (Δ (gap w h e)).val = w.edges.q e.val := by
  rw [← follow_point w h,gap_follow,roll_gap,follow_point]; exact ⟨rfl,rfl⟩

/-- The two ends of a missing link are distinct. -/
theorem continuous_iff (x : F) :
    w.edges.q x.val = w.edges.p (Δ x).val ↔ ¬Missing w h x := by
  refine ⟨fun eq a => ?_, fun n => by rw [roll_join w h n,follow_point]⟩
  obtain ⟨e,rfl⟩ := (range_gap w h x).mpr a
  rw [(gap_reset w h e).1,(gap_reset w h e).2] at eq
  exact (w.edges.edge e.val).1 eq

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/Inner.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Roll

/-! # Internal rows on the free edges alone -/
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
local notation "F" => Loose w
local notation "Δ" => roll w h

include B

theorem side_unique {e f : Side w} (s : (Δ).SameCycle (gap w h e) (gap w h f)) :
    e = f := by
  have a := (roll_cycle w h _ _).mp s
  apply Subtype.ext
  apply B.exterior_unique w h _ e.property f.property
  rw [← gap_follow w h e,← gap_follow w h f]
  exact sameCycle_apply_left.mpr (sameCycle_apply_right.mpr a)

theorem has_gap (x : F) :
    Rim w x.val ↔ ∃ e, (Δ).SameCycle x (gap w h e) := by
  rw [B.rim_cycle w h]
  constructor
  · rintro ⟨e,he,ext⟩
    exact ⟨⟨e,ext⟩,(roll_cycle w h _ _).mpr (sameCycle_inv_apply_right.mpr he)⟩
  rintro ⟨e,he⟩
  exact ⟨e.val,sameCycle_inv_apply_right.mp ((roll_cycle w h _ _).mp he),e.property⟩

theorem internal_step {x : F} (inside : ¬Rim w x.val) :
    ¬ Missing w h x := fun n =>
  inside ((B.rim_cycle w h).mpr ⟨_,sameCycle_apply_right.mpr .rfl,n⟩)

theorem internal_lift {x : F} (inside : ¬Rim w x.val) {j : X}
    (s : (σ).SameCycle x.val j) : ∃ z : F, z.val = j :=
  ⟨⟨j,fun e => inside ((B.rim_cycle w h).mpr ⟨j,s,e⟩),
    free_along w h s x.property.2⟩,rfl⟩

/-- Two actual turns, not counting any other physical event at the
same point. -/
theorem internal_turns {x : F} (inside : ¬Rim w x.val) :
    ∃ i j : F, (Δ).SameCycle x i ∧ (Δ).SameCycle x j ∧ i ≠ j ∧
      ∀ k : F, (Δ).SameCycle x k → (Fold w h k.val ↔ k = i ∨ k = j) := by
  obtain ⟨A⟩ := charts_exist w h
  obtain ⟨u,v,su,sv,ne,_,_,both⟩ := A.order x.val
  obtain ⟨i,rfl⟩ := B.internal_lift w h inside su
  obtain ⟨j,rfl⟩ := B.internal_lift w h inside sv
  refine ⟨i,j,(roll_cycle w h _ _).mpr su,(roll_cycle w h _ _).mpr sv,
    fun e => ne (congrArg Subtype.val e),fun k sk => ?_⟩
  rw [both k.val ((roll_cycle w h _ _).mp sk),Subtype.val_inj,Subtype.val_inj]

theorem internal_mark {x : F} (inside : ¬Rim w x.val) :
    ∃ y : F, (Δ).SameCycle x y ∧ ¬ Fold w h y.val := by
  obtain ⟨i,j,si,sj,ij,both⟩ := B.internal_turns w h inside
  have ni := B.internal_step w h (mt (B.rim_same w h ((roll_cycle w h _ _).mp si)).mpr inside)
  have nj := B.internal_step w h (mt (B.rim_same w h ((roll_cycle w h _ _).mp sj)).mpr inside)
  have di := roll_join w h ni
  have dj := roll_join w h nj
  by_contra! no
  have ii : Δ i = j :=
    ((both _ (sameCycle_apply_right.mpr si)).mp (no _ (sameCycle_apply_right.mpr si))).resolve_left
      (fun a => follow_owner w h _ (congrArg w.edges.owner (di.symm.trans (congrArg Subtype.val a))))
  have jj : Δ j = i :=
    ((both _ (sameCycle_apply_right.mpr sj)).mp (no _ (sameCycle_apply_right.mpr sj))).resolve_right
      (fun a => follow_owner w h _ (congrArg w.edges.owner (dj.symm.trans (congrArg Subtype.val a))))
  exact i.property.2 ⟨i.property.1,σ i.val,ni,(exact_iff_return w h i.val).mpr
    (by rw [← di,ii,← dj,jj])⟩

theorem side_bijective : Function.Bijective (fun e : Side w =>
    (⟨w.edges.p e.val,B.corner_in w _ e.property⟩ : ↥(corners w))) := by
  constructor
  · intro e f eq
    have eq' : w.edges.p e.val = w.edges.p f.val := congrArg Subtype.val eq
    obtain ⟨_,_,un⟩ := B.cover_corner w ((B.mem_corners w).mp (B.corner_in w _ f.property))
    exact Subtype.ext (Subtype.ext ((un e.val.val ⟨e.property,eq'⟩).trans
      (un f.val.val ⟨f.property,rfl⟩).symm))
  intro p
  obtain ⟨d,hd,ext⟩ := (B.profile w).cover _ p.property
  exact ⟨⟨⟨d,((B.profile w).stop _ ext).mpr (hd.symm ▸ p.property)⟩,ext⟩,Subtype.ext hd⟩

def sideCorners (B : Tiling H P) : Side w ≃ ↥(corners w) :=
  Equiv.ofBijective _ (B.side_bijective w)

theorem side_count : Nat.card (Side w) = (corners w).card := by
  rw [Nat.card_congr (sideCorners w B),Nat.card_eq_fintype_card,Fintype.card_coe]

theorem mark_real {i : X} (mark : ¬ Fold w h i) :
    ∃ x : F, x.val = i ∧ ¬ Missing w h x := by
  have re : w.edges.owner i ≠ none := fun e =>
    mark ((B.rim_fold w h (B.exterior_rim w e)).mpr (.inl e))
  have loose : ¬Exact w (i,true) := fun ⟨_,_,_,r⟩ => mark (exact_fold w h r)
  refine ⟨⟨i,re,loose⟩,rfl,fun e => ?_⟩
  have ri := (B.rim_cycle w h (i:=i)).mpr ⟨σ i,sameCycle_apply_right.mpr .rfl,e⟩
  exact mark ((B.rim_fold w h ri).mpr (.inr e))

theorem gap_length (A : Charts w h) (e : Side w) :
    A.pos (σ (gap w h e).val) - A.pos (Δ (gap w h e)).val =
    Real.sqrt (sqDist (w.edges.p e.val) (w.edges.q e.val)) := by
  have hn := mt (B.rim_bank w h A (B.exterior_rim w e.property)).mp (not_not.mpr e.property)
  rw [gap_follow,roll_gap,← A.size,abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt hn)),neg_sub]

end Tiling

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/Through.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Inner

/-! # Bijection between through links and actual marked positions -/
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
local notation "F" => Loose w
local notation "Δ" => roll w h

variable {p : Plane}

def through (i : X) := w.data.rho (σ i).val

theorem through_at (i : X) : w.data.start (through w h i) = w.edges.q i :=
  (w.data.rho_start _).trans (follow_point w h i)

theorem through_injective : Function.Injective (through w h) :=
  fun _ _ e => (σ).injective (Subtype.ext (w.data.rho.injective e))

include B

theorem unique_flat (hp : Active w p) {a b : O}
    (ha : w.data.start a = p) (hb : w.data.start b = p)
    (fa : ¬ EndpointGeometry.IsCorner w a) (fb : ¬ EndpointGeometry.IsCorner w b) : a = b := by
  have H (d : O) (hd : w.data.start d = p) (n : ¬EndpointGeometry.IsCorner w d) :
      (⟨d,hd⟩ : Fiber D p) ∈ omitted w p :=
    Finset.mem_compl.mpr (fun m => n ((sector_mem w _).mp m).2)
  exact congrArg Subtype.val
    (Finset.card_le_one.mp (B.omitted_unique w hp) _ (H _ ha fa) _ (H _ hb fb))

theorem through_mark {x : F} (m : ¬ Fold w h x.val) : Mark w (w.edges.q x.val) := by
  apply (B.mark_iff w (active_end w (looseEdges w x).val)).mpr
  exact ⟨⟨_,through_at w h x.val⟩,m⟩

theorem mark_through (m : Mark w p) :
    ∃! x : F, ¬ Fold w h x.val ∧ w.edges.q x.val = p := by
  obtain ⟨d,flatAt⟩ := (B.mark_iff w m.1).mp m
  let a := w.data.rho.symm d.val
  have eq : w.data.rho a = d.val := w.data.rho.apply_symm_apply _
  have ha : w.data.start a = p := by rw [← w.data.rho_start a,eq,d.property]
  have t : EndpointGeometry.IsCorner w a := by
    by_contra n
    exact w.data.rho_ne a (eq.trans (B.unique_flat w m.1 d.property ha flatAt n))
  let i := (σ).symm ⟨a,t⟩
  have hi : through w h i = d.val := by
    rw [through,show σ i = ⟨a,t⟩ from (σ).apply_symm_apply _]
    exact eq
  have n : ¬ Fold w h i := fun f => flatAt (hi ▸ (show EndpointGeometry.IsCorner w (through w h i) from f))
  obtain ⟨x,hx,_⟩ := B.mark_real w h n
  have endp := (through_at w h i).symm.trans ((congrArg w.data.start hi).trans d.property)
  refine ⟨x,⟨by rw [hx]; exact n,by rw [hx]; exact endp⟩,fun y hy => Subtype.ext ?_⟩
  rw [hx]
  apply through_injective w h
  exact B.unique_flat w m.1 ((through_at w h _).trans hy.2)
    ((through_at w h _).trans endp) hy.1 n

/-- Using the *ending* port of each through link avoids counting folds
at the same physical point, or counting both endpoints of the link. -/
def markEquiv (B : Tiling H P) :
    {x : F // ¬ Fold w h x.val} ≃ {p // Mark w p} := by
  apply Equiv.ofBijective (fun x => ⟨w.edges.q x.val.val, B.through_mark w h x.property⟩)
  constructor
  · intro x y e
    have eq : w.edges.q x.val.val = w.edges.q y.val.val := congrArg Subtype.val e
    exact Subtype.ext ((B.mark_through w h (B.through_mark w h y.property)).unique
      ⟨x.property,eq⟩ ⟨y.property,rfl⟩)
  intro p
  obtain ⟨x,⟨m,hp⟩,_⟩ := B.mark_through w h p.property
  exact ⟨⟨x,m⟩,Subtype.ext hp⟩

end Tiling

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/VertexCount.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Through

/-! # Euler accounting on the same subdivision that supplies the rows -/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation
open scoped BigOperators
namespace Tiling
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
variable (B : Tiling H P) (w : Raw (withExterior H P))
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "X" => Corner w.data

variable {p : Plane}
local notation "S" => trueSectors D

open CellKernelCount LeafRealAngleFiber

def places := w.vertices.filter (Active w)

def marks := w.vertices.filter (Mark w)

theorem mem_places : p ∈ places w ↔ Active w p :=
  Finset.mem_filter.trans ⟨And.right,fun a => ⟨active_vertex w a,a⟩⟩

theorem mem_marks : p ∈ marks w ↔ Mark w p :=
  Finset.mem_filter.trans ⟨And.right,fun a => ⟨active_vertex w a.1,a⟩⟩

def Surplus : Prop :=
  (∑ p : ↥w.vertices, (degree D p.val - 2)) + 2 = 2 * Fintype.card K

theorem intrinsic_finite (w : Raw (withExterior H P)) : Finite (IntrinsicCorner P) :=
  Finite.of_injective _ (LeafRealAngleFiber.raw_injective w.data w.cornerEquivalence)

theorem corner_total : ∑ p ∈ w.vertices, (S p).card = Nat.card (IntrinsicCorner P) := by
  letI : Finite (IntrinsicCorner P) := intrinsic_finite w
  letI := Fintype.ofFinite (IntrinsicCorner P)
  letI : Fintype (RealCorner (Q := withExterior H P)) := ‹Fintype (IntrinsicCorner P)›
  have E (p : Plane) : (S p).card =
      ∑ c : IntrinsicCorner P, if c.val.2 = p then (1 : ℕ) else 0 :=
    (local_degree D w.cornerEquivalence w.corner_coordinates p).symm
  simp_rw [E]
  rw [Finset.sum_comm,Nat.card_eq_fintype_card]
  conv_rhs => rw [← Finset.card_univ,Finset.card_eq_sum_ones]
  apply Finset.sum_congr rfl
  intro c _
  have hp := active_vertex w ((active_piece w).mpr ⟨c.val.1,c.property⟩)
  rw [Finset.sum_ite_eq,if_pos hp]

include B

/-- Euler via face turns on the subdivision used for the row graph. -/
theorem with_surplus : ∃ w : Raw (withExterior H P), Surplus w :=
  Secant.dissection H P B.host B.pieces B.cover B.disjoint

theorem local_count (hv : p ∈ w.vertices) :
    (degree D p - 2) + (if Active w p then 2 else 0) =
    (S p).card + (if trueCorner H p then 1 else 0) + (if Mark w p then 1 else 0) := by
  have star : degree D p = Fintype.card (Fiber D p) := by
    rw [degree_eq_card, Nat.card_eq_fintype_card]
  have le : 2 ≤ degree D p := by
    obtain ⟨d,hd⟩ := (w.fiber_nonempty p hv).some
    exact degree_ge_two D p d hd
  have c := omit_count w p
  rw [← B.mem_corners w]
  by_cases act : Active w p
  · rw [if_pos act]
    by_cases co : p ∈ corners w
    · obtain ⟨d,ds,de⟩ := (B.profile w).cover _ co
      have g := B.omitted_eq w act (d := ⟨d,ds⟩) (Finset.mem_compl.mpr (fun e =>
        ((sector_mem w _).mp e).1 de))
      rw [if_pos co, if_neg (show ¬Mark w p from fun e => e.2.1 co)]
      rw [g, Finset.card_singleton] at c
      omega
    rw [if_neg co]
    rcases B.mass_off w act co with ⟨em,two⟩|⟨d,one,_,equal⟩
    · rw [em,Finset.card_empty] at c
      rw [if_neg (show ¬Mark w p from fun e => by linarith [e.2.2])]
      omega
    rw [one,Finset.card_singleton] at c
    rw [if_pos (show Mark w p from ⟨act,co,equal⟩)]
    omega
  have nc : p ∉ corners w := fun cp => act (B.active_corner w cp)
  rw [if_neg act,if_neg nc,if_neg (show ¬Mark w p from fun e => act e.1),
    Finset.not_nonempty_iff_eq_empty.mp act,Finset.card_empty,star,B.inactive_degree w hv act]

theorem euler (count : Surplus w) :
    2 * (places w).card + 2 * Fintype.card K =
      Nat.card (IntrinsicCorner P) + (corners w).card + (marks w).card + 2 := by
  have eq := Finset.sum_congr (s₁ := w.vertices) rfl (fun _ hp => B.local_count w hp)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,corner_total,
    Finset.sum_boole,Finset.sum_boole] at eq
  have e : (∑ p ∈ w.vertices, if Active w p then 2 else 0) = 2 * (places w).card := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,Nat.mul_comm]
    rfl
  rw [e] at eq
  unfold Surplus at count
  rw [← Finset.sum_subtype w.vertices (fun _ => Iff.rfl) (fun p => degree D p - 2)] at count
  simp only [Nat.cast_id] at eq
  change _ = Nat.card (IntrinsicCorner P) + (corners w).card + (marks w).card at eq
  omega

end Tiling

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/Diagram.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.CornerMotion
-- import hoisted: import PolygonDissection.Research.RowGraph.VertexCount
-- import hoisted: import PolygonDissection.Research.RowGraph.Angle

/-! # One pair of actual placements for both graphs

The vertices and edges here are literally those of `LeafActualVD`.
An edge has a piece owner, even when its two physical endpoints
coincide with those of another edge.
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

/-- Stores a pair of subdivisions of the given tilings, with the original
isometries. No information about rows, trees or budgets is requested. -/
structure Diagram {K : Type*} [Fintype K] (H G : Set Plane) (P Q : K → Set Plane)
    (f : K → RigidMotion) where
  left : Tiling H P
  right : Tiling G Q
  move : ∀ i, (f i).toEquiv '' P i = Q i
  t : Raw (withExterior H P)
  s : Raw (withExterior G Q)
  count₁ : Tiling.Surplus t
  count₂ : Tiling.Surplus s

theorem Tiling.mass_sum_reindex {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
    (w : Raw (withExterior H P)) {X : Type*} [Fintype X] (g : X ≃ IntrinsicCorner P)
    (p : Plane) (a : X → ℝ) (W : X → Prop) [DecidablePred W]
    (ok : ∀ i, a i = rawAngle w.data (LeafRealAngleFiber.raw w.data w.cornerEquivalence
      (g i)).val / Real.pi) (test : ∀ i, W i ↔ (g i).val.2 = p) :
    (∑ i, if W i then a i else 0) = mass w p := by
  letI : Fintype (IntrinsicCorner P) := Fintype.ofEquiv X g
  letI : Fintype (RealCorner (Q := withExterior H P)) := ‹Fintype (IntrinsicCorner P)›
  let h (d : Occurrence w.n w.s) := rawAngle w.data d / Real.pi
  have eq := sum_at_point w.data w.cornerEquivalence w.corner_coordinates p h
  refine Eq.trans ?_ (eq.trans ?_)
  · apply Fintype.sum_equiv g
    intro i
    simp only [test,ok,h]
  rw [mass,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (· / Real.pi) (angle_on_fiber w.data p i)

namespace Diagram
variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane} {f : K → RigidMotion}
variable (D : Diagram H G P Q f)

theorem of_tilings (B : Tiling H P) (C : Tiling G Q)
    (hf : ∀ i, (f i).toEquiv '' P i = Q i) : Nonempty (Diagram H G P Q f) := by
  obtain ⟨t,ht⟩ := B.with_surplus
  obtain ⟨s,hs⟩ := C.with_surplus
  exact ⟨⟨B,C,hf,t,s,ht,hs⟩⟩

abbrev T := system D.t
abbrev S := system D.s
abbrev V := LeafActualVD.V D.T D.S
abbrev E := LeafActualVD.Edge D.T D.S f
abbrev source := LeafActualVD.src D.T D.S f D.move
abbrev target := LeafActualVD.dst D.T D.S f D.move
abbrev Slots := LeafActualVD.Slot (Piece D.t) (Piece D.s)
abbrev vertex := LeafActualVD.vertex D.T D.S
abbrev edge := LeafActualVD.edge D.T D.S f
abbrev side (x : D.V) := x.val.1
abbrev point (x : D.V) := x.val.2
abbrev ht := D.left.rays D.t
abbrev hs := D.right.rays D.s

scoped instance verticesFinite : Fintype D.V := Fintype.ofFinite _
scoped instance edgesFinite : Fintype D.E := Fintype.ofFinite _

/-- The piece owning this pair of congruent corners, on either shore. -/
def owner (e : D.E) : K := e.val.1

def leftCorner := Tcorner D.T D.S f D.move D.t.piece_start
def rightCorner := Scorner D.T D.S f D.move D.t.piece_start

theorem src_value (e : D.E) : (D.source e).val = (false,(D.leftCorner e).val.2) := rfl
theorem dst_value (e : D.E) : (D.target e).val = (true,(D.rightCorner e).val.2) := rfl

theorem present (x : D.V) :
    if D.side x then Tiling.Active D.s (D.point x) else Tiling.Active D.t (D.point x) := by
  obtain ⟨_,⟨⟨a,b⟩,rfl⟩⟩ := x
  cases a with
  | inl a =>
    cases b
    · exact Tiling.active_start D.t a
    · exact Tiling.active_end D.t a
  | inr a =>
    cases b
    · exact Tiling.active_start D.s a
    · exact Tiling.active_end D.s a

theorem active₁ (x : D.V) (e : D.side x = false) : Tiling.Active D.t (D.point x) := by
  simpa only [e,Bool.false_eq_true,if_false] using D.present x

theorem active₂ (x : D.V) (e : D.side x = true) : Tiling.Active D.s (D.point x) := by
  simpa only [e,if_true] using D.present x

theorem exists₁ {p : Plane} (a : Tiling.Active D.t p) : ∃ x : D.V, x.val = (false,p) := by
  obtain ⟨i,hp⟩ := (Tiling.active_piece D.t).mp a
  obtain ⟨d,_,hd⟩ := D.t.piece_start i _ hp
  exact ⟨D.vertex (.inl d,false),Prod.ext rfl hd⟩

theorem exists₂ {p : Plane} (a : Tiling.Active D.s p) : ∃ x : D.V, x.val = (true,p) := by
  obtain ⟨i,hp⟩ := (Tiling.active_piece D.s).mp a
  obtain ⟨d,_,hd⟩ := D.s.piece_start i _ hp
  exact ⟨D.vertex (.inr d,false),Prod.ext rfl hd⟩

def leftSet := Finset.univ.filter fun x : D.V =>
  D.side x = false ∧ D.point x ∈ Tiling.corners D.t

def rightSet := Finset.univ.filter fun x : D.V =>
  D.side x = true ∧ D.point x ∈ Tiling.corners D.s

theorem mem_left (x : D.V) :
    x ∈ D.leftSet ↔ D.side x = false ∧ D.point x ∈ Tiling.corners D.t := Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))
theorem mem_right (x : D.V) :
    x ∈ D.rightSet ↔ D.side x = true ∧ D.point x ∈ Tiling.corners D.s := Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))

def angle (e : D.E) :=
  rawAngle D.t.data (LeafRealAngleFiber.raw D.t.data D.t.cornerEquivalence (D.leftCorner e)).val /
    Real.pi

theorem angle_pos (e : D.E) : 0 < D.angle e :=
  div_pos (D.left.positive D.t _ ⟨_,rfl⟩)
    Real.pi_pos

theorem genuine (e : D.E) : D.angle e ≠ 1 ∧ D.angle e ≠ 2 := by
  let i := LeafRealAngleFiber.raw D.t.data D.t.cornerEquivalence (D.leftCorner e)
  change rawAngle D.t.data i.val / Real.pi ≠ 1 ∧ rawAngle D.t.data i.val / Real.pi ≠ 2
  constructor
  · rw [Ne,div_eq_iff Real.pi_ne_zero,one_mul]
    exact (LeafAngleSupply.true_iff D.t.data D.t.vertices D.t.size D.t.distinct D.t.boundary
      D.t.intersections D.t.exactParams D.t.vertex_mem i.val).mp i.property
  rw [Ne,div_eq_iff Real.pi_ne_zero,rawAngle_turn]
  exact (DirectedAngle.turn_range _ _).2.ne

theorem angle_right (e : D.E) : D.angle e =
    rawAngle D.s.data (LeafRealAngleFiber.raw D.s.data D.s.cornerEquivalence
      (D.rightCorner e)).val / Real.pi := by
  obtain ⟨x,h⟩ := raw_coordinates _ _ D.t.corner_coordinates (D.leftCorner e)
  obtain ⟨y,k⟩ := raw_coordinates _ _ D.s.corner_coordinates (D.rightCorner e)
  apply congrArg (· / Real.pi)
  apply angle_image D.t D.s (f e.val.1)
  · exact (congrArg (fun i => (f e.val.1).toEquiv '' withExterior H P i) x).trans
      ((D.move _).trans (congrArg (withExterior G Q) y.symm))
  exact (congrArg (f e.val.1).toEquiv h).trans k.symm

theorem source_iff (x : D.V) (b : D.side x = false) (e : D.E) :
    incident D.source D.target x e ↔ (D.leftCorner e).val.2 = D.point x := by
  have ne : D.target e ≠ x := fun eq => Bool.noConfusion
    ((show true = D.side x from congrArg D.side eq).trans b)
  exact ⟨fun g => congrArg D.point (g.resolve_right ne),
    fun h => .inl (Subtype.ext (Prod.ext b.symm h))⟩

theorem target_iff (x : D.V) (b : D.side x = true) (e : D.E) :
    incident D.source D.target x e ↔ (D.rightCorner e).val.2 = D.point x := by
  have ne : D.source e ≠ x := fun eq => Bool.noConfusion
    ((show false = D.side x from congrArg D.side eq).trans b)
  exact ⟨fun g => congrArg D.point (g.resolve_left ne),
    fun h => .inr (Subtype.ext (Prod.ext b.symm h))⟩

theorem mass₁ (x : D.V) (b : D.side x = false) :
    angleSum D.source D.target D.angle x = Tiling.mass D.t (D.point x) :=
  Tiling.mass_sum_reindex D.t D.leftCorner _ _ (incident D.source D.target x)
    (fun _ => rfl) (D.source_iff x b)

theorem mass₂ (x : D.V) (b : D.side x = true) :
    angleSum D.source D.target D.angle x = Tiling.mass D.s (D.point x) :=
  Tiling.mass_sum_reindex D.s D.rightCorner _ _ (incident D.source D.target x)
    D.angle_right (D.target_iff x b)

/-- Measured exterior turn in units of π, only used on host corners. -/
def turn (x : D.V) :=
  1 - if D.side x then Tiling.mass D.s (D.point x) else Tiling.mass D.t (D.point x)

theorem total (x : D.V) : angleSum D.source D.target D.angle x = 1 - D.turn x := by
  rw [turn,sub_sub_cancel]
  split
  · exact D.mass₂ _ ‹_›
  exact D.mass₁ _ (Bool.eq_false_iff.mpr ‹_›)

theorem bipartite : BipartiteAngles D.source D.target D.angle D.side D.leftSet D.rightSet D.turn where
  srcSide _ := rfl
  dstSide _ := rfl
  left x h := ((D.mem_left x).mp h).1
  right x h := ((D.mem_right x).mp h).1
  positive := D.angle_pos
  convex x cx := by
    rw [D.mem_left,D.mem_right] at cx
    rw [turn]
    rcases cx with ⟨b,hp⟩|⟨b,hp⟩
    · rw [if_neg (by rw [b]; decide)]
      obtain ⟨a,c⟩ := D.left.corner_mass D.t hp
      exact ⟨sub_nonneg.mpr c.le,sub_lt_self _ a⟩
    rw [if_pos b]
    obtain ⟨a,c⟩ := D.right.corner_mass D.s hp
    exact ⟨sub_nonneg.mpr c.le,sub_lt_self _ a⟩
  corner x _ := D.total x
  other x nl nr := by
    cases b : D.side x
    · rw [D.mass₁ x b]
      rcases D.left.mass_off D.t (D.active₁ x b)
        (fun a => nl ((D.mem_left x).mpr ⟨b,a⟩)) with ⟨_,hh⟩|⟨_,_,_,hh⟩
      · exact .inr hh
      exact .inl hh
    rw [D.mass₂ x b]
    rcases D.right.mass_off D.s (D.active₂ x b)
      (fun a => nr ((D.mem_right x).mpr ⟨b,a⟩)) with ⟨_,hh⟩|⟨_,_,_,hh⟩
    · exact .inr hh
    exact .inl hh

abbrev marks := CornerDeletion.marks D.source D.target D.leftSet D.rightSet D.angle

theorem mem_marks (x : D.V) :
    x ∈ D.marks ↔ x ∉ D.leftSet ∧ x ∉ D.rightSet ∧ angleSum D.source D.target D.angle x = 1 :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))

theorem mark₁ (x : D.V) (b : D.side x = false) :
    x ∈ D.marks ↔ Tiling.Mark D.t (D.point x) := by
  rw [D.mem_marks,D.mem_left,D.mem_right,D.mass₁ x b]
  simp only [b,Bool.false_eq_true,true_and,false_and,not_false_eq_true,Tiling.Mark,D.active₁ x b]

theorem mark₂ (x : D.V) (b : D.side x = true) :
    x ∈ D.marks ↔ Tiling.Mark D.s (D.point x) := by
  rw [D.mem_marks,D.mem_left,D.mem_right,D.mass₂ x b]
  simp only [b,Bool.true_eq_false,true_and,false_and,not_false_eq_true,Tiling.Mark,D.active₂ x b]

end Diagram

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/Ledger.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Diagram

/-! # Vertex and mark counts on the actual owner-labelled graph -/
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


theorem ext_vertex {x y : D.V} (b : D.side x = D.side y) (p : D.point x = D.point y) : x = y :=
  Subtype.ext (Prod.ext b p)

theorem left_count : D.leftSet.card = (Tiling.corners D.t).card := by
  apply Finset.card_bij (fun x _ => D.point x)
  · exact fun x a => ((D.mem_left x).mp a).2
  · exact fun x a y b eq => D.ext_vertex
      (((D.mem_left x).mp a).1.trans ((D.mem_left y).mp b).1.symm) eq
  intro p hp
  obtain ⟨x,e⟩ := D.exists₁ (D.left.active_corner D.t hp)
  have a : D.point x = p := congrArg Prod.snd e
  exact ⟨x,(D.mem_left x).mpr ⟨congrArg Prod.fst e,a.symm ▸ hp⟩,a⟩

theorem right_count : D.rightSet.card = (Tiling.corners D.s).card := by
  apply Finset.card_bij (fun x _ => D.point x)
  · exact fun x a => ((D.mem_right x).mp a).2
  · exact fun x a y b eq => D.ext_vertex
      (((D.mem_right x).mp a).1.trans ((D.mem_right y).mp b).1.symm) eq
  intro p hp
  obtain ⟨x,e⟩ := D.exists₂ (D.right.active_corner D.s hp)
  have a : D.point x = p := congrArg Prod.snd e
  exact ⟨x,(D.mem_right x).mpr ⟨congrArg Prod.fst e,a.symm ▸ hp⟩,a⟩

theorem count (Z : Finset D.V) (R S : Finset Plane)
    (l : ∀ p ∈ R, Tiling.Active D.t p)
    (r : ∀ p ∈ S, Tiling.Active D.s p)
    (e : ∀ x, D.side x = false → (x ∈ Z ↔ D.point x ∈ R))
    (g : ∀ x, D.side x = true → (x ∈ Z ↔ D.point x ∈ S)) :
    Z.card = R.card + S.card := by
  rw [← Finset.filter_card_add_filter_neg_card_eq_card (s := Z) (fun x => D.side x = false)]
  congr 1
  · apply Finset.card_bij (fun x _ => D.point x)
    · intro x a
      obtain ⟨z,b⟩ := Finset.mem_filter.mp a
      exact (e _ b).mp z
    · intro x a y b
      exact D.ext_vertex ((Finset.mem_filter.mp a).2.trans (Finset.mem_filter.mp b).2.symm)
    intro p hp
    obtain ⟨x,hx⟩ := D.exists₁ (l p hp)
    have a : D.point x = p := congrArg Prod.snd hx
    have b : D.side x = false := congrArg Prod.fst hx
    exact ⟨x,Finset.mem_filter.mpr ⟨(e _ b).mpr (a.symm ▸ hp),b⟩,a⟩
  apply Finset.card_bij (fun x _ => D.point x)
  · intro x a
    obtain ⟨z,b⟩ := Finset.mem_filter.mp a
    exact (g _ (Bool.eq_true_of_not_eq_false b)).mp z
  · intro x a y b
    exact D.ext_vertex ((Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp a).2).trans
      (Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp b).2).symm)
  intro p hp
  obtain ⟨x,hx⟩ := D.exists₂ (r p hp)
  have a : D.point x = p := congrArg Prod.snd hx
  have b : D.side x = true := congrArg Prod.fst hx
  exact ⟨x,Finset.mem_filter.mpr ⟨(g _ b).mpr (a.symm ▸ hp),by rw [b]; decide⟩,a⟩

theorem vertex_count :
    Fintype.card D.V = (Tiling.places D.t).card + (Tiling.places D.s).card := by
  rw [← Finset.card_univ]
  exact D.count _ _ _ (fun _ => (Tiling.mem_places D.t).mp)
    (fun _ => (Tiling.mem_places D.s).mp)
    (fun x b => iff_of_true (Finset.mem_univ _) ((Tiling.mem_places D.t).mpr (D.active₁ x b)))
    (fun x b => iff_of_true (Finset.mem_univ _) ((Tiling.mem_places D.s).mpr (D.active₂ x b)))

theorem mark_count :
    D.marks.card = (Tiling.marks D.t).card + (Tiling.marks D.s).card :=
  D.count _ _ _ (fun _ m => ((Tiling.mem_marks D.t).mp m).1)
    (fun _ m => ((Tiling.mem_marks D.s).mp m).1)
    (fun x b => (D.mark₁ x b).trans (Tiling.mem_marks D.t).symm)
    (fun x b => (D.mark₂ x b).trans (Tiling.mem_marks D.s).symm)

theorem edges₁ : Nat.card (IntrinsicCorner P) = Fintype.card D.E :=
  (Nat.card_congr D.leftCorner.symm).trans Nat.card_eq_fintype_card
theorem edges₂ : Nat.card (IntrinsicCorner Q) = Fintype.card D.E :=
  (Nat.card_congr D.rightCorner.symm).trans Nat.card_eq_fintype_card

/-- No regularity, trigonometric sum or irrationality assumption. -/
theorem euler_marks :
    2 * CornerDeletion.euler D.V D.E - D.marks.card =
      (D.leftSet.card : ℤ) + D.rightSet.card + 4 - 4 * Fintype.card K := by
  have l := D.left.euler D.t D.count₁
  have r := D.right.euler D.s D.count₂
  rw [D.edges₁] at l
  rw [D.edges₂] at r
  rw [D.mark_count,CornerDeletion.euler,D.vertex_count,D.left_count,D.right_count]
  omega

end Diagram

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/Regular.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Ledger

/-! # Intrinsic polygon data, without reference to the chosen subdivision

Exterior angles are measured by two *true* sides, not by a chosen
list of vertices which might have redundant collinear entries. Both
orders of the incident rays are allowed.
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

/-- The common interior angle is π(1−2/m). -/
structure Equiangular (H : Set Plane) (m : ℕ) : Prop where
  size : 3 ≤ m
  count : Nat.card {p // trueCorner H p} = m
  atCorner : ∀ p q r, trueEdge H p q → trueEdge H r p → q ≠ r →
    |DirectedAngle.turn (vector p q) (vector p r) - Real.pi| = 2 / (m : ℝ) * Real.pi

structure Equilateral (H : Set Plane) (L : ℝ) : Prop where
  pos : 0 < L
  length : ∀ p q, trueEdge H p q → Real.sqrt (sqDist p q) = L

/-- Simple polygon and convexity are the host clauses of `Tiling`. -/
structure Regular (H : Set Plane) (m : ℕ) (L : ℝ) : Prop extends
  Equiangular H m, Equilateral H L

namespace Tiling
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
variable (B : Tiling H P) (w : Raw (withExterior H P))
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "X" => Corner w.data

variable {m : ℕ}
include B

theorem true_side {x : X} (hx : w.edges.owner x = none) :
    trueEdge H (w.edges.p x) (w.edges.q x) := by
  have e := w.edges.edge x
  rw [hx] at e
  unfold trueEdge at *
  simp only [B.ext_corner,Secant.outside_frontier B.host] at e
  exact e

theorem intrinsic_count :
    (corners w).card = Nat.card {p // trueCorner H p} := by
  have e : ↥(corners w) ≃ {p // trueCorner H p} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun _ => B.mem_corners w)
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

theorem reflex_turn (reg : Equiangular H m) (x : X) (hx : w.edges.owner x = none) :
    rawAngle D x.val = Real.pi + 2 / (m : ℝ) * Real.pi := by
  obtain ⟨i,rfl⟩ := (truePerm D).surjective x
  have hi : w.edges.owner i = none := (LeafTrueRuns.nextTrue_owner D i).symm.trans hx
  have big := B.exterior_reflex w (truePerm D i).val hx (truePerm D i).property
  have ne : w.edges.q (truePerm D i) ≠ w.edges.p i := by
    intro e
    rw [chord_angle,e,(DirectedAngle.turn_zero_iff _ _).mpr rfl] at big
    exact lt_asymm Real.pi_pos big
  have ang := reg.atCorner _ _ _ (B.true_side w hx) (B.true_side w hi) ne
  change |DirectedAngle.turn (vector (w.edges.q i) _) (vector (w.edges.q i) _) - Real.pi| = _ at ang
  rw [← chord_angle,abs_of_pos (sub_pos.mpr big)] at ang
  linarith

theorem equiangular_mass (reg : Equiangular H m) {p : Plane} (hp : p ∈ corners w) :
    1 - mass w p = 2 / (m : ℝ) := by
  obtain ⟨d,hd,ext⟩ := (B.profile w).cover _ hp
  let a : X := ⟨d,((B.profile w).stop _ ext).mpr (hd.symm ▸ hp)⟩
  have e := (B.mass_at_corner w hp ⟨_,hd⟩ ext).1
  have g : rawAngle D d = _ := B.reflex_turn w reg a ext
  exact mul_right_cancel₀ Real.pi_ne_zero (by linarith)

end Tiling

namespace Diagram
variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane} {f : K → RigidMotion}
variable (D : Diagram H G P Q f)

variable {m n : ℕ}

theorem left_size (p : Equiangular H m) : D.leftSet.card = m :=
  D.left_count.trans ((D.left.intrinsic_count D.t).trans p.count)
theorem right_size (q : Equiangular G n) : D.rightSet.card = n :=
  D.right_count.trans ((D.right.intrinsic_count D.s).trans q.count)

theorem left_turn (p : Equiangular H m) (x : D.V) (hx : x ∈ D.leftSet) :
    D.turn x = 2 / (m : ℝ) := by
  obtain ⟨b,hc⟩ := (D.mem_left x).mp hx
  rw [turn,if_neg (by rw [b]; decide)]
  exact D.left.equiangular_mass D.t p hc

theorem right_turn (q : Equiangular G n) (x : D.V) (hx : x ∈ D.rightSet) :
    D.turn x = 2 / (n : ℝ) := by
  obtain ⟨b,hc⟩ := (D.mem_right x).mp hx
  rw [turn,if_pos b]
  exact D.right.equiangular_mass D.s q hc

/-- Derived from the measured stars and Euler, without triangulating pieces. -/
theorem loop_sum (p : Equiangular H m) (q : Equiangular G n) :
    ∑ e, D.angle e = (Fintype.card D.E : ℝ) - 2 * Fintype.card K := by
  have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 3) p.size
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 3) q.size
  have tp : ∑ x ∈ D.leftSet, D.turn x = 2 := by
    rw [sum_regular_turn _ (D.left_turn p),D.left_size p,
      mul_div_cancel_right₀ _ (by positivity : (m : ℝ) ≠ 0)]
  have tq : ∑ x ∈ D.rightSet, D.turn x = 2 := by
    rw [sum_regular_turn _ (D.right_turn q),D.right_size q,
      mul_div_cancel_right₀ _ (by positivity : (n : ℝ) ≠ 0)]
  have e := D.euler_marks
  unfold CornerDeletion.euler at e
  have e' := congrArg (fun x : ℤ => (x : ℝ)) e
  push_cast at e'
  have angles := D.bipartite.total_angles
  rw [tp,tq] at angles
  linarith

theorem vertex_bound (p : Equiangular H m) (q : Equiangular G n) :
    (m : ℤ) + n + 4 - 4 * Fintype.card K + D.marks.card ≤
      2 * (max (m.gcd n) (m.gcd 2 + n.gcd 2) : ℕ) := by
  have a := p.size
  have b := q.size
  exact D.bipartite.piece_bound (D.left_turn p) (D.right_turn q) (by omega) (by omega)
    (D.left_size p) (D.right_size q) D.genuine (Fintype.card K)
    (by rw [D.loop_sum p q]; push_cast; rfl)

end Diagram

/-- A first, vertex-only, bound directly for actual tilings.
No scalar input about a graph, a choice of subdivision, or the pieces'
angle totals is present. -/
theorem equiangular_bound {K : Type*} [Fintype K] {H G : Set Plane}
    {P Q : K → Set Plane} {m n : ℕ} (B : Tiling H P) (C : Tiling G Q)
    (f : K → RigidMotion) (hf : ∀ i, (f i).toEquiv '' P i = Q i)
    (p : Equiangular H m) (q : Equiangular G n) :
    m + n + 4 ≤ 4 * Fintype.card K + 2 * max (m.gcd n) (m.gcd 2 + n.gcd 2) := by
  obtain ⟨D⟩ := Diagram.of_tilings B C hf
  have a := D.vertex_bound p q
  omega

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/BoundaryValue.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Motion
-- import hoisted: import PolygonDissection.Research.RowGraph.Regular
-- import hoisted: import PolygonDissection.LeafDirectionalBoundary

/-! # Projected boundary sums for one subdivision -/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation
open LeafRealPieces LeafTrueRuns LeafDirectionalBoundary LeafProjectedArea LeafActualCongruence
open Aligned
open scoped ComplexConjugate Real
variable {K : Type*} [Fintype K] {Q : Option K → Set Plane} (w : Raw Q)
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "X" => Corner w.data

def realStep : Equiv.Perm (Piece w) :=
  (truePerm D).subtypeEquiv (by
    intro x
    change (∃ i, x.val.1 = some i) ↔ ∃ i, (nextTrue D x).val.1 = some i
    rw [nextTrue_owner])

theorem real_step_eq (x : Piece w) : (realStep w x).val = truePerm D x.val := rfl

theorem real_step_owner (x : Piece w) : (system w).owner (realStep w x) = (system w).owner x := by
  apply Option.some.inj
  rw [← show w.edges.owner (realStep w x).val = some ((system w).owner (realStep w x)) from
    realOwner_spec _ _ _,← show w.edges.owner x.val = some ((system w).owner x) from
    realOwner_spec _ _ _]
  exact nextTrue_owner D _

theorem real_step_point (x : Piece w) : (system w).p (realStep w x) = (system w).q x := rfl

def faceStep (i : Option K) : Equiv.Perm (FaceStops w i) :=
  (truePerm D).subtypeEquiv (fun x => by
    change x.val.1 = i ↔ (nextTrue D x).val.1 = i
    rw [nextTrue_owner])

def faceSplit : Piece w ≃ (Σ i, FaceStops w (some i)) where
  toFun x := ⟨(system w).owner x,⟨x.val,realOwner_spec w.edges Option.some x⟩⟩
  invFun y := ⟨y.2.val,⟨y.1,y.2.property⟩⟩
  left_inv _ := rfl
  right_inv y := by
    rcases y with ⟨i,z⟩
    let x : Piece w := ⟨z.val,⟨i,z.property⟩⟩
    have e : (system w).owner x = i :=
      Option.some.inj ((realOwner_spec w.edges Option.some x).symm.trans z.property)
    apply Sigma.ext e
    exact (Subtype.heq_iff_coe_eq (fun d => by
      change d.val.1 = some ((system w).owner x) ↔ d.val.1 = some i
      rw [e])).mpr rfl

theorem sum_pieces (v : Plane → Plane → ℝ) :
    (∑ x : Piece w, v ((system w).p x) ((system w).q x)) =
    ∑ i, edgeFace w v (some i) := by
  let F (x : Σ i, FaceStops w (some i)) := v (w.edges.p x.2.val) (w.edges.q x.2.val)
  exact (Equiv.sum_comp (faceSplit w) F).trans (Fintype.sum_sigma F)

variable {A : Subfield ℝ} (l : ℝ →ₗ[A] ℝ)

theorem shifted_balance (o : Plane) :
    edgeFace w (shifted l o) none +
      ∑ x : Piece w, shifted l o ((system w).p x) ((system w).q x) = 0 := by
  rw [sum_pieces]
  apply balance_rule
  · exact fun p q => Aligned.reverse _ _ _
  intro p q r k hx hy
  apply eq_sub_of_add_eq
  apply Aligned.subdivision l _ _ _ (r := k)
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
  apply Complex.ext <;> simp [coord,Complex.mul_re,Complex.mul_im,hx,hy]

theorem projected_balance :
    edgeFace w (value l) none + ∑ x : Piece w, value l ((system w).p x) ((system w).q x) = 0 := by
  rw [← shifted_zero]
  exact shifted_balance w l (0,0)

/-- Move the origin independently on each selected owner. At a corner
where the two frames need not agree, it suffices to leave that owner's
origin unchanged. The difference is a telescoping sum on the selected cycles. -/
theorem selected_origins (keep : Piece w → Prop) (step : ∀ x, keep (realStep w x) ↔ keep x)
    (u v : K → ℂ) (agree : ∀ x : Piece w, keep x → rawAngle D x.val.val / π ∉ allowed A →
      u ((system w).owner x) = v ((system w).owner x)) :
    (∑ x : Piece w, if keep x then edge l (coord ((system w).p x) + u ((system w).owner x))
      (coord ((system w).q x) + u ((system w).owner x)) else 0) =
    ∑ x : Piece w, if keep x then edge l (coord ((system w).p x) + v ((system w).owner x))
      (coord ((system w).q x) + v ((system w).owner x)) else 0 := by
  let E := system w
  let R (x : Piece w) (p) := correction l (E.p x) (E.q x) (u (E.owner x)) p -
    correction l (E.p x) (E.q x) (v (E.owner x)) p
  let F (x : Piece w) := if keep x then R x (E.p x) else 0
  have cancel (x : Piece w) (k : keep x) : R x (E.q x) = F (realStep w x) := by
    have next := (step x).mpr k
    dsimp only [F,R,E]
    rw [if_pos next,real_step_point,real_step_owner]
    by_cases a : rawAngle D (realStep w x).val.val / π ∈ allowed A
    · rw [real_step_eq,chord_angle] at a
      rw [same_corner l (E.edge x).1 a,same_corner l (E.edge x).1 a]
      rfl
    have t := agree _ next a
    rw [real_step_owner] at t
    rw [t,sub_self,sub_self]
  rw [← sub_eq_zero,← Finset.sum_sub_distrib]
  refine Eq.trans (b := ∑ x, (F (realStep w x) - F x)) ?_
    (by rw [Finset.sum_sub_distrib,Equiv.sum_comp,sub_self])
  apply Finset.sum_congr rfl
  intro x _
  by_cases k : keep x
  · rw [if_pos k,if_pos k,← cancel x k,edge_translate,edge_translate,show F x = R x (E.p x) from if_pos k]
    dsimp only [E,R,correction,vector_diff]
    ring
  simp only [F,if_neg k,if_neg (mt (step x).mp k)]

/-- Only selected cycles have to satisfy the angle condition. The
translation may vary by owner. We never require the motion to have
coefficients over the smaller field. -/
theorem selected_translate (keep : Piece w → Prop) (step : ∀ x, keep (realStep w x) ↔ keep x)
    (angles : ∀ x : Piece w, keep x → rawAngle D x.val.val / π ∈ allowed A)
    (t : K → ℂ) :
    (∑ x : Piece w, if keep x then edge l (coord ((system w).p x) + t ((system w).owner x))
      (coord ((system w).q x) + t ((system w).owner x)) else 0) =
    ∑ x : Piece w, if keep x then value l ((system w).p x) ((system w).q x) else 0 := by
  simpa only [add_zero, value] using
    selected_origins w l keep step t (fun _ => 0) (fun x h n => (n (angles x h)).elim)

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/Drawing.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Regular
-- import hoisted: import PolygonDissection.Research.RowGraph.Subtrack

/-! # Reading a shore in units of the first host's side length -/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

open Equiv.Perm
namespace Charts
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
variable {w : Raw (withExterior H P)} {h : RayUnique w} (A : Charts w h)
local notation "F" => Loose w
local notation "σ" => follow w h
local notation "Δ" => roll w h
variable {L : ℝ} {k : Bool}

def draw (L : ℝ) (k : Bool) : Track F where
  next := Δ
  l i := A.pos i.val / L
  r i := A.pos (σ i.val) / L
  kind _ := k

local notation "T" => A.draw L k
variable (p : 0 < L)
include p

theorem step_size (i : F) : (T).l i ≠ (T).r i :=
  fun e => A.steps_ne i.val ((div_left_inj' p.ne').mp e)

theorem drawn_length (i : F) : (T).len i =
    Real.sqrt (sqDist (w.edges.p i.val) (w.edges.q i.val)) / L := by
  change |_ / L - _ / L| = _
  rw [← sub_div,abs_div,abs_of_pos p,A.size]

theorem gap_iff (i : F) : (T).gap i ↔ Missing w h i := by
  change A.pos (σ i.val) / L ≠ A.pos (Δ i).val / L ↔ _
  rw [Ne,div_left_inj' p.ne',roll_val]
  split
  · exact iff_of_true (A.steps_ne _) ‹_›
  exact iff_of_false (fun e => e rfl) ‹_›

theorem neg_iff (i : F) : (T).neg i = 0 ↔ Up (σ) A.pos i.val := by
  change (if A.pos (σ i.val) / L < A.pos i.val / L then (1 : Bit) else 0) = 0 ↔ _
  simp only [div_lt_div_iff_of_pos_right p]
  rcases lt_or_gt_of_ne (A.steps_ne i.val) with u|d
  · rw [if_neg (not_lt.mpr u.le)]; exact iff_of_true rfl u
  rw [if_pos d]
  exact iff_of_false one_ne_zero (not_lt.mpr d.le)

theorem turns {i : F} (hi : ¬Missing w h i) :
    (T).neg i ≠ (T).neg ((T).next i) ↔ Fold w h i.val := by
  rw [A.fold_iff,← roll_join w h hi,← A.neg_iff (k := k) p,← A.neg_iff (k := k) p]
  change (T).neg i ≠ (T).neg (Δ i) ↔ _
  have a (j : F) : (T).neg j = 1 ∨ (T).neg j = 0 := by unfold Track.neg; split <;> simp
  rcases a i with e|e <;> rcases a (Δ i) with d|d <;> simp [e,d]

variable (B : Tiling H P)
include B

theorem mark_iff (i : F) : (T).mark i ↔ ¬Fold w h i.val := by
  rw [Track.mark,A.gap_iff p]
  constructor
  · exact fun a e => (A.turns (k := k) p a.2).mpr e a.1
  intro e
  obtain ⟨j,a,n⟩ := B.mark_real w h e
  have no : ¬ Missing w h i := (Subtype.ext a : j = i) ▸ n
  exact ⟨not_ne_iff.mp (mt (A.turns p no).mp e),no⟩

theorem ordered {α d : ℝ} (host : Equilateral H d)
    (scale : d / L = if k then α else 1) : (T).Ordered α where
  size := A.step_size p
  shore _ := rfl
  reset i hi := by
    obtain ⟨e,rfl⟩ := (range_gap w h i).mpr ((A.gap_iff (k := k) p _).mp hi)
    change A.pos _ / L - A.pos (Δ (gap w h e)).val / L = if k then α else 1
    rw [← sub_div,B.gap_length w h A,host.length _ _ (B.true_side w e.property),scale]
  rim i hi j sj := by
    obtain ⟨e,rfl⟩ := (range_gap w h i).mpr ((A.gap_iff (k := k) p _).mp hi)
    constructor
    · have ri := (B.has_gap w h _).mpr ⟨e,sj.symm⟩
      exact (A.neg_iff p _).mpr ((B.rim_bank w h A ri).mpr j.property.1)
    intro hj
    obtain ⟨e',rfl⟩ := (range_gap w h j).mpr ((A.gap_iff (k := k) p _).mp hj)
    exact congrArg (gap w h) (B.side_unique w h sj).symm
  folds i hi := by
    have n : ¬ Tiling.Rim w i.val := by
      intro r
      obtain ⟨e,he⟩ := (B.has_gap w h i).mp r
      exact hi _ he ((A.gap_iff p _).mpr (missing_gap w h e))
    obtain ⟨x,y,sx,sy,ne,f⟩ := B.internal_turns w h n
    obtain ⟨z,sz,m⟩ := B.internal_mark w h n
    refine ⟨x,y,sx,sy,ne,?_,z,sz,(A.mark_iff p B z).mpr m⟩
    intro j sj
    exact (A.turns p (mt (A.gap_iff p j).mpr (hi _ sj))).trans (f j sj)
omit B in
theorem join (d : F × Bool) :
    looseFlags w ((T).join d) = localJoin w h (looseFlags w d) := by
  suffices ∀ i b, looseFlags w ((T).join ((T).port i b)) =
      localJoin w h (looseFlags w ((T).port i b)) from
    (T).port_at d ▸ this ((T).node d) d.2
  intro i b
  rw [Track.join_port]
  split
  · rename_i c
    have a := (A.gap_iff p i).mp c
    cases b
    · exact ((join_fixed_other w h i).mpr a).symm
    exact ((join_fixed w h i).mpr a).symm
  rename_i c
  have a := join_roll w h (mt (A.gap_iff p i).mpr c)
  cases b
  · exact (join_twice w h).eq_iff.mp a
  exact a.symm

end Charts

namespace Diagram
variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane} {f : K → RigidMotion}
variable (D : Diagram H G P Q f)

abbrev Intervals := Loose D.t ⊕ Loose D.s
def axes₁ := Classical.choice (charts_exist D.t D.ht)
def axes₂ := Classical.choice (charts_exist D.s D.hs)

def tracks (L : ℝ) : Track D.Intervals :=
  (D.axes₁.draw L false).sum (D.axes₂.draw L true)

variable {L M : ℝ}

theorem tracks_ordered (P₁ : Equilateral H L) (Q₁ : Equilateral G M) :
    (D.tracks L).Ordered (M/L) :=
  Track.ordered_sum
    (D.axes₁.ordered P₁.pos D.left P₁ (div_self P₁.pos.ne'))
    (D.axes₂.ordered P₁.pos D.right Q₁ rfl)

end Diagram

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/FaceWalk.lean
-- import hoisted: import PolygonDissection.LeafTrueCycle
-- import hoisted: import PolygonDissection.Research.RowGraph.BoundaryValue

/-! # Cyclic order of the intrinsic corners on each face -/
namespace PolygonDissection.Research.RowGraph
open ProblemStatement LeafRawPlacement LeafProjectedArea LeafCornerOccurrences
open LeafTrueRuns LeafTrueCycle LeafRigidCorners LeafTrueEdges
open Equiv Equiv.Perm
open scoped Classical
noncomputable section

/-- A property of the true sides of a single face propagates from
one side by the successor rule. This works for the exterior as well
as for an individual piece, after omission of all flat occurrences. -/
theorem face_induction {K : Type*} [Fintype K] {Q : Option K → Set Plane}
    (w : Raw Q) (i : Option K) {p : FaceStops w i → Prop}
    (step : ∀ s, p s → p (faceStep w i s)) {s} (seed : p s) (t) : p t := by
  let good (a : Corner w.data) := ∀ h : a.val.1 = i, p ⟨a,h⟩
  have forward (a : Corner w.data) (ha : good a) : good (nextTrue w.data a) := by
    intro h
    have g : a.val.1 = i := (nextTrue_owner w.data a).symm.trans h
    have d : faceStep w i ⟨a,g⟩ = ⟨nextTrue w.data a,h⟩ := Subtype.ext rfl
    rw [← d]
    exact step ⟨a,g⟩ (ha g)
  have init : good s.val := fun _ => seed
  have e : s.val.val.1 = t.val.val.1 := s.property.trans t.property.symm
  exact owner_propagate w.data good forward s.val t.val e init t.property

variable {K : Type*} [Fintype K] {Q : Option K → Set Plane}
    (w : Raw Q) (i : Option K)

open Finset in
/-- A proper nonempty collection of sides of a cyclic face
touches strictly more corners than it has sides. The labels of
the corners may live in any ambient incidence graph. -/
theorem face_incidence_lt {V : Type*} (a : FaceStops w i → V) (inj : Function.Injective a)
    {s : Finset (FaceStops w i)} {t : Finset V} (nonempty : s.Nonempty)
    (proper : s.card < Fintype.card (FaceStops w i))
    (both : ∀ u ∈ s, a u ∈ t ∧ a (faceStep w i u) ∈ t) :
    s.card < t.card := by
  by_contra! le
  have full : s.image a = t := eq_of_subset_of_card_le
    (image_subset_iff.mpr (fun u h => (both u h).1))
    (by rwa [card_image_of_injective _ inj])
  have step (u) (hu : u ∈ s) : faceStep w i u ∈ s := by
    have h := (both u hu).2
    rw [← full,mem_image] at h
    obtain ⟨v,hv,eq⟩ := h
    exact inj eq ▸ hv
  obtain ⟨u,h⟩ := nonempty
  have e : s = univ := eq_univ_of_forall (face_induction w i (p := (· ∈ s)) step h)
  rw [e,card_univ] at proper
  exact lt_irrefl _ proper

theorem face_cycle : (faceStep w i).IsCycleOn (↑(Finset.univ : Finset (FaceStops w i))) := by
  refine ⟨(faceStep w i).bijOn (fun _ => by simp),?_⟩
  intro x _ y _
  exact face_induction w i (p := fun u => (faceStep w i).SameCycle x u)
    (fun a h => sameCycle_apply_right.mpr h) (s := x) .rfl y

theorem face_edge (x : FaceStops w i) :
    trueEdge (Q i) (w.edges.p x.val) (w.edges.p (faceStep w i x).val) := by
  have e := w.edges.edge x.val
  rw [show w.edges.owner x.val = i from x.property] at e
  exact e

/-- The face cycle visits each intrinsic corner exactly once. -/
def face_corners : FaceStops w i ≃ {p // trueCorner (Q i) p} := by
  apply Equiv.ofBijective (fun x => ⟨w.edges.p x.val,(face_edge w i x).2.1⟩)
  constructor
  · intro x y e
    exact Subtype.ext (Subtype.ext (LeafRawBridge.raw_owner_start_injective w.data _ _
      (x.property.trans y.property.symm) (congrArg Subtype.val e)))
  rintro ⟨p,hp⟩
  obtain ⟨a,e⟩ := w.cornerEquivalence.surjective ⟨(i,p),hp⟩
  rw [w.corner_coordinates] at e
  have u := congrArg Subtype.val e
  exact ⟨⟨a,congrArg Prod.fst u⟩,Subtype.ext (congrArg Prod.snd u)⟩

theorem face_card :
    Fintype.card (FaceStops w i) = Nat.card {p // trueCorner (Q i) p} := by
  rw [← Nat.card_congr (face_corners w i),Nat.card_eq_fintype_card]

theorem face_ne (h : 3 ≤ Fintype.card (FaceStops w i)) (x : FaceStops w i) :
    w.edges.p (faceStep w i (faceStep w i x)).val ≠ w.edges.p x.val := by
  intro e
  have fix : ((faceStep w i)^2) x = x := by
    rw [pow_two,Perm.mul_apply]
    exact (face_corners w i).injective (Subtype.ext e)
  have k := ((face_cycle w i).pow_apply_eq (Finset.mem_univ x)).mp fix
  rw [Finset.card_univ] at k
  exact not_le_of_gt h (Nat.le_of_dvd (by decide) k)

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/SlotMap.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Drawing
-- import hoisted: import PolygonDissection.Research.RowGraph.Actual

/-! # Keep both endpoints of the actual transported intervals

The free edges of the two placements are the base of the same
slots on which the actual congruences and full coincidences act.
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

abbrev cutEdge := LeafActualPairing.I D.T D.S
abbrev coincident := Is D.T D.S
abbrev congruent := Cs D.T D.S f D.move
abbrev Ports := Leaf D.coincident
abbrev localLink := J D.t D.s D.ht D.hs

theorem coincident_inv : Function.Involutive D.coincident := by
  have e : Function.Involutive D.cutEdge := overlap_involutive _ _ _
    (EndpointGeometry.opposite_unique D.t D.s D.ht D.hs)
  exact lift_involutive _ _ e (exactReverse_invariant _ e)

theorem congruent_inv : Function.Involutive D.congruent := Cs_involutive _ _ _ _

theorem congruent_free (d) : D.congruent d ≠ d := by
  intro e
  have h := Cs_placement D.T D.S f D.move d
  rw [show Cs D.T D.S f D.move d = d from e] at h
  exact Bool.not_ne_self _ h.symm

theorem unique : UniqueOther D.congruent D.coincident :=
  PairPeriod.finite _ _ D.congruent_inv D.coincident_inv D.congruent_free

abbrev matePort := partner D.congruent D.coincident D.unique

/-- No indexing choices enter the conversion of local endpoints. -/
def encode : D.Intervals × Bool ≃ D.Ports :=
  ((Equiv.sumProdDistrib _ _ _).trans
    (Equiv.sumCongr (looseFlags D.t) (looseFlags D.s))).trans
    (unpackShores D.t D.s D.ht D.hs).symm

def ends := leafSlots D.cutEdge D.coincident (exactLift_fixed _)

def project (i : D.Intervals) := (D.ends.symm (D.encode (i,false))).1

theorem encode_slot (i : D.Intervals) (b : Bool) :
    D.encode (i,b) = D.ends (D.project i,b) := by cases i <;> rfl

theorem encode_val (i : D.Intervals) (b : Bool) :
    (D.encode (i,b)).val = ((D.project i).val,b) := by rw [D.encode_slot]; rfl

def base : D.Intervals ≃ Leaf D.cutEdge := by
  apply Equiv.ofBijective D.project
  constructor
  · intro x y h
    exact congrArg Prod.fst (D.encode.injective ((D.encode_slot x false).trans
      ((congrArg (fun z => D.ends (z,false)) h).trans (D.encode_slot y false).symm)))
  intro t
  obtain ⟨⟨x,b⟩,e⟩ := D.encode.surjective (D.ends (t,false))
  exact ⟨x,congrArg Prod.fst (D.ends.injective ((D.encode_slot x b).symm.trans e))⟩

theorem site_side (L : ℝ) (i : D.Intervals) (b : Bool) :
    D.side (D.vertex (D.encode (i,b)).val) = (D.tracks L).kind i := by cases i <;> rfl

def physicalLength (i : D.Intervals) :=
  Real.sqrt (sqDist (LeafActualPairing.p D.T D.S (D.base i).val)
    (LeafActualPairing.q D.T D.S (D.base i).val))

theorem read_length {L : ℝ} (p : 0 < L) (i : D.Intervals) :
    (D.tracks L).len i = D.physicalLength i / L := by
  cases i with
  | inl i => exact D.axes₁.drawn_length (k := false) p i
  | inr i => exact D.axes₂.drawn_length (k := true) p i

theorem link_encode {L : ℝ} (p : 0 < L) (d : D.Intervals × Bool) :
    D.encode ((D.tracks L).join d) = D.localLink (D.encode d) := by
  let g := unpackShores D.t D.s D.ht D.hs
  apply g.injective
  have unpack (x : D.Intervals × Bool) :
      g (D.encode x) = (Equiv.sumProdDistrib _ _ _ x).map (looseFlags D.t) (looseFlags D.s) :=
    g.apply_symm_apply _
  rw [show D.localLink (D.encode d) = g.symm ((g (D.encode d)).map (localJoin D.t D.ht)
    (localJoin D.s D.hs)) from rfl,g.apply_symm_apply,unpack,unpack]
  suffices ∀ i b, (Equiv.sumProdDistrib _ _ _ ((D.tracks L).join ((D.tracks L).port i b))).map
      (looseFlags D.t) (looseFlags D.s) =
      ((Equiv.sumProdDistrib _ _ _ ((D.tracks L).port i b)).map (looseFlags D.t)
        (looseFlags D.s)).map (localJoin D.t D.ht) (localJoin D.s D.hs) from
    (D.tracks L).port_at d ▸ this ((D.tracks L).node d) d.2
  rintro (i|i) b
  · have e := D.axes₁.join (k := false) p ((D.axes₁.draw L false).port i b)
    rw [Track.join_port] at e ⊢
    by_cases a : (D.axes₁.draw L false).gap i
    · rw [if_pos a] at e
      rw [if_pos (show (D.tracks L).gap (.inl i) from a)]
      cases b <;> exact congrArg Sum.inl e
    rw [if_neg a] at e
    rw [if_neg (show ¬ (D.tracks L).gap (.inl i) from a)]
    cases b <;> exact congrArg Sum.inl e
  have e := D.axes₂.join (k := true) p ((D.axes₂.draw L true).port i b)
  rw [Track.join_port] at e ⊢
  by_cases a : (D.axes₂.draw L true).gap i
  · rw [if_pos a] at e
    rw [if_pos (show (D.tracks L).gap (.inr i) from a)]
    cases b <;> exact congrArg Sum.inr e
  rw [if_neg a] at e
  rw [if_neg (show ¬ (D.tracks L).gap (.inr i) from a)]
  cases b <;> exact congrArg Sum.inr e

end Diagram

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/FaceCurvature.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.FaceWalk

/-! # Signed curvature on the intrinsic corners of a face -/
namespace PolygonDissection.Research.RowGraph
open ProblemStatement LeafRawPlacement LeafProjectedArea LeafTrueEdges LeafRigidCorners
open CommonEdgeOwners EndpointGeometry LeafAngleSupply LeafCornerOccurrences
open CellOwnerWitness GeometricSubdivision CellAngularFiber CellFaceOrder
open Equiv Equiv.Perm Finset
open scoped Classical BigOperators ComplexConjugate Real
noncomputable section

variable {H : Set Plane} {m : ℕ}
    {K : Type*} [Fintype K] {Q : Option K → Set Plane} (w : Raw Q) (i : Option K)
local notation "D" => w.data
local notation "X" => FaceStops w i
local notation "σ" => faceStep w i

/-- This is an upper bound on the change of direction. No convexity
or common edge length is imposed. -/
def TurnBound (H : Set Plane) (m : ℕ) :=
  ∀ p q r, trueEdge H p q → trueEdge H r p → q ≠ r →
    |DirectedAngle.turn (vector p q) (vector p r) - π| ≤ 2 / m * π

theorem Equiangular.turnBound (a : Equiangular H m) : TurnBound H m :=
  fun _ _ _ h g e => (a.atCorner _ _ _ h g e).le

/-- Erasing the noncorners does not change the signed total turn. -/
theorem face_curvature : ∑ x : X, (π - rawAngle D x.val.val) = Secant.curvatureSum D i := by
  let P (j : FaceCell (w.s i)) := trueCorner (Q i) (w.data.start ⟨i,j⟩)
  let g : {j // P j} → X := fun j => ⟨⟨⟨i,j.val⟩,j.property⟩,rfl⟩
  have bij : Function.Bijective g := by
    constructor
    · intro x y e
      exact Subtype.ext (eq_of_heq ((Sigma.mk.inj (congrArg (fun t : X => t.val.val) e)).2))
    rintro ⟨⟨⟨k,y⟩,c⟩,rfl⟩
    exact ⟨⟨y,c⟩,rfl⟩
  let f (j : FaceCell (w.s i)) := π - rawAngle D ⟨i,j⟩
  rw [← Equiv.sum_comp (Equiv.ofBijective g bij)]
  change (∑ j : {j // P j}, f j.val) = ∑ j, f j
  rw [← Fintype.sum_subtype_add_sum_subtype P f,eq_comm,add_eq_left]
  apply sum_eq_zero
  intro j _
  exact sub_eq_zero.mpr ((flat_iff D w.vertices w.size w.distinct w.boundary w.intersections
    w.exactParams w.vertex_mem ⟨i,j.val⟩).mp j.property).symm

open LeafTruePermutation

/-- With exterior orientation only an *upper* bound is needed on
the number of corners and on their turns. Every inequality is forced
to be an equality. A hypothetical immediate reversal contributes
the minimum turn and needs no separate exclusion. -/
theorem turn_saturation (posm : 0 < m) (count : Nat.card X ≤ m)
    (outside : Secant.curvatureSum w.data i = -(2 * π))
    (sides : ∀ x : X, trueEdge H (w.edges.p x.val) (w.edges.q x.val))
    (bound : TurnBound H m) :
    Nat.card X = m ∧
      ∀ x : X, rawAngle D x.val.val = π + 2 / (m : ℝ) * π := by
  rw [Nat.card_eq_fintype_card] at count ⊢
  let t := 2 / (m : ℝ) * π
  have pos : 0 < t := by dsimp [t]; positivity
  let b (x : X) := rawAngle D x.val.val - π
  have sum : ∑ x : X, b x = 2 * π := by
    have eq := (face_curvature w i).trans outside
    simp only [b,← neg_sub π,Finset.sum_neg_distrib,eq,neg_neg]
  have le (x : X) : b x ≤ t := by
    obtain ⟨x,rfl⟩ := (σ).surjective x
    let y := (σ) x
    change rawAngle D (truePerm D x.val).val - π ≤ t
    rw [chord_angle]
    by_cases e : w.edges.q (truePerm D x.val) = w.edges.p x.val
    · rw [e,(DirectedAngle.turn_zero_iff _ _).mpr rfl]
      exact (sub_nonpos.mpr Real.pi_pos.le).trans pos.le
    exact (abs_le.mp (bound _ _ _ (sides y) (sides x) e)).2
  have total : (m : ℝ)*t = 2 * π := by dsimp [t]; field_simp
  have upper : ∑ _x : X, t ≤ ∑ x : X, b x := by
    rw [sum,← total,sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) pos.le
  have exactSum := (sum_le_sum (fun x _ => le x)).antisymm upper
  refine ⟨?_,fun x => ?_⟩
  · rw [sum,← total, sum_const,card_univ,nsmul_eq_mul] at exactSum
    exact_mod_cast (mul_right_cancel₀ pos.ne' exactSum).symm
  exact sub_eq_iff_eq_add'.mp ((sum_eq_sum_iff_of_le (fun x _ => le x)).mp exactSum x (mem_univ _))

/-- The exterior of a simple polygon can be read clockwise with
the prescribed turns. Neither convexity nor equal lengths are needed. -/
theorem TurnBound.exterior (h : TurnBound H m) (s : SimplePolygon H)
    (posm : 0 < m) (count : Nat.card {p // trueCorner H p} ≤ m) :
    ∃ w : Raw (withExterior H (fun _ : Unit => H)),
      Nat.card {p // trueCorner H p} = m ∧ Nat.card (FaceStops w none) = m ∧
      (∀ x : FaceStops w none, trueEdge H (w.edges.p x.val) (w.edges.q x.val)) ∧
      ∀ x : FaceStops w none, rawAngle w.data x.val.val = π + 2/(m:ℝ)*π := by
  let P := fun _ : Unit => H
  have dis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))) :=
    fun _ _ e => (e (Subsingleton.elim ..)).elim
  obtain ⟨w,_⟩ := Secant.dissection H P s (fun _ => s) (Set.iUnion_const H) dis
  have same : frontier (withExterior H P none) = frontier H := Secant.outside_frontier s
  have edge (x : FaceStops w none) : trueEdge H (w.edges.p x.val) (w.edges.q x.val) := by
    have e := face_edge w none x
    unfold trueEdge trueCorner locallyStraight at e
    rw [same] at e
    exact e
  have num : Nat.card (FaceStops w none) = Nat.card {p // trueCorner H p} := by
    refine (Nat.card_congr (face_corners w none)).trans ?_
    unfold trueCorner locallyStraight
    rw [same]
  have hd := (Secant.exterior_cover H P s.1.isClosed (Secant.simple_regular _ s)
    (fun _ => s.1.isClosed) (fun _ => Secant.simple_regular _ s) (Set.iUnion_const H) dis).2.2.2
  have out := (Secant.outside_connected w.data w.vertices w.size w.distinct w.boundary
    w.intersections w.exactParams w.vertex_mem hd none (by
      rintro (_|j) ne
      · contradiction
      exact s.1)).1
  obtain ⟨e,a⟩ := turn_saturation w none posm (num.trans_le count) out edge h
  exact ⟨w,num.symm.trans e,e,edge,a⟩

/-- A polygonal version of the maximum turn bound, with collinear
subdivision vertices ignored. -/
theorem TurnBound.le_corner_count (h : TurnBound H m) (s : SimplePolygon H) :
    m ≤ Nat.card {p // trueCorner H p} := by
  by_contra! small
  obtain ⟨w,c,_⟩ := h.exterior s (Nat.zero_lt_of_lt small) small.le
  exact small.ne c

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/HostArea.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Cotangent
-- import hoisted: import PolygonDissection.Research.RowGraph.FaceWalk

/-! # Evaluating the projected sum on the host boundary -/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation
open LeafRealPieces LeafTrueRuns LeafDirectionalBoundary LeafProjectedArea LeafActualCongruence
open Aligned
open scoped ComplexConjugate Real

/-- Exterior angle information at a single corner fixes the outgoing direction. -/
theorem clockwise_turn {K : Type*} [Fintype K] {Q : Option K → Set Plane}
    (w : Raw Q) (x : Corner w.data) {m : ℕ}
    (ht : rawAngle w.data (truePerm w.data x).val = π + 2/(m:ℝ)*π) :
    dir (vector (w.edges.q x) (w.edges.q (truePerm w.data x))) =
      conj (Aligned.step m) * dir (vector (w.edges.p x) (w.edges.q x)) := by
  rw [chord_angle] at ht
  have flip : vector (w.edges.q x) (w.edges.p x) =
      - vector (w.edges.p x) (w.edges.q x) := by
    rw [vector_diff,vector_diff,neg_sub]
  rw [flip] at ht
  rw [Secant.dir_swing (vector_ne (w.edges.edge x).1),Secant.swing,ht,
    sub_add_cancel_left,rot_neg,Aligned.step]

namespace Tiling
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
variable (B : Tiling H P) (w : Raw (withExterior H P))
variable {m : ℕ} {L : ℝ}
local notation "X" => FaceStops w none

include B

theorem face_count (a : Equiangular H m) : Fintype.card X = m := by
  rw [face_card]
  have e : {p // trueCorner (withExterior H P none) p} ≃ {p // trueCorner H p} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun _ => B.ext_corner)
  rw [Nat.card_congr e, a.count]

theorem clockwise (a : Equiangular H m) (x : X) :
    dir (vector (w.edges.q x.val) (w.edges.q (truePerm w.data x.val))) =
      conj (Aligned.step m) * dir (vector (w.edges.p x.val) (w.edges.q x.val)) := by
  have ht := B.reflex_turn w a (truePerm w.data x.val)
    ((nextTrue_owner _ _).trans x.property)
  exact clockwise_turn w x.val ht

theorem shifted_area {A : Subfield ℝ} (l : ℝ →ₗ[A] ℝ) (o : Plane)
    (a : Regular H m L) (ok : 2 / (m : ℝ) ∈ allowed A) :
    edgeFace w (shifted l o) none = -((m : ℝ) * (Aligned.slope (Aligned.step m) / 2 * (l L)^2)) := by
  have len (x : FaceStops w none) :
      ‖(coord (w.edges.p ((faceStep w none) x).val) - coord o) -
        (coord (w.edges.p x.val) - coord o)‖ = L := by
    rw [sub_sub_sub_cancel_right]
    exact (vector_size (w.edges.p x.val) (w.edges.q x.val)).trans
      (a.length _ _ (B.true_side w x.property))
  have e := Aligned.circuit l (faceStep w none) (fun x => coord (w.edges.p x.val) - coord o)
    a.size ok len (by
      intro x
      rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
      exact B.clockwise w a.toEquiangular x)
  rw [B.face_count w a.toEquiangular] at e
  exact e

theorem outer_area {A : Subfield ℝ} (l : ℝ →ₗ[A] ℝ)
    (a : Regular H m L) (ok : 2 / (m : ℝ) ∈ allowed A) :
    edgeFace w (value l) none = -((m : ℝ) * (slope (Aligned.step m) / 2 * (l L)^2)) := by
  rw [← shifted_zero]
  exact B.shifted_area w l (0,0) a ok

end Tiling

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/WireActual.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.SlotMap

/-! # Both graphs and the cut circuits on the same two subdivisions

Pair the physical intervals directly. Both ends lift along the same
path, so the numbering into pairs is optional.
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

namespace Tiling
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
variable (B : Tiling H P) (w : Raw (withExterior H P))
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "X" => Corner w.data

include B

theorem at_most_two (z : Plane) (hz : z ∉ w.vertices) (i j k : K) (ne : i ≠ j)
    (hi : z ∈ P i) (hj : z ∈ P j) (hk : z ∈ P k) : k = i ∨ k = j := by
  exact (B.two_owners w z hz
    (some i) (some j) (some k) (fun eq => ne (Option.some.inj eq)) hi hj hk).imp
    Option.some.inj Option.some.inj

end Tiling

namespace Diagram
universe v
variable {K : Type v} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane} {f : K → RigidMotion}
variable (D : Diagram H G P Q f)

open LeafPairTransport LeafActualVD

theorem occurrences :
    ∃ E' : Type v, Finite E' ∧ ∃ (g : Occ E' ≃ D.Intervals) (L : E' → ℝ) (r : E' → Bool),
      (∀ e, 0 < L e) ∧ (∀ i, D.physicalLength (g i) = L i.1) ∧
      ∀ i b, D.encode (g (mate i),xor b (r i.1)) = D.matePort (D.encode (g i,b)) := by
  obtain ⟨E',fin,g,L,r,pos,len,reach⟩ := actual_occurrences D.T D.S D.t.vertices D.s.vertices
    (fun i => (D.left.pieces i).1.isClosed) (fun i => (D.right.pieces i).1.isClosed)
    (D.left.at_most_two D.t) (D.right.at_most_two D.s) f D.move
  let u := g.trans D.base.symm
  have baseEq (i) : D.base (u i) = g i := D.base.apply_symm_apply _
  refine ⟨E',fin,u,L,r,pos,?_,?_⟩
  · intro i
    rw [physicalLength,baseEq]
    exact len _
  intro i b
  symm
  apply partner_eq _ _ D.unique
  · intro eq
    exact mate_ne i (u.injective (congrArg Prod.fst (D.encode.injective eq)))
  rw [encode_val,encode_val]
  change Reach D.congruent D.coincident ((D.base (u i)).val,b)
    ((D.base (u (mate i))).val,xor b (r i.1))
  rw [baseEq,baseEq]
  exact reach _ _

variable {L : ℝ}

theorem wired_exists (p : 0 < L) :
    ∃ W : Wiring D.Intervals, W.toTrack = D.tracks L ∧
      ∀ d, D.encode (W.move d) = D.matePort (D.encode d) := by
  obtain ⟨m,r,inv,ne,twist,size,path⟩ := pair_free_edges D.T D.S D.base
    (EndpointGeometry.opposite_unique _ _ D.ht D.hs) f D.move
  have iso (x) : (D.tracks L).len (m x) = (D.tracks L).len x := by
    rw [D.read_length p,D.read_length p,physicalLength,physicalLength,size]
  refine ⟨⟨D.tracks L,m,r,inv,ne,twist,iso⟩,rfl,?_⟩
  rintro ⟨x,b⟩
  change D.encode (m x,xor b (r x)) = _
  symm
  apply partner_eq _ _ D.unique
  · exact fun h => ne x (congrArg Prod.fst (D.encode.injective h))
  rw [D.encode_val,D.encode_val]
  exact path x b

def wiring (p : 0 < L) := (D.wired_exists p).choose

theorem wire_track (p : 0 < L) : (D.wiring p).toTrack = D.tracks L :=
  (D.wired_exists p).choose_spec.1

theorem wire_move (p : 0 < L) (d) :
    D.encode ((D.wiring p).move d) = D.matePort (D.encode d) :=
  (D.wired_exists p).choose_spec.2 d

theorem wire_join (p : 0 < L) (d) :
    D.encode ((D.wiring p).join d) = D.localLink (D.encode d) := by
  rw [D.wire_track]
  exact D.link_encode p _

theorem wiring_ordered {M : ℝ} (p : Equilateral H L) (q : Equilateral G M) :
    (D.wiring p.pos).Ordered (M/L) := by
  rw [D.wire_track]
  exact D.tracks_ordered p q
end Diagram

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/Convexity.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.LoopSupport
-- import hoisted: import PolygonDissection.Research.RowGraph.FaceCurvature

/-! # Convexity from measured angles -/
namespace PolygonDissection.Research.RowGraph
open Aligned Set ProblemStatement LeafRawPlacement LeafRigidCorners LeafProjectedArea
open LocalPolygonGeometry CellOwnerWitness DirectedCells GeometricSubdivision
open CellAngularFiber CellOrientation
open Equiv Finset
open scoped Classical BigOperators Real
noncomputable section
namespace Secant

open Filter
open scoped Topology

/-- A compact, regular closed planar region is convex if its
frontier has a supporting line at every point. Only the frontier
is tested against these lines. -/
theorem convex_of_support {H : Set Plane} (c : IsCompact H) (r : closure (interior H) = H)
    (supports : ∀ x ∈ frontier H, ∃ a b, a ≠ b ∧ signedLine a b x = 0 ∧
      ∀ y ∈ frontier H, signedLine a b y ≤ 0) : Convex ℝ H := by
  suffices Convex ℝ (interior H) by exact r ▸ this.closure
  apply convex_iff_segment_subset.mpr
  intro u hu v hv
  have avoid : Disjoint (segment ℝ u v) (frontier H) := by
    apply Set.disjoint_left.mpr
    intro x hx h
    obtain ⟨a,b,ne,z,t⟩ := supports x h
    obtain ⟨w,dir⟩ := normal ne
    have boost (p) (hp : p ∈ interior H) : ∃ y ∈ H, signedLine a b p < signedLine a b y := by
      obtain ⟨s,i,j⟩ := ((shift_near w isOpen_interior hp).and
        (show ∀ᶠ s in nhdsWithin (0:ℝ) (Ioi 0), 0 < s from self_mem_nhdsWithin)).exists
      refine ⟨_,interior_subset i,?_⟩
      rw [offset]
      exact lt_add_of_pos_right _ (mul_pos j dir)
    have cont : Continuous (signedLine a b) := by unfold signedLine AffineSectorTransport.det; fun_prop
    obtain ⟨p,hp,m⟩ := c.exists_isMaxOn (nonempty_of_mem (interior_subset hu)) cont.continuousOn
    have bnd : p ∈ frontier H := by
      rw [c.isClosed.frontier_eq]
      refine ⟨hp, fun inside => ?_⟩
      obtain ⟨y,h,l⟩ := boost _ inside
      exact not_lt.mpr (m h) l
    have neg (q) (hq : q ∈ interior H) : q ∈ flank a b false := by
      obtain ⟨y,h,l⟩ := boost _ hq
      exact l.trans_le ((m h).trans (t _ bnd))
    have k : signedLine a b x < 0 :=
      (flank_convex a b false).segment_subset (neg _ hu) (neg _ hv) hx
    exact k.ne z
  exact (RegularClosedFromSectors.side_dichotomy H _ c.isClosed
    (convex_segment u v : Convex ℝ _).isPreconnected avoid).resolve_right
    fun no => no (left_mem_segment ..) (interior_subset hu)

/-- A boundary covered by the steps of a single clockwise circuit.
The circuit need not be simple when its total turn is known. -/
theorem convex_of_cycle {H : Set Plane} (c : IsCompact H) (r : closure (interior H) = H)
    {X : Type*} [Fintype X] {σ : Perm X} (p : X → Plane)
    (cyc : σ.IsCycleOn (↑(univ : Finset X)))
    (ne : ∀ i, p i ≠ p (σ i))
    (cover : ∀ x ∈ frontier H, ∃ i, x ∈ edgeSet (p i) (p (σ i)))
    (right : ∀ i, bend σ (coord ∘ p) i ≤ 0)
    (turn : ∑ i, bend σ (coord ∘ p) i = -(2 * π)) : Convex ℝ H := by
  apply convex_of_support c r
  intro x hx
  obtain ⟨i,hi⟩ := cover x hx
  refine ⟨_,_,ne i,on_line hi,?_⟩
  have l (j) : signedLine (p i) (p (σ i)) (p j) ≤ 0 := by
    have f := loop_support cyc (fun k => coord_injective.ne (ne k).symm) right turn i j
    simp [Function.comp,coord] at f
    unfold signedLine AffineSectorTransport.det
    dsimp
    linarith only [f]
  intro y hy
  obtain ⟨j,t,⟨a,b⟩,rfl⟩ := cover y hy
  refine le_trans (le_of_eq ?_) (add_nonpos (mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr b) (l j)) (mul_nonpos_of_nonneg_of_nonpos a (l (σ j))))
  unfold signedLine AffineSectorTransport.det edgePoint
  dsimp
  ring

open CellFaceOrder CommonEdgeOwners LeafAngleSupply CellEdgeGraph
/-- For the exterior face the angle condition is the local converse
to `Tiling.exterior_angle`. -/
theorem convex_of_exterior {K : Type*} [Fintype K] {H : Set Plane}
    {P : K → Set Plane} (s : SimplePolygon H) (w : Raw (withExterior H P))
    (angles : ∀ x : FaceStops w none, π ≤ rawAngle w.data x.val.val) : Convex ℝ H := by
  let D := w.data
  let p (i : FaceCell (w.s none)) := D.start ⟨none,i⟩
  have right (j) : π - rawAngle D ⟨none,j⟩ ≤ 0 := by
    rw [sub_nonpos]
    by_cases h : trueCorner (withExterior H P none) (p j)
    · exact angles ⟨⟨⟨none,j⟩,h⟩,rfl⟩
    exact ((flat_iff D w.vertices w.size w.distinct w.boundary w.intersections
      w.exactParams w.vertex_mem ⟨none,j⟩).mp h).ge
  refine convex_of_cycle s.1 (simple_regular _ s) p (vertex_cycle D none) ?_ ?_ ?_ ?_
  · intro i
    change D.start _ ≠ D.start (D.phi ⟨none,i⟩)
    rw [D.phi_endpoint]
    exact D.nondegenerate _ _
  · intro x hx
    rw [← outside_frontier s (P := P)] at hx
    obtain ⟨⟨i,j⟩,rfl,t⟩ := LocalRotationCover.boundary_cell_cover _ _ _ _
      w.vertices w.boundary w.exactParams w.vertex_mem none x hx
    rw [occurrence_support D] at t
    refine ⟨j,?_⟩
    change x ∈ edgeSet _ (D.start (D.phi ⟨none,j⟩))
    rwa [D.phi_endpoint]
  · intro j
    exact (curvature D none j).symm.trans_le (right j)
  have t := total D w.vertices w.size w.distinct w.boundary w.intersections
    w.exactParams w.vertex_mem none
  unfold curvatureSum at t
  rw [abs_of_nonpos (sum_nonpos (fun j _ => right j))] at t
  change ∑ i, bend (D.face none) (vertices D none) i = _
  simp_rw [← curvature]
  exact neg_eq_iff_eq_neg.mp t

end Secant

variable {H : Set Plane} {m : ℕ}

/-- Saturation of the turn bound forces convexity even at unequal side lengths. -/
theorem TurnBound.convex (h : TurnBound H m) (s : SimplePolygon H) (hm : 0 < m)
    (count : Nat.card {p // trueCorner H p} ≤ m) : Convex ℝ H := by
  obtain ⟨w,_,_,_,turn⟩ := h.exterior s hm count
  apply Secant.convex_of_exterior s w
  intro x
  rw [turn]
  exact le_add_of_nonneg_right (by positivity)

theorem Equiangular.convex (h : Equiangular H m) (s : SimplePolygon H) : Convex ℝ H :=
  h.turnBound.convex s (lt_of_lt_of_le (by decide : 0 < 3) h.size) h.count.le

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/Site.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.WireActual

/-! # Projecting cuts and marked links to actual vertices -/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

open LeafPairTransport

namespace Tiling
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
variable (B : Tiling H P) (w : Raw (withExterior H P))
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "X" => Corner w.data
variable (h : RayUnique w)
local notation "σ" => follow w h
open Equiv.Perm
local notation "F" => Loose w
local notation "Δ" => roll w h

include B

theorem fixed_bit (d : Leaf (localJoin w h)) :
    (fixedLabels w h (B.profile w) d).2 = !d.val.val.2 := by
  obtain ⟨⟨⟨_,b⟩,_⟩,_⟩ := d
  cases b <;> rfl

theorem fixed_corner (i : F) (b : Bool)
    (fix : localJoin w h (looseFlag w i b) = looseFlag w i b) :
    foot w (i.val,b) ∈ corners w := by
  let d : Leaf (localJoin w h) := ⟨_,fix⟩
  exact fixedLabels_point w h (B.profile w) d ▸ (fixedLabels w h (B.profile w) d).1.property

/-- At each original corner there is exactly one fixed port of each bit. -/
theorem fixed_each {a : Plane} (c : a ∈ corners w) (b : Bool) :
    ∃! i : F, localJoin w h (looseFlag w i b) = looseFlag w i b ∧ foot w (i.val,b) = a := by
  let g := fixedLabels w h (B.profile w)
  obtain ⟨⟨y,hy⟩,e⟩ := g.surjective (⟨a,c⟩,!b)
  obtain ⟨⟨i,t⟩,rfl⟩ := (looseFlags w).surjective y
  let x : Leaf (localJoin w h) := ⟨looseFlag w i t,hy⟩
  have et : (!t) = !b := (B.fixed_bit w h x).symm.trans (congrArg Prod.snd e)
  have ea : foot w (i.val,t) = a :=
    (fixedLabels_point w h (B.profile w) x).symm.trans
      (congrArg (fun z : ↥(corners w) × Bool => z.1.val) e)
  have tb : t = b := Bool.not_inj et
  subst t
  refine ⟨i,⟨hy,ea⟩,?_⟩
  rintro j ⟨hj,ej⟩
  let z : Leaf (localJoin w h) := ⟨looseFlag w j b,hj⟩
  have eq : z = x := g.injective ((show g z = (⟨a,c⟩,!b) from
    Prod.ext (Subtype.ext ((fixedLabels_point w h (B.profile w) z).trans ej))
      (B.fixed_bit w h z)).trans e.symm)
  exact congrArg (fun d => ((looseFlags w).symm d.val).1 : Leaf (localJoin w h) → F) eq

end Tiling

open LeafTreeSupport CornerDeletion
namespace Diagram
variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane} {f : K → RigidMotion}
variable (D : Diagram H G P Q f)

open LeafPairTransport LeafActualVD LeafVDComponent
variable {L : ℝ} (p : 0 < L)
local notation "N" => D.wiring p

def site (d : D.Intervals × Bool) := D.vertex (D.encode d).val
theorem wire_kind (d : D.Intervals × Bool) :
    (N).kind d.1 = D.side (D.site d) := by
  rw [D.wire_track]
  exact (D.site_side L _ _).symm

theorem site_join (d) : D.site ((N).join d) = D.site d := by
  rw [site,D.wire_join]
  exact Subtype.ext (J_vertex D.t D.s D.ht D.hs (D.encode d))

theorem fix₁ (i : Loose D.t) (b) :
    (N).join (.inl i,b) = (.inl i,b) ↔
    localJoin D.t D.ht (looseFlag D.t i b) = looseFlag D.t i b := by
  let g := unpackShores D.t D.s D.ht D.hs
  rw [← D.encode.injective.eq_iff,D.wire_join,← g.injective.eq_iff]
  change g (g.symm ((g (D.encode _)).map _ _)) = _ ↔ _
  rw [Equiv.apply_symm_apply]
  have eq : g (D.encode (.inl i,b)) = .inl (looseFlag D.t i b) := g.apply_symm_apply (.inl (looseFlag D.t i b))
  rw [eq]
  simp only [Sum.map_inl,Sum.inl.injEq]

theorem fix₂ (i : Loose D.s) (b) :
    (N).join (.inr i,b) = (.inr i,b) ↔
    localJoin D.s D.hs (looseFlag D.s i b) = looseFlag D.s i b := by
  let g := unpackShores D.t D.s D.ht D.hs
  rw [← D.encode.injective.eq_iff,D.wire_join,← g.injective.eq_iff]
  change g (g.symm ((g (D.encode _)).map _ _)) = _ ↔ _
  rw [Equiv.apply_symm_apply]
  have eq : g (D.encode (.inr i,b)) = .inr (looseFlag D.s i b) := g.apply_symm_apply (.inr (looseFlag D.s i b))
  rw [eq]
  simp only [Sum.map_inr,Sum.inr.injEq]

theorem site₁ (i : Loose D.t) (b) :
    (D.site (.inl i,b)).val = (false,foot D.t (i.val,b)) := rfl

theorem site₂ (i : Loose D.s) (b) :
    (D.site (.inr i,b)).val = (true,foot D.s (i.val,b)) := rfl

theorem fixed_at_corner (i : D.Intervals) (b : Bool)
    (fix : (N).join (i,b) = (i,b)) :
    D.site (i,b) ∈ D.leftSet ∨ D.site (i,b) ∈ D.rightSet := by
  cases i with
  | inl x =>
    exact .inl ((D.mem_left _).mpr ⟨rfl,D.left.fixed_corner D.t D.ht x b ((D.fix₁ p x b).mp fix)⟩)
  | inr x =>
    exact .inr ((D.mem_right _).mpr ⟨rfl,D.right.fixed_corner D.s D.hs x b ((D.fix₂ p x b).mp fix)⟩)

theorem two_ends (v : D.V) (hv : v ∈ D.leftSet ∨ v ∈ D.rightSet) (b : Bool) :
    ∃! i, (N).join (i,b) = (i,b) ∧ D.site (i,b) = v := by
  rw [D.mem_left,D.mem_right] at hv
  rcases hv with ⟨e,c⟩|⟨e,c⟩
  · obtain ⟨i,⟨fi,hi⟩,un⟩ := D.left.fixed_each D.t D.ht c b
    refine ⟨.inl i,⟨(D.fix₁ p i b).mpr fi,D.ext_vertex e.symm hi⟩,?_⟩
    rintro (j|j) ⟨fj,ej⟩
    · exact congrArg Sum.inl (un j ⟨(D.fix₁ p _ _).mp fj,congrArg D.point ej⟩)
    exact Bool.noConfusion ((show true = D.side v from congrArg D.side ej).trans e)
  obtain ⟨i,⟨fi,hi⟩,un⟩ := D.right.fixed_each D.s D.hs c b
  refine ⟨.inr i,⟨(D.fix₂ p i b).mpr fi,D.ext_vertex e.symm hi⟩,?_⟩
  rintro (j|j) ⟨fj,ej⟩
  · exact Bool.noConfusion ((show false = D.side v from congrArg D.side ej).trans e)
  exact congrArg Sum.inr (un j ⟨(D.fix₂ p _ _).mp fj,congrArg D.point ej⟩)

theorem mark_left (i : Loose D.t) : (N).mark (.inl i) ↔ ¬Fold D.t D.ht i.val := by
  rw [D.wire_track,tracks,(Track.inl _ _).mark]
  exact D.axes₁.mark_iff p D.left i

theorem mark_right (i : Loose D.s) : (N).mark (.inr i) ↔ ¬Fold D.s D.hs i.val := by
  rw [D.wire_track,tracks,(Track.inr _ _).mark]
  exact D.axes₂.mark_iff p D.right i

theorem actual_mark (i : D.Intervals) (hi : (N).mark i) : D.site (i,true) ∈ D.marks := by
  cases i with
  | inl x =>
    exact (D.mark₁ _ rfl).mpr (D.left.through_mark D.t D.ht ((D.mark_left p x).mp hi))
  | inr x =>
    exact (D.mark₂ _ rfl).mpr (D.right.through_mark D.s D.hs ((D.mark_right p x).mp hi))

theorem single_mark (v : D.V) (hv : v ∈ D.marks) :
    ∃! i, (N).mark i ∧ D.site (i,true) = v := by
  cases e : D.side v
  · obtain ⟨i,⟨fi,hi⟩,un⟩ := D.left.mark_through D.t D.ht ((D.mark₁ v e).mp hv)
    refine ⟨.inl i,⟨(D.mark_left p i).mpr fi,D.ext_vertex e.symm hi⟩,?_⟩
    rintro (j|j) ⟨fj,ej⟩
    · exact congrArg Sum.inl (un j ⟨(D.mark_left p _).mp fj,congrArg D.point ej⟩)
    exact Bool.noConfusion ((show true = D.side v from congrArg D.side ej).trans e)
  obtain ⟨i,⟨fi,hi⟩,un⟩ := D.right.mark_through D.s D.hs ((D.mark₂ v e).mp hv)
  refine ⟨.inr i,⟨(D.mark_right p i).mpr fi,D.ext_vertex e.symm hi⟩,?_⟩
  rintro (j|j) ⟨fj,ej⟩
  · exact Bool.noConfusion ((show false = D.side v from congrArg D.side ej).trans e)
  exact congrArg Sum.inr (un j ⟨(D.mark_right p _).mp fj,congrArg D.point ej⟩)

end Diagram

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/RimContact.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Site

/-! # Genuine shared points of the outside boundary

We count physical points, independently of a cyclic parametrization,
a subdivision and a labelling of the corners. Off the subdivision at
most two cells meet, including the exterior cell. At a shared point
the exterior fills the only omitted sector.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

/-- A point of the outer boundary belonging to at least two pieces. -/
def Joint {K : Type*} (H : Set Plane) (P : K → Set Plane) (p : Plane) : Prop :=
  p ∈ frontier H ∧ ∃ i j, i ≠ j ∧ p ∈ P i ∧ p ∈ P j


namespace Tiling
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
variable (B : Tiling H P) (w : Raw (withExterior H P))
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "X" => Corner w.data

variable {p : Plane}
include B

omit [Fintype K] in
theorem piece_subset (i : K) : P i ⊆ H :=
  Set.Subset.trans (Set.subset_iUnion P i) (subset_of_eq B.cover)

omit [Fintype K] in
theorem on_piece (hp : p ∈ frontier H) (i : K) (hi : p ∈ P i) :
    p ∈ frontier (P i) := by
  rw [(B.pieces i).1.isClosed.frontier_eq]
  exact ⟨hi,fun h => hp.2 (interior_mono (B.piece_subset i) h)⟩

theorem joint_vertex (joint : Joint H P p) : p ∈ w.vertices := by
  obtain ⟨hp,i,j,ne,hi,hj⟩ := joint
  by_contra h
  have he : p ∈ withExterior H P none :=
    (B.closed none).frontier_subset (by rwa [Secant.outside_frontier B.host])
  have bad := B.two_owners w p h
    (some i) (some j) none (fun e => ne (Option.some.inj e)) hi hj he
  simp at bad

theorem exterior_sector (hp : p ∈ frontier H) (hv : p ∈ w.vertices) :
    ∃ d : Fiber D p, d.val.1 = none := by
  obtain ⟨d,e,h⟩ := CellIncidence.incident_owner D w.vertices w.boundary w.exactParams w.vertex_mem
    none p hv (by rwa [Secant.outside_frontier B.host])
  exact ⟨⟨_,h⟩,e⟩

theorem owner_sector (hp : p ∈ frontier H) (hv : p ∈ w.vertices) (i : K) (hi : p ∈ P i) :
    ∃ d : Fiber D p, d.val.1 = some i := by
  obtain ⟨d,e,h⟩ := CellIncidence.incident_owner D w.vertices w.boundary w.exactParams w.vertex_mem
    (some i) p hv (B.on_piece hp i hi)
  exact ⟨⟨_,h⟩,e⟩

theorem joint_active (joint : Joint H P p) : Active w p := by
  have hv := B.joint_vertex w joint
  obtain ⟨hp,i,j,n,hi,hj⟩ := joint
  obtain ⟨a,ha⟩ := B.exterior_sector w hp hv
  obtain ⟨b,hb⟩ := B.owner_sector w hp hv i hi
  obtain ⟨c,hc⟩ := B.owner_sector w hp hv j hj
  have three : 2 < Fintype.card (Fiber D p) := by
    rw [← Finset.card_univ]
    exact Finset.two_lt_card_iff.mpr ⟨a,b,c,Finset.mem_univ _,Finset.mem_univ _,
      Finset.mem_univ _,by rintro rfl; simp [ha] at hb,by rintro rfl; simp [ha] at hc,
      by rintro rfl; exact n (Option.some.inj (hb.symm.trans hc))⟩
  exact not_not.mp (fun no => three.ne (B.inactive_degree w hv no).symm)

theorem only_exterior (hp : p ∈ frontier H) (act : Active w p) {d : Fiber D p}
    (om : d ∈ omitted w p) : d.val.1 = none := by
  obtain ⟨a,ha⟩ := B.exterior_sector w hp (active_vertex w act)
  have m : a ∈ omitted w p :=
    Finset.mem_compl.mpr (fun c => ((sector_mem w a).mp c).1 ha)
  rw [Finset.card_le_one.mp (B.omitted_unique w act) _ om _ m,ha]

include w in
theorem joint_true (joint : Joint H P p) (i : K) (hi : p ∈ P i) :
    trueCorner (P i) p := by
  obtain ⟨d,hd⟩ := B.owner_sector w joint.1 (B.joint_vertex w joint) i hi
  have mem : d ∈ trueSectors D p := by
    by_contra no
    have := B.only_exterior w joint.1 (B.joint_active w joint) (Finset.mem_compl.mpr no)
    simp [hd] at this
  have true' := ((sector_mem w d).mp mem).2
  rw [EndpointGeometry.IsCorner,hd,d.property] at true'
  exact true'

theorem exterior_mark (hp : p ∈ frontier H) (act : Active w p)
    (notCorner : p ∉ corners w) : Mark w p := by
  obtain ⟨a,ha⟩ := B.exterior_sector w hp (active_vertex w act)
  exact (B.mark_iff w act).mpr ⟨a,fun t =>
    notCorner (a.property ▸ ((B.profile w).stop _ ha).mp t)⟩

end Tiling

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/SectorCycle.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.RowGraph.FanTree
-- import hoisted: import PolygonDissection.Research.RowGraph.Site

/-! # The cycle of sectors at an actual vertex

The raw rotation contains the flat subdivision sectors. Skipping them
preserves a single cycle on the true corners, including an exterior
corner when present.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation
open LeafRealPieces Equiv Equiv.Perm
variable {K : Type*} [Fintype K] {Q : Option K → Set Plane} (w : Raw Q) (h : RayUnique w)
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "X" => Corner w.data
local notation "σ" => sectorPerm w h


theorem sector_cycle (x y : X) :
    (σ).SameCycle x y ↔ w.data.start x.val = w.data.start y.val := by
  constructor
  · exact cycle_constant (fun a : X => w.data.start a.val) (next_start w h) («σ» := sectorPerm w h)
  intro eq
  have walk (n : ℕ) : ∃ z : X, (σ).SameCycle x z ∧
      (w.data.rho^[n] x.val = z.val ∨
      (w.data.rho^[n] x.val = w.data.rho z.val ∧ ¬ IsCorner w (w.data.rho z.val))) := by
    induction n with
    | zero => exact ⟨x,.rfl,.inl rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨z,xz,hz|⟨hz,hf⟩⟩ := ih
      · rw [hz]
        by_cases c : IsCorner w (w.data.rho z.val)
        · refine ⟨_,xz.apply_right,.inl ?_⟩
          change _ = (nextSector w h z).val
          rw [nextSector,dif_pos c]
        exact ⟨z,xz,.inr ⟨rfl,c⟩⟩
      · refine ⟨_,xz.apply_right,.inl ?_⟩
        change _ = (nextSector w h z).val
        rw [hz,nextSector,dif_neg hf]
  obtain ⟨n,hn⟩ := w.rotation _ _ eq
  obtain ⟨z,xz,hz|⟨hz,hf⟩⟩ := walk n
  · exact (Subtype.ext (hz.symm.trans hn) : z = y) ▸ xz
  exact (hf ((hn.symm.trans hz) ▸ y.property)).elim

theorem arm_foot (x : X) (b : Bool) : foot w (fromCorner w x b) = w.data.start x.val := by
  rw [← corner_foot,fromCorner,Equiv.apply_symm_apply]

theorem arm_owner (x : X) (b : Bool) : w.edges.owner (fromCorner w x b).1 = x.val.1 := by
  rw [← corner_owner,fromCorner,Equiv.apply_symm_apply]

theorem arm_join (x : X) :
    fullJoin w h (fromCorner w x false) = fromCorner w (σ x) true := by
  rw [fullJoin,fromCorner,Equiv.apply_symm_apply]
  rfl

/-- Constancy on the whole fan when, apart from one owner, both arms
of every sector at the point already agree. -/
theorem fan_constant {B : Type*} (c : Flag w → B) (stable : ∀ d, c (fullJoin w h d) = c d)
    {p : Plane} {k : Option K}
    (one : ∀ i : X, w.data.start i.val = p →
      c (fromCorner w i true) ≠ c (fromCorner w i false) → i.val.1 = k)
    {d e : Flag w} (hd : foot w d = p) (he : foot w e = p) : c d = c e := by
  let val (x : X) := c (fromCorner w x true)
  have step (x : X) : val (σ x) = c (fromCorner w x false) := by
    rw [← stable (fromCorner w x false),arm_join]
  have uniform (x y : X) (hx : w.data.start x.val = p) (hy : w.data.start y.val = p) :
      val x = val y := by
    apply cyclic_constant (sectorPerm w h) val ((sector_cycle w h x y).mpr (hx.trans hy.symm))
    intro i j xi xj ni nj
    rw [step] at ni nj
    have hi := ((sector_cycle w h x i).mp xi).symm.trans hx
    have hj := ((sector_cycle w h x j).mp xj).symm.trans hx
    exact Subtype.ext (LeafRawBridge.raw_owner_start_injective D _ _
      ((one i hi ni).trans (one j hj nj).symm) (hi.trans hj.symm))
  have on_arm (a : Flag w) (ha : foot w a = p) : ∃ z : X, w.data.start z.val = p ∧ c a = val z := by
    obtain ⟨⟨x,b⟩,rfl⟩ := (atCorner w).symm.surjective a
    change foot w (fromCorner w x b) = p at ha
    rw [arm_foot] at ha
    cases b
    · exact ⟨_,(next_start w h x).trans ha,(step x).symm⟩
    exact ⟨x,ha,rfl⟩
  obtain ⟨x,hx,eq⟩ := on_arm d hd
  obtain ⟨y,hy,ey⟩ := on_arm e he
  exact eq.trans ((uniform x y hx hy).trans ey.symm)

abbrev RealFlag := Piece w × Bool
abbrev rawFlag (a : RealFlag w) : Flag w := (a.1.val,a.2)
abbrev takeReal (d : Flag w) (hd : ¬Exterior w d) : RealFlag w := (realEdge w hd,d.2)
abbrev realFree (d : Free w) : RealFlag w := takeReal w d.val d.property.1

theorem across_exterior {d : Flag w} (hd : Exterior w d) : ¬ Exterior w (fullJoin w h d) :=
  fun e => fullJoin_owner_ne w h _ (Eq.trans e (Eq.symm hd))

def cap (d : Flag w) : RealFlag w :=
  if ext : Exterior w d then takeReal w _ (across_exterior w h ext) else takeReal w d ext

theorem cap_real {d : Flag w} (hd : ¬Exterior w d) : cap w h d = takeReal w d hd :=
  dif_neg hd

theorem cap_out {d : Flag w} (hd : Exterior w d) :
    ∃ a : Free w, cap w h d = realFree w a ∧ localJoin w h a = a ∧ foot w a.val = foot w d := by
  have f := across_exterior w h hd
  let a : Free w := ⟨fullJoin w h d, f, fun e => ((exact_iff w h d).mp e).1 hd⟩
  refine ⟨a,dif_pos hd,(fixed_iff w h a).mpr ?_,fullJoin_foot w h d⟩
  change Exterior w (fullJoin w h (fullJoin w h d))
  rwa [fullJoin_involutive]
variable {B : Type*} (g : RealFlag w → B)
variable (pairs : ∀ x y : Piece w, reverseEnds w x.val y.val → ∀ b, g (x,b) = g (y,!b))
variable (link : ∀ a : Free w, g (realFree w (localJoin w h a)) = g (realFree w a))
variable (caps : ∀ a b : Free w, localJoin w h a = a → localJoin w h b = b →
  foot w a.val = foot w b.val → g (realFree w a) = g (realFree w b))

include pairs link in
theorem cap_stable (d : Flag w) : g (cap w h (fullJoin w h d)) = g (cap w h d) := by
  by_cases ext : Exterior w d
  · rw [cap_real w h (across_exterior w h ext),cap,dif_pos ext]
  by_cases ext' : Exterior w (fullJoin w h d)
  · have eq : cap w h (fullJoin w h d) = takeReal w _ (across_exterior w h ext') := dif_pos ext'
    rw [eq]
    have t := cap_real w h (across_exterior w h ext')
    rw [← t,fullJoin_involutive]
  rw [cap_real w h ext,cap_real w h ext']
  by_cases ex : Exact w d
  · obtain ⟨_,y,hy,r⟩ := ex
    rcases d with ⟨x,b⟩
    have eq : takeReal w _ ext' = (realEdge w hy,!b) := by
      apply Prod.ext
      · apply Subtype.ext
        exact congrArg Prod.fst (fullJoin_exact w h r b)
      exact congrArg (fun a : Flag w => a.2) (fullJoin_exact w h r b)
    rw [eq]
    exact (pairs _ _ r b).symm
  let a : Free w := ⟨d,ext,ex⟩
  have eq : realFree w (localJoin w h a) = takeReal w _ ext' := by
    simp only [localJoin,a,dif_neg ext']
  rw [← eq]
  exact link a

include pairs link caps in
theorem real_fan_constant {p : Plane} {k : Option K}
    (one : ∀ a b : RealFlag w, foot w (rawFlag w a) = p → foot w (rawFlag w b) = p →
      w.edges.owner a.1.val = w.edges.owner b.1.val → g a ≠ g b → w.edges.owner a.1.val = k)
    {a b : RealFlag w} (ha : foot w (rawFlag w a) = p) (hb : foot w (rawFlag w b) = p) :
    g a = g b := by
  have eq (d : RealFlag w) : cap w h (rawFlag w d) = d := cap_real w h (d := rawFlag w d) (real_ne w d.1)
  suffices g (cap w h (rawFlag w a)) = g (cap w h (rawFlag w b)) by rwa [eq,eq] at this
  refine fan_constant w h (fun d => g (cap w h d)) (cap_stable w h g pairs link)
    (k := k) ?_ ha hb
  intro i hi change'
  try dsimp only at change'
  have hf (b : Bool) := (arm_foot w i b).trans hi
  by_cases ext : i.val.1 = none
  · have outside (b : Bool) : Exterior w (fromCorner w i b) := (arm_owner w i b).trans ext
    obtain ⟨d,hd,fd,ed⟩ := cap_out w h (outside true)
    obtain ⟨e,he,fe,ee⟩ := cap_out w h (outside false)
    exfalso
    apply change'
    rw [hd,he]
    exact caps d e fd fe ((ed.trans (hf true)).trans (ee.trans (hf false)).symm)
  have real (b : Bool) : ¬Exterior w (fromCorner w i b) :=
    fun t => ext ((arm_owner w i b).symm.trans t)
  rw [cap_real w h (real true),cap_real w h (real false)] at change'
  exact (arm_owner w i true).symm.trans (one (takeReal w _ (real true)) (takeReal w _ (real false))
    (hf true) (hf false) ((arm_owner w i true).trans (arm_owner w i false).symm) change')

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/Barrier.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.RimContact
-- import hoisted: import PolygonDissection.Research.Filling.Domains

/-! # A barrier in a three-piece tiling

A continuous scalar function whose zeros cannot be interior to any
piece separates the strictly positive and strictly negative parts of
the outer rim by connectedness of the interior.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

namespace Tiling
variable {K : Type*} {H : Set Plane} {P : K → Set Plane} (B : Tiling H P)
    {g : Plane → ℝ}
open SimplePolygonLocal

theorem sign_on_boundary (h : SimplePolygon H) (ct : Continuous g)
    (avoid : ∀ x ∈ interior H, g x ≠ 0) {x y : Plane}
    (u : x ∈ frontier H) (v : y ∈ frontier H) (a : g x < 0) (b : 0 < g y) : False := by
  let S := insert x (insert y (interior H))
  have sub : S ⊆ closure (interior H) := by
    rw [Secant.simple_regular _ h]
    exact insert_subset (h.1.isClosed.frontier_subset u)
      (insert_subset (h.1.isClosed.frontier_subset v) interior_subset)
  have con := (Filling.inside h).2.subset_closure (t := S)
    ((subset_insert _ _).trans (subset_insert _ _)) sub
  obtain ⟨z,hz,e⟩ := con.intermediate_value (show x ∈ S by simp [S])
    (show y ∈ S by simp [S]) ct.continuousOn (show (0:ℝ) ∈ Icc (g x) (g y) from ⟨a.le,b.le⟩)
  rcases hz with rfl|rfl|k
  · exact a.ne e
  · exact b.ne' e
  exact avoid z k e

include B
theorem avoid_boundary {j : K} {x : Plane} (edge : x ∈ frontier (P j)) (i : K) :
    x ∉ interior (P i) := by
  rcases eq_or_ne j i with rfl|ne
  · exact edge.2
  have d := (B.disjoint ne).closure_left isOpen_interior
  rw [Secant.simple_regular _ (B.pieces j)] at d
  exact Set.disjoint_left.mp d ((B.pieces j).1.isClosed.frontier_subset edge)

theorem sign_separation {j : K} (ct : Continuous g)
    (wall : ∀ p ∈ H, g p = 0 → p ∈ frontier (P j)) {i k : K} {x y}
    (mx : x ∈ frontier H) (my : y ∈ frontier H) (hx : g x < 0) (hy : 0 < g y)
    (u : x ∈ P i) (v : y ∈ P k) : i ≠ k := by
  rintro rfl
  exact sign_on_boundary (B.pieces i) ct (fun t h ht =>
    B.avoid_boundary (wall t (B.piece_subset i (interior_subset h)) ht) i h)
    (B.on_piece mx i u) (B.on_piece my i v) hx hy

theorem one_half [Fintype K] (three : Fintype.card K = 3) {j : K} (ct : Continuous g)
    (wall : ∀ p ∈ H, g p = 0 → p ∈ frontier (P j)) :
    (∃ i, ∀ p ∈ frontier H, g p < 0 → p ∈ P i) ∨
    (∃ i, ∀ p ∈ frontier H, 0 < g p → p ∈ P i) := by
  have get {R : Plane → Prop} (no : ∀ i, ∃ p ∈ frontier H, R p ∧ p ∉ P i) :
      ∃ a b : K, a ≠ b ∧ ∀ i ∈ ({a,b} : Finset K), ∃ x ∈ frontier H, R x ∧ x ∈ P i := by
    have owner {p} (h : p ∈ frontier H) : ∃ i, p ∈ P i := by
      have m := B.host.1.isClosed.frontier_subset h
      rw [← B.cover] at m
      exact mem_iUnion.mp m
    haveI : Nonempty K := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x,hx,h,_⟩ := no (Classical.arbitrary K)
    obtain ⟨a,u⟩ := owner hx
    obtain ⟨y,hy,k,n⟩ := no a
    obtain ⟨b,v⟩ := owner hy
    refine ⟨a,b,by rintro rfl; contradiction,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro _ (rfl|rfl)
    · exact ⟨x,hx,h,u⟩
    exact ⟨y,hy,k,v⟩
  by_contra! h
  obtain ⟨a,b,e,p⟩ := get (R := fun x => g x < 0) h.1
  obtain ⟨c,d,f,q⟩ := get (R := fun x => 0 < g x) h.2
  have dis : Disjoint ({a,b} : Finset K) {c,d} := by
    apply Finset.disjoint_left.mpr
    intro i hi hu
    obtain ⟨x,hx,r,u⟩ := p i hi
    obtain ⟨y,hy,s,v⟩ := q i hu
    exact B.sign_separation ct wall hx hy r s u v rfl
  have n := Finset.card_le_univ (({a,b} : Finset K) ∪ {c,d})
  rw [Finset.card_union_of_disjoint dis] at n
  simp [e,f,three] at n

end Tiling

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/OuterOwners.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.RimContact

/-! # The actual cyclic word of boundary owners

Every side of the exterior face in the common subdivision has a
unique twin. Its owner is a piece. The two names adjacent to a
vertex differ exactly at the physical joints. No generic-position
hypothesis on the pieces is needed.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

namespace Tiling
open CellFaceOrder
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
variable (B : Tiling H P) (w : Raw (withExterior H P))
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "U" => FaceCell (w.s none)
local notation "σ" => w.data.face none

def outsideCell (d : U) : O := ⟨none,d⟩

def start (d : U) := w.data.start (outsideCell w d)

theorem cells (i : Option K) : Nonempty (FaceCell (w.s i)) :=
  CellIncidence.face_nonempty D w.vertices w.size w.boundary w.exactParams w.vertex_mem i

theorem owner_exists (d : U) :
    ∃ i : K, (w.data.twin (outsideCell w d)).1 = some i :=
  Option.ne_none_iff_exists'.mp (w.data.twin_other (outsideCell w d))

def owner (d : U) : K := (owner_exists w d).choose

theorem owner_eq (d : U) : (w.data.twin (outsideCell w d)).1 = some (owner w d) :=
  (owner_exists w d).choose_spec

theorem start_inj : Function.Injective (start w) :=
  w.data.start_injective none

theorem advance_point (d : U) : start w (σ d) = w.data.finish (outsideCell w d) :=
  w.data.phi_endpoint (outsideCell w d)

theorem adjacent_owner (d : U) :
    (w.data.rho (outsideCell w (σ d))).1 = some (owner w (σ d)) := owner_eq w _

theorem same_two (d : U) (e : owner w d = owner w (σ d)) :
    w.data.rho (outsideCell w (σ d)) = w.data.twin (outsideCell w d) := by
  apply LeafRawBridge.raw_owner_start_injective D
  · rw [adjacent_owner,owner_eq,e]
  rw [w.data.rho_start]
  exact (advance_point w d).trans (w.data.twin_reverse _).1.symm

theorem rotation_pair (d : U) (e : owner w d = owner w (σ d)) (a : O)
    (ha : w.data.start a = start w (σ d)) :
    a = outsideCell w (σ d) ∨ a = w.data.twin (outsideCell w d) := by
  have turn : w.data.rho (w.data.twin (outsideCell w d)) = outsideCell w (σ d) := by
    change w.data.phi (w.data.twin (w.data.twin _)) = _
    rw [w.data.twin_involutive]
    rfl
  obtain ⟨m,hm⟩ := w.rotation (outsideCell w (σ d)) a ha.symm
  rw [← hm]
  clear ha hm
  induction m with
  | zero => exact .inl rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with l|r
    · exact .inr (by rw [l,same_two w d e])
    exact .inl (by rw [r,turn])

include B

theorem start_rim (d : U) : start w d ∈ frontier H := by
  rw [← Secant.outside_frontier (P := P) B.host]
  exact w.start_frontier (outsideCell w d)

theorem owner_mem (d : U) :
    start w d ∈ P (owner w d) ∧ start w (σ d) ∈ P (owner w d) := by
  let a := w.data.twin (outsideCell w d)
  have e : a.1 = some (owner w d) := owner_eq w d
  have he : (w.data.phi a).1 = some (owner w d) := e
  have h₁ := w.start_frontier (w.data.phi a)
  have h₂ := w.start_frontier a
  rw [he,w.data.phi_endpoint] at h₁
  rw [e] at h₂
  rw [show w.data.finish a = start w d from (w.data.twin_reverse (outsideCell w d)).2] at h₁
  rw [show w.data.start a = start w (σ d) from
    (w.data.twin_reverse (outsideCell w d)).1.trans (advance_point w d).symm] at h₂
  exact ⟨(B.pieces _).1.isClosed.frontier_subset h₁,(B.pieces _).1.isClosed.frontier_subset h₂⟩

theorem joint_iff (d : U) :
    Joint H P (start w (σ d)) ↔ owner w d ≠ owner w (σ d) := by
  refine ⟨?_,fun ne => ⟨B.start_rim w _,_,_,ne,(B.owner_mem w d).2,(B.owner_mem w _).1⟩⟩
  intro j eq
  have one (i : K) (hi : start w (σ d) ∈ P i) : i = owner w d := by
    obtain ⟨a,ha⟩ := B.owner_sector w j.1 (B.joint_vertex w j) i hi
    rcases rotation_pair w d eq a.val a.property with h|h
    · rw [h] at ha
      contradiction
    rw [h,owner_eq] at ha
    exact (Option.some.inj ha).symm
  obtain ⟨i,l,ne,hi,hl⟩ := j.2
  exact ne ((one i hi).trans (one l hl).symm)

theorem starts_cover {z : Plane} (hv : z ∈ w.vertices) (hp : z ∈ frontier H) :
    ∃ d, start w d = z := by
  obtain ⟨⟨⟨i,d⟩,h⟩,e⟩ := B.exterior_sector w hp hv
  change i = none at e
  subst i
  exact ⟨d,h⟩

end Tiling

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/TreeCircuit.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.SectorCycle
-- import hoisted: import PolygonDissection.LeafRibbonColors

/-! # A single local circuit in each actual vertex tree

Fill the two fixed ports at each original corner. Extend colours of
free ports through exact pairs, keeping the owner and the endpoint bit.
There is only one colour on any tree component. We use the universal
property of the quotient by the three kinds of links.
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
open LeafRibbonColors LeafVDComponent

theorem own_edge {d e : D.Slots} (site : D.vertex d = D.vertex e)
    (own : (D.edge d).val.1 = (D.edge e).val.1) : D.edge d = D.edge e := by
  have point : slotVertex D.T D.S d = slotVertex D.T D.S e := congrArg Subtype.val site
  have side : LeafGeometricPairing.placement d.1 = LeafGeometricPairing.placement e.1 :=
    congrArg Prod.fst point
  rw [slotVertex_label _ _ f,slotVertex_label _ _ f,side] at point
  change endVertex f (D.edge d).val _ = endVertex f (D.edge e).val _ at point
  apply Subtype.ext
  refine Prod.ext own ?_
  cases h : LeafGeometricPairing.placement e.1
  · rw [h] at point
    have p := congrArg Prod.snd point
    exact p
  rw [h] at point
  have hpos : (f (D.edge d).val.1).toEquiv (D.edge d).val.2 =
      (f (D.edge e).val.1).toEquiv (D.edge e).val.2 := congrArg Prod.snd point
  rw [own] at hpos
  exact (f _).toEquiv.injective hpos

theorem true_reverse {i j} (e : Opp D.t D.s i j) (b : Bool) :
    D.coincident (i,b) = (j,!b) := by
  have eq : D.cutEdge i = j := overlap_of_opposite _ _ _
    (EndpointGeometry.opposite_unique _ _ D.ht D.hs) e
  have hn : i ≠ j := opposite_ne _ _ _ (fun a => by
    cases a with
    | inl x => exact (D.T.edge x).1
    | inr x => exact (D.S.edge x).1) e
  change lift D.cutEdge (exactReverse D.cutEdge) (i,b) = _
  cases b <;> simp [lift,exactReverse,eq,Ne.symm hn]

variable {B : Type*} (g : D.Slots → B)
variable (pairs : ∀ d, g (D.coincident d) = g d)
variable (turn : ∀ a : D.Ports, g (D.localLink a).val = g a.val)
variable (caps : ∀ a b : D.Ports, D.localLink a = a → D.localLink b = b →
    D.vertex a.val = D.vertex b.val → g a.val = g b.val)

include pairs turn caps in
private theorem shore_constant {R : Option K → Set Plane} (w : Raw R) (h : RayUnique w)
    (ι : Piece w → Piece D.t ⊕ Piece D.s) (β : Bool)
    (pack : Free w → D.Ports)
    (project : ∀ a, (pack a).val = (ι (realFree w a).1,a.val.2))
    (local_eq : ∀ a, D.localLink (pack a) = pack (localJoin w h a))
    (opp : ∀ a b, reverseEnds w a.val b.val → Opp D.t D.s (ι a) (ι b))
    (own : ∀ (a : Piece w) b, w.edges.owner a.val = some (D.edge (ι a,b)).val.1)
    (pos : ∀ (a : Piece w) b, (D.vertex (ι a,b)).val = (β,foot w (a.val,b)))
    (x y : RealFlag w)
    (hy : D.vertex (ι y.1,y.2) = D.vertex (ι x.1,x.2))
    (unique : ∀ e, D.vertex e = D.vertex (ι x.1,x.2) → SplitAt D.vertex D.edge g e →
      D.edge e = D.edge (ι x.1,x.2)) : g (ι y.1,y.2) = g (ι x.1,x.2) := by
  let up (a : RealFlag w) : D.Slots := (ι a.1,a.2)
  have packed (a) : up (realFree w a) = (pack a).val := (project a).symm
  have loc (a : RealFlag w) : (D.vertex (up a)).val = (β,foot w (rawFlag w a)) := pos _ _
  have same_site {a b} (eq : foot w (rawFlag w a) = foot w (rawFlag w b)) :
      D.vertex (up a) = D.vertex (up b) := Subtype.ext (by rw [loc,loc,eq])
  have at_y : foot w (rawFlag w y) = foot w (rawFlag w x) :=
    congrArg Prod.snd ((loc y).symm.trans ((congrArg Subtype.val hy).trans (loc x)))
  refine real_fan_constant w h (g ∘ up) ?_ ?_ ?_ (k := some (D.edge (up x)).val.1) ?_ at_y rfl
  · intro a b r i
    exact ((pairs _).symm.trans (congrArg g (D.true_reverse (opp a b r) i)))
  · intro a
    simp only [Function.comp_apply,packed,← local_eq,turn]
  · intro a b fa fb e
    have s := same_site (a := realFree w a) (b := realFree w b) e
    simp only [Function.comp_apply,packed] at s ⊢
    exact caps _ _ (by rw [local_eq,fa]) (by rw [local_eq,fb]) s
  intro a b ha hb eq ne
  have own' (d : RealFlag w) : w.edges.owner d.1.val = some (D.edge (up d)).val.1 := own _ _
  rw [own',own'] at eq
  have sa := same_site ha
  have sb := same_site hb
  have edge := D.own_edge (sb.trans sa.symm) (Option.some.inj eq.symm)
  have e := unique (up a) sa ⟨up b,sb.trans sa.symm,edge,Ne.symm ne⟩
  rw [own',e]

include pairs turn caps in
theorem physical_rule : FanRule D.vertex D.edge g := by
  let u := unpackShores D.t D.s D.ht D.hs
  have link (a) : D.localLink (u.symm a) =
      u.symm (a.map (localJoin D.t D.ht) (localJoin D.s D.hs)) := by
    change u.symm ((u (u.symm a)).map _ _) = _
    rw [u.apply_symm_apply]
  rintro ⟨x|x,b⟩ unique ⟨y|y,c⟩ same
  · exact D.shore_constant g pairs turn caps D.t D.ht Sum.inl false
      (fun a => u.symm (.inl a)) (fun _ => rfl) (fun a => link (.inl a))
      (fun _ _ h => ⟨rfl,h⟩) (fun a _ => realOwner_spec D.t.edges Option.some a)
      (fun _ _ => rfl) (x,b) (y,c) same unique
  · exact Bool.noConfusion (show true = false from congrArg D.side same)
  · exact Bool.noConfusion (show false = true from congrArg D.side same)
  exact D.shore_constant g pairs turn caps D.s D.hs Sum.inr true
    (fun a => u.symm (.inr a)) (fun _ => rfl) (fun a => link (.inr a))
    (fun _ _ h => ⟨rfl,h⟩) (fun a _ => realOwner_spec D.s.edges Option.some a)
    (fun _ _ => rfl) (x,b) (y,c) same unique

theorem edge_onto : Function.Surjective D.edge := by
  rintro ⟨_,d,rfl⟩
  exact ⟨d,rfl⟩

theorem edge_ne (e : D.E) : D.source e ≠ D.target e :=
  fun t => Bool.noConfusion (show false = true from congrArg D.side t)

include pairs turn caps in
/-- At an actual vertex tree the completed fan has just one circuit,
including the flags of the cancelled pairs. -/
theorem tree_flags (iso : ∀ d, g (D.congruent d) = g d)
    {r : D.V} (tree : rank D.source D.target r = 0)
    {x y : D.Slots} (hx : Connected D.source D.target r (D.vertex x))
    (hy : Connected D.source D.target r (D.vertex y)) : g x = g y :=
  tree_constant D.source D.target D.vertex D.edge D.congruent D.edge_onto
    (C_ends _ _ _ D.move) (fun d => Subtype.ext (Cs_label _ _ _ D.move d))
    D.edge_ne g iso (D.physical_rule g pairs turn caps) tree hx hy

/-- Any colouring respecting the path pairing, local joins and caps
is constant at all free ports over a tree in the vertex diagram. -/
theorem tree_monochrome (col : D.Ports → B)
    (pair : ∀ a, col (D.matePort a) = col a)
    (link : ∀ a, col (D.localLink a) = col a)
    (fixed : ∀ a b, D.localLink a = a → D.localLink b = b →
      D.vertex a.val = D.vertex b.val → col a = col b)
    {r : D.V} (tree : rank D.source D.target r = 0)
    {x y : D.Ports} (hx : Connected D.source D.target r (D.vertex x.val))
    (hy : Connected D.source D.target r (D.vertex y.val)) : col x = col y := by
  let G := paint D.congruent D.coincident col (col x)
  have atPort (a : D.Ports) : G a.val = col a :=
    at_leaf_of_reach _ _ D.congruent_inv D.coincident_inv D.unique col _ pair _ a .refl
  have inv {d e} (r : Reach D.congruent D.coincident d e) : G d = G e :=
    LeafRibbonColors.invariant _ _ D.congruent_inv D.coincident_inv D.unique col _ pair r
  rw [← atPort x,← atPort y]
  refine D.tree_flags G (fun d => (inv (.single (.inr rfl))).symm) ?_ ?_
    (fun d => (inv (.single (.inl rfl))).symm) tree hx hy
  · intro a
    rw [atPort,atPort,link]
  intro a b ha hb eq
  rw [atPort,atPort,fixed _ _ ha hb eq]

end Diagram

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/Cluster.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.ClassPartition
-- import hoisted: import PolygonDissection.Research.RowGraph.TreeCircuit
-- import hoisted: import PolygonDissection.Research.RowGraph.Angle

/-! # From cut classes to vertex components

Group the path statistics by the component of the *physical* site.
Every original corner contributes exactly two visits of the right
kind, every straight site exactly one mark.
-/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport
open scoped Classical BigOperators
noncomputable section

open Finset

theorem count_fibre {X Y V : Type*} [Fintype X] (f : X → Y) (y : Y)
    (r : X → Prop) [DecidablePred r] (g : X → V) (S : Finset V)
    (into : ∀ x, f x = y → r x → g x ∈ S)
    (each : ∀ v ∈ S, ∃! x, f x = y ∧ r x ∧ g x = v) :
    fibre f (fun x => if r x then 1 else 0) y = S.card := by
  rw [fibre,sum_boole,Nat.cast_id]
  apply card_bij (fun x _ => g x)
  · exact fun x hx => into x (mem_filter.mp (mem_filter.mp hx).1).2 (mem_filter.mp hx).2
  · intro x hx u hu e
    apply (each (g x) (into x (mem_filter.mp (mem_filter.mp hx).1).2 (mem_filter.mp hx).2)).unique
    · exact ⟨(mem_filter.mp (mem_filter.mp hx).1).2,(mem_filter.mp hx).2,rfl⟩
    exact ⟨(mem_filter.mp (mem_filter.mp hu).1).2,(mem_filter.mp hu).2,e.symm⟩
  intro v hv
  obtain ⟨x,⟨h,r',e⟩,_⟩ := each v hv
  exact ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,r'⟩,e⟩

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

open LeafPairTransport LeafActualVD LeafVDComponent
variable {L : ℝ} (p : 0 < L)
local notation "N" => D.wiring p
local notation "F" => Cut.Class (Wiring.cut (D.wiring p))
open Finset

abbrev Cluster := ↥(components D.source D.target univ)
def cluster (x : D.V) : D.Cluster := ⟨component D.source D.target x,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩

theorem cluster_onto : Function.Surjective D.cluster := by
  rintro ⟨C,hC⟩
  obtain ⟨x,_,rfl⟩ := mem_image.mp hC
  exact ⟨x,rfl⟩

theorem cluster_iff (x : D.V) (C : D.Cluster) : D.cluster x = C ↔ x ∈ C.val := by
  obtain ⟨r,rfl⟩ := D.cluster_onto C
  rw [Subtype.ext_iff]
  exact (component_eq_iff D.source D.target r x).trans (mem_component _ _ _ _).symm

theorem cluster_edge (e) : D.cluster (D.source e) = D.cluster (D.target e) :=
  Subtype.ext ((component_eq_iff _ _ _ _).mpr (.single ⟨e,.inr ⟨rfl,rfl⟩⟩))

theorem cluster_closed (C : D.Cluster) (e) : D.source e ∈ C.val ↔ D.target e ∈ C.val := by
  rw [← D.cluster_iff,← D.cluster_iff,D.cluster_edge]

theorem cluster_congruent (d) : D.cluster (D.vertex (D.congruent d)) = D.cluster (D.vertex d) := by
  rcases C_ends _ _ _ D.move d with ⟨s,t⟩|⟨s,t⟩
  · exact (congrArg D.cluster t).trans ((D.cluster_edge _).symm.trans (congrArg D.cluster s).symm)
  exact (congrArg D.cluster t).trans ((D.cluster_edge _).trans (congrArg D.cluster s).symm)

theorem cluster_reach {x y : D.Slots} (r : Reach D.congruent D.coincident x y) :
    D.cluster (D.vertex y) = D.cluster (D.vertex x) :=
  reach_invariant _ _ (D.cluster ∘ D.vertex) D.cluster_congruent
    (fun _ => congrArg D.cluster (I_vertex D.T D.S _)) r

/-- Both levels of transport, before and after the cancellation of
whole overlaps, preserve the same vertex component. -/
theorem home_move (d) : D.cluster (D.site ((N).move d)) = D.cluster (D.site d) := by
  rw [site,D.wire_move]
  exact D.cluster_reach (partner_spec _ _ D.unique _).2

theorem home_constant {d e} (eq : (N).cut.cls d = (N).cut.cls e) :
    D.cluster (D.site d) = D.cluster (D.site e) :=
  (reach_invariant _ _ (D.cluster ∘ D.site) (D.home_move p)
    (fun x => congrArg D.cluster (D.site_join p x)) (((N).cut.cls_eq d e).mp eq)).symm

def tag : F → D.Cluster :=
  Quotient.lift (fun d => D.cluster (D.site d))
    (fun _ _ e => D.home_constant p ((Cut.cls_eq _ _ _).mpr e))

theorem tag_eq (d) (C : D.Cluster) : D.tag p ((N).cut.cls d) = C ↔ D.site d ∈ C.val :=
  D.cluster_iff _ _

def atCluster (C : D.Cluster) (g : WalkData → ℕ) :=
  fibre (D.tag p) (fun c => g ((N).record c)) C

theorem sum_clusters (g) : ∑ C, D.atCluster p C g = (N).tally g := sum_fibre _ _

theorem site_marks (C : D.Cluster) :
    D.atCluster p C WalkData.marks = (C.val ∩ D.marks).card := by
  unfold atCluster
  simp only [Wiring.record,fibre_comp]
  apply count_fibre _ _ _ (fun i => D.site (i,true))
  · exact fun i hi mi => Finset.mem_inter.mpr ⟨(D.tag_eq p _ _).mp hi,D.actual_mark p i mi⟩
  intro v hv
  obtain ⟨a,b⟩ := Finset.mem_inter.mp hv
  obtain ⟨i,⟨mi,e⟩,un⟩ := D.single_mark p v b
  refine ⟨i,⟨(D.tag_eq p _ _).mpr (e.symm ▸ a),mi,e⟩,?_⟩
  exact fun j hj => un j hj.2

def hostSet (k : Bool) := if k then D.rightSet else D.leftSet
theorem host_iff (x) (k) : x ∈ D.hostSet k ↔ (x ∈ D.leftSet ∨ x ∈ D.rightSet) ∧ D.side x = k := by
  rw [hostSet,D.mem_left,D.mem_right]
  cases k <;> simp only [Bool.false_eq_true,if_false,if_true,D.mem_left,D.mem_right] <;>
    cases D.side x <;> simp

theorem site_visits (C : D.Cluster) (k : Bool) :
    D.atCluster p C (fun d => d.visits k) = 2 * (C.val ∩ D.hostSet k).card := by
  unfold atCluster
  simp only [Wiring.record,fibre_comp]
  have count : 2 * (C.val ∩ D.hostSet k).card =
      ((C.val ∩ D.hostSet k) ×ˢ (univ : Finset Bool)).card := by
    rw [card_product,card_univ,Fintype.card_bool,mul_comm]
  rw [count]
  refine @count_fibre _ _ _ _ _ _ _ ?_ (fun d => (D.site d,d.2)) _ ?_ ?_
  · rintro ⟨i,b⟩ he ⟨fix,t⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨(D.tag_eq p _ _).mp he,(D.host_iff _ _).mpr
      ⟨D.fixed_at_corner p i b fix,(D.wire_kind p _).symm.trans t⟩⟩,mem_univ _⟩
  rintro ⟨v,b⟩ hv
  obtain ⟨a,c⟩ := Finset.mem_inter.mp (Finset.mem_product.mp hv).1
  obtain ⟨corner,shore⟩ := (D.host_iff v k).mp c
  obtain ⟨i,⟨fix,e⟩,un⟩ := D.two_ends p v corner b
  have eq : (N).kind i = k := (D.wire_kind p (i,b)).trans ((congrArg D.side e).trans shore)
  refine ⟨(i,b),⟨(D.tag_eq p _ _).mpr (e.symm ▸ a),⟨fix,eq⟩,Prod.ext e rfl⟩,?_⟩
  rintro ⟨j,t⟩ ⟨_,⟨fj,_⟩,ej⟩
  have tb : t = b := congrArg Prod.snd ej
  subst t
  exact Prod.ext (un j ⟨fj,congrArg Prod.fst ej⟩) rfl

theorem sum_card (S : Finset D.V) : ∑ C : D.Cluster, (C.val ∩ S).card = S.card := by
  rw [← sum_card_components D.source D.target S]
  exact (Finset.sum_subtype _ (fun _ => Iff.rfl) (fun C => (C ∩ S).card)).symm

theorem sum_chi : ∑ C : D.Cluster, chi D.source C.val = euler D.V D.E := by
  have h := CornerDeletion.sum_chi D.source D.target univ (fun _ => mem_univ _) (fun _ => mem_univ _)
  rw [Finset.card_univ] at h
  exact (Finset.sum_subtype _ (fun _ => Iff.rfl) (chi D.source)).symm.trans h

theorem tally_marks : (N).tally WalkData.marks = D.marks.card := by
  rw [← D.sum_clusters]
  simp only [D.site_marks,D.sum_card]

theorem tally_visits (k : Bool) : (N).tally (fun d => d.visits k) = 2 * (D.hostSet k).card := by
  rw [← D.sum_clusters]
  simp only [D.site_visits,← mul_sum,D.sum_card]

end Diagram

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/SingleOwner.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.OuterOwners

/-! # At least two owners on every nontrivial exterior

A constant boundary word forces every dart of the adjacent piece
to have its twin on the exterior. The owner-colouring is then
constant by vertex rotation and connectivity. No area argument or
extension to an ambient homeomorphism is needed.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

namespace Tiling
open CellFaceOrder
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
variable (B : Tiling H P) (w : Raw (withExterior H P))
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "U" => FaceCell (w.s none)
local notation "σ" => w.data.face none

theorem twin_connected (R : Option K → Prop)
    (stable : ∀ d : O, R d.1 → R (w.data.twin d).1) (init : R none) : ∀ j, R j := by
  have local' (a b : O) (he : w.data.start a = w.data.start b) (r : R a.1) : R b.1 := by
    obtain ⟨m,rfl⟩ := w.rotation a b he
    clear he
    induction m with
    | zero => exact r
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact stable _ ih
  intro j
  let a := outsideCell w (cells w none).some
  let b : O := ⟨j,(cells w j).some⟩
  have reach (q) (e : Relation.ReflTransGen
      (fun p z => ∃ d, w.data.start d = p ∧ w.data.finish d = z) (w.data.start a) q) :
      ∃ t : O, w.data.start t = q ∧ R t.1 := by
    induction e with
    | refl => exact ⟨a,rfl,init⟩
    | tail _ edge ih =>
      obtain ⟨d,u,v⟩ := edge
      obtain ⟨t,pt,rt⟩ := ih
      exact ⟨w.data.phi d,(w.data.phi_endpoint d).trans v,local' t d (pt.trans u.symm) rt⟩
  obtain ⟨t,pt,rt⟩ := reach _ (w.connected a b)
  exact local' t b pt rt

theorem propagate (R : O → Prop)
    (step : ∀ d : O, R d → R (w.data.phi d)) (a b : O) (own : a.1 = b.1) (h : R a) :
    R b := by
  obtain ⟨i,a⟩ := a
  obtain ⟨j,b⟩ := b
  change i = j at own
  subst j
  obtain ⟨m,rfl⟩ := w.data.reaches i a b
  induction m with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step _ ih

theorem twins_outer {i : K} (all : ∀ d, owner w d = i)
    (a : O) (ha : a.1 = some i) : (w.data.twin a).1 = none := by
  let R (b : O) := ∃ d : U, w.data.twin (outsideCell w d) = b
  have step (b) (hb : R b) : R (w.data.phi b) := by
    obtain ⟨d,rfl⟩ := hb
    obtain ⟨e,rfl⟩ := (σ).surjective d
    exact ⟨e,(same_two w e ((all e).trans (all _).symm)).symm⟩
  let d := (cells w none).some
  have own := (owner_eq w d).trans ((congrArg some (all d)).trans ha.symm)
  obtain ⟨b,e⟩ := propagate w R step _ a own ⟨d,rfl⟩
  rw [← e,w.data.twin_involutive]
  rfl

theorem unique_owner {i : K} (all : ∀ d, owner w d = i) : ∀ j : K, j = i := by
  let R (a : Option K) := a = none ∨ a = some i
  have step (x : O) (r : R x.1) : R (w.data.twin x).1 := by
    rcases r with h|h
    · obtain ⟨j,d⟩ := x
      change j = none at h
      subst j
      exact .inr ((owner_eq w d).trans (congrArg some (all d)))
    exact .inl (twins_outer w all x h)
  intro j
  exact Option.some.inj ((twin_connected w R step (.inl rfl) (some j)).resolve_left (by simp))

open Finset

def outerOwners := Finset.univ.image (owner w)
def changes := univ.filter (fun d : U => owner w d ≠ owner w (σ d))

theorem mem_owners (d : U) : owner w d ∈ outerOwners w := mem_image_of_mem _ (mem_univ _)

theorem many_owners (two : 1 < Fintype.card K) : 1 < (outerOwners w).card := by
  by_contra! small
  let d := (cells w none).some
  have one : ∀ j, owner w j = owner w d :=
    fun j => card_le_one.mp small _ (mem_owners w j) _ (mem_owners w d)
  have low : (univ : Finset K).card ≤ 1 := card_le_one.mpr
    (fun x _ y _ => (unique_owner w one x).trans (unique_owner w one y).symm)
  exact not_le.mpr two (by rwa [card_univ] at low)

theorem owner_exits (two : 1 < Fintype.card K) (i) (hi : i ∈ outerOwners w) :
    ∃ d ∈ changes w, owner w d = i := by
  by_contra! no
  have step (d : U) (hd : owner w d = i) : owner w (σ d) = i := by
    by_contra ne
    exact no d (mem_filter.mpr ⟨mem_univ _,fun e => ne (e.symm.trans hd)⟩) hd
  obtain ⟨d,_,hd⟩ := mem_image.mp hi
  have one (j) : owner w j = i := by
    obtain ⟨m,rfl⟩ := w.data.reaches none d j
    induction m with
    | zero => exact hd
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step _ ih
  apply not_le.mpr (many_owners w two)
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  obtain ⟨v,_,rfl⟩ := mem_image.mp hy
  exact (one u).trans (one v).symm

include B

theorem changes_image :
    (fun d => start w (σ d)) '' (changes w : Set U) = {x | Joint H P x} := by
  ext p
  constructor
  · rintro ⟨d,hd,rfl⟩
    exact (B.joint_iff w d).mpr (mem_filter.mp hd).2
  intro hp
  change Joint H P p at hp
  obtain ⟨d,rfl⟩ := B.starts_cover w (B.joint_vertex w hp) hp.1
  obtain ⟨i,rfl⟩ := (σ).surjective d
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,(B.joint_iff w i).mp hp⟩,rfl⟩

theorem changes_count : {x | Joint H P x}.ncard = (changes w).card := by
  rw [← B.changes_image w,Set.ncard_image_of_injOn]
  · simp
  exact ((start_inj w).comp (σ).injective).injOn

theorem owners_le_contacts (two : 1 < Fintype.card K) :
    (outerOwners w).card ≤ {x | Joint H P x}.ncard := by
  rw [B.changes_count w]
  exact card_le_card_of_surjOn (owner w) (fun i hi => owner_exits w two i hi)

theorem corner_owner {z : Plane} (h : trueCorner H z) : ∃ i ∈ outerOwners w, z ∈ P i := by
  have m := (B.mem_corners w).mpr h
  obtain ⟨d,rfl⟩ := B.starts_cover w (mem_filter.mp m).1 h.1
  exact ⟨_,mem_owners w d,(B.owner_mem w d).1⟩

theorem joint_lower (two : 1 < Fintype.card K) : 2 ≤ {x | Joint H P x}.ncard := by
  obtain ⟨w⟩ := B.raw
  exact le_trans (many_owners w two) (B.owners_le_contacts w two)

end Tiling

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/ClusterPaths.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Cluster

/-! # The traffic over a physical vertex tree

A tree has a corner by the ordinary angle totals. Thus no component
of its completed local circuit can be closed already before capping.
If both shores occur, some path must change shore. The number of such
paths is even in each vertex component separately.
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

def disk (C : D.Cluster) : Prop := chi D.source C.val = 1
def r (C : D.Cluster) := (C.val ∩ D.leftSet).card
def sCount (C : D.Cluster) := (C.val ∩ D.rightSet).card
def eCount (C : D.Cluster) := (C.val ∩ D.marks).card
/-- At least one of the two shores has an original corner here. -/
def hit (C : D.Cluster) : Prop := 0 < D.r C + D.sCount C
/-- Both shores have an original corner in this component. -/
def mixed (C : D.Cluster) := 0 < D.r C ∧ 0 < D.sCount C
/-- Vertex separation. Row separation is `Wiring.Separated`. -/
def separate := ∀ C, ¬ D.mixed C

def crossing (C : D.Cluster) := D.atCluster p C WalkData.crosses
def returns (C : D.Cluster) := D.atCluster p C WalkData.odd

/-- Component form of `BipartiteAngles.angle_units`. Use no
hypothesis on a shore with no original corner in this component. -/
theorem component_units (C : D.Cluster) (d l r : ℤ)
    (left : ∀ x ∈ C.val ∩ D.leftSet, (d : ℝ) * (1 - D.turn x) = l)
    (right : ∀ x ∈ C.val ∩ D.rightSet, (d : ℝ) * (1 - D.turn x) = r) :
    ∃ t : ℤ, (D.r C : ℤ)*l - D.sCount C*r = d*(D.eCount C + 2*t) :=
  D.bipartite.angle_units C.val (D.cluster_closed C) d l r left right

theorem chi_le (C : D.Cluster) : chi D.source C.val ≤ 1 := by
  obtain ⟨x,rfl⟩ := D.cluster_onto C
  change chi _ (component D.source D.target x) ≤ _
  rw [chi_component]
  omega

theorem disk_iff (x : D.V) :
    D.disk (D.cluster x) ↔ rank D.source D.target x = 0 := by
  change chi _ (component D.source D.target x) = _ ↔ _
  rw [chi_component]
  omega

theorem disk_corners (C : D.Cluster) (tree : D.disk C) : 0 < D.r C + D.sCount C := by
  by_contra! zero
  obtain ⟨x,rfl⟩ := D.cluster_onto C
  have h := chi_nonpos_of_min_degree D.source D.target x (by
    intro y hy
    apply D.bipartite.ordinary_degree D.genuine
    · intro mem
      have pos : 0 < D.r (D.cluster x) := Finset.card_pos.mpr
        ⟨y,Finset.mem_inter.mpr ⟨hy,mem⟩⟩
      omega
    intro mem
    have pos : 0 < D.sCount (D.cluster x) := Finset.card_pos.mpr
      ⟨y,Finset.mem_inter.mpr ⟨hy,mem⟩⟩
    omega)
  rw [show chi _ (component D.source D.target x) = 1 from tree] at h
  omega

theorem tree_paint {C : D.Cluster} (tree : D.disk C) {B : Type*} (col : F → B)
    (caps : ∀ d e, (N).join d = d → (N).join e = e → D.site d = D.site e →
      col ((N).cut.cls d) = col ((N).cut.cls e))
    {c t : F} (hc : D.tag p c = C) (ht : D.tag p t = C) : col c = col t := by
  obtain ⟨x,rfl⟩ := D.cluster_onto C
  obtain ⟨i,rfl⟩ := (N).cut.cls_onto c
  obtain ⟨j,rfl⟩ := (N).cut.cls_onto t
  let color (a : D.Ports) := col ((N).cut.cls (D.encode.symm a))
  have unwrap (d) : color (D.encode d) = col ((N).cut.cls d) := by
    simp only [color,Equiv.symm_apply_apply]
  rw [← unwrap,← unwrap]
  apply D.tree_monochrome color _ _ _ ((D.disk_iff _).mp tree)
    ((mem_component _ _ _ _).mp ((D.tag_eq p i _).mp hc))
    ((mem_component _ _ _ _).mp ((D.tag_eq p j _).mp ht))
  · intro a
    obtain ⟨d,rfl⟩ := D.encode.surjective a
    rw [← D.wire_move p,unwrap,unwrap]
    exact congrArg col ((N).cut.cls_move d)
  · intro a
    obtain ⟨d,rfl⟩ := D.encode.surjective a
    rw [← D.wire_join p,unwrap,unwrap]
    exact congrArg col ((N).cut.cls_link d)
  intro a b
  obtain ⟨d,rfl⟩ := D.encode.surjective a
  obtain ⟨e,rfl⟩ := D.encode.surjective b
  rw [← D.wire_join p,← D.wire_join p,unwrap,unwrap]
  exact fun fd fe => caps d e (D.encode.injective fd) (D.encode.injective fe)

theorem has_visit (C : D.Cluster) (k : Bool) :
    (∃ c, D.tag p c = C ∧ 0 < ((N).record c).visits k) ↔
      0 < (C.val ∩ D.hostSet k).card := by
  rw [← fibre_pos (D.tag p) (fun c => ((N).record c).visits k)]
  change 0 < D.atCluster p C (fun z => z.visits k) ↔ _
  rw [D.site_visits]
  omega

theorem visits_left (C : D.Cluster) :
    (∃ c, D.tag p c = C ∧ 0 < ((N).record c).visits false) ↔ 0 < D.r C :=
  D.has_visit p C false

theorem visits_right (C : D.Cluster) :
    (∃ c, D.tag p c = C ∧ 0 < ((N).record c).visits true) ↔ 0 < D.sCount C :=
  D.has_visit p C true

/-- Some end on a tree is at an original corner. -/
theorem tree_visit {C : D.Cluster} (tree : D.disk C) :
    ∃ d, D.cluster (D.site d) = C ∧ (N).join d = d := by
  obtain ⟨k,hk⟩ : ∃ k, 0 < (C.val ∩ D.hostSet k).card := by
    rcases Nat.add_pos_iff_pos_or_pos.mp (D.disk_corners _ tree) with h|h
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  obtain ⟨c,hc,v⟩ := (D.has_visit p C k).mpr hk
  obtain ⟨d,rfl,h,_⟩ := ((N).visit_iff c k).mp v
  exact ⟨d,hc,h⟩

/-- Even a flag on a cancelled edge can be followed to a free end
when its vertex component is a tree. The colour “reaches a free end”
is unchanged at every physical turn and at every congruence. -/
theorem tree_trace (d : D.Slots) (tree : D.disk (D.cluster (D.vertex d))) :
    ∃ a : D.Ports, Reach D.congruent D.coincident d a.val := by
  let openPath (e) := ∃ a : D.Ports, Reach D.congruent D.coincident e a.val
  have free (a : D.Ports) : openPath a.val := ⟨a,.refl⟩
  have inv {x y} (h : Step D.congruent D.coincident x y) : openPath y = openPath x := by
    have rev := step_symmetric _ _ D.congruent_inv D.coincident_inv h
    exact propext ⟨fun ⟨a,e⟩ => ⟨a,e.head h⟩,fun ⟨a,e⟩ => ⟨a,e.head rev⟩⟩
  obtain ⟨u,trace,_⟩ := D.tree_visit one_pos tree
  have eq := D.tree_flags openPath (fun _ => inv (.inr rfl))
    (fun _ => propext (iff_of_true (free _) (free _)))
    (fun _ _ _ _ _ => propext (iff_of_true (free _) (free _)))
    (fun _ => inv (.inl rfl)) ((D.disk_iff _).mp tree)
    (x := d) .refl (y := (D.encode u).val)
    ((mem_component _ _ _ _).mp ((D.cluster_iff _ _).mp trace))
  exact eq.mpr (free _)


/-- An invariant of congruences and whole overlaps has its value on
any vertex tree determined by its values at the free ends on that tree. -/
theorem extend_tree_value {B : D.Cluster} (tree : D.disk B)
    {β : Type*} (g : D.Slots → β) (v : β)
    (iso : ∀ d, g (D.congruent d) = g d) (match' : ∀ d, g (D.coincident d) = g d)
    (rim : ∀ d, D.cluster (D.site d) = B → g (D.encode d).val = v)
    (d) (h : D.cluster (D.vertex d) = B) : g d = v := by
  obtain ⟨a,hr⟩ := D.tree_trace d (h.symm ▸ tree)
  obtain ⟨u,rfl⟩ := D.encode.surjective a
  rw [← reach_invariant _ _ g iso match' hr]
  exact rim u ((D.cluster_reach hr).trans h)

theorem tree_open (c : F) (tree : D.disk (D.tag p c)) : ¬ ((N).record c).Closed := by
  obtain ⟨d,ht,f⟩ := D.tree_visit p tree
  rw [D.tree_paint p tree (fun i => ((N).record i).Closed) _ (c := c) rfl
    (t := (N).cut.cls d) ht]
  · exact fun cl => ((N).is_closed _).mp cl d rfl f
  intro i j fi fj _
  apply propext
  simp only [Wiring.is_closed]
  exact ⟨fun a => (a i rfl fi).elim,fun b => (b j rfl fj).elim⟩

theorem no_corners_closed (c : F) (r0 : D.r (D.tag p c) = 0)
    (s0 : D.sCount (D.tag p c) = 0) : ((N).record c).Closed := by
  refine ⟨Nat.eq_zero_of_not_pos ?_,Nat.eq_zero_of_not_pos ?_⟩
  · exact fun t => Nat.ne_of_gt ((D.visits_left p _).mp ⟨c,rfl,t⟩) r0
  exact fun t => Nat.ne_of_gt ((D.visits_right p _).mp ⟨c,rfl,t⟩) s0

theorem cross_pos (C : D.Cluster) :
    0 < D.crossing p C ↔ ∃ c : F, D.tag p c = C ∧ ((N).record c).Mixed := by
  rw [crossing,atCluster,fibre_pos]
  apply exists_congr
  intro c
  apply and_congr_right
  intro _
  simp only [WalkData.crosses]
  split <;> simp_all

theorem cross_corners {C : D.Cluster} (pos : 0 < D.crossing p C) :
    0 < D.r C ∧ 0 < D.sCount C := by
  obtain ⟨c,hc,m⟩ := (D.cross_pos p C).mp pos
  exact ⟨(D.visits_left p _).mp ⟨c,hc,m.1⟩,(D.visits_right p _).mp ⟨c,hc,m.2⟩⟩

theorem crossing_even (C : D.Cluster) : D.crossing p C % 2 = 0 := by
  have eq : D.atCluster p C (fun z => z.visits false) % 2 = D.crossing p C % 2 :=
    fibre_mod _ (fun c _ => WalkData.parity _ ((N).visit_count c))
  rw [D.site_visits] at eq
  omega

theorem tree_two_crossings {C : D.Cluster} (tree : D.disk C)
    (left : 0 < D.r C) (right : 0 < D.sCount C) : 2 ≤ D.crossing p C := by
  have even := D.crossing_even p C
  suffices 0 < D.crossing p C by omega
  rw [D.cross_pos]
  by_contra! pure
  let col (c : F) := D.tag p c = C ∧ 0 < ((N).record c).visits false
  have test (i) (hi : (N).join i = i) : col ((N).cut.cls i) ↔
      D.site i ∈ C.val ∧ D.side (D.site i) = false := by
    dsimp only [col]
    rw [D.tag_eq]
    apply and_congr_right
    intro belong
    have pos : 0 < ((N).record ((N).cut.cls i)).visits (D.side (D.site i)) :=
      ((N).visit_iff _ _).mpr ⟨i,rfl,hi,D.wire_kind p i⟩
    cases b : D.side (D.site i)
    · rw [b] at pos
      exact iff_of_true pos rfl
    rw [b] at pos
    exact iff_of_false (fun t => pure _ ((D.tag_eq p _ _).mpr belong) ⟨t,pos⟩) (by decide)
  obtain ⟨a,ha,va⟩ := (D.visits_left p _).mpr left
  obtain ⟨b,hb,vb⟩ := (D.visits_right p _).mpr right
  have e : col a = col b := D.tree_paint p tree col (by
    intro i j fi fj ij
    exact propext (by rw [test i fi,test j fj,ij])) ha hb
  exact pure b hb ⟨(show col b from e ▸ (show col a from ⟨ha,va⟩)).2,vb⟩

theorem marks_parity (C : D.Cluster) (pure : D.crossing p C = 0) :
    D.eCount C % 2 = D.returns p C % 2 := by
  change (C.val ∩ D.marks).card % 2 = _
  rw [← D.site_marks p]
  apply fibre_mod
  intro c hc
  have le : ((N).record c).crosses ≤ D.crossing p C :=
    in_fibre _ (fun t => ((N).record t).crosses) hc
  have := WalkData.odd_eq _ (Nat.eq_zero_of_le_zero (le.trans_eq pure))
  rw [this,Nat.mod_mod]

end Diagram

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/SideChain.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.SingleOwner

/-! # The chain of real edges on a host side

The side itself is the unique downward step. All other steps lie
between its endpoints, carry actual owners and are traversed in the
opposite direction. Consecutive real steps meet at a unique mark.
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

include B

theorem rising (A : Charts w h) {s : Side w} {j : X} (same : (σ).SameCycle s.val j) :
    Up (σ) A.pos j ↔ j ≠ s.val := by
  rw [B.rim_bank w h A ((B.rim_same w h same).mp (B.exterior_rim w s.property))]
  exact not_congr ⟨fun e => (B.exterior_unique w h same s.property e).symm,
    fun e => by rw [e]; exact s.property⟩

theorem limits (A : Charts w h) {s : Side w} {j : X} (same : (σ).SameCycle s.val j) :
    A.pos (σ s.val) ≤ A.pos j ∧ A.pos j ≤ A.pos s.val := by
  have step (x) (sx : (σ).SameCycle s.val x) (ne : x ≠ s.val) :
      A.pos x < A.pos (σ x) := (B.rising w h A (s := s) sx).mpr ne
  constructor
  · have next : (σ).SameCycle (σ s.val) j := sameCycle_apply_left.mpr same
    apply along_cycle next (P := fun x => A.pos (σ s.val) ≤ A.pos x) le_rfl
    intro x sx a
    by_cases eq : x = s.val
    · rw [eq]
    exact a.trans (step x (sameCycle_apply_left.mp sx) eq).le
  by_contra! high
  obtain ⟨x,jx,high',lo⟩ := cycle_exit same.symm (fun x => A.pos s.val < A.pos x) high
    (lt_irrefl _)
  exact lo (high'.trans (step _ (same.trans jx) (fun e => high'.ne (congrArg A.pos e.symm))))

theorem step_segment {s : Side w} {j : X} (same : (σ).SameCycle s.val j) :
    w.edges.p j ∈ segment ℝ (w.edges.q s.val) (w.edges.p s.val) := by
  obtain ⟨A⟩ := charts_exist w h
  obtain ⟨lo,hi⟩ := B.limits w h A (s := s) same
  let L := A.line s.val
  have p : L.On (w.edges.p j) := by
    rw [show L = A.line j from A.same _ _ same]
    exact (A.along j).1
  have u := (A.along s.val).2
  have v := (A.along s.val).1
  rw [A.finish,Charts.pos,A.same _ _ same.symm] at lo
  rw [Charts.pos,Charts.pos,A.same _ _ same.symm] at hi
  exact L.on_segment u v p lo hi

theorem real_mark {s : Side w} {j : X} (same : (σ).SameCycle s.val j)
    (ne : j ≠ s.val) (next : σ j ≠ s.val) : Mark w (w.edges.q j) := by
  have b := ((B.rim_same w h same).mp (B.exterior_rim w s.property))
  have no : ¬ Fold w h j := by
    rw [B.rim_fold w h b]
    rintro (own|own)
    · exact ne (B.exterior_unique w h same s.property own).symm
    exact next (B.exterior_unique w h (sameCycle_apply_right.mpr same) s.property own).symm
  obtain ⟨x,rfl,_⟩ := B.mark_real w h no
  exact B.through_mark w h no

theorem chain_real {s : Side w} {j : X} (same : (σ).SameCycle s.val j)
    (ne : j ≠ s.val) : w.edges.owner j ≠ none :=
  fun e => ne (B.exterior_unique w h same s.property e).symm

omit B in
theorem actual_step {j : X} {i : K} (e : w.edges.owner j = some i) :
    trueEdge (P i) (w.edges.p j) (w.edges.q j) := by
  have eq := w.edges.edge j
  rw [e] at eq
  exact eq

theorem step_inside {j : X} {i : K} (e : w.edges.owner j = some i) :
    segment ℝ (w.edges.p j) (w.edges.q j) ⊆ P i := by
  intro p hp
  have f := (actual_step w e).2.2.2.1 hp
  exact (B.pieces i).1.isClosed.frontier_subset f

theorem real_mark_injective {i j : X} (fi : ¬ Fold w h i) (fj : ¬ Fold w h j)
    (eq : w.edges.q i = w.edges.q j) : i = j := by
  obtain ⟨x,rfl,_⟩ := B.mark_real w h fi
  obtain ⟨y,rfl,_⟩ := B.mark_real w h fj
  exact congrArg Subtype.val ((B.mark_through w h
    (B.through_mark w h (x := y) fj)).unique ⟨fi,eq⟩ ⟨fj,rfl⟩)

open CellKernelCount LeafRealAngleFiber

theorem mark_three {p : Plane} (he : Mark w p) : 3 ≤ degree D p := by
  have local' := B.local_count w (active_vertex w he.1)
  have nc : ¬trueCorner H p := fun f => he.2.1 ((B.mem_corners w).mpr f)
  rw [if_pos he.1,if_neg nc,if_pos he] at local'
  have two : 2 ≤ (trueSectors D p).card := by
    have pos := Finset.card_pos.mpr he.1
    by_contra! bad
    obtain ⟨d,eq⟩ := Finset.card_eq_one.mp (show (trueSectors D p).card = 1 by omega)
    have ang := he.2.2
    rw [mass,eq,Finset.sum_singleton,div_eq_iff Real.pi_ne_zero,one_mul] at ang
    have mem : d ∈ trueSectors D p := eq.symm ▸ Finset.mem_singleton_self d
    exact (flat w d).mpr ang ((sector_mem w d).mp mem).2
  omega

/-- Each mark uses a distinct unit of the actual Euler surplus. -/
theorem mark_bound (count : Surplus w) : (marks w).card + 2 ≤ 2 * Fintype.card K := by
  have bound : (marks w).card ≤ ∑ p ∈ w.vertices, (degree D p - 2) := by
    rw [marks,Finset.card_eq_sum_ones,Finset.sum_filter]
    apply Finset.sum_le_sum
    intro p _
    split
    · have := B.mark_three w ‹_›
      omega
    exact Nat.zero_le _
  rw [Finset.sum_subtype w.vertices (fun _ => Iff.rfl)] at bound
  exact (Nat.add_le_add_right bound _).trans_eq count

end Tiling

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/Due.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.RowGraph.ClusterPaths
-- import hoisted: import PolygonDissection.Research.RowGraph.Region

/-! # Component budgets in a dissection

Keep all vertex components. Count an odd closed path just like an odd
return for the cost, while keeping it separate in the region record.
Even closed paths are handled globally, since a row component with no
rim has its own Euler estimate.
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

def oddLoops (C : D.Cluster) :=
  D.atCluster p C (fun z => if z.Closed then z.odd else 0)

theorem oddLoops_le (C : D.Cluster) : D.oddLoops p C ≤ D.returns p C := by
  apply sum_le_sum
  intro x _
  try dsimp only
  split <;> omega

def due (C : D.Cluster) := D.crossing p C / 2 + D.returns p C

/-- Only the odd closed circuits are kept in this lower estimate. -/
def summary (C : D.Cluster) : Region where
  r := D.r C
  s := D.sCount C
  χ := chi D.source C.val
  e := D.eCount C
  x := D.crossing p C / 2
  y := D.returns p C - D.oddLoops p C
  c := D.oddLoops p C
  o := D.oddLoops p C

theorem cost_eq (C : D.Cluster) : (D.summary p C).cost = D.due p C := by
  have h := D.oddLoops_le p C
  simp only [summary,Traffic.cost,due]
  omega

theorem sum_due : 2 * ∑ C, D.due p C = (N).tally WalkData.charge := by
  rw [← D.sum_clusters,mul_sum]
  apply sum_congr rfl
  intro C _
  have h : D.atCluster p C WalkData.charge = D.crossing p C + 2 * D.returns p C := by
    simp only [atCluster,crossing,returns,fibre,WalkData.charge,sum_add_distrib,mul_sum]
  rw [h,due]
  have := D.crossing_even p C
  omega

variable {m n : ℕ} (a : Equiangular H m) (b : Equiangular G n)
include a b

theorem component_angle (C : D.Cluster) :
    ∃ z : ℤ, 2 * (D.r C / (m : ℝ)) - 2 * (D.sCount C / (n : ℝ)) = z ∧
      ((D.r C : ℤ) - D.sCount C - z - D.eCount C) % 2 = 0 :=
  D.bipartite.region_angle (D.left_turn a) (D.right_turn b) C.val (D.cluster_closed C) _ rfl

theorem regular_units (C : D.Cluster) (d l r : ℤ)
    (left : (d : ℝ) * (1 - 2 / (m : ℝ)) = l)
    (right : (d : ℝ) * (1 - 2 / (n : ℝ)) = r) :
    ∃ t : ℤ, (D.r C : ℤ)*l - D.sCount C*r = d*(D.eCount C + 2*t) :=
  D.component_units C d l r
    (fun x h => by rw [D.left_turn a x (mem_inter.mp h).2]; exact left)
    (fun x h => by rw [D.right_turn b x (mem_inter.mp h).2]; exact right)

theorem valid {C : D.Cluster} (hit : D.hit C) : (D.summary p C).Valid m n := by
  have even := D.crossing_even p C
  have le := D.oddLoops_le p C
  constructor
  · exact D.component_angle a b C
  · simp only [summary]
    intro zero
    rw [D.marks_parity p C (by omega)]
    omega
  · exact le_rfl
  · exact D.chi_le C
  · exact D.disk_corners C
  · simp only [summary]
    intro disk r s
    have h := D.tree_two_crossings p (C := C) disk r s
    omega
  · simp only [summary]
    exact fun h => D.cross_corners p (C := C) (by omega)
  · simp only [summary]
    unfold Diagram.hit at hit
    omega

omit a b in
/-- Without a host corner, the ordinary angle budget makes the
number of marks even. Every path there is closed. -/
theorem missed {C : D.Cluster} (miss : ¬ D.hit C) :
    chi D.source C.val ≤ 0 ∧ D.crossing p C = 0 ∧ D.returns p C % 2 = 0 := by
  have zero := D.chi_le C
  have nd : ¬ D.disk C := fun h => miss (D.disk_corners C h)
  have c0 : D.crossing p C = 0 := Nat.eq_zero_of_not_pos (fun e =>
    miss (Nat.add_pos_left (D.cross_corners p e).1 _))
  unfold disk at nd
  refine ⟨by omega,c0,?_⟩
  unfold hit at miss
  have r0 : D.r C = 0 := by omega
  have s0 : D.sCount C = 0 := by omega
  obtain ⟨_,par⟩ := D.component_units C 1 0 0
    (by rw [card_eq_zero.mp r0]; simp)
    (by rw [card_eq_zero.mp s0]; simp)
  have := D.marks_parity p C c0
  omega

def floor (C : D.Cluster) : ℝ := if D.hit C ∧ ¬D.disk C then 1 else 0

omit a b in
theorem floor_nonneg (C : D.Cluster) : 0 ≤ D.floor C := by
  unfold floor
  split <;> norm_num

variable {x y : ℝ} (hx : (A m : ℝ) ≤ x) (hy : (A n : ℝ) ≤ y) (total : x + y = W m n)

omit a b in
theorem missed_bound {C : D.Cluster} (miss : ¬ D.hit C) :
    (D.returns p C : ℝ) ≤ (D.summary p C).defect m n x y := by
  obtain ⟨hz,cr,_⟩ := D.missed p miss
  have hn : (chi D.source C.val : ℝ) ≤ 0 := by exact_mod_cast hz
  unfold hit at miss
  rw [Region.defect,D.cost_eq]
  simp only [Region.weight,summary,due,cr,show D.r C = 0 by omega,show D.sCount C = 0 by omega]
  push_cast
  simp only [zero_div,mul_zero]
  linarith

include hx hy total in
theorem component_lower (C : D.Cluster) :
    D.floor C ≤ (D.summary p C).defect m n x y ∧
    (D.floor C = (D.summary p C).defect m n x y →
      (D.hit C → ¬ D.disk C → W m n = m.gcd n) ∧
      ((A m : ℝ) < x → (A n : ℝ) < y → D.returns p C = 0)) := by
  by_cases hc : D.hit C
  · have hr : D.r C ≤ m := (Finset.card_le_card Finset.inter_subset_right).trans_eq (D.left_size a)
    have hs : D.sCount C ≤ n := (Finset.card_le_card Finset.inter_subset_right).trans_eq (D.right_size b)
    have s := (D.summary p C).local_bound (D.valid p a b hc) a.size b.size hr hs hx hy total
    have eq : D.floor C = (D.summary p C).base := by
      simp only [floor,hc,true_and,disk,Region.base,summary,ite_not] <;> split_ifs <;> rfl
    rw [eq]
    refine ⟨s.1,fun e => ⟨fun _ => (s.2 e).1,fun u v => ?_⟩⟩
    have h := (s.2 e).2 u v
    simp only [summary] at h
    omega
  have lo := D.missed_bound p (m := m) (n := n) (x := x) (y := y) hc
  rw [floor,if_neg (fun h => hc h.1)]
  refine ⟨le_trans (by positivity) lo,fun eq => ⟨fun hit => (hc hit).elim,fun _ _ => ?_⟩⟩
  exact Nat.eq_zero_of_le_zero (by exact_mod_cast lo.trans_eq eq.symm)

end Diagram

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/JointCount.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.RimContact
-- import hoisted: import PolygonDissection.Research.RowGraph.ClusterPaths

/-! # Counting shared rim points on the actual vertex graph

All pieces at a joint have genuine corners. Their occurrences give
distinct edges incident with the same physical vertex.
-/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open LeafTreeSupport LeafRigidCorners LeafCornerOccurrences

def joints (k : Bool) := univ.filter fun x : D.V =>
  D.side x = k ∧ (if k then Joint G Q (D.point x) else Joint H P (D.point x))

theorem mem_joints (x) (k) : x ∈ D.joints k ↔
    D.side x = k ∧ (if k then Joint G Q (D.point x) else Joint H P (D.point x)) :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem contact_image (k) : D.point '' (D.joints k : Set D.V) =
    (if k then {p | Joint G Q p} else {p | Joint H P p}) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    cases k <;> exact ((D.mem_joints _ _).mp hx).2
  cases k
  · intro h
    obtain ⟨x,e⟩ := D.exists₁ (D.left.joint_active D.t h)
    have p : D.point x = z := congrArg Prod.snd e
    exact ⟨x,(D.mem_joints _ _).mpr ⟨congrArg Prod.fst e,p.symm ▸ (show Joint H P z from h)⟩,p⟩
  intro h
  obtain ⟨x,e⟩ := D.exists₂ (D.right.joint_active D.s h)
  have p : D.point x = z := congrArg Prod.snd e
  exact ⟨x,(D.mem_joints _ _).mpr ⟨congrArg Prod.fst e,p.symm ▸ (show Joint G Q z from h)⟩,p⟩

theorem contact_count (k) :
    (if k then {p | Joint G Q p} else {p | Joint H P p}).ncard = (D.joints k).card := by
  rw [← D.contact_image,Set.ncard_image_of_injOn]
  · simp
  exact fun x hx y hy e => D.ext_vertex (((D.mem_joints _ _).mp hx).1.trans
    ((D.mem_joints _ _).mp hy).1.symm) e

include D in
theorem contact_finite (k : Bool) :
    (if k then {p | Joint G Q p} else {p | Joint H P p}).Finite := by
  rw [← D.contact_image]
  exact (D.joints k).finite_toSet.image _

theorem degree_at_joint {R : K → Set Plane} (x : D.V) (e : D.E ≃ IntrinsicCorner R)
    (atX : ∀ i, incident D.source D.target x i ↔ (e i).val.2 = D.point x)
    (h : ∃ i j, i ≠ j ∧ trueCorner (R i) (D.point x) ∧ trueCorner (R j) (D.point x)) :
    2 ≤ degree D.source D.target x := by
  obtain ⟨i,j,n,hi,hj⟩ := h
  obtain ⟨u,hu⟩ := e.surjective ⟨(i,_),hi⟩
  obtain ⟨v,hv⟩ := e.surjective ⟨(j,_),hj⟩
  have iu := (atX u).mpr (by rw [hu])
  have iv := (atX v).mpr (by rw [hv])
  have pos := degree_pos _ _ iu
  by_contra! small
  have eq := degree_one_unique D.source D.target (by omega) iu iv
  exact n (congrArg (fun y => y.val.1) (hu.symm.trans ((congrArg e eq).trans hv)))

theorem joint_degree {x : D.V} {k : Bool} (hx : x ∈ D.joints k) :
    2 ≤ degree D.source D.target x := by
  cases k
  · obtain ⟨s,h⟩ := (D.mem_joints _ _).mp hx
    change Joint H P (D.point x) at h
    obtain ⟨i,j,n,hi,hj⟩ := h.2
    exact D.degree_at_joint x D.leftCorner (D.source_iff x s)
      ⟨i,j,n,D.left.joint_true D.t h i hi,D.left.joint_true D.t h j hj⟩
  obtain ⟨s,h⟩ := (D.mem_joints _ _).mp hx
  change Joint G Q (D.point x) at h
  obtain ⟨i,j,n,hi,hj⟩ := h.2
  exact D.degree_at_joint x D.rightCorner (D.target_iff x s)
    ⟨i,j,n,D.right.joint_true D.s h i hi,D.right.joint_true D.s h j hj⟩

theorem joint_type {x : D.V} {k : Bool} (hx : x ∈ D.joints k) :
    x ∈ D.hostSet k ∨ x ∈ D.marks := by
  obtain ⟨s,h⟩ := (D.mem_joints _ _).mp hx
  cases k
  · change Joint H P (D.point x) at h
    by_cases c : D.point x ∈ Tiling.corners D.t
    · exact .inl ((D.mem_left x).mpr ⟨s,c⟩)
    exact .inr ((D.mark₁ x s).mpr (D.left.exterior_mark D.t h.1 (D.active₁ x s) c))
  change Joint G Q (D.point x) at h
  by_cases c : D.point x ∈ Tiling.corners D.s
  · exact .inl ((D.mem_right x).mpr ⟨s,c⟩)
  exact .inr ((D.mark₂ x s).mpr (D.right.exterior_mark D.s h.1 (D.active₂ x s) c))

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/SplitSides.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.SideChain

/-! # Sides split at an open point, and the budget they consume

Each side with two or more real edges has a first through link.
Equality leaves no internal free edges and no residual subdivision.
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

def splitSides := univ.filter (fun s : Side w => σ (σ s.val) ≠ s.val)

def links := univ.filter (fun x : X => ¬ Fold w h x)

def lead (s : Side w) := σ s.val

theorem lead_injective : Function.Injective (lead w h) :=
  fun _ _ e => Subtype.ext ((σ).injective e)

theorem mem_split {s : Side w} :
    s ∈ splitSides w h ↔ σ (σ s.val) ≠ s.val :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem mem_links {j : X} : j ∈ links w h ↔ ¬ Fold w h j :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem lead_ne (s : Side w) : σ s.val ≠ s.val :=
  fun e => follow_owner w h _ (congrArg w.edges.owner e)

include B

theorem links_card : (links w h).card = (marks w).card := by
  apply card_bij (fun i _ => w.edges.q i)
  · intro i hi
    have f := (mem_links w h).mp hi
    obtain ⟨x,rfl,_⟩ := B.mark_real w h f
    exact (mem_marks w).mpr (B.through_mark w h (x := x) f)
  · intro i hi j hj
    exact B.real_mark_injective w h ((mem_links w h).mp hi) ((mem_links w h).mp hj)
  intro p hp
  obtain ⟨x,⟨f,q⟩,_⟩ := B.mark_through w h ((mem_marks w).mp hp)
  exact ⟨x.val,(mem_links w h).mpr f,q⟩

theorem link_iff {s : Side w} {j : X} (same : (σ).SameCycle s.val j) :
    j ∈ links w h ↔ j ≠ s.val ∧ σ j ≠ s.val := by
  rw [mem_links,B.rim_fold w h ((B.rim_same w h same).mp (B.exterior_rim w s.property)),not_or]
  exact and_congr (not_congr ⟨fun e => (B.exterior_unique w h same s.property e).symm,
    fun e => by rw [e]; exact s.property⟩)
    (not_congr ⟨fun e => (B.exterior_unique w h
      (sameCycle_apply_right.mpr same) s.property e).symm,fun e => by rw [e]; exact s.property⟩)

theorem first_links : (splitSides w h).image (lead w h) ⊆ links w h := by
  intro x hx
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
  exact (B.link_iff w h (s := s) (sameCycle_apply_right.mpr .rfl)).mpr
    ⟨lead_ne w h s,(mem_split w h).mp hs⟩

theorem split_le : (splitSides w h).card ≤ (marks w).card := by
  rw [← B.links_card w h,← Finset.card_image_of_injective _ (lead_injective w h)]
  exact card_le_card (B.first_links w h)

def leftover := links w h \ (splitSides w h).image (lead w h)

theorem leftover_count :
    (leftover w h).card + (splitSides w h).card = (marks w).card := by
  rw [leftover,← B.links_card w h,← Finset.card_image_of_injective (splitSides w h) (lead_injective w h)]
  exact card_sdiff_add_card_eq_card (B.first_links w h)

omit B in
theorem leftover_of_real {x : X} (j : σ x ∈ links w h) (real : w.edges.owner x ≠ none) :
    σ x ∈ leftover w h := by
  apply mem_sdiff.mpr
  refine ⟨j,?_⟩
  rintro ht
  obtain ⟨s,_,e⟩ := mem_image.mp ht
  exact real (((σ).injective e).symm ▸ s.property)

theorem all_rim (eq : (splitSides w h).card = (marks w).card) (x : Loose w) :
    Rim w x.val := by
  by_contra no
  obtain ⟨y,same,mark⟩ := B.internal_mark w h no
  have hy : y.val ∈ links w h := (mem_links w h).mpr mark
  have sub := B.first_links w h
  have keys : (splitSides w h).image (lead w h) = links w h :=
    eq_of_subset_of_card_le sub (by
      rw [B.links_card w h,Finset.card_image_of_injective _ (lead_injective w h),eq])
  rw [← keys] at hy
  obtain ⟨s,_,e⟩ := mem_image.mp hy
  apply no
  rw [B.rim_same w h ((roll_cycle w h x y).mp same),← e]
  exact (B.rim_same w h (sameCycle_apply_right.mpr .rfl)).mp (B.exterior_rim w s.property)

theorem chain_short (room : (marks w).card ≤ (splitSides w h).card + 1) (s : Side w)
    (split : s ∈ splitSides w h) :
    σ (σ (σ s.val)) = s.val ∨ σ (σ (σ (σ s.val))) = s.val := by
  by_contra! no
  have a := lead_ne w h s
  have b := (mem_split w h).mp split
  have u : (σ).SameCycle s.val (σ s.val) := sameCycle_apply_right.mpr .rfl
  have v := sameCycle_apply_right.mpr u
  have z := sameCycle_apply_right.mpr v
  have first := leftover_of_real w h ((B.link_iff w h (s := s) v).mpr ⟨b,no.1⟩)
    (B.chain_real w h (s := s) u a)
  have second := leftover_of_real w h ((B.link_iff w h (s := s) z).mpr no)
    (B.chain_real w h (s := s) v b)
  have few : (leftover w h).card ≤ 1 := by have := B.leftover_count w h; omega
  have e := card_le_one.mp few _ first _ second
  exact a ((σ).injective ((σ).injective e.symm))

theorem chain_two (eq : (splitSides w h).card = (marks w).card) (s : Side w)
    (split : s ∈ splitSides w h) : σ (σ (σ s.val)) = s.val := by
  by_contra no
  have u : (σ).SameCycle s.val (σ s.val) := sameCycle_apply_right.mpr .rfl
  have first := leftover_of_real w h
    ((B.link_iff w h (s := s) (sameCycle_apply_right.mpr u)).mpr ⟨(mem_split w h).mp split,no⟩)
    (B.chain_real w h (s := s) u (lead_ne w h s))
  have := card_pos.mpr ⟨_,first⟩
  have := B.leftover_count w h
  omega

end Tiling

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/TreeLattice.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.ClusterPaths
-- import hoisted: import PolygonDissection.Research.RowGraph.Regular
-- import hoisted: import PolygonDissection.Research.RowGraph.Rooted
-- import hoisted: import PolygonDissection.Research.RowGraph.TreeDifferences

/-! # The local angle lattice and the number of owners on a vertex tree -/
namespace PolygonDissection.Research.RowGraph
open LeafComponentBalance LeafVDComponent CornerDeletion
open scoped Classical

/-- Only the signed vertex demands of this edge's own component enter
the cut calculation, even if all other components contain cycles. -/
theorem tree_subgroup_on {V E : Type*} [Fintype V] [Fintype E]
    (u v : E → V) (w : E → ℝ) (G : AddSubgroup ℝ)
    (e : E) (tree : rank u v (u e) = 0)
    (hd : ∀ x ∈ component u v (u e), demand u v w x ∈ G) : w e ∈ G := by
  obtain ⟨S,sub,ue,ve,other⟩ := single_cut u v e tree
  have h : ∑ x ∈ S, demand u v w x ∈ G := G.sum_mem (fun _ h => hd _ (sub h))
  rw [Rooted.demand_on,Finset.sum_eq_single_of_mem e (Finset.mem_univ e)] at h
  · simpa only [if_pos ue,if_neg ve,sub_zero] using h
  intro i _ hi
  simp only [other i hi,sub_self]

end PolygonDissection.Research.RowGraph

namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open Tiling EndpointGeometry LeafVDComponent
open LeafAngleSupply LeafCornerOccurrences LeafTreeSupport LeafRigidCorners
open scoped Real

local notation "deg" => degree D.source D.target
local notation "mass" => angleSum D.source D.target D.angle
local notation "inc" => incident D.source D.target

variable {B : D.Cluster} (tree : D.disk B)

theorem stars (x) : deg x = (univ.filter (inc x)).card := by
  rw [degree,card_eq_sum_ones,sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases h : D.source e = x
  · simp [incident,h,show D.target e ≠ x from fun t => D.edge_ne _ (h.trans t.symm)]
  simp [incident,h]

theorem owners_bound (x) : deg x ≤ Fintype.card K := by
  have aux {R : K → Set Plane} (e : D.E ≃ IntrinsicCorner R)
      (h : ∀ i, inc x i ↔ (e i).val.2 = D.point x) : deg x ≤ Fintype.card K := by
    rw [D.stars,← card_univ]
    exact card_le_card_of_injOn (fun i => (e i).val.1) (fun _ _ => mem_univ _) (by
      intro i hi j hj eq
      exact e.injective (Subtype.ext (Prod.ext eq
        (((h i).mp (mem_filter.mp hi).2).trans ((h j).mp (mem_filter.mp hj).2).symm))))
  cases t : D.side x
  · exact aux D.leftCorner (D.source_iff x t)
  exact aux D.rightCorner (D.target_iff x t)

theorem angle_limit (e) : D.angle e < 2 := by
  unfold angle
  rw [div_lt_iff₀ Real.pi_pos,rawAngle_turn]
  exact (DirectedAngle.turn_range _ _).2

include tree in
theorem angle_lattice {t : ℝ} (local' : ∀ x ∈ B.val, ∃ z : ℤ, mass x = z * t)
    {x} (hx : x ∈ B.val) {e} (he : inc x e) : ∃ z : ℤ, D.angle e = z * t := by
  let r := D.source e
  have eq : D.cluster r = B := (D.cluster_iff _ _).mpr (he.elim
    (fun h => show D.source e ∈ B.val from h.symm ▸ hx) (fun h => (D.cluster_closed B e).mpr (h.symm ▸ hx)))
  have tr : rank D.source D.target r = 0 := (D.disk_iff r).mp (eq.symm ▸ tree)
  let A := AddSubgroup.zmultiples t
  have mem : D.angle e ∈ A := by
    apply tree_subgroup_on D.source D.target D.angle A e tr
    intro y hy
    have hm : y ∈ B.val := by rw [← eq]; exact hy
    obtain ⟨n,h⟩ := local' _ hm
    have g : mass y ∈ A := AddSubgroup.mem_zmultiples_iff.mpr ⟨n,by rw [zsmul_eq_mul,h]⟩
    rw [D.bipartite.demand_eq]
    split
    · exact A.neg_mem g
    exact g
  obtain ⟨z,h⟩ := AddSubgroup.mem_zmultiples_iff.mp mem
  exact ⟨z,by rw [← zsmul_eq_mul,h]⟩

theorem angle_floor {x} {δ : ℝ} (h : ∀ e, inc x e → δ ≤ D.angle e) :
    (deg x : ℝ) * δ ≤ mass x ∧
    ((deg x : ℝ) * δ = mass x → ∀ e, inc x e → D.angle e = δ) := by
  let S := univ.filter (inc x)
  have b (e) (m : e ∈ S) := h e (mem_filter.mp m).2
  rw [D.stars,angleSum,← sum_filter,← nsmul_eq_mul,← sum_const]
  refine ⟨sum_le_sum b,fun eq e i => ?_⟩
  exact ((sum_eq_sum_iff_of_le b).mp eq e (mem_filter.mpr ⟨mem_univ _,i⟩)).symm

/-- Count a right angle once and a reflex right angle three times.
In particular the difference from the degree is twice a natural number. -/
theorem quarter_count {x} (h : ∀ e, inc x e → D.angle e = 1/2 ∨ D.angle e = 3/2) :
    ∃ k : ℕ, 2 * mass x = ((deg x + 2*k : ℕ) : ℝ) := by
  let S := univ.filter (inc x)
  have e (i) (hi : i ∈ S) :
      2 * D.angle i = 1 + if D.angle i = 3/2 then 2 else 0 := by
    rcases h i (mem_filter.mp hi).2 with m|m <;> rw [m] <;> norm_num
  refine ⟨(S.filter fun i => D.angle i = 3/2).card,?_⟩
  rw [D.stars,angleSum,← sum_filter,mul_sum,sum_congr rfl e,
    sum_add_distrib,← sum_filter,sum_const,sum_const]
  simp only [S,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [mul_comm]

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/Account.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.RowGraph.Due

/-! # A single budget for actual rows and actual angles -/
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

variable {m n : ℕ} (a : Equiangular H m) (b : Equiangular G n)
variable {x y : ℝ}
include a b

theorem weight_sum (sum : x + y = W m n) :
    ∑ C, (D.summary p C).weight m n x y = W m n := by
  have hm := a.size
  have hn := b.size
  simp only [Region.weight,summary,r,sCount]
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_div,← sum_div,← Nat.cast_sum,← Nat.cast_sum,
    D.sum_card,D.sum_card,D.left_size a,D.right_size b,div_self (by positivity : (m : ℝ) ≠ 0),
    div_self (by positivity : (n : ℝ) ≠ 0),mul_one,mul_one,sum]

def residue := (D.marks.card : ℤ) - ∑ C, (D.due p C : ℤ)

theorem decomposition (sum : x + y = W m n) :
    ∑ C, (D.summary p C).defect m n x y + D.residue p =
      ((4 * (Fintype.card K : ℤ) - m - n - 4 + W m n : ℤ) : ℝ) := by
  have e := D.euler_marks
  rw [D.left_size a,D.right_size b] at e
  have h := congrArg (fun z : ℤ => (z : ℝ)) e
  try dsimp at h
  simp only [Region.defect,D.cost_eq,sum_add_distrib,sum_sub_distrib,D.weight_sum p a b sum]
  have C : ∑ i, ((D.summary p i).χ : ℝ) = (euler D.V D.E : ℝ) := by
    rw [← Int.cast_sum]
    exact congrArg Int.cast D.sum_chi
  rw [← mul_sum,C,residue]
  push_cast at h ⊢
  linarith

omit a b
variable (pay : Wiring.Pays (D.wiring p))
include pay

theorem residue_nonneg : 0 ≤ D.residue p := by
  have h := pay.bound
  rw [← D.sum_due,D.tally_marks] at h
  rw [residue,← Nat.cast_sum]
  omega

theorem residue_closed (zero : ∀ c, ((N).record c).Closed → ((N).record c).odd = 0)
    (c : F) (hc : ((N).record c).Closed) : 2 ≤ D.residue p := by
  have h := pay.extra zero ⟨c,hc⟩
  rw [← D.sum_due,D.tally_marks] at h
  rw [residue,← Nat.cast_sum]
  omega

theorem saturated_even (eq : D.residue p = 0) (zero : ∀ C, D.returns p C = 0) :
    2 ∣ D.leftSet.card := by
  have none (c) : ((N).record c).odd = 0 := by
    have h : ((N).record c).odd ≤ D.returns p (D.tag p c) :=
      in_fibre (D.tag p) (fun z => ((N).record z).odd) (x := c) rfl
    exact Nat.eq_zero_of_le_zero (h.trans_eq (zero _))
  have he : (N).tally WalkData.charge = 2 * (N).tally WalkData.marks := by
    rw [← D.sum_due,D.tally_marks]
    rw [residue,← Nat.cast_sum] at eq
    omega
  have e := pay.tight none he
  rw [D.tally_visits] at e
  change 4 ∣ 2 * D.leftSet.card at e
  omega

end Diagram

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/JointBudget.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.JointCount

/-! # Charging shared boundary points to owner-labelled vertices

The shore surplus counts all straight marks, all split host corners
and any excess over degree two elsewhere. A joint needs two owners.
-/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open LeafTreeSupport LeafRigidCorners LeafCornerOccurrences

abbrev surplus (k : Bool) :=
  shoreSurplus D.source D.target D.leftSet D.rightSet D.angle D.side k

/-- If only shore `k` has corners, it spends the interior angles
and the opposite shore spends the complementary reflex angles. -/
theorem pure_surplus (C : D.Cluster) (k t : Bool) {j : ℕ}
    (turn : ∀ x ∈ D.hostSet k, D.turn x = 2 / (j:ℝ))
    (none : (C.val ∩ D.hostSet (!k)).card = 0) :
    2 * ((∑ x ∈ C.val, D.surplus t x : ℤ) : ℝ) =
      (if k = t then 1 - 2 / (j:ℝ) else 1 + 2 / (j:ℝ)) * (C.val ∩ D.hostSet k).card -
        2 * chi D.source C.val + D.eCount C := by
  have h := D.bipartite.shore_surplus t C.val (D.cluster_closed C)
  have eq := sum_regular_turn (turn := D.turn) (m := j) (C.val ∩ D.hostSet k)
    (fun x hx => turn x (mem_inter.mp hx).2)
  rw [mul_div_right_comm] at eq
  unfold surplus eCount marks
  cases k <;> cases t <;>
    simp only [hostSet,Bool.not_true,Bool.not_false,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false]
      at eq none h ⊢ <;>
    rw [eq,card_eq_zero.mp none,sum_empty,card_empty,Nat.cast_zero] at h <;>
    linarith only [h]

/-- The same Euler cost applies to any subset of a shore's straight
marks and split host corners. Interior marks need not be contacts. -/
theorem site_budget (C : D.Cluster) (k : Bool) (S : Finset D.V)
    (counted : ∀ y ∈ S, D.side y = k ∧ (y ∈ D.hostSet k ∨ y ∈ D.marks) ∧
      2 ≤ degree D.source D.target y) {j : ℕ}
    (turn : ∀ x ∈ D.hostSet k, D.turn x = 2 / (j:ℝ))
    (none : (C.val ∩ D.hostSet (!k)).card = 0) :
    2 * ((C.val ∩ S).card : ℝ) ≤
      (1 - 2 / (j:ℝ)) * (C.val ∩ D.hostSet k).card -
        2 * chi D.source C.val + D.eCount C := by
  have eq := D.pure_surplus C k k turn none
  rw [if_pos rfl] at eq
  rw [← eq]
  have bound : ((C.val ∩ S).card : ℤ) ≤ ∑ x ∈ C.val, D.surplus k x := by
    apply D.bipartite.sites_le_surplus D.genuine
    intro x hx
    obtain ⟨t,c,d⟩ := counted x hx
    exact ⟨t,c.elim (fun j => Or.imp_right Or.inl ((D.host_iff x k).mp j).1)
      (fun j => .inr (.inr j)),d⟩
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast bound) (by norm_num)

theorem joint_budget (C : D.Cluster) (k : Bool) {j : ℕ}
    (turn : ∀ x ∈ D.hostSet k, D.turn x = 2 / (j:ℝ))
    (none : (C.val ∩ D.hostSet (!k)).card = 0) :
    2 * ((C.val ∩ D.joints k).card : ℝ) ≤
      (1 - 2 / (j:ℝ)) * (C.val ∩ D.hostSet k).card -
        2 * chi D.source C.val + D.eCount C :=
  D.site_budget C k (D.joints k) (fun _ h =>
    ⟨((D.mem_joints _ _).mp h).1,D.joint_type h,D.joint_degree h⟩) turn none

/-- A component with corners on just one shore may force a straight
mark on the other shore. No upper bound on vertex degrees is used. -/
theorem opposite_mark (C : D.Cluster) (k : Bool) {j : ℕ}
    (turn : ∀ x ∈ D.hostSet k, D.turn x = 2 / (j:ℝ))
    (none : (C.val ∩ D.hostSet (!k)).card = 0)
    (large : (1 - 2 / (j:ℝ)) * (C.val ∩ D.hostSet k).card <
      2 * chi D.source C.val + D.eCount C) :
    ∃ x ∈ C.val, x ∈ D.marks ∧ D.side x = !k := by
  by_contra! h
  have all : C.val ∩ (D.marks.filter (fun y => D.side y = k)) = C.val ∩ D.marks := by
    ext x
    simp only [mem_inter,mem_filter]
    exact ⟨fun m => ⟨m.1,m.2.1⟩,fun ⟨m,t⟩ => ⟨m,t,by
      have := h x m t
      cases k <;> simpa using this⟩⟩
  have b := D.site_budget C k (D.marks.filter (fun y => D.side y = k)) (fun y hy => by
    obtain ⟨m,e⟩ := mem_filter.mp hy
    have z := (D.mem_marks y).mp m
    exact ⟨e,.inr m,D.bipartite.ordinary_degree D.genuine y z.1 z.2.1⟩)
      turn none
  rw [all] at b
  unfold eCount at *
  linarith

end
end PolygonDissection.Research.RowGraph.Diagram
end
