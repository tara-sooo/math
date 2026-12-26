-- MODIFIED source layout / imports for Lean 4.32.2 by the RegularJordan port.
-- Based on Kaito Ariga, kanicoro0/regular-polygon-dissection, 757b4a18eea87584707afe09edc34cd3d36325cd.
-- Apache-2.0. See the vendor license and attribution.
import PortedPolygonal.Chunk001
import PortedPolygonal.Chunk003
import PortedPolygonal.Chunk004
import PortedPolygonal.Chunk005
import PortedPolygonal.Chunk007
import PortedPolygonal.Chunk008
import PortedPolygonal.Chunk009
import PortedPolygonal.Chunk010

section
-- Source: PolygonDissection/Research/RowGraph/InscribedPiece.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.RowGraph.ChordAngles
-- import hoisted: import PolygonDissection.Research.RowGraph.Exceptional
-- import hoisted: import PolygonDissection.Research.RowGraph.SideChain
-- import hoisted: import PolygonDissection.Research.RowGraph.FromDissection
-- import hoisted: import PolygonDissection.Research.RowGraph.RationalTurns
-- import hoisted: import PolygonDissection.Research.RowGraph.Circumcircle

/-! # A piece must have a new vertex

Read the two true edges of an actual angular incidence without
discarding its owner. If all the vertices are original corners of
one of the hosts then the angular readout is on its angle grid.
-/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open LeafTruePermutation LeafTrueRuns LeafTrueEdges LeafRigidCorners
open LeafRealAngleFiber EndpointGeometry RegularHull
open scoped Real

variable {m n : ℕ} {L M : ℝ} {i : K}

theorem right_angle (e : D.E) : ∃ x y z, trueEdge (Q (D.owner e)) x y ∧
    trueEdge (Q (D.owner e)) x z ∧
    D.angle e = DirectedAngle.turn (vector x y) (vector x z) / π := by
  let a := raw D.s.data D.s.cornerEquivalence (D.rightCorner e)
  obtain ⟨b,hb⟩ := (truePerm D.s.data).surjective a
  have o : D.s.edges.owner (truePerm D.s.data b) = some (D.owner e) := by
    rw [hb]
    exact (raw_coordinates _ _ D.s.corner_coordinates (D.rightCorner e)).1
  have ob : D.s.edges.owner b = some (D.owner e) := (nextTrue_owner _ _).symm.trans o
  refine ⟨_,_,_,Tiling.actual_step D.s o,RegularHull.reverse (Tiling.actual_step D.s ob),?_⟩
  rw [D.angle_right]
  change LeafAngleSupply.rawAngle D.s.data a.val / π = _
  rw [← hb,chord_angle]
  rfl

theorem inscribed_angle (b : Regular G n M) (e : D.E)
    (old : ∀ p, trueCorner (Q (D.owner e)) p → trueCorner G p) :
    ∃ z : ℤ, (n:ℝ) * D.angle e = z := by
  obtain ⟨p,q,r,f,g,h⟩ := D.right_angle e
  have x := old p f.2.1
  have y := old q f.2.2.1
  have z := old r g.2.2.1
  obtain ⟨c,a,nz,_,k⟩ := (characterization b.size).mp ⟨D.right.host,D.right.convex,b⟩
  rw [k] at x y z
  obtain ⟨i,rfl⟩ := listed _ nz b.size x
  obtain ⟨j,rfl⟩ := listed _ nz b.size y
  obtain ⟨l,rfl⟩ := listed _ nz b.size z
  rw [h]
  exact inscribed nz i j l f.1 g.1

open Aligned Conjugates

/-- Each of these owners has a true corner not among the vertices of G.
The points on different pieces need not be different. -/
def freshOwners (G : Set Plane) (Q : K → Set Plane) : Finset K :=
  univ.filter fun i => ∃ p, trueCorner (Q i) p ∧ ¬ trueCorner G p

include D in
theorem three_with_new_corner {A : Subfield ℝ} (a : Regular H m L) (b : Regular G n M)
    (ha : 2 / (m:ℝ) ∈ allowed A) (hb : 2 / (n:ℝ) ∈ allowed A)
    (out : M/L ∉ A) (step : 1/(n:ℝ) ∈ allowed A) :
    3 ≤ (freshOwners G Q).card := by
  apply (D.three_exceptional a b ha hb out).trans
  apply card_le_card
  intro i hi
  obtain ⟨e,he,bad⟩ := (D.mem_exceptional _).mp hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra! old
  obtain ⟨z,eq⟩ := D.inscribed_angle b e (he.symm ▸ old)
  have np : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := b.size; omega)
  apply bad
  convert (allowed A).zsmul_mem step z using 1
  rw [zsmul_eq_mul,← eq]
  field_simp <;> try ring

include D in
/-- At n = 6 the half-step requires only a quarter-turn and
the given exterior turn, even for the exceptional pair (3,6). -/
theorem hexagon_fresh (a : Regular H m L) (b : Regular G 6 M) (ne : m ≠ 6) :
    3 ≤ (freshOwners G Q).card := by
  obtain ⟨A,ha,hb,out⟩ := D.separated a b ne
  apply D.three_with_new_corner a b ha hb out
  convert (allowed A).sub_mem (quarter_turn A) hb using 1
  norm_num

include D in
theorem fresh_except_twelve (a : Regular H m L) (b : Regular G n M) (lt : m < n)
    (v : ¬ (m = 4 ∧ n = 12)) :
    3 ≤ (freshOwners G Q).card := by
  by_cases u : m = 3 ∧ n = 6
  · rcases u with ⟨rfl,rfl⟩
    exact D.hexagon_fresh a b lt.ne
  apply D.three_with_new_corner a b (base_turn (by have := a.size; omega))
    (base_turn (by have := b.size; omega))
    (outside_of_lt a.size lt u v (normalize a.pos (D.area_eq a b)))
  simpa using rational_turn (1/n)

theorem fresh_all (three : Fintype.card K = 3) (h : 3 ≤ (freshOwners G Q).card) (i : K) :
    ∃ p, trueCorner (Q i) p ∧ ¬ trueCorner G p := by
  have eq := eq_univ_of_card _ (le_antisymm (card_le_univ _) (three.symm ▸ h))
  have h : i ∈ freshOwners G Q := eq.symm ▸ mem_univ i
  simp only [freshOwners,mem_filter,mem_univ,true_and] at h
  exact h

include D in
theorem new_corner_six (a : Regular H m L) (b : Regular G 6 M) (lt : m < 6)
    (three : Fintype.card K = 3) (i : K) :
    ∃ p, trueCorner (Q i) p ∧ ¬ trueCorner G p :=
  fresh_all three (D.hexagon_fresh a b lt.ne) i

include D in
theorem new_corner (a : Regular H m L) (b : Regular G n M) (lt : m < n)
    (_u : ¬ (m = 3 ∧ n = 6)) (v : ¬ (m = 4 ∧ n = 12))
    (three : Fintype.card K = 3) (i : K) :
    ∃ p, trueCorner (Q i) p ∧ ¬ trueCorner G p :=
  fresh_all three (D.fresh_except_twelve a b lt v) i

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/Intrinsic.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Circumcircle

/-! # Recognizing a regular polygon without assuming convexity -/
namespace PolygonDissection.Research.RowGraph
open ProblemStatement LeafRawPlacement LeafProjectedArea LeafTrueEdges LeafRigidCorners
open CommonEdgeOwners EndpointGeometry RegularHull Aligned
open Equiv Equiv.Perm
open scoped Classical BigOperators ComplexConjugate Real
noncomputable section

variable {H : Set Plane} {m : ℕ} {L : ℝ}

/-- Recover the intrinsic hypothesis of the dissection theorems. -/
theorem TurnBound.regular (h : TurnBound H m) (s : SimplePolygon H) (size : 3 ≤ m)
    (count : Nat.card {p // trueCorner H p} ≤ m) (a : Equilateral H L) :
    RowGraph.Regular H m L := by
  obtain ⟨c,b,hb,rfl,rfl⟩ := RegularHull.of_turnBound_le s size count h a
  exact RegularHull.regular c hb size

namespace RegularHull

theorem of_turns {X : Type*} (s : SimplePolygon H) (size : 3 ≤ m) (a : Equilateral H L)
    (σ : Equiv.Perm X) (z : X → Plane)
    (side : ∀ i, trueEdge H (z i) (z (σ i)))
    (turn : (∀ i, dir (vector (z (σ i)) (z (σ (σ i)))) =
        step m * dir (vector (z i) (z (σ i)))) ∨
      (∀ i, dir (vector (z (σ i)) (z (σ (σ i)))) =
        conj (step m) * dir (vector (z i) (z (σ i))))) (x : X) :
    ∃ c b : ℂ, b ≠ 0 ∧ sideLength b m = L ∧ H = polygon c b m := by
  rcases turn with plus|minus
  · refine canonical_of_sides s size a σ.symm z (fun i => ?_) (fun i => ?_) x
    · simpa only [Equiv.apply_symm_apply] using RegularHull.reverse (side (σ.symm i))
    have neg (j) : dir (vector (z j) (z (σ.symm j))) =
        -dir (vector (z (σ.symm j)) (z (σ (σ.symm j)))) := by
      rw [← dir_neg (vector_ne (side _).1),Equiv.apply_symm_apply,vector_diff,vector_diff,neg_sub]
    rw [neg (σ.symm i),neg i,mul_neg,neg_inj]
    have h := plus (σ.symm (σ.symm i))
    rw [Equiv.apply_symm_apply] at h
    rw [h,← mul_assoc,unit_cancel (u := step m) (rot_norm _),one_mul,Equiv.apply_symm_apply]
  exact canonical_of_sides s size a σ z side minus x

/-- Even a bound on the unsigned local turns is enough. The boundary
is read on the single piece of the trivial dissection. -/
theorem from_turnBound (s : SimplePolygon H) (size : 3 ≤ m)
    (count : Nat.card {p // trueCorner H p} = m)
    (bound : TurnBound H m) (a : Equilateral H L) :
    ∃ c b : ℂ, b ≠ 0 ∧ sideLength b m = L ∧ H = polygon c b m :=
  of_turnBound_le s size count.le bound a

theorem intrinsic (size : 3 ≤ m) :
    SimplePolygon H ∧ RowGraph.Regular H m L ↔
      ∃ c b : ℂ, b ≠ 0 ∧ sideLength b m = L ∧ H = polygon c b m := by
  refine ⟨fun ⟨s,a⟩ => from_turnBound s size a.count a.turnBound a.toEquilateral,?_⟩
  rintro ⟨c,b,hb,rfl,rfl⟩
  exact ⟨simple c hb size,regular c hb size⟩

end RegularHull

theorem Regular.convex (a : RowGraph.Regular H m L) (s : SimplePolygon H) : Convex ℝ H := by
  obtain ⟨c,b,_,_,rfl⟩ := (intrinsic a.size).mp ⟨s,a⟩
  exact RegularHull.convex c b m

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/OneSeam.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.RightBlocks
-- import hoisted: import PolygonDissection.Research.RowGraph.ShoreAccount
-- import hoisted: import PolygonDissection.Research.RowGraph.Passage

/-! # Closed circuits on rows split exactly once -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)

theorem mark_count : W.tally WalkData.marks = (univ.filter W.mark).card := by
  rw [tally,W.total_marks,sum_boole,Nat.cast_id]

theorem class_marks (c) : (W.record c).marks =
    ((univ.filter W.mark).filter fun i => W.cut.cls (i,true) = c).card := by
  simp only [record,fibre,sum_boole,Nat.cast_id,filter_filter]
  congr 1
  ext
  simp [and_comm]

omit [Fintype I] in
theorem other_end {i} (m : W.mark i) :
    W.cut.cls (W.next i,false) = W.cut.cls (i,true) := W.class_step m.2

/-- If each interval has an exposed end, any closed circuit consists
of *all* unexposed ports. In particular there can be only one.
No length ratio, prescribed number of rows or common shore is needed. -/
theorem closed_iff_unexposed {α : ℝ} (o : W.Ordered α) (conn : W.Connected)
    (ex : ∀ i, W.Exposed i) {c} (cl : (W.record c).Closed) (d : I × Bool) :
    W.cut.cls d = c ↔ W.join d ≠ d := by
  have free := (W.is_closed _).mp cl
  let p (i : I) := ∃ b, W.cut.cls (i,b) = c
  have atPort (i b) (h : W.join (i,b) ≠ (i,b)) : p i ↔ W.cut.cls (i,b) = c := by
    refine ⟨fun ⟨a,e⟩ => ?_,fun t => ⟨_,t⟩⟩
    obtain ⟨t,g⟩ := ex i
    have ne : b ≠ t := by rintro rfl; exact h g
    have na : a ≠ t := by rintro rfl; exact free _ e g
    rwa [Bool.eq_not_of_ne ne,← Bool.eq_not_of_ne na]
  have step (i) (m : ¬ W.gap i) : p i = p (W.next i) := by
    have h : W.join (W.next i,false) ≠ (W.next i,false) := by
      rw [Ne,W.join_eq]
      change ¬W.gap (W.next.symm (W.next i))
      rwa [Equiv.symm_apply_apply]
    rw [propext (atPort i true (mt (W.join_eq _).mp m)),propext (atPort _ _ h),W.class_step m]
  have go (i) : p i → p (W.swap i) := fun ⟨b,h⟩ => ⟨_,(W.cut.cls_move (i,b)).trans h⟩
  obtain ⟨⟨x,k⟩,e⟩ := W.cut.cls_onto c
  refine ⟨free d,fun h => (atPort d.1 d.2 h).mp ?_⟩
  rw [← W.constant conn p (W.unbroken o p step) (fun i =>
    propext ⟨go _,fun t => W.swap_inv i ▸ go _ t⟩) x d.1]
  exact ⟨k,e⟩

/-- A local criterion for a closed circuit. With an exposed port on
every interval and at least one internal connection, it suffices to
check whether each paired port is exposed at the same time. -/
theorem loop_iff_exposure {α : ℝ} (o : W.Ordered α) (conn : W.Connected)
    (ex : ∀ i, W.Exposed i) (internal : ∃ d, W.join d ≠ d) :
    W.Loop ↔ ∀ d, W.join (W.move d) = W.move d ↔ W.join d = d := by
  constructor
  · rintro ⟨c,t⟩ d
    have port := W.closed_iff_unexposed o conn ex t
    exact not_iff_not.mp ((port _).symm.trans
      ((iff_of_eq (congrArg (· = c) (W.cut.cls_move d))).trans (port d)))
  obtain ⟨d,h⟩ := internal
  intro m
  let p x := W.join x = x
  have fix (x) : p (W.join x) = p x := propext W.join_inv.injective.eq_iff
  refine ⟨_,(W.is_closed (W.cut.cls d)).mpr (fun x e f => h ?_)⟩
  exact Eq.mp (reach_invariant _ _ p (fun x => propext (m x)) fix ((W.cut.cls_eq _ _).mp e.symm)) f

/-- The unique closed circuit in such a component contains every
mark, even when the two exteriors are both present. -/
theorem exposed_parity {α : ℝ} (o : W.Ordered α) (conn : W.Connected)
    (ex : ∀ i, W.Exposed i) (loop : W.Loop) :
    W.oddCycles = W.tally WalkData.marks % 2 := by
  obtain ⟨c,t⟩ := loop
  have port := W.closed_iff_unexposed o conn ex t
  have all (i) (m : W.mark i) := (port (i,true)).mpr (mt (W.join_eq _).mp m.2)
  have nc : (W.record c).crosses = 0 := if_neg (fun h => h.1.ne' t.1)
  rw [oddCycles,tally,sum_eq_single c]
  · rw [if_pos t,WalkData.odd_eq _ nc,W.mark_count,W.class_marks,
      filter_true_of_mem (fun i m => all i (mem_filter.mp m).2)]
  · intro i _ n
    apply if_neg
    intro h
    obtain ⟨d,rfl⟩ := W.cut.cls_onto i
    exact n ((port d).mpr ((W.is_closed _).mp h d rfl))
  exact fun n => (n (mem_univ _)).elim

variable {α : ℝ} (o : W.Ordered α) {k : Bool} (sp : W.AllSplit k)
    (off : ¬W.Meets (!k)) (paid : W.sides k = W.tally WalkData.marks)
include o sp off paid

theorem exposed_split (i) : W.Exposed i := by
  by_cases h : W.join (i,false) = (i,false)
  · exact ⟨_,h⟩
  exact ⟨_,(W.split_ends o sp off paid i).2.1.mpr h⟩

/-- Every interval has just one unexposed end. A closed circuit
therefore propagates across both the row and the interval pairing,
whatever the reversal bits. This holds for any number of rows. -/
theorem closed_split (conn : W.Connected) {c} (cl : (W.record c).Closed) :
    ∀ i, W.mark i → W.cut.cls (i,true) = c := by
  exact fun i m => (W.closed_iff_unexposed o conn (W.exposed_split o sp off paid) cl _).mpr (mt (W.join_eq _).mp m.2)

/-- If there is a closed circuit, its odd count is precisely the
parity of the number of sides. -/
theorem closed_odd_count (conn : W.Connected) (loop : W.Loop) :
    W.oddCycles = W.sides k % 2 := by
  rw [paid,W.exposed_parity o conn (W.exposed_split o sp off paid) loop]

/-- A single split side with reversed pairing closes at its mark. -/
theorem single_closed (one : W.sides k = 1) (rev : ∀ i, W.flip i = true) : W.Loop := by
  have count : (univ.filter W.mark).card = 1 := (W.mark_count.symm.trans paid.symm).trans one
  obtain ⟨i,h⟩ := card_eq_one.mp count
  have mi : W.mark i := (mem_filter.mp (show i ∈ _ from h.symm ▸ mem_singleton_self i)).2
  have only (j) (mj : W.mark j) : j = i := mem_singleton.mp
    (h ▸ (show j ∈ univ.filter W.mark from mem_filter.mpr ⟨mem_univ _,mj⟩))
  have g : W.gap (W.swap i) := by
    apply (W.split_rows o sp off paid (W.swap i)).2.1.resolve_right
    exact fun m => W.swap_ne i (only _ m)
  have e := only _ (sp _ g (W.split_rows o sp off paid _).1)
  have t : W.swap i = W.next i := by
    exact (W.split_rows o sp off paid (W.swap i)).2.2.symm.trans (congrArg W.next e)
  refine ⟨_,W.paired_closed (d := (i,true)) ?_⟩
  rw [show W.join (i,true) = W.join (W.port i true) from rfl,W.join_port,if_neg mi.2]
  simp [Track.port,move,rev,t]

omit o sp off paid
variable (split : W.AllSplit true)
variable (h : ∀ b, (W.part b).Bounds)
include h

theorem right_limit (mix : ¬W.Separated) (size : W.sides true = 3) :
    (∑ b ∈ W.rightOnly, (W.part b).sides true) ≤ 2 := by
  obtain ⟨b,t⟩ := not_forall.mp mix
  have m := not_not.mp t
  have e := sum_sdiff (f := fun j => (W.part j).sides true) (subset_univ W.leftBlocks)
  rw [W.sum_sides h,size] at e
  have pos := ((h b).rim _).mp m.2
  have k := single_le_sum (f := fun j => (W.part j).sides true)
    (fun _ _ => Nat.zero_le _) (W.in_left.mpr m.1)
  have d : 0 < ∑ j ∈ W.leftBlocks, (W.part j).sides true := pos.trans_le k
  exact Nat.le_of_lt_succ ((lt_add_of_pos_right _ d).trans_eq e)

include o split

/-- There are at most two sides left. Apply the same parity count as
for the even rim, now charging a complete side for every odd circuit. -/
theorem right_singleton (tight : W.TightRight) (mix : ¬W.Separated)
    (size : W.sides true = 3) (odd : W.rightOdd % 2 = 1) (no : ¬W.SameOrder true) :
    ∃ b ∈ W.rightOnly, (W.part b).sides true = 1 ∧
      ∀ j, j ≠ b → j ∈ W.leftBlocks := by
  have count := W.right_limit h mix size
  have exposed {i} (m : W.block i ∈ W.rightOnly) : W.kind i = true ∧ W.Exposed i := by
    obtain ⟨k,a,_⟩ := W.right_end o split tight m
    refine ⟨k,?_⟩
    by_cases t : W.join (i,false) = (i,false)
    · exact ⟨_,t⟩
    exact ⟨_,a.mpr t⟩
  have same (j) (t : j ∈ W.rightOnly) :
      (W.part j).sides true % 2 = (W.part j).oddCycles % 2 := by
    let V := W.part j
    have r := W.ordered_part j o
    have n := W.in_right.mp t
    by_cases h : V.Loop
    · rw [V.closed_odd_count r (split.restrict _) n (tight _ t) (W.connected_part j) h]
      exact (Nat.mod_mod _ _).symm
    have z : V.oddCycles = 0 := V.odd_cycles_zero.mpr fun c m => (h ⟨c,m⟩).elim
    have one : V.sides true ≠ 1 := by
      intro one
      apply h
      apply V.single_closed r (split.restrict j) n (tight j t) one
      intro i
      have l := exposed (i := i.val) (i.property.symm ▸ t)
      have u := exposed (i := W.swap i.val) (by rw [W.block_swap,i.property]; exact t)
      exact W.reversed no l.1 u.1 l.2 u.2
    have small : V.sides true ≤ 2 :=
      (single_le_sum (f := fun j => (W.part j).sides true) (fun _ _ => Nat.zero_le _) t).trans count
    change V.sides true % 2 = V.oddCycles % 2
    omega
  obtain ⟨b,m,one,nil⟩ := single_odd _ _ count odd same
  refine ⟨b,m,one,fun j ne => W.in_left.mpr ?_⟩
  by_contra v
  have t := W.in_right.mpr v
  exact ((h j).rim true |>.mp (W.right_meets h tight t)).ne' (nil _ t ne)

end Wiring

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/Standard.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.RowGraph.Circumcircle

/-! # Reading the intrinsic data in a Euclidean frame

A regular host with side length L can be placed with its first side
from (0,0) to (L,0). All side lengths and rigid motions use PD's
squared Euclidean distance on the pair of real coordinates.
-/
namespace PolygonDissection.Research.RowGraph.RegularHull
open ProblemStatement Aligned Conjugates
open scoped Classical BigOperators ComplexConjugate Real
noncomputable section

variable {n : ℕ} {c a : ℂ}

variable {L : ℝ} {H : Set Plane}

def turnMap (o u : ℂ) : Plane →ᵃ[ℝ] Plane where
  toFun p := pt (o + u * coord p)
  linear := {
    toFun := fun p => pt (u * coord p)
    map_add' := by
      intro x y
      apply coord_injective
      change u * (coord x + coord y) = u * coord x + u * coord y
      ring
    map_smul' := by
      intro x y
      apply Prod.ext <;> simp [pt,coord] <;> ring }
  map_vadd' := by
    intro x y
    apply coord_injective
    change o + u * (coord y + coord x) = u * coord y + (o + u * coord x)
    ring

theorem sq_norm (p q : Plane) : sqDist p q = ‖coord p - coord q‖ ^ 2 := by
  rw [Complex.sq_norm]
  simp [sqDist,Complex.normSq_apply,coord,pow_two]

def turnMotion (o u : ℂ) (h : ‖u‖ = 1) : RigidMotion where
  toEquiv := {
    toFun := turnMap o u
    invFun := fun p => pt ((coord p - o) / u)
    left_inv := by
      have hu : u ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; norm_num)
      intro x
      apply coord_injective
      change (o + u * coord x - o) / u = coord x
      rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hu]
    right_inv := by
      have hu : u ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; norm_num)
      intro x
      apply coord_injective
      change o + u * ((coord x - o)/u) = coord x
      rw [mul_div_cancel₀ _ hu,add_sub_cancel] }
  preserves := by
    intro x y
    rw [sq_norm,sq_norm]
    change ‖(o + u * coord x) - (o + u * coord y)‖ ^ 2 = _
    rw [add_sub_add_left_eq_sub,← mul_sub,norm_mul,h,one_mul]

theorem place (o u : ℂ) (hu : ‖u‖ = 1) (c a : ℂ) (n : ℕ) :
    RigidImage (polygon c a n) (polygon (o + u*c) (u*a) n) := by
  refine ⟨turnMotion o u hu,?_⟩
  change turnMap o u '' convexHull ℝ (Set.range (vertex c a n)) = _
  rw [AffineMap.image_convexHull,← Set.range_comp]
  unfold polygon
  apply congrArg (convexHull ℝ)
  apply congrArg Set.range
  funext i
  apply coord_injective
  change o + u * (c + a * step n ^ i.val) = (o + u*c) + u*a * step n ^ i.val
  ring

def radius (n : ℕ) (L : ℝ) := (L : ℂ) / (step n - 1)
def standard (n : ℕ) (L : ℝ) := polygon (-(radius n L)) (radius n L) n

theorem standard_image (s : SimplePolygon H) (cv : Convex ℝ H) (r : Regular H n L) :
    RigidImage (standard n L) H := by
  obtain ⟨d,b,hb,eq,rfl⟩ := (characterization r.size).mp ⟨s,cv,r⟩
  let u := b * (step n - 1) / L
  have h : ‖u‖ = 1 := by
    unfold u
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg r.pos.le]
    exact (div_eq_one_iff_eq r.pos.ne').mpr eq
  have t : u * radius n L = b := by
    have k := forward_step r.size
    have l : (L:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r.pos.ne'
    unfold u radius
    field_simp <;> try ring
  have g := place (d+b) u h (-(radius n L)) (radius n L) n
  rwa [mul_neg,t,add_neg_cancel_right] at g

theorem on_standard (h : 3 ≤ n) (L : ℝ) (i : Fin n) :
    vertex (-radius n L) (radius n L) n i =
      pt (L * ∑ j ∈ Finset.range i.val, step n ^ j) := by
  have e := geom_sum_mul (step n) i.val
  apply coord_injective
  change -(radius n L) + radius n L * step n ^ i.val = _
  rw [coord_pt,show -radius n L + radius n L * step n ^ i.val =
    radius n L * (step n ^ i.val - 1) by ring,← e]
  have ne := forward_step h
  unfold radius
  field_simp <;> ring

theorem step_three : step 3 = ⟨-1/2,Real.sqrt 3 / 2⟩ := by
  apply Complex.ext <;> rw [step,show 2/(↑(3:ℕ):ℝ)*π = π-π/3 by push_cast;ring]
  · rw [re_rot,Real.cos_pi_sub,Real.cos_pi_div_three]
    dsimp
    ring
  rw [im_rot,Real.sin_pi_sub,Real.sin_pi_div_three]

theorem step_six : step 6 = ⟨1/2,Real.sqrt 3 / 2⟩ := by
  apply Complex.ext <;> rw [step,show 2/(↑(6:ℕ):ℝ)*π = π/3 by push_cast;ring]
  · rw [re_rot,Real.cos_pi_div_three]
  rw [im_rot,Real.sin_pi_div_three]

theorem slope_six : slope (step 6) = Real.sqrt 3 := by
  rw [Aligned.slope,step_six]
  change (1+(1:ℝ)/2)/(Real.sqrt 3/2) = _
  field_simp
  nlinarith [Real.sq_sqrt (by positivity : (0:ℝ) ≤ 3)]

theorem slope_three : 3 * slope (step 3) = Real.sqrt 3 := by
  rw [Aligned.slope,step_three]
  change 3*((1+(-1:ℝ)/2)/(Real.sqrt 3/2)) = _
  field_simp
  nlinarith [Real.sq_sqrt (by positivity : (0:ℝ) ≤ 3)]

theorem standard_three (L : ℝ) : standard 3 L = triangle L := by
  unfold standard polygon triangle
  apply congrArg (convexHull ℝ)
  have zero : vertex (-radius 3 L) (radius 3 L) 3 0 = (0,0) := by
    rw [on_standard (by decide)]
    simp [pt]
  have one : vertex (-radius 3 L) (radius 3 L) 3 1 = (L,0) := by
    rw [on_standard (by decide)]
    simp [pt]
  have two : vertex (-radius 3 L) (radius 3 L) 3 2 = (L/2,Real.sqrt 3*L/2) := by
    rw [on_standard (by decide)]
    ext <;> norm_num [pt,Finset.sum_range_succ,step_three] <;> ring
  ext p
  simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [zero,one,two]
  rintro (rfl|rfl|rfl)
  · exact ⟨0,zero⟩
  · exact ⟨1,one⟩
  exact ⟨2,two⟩

theorem standard_four (h : 0 ≤ L) : standard 4 L = square L := by
  have e : Set.range (vertex (-radius 4 L) (radius 4 L) 4) =
      ({0,L} : Set ℝ) ×ˢ ({0,L} : Set ℝ) := by
    have zero : vertex (-radius 4 L) (radius 4 L) 4 0 = (0,0) := by
      rw [on_standard (by decide)]
      simp [pt]
    have one : vertex (-radius 4 L) (radius 4 L) 4 1 = (L,0) := by
      rw [on_standard (by decide)]
      simp [pt]
    have two : vertex (-radius 4 L) (radius 4 L) 4 2 = (L,L) := by
      rw [on_standard (by decide)]
      norm_num [pt,Finset.sum_range_succ]
    have three : vertex (-radius 4 L) (radius 4 L) 4 3 = (0,L) := by
      rw [on_standard (by decide)]
      rw [show (3 : Fin 4).val = 3 from rfl,Finset.sum_range_succ]
      norm_num [pt,Finset.sum_range_succ,Complex.I_sq]
    ext ⟨x,y⟩
    simp only [Set.mem_range,Set.mem_prod,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨i,k⟩
      fin_cases i <;> simp [zero,one,two,three] at k <;> rcases k with ⟨rfl,rfl⟩ <;> simp
    rintro ⟨rfl|rfl,rfl|rfl⟩
    · exact ⟨0,zero⟩
    · exact ⟨3,three⟩
    · exact ⟨1,one⟩
    exact ⟨2,two⟩
  rw [standard,polygon,e,convexHull_prod,convexHull_pair,segment_eq_Icc h]
  ext p
  exact and_assoc

end
end PolygonDissection.Research.RowGraph.RegularHull
end

section
-- Source: PolygonDissection/Research/RowGraph/Candidates.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.FewContacts

/-! # Reduction to three pairs using only the number of boundary changes

The general lower bound first forces both counts below seven.
At equality with the angle term strictly larger than the common
divisor, both counts would have to be five. This avoids *all*
diagonal or diameter estimates for pentagons.
-/
namespace PolygonDissection.Research.RowGraph
open ProblemStatement
open scoped Classical
noncomputable section

variable {H G : Set Plane} {m n k : ℕ} {L M : ℝ}

/-- The numerical part of the reduction, stated for the smaller side first. -/
theorem candidates_of_small (hm : 3 ≤ m) (lt : m < n)
    (h : m+n+6 ≤ 4*3 + W m n)
    (strict : m.gcd n < W m n → max m n ≤ 6 → m+n+6 < 4*3 + W m n) :
    (m = 3 ∧ n = 4) ∨ (m = 3 ∧ n = 6) ∨ (m = 4 ∧ n = 6) := by
  have hn : 3 ≤ n := by omega
  have cap := (each_side_le (k := 3) hm hn h).2
  have small : n ≤ 6 := by
    by_contra! big
    have an : A n ≤ 2 := by have := A_cases hn; omega
    have am : A m ≤ m-2 := Nat.gcd_le_left _ (by omega)
    have gc : m.gcd n ≤ m := Nat.gcd_le_left _ (by omega)
    unfold W at h
    omega
  by_cases five : n = 5
  · subst n
    rcases (show m = 3 ∨ m = 4 by omega) with rfl|rfl <;>
      exact (not_lt_of_ge (by decide) (strict (by decide) (by decide))).elim
  by_cases pent : m = 5
  · have hex : n = 6 := by omega
    subst m n
    exact (not_lt_of_ge (by decide) (strict (by decide) (by decide))).elim
  omega

namespace Diagram
variable {K : Type*} [Fintype K] {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)
variable (a : Regular H m L) (b : Regular G n M) (ne : m ≠ n)
include D a b

include ne in
theorem strict_small (win : m.gcd n < W m n) (small : max m n ≤ 6) :
    m+n+6 < 4 * Fintype.card K + W m n := by
  have le := D.bound a b ne
  have room := D.room_at_equality a b ne win
  omega

/-- One actual pair of placements, with an arbitrary finite owner type. -/
theorem three_candidates (lt : m < n) (hk : Fintype.card K ≤ 3) :
    Fintype.card K = 3 ∧ ((m = 3 ∧ n = 4) ∨ (m = 3 ∧ n = 6) ∨ (m = 4 ∧ n = 6)) := by
  have eq := hk.antisymm (D.three a b lt.ne)
  have le := D.bound a b lt.ne
  exact ⟨eq,candidates_of_small a.size lt (by omega)
    (fun win small => by rw [← eq];exact D.strict_small a b lt.ne win small)⟩

end Diagram

variable (p : SimplePolygon H) (q : SimplePolygon G) (u : Convex ℝ H) (v : Convex ℝ G)
    (a : Regular H m L) (b : Regular G n M)
include p q u v a b

theorem regular_polygon_three (ne : m ≠ n) (d : CommonDissection SimplePolygon H G k) :
    3 ≤ k ∧ max m n + 4 ≤ 4*k := by
  have h := regular_polygon_bound p q u v a b ne d
  have e := each_side_le a.size b.size h
  exact ⟨needs_three a.size b.size ne h,by omega⟩

theorem regular_polygon_candidates (lt : m < n) (hk : k ≤ 3)
    (d : CommonDissection SimplePolygon H G k) :
    k = 3 ∧ ((m = 3 ∧ n = 4) ∨ (m = 3 ∧ n = 6) ∨ (m = 4 ∧ n = 6)) := by
  obtain ⟨_,_,_,⟨D⟩⟩ := diagram_of_dissection p q u v d
  simpa only [Fintype.card_fin] using D.three_candidates a b lt (by simpa using hk)

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/DirectionArea.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.DirectionBlocks
-- import hoisted: import PolygonDissection.Research.RowGraph.FreeArea
-- import hoisted: import PolygonDissection.Research.RowGraph.RationalTurns

/-! # An obstruction from actual three-piece directions -/
namespace PolygonDissection.Research.RowGraph
open ProblemStatement Aligned Conjugates EndpointGeometry
open scoped Classical Real ComplexConjugate
noncomputable section


theorem root_over {z : ℂ} (r : IsOfFinOrder z) : Diagram.over turnField z := by
  obtain ⟨d,h,e⟩ := r.exists_pow_eq_one
  letI : NeZero d := ⟨h.ne'⟩
  obtain ⟨i,_,rfl⟩ := (step_primitive h).eq_pow_of_pow_eq_one e
  rw [step_pow]
  have t : 2 * (i:ℝ) / d ∈ allowed turnField := by
    convert (allowed turnField).nsmul_mem (base_turn h) i using 1
    rw [nsmul_eq_mul];ring
  exact t

namespace Diagram
variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)
variable {m n : ℕ} {L M : ℝ} (a : Regular H m L) (b : Regular G n M)
local notation "N" => D.wiring a.pos
include a b

/-- An order-preserving return on the second rim, together with
one odd circuit, suffices for the direction obstruction. -/
theorem return_obstruction (A : RationalSides H) (B : RationalSides G)
    (outfield : M/L ∉ turnField) (three : Fintype.card K = 3)
    (out : ∀ l, ((N).part l).Meets false ∨ ((N).part l).Meets true)
    (mix : ∃ l, ((N).part l).Both) (odd : 0 < (N).oddCycles)
    (ord : (N).SameOrder true) : False := by
  obtain ⟨r,h⟩ := D.rational_of_passage a.pos A B three out mix odd ord
  apply outfield
  exact D.ratio_mem (fun i => root_over (r i)) (fun x e => root_over (h x e)) a b
    (base_turn (by have := a.size;omega)) (base_turn (by have := b.size;omega))

/-- A criterion requiring only one order-preserving right rim pair.
All graphs, overlaps and orientation data are derived from D. -/
theorem direction_obstruction (A : RationalSides H) (B : RationalSides G)
    (outfield : M/L ∉ turnField) (three : Fintype.card K = 3)
    (out : ∀ l, ((N).part l).Meets false ∨ ((N).part l).Meets true)
    (mix : ∃ l, ((N).part l).Both) (odd : 0 < (N).oddCycles)
    {i j} (hi : (N).kind i = true) (hj : (N).kind j = true)
    (ei : (N).join (i,false) = (i,false)) (ej : (N).join (j,false) = (j,false))
    (match' : (N).move (i,false) = (j,false)) : False :=
  D.return_obstruction a b A B outfield three out mix odd
    ⟨i,j,false,hi,hj,⟨_,ei⟩,⟨_,ej⟩,.inl match'⟩

end Diagram

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/LinkedBudget.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.CornerUnits

/-! # Matching the two budgets in the communicating case -/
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

include a b

theorem even_rims (k) : 2 ∣ (N).sides k := by
  rw [Wiring.sides,D.tally_visits]
  cases k
  · change 2 ∣ 2 * D.leftSet.card / 2
    rw [D.left_size a]
    decide
  change 2 ∣ 2 * D.rightSet.card / 2
  rw [D.right_size b]
  decide

variable (vis : D.Visible) (bounds : ∀ j, ((D.wiring p).part j).Bounds)
    (mix : ¬ (D.wiring p).Separated)
include vis bounds three mix

theorem linked_lower : D.shortfall ≤ 1 := by
  by_contra! big
  have h := D.shortfall_eq a b three
  have low : (N).tally WalkData.marks ≤ 2 := by rw [D.tally_marks];omega
  obtain ⟨q,x,o,r⟩ := (N).small_total bounds mix (D.even_rims a b p) low
  rw [D.tally_marks] at q
  exact D.small_contradiction a b three p vis q x o r

theorem linked_budget :
    (N).total = (N).tally WalkData.marks ∧ (N).oddEnds true = 0 ∧
    (N).crossings + (N).taxes = 1 ∧ (N).reserve ≤ 2 ∧
    (0 < (N).oddCycles → D.shortfall + (N).oddEnds false = 2) := by
  have low := D.linked_lower a b three p vis bounds mix
  have e := D.shortfall_eq a b three
  have i := (N).total_mix bounds mix
  have c := (N).cycle_reserve
  have cost := (N).total_le bounds
  have pay := D.pairs_total a b three p
  rw [D.tally_marks] at cost ⊢
  unfold Wiring.total at cost ⊢
  by_cases pure : D.separate
  · have x := (N).crossings_zero (D.no_crossing p pure)
    have need := D.pure_pairs a b three p low pure
    by_cases full : D.marks.card = 6
    · have t := D.tree_circuits p vis (fun C =>
        (D.loaded a b (.inr rfl) three full C).2.1.mp)
      omega
    omega
  unfold separate at pure
  push_neg at pure
  obtain ⟨C,g⟩ := pure
  have disk := D.mix_disk a b low C g
  have t := D.tree_circuits p vis disk.2
  have two := D.tree_two_crossings p disk.1 g.1 g.2
  have v : D.crossing p C ≤ 2 * (N).crossings := by
    rw [← D.mixed_cross p]
    exact single_le_sum (f := D.crossing p) (fun _ _ => Nat.zero_le _) (mem_univ _)
  have u := D.shortage_eq a b C
  have w := D.units46 a b C
  have k := D.shortage_le C
  have l := D.chi_le C
  unfold mixed at g
  omega

theorem linked_shape :
    (∀ C, 0 < D.sCount C → D.disk C ∧ D.sCount C = 3) ∧
    (∀ j, ((N).part j).Meets false ∨ ((N).part j).Meets true) ∧
    0 < (N).oddCycles ∧
    ∃ j k, j ≠ k ∧ ((N).part j).Both ∧ ¬ ((N).part k).Meets false ∧
      ((N).part j).sides true = 1 ∧
      ((N).part k).sides true = 1 ∧
      ∀ t, t ≠ j → t ≠ k → ((N).part t).Meets true → ((N).part t).tally WalkData.marks = 0 := by
  obtain ⟨j,m⟩ := not_forall.mp mix
  obtain ⟨eq,y,u,v,c⟩ := D.linked_budget a b three p vis bounds mix
  obtain ⟨l,out,g,k,n,pure,r,z⟩ := (N).right_blocks bounds eq y u v (D.even_rims a b p true) j (not_not.mp m)
  exact ⟨D.triples_exact a b three p (c g),out,g,j,k,n.symm,not_not.mp m,pure,l,r,z⟩

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/Normalize.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Standard
-- import hoisted: import PolygonDissection.ProblemNormalizationClosure

/-! # Transport to a standard frame and the unit regular hexagon

Only the placements are changed independently. The same dilation
is used for both tilings. The area identities are conclusions.
-/
namespace PolygonDissection.Research.RowGraph.RegularHull
open ProblemStatement Aligned Conjugates
open scoped Classical BigOperators ComplexConjugate Real
noncomputable section

variable {n : ℕ} {c a : ℂ}

open ProblemNormalization Set
variable {k m : ℕ} {H G H' G' : Set Plane} {L M : ℝ}

theorem replace_hosts (p : RigidImage H' H) (q : RigidImage G' G)
    (h : CommonDissection SimplePolygon H G k) : CommonDissection SimplePolygon H' G' k := by
  obtain ⟨f,rfl⟩ := p
  obtain ⟨g,rfl⟩ := q
  have law (u : RigidMotion) : ScaleLaw u.toEquiv.symm 1 := by
    intro x y
    rw [one_mul,← u.preserves,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  simpa only [Equiv.symm_image_image] using
    dissection_transport _ _ 1 one_ne_zero (law f) (law g) h

theorem swap_hosts (h : CommonDissection SimplePolygon H G k) :
    CommonDissection SimplePolygon G H k := by
  obtain ⟨P,f,p,u,v,h,j⟩ := h
  let Q := fun i => (f i).toEquiv '' P i
  let g := fun i => LeafRigidCorners.inverseMotion (f i)
  have move (i) : (g i).toEquiv '' Q i = P i := Equiv.symm_image_image _ _
  have simpleQ (i) : SimplePolygon (Q i) := by
    refine simplePolygon_image (f i).toEquiv 1 one_ne_zero ?_ (p i)
    exact fun x y => by rw [one_mul,(f i).preserves]
  refine ⟨Q,g,simpleQ,v,?_,j,?_⟩
  · simp_rw [move,u]
  simp_rw [move]
  exact h

/-- Construct a regular host at a prescribed length in the given frame. -/
theorem of_length (c : ℂ) (hm : 3 ≤ m) (ha : a ≠ 0) (h : sideLength a m = L) :
    SimplePolygon (polygon c a m) ∧ Convex ℝ (polygon c a m) ∧ Regular (polygon c a m) m L := by
  subst L
  exact ⟨simple c ha hm,convex c a m,regular c ha hm⟩

theorem standard_regular (hm : 3 ≤ m) (p : 0 < L) :
    SimplePolygon (standard m L) ∧ Convex ℝ (standard m L) ∧ Regular (standard m L) m L := by
  have h := forward_step hm
  apply of_length (-radius m L) hm (a := radius m L) (div_ne_zero (Complex.ofReal_ne_zero.mpr p.ne') h)
  rw [sideLength,radius,norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]

theorem triangle_regular (p : 0 < L) :
    SimplePolygon (triangle L) ∧ Convex ℝ (triangle L) ∧ Regular (triangle L) 3 L := by
  rw [← standard_three]
  exact standard_regular (by decide) p

theorem square_regular (p : 0 < L) :
    SimplePolygon (square L) ∧ Convex ℝ (square L) ∧ Regular (square L) 4 L := by
  rw [← standard_four p.le]
  exact standard_regular (by decide) p

/-- Centre at the origin and first vertex at (1,0). -/
def hexagon := polygon 0 1 6

theorem six_length (a : ℂ) : sideLength a 6 = ‖a‖ := by
  have e : ‖step 6 - 1‖ ^ 2 = 1 := by
    rw [unit_distance (u := step 6) (rot_norm _),step_six]
    norm_num
  rw [sideLength,show ‖step 6 - 1‖ = 1 by nlinarith [norm_nonneg (step 6 - 1)],mul_one]

theorem hexagon_regular :
    SimplePolygon hexagon ∧ Convex ℝ hexagon ∧ Regular hexagon 6 1 := by
  exact of_length 0 (by decide) one_ne_zero (by rw [six_length,norm_one])

theorem hex_image (s : SimplePolygon G) (cv : Convex ℝ G) (b : Regular G 6 M) :
    RigidImage (polygon 0 M 6) G := by
  obtain ⟨d,x,hx,he,rfl⟩ := (characterization b.size).mp ⟨s,cv,b⟩
  rw [six_length] at he
  have u : ‖x / M‖ = 1 := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg b.pos.le,he,div_self b.pos.ne']
  have g := place d (x/M) u 0 M 6
  rwa [mul_zero,add_zero,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr b.pos.ne')] at g

theorem dilate_hex (p : 0 < M) :
    dilation M⁻¹ (inv_pos.mpr p).ne' '' polygon 0 M 6 = hexagon := by
  change dilationLinear M⁻¹ '' convexHull ℝ (range (vertex 0 M 6)) = _
  rw [LinearMap.image_convexHull,← range_comp]
  apply congrArg (convexHull ℝ)
  apply congrArg Set.range
  funext i
  apply coord_injective
  change coord (M⁻¹ • vertex 0 M 6 i) = coord (vertex 0 1 6 i)
  rw [coord_smul,vertex,vertex,coord_pt,coord_pt,zero_add,zero_add,radial,radial,
    ← mul_assoc,Complex.ofReal_inv,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr p.ne')]

variable (s : SimplePolygon H) (t : SimplePolygon G) (u : Convex ℝ H) (v : Convex ℝ G)

include s t u v

theorem with_hexagon (a : Regular H m L) (b : Regular G 6 M)
    (d : CommonDissection SimplePolygon H G k) :
    CommonDissection SimplePolygon
      (dilation M⁻¹ (inv_pos.mpr b.pos).ne' '' standard m L) hexagon k := by
  have h := replace_hosts (standard_image s u a) (hex_image t v b) d
  have law := dilation_scale M⁻¹ (inv_pos.mpr b.pos).ne'
  have e := dissection_transport _ _ _ (by have := b.pos; positivity) law law h
  rwa [dilate_hex b.pos] at e

theorem triangle_hexagon (a : Regular H 3 L) (b : Regular G 6 M)
    (d : CommonDissection SimplePolygon H G k) :
    ∃ x : ℝ, 0 < x ∧ x^2 = 6 ∧ CommonDissection SimplePolygon (triangle x) hexagon k := by
  have h := with_hexagon s t u v a b d
  rw [standard_three,dilation_triangle] at h
  have p := mul_pos (inv_pos.mpr b.pos) a.pos
  obtain ⟨hs,cv,r⟩ := triangle_regular p
  obtain ⟨gs,cu,w⟩ := hexagon_regular
  obtain ⟨_,_,_,⟨D⟩⟩ := diagram_of_dissection hs gs cv cu h
  have area := D.area_eq r w
  push_cast at area
  rw [slope_three,slope_six,one_pow,mul_one,mul_comm 6] at area
  exact ⟨_,p,mul_left_cancel₀ (show Real.sqrt 3 ≠ 0 by positivity) area,h⟩

theorem square_hexagon (a : Regular H 4 L) (b : Regular G 6 M)
    (d : CommonDissection SimplePolygon H G k) :
    ∃ x : ℝ, 0 < x ∧ 2*x^2 = 3*Real.sqrt 3 ∧
      CommonDissection SimplePolygon (square x) hexagon k := by
  have h := with_hexagon s t u v a b d
  rw [standard_four a.pos.le,dilation_square _ _ a.pos (inv_pos.mpr b.pos)] at h
  have p := mul_pos (inv_pos.mpr b.pos) a.pos
  obtain ⟨hs,cv,r⟩ := square_regular p
  obtain ⟨gs,cu,w⟩ := hexagon_regular
  obtain ⟨_,_,_,⟨D⟩⟩ := diagram_of_dissection hs gs cv cu h
  have area := D.area_eq r w
  have e : Aligned.slope (step 4) = 1 := by simp [Aligned.slope]
  rw [e,slope_six] at area
  push_cast at area
  exact ⟨_,p,by linarith,h⟩

end
end PolygonDissection.Research.RowGraph.RegularHull
end

section
-- Source: PolygonDissection/Research/RowGraph/Apex.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.SplitSides
-- import hoisted: import PolygonDissection.Research.RowGraph.Normalize

/-! # Owners at the vertices of a regular triangle

The assignment uses only coverage, the number of owners and a
strict comparison of the diameter with the altitude. It does not
assume that any corner is unsplit, or that a piece is convex.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

open RegularHull
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane} {L : ℝ}

/-- Every pair of distinct vertices of a regular triangle forms a side. -/
theorem triangle_side (s : SimplePolygon H) (u : Convex ℝ H) (a : Regular H 3 L)
    {p q : Plane} (hp : trueCorner H p) (hq : trueCorner H q) (ne : p ≠ q) :
    trueEdge H p q := by
  obtain ⟨c,x,hx,_,rfl⟩ := (characterization a.size).mp ⟨s,u,a⟩
  obtain ⟨i,rfl⟩ := listed c hx a.size hp
  obtain ⟨j,rfl⟩ := listed c hx a.size hq
  have f : ∀ t r : Fin 3, t = r ∨ r = ProblemStatement.next t ∨ t = ProblemStatement.next r :=
    by decide
  rcases f i j with rfl|rfl|eq
  · exact (ne rfl).elim
  · exact side_true c hx a.size _
  rw [eq]
  exact reverse (side_true c hx a.size _)

/-- A uniform strict upper bound on the diameters of the actual pieces. -/
def BelowAltitude (P : K → Set Plane) (L : ℝ) :=
  ∀ i, ∀ x ∈ P i, ∀ y ∈ P i, 4 * sqDist x y < 3 * L^2

namespace Tiling
variable (B : Tiling H P) (w : Raw (withExterior H P))
variable (a : Regular H 3 L) (size : Fintype.card K = 3) (small : BelowAltitude P L)
include B a

omit [Fintype K] in
theorem distance {x y : Plane} (hx : trueCorner H x) (hy : trueCorner H y) (ne : x ≠ y) :
    sqDist x y = L^2 := by
  have h := a.length _ _ (triangle_side B.host B.convex a hx hy ne)
  rw [← h,Real.sq_sqrt (by unfold sqDist; positivity)]

omit [Fintype K] in
theorem altitude {x y z p : Plane} (hx : trueCorner H x) (hy : trueCorner H y)
    (hz : trueCorner H z) (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y)
    (hp : p ∈ segment ℝ x y) : 3 * L^2 ≤ 4 * sqDist z p := by
  obtain ⟨s,t,_,_,one,rfl⟩ := hp
  have eq : s • x + t • y = ProblemNormalization.mix x y t := by
    rw [ProblemNormalization.mix_eq_smul,show 1-t=s by linarith]
  rw [eq,ProblemNormalization.sqDist_mix,B.distance a hz hx zx,B.distance a hz hy zy,
    B.distance a hx hy xy]
  nlinarith only [sq_nonneg ((1-2*t)*L)]

include small

omit [Fintype K] in
theorem one_apex {x y : Plane} (hx : trueCorner H x) (hy : trueCorner H y)
    {i : K} (p : x ∈ P i) (q : y ∈ P i) : x = y := by
  by_contra ne
  have e := small _ _ p _ q
  rw [B.distance a hx hy ne] at e
  nlinarith [sq_nonneg L]

include size

theorem apex_assignment : ∃ g : ↥(corners w) ≃ K, ∀ x, x.val ∈ P (g x) := by
  have ex (x : ↥(corners w)) : ∃ j, x.val ∈ P j := by
    apply Set.mem_iUnion.mp
    rw [B.cover]
    exact B.host.1.isClosed.frontier_subset ((B.mem_corners w).mp x.property).1
  choose g hg using ex
  have inj : Function.Injective g := by
    intro x y e
    have h := hg x
    rw [e] at h
    exact Subtype.ext (B.one_apex a small ((B.mem_corners w).mp x.property)
      ((B.mem_corners w).mp y.property) h (hg y))
  have bij := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨inj,by rw [Fintype.card_coe,B.intrinsic_count w,a.count,size]⟩
  exact ⟨Equiv.ofBijective g bij,hg⟩

include w

theorem assigned (i : K) : ∃ p, trueCorner H p ∧ p ∈ P i := by
  obtain ⟨g,hg⟩ := B.apex_assignment w a size small
  obtain ⟨p,rfl⟩ := g.surjective i
  exact ⟨_,(B.mem_corners w).mp p.property,hg p⟩

theorem unsplit {x : Plane} (hx : trueCorner H x) {i j : K} (p : x ∈ P i) (q : x ∈ P j) :
    i = j := by
  obtain ⟨g,hg⟩ := B.apex_assignment w a size small
  obtain ⟨u,rfl⟩ := g.surjective i
  obtain ⟨v,rfl⟩ := g.surjective j
  have eq (s : ↥(corners w)) (t : x ∈ P (g s)) : s.val = x :=
    B.one_apex a small ((B.mem_corners w).mp s.property) hx (hg s) t
  exact congrArg g (Subtype.ext ((eq u p).trans (eq v q).symm))

theorem at_one_end {x y p : Plane} (hx : trueCorner H x) (hy : trueCorner H y)
    (ne : x ≠ y) {i : K} (hp : p ∈ segment ℝ x y) (q : p ∈ P i) :
    x ∈ P i ∨ y ∈ P i := by
  obtain ⟨z,hz,k⟩ := B.assigned w a size small i
  by_cases zx : z = x
  · exact .inl (zx ▸ k)
  by_cases zy : z = y
  · exact .inr (zy ▸ k)
  exact ((not_le.mpr (small _ _ k _ q)) (B.altitude a hx hy hz ne zx zy hp)).elim

variable (h : RayUnique w)
local notation "σ" => follow w h

omit size in
theorem apex_split (s : Side w) : s ∈ splitSides w h := by
  apply (mem_split w h).mpr
  intro eq
  have real := B.chain_real w h (s := s) (Equiv.Perm.sameCycle_apply_right.mpr .rfl)
    (lead_ne w h s)
  obtain ⟨i,t⟩ := Option.ne_none_iff_exists'.mp real
  have p := B.step_inside w t (left_mem_segment ..)
  have q := B.step_inside w t (right_mem_segment ..)
  rw [follow_point] at p
  rw [← follow_point w h,eq] at q
  have v := B.true_side w s.property
  exact v.1 (B.one_apex a small v.2.1 v.2.2.1 q p)

omit size in
theorem three_splits : (splitSides w h).card = 3 := by
  have all : splitSides w h = Finset.univ := Finset.eq_univ_of_forall (B.apex_split w a small h)
  rw [all,Finset.card_univ,← Nat.card_eq_fintype_card,B.side_count w,B.intrinsic_count w,a.count]

theorem arm_cycle (count : Surplus w) (s : Side w) : σ (σ (σ s.val)) = s.val := by
  have le := B.mark_bound w count
  have low := B.three_splits w a small h
  have sp := B.apex_split w a small h s
  rcases B.chain_short w h (by omega) s sp with yes|long
  · exact yes
  have eq (x) (ne : x ≠ s.val) (t : (σ).SameCycle s.val x) :=
    Option.ne_none_iff_exists'.mp (B.chain_real w h (s := s) t ne)
  have v := lead_ne w h s
  have u := (mem_split w h).mp sp
  obtain ⟨i,e⟩ := eq _ v (Equiv.Perm.sameCycle_apply_right.mpr .rfl)
  obtain ⟨j,f⟩ := eq _ u (Equiv.Perm.sameCycle_apply_right.mpr
    (Equiv.Perm.sameCycle_apply_right.mpr .rfl))
  have n : σ (σ (σ s.val)) ≠ s.val := by
    intro t
    exact v ((congrArg (σ) t.symm).trans long)
  obtain ⟨k,g⟩ := eq _ n (Equiv.Perm.sameCycle_apply_right.mpr
    (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.sameCycle_apply_right.mpr .rfl)))
  have x := B.step_inside w e (left_mem_segment ..)
  have y := B.step_inside w g (right_mem_segment ..)
  rw [follow_point] at x
  rw [← follow_point w h,long] at y
  have v := B.true_side w s.property
  have mem := B.step_inside w f (left_mem_segment ..)
  have seg := B.step_segment w h (s := s) (j := σ (σ s.val))
    (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.sameCycle_apply_right.mpr .rfl))
  rcases B.at_one_end w a size small v.2.2.1 v.2.1 v.1.symm seg mem with t|t
  · have je := B.unsplit w a size small v.2.2.1 t x
    exact (follow_owner w h (σ s.val) (by rw [f,e,je])).elim
  have je := B.unsplit w a size small v.2.1 t y
  exact (follow_owner w h (σ (σ s.val)) (by rw [g,f,je])).elim

end Tiling

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/StandardDirections.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.DirectionArea
-- import hoisted: import PolygonDissection.Research.RowGraph.Standard

/-! # Directions and separation for a square and a three- or six-sided host -/
namespace PolygonDissection.Research.RowGraph
open ProblemStatement Aligned Conjugates EndpointGeometry
open scoped Classical Real ComplexConjugate
noncomputable section

namespace RegularHull
variable {m : ℕ} {L : ℝ}

theorem standard_rational (h : 3 ≤ m) (p : 0 < L) : RationalSides (standard m L) := by
  have nz := forward_step h
  let a := radius m L
  have ha : a ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr p.ne') nz
  have e (i : Fin m) : IsOfFinOrder (dir (vector (vertex (-a) a m i)
      (vertex (-a) a m (ProblemStatement.next i)))) := by
    have t : 0 < m := Nat.zero_lt_of_lt i.isLt
    have r : IsOfFinOrder (step m ^ i.val) :=
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨m,t,(step_primitive t).pow_eq_one⟩).pow
    apply Eq.mp _ r
    apply congrArg IsOfFinOrder
    symm
    apply dir_of_eq p (unit_power _ _)
    rw [vector_diff,vertex,vertex,coord_pt,coord_pt,add_sub_add_left_eq_sub,radial_next,
      ← mul_sub_one,radial,mul_right_comm,show a * (step m - 1) = L from div_mul_cancel₀ _ nz]
  intro x y edge
  obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := (adjacent _ ha h _ _).mp edge
  · exact e i
  rw [vector_reverse,dir_neg (vector_ne edge.1.symm),Phase.root_minus]
  exact e i

theorem square_rational (p : 0 < L) : RationalSides (square L) := by
  rw [← standard_four p.le]
  exact standard_rational (by decide) p

end RegularHull

/-- The fifth power fixes a fourth root and exchanges the two
nonreal directions on the third and sixth roots. The square
of the area-forced ratio would have opposite signs. -/
theorem Diagram.fifth_separates {K : Type*} [Fintype K] {P Q : K → Set Plane}
    {f : K → RigidMotion} {H G : Set Plane} {L M : ℝ} {n : ℕ} (D : Diagram H G P Q f)
    (a : Regular H 4 L) (b : Regular G n M) (size : n = 3 ∨ n = 6) :
    M/L ∉ turnField ∧ D.Visible ∧ Irrational (M/L) := by
  have out : M/L ∉ turnField := by
    refine turn_separation (s := 5) a.size b.size ?_ ?_
      (Conjugates.normalize a.pos (D.area_eq a b))
    · rcases size with rfl|rfl <;> decide
    rcases size with rfl|rfl <;> unfold UnitSigns.Upper <;> decide
  refine ⟨out,D.visible_of_separation a b (base_turn (by decide))
    (base_turn (by have := b.size;omega)) out,?_⟩
  rintro ⟨q,h⟩
  exact out (h ▸ SubfieldClass.ratCast_mem turnField q)

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/NumberedSides.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Apex

/-! # Number the host rows by the actual counterclockwise sides

The exterior face runs clockwise. Thus, after removing its gap the
real edges on the row run from vertex i to the next vertex.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

open RegularHull LeafTrueRuns
namespace Tiling
variable {K : Type*} [Fintype K] {P : K → Set Plane} {m : ℕ} {c a : ℂ}
variable (B : Tiling (polygon c a m) P) (w : Raw (withExterior (polygon c a m) P))
variable (nz : a ≠ 0) (size : 3 ≤ m)
local notation "X" => Corner w.data
local notation "V" => vertex c a m

def sideNumber : Fin m ≃ Side w :=
  (((finRotate m).trans (cornerEquiv c nz size)).trans
    (Equiv.subtypeEquiv (Equiv.refl _) (fun _ => (B.mem_corners w).symm))).trans
    (sideCorners w B).symm

include B nz size
theorem side_p (i : Fin m) :
    w.edges.p (B.sideNumber w nz size i).val = V (ProblemStatement.next i) := by
  rw [← SimplePolygonLocal.rotate_eq_next]
  exact congrArg Subtype.val ((sideCorners w B).apply_symm_apply _)

theorem no_forward (i : Fin m) {s : X} (ext : w.edges.owner s = none)
    (p : w.edges.p s = V i) (q : w.edges.q s = V (ProblemStatement.next i)) : False := by
  have own := (nextTrue_owner _ _).trans ext
  have ang := B.exterior_reflex w (truePerm w.data s).val own (truePerm w.data s).property
  rw [chord_angle,p,q] at ang
  have next := B.true_side w (x := truePerm w.data s) own
  change trueEdge _ (w.edges.q s) _ at next
  rw [q] at next
  rcases neighbors c nz size i next with e|e
  · rw [e,(DirectedAngle.turn_zero_iff _ _).mpr rfl] at ang
    exact lt_asymm Real.pi_pos ang
  rw [e,RegularHull.back] at ang
  change Real.pi < DirectedAngle.turn
    (RegularHull.chord c a (ProblemStatement.next i)) (-RegularHull.chord c a i) at ang
  rw [turn_next c nz size] at ang
  exact (not_lt.mpr (sub_le_self _ (step_range size).1.le)) ang

theorem side_q (i : Fin m) : w.edges.q (B.sideNumber w nz size i).val = V i := by
  have e := (B.sideNumber w nz size i).property
  have h := B.true_side w e
  rw [B.side_p w nz size] at h
  exact (neighbors c nz size i h).resolve_right
    (B.no_forward w nz size _ e (B.side_p w nz size i))

end Tiling

namespace Tiling
variable {K : Type*} [Fintype K] {P : K → Set Plane} {m : ℕ} {H : Set Plane} {L : ℝ}
variable (B : Tiling H P) (w : Raw (withExterior H P))
include B

theorem realizes_side (a : Regular H m L) {p q} (e : trueEdge H p q) :
    ∃ s : Side w, (w.edges.q s.val = p ∧ w.edges.p s.val = q) ∨
      (w.edges.q s.val = q ∧ w.edges.p s.val = p) := by
  obtain ⟨c,b,nz,_,rfl⟩ := (characterization a.size).mp ⟨B.host,B.convex,a⟩
  obtain ⟨i,h⟩ := (adjacent c nz a.size p q).mp e
  refine ⟨B.sideNumber w nz a.size i,?_⟩
  rw [B.side_p,B.side_q]
  exact h.imp (fun t => ⟨t.1.symm,t.2.symm⟩) (fun t => ⟨t.1.symm,t.2.symm⟩)

end Tiling

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/FullSide.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.NumberedSides

/-! # Complete sides, cuts and arms at the physical boundary -/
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

omit [Fintype K] in
theorem two_segments {x z y p : Plane} (cut : z ∈ segment ℝ x y) (hp : p ∈ segment ℝ x y) :
    p ∈ segment ℝ x z ∨ p ∈ segment ℝ z y := by
  by_cases b : x = p
  · subst p; exact .inl (left_mem_segment ..)
  by_cases d : y = p
  · subst p; exact .inr (right_mem_segment ..)
  rw [segment_eq_image_lineMap] at cut
  rcases openSegment_subset_union x y (Set.image_subset_range _ _ cut)
      (mem_openSegment_of_ne_left_right b d hp) with rfl|t|t
  · exact .inl (right_mem_segment ..)
  · exact .inl (openSegment_subset_segment _ _ _ t)
  exact .inr (openSegment_subset_segment _ _ _ t)

include B

include w in
theorem no_intrusion {x y p : Plane} {i j : K} (ne : i ≠ j)
    (real : trueEdge (P i) x y) (path : segment ℝ x y ⊆ frontier H)
    (hp : p ∈ segment ℝ x y) (other : p ∈ P j) : p = x ∨ p = y := by
  have m := (B.pieces i).1.isClosed.frontier_subset (real.2.2.2.1 hp)
  have joint : Joint H P p := ⟨path hp,i,j,ne,m,other⟩
  exact real.2.2.2.2 p hp (B.joint_true w joint i m)

include w in
theorem full_owner {x y : Plane} {i j : K} (real : trueEdge (P i) x y)
    (path : segment ℝ x y ⊆ frontier H) (other : segment ℝ x y ⊆ P j) : i = j := by
  obtain ⟨p,hp,ne⟩ := LeafOverlapGeometry.segment_avoids_finite {x,y} x y real.1
  by_contra t
  exact ne (by simpa using B.no_intrusion w t real path hp (other hp))

theorem step_covered {s : Side w} {j : X} (same : (σ).SameCycle s.val j) :
    segment ℝ (w.edges.p j) (w.edges.q j) ⊆ segment ℝ (w.edges.q s.val) (w.edges.p s.val) := by
  apply (convex_segment ..).segment_subset (B.step_segment w h (s := s) same)
  rw [← follow_point w h j]
  exact B.step_segment w h (s := s) (sameCycle_apply_right.mpr same)

theorem owns_chain {s : Side w} {i : K}
    (full : segment ℝ (w.edges.q s.val) (w.edges.p s.val) ⊆ P i)
    {j : X} (same : (σ).SameCycle s.val j) (ne : j ≠ s.val) : w.edges.owner j = some i := by
  obtain ⟨k,e⟩ := Option.ne_none_iff_exists'.mp (B.chain_real w h (s := s) same ne)
  have rim := (B.rim_same w h same).mp (B.exterior_rim w s.property)
  have eq := B.full_owner w (actual_step w e) rim ((B.step_covered w h (s := s) same).trans full)
  exact eq ▸ e

theorem split_of_complete {s : Side w} {i : K}
    (full : segment ℝ (w.edges.q s.val) (w.edges.p s.val) ⊆ P i) : s ∉ splitSides w h := by
  intro a
  have u := B.owns_chain w h (s := s) full (sameCycle_apply_right.mpr .rfl) (lead_ne w h s)
  have v := B.owns_chain w h (s := s) full
    (sameCycle_apply_right.mpr (sameCycle_apply_right.mpr .rfl)) ((mem_split w h).mp a)
  exact follow_owner w h _ (v.trans u.symm)

theorem complete_side {s : Side w} (full : s ∉ splitSides w h) :
    ∃ i, w.edges.owner (σ s.val) = some i ∧ trueEdge (P i) (w.edges.q s.val) (w.edges.p s.val) ∧
      segment ℝ (w.edges.q s.val) (w.edges.p s.val) ⊆ P i := by
  obtain ⟨i,t⟩ := Option.ne_none_iff_exists'.mp
    (B.chain_real w h (s := s) (sameCycle_apply_right.mpr .rfl) (lead_ne w h s))
  have p := B.step_inside w t
  have e := actual_step w t
  have u := not_not.mp (mt (mem_split w h).mpr full)
  rw [follow_point,← follow_point w h (σ s.val),u] at p e
  exact ⟨i,t,e,p⟩

include h in
theorem complete_true {s : Side w} {i : K}
    (full : segment ℝ (w.edges.q s.val) (w.edges.p s.val) ⊆ P i) :
    trueEdge (P i) (w.edges.q s.val) (w.edges.p s.val) := by
  obtain ⟨k,own,e,_⟩ := B.complete_side w h (s := s) (B.split_of_complete w h (s := s) full)
  have v := B.owns_chain w h (s := s) full (sameCycle_apply_right.mpr .rfl) (lead_ne w h s)
  exact Option.some.inj (own.symm.trans v) ▸ e

theorem full_edge {m : ℕ} {L : ℝ} (a : Regular H m L) {x y : Plane}
    (side : trueEdge H x y) {i : K} (full : segment ℝ x y ⊆ P i) :
    trueEdge (P i) x y := by
  obtain ⟨w⟩ := B.raw
  obtain ⟨s,t|t⟩ := B.realizes_side w a side
  · rw [← t.1,← t.2] at full ⊢
    exact B.complete_true w (B.rays w) (s := s) full
  rw [← t.1,← t.2] at full ⊢
  rw [segment_symm] at full
  exact RegularHull.reverse (B.complete_true w (B.rays w) (s := s) full)

variable {L : ℝ} (a : Regular H 3 L) (three : Fintype.card K = 3)
    (thin : BelowAltitude P L) (count : Surplus w)
include a three thin count

theorem split_in_two (s : Side w) :
    ∃ i j z, i ≠ j ∧ z ∈ segment ℝ (w.edges.q s.val) (w.edges.p s.val) ∧
      trueEdge (P i) (w.edges.q s.val) z ∧ trueEdge (P j) z (w.edges.p s.val) := by
  let h := B.rays w
  let n := follow w h
  have r := B.arm_cycle w a three thin h count s
  have f := B.apex_split w a thin h s
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp (B.chain_real w h (s := s)
    (sameCycle_apply_right.mpr .rfl) (lead_ne w h s))
  have same : n.SameCycle s.val (n (n s.val)) :=
    sameCycle_apply_right.mpr (sameCycle_apply_right.mpr .rfl)
  obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp
    (B.chain_real w h (s := s) same ((mem_split w h).mp f))
  have e := actual_step w hi
  have g := actual_step w hj
  have ne : i ≠ j := fun e => follow_owner w h (n s.val) (hj.trans ((congrArg some e.symm).trans hi.symm))
  refine ⟨i,j,w.edges.p (n (n s.val)),ne,B.step_segment w h (s := s) same,?_,?_⟩
  · rw [follow_point w h] at e
    rw [show w.edges.p (n (n s.val)) = _ from follow_point w h _]
    exact e
  rw [← follow_point w h (n (n s.val))] at g
  unfold n at g
  rw [r] at g
  exact g

theorem arms {x y} (side : trueEdge H x y) :
    ∃ i j z, i ≠ j ∧ z ∈ segment ℝ x y ∧ trueEdge (P i) x z ∧ trueEdge (P j) z y := by
  obtain ⟨s,t|t⟩ := B.realizes_side w a side
  · rw [← t.1,← t.2]
    exact B.split_in_two w a three thin count s
  obtain ⟨i,j,z,nz,hp,hi,hj⟩ := B.split_in_two w a three thin count s
  rw [← t.1,← t.2,segment_symm]
  exact ⟨j,i,z,nz.symm,hp,RegularHull.reverse hj,RegularHull.reverse hi⟩

theorem arm_contains {x y z : Plane} (side : trueEdge H x y) {i : K}
    (hx : x ∈ P i) (hz : z ∈ segment ℝ x y) (mem : z ∈ P i) :
    ∃ t ∈ segment ℝ x y, trueEdge (P i) x t ∧ z ∈ segment ℝ x t := by
  obtain ⟨j,k,t,ne,ht,e,g⟩ := B.arms w a three thin count side
  have p := (B.pieces j).1.isClosed.frontier_subset (e.2.2.2.1 (left_mem_segment ..))
  have q := (B.pieces k).1.isClosed.frontier_subset (g.2.2.2.1 (right_mem_segment ..))
  obtain rfl := B.unsplit w a three thin side.2.1 hx p
  refine ⟨t,ht,e,?_⟩
  rcases two_segments ht hz with h|h
  · exact h
  have path := ((convex_segment ..).segment_subset ht (right_mem_segment ..)).trans side.2.2.2.1
  rcases B.no_intrusion w ne.symm g path h mem with rfl|rfl
  · exact right_mem_segment ..
  exact (ne (B.unsplit w a three thin side.2.2.1 mem q)).elim

theorem arm_true {x y z : Plane} (side : trueEdge H x y) {i : K}
    (hx : x ∈ P i) (hz : z ∈ segment ℝ x y) (mem : z ∈ P i)
    (c : trueCorner (P i) z) (ne : x ≠ z) : trueEdge (P i) x z := by
  obtain ⟨_,_,e,h⟩ := B.arm_contains w a three thin count side hx hz mem
  exact ((e.2.2.2.2 z h c).resolve_left ne.symm).symm ▸ e

end Tiling

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/Acute.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.FullSide
-- import hoisted: import PolygonDissection.TargetAcuteCone

/-! # The equality case of the 60-degree cone

Two vectors in the corner cone of the standard triangle have
nonnegative dot product, and 4 times its square is at least the
product of the squared lengths. Equality at two nonzero vectors
forces them onto the walls of the cone.
-/
namespace PolygonDissection.Research.RowGraph.Hex
open ProblemStatement RegularHull TargetAcuteCone TargetCornerGeometry
open LeafRigidCorners LeafTrueEdges
open scoped Classical Real BigOperators
noncomputable section
variable {a : ℝ} {x y z : Plane}
local notation "T" => TargetCornerOwnership.corner

theorem triangle_corners (pos : 0 < a) (p : Plane) :
    trueCorner (triangle a) p ↔ ∃ i : Fin 3, T a i = p := by
  let b := radius 3 a
  have nz : b ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr pos.ne') (forward_step (by decide))
  have eq (i : Fin 3) : T a i = vertex (-b) b 3 i := by
    rw [show vertex (-b) b 3 i = _ from on_standard (by decide) a i]
    fin_cases i <;> ext <;> norm_num [TargetCornerOwnership.corner,pt,Finset.sum_range_succ,
      step_three] <;> ring
  rw [← standard_three]
  constructor
  · intro h
    obtain ⟨i,t⟩ := listed (-b) nz (by decide : 3 ≤ 3) h
    exact ⟨i,(eq i).trans t⟩
  rintro ⟨i,rfl⟩
  rw [eq]
  exact RegularHull.corner _ nz (by decide) i

theorem distinct (pos : 0 < a) : Function.Injective (T a) := by
  intro i j e
  by_contra ne
  have h := TargetCornerOwnership.corner_dist a i j ne
  rw [e] at h
  simp [sqDist] at h
  exact (sq_pos_of_pos pos).ne h

theorem between_corners (pos : 0 < a) {i j : Fin 3} (ne : i ≠ j) :
    trueEdge (triangle a) (T a i) (T a j) := by
  obtain ⟨s,c,h⟩ := triangle_regular pos
  exact triangle_side s c h ((triangle_corners pos _).mpr ⟨i,rfl⟩)
    ((triangle_corners pos _).mpr ⟨j,rfl⟩) ((distinct pos).ne ne)

theorem dot_combo (e f : Plane) (r s t u k : ℝ)
    (he : dot e e = k) (hf : dot f f = k) (hef : 2 * dot e f = k) :
    2 * dot (combo e f r s) (combo e f t u) = (2*r*t + 2*s*u + r*u + s*t)*k := by
  simp only [dot,combo] at *
  linear_combination 2*r*t*he + 2*s*u*hf + (r*u+s*t)*hef

theorem combo_sq (e f : Plane) (r s k : ℝ)
    (he : dot e e = k) (hf : dot f f = k) (hef : 2 * dot e f = k) :
    dot (combo e f r s) (combo e f r s) = (r^2 + s^2 + r*s)*k := by
  linear_combination dot_combo e f r s r s k he hf hef / 2

/-- Algebraic measure of the 60-degree bound. -/
def slack (z x y : Plane) := 4*dot (diff x z) (diff y z)^2 - sqDist x z * sqDist y z

theorem sq_dot (x z : Plane) : sqDist x z = dot (diff x z) (diff x z) := by
  simp [dot,sqDist,diff,pow_two]

theorem exact_slack (a : ℝ) (i : Fin 3) {p q : Plane} {r s t u : ℝ}
    (x : diff p (T a i) = combo (diff (T a (i+1)) (T a i)) (diff (T a (i+2)) (T a i)) r s)
    (y : diff q (T a i) = combo (diff (T a (i+1)) (T a i)) (diff (T a (i+2)) (T a i)) t u) :
    slack (T a i) p q = 3*(r*t+s*u+r*u)*(r*t+s*u+s*t)*a^4 := by
  obtain ⟨h,g,b⟩ := corner_directions a i
  rw [slack,sq_dot,sq_dot,x,y,show (4:ℝ) = 2^2 by norm_num,← mul_pow,
    dot_combo _ _ _ _ _ _ _ h g b,combo_sq _ _ _ _ _ h g b,combo_sq _ _ _ _ _ h g b]
  ring

theorem contains_bound (a : ℝ) (i : Fin 3) (hx : x ∈ triangle a) (hy : y ∈ triangle a) :
    0 ≤ slack (T a i) x y := by
  obtain ⟨_,_,p,q,_,e⟩ := corner_cone a i hx
  obtain ⟨_,_,g,h,_,f⟩ := corner_cone a i hy
  rw [exact_slack _ _ e f]
  positivity

theorem combo_left {z p q v : Plane} {t : ℝ} (h : 0 ≤ t) (k : t ≤ 1)
    (e : diff z p = combo (diff q p) v t 0) : z ∈ segment ℝ p q := by
  refine ⟨1-t,t,by linarith,h,by ring,?_⟩
  simp only [diff,combo,zero_mul,add_zero,Prod.mk.injEq] at e
  ext <;> simp <;> linarith

theorem on_wall (pos : 0 < a) (i : Fin 3) (hx : x ∈ triangle a) (hy : y ∈ triangle a)
    (ny : y ≠ T a i) (zero : slack (T a i) x y = 0) :
    ∃ j : Fin 3, j ≠ i ∧ x ∈ segment ℝ (T a i) (T a j) := by
  obtain ⟨r,s,p,q,le,e⟩ := corner_cone a i hx
  obtain ⟨t,u,g,h,_,f⟩ := corner_cone a i hy
  rw [exact_slack a i e f] at zero
  rcases p.eq_or_lt with p|p
  · subst r
    refine ⟨i+2,by fin_cases i <;> decide,
      combo_left (v := diff (T a (i+1)) (T a i)) q (by linarith) ?_⟩
    rw [e]
    simp [combo]
  rcases q.eq_or_lt with q|q
  · subst s
    exact ⟨i+1,by fin_cases i <;> decide,combo_left p.le (by linarith) e⟩
  have nonzero : 0 < r*t+s*u := by
    rcases g.eq_or_lt with g|g
    · subst t
      have hu : 0 < u := by
        rcases h.eq_or_lt with b|b
        · subst u
          exact (diff_ne_zero ny (by rw [f]; simp [combo])).elim
        exact b
      positivity
    positivity
  have n : 0 < 3*(r*t+s*u+r*u)*(r*t+s*u+s*t)*a^4 :=
    mul_pos (mul_pos (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg nonzero (by positivity)))
      (add_pos_of_pos_of_nonneg nonzero (by positivity))) (by positivity)
  exact (n.ne' zero).elim

theorem rigid_slack (f : RigidMotion) (z x y) :
    slack (f.toEquiv z) (f.toEquiv x) (f.toEquiv y) = slack z x y := by
  rw [slack,rigid_dot,f.preserves,f.preserves,slack]

theorem slack_symm (z x y) : slack z x y = slack z y x := by
  unfold slack dot
  ring

end
end PolygonDissection.Research.RowGraph.Hex
end

section
-- Source: PolygonDissection/Research/RowGraph/Inward.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.FullSide
-- import hoisted: import PolygonDissection.Research.RowGraph.Motion

/-! # Entering along a boundary edge

An initial portion of a ray into a convex host remains inside
when its target is shifted parallel to the edge. At a point inside
an owned edge, the same ray enters its owner. These statements
are local, so the owner itself need not be convex.
-/
namespace PolygonDissection.Research.RowGraph
open Set Filter ProblemStatement LeafRigidCorners LeafTrueEdges ProblemNormalization
open scoped Classical
noncomputable section


/-- An open ray near its initial point, parameterized affinely. -/
def Enters {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Set E) (p q : E) : Prop :=
  ∀ᶠ t : ℝ in nhdsWithin (0:ℝ) (Ioi 0), AffineMap.lineMap p q t ∈ interior A

/-- At a point inside a chord one can aim at any point on a
parallel line through an interior point. Only an initial subsegment
is asserted to be inside. -/
theorem enters_parallel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Set E} (cv : Convex ℝ H)
    {a b c p : E} (oa : a ∈ interior H) (hb : b ∈ H) (hc : c ∈ H)
    (hp : p ∈ openSegment ℝ b c) (r : ℝ) : Enters H p (a + r • (c-b)) := by
  rw [openSegment_eq_image_lineMap] at hp
  obtain ⟨s,hs,rfl⟩ := hp
  let w (t : ℝ) := s + t*r/(1-t)
  have ww : Tendsto w (nhdsWithin (0:ℝ) (Ioi 0)) (nhds s) := by
    have cw : ContinuousAt w 0 := by unfold w; fun_prop (disch := norm_num)
    simpa [ContinuousWithinAt,w] using cw.continuousWithinAt (s := Ioi 0)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,ww.eventually (isOpen_Ioo.eventually_mem hs)]
    with t ht hw
  have e := cv.segment_subset hb hc
    (show AffineMap.lineMap b c (w t) ∈ segment ℝ b c by
      rw [segment_eq_image_lineMap]
      exact ⟨_,Ioo_subset_Icc_self hw,rfl⟩)
  apply cv.openSegment_self_interior_subset_interior e oa
  rw [openSegment_eq_image_lineMap]
  refine ⟨t,ht,?_⟩
  have h : 1-t ≠ 0 := (sub_pos.mpr ht.2).ne'
  simp only [w,AffineMap.lineMap_apply_module,smul_add,smul_sub,smul_smul]
  rw [mul_sub (1-t) 1 _,mul_one,mul_add (1-t) s _,mul_div_cancel₀ _ h]
  module

theorem Enters.separate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L : Set E} {p q : E} (h : Enters K p q) (j : Enters L p q)
    (d : Disjoint (interior K) (interior L)) : False := by
  obtain ⟨_,i,j⟩ := (Eventually.and h j).exists
  exact Set.disjoint_left.mp d i j

theorem Enters.avoids {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L : Set E} {p q : E} (h : Enters K p q)
    (d : Disjoint (interior K) L) (c : segment ℝ p q ⊆ L) : False := by
  obtain ⟨r,m,hr⟩ := (Eventually.and h
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)))).exists
  rw [segment_eq_image_lineMap] at c
  exact Set.disjoint_left.mp d m (c ⟨r,Ioo_subset_Icc_self hr,rfl⟩)

namespace Tiling
open LeafRawPlacement CommonEdgeOwners
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane} {i : K}
    (B : Tiling H P) (w : Raw (withExterior H P)) {a b c p : Plane}

include B w

/-- In the relative interior of an owned boundary edge the piece
and the host agree in a whole neighbourhood. -/
theorem same_near (e : trueEdge (P i) b c)
    (path : segment ℝ b c ⊆ frontier H) (hp : p ∈ openSegment ℝ b c) :
    H =ᶠ[nhds p] P i := by
  have away : ∀ᶠ z in nhds p, ∀ j : K, z ∈ P j → i = j := by
    apply eventually_all.mpr
    intro j
    by_cases s : i = j
    · exact Eventually.of_forall (fun _ _ => s)
    have out : p ∉ P j := by
      intro m
      rcases B.no_intrusion w s e path (openSegment_subset_segment _ _ _ hp) m with rfl|rfl
      · exact e.1 (left_mem_openSegment_iff.mp hp)
      exact e.1 (right_mem_openSegment_iff.mp hp)
    filter_upwards [(B.pieces j).1.isClosed.isOpen_compl.mem_nhds out] with z hz
    exact fun h => (hz h).elim
  filter_upwards [away] with z hz
  apply propext
  refine ⟨fun h => ?_,fun h => B.piece_subset i h⟩
  obtain ⟨j,m⟩ := mem_iUnion.mp (B.cover.symm ▸ h)
  rwa [hz j m]

theorem enters_side (e : trueEdge (P i) b c)
    (path : segment ℝ b c ⊆ frontier H) (hp : p ∈ openSegment ℝ b c)
    (ha : a ∈ interior H) (r : ℝ) :
    Enters (P i) p (a + r • (c-b)) := by
  have germ : ∀ᶠ z in nhds p, H =ᶠ[nhds z] P i :=
    eventually_eventually_nhds.mpr (B.same_near w e path hp)
  let f := AffineMap.lineMap (k := ℝ) p (a + r • (c-b))
  have cts : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds p) := by
    simpa [f,ContinuousWithinAt] using
      (f.continuous_of_finiteDimensional.continuousWithinAt (s := Ioi 0) (x := 0))
  have sub := path.trans B.host.1.isClosed.frontier_subset
  have h := enters_parallel B.convex ha (sub (left_mem_segment ..)) (sub (right_mem_segment ..)) hp r
  filter_upwards [cts.eventually germ,h] with t ht st
  exact ht.mem_interior_iff.mp st

end Tiling

/-- Read a one-sided approach after transporting a boundary edge
from another placement, including a possible reflection. -/
theorem Tiling.enters_image {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
    (B : Tiling H P) (w : LeafRawPlacement.Raw (CommonEdgeOwners.withExterior H P))
    {i : K} {R : Set Plane} {a b c p : Plane} (g : RigidMotion)
    (place : g.toEquiv '' R = P i)
    (e : trueEdge (P i) (g.toEquiv b) (g.toEquiv c))
    (path : segment ℝ (g.toEquiv b) (g.toEquiv c) ⊆ frontier H)
    (hp : p ∈ openSegment ℝ b c) (ha : g.toEquiv a ∈ interior H) (r : ℝ) :
    Enters R p (a + r • (c-b)) := by
  have po : g.toEquiv p ∈ openSegment ℝ (g.toEquiv b) (g.toEquiv c) := by
    rw [← coe_asAffine,← image_openSegment]
    exact mem_image_of_mem _ hp
  have h := B.enters_side w e path po ha r
  let F := scaleHomeomorph g.toEquiv 1 one_ne_zero (rigid_scale g)
  have eq : g.toEquiv '' interior R = interior (P i) := by
    rw [← place]; exact F.image_interior R
  filter_upwards [h] with t ht
  rw [← eq,← coe_asAffine] at ht
  have z : asAffine g a + r • (asAffine g c - asAffine g b) =
      asAffine g (a + r • (c-b)) := by
    rw [add_comm a]
    change _ = asAffine g (r • (c -ᵥ b) +ᵥ a)
    rw [AffineMap.map_vadd,map_smul,AffineMap.linearMap_vsub]
    exact add_comm ..
  rw [z,← AffineMap.apply_lineMap,coe_asAffine] at ht
  exact (g.toEquiv.injective.mem_set_image).mp ht

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/RimMeasures.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.RimEnds
-- import hoisted: import PolygonDissection.Research.RowGraph.FullSide
-- import hoisted: import PolygonDissection.Research.RowGraph.BoundaryValue

/-! # Physical lengths, corners and open joints at saturation -/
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

open ProblemNormalization

theorem span_pos (x : F) : 0 < span w x := by
  apply Real.sqrt_pos.mpr
  exact lt_of_le_of_ne (by unfold sqDist; positivity)
    (fun e => (w.edges.edge x.val).1 (eq_of_sqDist_eq_zero e.symm))

omit [Fintype K] in
theorem span_sum {p q r : Plane} (h : q ∈ segment ℝ p r) :
    Real.sqrt (sqDist p q) + Real.sqrt (sqDist q r) = Real.sqrt (sqDist r p) := by
  obtain ⟨u,v,hu,hv,s,rfl⟩ := h
  rw [show u=1-v by linarith,← mix_eq_smul,
    show sqDist p (mix p r v) = sqDist (mix p r v) p by unfold sqDist;ring,
    sqDist_mix_left,sqDist_mix_right,
    show sqDist r p = sqDist p r by unfold sqDist;ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hv,
    Real.sqrt_sq (by linarith : 0 ≤ 1-v)]
  ring

def cornerEnd (b : Bool) : Side w ≃ ↥(corners w) :=
  if b then sideCorners w B else (faceStep w none).trans (sideCorners w B)

theorem corner_end_eq (s : Side w) (b : Bool) :
    (B.cornerEnd w b s).val = extreme w s b := by cases b <;> rfl

include B

theorem extreme_unique {s t : Side w} {b} (e : extreme w s b = extreme w t b) : s = t :=
  (B.cornerEnd w b).injective (Subtype.ext (by rw [corner_end_eq,corner_end_eq,e]))

theorem seam_joint {s : Side w} (split : s ∈ splitSides w h) : Joint H P (seam w h s) := by
  have hl : (σ).SameCycle s.val (lead w h s) := sameCycle_apply_right.mpr .rfl
  have hr := sameCycle_apply_right.mpr hl
  obtain ⟨i,u⟩ := Option.ne_none_iff_exists'.mp (B.chain_real w h hl (lead_ne w h s))
  obtain ⟨j,v⟩ := Option.ne_none_iff_exists'.mp (B.chain_real w h hr ((mem_split w h).mp split))
  refine ⟨((B.rim_same w h hl).mp (B.exterior_rim w s.property)) (right_mem_segment ..),i,j,
    fun e => follow_owner w h _ (v.trans ((congrArg some e.symm).trans u.symm)),
    B.step_inside w u (right_mem_segment ..),?_⟩
  unfold seam
  rw [← follow_point w h]
  exact B.step_inside w v (left_mem_segment ..)

variable (sat : (splitSides w h).card = (marks w).card)

include sat in
theorem seam_onto {p} (hp : p ∈ marks w) :
    ∃ s ∈ splitSides w h, seam w h s = p := by
  have eq : (splitSides w h).image (seam w h) = marks w := by
    apply Finset.eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun _ hx => B.seam_mark w h hx
    rw [card_image_iff.mpr (fun _ tx _ ty => B.seam_unique w h tx ty),sat]
  rw [← eq] at hp
  exact mem_image.mp hp

variable {L : ℝ} (a : Equilateral H L) {s : Side w}
include a

theorem span_single (one : s ∉ splitSides w h) (b : Bool) :
    span w (nearEnd w h s b) = L := by
  have e := (gap_reset w h s).1
  have f := (gap_reset w h s).2
  change w.edges.p (nearEnd w h s false).val = _ at f
  rw [single_end w h one false true] at f
  rw [single_end w h one b true,span,f]
  change Real.sqrt (sqDist _ (w.edges.q (gap w h s).val)) = L
  rw [e]
  exact a.length _ _ (RegularHull.reverse (B.true_side w s.property))

include sat

theorem span_pair (split : s ∈ splitSides w h) (b : Bool) :
    span w (nearEnd w h s b) + span w (nearEnd w h s (!b)) = L := by
  suffices g : span w (nearEnd w h s false) + span w (nearEnd w h s true) = L by
    cases b
    · exact g
    exact (add_comm ..).trans g
  have m : seam w h s ∈ segment ℝ (w.edges.q s.val) (w.edges.p s.val) := by
    rw [seam,← follow_point w h (lead w h s)]
    exact B.step_segment w h (s := s) (sameCycle_apply_right.mpr (sameCycle_apply_right.mpr .rfl))
  have u : w.edges.p (nearEnd w h s false).val = _ := (gap_reset w h s).2
  have v : w.edges.q (nearEnd w h s true).val = _ := (gap_reset w h s).1
  have f : w.edges.p (nearEnd w h s true).val = seam w h s := B.inner_foot w h sat split true
  have d : w.edges.q (nearEnd w h s false).val = seam w h s := B.inner_foot w h sat split false
  rw [span,span,u,v,d,f,span_sum m]
  exact a.length _ _ (B.true_side w s.property)

theorem span_bound (i : F) : span w i ≤ L := by
  obtain ⟨s,b,rfl⟩ := B.every_interval w h sat i
  by_cases m : s ∈ splitSides w h
  · exact le_of_lt ((lt_add_of_pos_right _ (span_pos w _)).trans_eq (B.span_pair w h sat a m b))
  exact (B.span_single w h a m _).le

omit sat a in
include w h in
theorem rim_interval {i : K} {p q : Plane} (e : trueEdge (P i) p q)
    (r : segment ℝ p q ⊆ frontier H) :
    ∃ x : F, span w x = Real.sqrt (sqDist p q) ∧
      LeafActualCongruence.sameEnds (w.edges.p x.val) (w.edges.q x.val) p q := by
  obtain ⟨d,o,dire⟩ := w.edges.covers (some i) _ _ e
  have m : Rim w d := by
    rcases dire with ⟨a,b⟩|⟨a,b⟩
    · rwa [Rim,a,b]
    rwa [Rim,a,b,segment_symm]
  obtain ⟨j,u,ext⟩ := (B.rim_cycle w h).mp m
  have real : ¬ Exterior w (d,true) := by rw [Exterior];simp [o]
  let x : F := ⟨d,real,free_along w h u.symm (fun v => v.1 ext)⟩
  refine ⟨x,?_,dire⟩
  change Real.sqrt (sqDist (w.edges.p d) (w.edges.q d)) = _
  rcases dire with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  rw [a,b,show sqDist q p = sqDist p q by unfold sqDist;ring]

end Tiling

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/BoundaryPairs.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.RimMeasures
-- import hoisted: import PolygonDissection.Research.RowGraph.ClusterPaths

/-! # Reading matched free intervals without a choice of scale

The same involution preserves the actual lengths and the two vertex
components in the order given by its reversal bit. A set of physical
sites closed under the matching is constant on each vertex tree.
-/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open Tiling EndpointGeometry LeafVDComponent
local notation "W" => D.wiring one_pos

abbrev paired := (W).swap

theorem paired_inv : Function.Involutive D.paired := (W).swap_inv
theorem paired_ne (i) : D.paired i ≠ i := (W).swap_ne i

theorem paired_span (i) : D.physicalLength (D.paired i) = D.physicalLength i := by
  have e := (W).iso i
  change (W).len (D.paired i) = (W).len i at e
  rw [D.wire_track,D.read_length one_pos,D.read_length one_pos,div_one,div_one] at e
  exact e

theorem span₁ (i) : D.physicalLength (.inl i) = span D.t i := rfl
theorem span₂ (i) : D.physicalLength (.inr i) = span D.s i := rfl

def hue (i : D.Intervals) (b : Bool) := D.cluster (D.site (i,b))

theorem paired_hue (i) (b) : D.hue (D.paired i) (xor b ((W).flip i)) = D.hue i b :=
  D.home_move one_pos (i,b)

theorem matched {i j} (e : D.paired i = j) (b c : Bool) :
    (D.hue i b = D.hue j c ∧ D.hue i (!b) = D.hue j (!c)) ∨
    (D.hue i b = D.hue j (!c) ∧ D.hue i (!b) = D.hue j c) := by
  have u := (D.paired_hue i b).symm
  have v := (D.paired_hue i (!b)).symm
  rw [e] at u v
  cases e' : (W).flip i <;> rw [e'] at u v <;> cases b <;> cases c <;> first
    | exact .inl ⟨u,v⟩
    | exact .inr ⟨u,v⟩

theorem paired_symm {i j} (e : D.paired i = j) : D.paired j = i := by rw [← e,D.paired_inv]

theorem propagate {C : D.Cluster} (tree : D.disk C) (P : D.V → Prop)
    (keep : ∀ i b, D.hue i b = C → P (D.site (i,b)) → P (D.site ((W).move (i,b))))
    {i j b c} (hi : D.hue i b = C) (hj : D.hue j c = C) (p : P (D.site (i,b))) :
    P (D.site (j,c)) := by
  let Q (x) := D.cluster x = C ∧ P x
  let color (d : D.Ports) := Q (D.vertex d.val)
  have step (d) (h : color d) : color (D.matePort d) := by
    obtain ⟨⟨i,b⟩,rfl⟩ := D.encode.surjective d
    rw [← D.wire_move one_pos]
    exact ⟨(D.paired_hue i b).trans h.1,keep i b h.1 h.2⟩
  have paint (d) : color (D.matePort d) = color d := by
    apply propext
    refine ⟨fun h => ?_,step d⟩
    have t := step _ h
    obtain ⟨x,rfl⟩ := D.encode.surjective d
    rwa [← D.wire_move one_pos,← D.wire_move one_pos,(W).move_inv] at t
  have turn (d) : color (D.localLink d) = color d := by
    apply congrArg Q
    exact Subtype.ext (J_vertex D.t D.s D.ht D.hs d)
  obtain ⟨r,rfl⟩ := D.cluster_onto C
  have e := D.tree_monochrome color paint turn (fun _ _ _ _ k => congrArg Q k)
    ((D.disk_iff r).mp tree) (x := D.encode (i,b)) (y := D.encode (j,c))
    ((mem_component _ _ _ _).mp ((D.cluster_iff _ _).mp hi))
    ((mem_component _ _ _ _).mp ((D.cluster_iff _ _).mp hj))
  have h : color (D.encode (j,c)) := e ▸ (show color (D.encode (i,b)) from ⟨hi,p⟩)
  exact h.2

/-- A path with ends on opposite hosts contains a direct match from
the first host to the second, even if it changes shore many times. -/
theorem cross_port {c : (W).cut.Class} (m : ((W).record c).Mixed) :
    ∃ i j b, D.paired (.inl i) = .inr j ∧ (W).cut.cls (.inl i,b) = c := by
  obtain ⟨u,hu,_,lu⟩ := ((W).visit_iff c false).mp m.1
  obtain ⟨v,hv,_,rv⟩ := ((W).visit_iff c true).mp m.2
  rw [D.wire_kind one_pos] at lu rv
  by_contra! no
  have keep (d) (h : (W).cut.cls d = c) : D.side (D.site d) = false := by
    have path := ((W).cut.cls_eq u d).mp (hu.trans h.symm)
    clear h
    induction path with
    | refl => exact lu
    | @tail w z r s ih =>
      rcases s with rfl|rfl
      · rcases w with ⟨i|i,b⟩
        · change D.side (D.site (D.paired (.inl i),xor b _)) = false
          cases e : D.paired (.inl i) with
          | inl _ => rfl
          | inr j => exact (no i j b e ((((W).cut.cls_eq _ _).mpr r).symm.trans hu)).elim
        exact Bool.noConfusion (show true = false from ih)
      change D.side (D.site ((W).join w)) = false
      rwa [D.site_join]
  exact Bool.noConfusion (rv.symm.trans (keep v hv))

/-- Two mixed paths of a vertex tree must meet different intervals on
the first host if no crossing interval has both ends in this tree. -/
theorem two_transfers {C : D.Cluster} (tree : D.disk C) (x : 0 < D.r C) (y : 0 < D.sCount C)
    (single : ∀ i j, D.paired (.inl i) = .inr j → ¬ ∀ b, D.hue (.inl i) b = C) :
    ∃ i k, i ≠ k ∧ (∃ j b, D.paired (.inl i) = .inr j ∧ D.hue (.inl i) b = C) ∧
      (∃ j b, D.paired (.inl k) = .inr j ∧ D.hue (.inl k) b = C) := by
  have two : 1 < D.crossing one_pos C := D.tree_two_crossings one_pos tree x y
  rw [crossing,atCluster,fibre] at two
  simp only [WalkData.crosses,sum_boole,Nat.cast_id] at two
  obtain ⟨c,d,hc,hd,ne⟩ := one_lt_card_iff.mp two
  simp only [mem_filter] at hc hd
  obtain ⟨i,j,b,p,r⟩ := D.cross_port hc.2
  obtain ⟨k,l,t,q,s⟩ := D.cross_port hd.2
  have u : D.hue (.inl i) b = C :=
    (congrArg (D.tag one_pos) r).trans hc.1.2
  have v : D.hue (.inl k) t = C :=
    (congrArg (D.tag one_pos) s).trans hd.1.2
  refine ⟨i,k,?_,⟨j,b,p,u⟩,⟨l,t,q,v⟩⟩
  rintro rfl
  have n : b ≠ t := fun e => ne (r.symm.trans (e.symm ▸ s))
  apply single i j p
  intro a
  cases a <;> cases b <;> cases t <;> first | exact u | exact v | contradiction

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/CircleGap.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.RowGraph.Acute

/-! # The long chord test inside a regular hexagon

For two points p,q on the unit circle separated by √3, the defect
of the 60 degree cone factors into the power of the observation
point and a second expression with a controlled sign.
-/
namespace PolygonDissection.Research.RowGraph.Hex
open ProblemStatement RegularHull TargetAcuteCone TargetCornerGeometry
open LeafRigidCorners LeafTrueEdges
open scoped Classical Real BigOperators
noncomputable section
variable {a : ℝ} {x y z : Plane}
local notation "T" => TargetCornerOwnership.corner

theorem gram (x y z : Plane) :
    dot x x * dot y y * dot z z + 2 * dot x y * dot x z * dot y z -
      dot x x * dot y z ^ 2 - dot y y * dot x z ^ 2 - dot z z * dot x y ^ 2 = 0 := by
  unfold dot
  ring

theorem distance_dot (x y : Plane) :
    sqDist x y = dot x x + dot y y - 2 * dot x y := by
  unfold sqDist dot
  ring

theorem observe (x y z : Plane) :
    dot (diff x z) (diff y z) = dot x y - dot x z - dot y z + dot z z := by
  unfold dot diff
  ring

theorem circle_factor (u : dot x x = 1) (v : dot y y = 1) (len : sqDist x y = 3) (z : Plane) :
    slack z x y =
      -3 * (1-dot z z) * (1-dot z z + 2*dot (diff x z) (diff y z)) := by
  rw [distance_dot,u,v] at len
  have h : dot x y = -1/2 := by linarith
  have e := gram x y z
  rw [u,v,h] at e
  rw [slack,observe,distance_dot,distance_dot,u,v,h]
  linear_combination -4 * e

theorem long_chord (u : dot x x = 1) (v : dot y y = 1) (len : sqDist x y = 3)
    (disk : dot z z ≤ 1) (cone : 0 ≤ slack z x y)
    (acute : 0 ≤ dot (diff x z) (diff y z)) :
    dot z z = 1 ∧ slack z x y = 0 := by
  have e := circle_factor u v len z
  rcases disk.eq_or_lt with eq|lt
  · exact ⟨eq,by rw [e,eq]; ring⟩
  have h : 0 < 1 - dot z z := by linarith
  have k := add_pos_of_pos_of_nonneg h (show 0 ≤ 2 * dot (diff x z) (diff y z) by positivity)
  exact (not_lt.mpr cone (e.trans_lt (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by norm_num) h) k))).elim

theorem opposite_ends (u : dot x x = 1) (v : dot y y = 1) (len : sqDist x y = 4)
    (disk : dot z z ≤ 1) : dot (diff x z) (diff y z) ≤ 0 := by
  rw [distance_dot,u,v] at len
  have h : dot x y = -1 := by linarith
  have e := gram x y z
  rw [u,v,h] at e
  rw [observe,h]
  have sum : dot x z + dot y z = 0 := by
    apply sq_eq_zero_iff.mp
    linear_combination -e
  linarith

theorem disk {x : Plane} (h : x ∈ hexagon) : dot x x ≤ 1 := by
  have le := radial_distance (a := 1) (c := 0) (n := 6) h
  rw [sub_zero,norm_one] at le
  have t := pow_le_pow_left₀ (norm_nonneg _) le 2
  rw [Complex.sq_norm,Complex.normSq_apply,one_pow] at t
  exact t

/-- The indexed vertices of the unit hexagon. -/
def V := vertex 0 1 6

theorem unit (i : Fin 6) : dot (V i) (V i) = 1 := by
  have n : ‖Aligned.coord (V i)‖ = 1 := by
    rw [V,vertex,coord_pt,zero_add,radial_norm,norm_one]
  have h := congrArg (· ^ 2) n
  try dsimp only at h
  rw [Complex.sq_norm,Complex.normSq_apply,one_pow] at h
  exact h

theorem on_circle (h : z ∈ hexagon) (e : dot z z = 1) : ∃ i, V i = z := by
  apply on_unit_circle (n := 6) one_ne_zero 0 h
  rw [frame,sub_zero,norm_div,radial_norm,norm_one,div_one]
  have t : ‖Aligned.coord z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    exact e
  nlinarith [norm_nonneg (Aligned.coord z)]

theorem at_vertex (i : Fin 6) : trueCorner hexagon (V i) :=
  RegularHull.corner 0 one_ne_zero (by decide) i

theorem v_inj : Function.Injective V := vertex_injective one_ne_zero _ _

theorem next_six (i : Fin 6) : ProblemStatement.next i = i+1 := by
  exact (by decide : ∀ j : Fin 6, ProblemStatement.next j = j+1) i

theorem full_six (i : Fin 6) : trueEdge hexagon (V i) (V (i+1)) := by
  rw [← next_six]
  exact side_true _ one_ne_zero (by decide) i

theorem radial_add1 (i : Fin 6) : radial 1 (i+1) = radial 1 i * Aligned.step 6 := by
  rw [← next_six,radial_next]

open Fin.NatCast in
theorem chord_square (i : Fin 6) (t : ℕ) :
    sqDist (V (i + (t : Fin 6))) (V i) = 2 * (1 - (Aligned.step 6 ^ t).re) := by
  have e : radial 1 (i+(t : Fin 6)) = radial 1 i * Aligned.step 6 ^ t := by
    induction t with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,← add_assoc,radial_add1,ih,pow_succ,mul_assoc]
  rw [sq_norm]
  unfold V
  rw [vertex,vertex,coord_pt,coord_pt,add_sub_add_left_eq_sub,e,
    show radial 1 i * Aligned.step 6 ^ t - radial 1 i =
      radial 1 i * (Aligned.step 6 ^ t - 1) by ring,norm_mul,radial_norm,norm_one,one_mul,
    unit_distance (Conjugates.unit_power 6 t)]

theorem short (i : Fin 6) : sqDist (V (i+1)) (V i) = 1 := by
  have h := chord_square i 1
  norm_num [step_six] at h
  exact h

theorem long (i : Fin 6) : sqDist (V (i+2)) (V i) = 3 := by
  have h := chord_square i 2
  rw [step_six] at h
  norm_num [sq] at h
  nlinarith [Real.sq_sqrt (by positivity : (0:ℝ) ≤ 3)]

theorem diam (i : Fin 6) : sqDist (V (i+3)) (V i) = 4 := by
  have h := chord_square i 3
  have e : Aligned.step 6 ^ 3 = -1 := by
    rw [Conjugates.step_pow]
    norm_num
  rw [e] at h
  norm_num at h
  exact h

theorem dot_comm (p q : Plane) : dot p q = dot q p := by unfold dot; ring

theorem dist_comm (p q : Plane) : sqDist p q = sqDist q p := by unfold sqDist; ring

theorem plus_one (i : Fin 6) : dot (V i) (V (i+1)) = 1/2 := by
  have g := short i
  rw [distance_dot,unit,unit,dot_comm] at g
  linarith

theorem plus_two (i : Fin 6) : dot (V i) (V (i+2)) = -(1/2) := by
  have g := long i
  rw [distance_dot,unit,unit,dot_comm] at g
  linarith

theorem minus (i : Fin 6) : V (i+3) = -V i := by
  apply ProblemNormalization.eq_of_sqDist_eq_zero
  have d := diam i
  rw [distance_dot,unit,unit] at d
  have h : sqDist (V (i+3)) (-V i) =
      dot (V (i+3)) (V (i+3)) + dot (V i) (V i) + 2 * dot (V (i+3)) (V i) := by
    simp [dot,sqDist];ring
  rw [h,unit,unit]
  linarith

theorem frame_projection (i : Fin 6) (p : Plane) : dot (V i) p = (frame 0 1 i p).re := by
  rw [V,vertex,zero_add,frame,sub_zero,div_eq_mul_inv,
    Complex.inv_eq_conj (by rw [radial_norm,norm_one] : ‖radial 1 i‖ = 1)]
  simp [Complex.mul_re,Aligned.coord,dot,pt]
  ring

variable {i j : Fin 6}

theorem dot_other (ne : i ≠ j) : dot (V i) (V j) ≤ 1/2 := by
  rw [frame_projection]
  simpa [V,step_six] using projected_vertex one_ne_zero 0 ne

theorem adjacent_sum (ne : i ≠ j) (m : z ∈ hexagon) :
    dot (V i) z + dot (V j) z ≤ 3/2 := by
  rw [frame_projection,frame_projection]
  have e := pair_support (c := 0) one_ne_zero ne m
  rw [step_six] at e
  norm_num at e
  linarith

end
end PolygonDissection.Research.RowGraph.Hex
end

section
-- Source: PolygonDissection/Research/RowGraph/CornerCuts.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.RowGraph.RimMeasures
-- import hoisted: import PolygonDissection.Research.RowGraph.SingleOwner

/-! # Open sides and original corners use disjoint boundary changes -/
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

/-- Index the host vertices in rim order using the actual exterior true edges. -/
structure RimIndex {m : ℕ} [NeZero m] (x : Fin m → Plane) where
  idx : Fin m ≃ Side w
  begin_at : ∀ i, w.edges.q (idx i).val = x i
  finish_at : ∀ i, w.edges.p (idx i).val = x (i+1)

variable {m : ℕ} [NeZero m] {x : Fin m → Plane} (E : RimIndex w x)
def openCuts := univ.filter (fun i => E.idx i ∈ splitSides w h)
def vertexCuts (x : Fin m → Plane) (H : Set Plane) (P : K → Set Plane) :=
  univ.filter (fun i => Joint H P (x i))

theorem open_iff (i) : i ∈ openCuts w h E ↔ E.idx i ∈ splitSides w h := by simp [openCuts]

omit [NeZero m] [Fintype K] in
theorem vertex_iff (i) : i ∈ vertexCuts x H P ↔ Joint H P (x i) := by simp [vertexCuts]

theorem open_count : (openCuts w h E).card = (splitSides w h).card := by
  apply card_bij (fun i _ => E.idx i)
  · exact fun i => (open_iff _ _ _ _).mp
  · exact fun _ _ _ _ e => E.idx.injective e
  intro s e
  obtain ⟨i,rfl⟩ := E.idx.surjective s
  exact ⟨i,(open_iff _ _ _ _).mpr e,rfl⟩

include B E
theorem rim_corner (i) : x i ∈ corners w := by
  rw [← E.begin_at i]
  exact B.extreme_corner w _ false

theorem rim_onto {p} (hp : p ∈ corners w) : ∃ i, x i = p := by
  obtain ⟨s,e⟩ := (B.cornerEnd w false).surjective ⟨p,hp⟩
  obtain ⟨i,rfl⟩ := E.idx.surjective s
  exact ⟨i,(E.begin_at i).symm.trans
    ((B.corner_end_eq w (E.idx i) false).symm.trans (congrArg Subtype.val e))⟩

theorem rim_inj : Function.Injective x := by
  intro i j e
  apply E.idx.injective
  apply B.extreme_unique w (b := false)
  exact (E.begin_at _).trans (e.trans (E.begin_at _).symm)

theorem cut_count :
    (openCuts w h E).card + (vertexCuts x H P).card ≤ {p | Joint H P p}.ncard := by
  let S := splitSides w h
  let C := vertexCuts x H P
  let L := S.image (seam w h)
  let R := C.image x
  have dis : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro p l r
    obtain ⟨s,u,rfl⟩ := mem_image.mp l
    obtain ⟨i,_,e⟩ := mem_image.mp r
    exact ((mem_marks w).mp (B.seam_mark w h u)).2.1 (e ▸ B.rim_corner w E i)
  have sub : (↑(L ∪ R) : Set Plane) ⊆ {p | Joint H P p} := by
    intro p hp
    rcases mem_union.mp hp with l|r
    · obtain ⟨s,u,rfl⟩ := mem_image.mp l
      exact B.seam_joint w h u
    obtain ⟨i,u,rfl⟩ := mem_image.mp r
    exact (vertex_iff i).mp u
  have f : {p | Joint H P p}.Finite :=
    w.vertices.finite_toSet.subset (fun p hp => B.joint_vertex w hp)
  have b := Set.ncard_le_ncard sub f
  have coe (A : Finset Plane) : (A : Set Plane).ncard = A.card := by simp
  rw [coe,card_union_of_disjoint dis] at b
  rw [open_count]
  unfold L R at b
  rw [card_image_iff.mpr (fun s ms t mt => B.seam_unique w h ms mt),
    Finset.card_image_of_injective _ (B.rim_inj w E)] at b
  exact b

theorem uncut {i} (u : i ∉ openCuts w h E) :
    ∃ k, trueEdge (P k) (x i) (x (i+1)) ∧ x i ∈ P k ∧ x (i+1) ∈ P k := by
  obtain ⟨k,_,e,l⟩ := B.complete_side w h (mt (open_iff w h E i).mpr u)
  rw [E.begin_at,E.finish_at] at e l
  exact ⟨k,e,l (left_mem_segment ..),l (right_mem_segment ..)⟩

theorem same_piece {i} (u : i ∉ vertexCuts x H P) {k j} (p : x i ∈ P k) (q : x i ∈ P j) :
    k = j := by
  by_contra ne
  exact u ((vertex_iff i).mpr ⟨((B.mem_corners w).mp (B.rim_corner w E i)).1,k,j,ne,p,q⟩)

omit B E

include B E in
/-- An uncut arc has a single owner, even if either endpoint is a joint. -/
theorem extend_arc {i} (u : i ∉ openCuts w h E) (c : i ∉ vertexCuts x H P)
    {k} (p : x i ∈ P k) : x (i+1) ∈ P k := by
  obtain ⟨j,_,q,r⟩ := B.uncut w h E u
  exact (B.same_piece w E c q p) ▸ r

def cut (S : Finset (Fin m)) (i : Fin m) : ℕ := if i ∈ S then 1 else 0

omit [NeZero m] in
theorem cut_pos {S : Finset (Fin m)} {i} (hi : i ∈ S) : 1 ≤ cut S i :=
  by rw [cut,if_pos hi]

theorem cut_sum (S : Finset (Fin m)) (j : Fin m) : ∑ i, cut S (i+j) = S.card := by
  have e := Equiv.sum_comp (Equiv.addRight j) (cut S)
  rw [show (∑ i, cut S i) = S.card by simp [cut,sum_boole]] at e
  exact e

open Fin.NatCast in
/-- Count each open cut in all d+1 arcs containing its side, and
each corner cut only in the d arcs containing that corner internally. -/
theorem arc_count (S C : Finset (Fin m)) (d : ℕ)
    (meet : ∀ i, 1 ≤ cut S i + ∑ j ∈ range d,
      (cut S (i+(j:Fin m)+1) + cut C (i+(j:Fin m)+1))) :
    m ≤ S.card + d*(S.card+C.card) := by
  have tot := sum_le_sum (s := Finset.univ) (fun i _ => meet i)
  rw [sum_add_distrib, sum_comm] at tot
  have k : ∑ i, cut S i = S.card := by simpa using cut_sum S 0
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,k,
    add_assoc,sum_add_distrib,cut_sum,card_range] using tot

include B E in
theorem only_open (two : {p | Joint H P p}.ncard = 2)
    (d : ℕ) (size : m = 2*(d+1)) (hit : m ≤ (openCuts w h E).card +
      d*((openCuts w h E).card+(vertexCuts x H P).card)) :
    (openCuts w h E).card = 2 ∧ ∀ i, i ∉ vertexCuts x H P := by
  have n := B.cut_count w h E
  rw [two] at n
  have h := Nat.mul_le_mul_left d n
  refine ⟨by omega,fun i c => ?_⟩
  have l := card_pos.mpr ⟨i,c⟩
  omega

include B w in
theorem polygon_index {c b : ℂ} (nz : b ≠ 0) (size : 3 ≤ m)
    (next : ∀ i : Fin m, ProblemStatement.next i = i+1)
    (host : H = RegularHull.polygon c b m) :
    Nonempty (RimIndex w (RegularHull.vertex c b m)) := by
  subst H
  refine ⟨⟨B.sideNumber w nz size,B.side_q w nz size,?_⟩⟩
  intro i
  rw [B.side_p w nz size,next]

include B E in
theorem no_corner_joint (no : ∀ i, i ∉ vertexCuts x H P) (z : Plane) (j : Joint H P z) :
    z ∉ corners w := by
  intro m
  obtain ⟨i,rfl⟩ := B.rim_onto w E m
  exact no i ((vertex_iff i).mpr j)

end Tiling

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/DiameterCut.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Barrier
-- import hoisted: import PolygonDissection.Research.RowGraph.CircleGap

/-! # The rim on one side of a diameter

The sign function is a linear combination of two hexagonal
coordinates. The proof needs no choice of a horizontal direction.
-/
namespace PolygonDissection.Research.RowGraph.Hex
open ProblemStatement RegularHull TargetAcuteCone TargetCornerGeometry
open LeafRigidCorners LeafTrueEdges
open scoped Classical Real BigOperators
noncomputable section
variable {a : ℝ} {x y z : Plane}
local notation "T" => TargetCornerOwnership.corner

def height (i : Fin 6) (p : Plane) := 2*dot (V (i+1)) p - dot (V i) p

theorem height_neg (i : Fin 6) (p : Plane) : height (i+3) p = -height i p := by
  rw [height,height,add_right_comm i,minus,minus]
  simp [dot]; ring

theorem height_values (i : Fin 6) :
    height i (V i) = 0 ∧ height i (V (i+1)) = 3/2 ∧ height i (V (i+2)) = 3/2 ∧
      height i (V (i+3)) = 0 := by
  have e := plus_one (i+1)
  rw [add_assoc,show (1:Fin 6)+1 = 2 by decide] at e
  simp only [height,unit,dot_comm (V (i+1)) (V i),plus_one,plus_two,e,minus]
  have ng (p q : Plane) : dot p (-q) = -dot p q := by simp [dot];ring
  simp only [ng,dot_comm (V (i+1)) (V i),plus_one,unit]
  norm_num

theorem on_axis {u v z : Plane} (hu : dot u u = 1) (hv : dot v v = 1)
    (uv : dot u v = 1/2) (h : 2 * dot v z - dot u z = 0)
    (hz : dot z z ≤ 1) : z ∈ segment ℝ u (-u) := by
  have e := gram u v z
  rw [hu,hv,uv,show dot u z = 2*dot v z by linarith] at e
  have q : dot z z = dot u z ^ 2 := by
    rw [show dot u z = 2*dot v z by linarith]
    linarith
  have lo : -1 ≤ dot u z := by nlinarith [sq_nonneg (dot u z + 1)]
  have hi : dot u z ≤ 1 := by nlinarith [sq_nonneg (dot u z - 1)]
  refine ⟨(1 + dot u z)/2,(1 - dot u z)/2,by linarith,by linarith,by ring,?_⟩
  apply ProblemNormalization.eq_of_sqDist_eq_zero
  set t := dot u z
  have f : sqDist (((1+t)/2) • u + ((1-t)/2) • (-u)) z =
      t^2 * dot u u - 2*t*dot u z + dot z z := by
    simp [sqDist,dot];ring
  rw [f,hu,q]
  unfold t
  ring

theorem on_diameter (i : Fin 6) (m : z ∈ hexagon) (hz : height i z = 0) :
    z ∈ segment ℝ (V i) (V (i+3)) := by
  rw [minus]
  exact on_axis (unit i) (unit _) (plus_one i) hz (disk m)

variable {K : Type*} {Q : K → Set Plane} (B : Tiling hexagon Q)
include B

theorem from_half [Fintype K] {i : Fin 6} {k : K}
    (all : ∀ p ∈ frontier hexagon, 0 < height i p → p ∈ Q k)
    (e : trueEdge hexagon x y)
    (hx : 0 ≤ height i x) (hy : 0 ≤ height i y) (p : 0 < height i x + height i y) :
    trueEdge (Q k) x y := by
  apply B.full_edge hexagon_regular.2.2 e
  rw [← closure_openSegment]
  apply (B.pieces k).1.isClosed.closure_subset_iff.mpr
  intro w hw
  apply all w (e.2.2.2.1 (openSegment_subset_segment _ _ _ hw))
  obtain ⟨a,b,pa,pb,_,rfl⟩ := hw
  rw [show height i (a • x + b • y) = a * height i x + b * height i y by
    simp [height,dot];ring]
  rcases hx.eq_or_lt with t|t
  · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos pb (by linarith))
  positivity

theorem three_sides [Fintype K] (three : Fintype.card K = 3) {i : Fin 6} {k : K}
    (cut : trueEdge (Q k) (V i) (V (i+3))) :
    ∃ (j : Fin 6) (b : K), trueEdge (Q b) (V j) (V (j+1)) ∧
      trueEdge (Q b) (V (j+1)) (V (j+2)) ∧ trueEdge (Q b) (V (j+2)) (V (j+3)) := by
  obtain ⟨j,b,all⟩ : ∃ (j : Fin 6) (b : K), ∀ p ∈ frontier hexagon, 0 < height j p → p ∈ Q b := by
    have ct : Continuous (height i) := by unfold height dot; fun_prop
    rcases B.one_half three (j := k) ct (fun _ m h => cut.2.2.2.1 (on_diameter i m h))
      with ⟨k,h⟩|⟨k,h⟩
    · exact ⟨i+3,k,fun p hp v => h p hp (by rw [height_neg] at v; linarith)⟩
    exact ⟨i,k,h⟩
  obtain ⟨u,v,w,t⟩ := height_values j
  have a := full_six (j+1)
  have d := full_six (j+2)
  rw [add_assoc,show (1 : Fin 6)+1 = 2 by decide] at a
  rw [add_assoc,show (2 : Fin 6)+1 = 3 by decide] at d
  refine ⟨j,b,from_half B all (full_six j) ?_ ?_ ?_,from_half B all a ?_ ?_ ?_,
    from_half B all d ?_ ?_ ?_⟩ <;> linarith

end
end PolygonDissection.Research.RowGraph.Hex
end

section
-- Source: PolygonDissection/Research/RowGraph/SideSites.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.FaceWalk
-- import hoisted: import PolygonDissection.Research.RowGraph.BoundaryPairs
-- import hoisted: import PolygonDissection.Research.RowGraph.JointBudget

/-! # Original corners and seams as positions of the same vertex graph -/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open Tiling EndpointGeometry LeafVDComponent
local notation "W" => D.wiring one_pos

local notation "L" => Side D.t
local notation "R" => Side D.s
local notation "I" => nearEnd D.t D.ht
local notation "J₀" => nearEnd D.s D.hs

def end₁ (s : L) (b : Bool) := D.site (.inl (I s b),b)
def end₂ (s : R) (b : Bool) := D.site (.inr (J₀ s b),b)
def mid₁ (s : L) := D.site (.inl (I s false),true)
def mid₂ (s : R) := D.site (.inr (J₀ s false),true)

theorem end₁_point (s : L) (b) : D.point (D.end₁ s b) = extreme D.t s b :=
  outer_foot D.t D.ht s b
theorem end₂_point (s : R) (b) : D.point (D.end₂ s b) = extreme D.s s b :=
  outer_foot D.s D.hs s b
theorem mid₁_point (s : L) : D.point (D.mid₁ s) = seam D.t D.ht s :=
  congrArg D.t.edges.q (start_end _ _ _)
theorem mid₂_point (s : R) : D.point (D.mid₂ s) = seam D.s D.hs s :=
  congrArg D.s.edges.q (start_end _ _ _)

theorem end₁_mem (s : L) (b) : D.end₁ s b ∈ D.leftSet :=
  (D.mem_left _).mpr ⟨rfl,(D.end₁_point s b).symm ▸ D.left.extreme_corner D.t s b⟩
theorem end₂_mem (s : R) (b) : D.end₂ s b ∈ D.rightSet :=
  (D.mem_right _).mpr ⟨rfl,(D.end₂_point s b).symm ▸ D.right.extreme_corner D.s s b⟩

theorem _root_.PolygonDissection.Research.RowGraph.Tiling.extreme_step
    (w : LeafRawPlacement.Raw (CommonEdgeOwners.withExterior H P)) (s : Side w) :
    extreme w (faceStep w none s) true = extreme w s false := rfl

theorem end₁_step (s : L) : D.end₁ (faceStep D.t none s) true = D.end₁ s false :=
  D.ext_vertex (((D.mem_left _).mp (D.end₁_mem _ _)).1.trans
    ((D.mem_left _).mp (D.end₁_mem _ _)).1.symm)
    ((D.end₁_point _ _).trans ((extreme_step D.t s).trans (D.end₁_point _ _).symm))

theorem end₂_step (s : R) : D.end₂ (faceStep D.s none s) true = D.end₂ s false :=
  D.ext_vertex (((D.mem_right _).mp (D.end₂_mem _ _)).1.trans
    ((D.mem_right _).mp (D.end₂_mem _ _)).1.symm)
    ((D.end₂_point _ _).trans ((extreme_step D.s s).trans (D.end₂_point _ _).symm))

theorem end₁_ne (s : L) : D.end₁ s false ≠ D.end₁ s true := by
  intro e
  have h := congrArg D.point e
  rw [end₁_point,end₁_point] at h
  exact ends_ne _ _ h

theorem end₂_ne (s : R) : D.end₂ s false ≠ D.end₂ s true := by
  intro e
  have h := congrArg D.point e
  rw [end₂_point,end₂_point] at h
  exact ends_ne _ _ h

theorem end₁_all {x} (hx : x ∈ D.leftSet) (b : Bool) : ∃ s, D.end₁ s b = x := by
  obtain ⟨e,h⟩ := (D.mem_left _).mp hx
  obtain ⟨s,hs⟩ := (D.left.cornerEnd D.t b).surjective ⟨_,h⟩
  refine ⟨s,D.ext_vertex e.symm ?_⟩
  rw [D.end₁_point,← D.left.corner_end_eq D.t]
  exact congrArg Subtype.val hs

theorem end₂_all {x} (hx : x ∈ D.rightSet) (b : Bool) : ∃ s, D.end₂ s b = x := by
  obtain ⟨e,h⟩ := (D.mem_right _).mp hx
  obtain ⟨s,hs⟩ := (D.right.cornerEnd D.s b).surjective ⟨_,h⟩
  refine ⟨s,D.ext_vertex e.symm ?_⟩
  rw [D.end₂_point,← D.right.corner_end_eq D.s]
  exact congrArg Subtype.val hs

theorem end₁_inj {s t : L} {b} (e : D.end₁ s b = D.end₁ t b) : s = t :=
  D.left.extreme_unique D.t ((D.end₁_point _ _).symm.trans
    ((congrArg D.point e).trans (D.end₁_point _ _)))

theorem end₂_inj {s t : R} {b} (e : D.end₂ s b = D.end₂ t b) : s = t :=
  D.right.extreme_unique D.s ((D.end₂_point _ _).symm.trans
    ((congrArg D.point e).trans (D.end₂_point _ _)))

theorem mid₁_mem {s : L} (p : s ∈ splitSides D.t D.ht) :
    D.mid₁ s ∈ D.marks ∧ D.mid₁ s ∈ D.joints false := by
  rw [D.mark₁ _ (by rfl),D.mem_joints,D.mid₁_point]
  exact ⟨(Tiling.mem_marks _).mp (D.left.seam_mark _ _ p),rfl,D.left.seam_joint _ _ p⟩

theorem mid₂_mem {s : R} (p : s ∈ splitSides D.s D.hs) :
    D.mid₂ s ∈ D.marks ∧ D.mid₂ s ∈ D.joints true := by
  rw [D.mark₂ _ (by rfl),D.mem_joints,D.mid₂_point]
  exact ⟨(Tiling.mem_marks _).mp (D.right.seam_mark _ _ p),rfl,D.right.seam_joint _ _ p⟩

theorem mid₁_inj {s t : L} (p : s ∈ splitSides D.t D.ht) (q : t ∈ splitSides D.t D.ht)
    (e : D.mid₁ s = D.mid₁ t) : s = t :=
  D.left.seam_unique D.t D.ht p q ((D.mid₁_point _).symm.trans
    ((congrArg D.point e).trans (D.mid₁_point _)))

theorem mid₂_inj {s t : R} (p : s ∈ splitSides D.s D.hs) (q : t ∈ splitSides D.s D.hs)
    (e : D.mid₂ s = D.mid₂ t) : s = t :=
  D.right.seam_unique D.s D.hs p q ((D.mid₂_point _).symm.trans
    ((congrArg D.point e).trans (D.mid₂_point _)))

variable (ht : (splitSides D.t D.ht).card = (Tiling.marks D.t).card)
    (hs : (splitSides D.s D.hs).card = (Tiling.marks D.s).card)
include ht in
theorem mid₁_site {s : L} (p : s ∈ splitSides D.t D.ht) (b) :
    D.site (.inl (I s b),!b) = D.mid₁ s := by
  refine D.ext_vertex ?_ ?_
  · rfl
  rw [D.mid₁_point]
  exact D.left.inner_foot _ _ ht p b

include hs in
theorem mid₂_site {s : R} (p : s ∈ splitSides D.s D.hs) (b) :
    D.site (.inr (J₀ s b),!b) = D.mid₂ s := by
  refine D.ext_vertex ?_ ?_
  · rfl
  rw [D.mid₂_point]
  exact D.right.inner_foot _ _ hs p b

include ht hs in
theorem mid_all {x : D.V} (h : x ∈ D.marks) :
    (∃ s ∈ splitSides D.t D.ht, D.mid₁ s = x) ∨
    (∃ s ∈ splitSides D.s D.hs, D.mid₂ s = x) := by
  cases e : D.side x
  · obtain ⟨s,p,q⟩ := D.left.seam_onto _ _ ht
      ((Tiling.mem_marks _).mpr ((D.mark₁ x e).mp h))
    exact .inl ⟨s,p,D.ext_vertex e.symm ((D.mid₁_point _).trans q)⟩
  obtain ⟨s,p,q⟩ := D.right.seam_onto _ _ hs
    ((Tiling.mem_marks _).mpr ((D.mark₂ x e).mp h))
  exact .inr ⟨s,p,D.ext_vertex e.symm ((D.mid₂_point _).trans q)⟩

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/TransferBound.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.BoundaryPairs

/-! # A capacity bound for an arbitrary set of mixed vertex trees -/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open Tiling EndpointGeometry LeafVDComponent
local notation "W" => D.wiring one_pos

/-- Two mixed paths per tree, two ends per eligible interval. At
equality every eligible interval crosses and both ends are in these
trees. No assumption on the permutation within a tree is needed. -/
theorem transfer_bound (T : Finset D.Cluster)
    (trees : ∀ C ∈ T, D.disk C ∧ 0 < D.r C ∧ 0 < D.sCount C)
    (S : Finset (Loose D.t)) (eligible : ∀ i j, D.paired (.inl i) = .inr j → i ∈ S) :
    T.card ≤ S.card ∧ (T.card = S.card → ∀ i ∈ S,
      (∃ j, D.paired (.inl i) = .inr j) ∧ ∀ b, D.hue (.inl i) b ∈ T) := by
  let V := S ×ˢ (univ : Finset Bool)
  let paint (x : Loose D.t × Bool) := D.hue (.inl x.1) x.2
  let U := V.filter fun x => ∃ j, D.paired (.inl x.1) = .inr j
  have low : T.card * 2 ≤ (U.filter (fun x => paint x ∈ T)).card := by
    have e : (U.filter (fun x => paint x ∈ T)).card = ∑ j ∈ T, #{i ∈ U | paint i = j} := by
      rw [sum_card_fiberwise_eq_card_filter]
      congr 1
      ext; simp
    rw [e,← Nat.nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro C m
    obtain ⟨tr,r,s⟩ := trees C m
    have bound := D.tree_two_crossings one_pos tr r s
    rw [crossing,atCluster,fibre] at bound
    simp only [WalkData.crosses,sum_boole,Nat.cast_id] at bound
    refine bound.trans (card_le_card_of_surjOn
      (fun x : Loose D.t × Bool => (W).cut.cls (.inl x.1,x.2)) ?_)
    intro c h
    simp only [mem_coe,mem_filter] at h
    obtain ⟨⟨_,hc⟩,a⟩ := h
    obtain ⟨i,j,b,p,g⟩ := D.cross_port a
    have t : paint (i,b) = C := (congrArg (D.tag one_pos) g).trans hc
    exact ⟨(i,b),mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨eligible _ _ p,mem_univ _⟩,j,p⟩,t⟩,g⟩
  have card : V.card = S.card * 2 := by simp [V]
  have sub : U.filter (fun x => paint x ∈ T) ⊆ V := (filter_subset ..).trans (filter_subset ..)
  have high := card_le_card sub
  refine ⟨by omega,fun e i m => ?_⟩
  have full := eq_of_subset_of_card_le sub (by omega)
  have hit (b : Bool) := mem_filter.mp
    (full.symm ▸ (mem_product.mpr ⟨m,mem_univ b⟩ : (i,b) ∈ V) :
      (i,b) ∈ U.filter (fun x => paint x ∈ T))
  exact ⟨(mem_filter.mp (hit false).1).2,fun b => (hit b).2⟩

/-- A threshold above every interval on the second host.
The eligible intervals are on the first host. -/
def shortIntervals (M : ℝ) := univ.filter fun i => span D.t i ≤ M

theorem eligible {M : ℝ} (size : ∀ j, span D.s j ≤ M)
    (i j) (p : D.paired (.inl i) = .inr j) : i ∈ D.shortIntervals M := by
  have e := D.paired_span (.inl i)
  rw [p,D.span₁,D.span₂] at e
  exact mem_filter.mpr ⟨mem_univ _,e ▸ size j⟩

/-- The longer intervals occur in pairs entirely within one host. -/
theorem long_even {M : ℝ} (size : ∀ j, span D.s j ≤ M) :
    2 ∣ (D.shortIntervals M)ᶜ.card := by
  let T := (D.shortIntervals M)ᶜ
  have m (i : ↥T) : ∃ j : ↥T, D.paired (.inl i.val) = .inl j.val := by
    cases p : D.paired (.inl i.val) with
    | inr j => exact ((mem_compl.mp i.property) (D.eligible size _ _ p)).elim
    | inl j =>
      have e := D.paired_span (.inl i.val)
      rw [p,D.span₁,D.span₁] at e
      have u : j ∈ T := mem_compl.mpr (by
        intro m
        apply mem_compl.mp i.property
        exact mem_filter.mpr ⟨mem_univ _,e ▸ (mem_filter.mp m).2⟩)
      exact ⟨⟨j,u⟩,rfl⟩
  choose f h using m
  have inv : Function.Involutive f := fun i =>
    Subtype.ext (Sum.inl.inj ((h (f i)).symm.trans (D.paired_symm (h i))))
  obtain ⟨E,fin,g,_⟩ := enumerate f inv (fun i eq => D.paired_ne _
    ((h i).trans (congrArg (fun j : ↥T => (Sum.inl j.val : D.Intervals)) eq)))
  letI := Fintype.ofFinite E
  refine ⟨Fintype.card E,?_⟩
  have k := Fintype.card_congr g
  change Fintype.card (E × Bool) = Fintype.card ↥T at k
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_bool,mul_comm] at k
  exact k.symm

/-- When every side has been cut once and the opposite intervals
are shorter than half a side, at most the largest even number below
or equal to the number of sides can cross. -/
theorem short_bound {M L : ℝ} (size : ∀ j, span D.s j ≤ M) (large : 2 * M < L)
    (a : Equilateral H L) (sat : (splitSides D.t D.ht).card = (Tiling.marks D.t).card)
    (all : ∀ s, s ∈ splitSides D.t D.ht) :
    (D.shortIntervals M).card ≤ 2 * (Fintype.card (Side D.t) / 2) := by
  let A := D.shortIntervals M
  have long (s) : ∃ b, nearEnd D.t D.ht s b ∈ Aᶜ := by
    by_contra! no
    simp only [mem_compl,not_not,A,shortIntervals,mem_filter] at no
    linarith only [(no false).2,(no (!false)).2,D.left.span_pair _ _ sat a (all s) false,large]
  choose b hb using long
  have m := card_le_card_of_injOn (s := (univ : Finset (Side D.t))) (t := Aᶜ)
    (fun x => nearEnd D.t D.ht x (b x)) (fun x _ => hb x)
    (fun _ _ _ _ e => D.left.near_unique _ _ e)
  have e := Fintype.card_le_of_surjective (fun p : Side D.t × Bool => nearEnd D.t D.ht p.1 p.2)
    (fun i => by obtain ⟨s,j,h⟩ := D.left.every_interval _ _ sat i; exact ⟨(s,j),h⟩)
  rw [card_univ] at m
  rw [Fintype.card_prod,Fintype.card_bool] at e
  have h := card_add_card_compl A
  have even : 2 ∣ Aᶜ.card := D.long_even size
  change A.card ≤ _
  omega

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/Triad.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.CircleGap

/-! # Sharp width of an equilateral triangle in a square -/
namespace PolygonDissection.Research.RowGraph.SquareHex
open ProblemStatement RegularHull TargetAcuteCone TargetCornerGeometry
open LeafRigidCorners LeafTrueEdges Hex
open scoped Classical Real BigOperators
noncomputable section
variable {a : ℝ} {x y z w : Plane}

def Fits (a : ℝ) (v : Plane) := v.1^2 ≤ a^2 ∧ v.2^2 ≤ a^2

theorem fits (hx : x ∈ square a) (hy : y ∈ square a) : Fits a (diff x y) := by
  obtain ⟨r,s,t,u⟩ := hx
  obtain ⟨v,w,m,n⟩ := hy
  constructor <;> apply sq_le_sq' <;> simp only [diff] <;> linarith

theorem area_limit (eq : 2*a^2 = 3*Real.sqrt 3) : 4*a^2 < (2 + Real.sqrt 3)*3 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

/-- The three horizontal projections recover the squared length `t`. -/
theorem moment (u v : Plane) {t : ℝ} (ht : 0 < t)
    (p : dot u u = t) (q : dot v v = t) (r : dot (diff u v) (diff u v) = t) :
    u.1^2 + v.1^2 + (u.1-v.1)^2 = 3*t/2 := by
  have d : dot u v = t/2 := by
    dsimp [dot,diff] at *
    linarith
  have det : dot v v * u.1^2 + dot u u * v.1^2 - 2 * dot u v * u.1 * v.1 =
      dot u u * dot v v - (dot u v)^2 := by unfold dot;ring
  rw [p,q,d] at det
  apply (mul_right_inj' ht.ne').mp
  linarith only [det]

/-- The products of the three horizontal and vertical slacks
sum to zero at the critical width. No orientation choices enter. -/
theorem projection_identity (x y t : ℝ) (h : x^2 + y^2 + (x-y)^2 = 3*t/2) :
    let b := (2 + Real.sqrt 3)*t/4
    (b-x^2)*(b-y^2)*(b-(x-y)^2) +
    (x^2+b-t)*(y^2+b-t)*((x-y)^2+b-t) = 0 := by
  intro b
  have root : b^2 - t*b + t^2/16 = 0 := by
    unfold b
    linear_combination (t^2/16) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  refine Eq.trans (b := (2*b-t)*(b^2 - t*b + t^2/16)) ?_ (by rw [root,mul_zero])
  rw [show t = 2*(x^2 + y^2 + (x-y)^2)/3 by linarith]
  ring

/-- Sharp minimum width of a square containing an equilateral
triangle. Only bounds on its three difference vectors are used. -/
theorem triad {t : ℝ} (u v : Plane)
    (p : dot u u = t) (q : dot v v = t) (r : dot (diff u v) (diff u v) = t)
    (f : Fits a u) (g : Fits a v) (h : Fits a (diff u v)) :
    (2 + Real.sqrt 3)*t ≤ 4*a^2 := by
  by_contra! lt
  have ht : 0 < t := pos_of_mul_pos_right ((by positivity : 0 ≤ 4*a^2).trans_lt lt) (by positivity)
  let b := (2 + Real.sqrt 3)*t/4
  have gap (w : Plane) (e : dot w w = t) (m : Fits a w) :
      0 < b - w.1^2 ∧ 0 < w.1^2 + b - t := by
    dsimp only [dot] at e
    unfold b
    constructor <;> linarith [m.1,m.2]
  obtain ⟨x,X⟩ := gap _ p f
  obtain ⟨y,Y⟩ := gap _ q g
  obtain ⟨z,Z⟩ := gap _ r h
  exact (add_pos (mul_pos (mul_pos x y) z) (mul_pos (mul_pos X Y) Z)).ne'
    (projection_identity _ _ _ (moment _ _ ht p q r))

theorem equilateral_width {t : ℝ} (hx : x ∈ square a) (hy : y ∈ square a)
    (hz : z ∈ square a) (p : sqDist x z = t) (q : sqDist y z = t) (r : sqDist x y = t) :
    (2 + Real.sqrt 3)*t ≤ 4*a^2 := by
  rw [sq_dot] at p q r
  have sub : diff (diff x z) (diff y z) = diff x y := by
    ext <;> simp [diff]
  exact triad _ _ p q (by rwa [sub]) (fits hx hz) (fits hy hz) (by rw [sub];exact fits hx hy)

/-- Exact range of squared side lengths for an equilateral triangle
in a closed square. The value zero permits coincident vertices.
At the upper endpoint one vertex is a corner and the other two
can be placed on the two sides opposite that corner. -/
theorem equilateral_iff (a t : ℝ) :
    (∃ x ∈ square a, ∃ y ∈ square a, ∃ z ∈ square a,
      sqDist x z = t ∧ sqDist y z = t ∧ sqDist x y = t) ↔
      0 ≤ a ∧ 0 ≤ t ∧ (2 + Real.sqrt 3)*t ≤ 4*a^2 := by
  constructor
  · rintro ⟨x,hx,y,hy,z,hz,p,q,r⟩
    exact ⟨hx.1.trans hx.2.1,by rw [← p]; unfold sqDist; positivity,equilateral_width hx hy hz p q r⟩
  rintro ⟨ha,ht,b⟩
  let s := Real.sqrt 3
  let w := Real.sqrt ((2+s)*t/4)
  let d := (2-s)*w
  have h : s^2 = 3 := Real.sq_sqrt (by norm_num)
  have w2 : w^2 = (2+s)*t/4 := Real.sq_sqrt (by unfold s; positivity)
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have wa : w ≤ a := by
    change (2+s)*t ≤ _ at b
    nlinarith
  have one : 0 ≤ s := Real.sqrt_nonneg _
  have hd : 0 ≤ d := mul_nonneg (by nlinarith : 0 ≤ 2-s) hw
  have da : d ≤ a := (mul_le_of_le_one_left hw (by nlinarith : 2-s ≤ 1)).trans wa
  have e : w^2+d^2 = t := by
    unfold d
    rw [mul_pow,w2]
    linear_combination ((s-2)*t/4) * h
  refine ⟨(w,d),⟨hw,wa,hd,da⟩,(d,w),⟨hd,da,hw,wa⟩,(0,0),⟨le_rfl,ha,le_rfl,ha⟩,?_,?_,?_⟩
  · simpa [sqDist] using e
  · simpa [sqDist,add_comm] using e
  dsimp [sqDist]
  unfold d at e ⊢
  linear_combination e + w^2*h

theorem fit_third (u v d : Plane) (p : dot u u = 3) (q : dot v v = 3)
    (r : dot (diff u v) (diff u v) = 3) (h : dot d d = 4)
    (t : 2*(u.1 + v.1) = 3*d.1) (f : Fits a d) : Fits a (diff u v) := by
  have m := moment u v (by norm_num) p q r
  have e := congrArg (fun x : ℝ => x^2) t
  have u₁ : (diff u v).1^2 = 3/4*d.2^2 := by
    dsimp only [diff,dot] at *
    linarith
  have u₂ : (diff u v).2^2 = 3/4*d.1^2 := by
    dsimp only [diff,dot] at *
    linarith
  exact ⟨by nlinarith [f.2],by nlinarith [f.1]⟩

/-- Four consecutive vertices of a unit hexagon. Their two short
diagonals have difference perpendicular to the diameter and shorter
than the diameter. They therefore give the same test as three rays. -/
theorem four_gap (lim : 4*a^2 < (2 + Real.sqrt 3)*3) (hx : x ∈ square a) (hy : y ∈ square a)
    (hz : z ∈ square a) (hw : w ∈ square a)
    (xy : sqDist y x = 1) (yz : sqDist z y = 1) (zw : sqDist w z = 1)
    (xz : sqDist z x = 3) (yw : sqDist w y = 3) (xw : sqDist w x = 4) : False := by
  have t : 2 * ((diff z x).1 + (diff w y).1) = 3 * (diff w x).1 := by
    have a : (x.1 - 2*y.1 + 2*z.1 - w.1)^2 + (x.2 - 2*y.2 + 2*z.2 - w.2)^2 = 0 := by
      unfold sqDist at *
      linear_combination 2*xy + 4*yz + 2*zw - 2*xz - 2*yw + xw
    dsimp [diff]
    linarith [sq_eq_zero_iff.mp (show (x.1 - 2*y.1 + 2*z.1 - w.1)^2 = 0 by
      linarith only [a,sq_nonneg (x.2 - 2*y.2 + 2*z.2 - w.2),sq_nonneg (x.1 - 2*y.1 + 2*z.1 - w.1)])]
  have r : dot (diff (diff z x) (diff w y)) (diff (diff z x) (diff w y)) = 3 := by
    dsimp only [diff,dot,sqDist] at *
    linear_combination xy - yz + zw + xz + yw - xw
  rw [sq_dot] at xz yw xw
  exact (not_le_of_gt lim) (triad _ _ xz yw r (fits hz hx) (fits hw hy)
    (fit_third _ _ _ xz yw r xw t (fits hw hx)))

end
end PolygonDissection.Research.RowGraph.SquareHex
end

section
-- Source: PolygonDissection/Research/RowGraph/TriangleCone.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.CircleGap

/-! # The three physical apexes and their images

The apex and the angle constraint come from the same rigid motion.
In particular a chord attaining the limiting angle yields true edges
in both placements.
-/
namespace PolygonDissection.Research.RowGraph.Hex
open ProblemStatement RegularHull TargetAcuteCone TargetCornerGeometry
open LeafRigidCorners LeafTrueEdges
open scoped Classical Real BigOperators
noncomputable section
variable {a : ℝ} {x y z : Plane}
local notation "T" => TargetCornerOwnership.corner

variable {K : Type*} [Fintype K] {P Q : K → Set Plane} {f : K → RigidMotion}
    (D : Diagram (triangle a) hexagon P Q f) (pos : 0 < a) (eq : a^2 = 6)
    (three : Fintype.card K = 3)

open EndpointGeometry CommonEdgeOwners

theorem at_corner {H : Set Plane} (B : Tiling H P)
    (w : LeafRawPlacement.Raw (withExterior H P)) {i : K}
    (c : trueCorner H z) (m : z ∈ P i) : trueCorner (P i) z := by
  have p := (B.mem_corners w).mpr c
  obtain ⟨d,hd⟩ := B.owner_sector w c.1 (Finset.mem_filter.mp p).1 i m
  have h := B.sharp w p d.val d.property
  rw [EndpointGeometry.IsCorner,hd,d.property] at h
  exact h

include D in
theorem image_in {i : K} (h : x ∈ P i) : (f i).toEquiv x ∈ Q i := by
  rw [← D.move]
  exact Set.mem_image_of_mem _ h

include D eq in
theorem small : BelowAltitude P a := by
  intro i x hx y hy
  have h := disk_diameter
    (D.right.piece_subset i (image_in D hx)) (D.right.piece_subset i (image_in D hy))
  rw [(f i).preserves,norm_one] at h
  linarith

include D pos eq three in
theorem assigned (i : K) : ∃ t : Fin 3, T a t ∈ P i := by
  obtain ⟨p,c,h⟩ := D.left.assigned D.t (triangle_regular pos).2.2 three (small D eq) i
  obtain ⟨t,rfl⟩ := (triangle_corners pos _).mp c
  exact ⟨t,h⟩

include D pos
variable {i : K} {t : Fin 3} (ap : T a t ∈ P i) (im : (f i).toEquiv (T a t) = z)
include ap im

omit ap in
theorem acute (hx : x ∈ Q i) (hy : y ∈ Q i) (nx : x ≠ z) (ny : y ≠ z) :
    0 < dot (diff x z) (diff y z) := by
  rw [← D.move] at hx hy
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨q,hq,rfl⟩ := hy
  subst z
  rw [rigid_dot]
  exact triangle_corner_acute _ pos t p q (D.left.piece_subset i hp) (D.left.piece_subset i hq)
    (fun e => nx (congrArg _ e)) (fun e => ny (congrArg _ e))

theorem chord (hx : x ∈ Q i) (hy : y ∈ Q i)
    (u : dot x x = 1) (v : dot y y = 1) (len : sqDist x y = 3) :
    (∃ l, V l = z) ∧ slack z x y = 0 := by
  have mem := D.right.piece_subset i (im ▸ image_in D ap : z ∈ Q i)
  have b : 0 ≤ slack z x y := by
    rw [← D.move] at hx hy
    obtain ⟨p,hp,rfl⟩ := hx
    obtain ⟨q,hq,rfl⟩ := hy
    rw [← im,rigid_slack]
    exact contains_bound _ t (D.left.piece_subset i hp) (D.left.piece_subset i hq)
  have h : 0 ≤ dot (diff x z) (diff y z) := by
    by_cases nx : x = z
    · simp [nx,diff,dot]
    by_cases ny : y = z
    · simp [ny,diff,dot]
    exact (acute D pos im hx hy nx ny).le
  obtain ⟨e,g⟩ := long_chord u v len (disk mem) b h
  exact ⟨on_circle mem e,g⟩

theorem diameter (hx : x ∈ Q i) (hy : y ∈ Q i)
    (u : dot x x = 1) (v : dot y y = 1) (len : sqDist x y = 4) :
    x = z ∨ y = z := by
  by_contra! ne
  have mem := D.right.piece_subset i (im ▸ image_in D ap : z ∈ Q i)
  exact (not_lt.mpr (opposite_ends u v len (disk mem))) (acute D pos im hx hy ne.1 ne.2)

include eq three
theorem wall (hx : x ∈ Q i) (hy : y ∈ Q i)
    (c : trueCorner hexagon x) (nx : z ≠ x) (ny : y ≠ z) (e : slack z x y = 0) :
    trueEdge (Q i) z x := by
  have b := at_corner D.right D.s c hx
  rw [← D.move] at hx hy b ⊢
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨q,hq,rfl⟩ := hy
  subst z
  rw [rigid_slack] at e
  obtain ⟨j,ne,m⟩ := on_wall pos t (D.left.piece_subset i hp)
    (D.left.piece_subset i hq) (fun d => ny (congrArg _ d)) e
  exact (trueEdge_image_iff _ _ _ _).mpr
    (D.left.arm_true D.t (triangle_regular pos).2.2 three (small D eq) D.count₁
      (between_corners pos ne.symm) ap m hp ((trueCorner_image_iff _ _ _).mp b)
      (fun d => nx (congrArg _ d)))

end
end PolygonDissection.Research.RowGraph.Hex
end

section
-- Source: PolygonDissection/Research/RowGraph/ApexEdges.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.TriangleCone
-- import hoisted: import PolygonDissection.Research.RowGraph.ClosedCorners

/-! # Both edges at the apex are accounted for

The two boundary arms are distinct. Thus an edge with its
starting point at a triangular apex must be one of them.
-/
namespace PolygonDissection.Research.RowGraph.Hex
open ProblemStatement RegularHull TargetAcuteCone TargetCornerGeometry
open LeafRigidCorners LeafTrueEdges
open scoped Classical Real BigOperators
noncomputable section
variable {a : ℝ} {x y z : Plane}
local notation "T" => TargetCornerOwnership.corner

variable {K : Type*} [Fintype K] {P Q : K → Set Plane} {f : K → RigidMotion}
    (D : Diagram (triangle a) hexagon P Q f) (pos : 0 < a) (eq : a^2 = 6)
    (three : Fintype.card K = 3)

variable {k : K} {i j : Fin 6} {t : Fin 3}

open LeafRealAngleFiber CommonEdgeOwners LeafRawPlacement

theorem scaled_diff (p q : Plane) (r s : ℝ) (h : r+s = 1) :
    diff (r • p + s • q) p = s • diff q p := by
  rw [show r = 1-s by linarith]
  ext <;> simp [diff] <;> ring

theorem different_arms (m : x ∈ segment ℝ (T a t) (T a (t+1)))
    (n : y ∈ segment ℝ (T a t) (T a (t+2))) (h : T a t ≠ x) : x ≠ y := by
  have zero : slack (T a t) x y = 0 := by
    obtain ⟨r,s,_,_,e,rfl⟩ := m
    obtain ⟨u,v,_,_,f,rfl⟩ := n
    rw [exact_slack a t (r := s) (s := 0) (t := 0) (u := v)]
    · ring
    · rw [scaled_diff _ _ _ _ e]; ext <;> simp [combo]
    rw [scaled_diff _ _ _ _ f]; ext <;> simp [combo]
  rintro rfl
  have q : 0 < sqDist x (T a t) := lt_of_le_of_ne (by unfold sqDist; positivity)
    (fun e => h (ProblemNormalization.eq_of_sqDist_eq_zero e.symm).symm)
  rw [slack,← sq_dot] at zero
  nlinarith [sq_pos_of_pos q]

theorem two_only {H : Set Plane} (w : Raw (withExterior H P)) {o : Plane}
    (u : trueEdge (P k) o x) (v : trueEdge (P k) o y) (n : x ≠ y)
    (g : trueEdge (P k) o z) : z = x ∨ z = y := by
  let d := raw w.data w.cornerEquivalence
    (⟨(k,o),u.2.1⟩ : RealCorner (Q := withExterior H P))
  have e := raw_coordinates _ _ w.corner_coordinates
    (⟨(k,o),u.2.1⟩ : RealCorner (Q := withExterior H P))
  have m {p} (r : trueEdge (P k) o p) :
      p = w.edges.q d ∨ p = w.edges.p ((LeafTruePermutation.truePerm w.data).symm d) :=
    Tiling.adjacent_edge w (i := k) (d := d) e.1
      (by rw [show w.edges.p d = o from e.2]; exact r)
  have f {b c x y z : Plane} (n : x ≠ y) (r : x = b ∨ x = c)
      (s : y = b ∨ y = c) (v : z = b ∨ z = c) : z = x ∨ z = y := by
    rcases r with rfl|rfl <;> rcases s with rfl|rfl <;>
      first | exact (n rfl).elim | exact v | exact v.symm
  exact f n (m u) (m v) (m g)

include D pos eq three

theorem has_arm (ap : T a t ∈ P k) {u} (n : t ≠ u) :
    ∃ p, p ∈ segment ℝ (T a t) (T a u) ∧ trueEdge (P k) (T a t) p := by
  obtain ⟨j,_,p,_,m,e,_⟩ := D.left.arms D.t (triangle_regular pos).2.2 three
    (small D eq) D.count₁ (between_corners pos n)
  have hx := (D.left.pieces j).1.isClosed.frontier_subset e.2.1.1
  have c := (triangle_corners pos _).mpr ⟨t,rfl⟩
  obtain rfl := D.left.unsplit D.t (triangle_regular pos).2.2 three (small D eq) c ap hx
  exact ⟨p,m,e⟩

theorem on_arm (e : trueEdge (P k) (T a t) z) :
    ∃ u : Fin 3, t ≠ u ∧ z ∈ segment ℝ (T a t) (T a u) := by
  have ap := (D.left.pieces k).1.isClosed.frontier_subset e.2.1.1
  have m : t ≠ t+1 := by fin_cases t <;> decide
  have n : t ≠ t+2 := by fin_cases t <;> decide
  obtain ⟨p,x,g⟩ := has_arm D pos eq three ap m
  obtain ⟨q,y,h⟩ := has_arm D pos eq three ap n
  rcases two_only D.t g h (different_arms x y g.1) e with rfl|rfl
  · exact ⟨_,m,x⟩
  exact ⟨_,n,y⟩

end
end PolygonDissection.Research.RowGraph.Hex
end

section
-- Source: PolygonDissection/Research/RowGraph/HalfArcs.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.RowGraph.JointCount
-- import hoisted: import PolygonDissection.Research.RowGraph.Triad
-- import hoisted: import PolygonDissection.Research.RowGraph.CornerCuts

/-! # A piece cannot contain the vertices of half of either rim -/
namespace PolygonDissection.Research.RowGraph.SquareHex
open ProblemStatement RegularHull TargetAcuteCone TargetCornerGeometry
open LeafRigidCorners LeafTrueEdges Hex
open scoped Classical Real BigOperators
noncomputable section
variable {a : ℝ} {x y z w : Plane}

variable {K : Type*} [Fintype K] {P Q : K → Set Plane} {f : K → RigidMotion}
    (D : Diagram (square a) hexagon P Q f) (pos : 0 < a) (eq : 2*a^2 = 3*Real.sqrt 3)
    (three : Fintype.card K = 3)
variable {k : K} {i j : Fin 6}

open Tiling EndpointGeometry Finset

def U (a : ℝ) := vertex (-(radius 4 a)) (radius 4 a) 4

theorem corners (a : ℝ) :
    U a 0 = (0,0) ∧ U a 1 = (a,0) ∧ U a 2 = (a,a) ∧ U a 3 = (0,a) := by
  unfold U
  simp only [on_standard (by decide : 3 ≤ 4)]
  rw [show (3:Fin 4).val = 3 by rfl]
  norm_num [pt,Finset.sum_range_succ,Complex.I_sq]

theorem opposite_square (a : ℝ) (i : Fin 4) : sqDist (U a (i+2)) (U a i) = 2*a^2 := by
  obtain ⟨r,s,t,u⟩ := corners a
  rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with rfl|rfl|rfl|rfl <;>
    simp only [sqDist,show (0:Fin 4)+2 = 2 by decide,show (1:Fin 4)+2 = 3 by decide,
      show (2:Fin 4)+2 = 0 by decide,show (3:Fin 4)+2 = 1 by decide,r,s,t,u] <;> ring

include D pos in
theorem square_index : Nonempty (RimIndex D.t (U a)) := by
  have nz : radius 4 a ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr pos.ne') (forward_step (by decide))
  exact D.left.polygon_index _ nz (by decide) (by decide) (standard_four pos.le).symm

include D in
theorem hexagon_index : Nonempty (RimIndex D.s V) :=
  D.right.polygon_index D.s one_ne_zero (by decide) next_six rfl

include D eq
theorem no_diagonal {u : Fin 4} (h : U a u ∈ P k) (g : U a (u+2) ∈ P k) : False := by
  have p (x) (e : x ∈ P k) : (f k).toEquiv x ∈ hexagon :=
    D.right.piece_subset _ (by rw [← D.move]; exact Set.mem_image_of_mem _ e)
  have b := disk_diameter (p _ g) (p _ h)
  rw [(f k).preserves,opposite_square,norm_one] at b
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg (3:ℝ)]

theorem four (x : V i ∈ Q k) (y : V (i+1) ∈ Q k) (z : V (i+2) ∈ Q k)
    (w : V (i+3) ∈ Q k) : False := by
  rw [← D.move] at x y z w
  obtain ⟨p,hp,xp⟩ := x
  obtain ⟨q,hq,xq⟩ := y
  obtain ⟨r,hr,xr⟩ := z
  obtain ⟨s,hs,xs⟩ := w
  have sub := D.left.piece_subset k
  refine four_gap (area_limit eq) (sub hp) (sub hq) (sub hr) (sub hs) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals rw [← (f k).preserves]; simp only [xp,xq,xr,xs]
  · exact short i
  · simpa only [add_assoc,show (1:Fin 6)+1 = 2 by decide] using short (i+1)
  · simpa only [add_assoc,show (2:Fin 6)+1 = 3 by decide] using short (i+2)
  · exact long i
  · simpa only [add_assoc,show (1:Fin 6)+2 = 3 by decide] using long (i+1)
  exact diam i

theorem square_meets (E : RimIndex D.t (U a)) (i : Fin 4) :
    i ∈ openCuts D.t D.ht E ∨ i+1 ∈ openCuts D.t D.ht E ∨
      i+1 ∈ vertexCuts (U a) (square a) P := by
  by_contra! h
  obtain ⟨k,_,p,q⟩ := D.left.uncut _ _ E h.1
  have r := D.left.extend_arc _ _ E h.2.1 h.2.2 q
  rw [add_assoc,show (1:Fin 4)+1 = 2 by decide] at r
  exact no_diagonal D eq p r

theorem hex_meets (E : RimIndex D.s V) (i : Fin 6) :
    i ∈ openCuts D.s D.hs E ∨ i+1 ∈ openCuts D.s D.hs E ∨ i+1 ∈ vertexCuts V hexagon Q ∨
      i+2 ∈ openCuts D.s D.hs E ∨ i+2 ∈ vertexCuts V hexagon Q := by
  by_contra! h
  obtain ⟨k,_,p,q⟩ := D.right.uncut _ _ E h.1
  have r := D.right.extend_arc _ _ E h.2.1 h.2.2.1 q
  rw [add_assoc,show (1:Fin 6)+1 = 2 by decide] at r
  have s := D.right.extend_arc _ _ E h.2.2.2.1 h.2.2.2.2 r
  rw [add_assoc,show (2:Fin 6)+1 = 3 by decide] at s
  exact four D eq p q r s

open Fin.NatCast in
theorem two_square (E : RimIndex D.t (U a)) (two : (D.joints false).card = 2) :
    (openCuts D.t D.ht E).card = 2 ∧ ∀ i, i ∉ vertexCuts (U a) (square a) P := by
  refine D.left.only_open _ _ E ((D.contact_count false).trans two) 1 rfl (arc_count _ _ _ ?_)
  intro i
  simp only [sum_range_succ,sum_range_zero,Nat.cast_zero,add_zero,zero_add]
  rcases square_meets D eq E i with h|h|h <;> have g := cut_pos h <;> omega

open Fin.NatCast in
theorem two_hex (E : RimIndex D.s V) (two : (D.joints true).card = 2) :
    (openCuts D.s D.hs E).card = 2 ∧ ∀ i, i ∉ vertexCuts V hexagon Q := by
  refine D.right.only_open _ _ E ((D.contact_count true).trans two) 2 rfl (arc_count _ _ _ ?_)
  intro i
  simp only [sum_range_succ,sum_range_zero,Nat.cast_zero,Nat.cast_one,add_zero,zero_add,
    add_assoc,show (1:Fin 6)+1 = 2 by decide]
  rcases hex_meets D eq E i with h|h|h|h|h <;> have g := cut_pos h <;> omega

theorem no_two_sides {b c : Fin 4} (ne : b ≠ c)
    (u : U a b ∈ P k) (v : U a (b+1) ∈ P k) (p : U a c ∈ P k) (q : U a (c+1) ∈ P k) :
    False := by
  rcases (show ∀ b c : Fin 4, b ≠ c → c+1 = b+2 ∨ c = b+2 ∨ c = b+1+2 by decide)
      b c ne with h|h|h
  · rw [h] at q
    exact no_diagonal D eq u q
  · rw [h] at p
    exact no_diagonal D eq u p
  rw [h] at p
  exact no_diagonal D eq v p

def Base (a : ℝ) (R : Set Plane) := ∃ b, U a b ∈ R ∧ U a (b+1) ∈ R

theorem square_starts (E : RimIndex D.t (U a)) :
    4 ≤ (openCuts D.t D.ht E).card + (univ.filter (fun i => Base a (P i))).card := by
  let S := openCuts D.t D.ht E
  let F := univ.filter (fun i => Base a (P i))
  have g (i : ↥Sᶜ) : ∃ k, U a i.val ∈ P k ∧ U a (i.val+1) ∈ P k := by
    obtain ⟨k,_,u,v⟩ := D.left.uncut _ _ E (mem_compl.mp i.property)
    exact ⟨k,u,v⟩
  choose r h using g
  have inj : Function.Injective r := by
    intro i j e
    by_contra ne
    have p := h i
    rw [e] at p
    exact no_two_sides D eq (mt Subtype.ext ne) p.1 p.2 (h j).1 (h j).2
  let v : ↥Sᶜ ↪ ↥F := ⟨fun i => ⟨r i,mem_filter.mpr ⟨mem_univ _,i.val,h i⟩⟩,
    fun _ _ e => inj (congrArg Subtype.val e)⟩
  have n := Fintype.card_le_of_embedding v
  rw [Fintype.card_coe,Fintype.card_coe,card_compl,Fintype.card_fin] at n
  exact Nat.sub_le_iff_le_add'.mp n

include pos three in
theorem square_mark : 0 < (splitSides D.t D.ht).card := by
  obtain ⟨E⟩ := square_index D pos
  have n := square_starts D eq E
  rw [open_count] at n
  have b := card_filter_le (s := (univ : Finset K)) (fun i => Base a (P i))
  rw [card_univ,three] at b
  omega

end
end PolygonDissection.Research.RowGraph.SquareHex
end

section
-- Source: PolygonDissection/Research/RowGraph/NoHalf.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.ClosedCorners
-- import hoisted: import PolygonDissection.Research.RowGraph.DiameterCut
-- import hoisted: import PolygonDissection.Research.RowGraph.InscribedPiece
-- import hoisted: import PolygonDissection.Research.RowGraph.TriangleCone

/-! # No diameter can be a piece edge

A half-rim on one piece forces an extreme aperture at one
end of the diameter. Its four boundary edges then close up.
-/
namespace PolygonDissection.Research.RowGraph.Hex
open ProblemStatement RegularHull TargetAcuteCone TargetCornerGeometry
open LeafRigidCorners LeafTrueEdges
open scoped Classical Real BigOperators
noncomputable section
variable {a : ℝ} {x y z : Plane}
local notation "T" => TargetCornerOwnership.corner

variable {K : Type*} [Fintype K] {P Q : K → Set Plane} {f : K → RigidMotion}
    (D : Diagram (triangle a) hexagon P Q f) (pos : 0 < a) (eq : a^2 = 6)
    (three : Fintype.card K = 3)

variable {k : K} {i j : Fin 6} {t : Fin 3}

theorem ends {H : Set Plane} (s : SimplePolygon H) (e : trueEdge H x y) : x ∈ H ∧ y ∈ H :=
  ⟨s.1.isClosed.frontier_subset e.2.1.1,s.1.isClosed.frontier_subset e.2.2.1.1⟩

include D pos eq three

theorem extremal (ap : T a t ∈ P k) (im : (f k).toEquiv (T a t) = V i)
    (x y : Fin 6) (n : i ≠ x) (m : i ≠ y)
    (hx : V x ∈ Q k) (hy : V y ∈ Q k) (l : sqDist (V x) (V y) = 3) :
    trueEdge (Q k) (V i) (V x) := by
  have e := (chord D pos ap im hx hy (unit x) (unit y) l).2
  exact wall D pos eq three ap im hx hy (at_vertex _) (v_inj.ne n) (v_inj.ne m.symm) e

omit eq in
theorem no_four {a b c d : Fin 6}
    (ab : trueEdge (Q k) (V a) (V b)) (bc : trueEdge (Q k) (V b) (V c))
    (cd : trueEdge (Q k) (V c) (V d)) (da : trueEdge (Q k) (V d) (V a))
    (ac : a ≠ c) (bd : b ≠ d) : False := by
  obtain ⟨p,h,n⟩ := D.new_corner_six (triangle_regular pos).2.2
    hexagon_regular.2.2 (by decide) three k
  apply n
  rcases Tiling.quadrilateral D.s ab bc cd da (v_inj.ne ac) (v_inj.ne bd) h with
    rfl|rfl|rfl|rfl <;> exact at_vertex _

/-- A diameter and a long chord from each end force a true edge.
The endpoints need only belong to the piece. -/
theorem forced_diameter {u v : Fin 6}
    (left : V i ∈ Q k) (right : V j ∈ Q k) (x : V u ∈ Q k) (y : V v ∈ Q k)
    (span : sqDist (V j) (V i) = 4)
    (l : sqDist (V u) (V i) = 3) (r : sqDist (V j) (V v) = 3) :
    trueEdge (Q k) (V i) (V j) := by
  obtain ⟨t,ap⟩ := assigned D pos eq three k
  have n : j ≠ i := by rintro rfl; simp [sqDist] at span
  rcases diameter D pos ap rfl right left (unit _) (unit _) span with e|e
  · have m : j ≠ u := by rintro rfl; linarith
    exact RegularHull.reverse (extremal D pos eq three ap e.symm _ _ n m
      left x ((dist_comm ..).trans l))
  have m : i ≠ v := by rintro rfl; linarith
  exact extremal D pos eq three ap e.symm _ _ n.symm m right y r

theorem no_three
    (ab : trueEdge (Q k) (V i) (V (i+1))) (bc : trueEdge (Q k) (V (i+1)) (V (i+2)))
    (cd : trueEdge (Q k) (V (i+2)) (V (i+3))) : False := by
  obtain ⟨a,b⟩ := ends (D.right.pieces k) ab
  obtain ⟨c,d⟩ := ends (D.right.pieces k) cd
  have r := long (i+1)
  rw [add_assoc,show (1:Fin 6)+2 = 3 by decide] at r
  have e := forced_diameter D pos eq three a d c b (diam i) (long i) r
  exact no_four D pos three ab bc cd (RegularHull.reverse e)
    (by rw [Ne,left_eq_add]; decide) (by rw [Ne,add_right_inj]; decide)

theorem no_diameter (cut : trueEdge (Q k) (V i) (V (i+3))) : False := by
  obtain ⟨_,_,a,b,c⟩ := three_sides D.right three cut
  exact no_three D pos eq three a b c

end
end PolygonDissection.Research.RowGraph.Hex
end

section
-- Source: PolygonDissection/Research/RowGraph/RightPorts.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.SideSites
-- import hoisted: import PolygonDissection.Research.RowGraph.RimBlocks

/-! # Counting host sides in the actual row components -/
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

local notation "R" => Side D.s
local notation "J" => nearEnd D.s D.hs

def rightPort (s : R) (b : Bool) : D.Intervals × Bool := (.inr (J s b),b)
def rightBlock (s : R) := (N).block (D.rightPort s true).1

theorem port_fixed (s : R) (b : Bool) : (N).join (D.rightPort s b) = D.rightPort s b := by
  apply (D.fix₂ _ _ _).mpr
  cases b
  · exact (join_fixed_other _ _ _).mpr (missing_gap _ _ s)
  exact (join_fixed _ _ _).mpr (missing_gap _ _ s)

theorem port_kind (s : R) (b : Bool) : (N).kind (D.rightPort s b).1 = true := by
  rw [D.wire_kind];rfl

theorem port_block (s : R) (b : Bool) :
    (N).block (D.rightPort s b).1 = D.rightBlock p s := by
  cases b
  · have e : (N).next (D.rightPort s true).1 = (D.rightPort s false).1 := by
      rw [D.wire_track];rfl
    rw [← e,Wiring.block_next];rfl
  rfl

theorem port_rep {d} (fixed : (N).join d = d) (right : (N).kind d.1 = true) :
    ∃ s, D.rightPort s d.2 = d := by
  obtain ⟨i,b⟩ := d
  have c := D.fixed_at_corner p i b fixed
  have r : D.site (i,b) ∈ D.rightSet := c.resolve_left fun l =>
    Bool.noConfusion (right.symm.trans ((D.wire_kind p (i,b)).trans (D.bipartite.left _ l)))
  obtain ⟨s,t⟩ := D.end₂_all r b
  have u := (D.two_ends p _ c b).unique ⟨D.port_fixed p s b,t⟩ ⟨fixed,rfl⟩
  exact ⟨s,Prod.ext u rfl⟩

theorem block_meets (s : R) : ((N).part (D.rightBlock p s)).Meets true :=
  ((N).meets_iff _ _).mpr ⟨_,rfl,D.port_fixed p s true,D.port_kind p s true⟩

theorem right_block_count (B : (N).Block) :
    ((N).part B).sides true = (univ.filter (fun s : R => D.rightBlock p s = B)).card := by
  let U := (N).part B
  let A := univ.filter (fun s : R => D.rightBlock p s = B)
  let T := univ.filter (fun d => U.join d = d ∧ U.kind d.1 = true)
  have size : U.tally (fun v => v.visits true) = T.card := by
    simp only [Wiring.tally,Wiring.record,sum_fibre,T,card_eq_sum_ones,sum_filter]
    exact sum_congr rfl fun d _ => by split_ifs <;> rfl
  let f' (x : R × Bool) (h : x ∈ A ×ˢ univ) : (N).Within B × Bool :=
    (⟨(D.rightPort x.1 x.2).1,(D.port_block p _ _).trans (mem_filter.mp (mem_product.mp h).1).2⟩,x.2)
  have same (x hx) : (N).includePort B (f' x hx) = D.rightPort x.1 x.2 := rfl
  have count : (A ×ˢ (univ : Finset Bool)).card = T.card := by
    apply card_bij f'
    · intro x hx
      refine mem_filter.mpr ⟨mem_univ _,?_,D.port_kind p _ _⟩
      apply (N).include_inj B
      rw [(N).include_link,same x hx,D.port_fixed]
    · intro x hx y hy e
      have z := congrArg ((N).includePort B) e
      rw [same x hx,same y hy] at z
      exact Prod.ext (D.right.near_unique _ _ (Sum.inr.inj (congrArg Prod.fst z)))
        (show x.2 = y.2 from congrArg (fun d : D.Intervals × Bool => d.2) z)
    intro d m
    obtain ⟨j,k⟩ := (mem_filter.mp m).2
    have a : (N).join ((N).includePort B d) = (N).includePort B d := by
      rw [← (N).include_link,j]
    obtain ⟨s,e⟩ := D.port_rep p a k
    have here : D.rightBlock p s = B := by
      rw [← D.port_block p s ((N).includePort B d).2,e]
      exact d.1.property
    refine ⟨(s,d.2),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,here⟩,mem_univ _⟩,?_⟩
    exact (N).include_inj B e
  change U.tally (fun v => v.visits true) / 2 = A.card
  rw [size,← count,card_product,card_univ,Fintype.card_bool]
  omega

theorem one_right {B} (n : ((N).part B).sides true = 1) :
    ∃! s, D.rightBlock p s = B := by
  rw [D.right_block_count] at n
  obtain ⟨s,h⟩ := card_eq_one.mp n
  have e (u) : D.rightBlock p u = B ↔ u = s := by
    have k := congrArg (fun t : Finset R => u ∈ t) h
    simpa only [mem_filter,mem_univ,true_and,mem_singleton] using Iff.of_eq k
  exact ⟨s,(e _).mpr rfl,fun _ => (e _).mp⟩

theorem path_right {s} (one : ((N).part (D.rightBlock p s)).sides true = 1)
    (off : ¬ ((N).part (D.rightBlock p s)).Meets false) :
    (N).cut.cls (D.rightPort s false) = (N).cut.cls (D.rightPort s true) := by
  let x : Leaf (N).join := ⟨_,D.port_fixed p s false⟩
  let d := ((N).cut.other x).val
  have eq : (N).cut.cls d = (N).cut.cls (D.rightPort s false) := (N).cut.cls_other x
  have fixed : (N).join d = d := ((N).cut.other x).property
  have block : (N).block d.1 = D.rightBlock p s :=
    (congrArg (N).district eq).trans (D.port_block p s false)
  have kind : (N).kind d.1 = true := by
    cases k : (N).kind d.1
    · exact (off (((N).meets_iff _ _).mpr ⟨d,block,fixed,k⟩)).elim
    rfl
  obtain ⟨t,e⟩ := D.port_rep p fixed kind
  have b := (D.port_block p t d.2).symm.trans ((congrArg (fun z => (N).block z.1) e).trans block)
  obtain rfl := (D.one_right p one).unique b (show D.rightBlock p s = D.rightBlock p s from rfl)
  cases a : d.2
  · rw [a] at e
    exact ((N).cut.other_ne x (Subtype.ext e.symm)).elim
  rw [a] at e
  exact eq.symm.trans (congrArg (N).cut.cls e.symm)

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/TreeSeam.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.SideSites

/-! # Vertex trees cannot trap just the two ends of an open joint -/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open Tiling EndpointGeometry LeafVDComponent
local notation "W" => D.wiring one_pos

local notation "L" => Side D.t
local notation "R" => Side D.s
local notation "I" => nearEnd D.t D.ht
local notation "J₀" => nearEnd D.s D.hs

variable (ht : (splitSides D.t D.ht).card = (Tiling.marks D.t).card)
    (hs : (splitSides D.s D.hs).card = (Tiling.marks D.s).card)

theorem in_left {C : D.Cluster} : 0 < D.r C ↔ ∃ s, D.cluster (D.end₁ s false) = C := by
  constructor
  · intro h
    obtain ⟨x,m⟩ := card_pos.mp h
    obtain ⟨s,rfl⟩ := D.end₁_all (mem_inter.mp m).2 false
    exact ⟨s,(D.cluster_iff _ _).mpr (mem_inter.mp m).1⟩
  rintro ⟨s,h⟩
  exact card_pos.mpr ⟨_,mem_inter.mpr ⟨(D.cluster_iff _ _).mp h,D.end₁_mem s _⟩⟩

theorem in_right {C : D.Cluster} : 0 < D.sCount C ↔ ∃ s, D.cluster (D.end₂ s false) = C := by
  constructor
  · intro h
    obtain ⟨x,m⟩ := card_pos.mp h
    obtain ⟨s,rfl⟩ := D.end₂_all (mem_inter.mp m).2 false
    exact ⟨s,(D.cluster_iff _ _).mpr (mem_inter.mp m).1⟩
  rintro ⟨s,h⟩
  exact card_pos.mpr ⟨_,mem_inter.mpr ⟨(D.cluster_iff _ _).mp h,D.end₂_mem s _⟩⟩

theorem escape {i b} (tree : D.disk (D.hue i b)) (m : D.site (i,b) ∈ D.marks) :
    ∃ j c, D.site (j,c) = D.site (i,b) ∧
      D.site ((W).move (j,c)) ≠ D.site (i,b) := by
  by_contra! no
  have h (j c) (mem : D.hue j c = D.hue i b) : D.site (j,c) = D.site (i,b) :=
    D.propagate tree (fun v => v = D.site (i,b)) (fun k t _ => no k t)
      (i := i) (b := b) rfl mem rfl
  rcases Nat.add_pos_iff_pos_or_pos.mp (D.disk_corners _ tree) with u|u
  · obtain ⟨s,t⟩ := D.in_left.mp u
    exact ((D.mem_marks _).mp m).1 ((h (.inl (I s false)) false t) ▸ D.end₁_mem s false)
  obtain ⟨s,t⟩ := D.in_right.mp u
  exact ((D.mem_marks _).mp m).2.1 ((h (.inr (J₀ s false)) false t) ▸ D.end₂_mem s false)

include ht in
theorem mid_hue₁
    {s : L} (p : s ∈ splitSides D.t D.ht) (b) :
    D.hue (.inl (I s b)) (!b) = D.cluster (D.mid₁ s) :=
  congrArg D.cluster (D.mid₁_site ht p b)

include hs in
theorem mid_hue₂ {s : R} (p : s ∈ splitSides D.s D.hs) (b) :
    D.hue (.inr (J₀ s b)) (!b) = D.cluster (D.mid₂ s) :=
  congrArg D.cluster (D.mid₂_site hs p b)

/-- When the two intervals incident to a site are paired with one
another, reversal would seal the site into its own closed circuit.
This is impossible on a vertex tree, even for an interior row. -/
theorem preserves_at_tree {i j : D.Intervals}
    (link : (W).join (i,true) = (j,false))
    (tree : D.disk (D.hue i true)) (pair : D.paired i = j) :
    (W).flip i = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact D.tree_open one_pos ((W).cut.cls (i,true)) tree ((W).paired_closed (d := (i,true)) (by
    change (W).join _ = (D.paired i,xor true ((W).flip i))
    rw [link,pair,h]; rfl))

include hs in
theorem paired_seam {s : R} (p : s ∈ splitSides D.s D.hs)
    (tree : D.disk (D.cluster (D.mid₂ s)))
    (pair : D.paired (.inr (J₀ s false)) = .inr (J₀ s true)) :
    ∀ b, D.cluster (D.end₂ s b) = D.cluster (D.mid₂ s) := by
  let i := J₀ s false
  have step := D.right.split_next _ _ hs p
  have no : ¬ Missing D.s D.hs i := by
    unfold Missing i
    rw [step]
    exact (J₀ s true).property.1
  have link : (W).join (.inr i,true) = (.inr (J₀ s true),false) := by
    rw [D.wire_track,Track.join,if_neg]
    · change (Sum.inr (roll D.s D.hs i),false) = (_,_)
      rw [show roll D.s D.hs i = J₀ s true from Subtype.ext
        ((roll_join _ _ no).trans step)]
    exact mt (D.axes₂.gap_iff (k := true) one_pos _).mp no
  have f := D.preserves_at_tree link tree pair
  have e (b) : D.hue (.inr (J₀ s true)) b = D.hue (.inr (J₀ s false)) b := by
    have h := D.paired_hue (.inr (J₀ s false)) b
    rw [pair,f,Bool.xor_false] at h
    exact h
  intro b
  cases b
  · exact (e false).symm.trans (D.mid_hue₂ hs p true)
  exact e true

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/ArcOwners.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.HalfArcs

/-! # Opposite sides met by the two owners of the hexagonal rim -/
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

def Contact (R : Set Plane) (p q : Plane) :=
  ∃ u v : Plane, u ≠ v ∧ u ∈ R ∧ v ∈ R ∧ u ∈ segment ℝ p q ∧ v ∈ segment ℝ p q

include B h in
theorem occupy {s : Side w} (b : Bool) {i}
    (mem : extreme w s b ∈ P i) (off : ¬ Joint H P (extreme w s b)) :
    Contact (P i) (w.edges.q s.val) (w.edges.p s.val) := by
  let e := nearEnd w h s b
  have n : w.edges.owner e.val ≠ none := e.property.1
  obtain ⟨k,u⟩ := Option.ne_none_iff_exists'.mp n
  have sub := B.step_inside w u
  have a := sub (left_mem_segment ..)
  have d := sub (right_mem_segment ..)
  have p : extreme w s b ∈ P k := by
    rw [← outer_foot w h]
    cases b
    · exact a
    exact d
  have eq : i = k := by
    by_contra ne
    exact off ⟨((B.mem_corners w).mp (B.extreme_corner w s b)).1,i,k,ne,mem,p⟩
  have cov := B.step_covered w h (same_end w h s b)
  subst i
  exact ⟨_,_,(w.edges.edge e.val).1,a,d,cov (left_mem_segment ..),cov (right_mem_segment ..)⟩

end Tiling

end
end PolygonDissection.Research.RowGraph

namespace PolygonDissection.Research.RowGraph.SquareHex
open ProblemStatement RegularHull TargetAcuteCone TargetCornerGeometry
open LeafRigidCorners LeafTrueEdges Hex
open scoped Classical Real BigOperators
noncomputable section
variable {a : ℝ} {x y z w : Plane}

variable {K : Type*} [Fintype K] {P Q : K → Set Plane} {f : K → RigidMotion}
    (D : Diagram (square a) hexagon P Q f) (pos : 0 < a) (eq : 2*a^2 = 3*Real.sqrt 3)
    (three : Fintype.card K = 3)
variable {k : K} {i j : Fin 6}

open Tiling EndpointGeometry Finset

def Across (R : Set Plane) (i : Fin 6) :=
  Contact R (V i) (V (i+1)) ∧ Contact R (V (i+3)) (V (i+3+1))

include D eq
variable (E : RimIndex D.s V) (two : (D.joints true).card = 2)
include E two
theorem two_cut_shape : ∃ i, openCuts D.s D.hs E = {i,i+3} := by
  obtain ⟨size,off⟩ := two_hex D eq E two
  obtain ⟨i,j,n,s⟩ := card_eq_two.mp size
  have cov (k : Fin 6) :
      k = i ∨ k = j ∨ k+1 = i ∨ k+1 = j ∨ k+2 = i ∨ k+2 = j := by
    have h := hex_meets D eq E k
    simp only [s,mem_insert,mem_singleton,off,false_or,or_false,or_assoc] at h
    exact h
  have t : j = i+3 := by
    have p := cov (i+1)
    have q := cov (i+3)
    have fact (i j : Fin 6)
        (p : i+1 = i ∨ i+1 = j ∨ i+1+1 = i ∨ i+1+1 = j ∨ i+1+2 = i ∨ i+1+2 = j)
        (q : i+3 = i ∨ i+3 = j ∨ i+3+1 = i ∨ i+3+1 = j ∨ i+3+2 = i ∨ i+3+2 = j) :
        j = i+3 := by
      simp only [Fin.ext_iff,Fin.val_add,show (1:Fin 6).val = 1 by rfl,
        show (2:Fin 6).val = 2 by rfl,show (3:Fin 6).val = 3 by rfl] at p q ⊢
      omega
    exact fact i j p q
  exact ⟨i,by rw [s,t]⟩

theorem begin_contact (h : V i ∈ Q k) : Contact (Q k) (V i) (V (i+1)) := by
  have u : extreme D.s (E.idx i) false = V i := E.begin_at i
  have off := mt (vertex_iff i).mpr ((two_hex D eq E two).2 i)
  have b := D.right.occupy D.s D.hs (s := E.idx i) false (i := k)
    (by rwa [u]) (by rwa [u])
  rwa [E.begin_at,E.finish_at] at b

theorem finish_contact (h : V (i+1) ∈ Q k) : Contact (Q k) (V i) (V (i+1)) := by
  have u : extreme D.s (E.idx i) true = V (i+1) := E.finish_at i
  have off := mt (vertex_iff (i+1)).mpr ((two_hex D eq E two).2 (i+1))
  have b := D.right.occupy D.s D.hs (s := E.idx i) true (i := k)
    (by rwa [u]) (by rwa [u])
  rwa [E.begin_at,E.finish_at] at b

theorem spans (e : openCuts D.s D.hs E = {i,i+3}) :
    ∃ k, Across (Q k) i ∧ V (i+1) ∈ Q k ∧ V (i+2) ∈ Q k ∧ V (i+3) ∈ Q k := by
  have g : i+1 ∉ openCuts D.s D.hs E ∧ i+2 ∉ openCuts D.s D.hs E := by
    rw [e]
    exact (show ∀ p : Fin 6, p+1 ∉ ({p,p+3} : Finset (Fin 6)) ∧
      p+2 ∉ ({p,p+3} : Finset (Fin 6)) by decide) i
  obtain ⟨k,_,p,q⟩ := D.right.uncut _ _ E g.1
  rw [add_assoc,show (1:Fin 6)+1 = 2 by decide] at q
  have r := D.right.extend_arc _ _ E g.2 ((two_hex D eq E two).2 _) q
  rw [add_assoc,show (2:Fin 6)+1 = 3 by decide] at r
  exact ⟨k,⟨finish_contact D eq E two p,begin_contact D eq E two r⟩,p,q,r⟩

theorem opposite_contacts : ∃ i : Fin 6, 1 < (univ.filter (fun k => Across (Q k) i)).card := by
  obtain ⟨i,e⟩ := two_cut_shape D eq E two
  obtain ⟨k,b,x,y,z⟩ := spans D eq E two e
  have a : i+3+3 = i := (show ∀ i : Fin 6, i+3+3 = i by decide) i
  obtain ⟨j,c,_,_,w⟩ := spans D eq E two (i := i+3) (by rw [a,e,pair_comm])
  rw [a] at w
  unfold Across at c
  rw [a] at c
  refine ⟨i,one_lt_card_iff.mpr ⟨k,j,mem_filter.mpr ⟨mem_univ _,b⟩,
    mem_filter.mpr ⟨mem_univ _,c.symm⟩,?_⟩⟩
  rintro rfl
  exact four D eq w x y z

omit E in
include pos three in
theorem shared (left : (D.joints false).card = 2) :
    ∃ i k, Base a (P k) ∧ Across (Q k) i := by
  obtain ⟨E⟩ := hexagon_index D
  obtain ⟨i,b⟩ := opposite_contacts D eq E two
  obtain ⟨F⟩ := square_index D pos
  have low := square_starts D eq F
  rw [(two_square D eq F left).1] at low
  let S := univ.filter (fun k => Base a (P k))
  let H := univ.filter (fun k => Across (Q k) i)
  have sum := card_union_add_card_inter S H
  have n := card_le_univ (S ∪ H)
  change 1 < H.card at b
  change 4 ≤ 2 + S.card at low
  obtain ⟨k,h⟩ := card_pos.mp (show 0 < (S ∩ H).card by omega)
  exact ⟨i,k,(mem_filter.mp (mem_inter.mp h).1).2,(mem_filter.mp (mem_inter.mp h).2).2⟩

end
end PolygonDissection.Research.RowGraph.SquareHex
end

section
-- Source: PolygonDissection/Research/RowGraph/BalancedSeams.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.TreeSeam

/-! # Balance of the two shores on a corner-free unicyclic component -/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open Tiling EndpointGeometry LeafVDComponent
local notation "W" => D.wiring one_pos

local notation "L" => Side D.t
local notation "R" => Side D.s
local notation "I" => nearEnd D.t D.ht
local notation "J₀" => nearEnd D.s D.hs

variable (ht : (splitSides D.t D.ht).card = (Tiling.marks D.t).card)
    (hs : (splitSides D.s D.hs).card = (Tiling.marks D.s).card)

include ht hs in
theorem rim_site (i : D.Intervals) (b : Bool) :
    D.site (i,b) ∈ D.leftSet ∨ D.site (i,b) ∈ D.rightSet ∨ D.site (i,b) ∈ D.marks := by
  rcases i with i|i
  · obtain ⟨s,c,rfl⟩ := D.left.every_interval _ _ ht i
    by_cases e : b = c
    · exact .inl (by rw [e];exact D.end₁_mem s c)
    by_cases p : s ∈ splitSides D.t D.ht
    · exact .inr (.inr (by rw [Bool.eq_not_of_ne e,D.mid₁_site ht p];exact (D.mid₁_mem p).1))
    exact .inl (by rw [single_end _ _ p c b];exact D.end₁_mem s b)
  right
  obtain ⟨s,c,rfl⟩ := D.right.every_interval _ _ hs i
  by_cases e : b = c
  · exact .inl (by rw [e];exact D.end₂_mem s c)
  by_cases p : s ∈ splitSides D.s D.hs
  · exact .inr (by rw [Bool.eq_not_of_ne e,D.mid₂_site hs p];exact (D.mid₂_mem p).1)
  exact .inl (by rw [single_end _ _ p c b];exact D.end₂_mem s b)

variable {C : D.Cluster} (nl : D.r C = 0) (nr : D.sCount C = 0)
    (zero : chi D.source C.val = 0)

theorem joint_mark {k : Bool} (none : (C.val ∩ D.hostSet k).card = 0)
    {x : D.V} (hx : x ∈ C.val ∩ D.joints k) :
    D.cluster x = C ∧ x ∈ D.marks ∧ D.side x = k := by
  obtain ⟨m,j⟩ := mem_inter.mp hx
  refine ⟨(D.cluster_iff _ _).mpr m,(D.joint_type j).resolve_left ?_,((D.mem_joints _ _).mp j).1⟩
  exact fun e => (Nat.ne_of_gt (card_pos.mpr ⟨x,mem_inter.mpr ⟨m,e⟩⟩)) none

include ht hs nl nr zero in
theorem balanced_seams {m n} (p : Equiangular H m) (q : Equiangular G n) :
    D.eCount C = 2 * (C.val ∩ D.joints false).card ∧
    D.eCount C = 2 * (C.val ∩ D.joints true).card := by
  have cover : C.val ∩ D.marks ⊆ (C.val ∩ D.joints false) ∪ (C.val ∩ D.joints true) := by
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    rcases D.mid_all ht hs b with ⟨s,h,rfl⟩|⟨s,h,rfl⟩
    · exact mem_union_left _ (mem_inter.mpr ⟨a,(D.mid₁_mem h).2⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨a,(D.mid₂_mem h).2⟩)
  have sum : D.eCount C ≤ (C.val ∩ D.joints false).card + (C.val ∩ D.joints true).card :=
    (card_le_card cover).trans (card_union_le _ _)
  have l := D.joint_budget C false (D.left_turn p) nr
  have r := D.joint_budget C true (D.right_turn q) nl
  change (C.val ∩ D.hostSet false).card = 0 at nl
  change (C.val ∩ D.hostSet true).card = 0 at nr
  rw [nl,zero] at l
  rw [nr,zero] at r
  simp at l r
  have a : 2 * (C.val ∩ D.joints false).card ≤ D.eCount C := by
    exact_mod_cast l
  have b : 2 * (C.val ∩ D.joints true).card ≤ D.eCount C := by
    exact_mod_cast r
  omega

include ht hs in
theorem outside_mark (visible : D.Visible) (hit : ∀ C, D.hit C → D.disk C) :
    ∃ C, ¬D.disk C ∧ 0 < D.eCount C := by
  obtain ⟨v,t⟩ := visible
  obtain ⟨⟨i,b⟩,rfl⟩ := D.encode.surjective v
  let x := D.site (i,b)
  let C := D.cluster x
  change ¬D.disk C at t
  have p : x ∈ C.val := (D.cluster_iff _ _).mp rfl
  refine ⟨C,t,card_pos.mpr ⟨x,mem_inter.mpr ⟨p,?_⟩⟩⟩
  rcases D.rim_site ht hs i b with a|a|a
  · exact (t (hit C (Nat.add_pos_left
      (show 0 < D.r C from card_pos.mpr ⟨x,mem_inter.mpr ⟨p,a⟩⟩) _))).elim
  · exact (t (hit C (Nat.add_pos_right _
      (show 0 < D.sCount C from card_pos.mpr ⟨x,mem_inter.mpr ⟨p,a⟩⟩)))).elim
  exact a

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/Bends.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.RowGraph.ApexEdges

/-! # Coordinates of the first two vertices of a displaced hexagonal side pair

In a triangular frame the second point after the apex is independent
of which arm has unit length. We keep the two actual arm directions.
-/
namespace PolygonDissection.Research.RowGraph.Hex
open ProblemStatement RegularHull TargetAcuteCone TargetCornerGeometry
open LeafRigidCorners LeafTrueEdges
open scoped Classical Real BigOperators
noncomputable section
variable {a : ℝ} {x y z : Plane}
local notation "T" => TargetCornerOwnership.corner

open ProblemNormalization TargetCornerOwnership
variable {t u v : Fin 3}

def arm (a : ℝ) (x y : Plane) := mix x y a⁻¹

def bend (a : ℝ) (x y z : Plane) :=
  x + a⁻¹ • (y-x) + a⁻¹ • (z-x)

theorem bend_swap (a : ℝ) (x y z : Plane) : bend a x y z = bend a x z y :=
  add_right_comm ..

theorem arm_unique (pos : 0 < a) (m : z ∈ segment ℝ x y)
    (d : sqDist x y = a^2) (h : sqDist z x = 1) : z = arm a x y := by
  obtain ⟨s,r,_,pr,e,rfl⟩ := m
  rw [show s = 1-r by linarith,← mix_eq_smul] at h ⊢
  rw [sqDist_mix_left,d,← mul_pow] at h
  have hr : r*a = 1 := by nlinarith [mul_nonneg pr pos.le]
  rw [show r = a⁻¹ from eq_inv_of_mul_eq_one_left hr]
  rfl

theorem triangle_frame (a : ℝ) (t u v : Fin 3) (tu : t ≠ u) (tv : t ≠ v) (uv : u ≠ v)
    (hz : z ∈ triangle a) :
    ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ diff z (T a t) =
      combo (diff (T a u) (T a t)) (diff (T a v) (T a t)) r s := by
  obtain ⟨r,s,p,q,_,e⟩ := corner_cone a t hz
  have pair : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      (j = i+1 ∧ k = i+2) ∨ (j = i+2 ∧ k = i+1) := by decide
  rcases pair t u v tu tv uv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨r,s,p,q,e⟩
  exact ⟨s,r,q,p,by rw [e];simp [combo,add_comm]⟩

theorem triangular_gram {x y z : Plane} (u : sqDist y x = a^2) (v : sqDist z x = a^2)
    (w : sqDist y z = a^2) :
    dot (diff y x) (diff y x) = a^2 ∧ dot (diff z x) (diff z x) = a^2 ∧
      2 * dot (diff y x) (diff z x) = a^2 := by
  rw [← sq_dot,← sq_dot,dot_polarization,u,v,w]
  simp

theorem coordinates {r s : ℝ} (p : 0 < a) (ps : 0 ≤ s)
    (norm : (r^2+s^2+r*s)*a^2 = 3)
    (d : (2*a⁻¹*r + a⁻¹*s)*a^2 = 3) :
    r = a⁻¹ ∧ s = a⁻¹ := by
  have t : 2*(r*a) + s*a = 3 := by
    rw [← d]; field_simp <;> ring
  have u : (s*a)^2 = 1 := by
    linear_combination 4/3*norm - (2*(r*a)+s*a+3)/3*t
  have ss : s*a = 1 := by nlinarith [mul_nonneg ps p.le]
  exact ⟨eq_inv_of_mul_eq_one_left (by linarith),eq_inv_of_mul_eq_one_left ss⟩

theorem bend_unique {p q : Plane} (pos : 0 < a) (tu : t ≠ u) (tv : t ≠ v) (uv : u ≠ v)
    (m : p ∈ segment ℝ (T a t) (T a u)) (inT : q ∈ triangle a)
    (ab : sqDist p (T a t) = 1) (bc : sqDist q p = 1) (ac : sqDist q (T a t) = 3) :
    p = arm a (T a t) (T a u) ∧ q = bend a (T a t) (T a u) (T a v) := by
  have b := arm_unique pos m (corner_dist _ _ _ tu) ab
  refine ⟨b,?_⟩
  obtain ⟨r,s,_,ps,h⟩ := triangle_frame a t u v tu tv uv inT
  obtain ⟨i,j,k⟩ := triangular_gram (corner_dist a _ _ tu.symm)
    (corner_dist a _ _ tv.symm) (corner_dist a _ _ uv)
  have g : diff p (T a t) =
      combo (diff (T a u) (T a t)) (diff (T a v) (T a t)) a⁻¹ 0 := by
    rw [b]
    ext <;> simp [arm,mix,diff,combo] <;> ring
  have d := dot_polarization p q (T a t)
  rw [g,h,dot_combo _ _ _ _ _ _ _ i j k,ab,ac,
    show sqDist p q = sqDist q p by unfold sqDist; ring,bc] at d
  rw [sq_dot,h,combo_sq _ _ _ _ _ i j k] at ac
  obtain ⟨rfl,rfl⟩ := coordinates pos ps ac (by linarith)
  simp only [combo,diff,Prod.mk.injEq] at h
  ext <;> simp [bend] <;> linarith

end
end PolygonDissection.Research.RowGraph.Hex
end

section
-- Source: PolygonDissection/Research/RowGraph/DoubleSide.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.NoHalf

/-! # Two complete sides seen from the same triangular apex

First force adjacency by the diameter obstruction. Then read the
two extreme rays of the triangle at the three-vertex chain.
-/
namespace PolygonDissection.Research.RowGraph.Hex
open ProblemStatement RegularHull TargetAcuteCone TargetCornerGeometry
open LeafRigidCorners LeafTrueEdges
open scoped Classical Real BigOperators
noncomputable section
variable {a : ℝ} {x y z : Plane}
local notation "T" => TargetCornerOwnership.corner

variable {K : Type*} [Fintype K] {P Q : K → Set Plane} {f : K → RigidMotion}
    (D : Diagram (triangle a) hexagon P Q f) (pos : 0 < a) (eq : a^2 = 6)
    (three : Fintype.card K = 3)

variable {k : K} {i j : Fin 6} {t : Fin 3}

/-- This records ownership of the whole side by one true edge. -/
def Owns (R : Set Plane) (s : Fin 6) := trueEdge R (V s) (V (s+1))

/-- A pair of consecutive sides beginning at the image of the apex,
in either orientation. -/
def Hook (R : Set Plane) (i j l : Fin 6) :=
  trueEdge R (V i) (V j) ∧ trueEdge R (V j) (V l) ∧
    sqDist (V j) (V i) = 1 ∧ sqDist (V l) (V j) = 1 ∧ sqDist (V l) (V i) = 3

/-- Two cyclic indices differ by zero, one or two steps in
either direction, or a half-turn. -/
theorem choices (i p : Fin 6) :
    p = i ∨ p = i+1 ∨ i = p+1 ∨ p = i+2 ∨ i = p+2 ∨ p = i+3 := by
  obtain ⟨r,h⟩ := (Equiv.addLeft i).surjective p
  change i+r = p at h
  subst p
  simp only [add_assoc,add_eq_left,add_right_inj,left_eq_add]
  omega

include D pos eq three

/-- Nonconsecutive complete sides contain both endpoints of a
diameter and a long chord from each. This forces the diameter
itself to be a piece edge, which is impossible. -/
theorem adjacent {p q : Fin 6} (n : p ≠ q) (x : Owns (Q k) p) (y : Owns (Q k) q) :
    q = p+1 ∨ p = q+1 := by
  have far {s t : Fin 6} (u : Owns (Q k) s) (v : Owns (Q k) t)
      (h : t = s+2 ∨ t = s+3) : False := by
    obtain ⟨a,b⟩ := ends (D.right.pieces k) u
    obtain ⟨c,d⟩ := ends (D.right.pieces k) v
    have l := long (s+1)
    rw [add_assoc,show (1:Fin 6)+2 = 3 by decide] at l
    apply no_diameter D pos eq three (k := k) (i := s)
    rcases h with rfl|rfl
    · rw [add_assoc,show (2:Fin 6)+1 = 3 by decide] at d
      exact forced_diameter D pos eq three a d c b (diam s) (long s) l
    rw [add_assoc,show (3:Fin 6)+1 = 4 by decide] at d
    have r := long (s+4)
    rw [add_assoc,show (4:Fin 6)+2 = 0 by decide,add_zero,dist_comm] at r
    exact forced_diameter D pos eq three a c d b (diam s) r l
  rcases choices p q with e|e|e|e|e|e
  · exact (n e.symm).elim
  · exact .inl e
  · exact .inr e
  · exact (far x y (.inl e)).elim
  · exact (far y x (.inl e)).elim
  exact (far x y (.inr e)).elim

variable (ap : T a t ∈ P k)
include ap

/-- The two-step chord forces the apex to be a hexagon vertex.
At the middle vertex the angle would be obtuse. Anywhere outside
the chain, both extreme rays would close a quadrilateral. -/
theorem chain_shape {p : Fin 6} (x : Owns (Q k) p) (y : Owns (Q k) (p+1)) :
    (∀ r, Owns (Q k) r → r = p ∨ r = p+1) ∧
    ∃ i j l : Fin 6, (f k).toEquiv (T a t) = V i ∧ Hook (Q k) i j l := by
  constructor
  · intro r z
    by_cases n : p = r
    · exact .inl n.symm
    rcases adjacent D pos eq three n x z with h|h
    · exact .inr h
    subst p
    unfold Owns at x y
    rw [add_assoc,show (1:Fin 6)+1 = 2 by decide] at x y
    rw [add_assoc,show (2:Fin 6)+1 = 3 by decide] at y
    exact (no_three D pos eq three z x y).elim
  have s := short (p+1)
  unfold Owns at y
  rw [add_assoc,show (1:Fin 6)+1 = 2 by decide] at s y
  obtain ⟨l,_⟩ := ends (D.right.pieces k) x
  obtain ⟨_,r⟩ := ends (D.right.pieces k) y
  obtain ⟨i,e⟩ := (chord D pos ap rfl r l (unit _) (unit _) (long p)).1
  by_cases hl : i = p
  · subst i
    exact ⟨p,p+1,p+2,e.symm,x,y,short p,s,long p⟩
  by_cases hr : i = p+2
  · subst i
    exact ⟨p+2,p+1,p,e.symm,RegularHull.reverse y,RegularHull.reverse x,
      (dist_comm ..).trans s,(dist_comm ..).trans (short p),(dist_comm ..).trans (long p)⟩
  have m : p+1 ≠ i := by
    rintro rfl
    have h := acute D pos e.symm r l (v_inj.ne (by rw [Ne,add_right_inj];decide))
      (v_inj.ne (by rw [Ne,left_eq_add];decide))
    have u := short p
    rw [dist_comm] at u
    linarith [dot_polarization (V (p+2)) (V p) (V (p+1)),long p]
  have left := extremal D pos eq three ap e.symm _ _ hl hr l r
    ((dist_comm ..).trans (long p))
  have right := extremal D pos eq three ap e.symm _ _ hr hl r l (long p)
  exact (no_four D pos three x y (RegularHull.reverse right) left
    (by rw [Ne,left_eq_add];decide) m).elim

theorem pair_shape {p q : Fin 6} (n : p ≠ q) (x : Owns (Q k) p) (y : Owns (Q k) q) :
    (∀ r, Owns (Q k) r → r = p ∨ r = q) ∧
    ∃ i j l : Fin 6, (f k).toEquiv (T a t) = V i ∧ Hook (Q k) i j l := by
  rcases adjacent D pos eq three n x y with rfl|rfl
  · exact chain_shape D pos eq three ap x y
  exact (chain_shape D pos eq three ap y x).imp_left fun e z h => (e z h).symm

end
end PolygonDissection.Research.RowGraph.Hex
end

section
-- Source: PolygonDissection/Research/RowGraph/Strip.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.HalfArcs

/-! # A narrow box cannot reach both supporting lines twice from a whole side -/
namespace PolygonDissection.Research.RowGraph.SquareHex
open ProblemStatement RegularHull TargetAcuteCone TargetCornerGeometry
open LeafRigidCorners LeafTrueEdges Hex
open scoped Classical Real BigOperators
noncomputable section
variable {a : ℝ} {x y z w : Plane}

variable {K : Type*} [Fintype K] {P Q : K → Set Plane} {f : K → RigidMotion}
    (D : Diagram (square a) hexagon P Q f) (pos : 0 < a) (eq : 2*a^2 = 3*Real.sqrt 3)
    (three : Fintype.card K = 3)
variable {k : K} {i j : Fin 6}

open Tiling EndpointGeometry Finset

def high (a r : ℝ) : ℝ := if 0 < r then a else 0

theorem optimal {r x : ℝ} (hx : 0 ≤ x) (ha : x ≤ a) :
    r*x ≤ r*high a r := by
  unfold high
  split
  · exact mul_le_mul_of_nonneg_left ha (by linarith)
  rw [mul_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hx

theorem summit {r x : ℝ} (nr : r ≠ 0) (hx : 0 ≤ x) (ha : x ≤ a) (e : r*high a r ≤ r*x) :
    x = high a r :=
  mul_left_cancel₀ nr (le_antisymm (optimal hx ha) e)

def peak (a : ℝ) (v : Plane) := (high a v.1, high a v.2)

/-- A repeated contact at a supporting level excludes the unique
maximizer of the functional on the whole square. -/
theorem missing_peak {v : Plane} (u : v.1 ≠ 0) (t : v.2 ≠ 0)
    {R : Set Plane} (sub : R ⊆ square a) {c : ℝ}
    (bound : ∀ p ∈ R, dot v p ≤ c)
    (reach : ∃ p ∈ R, ∃ q ∈ R, p ≠ q ∧ dot v p = c ∧ dot v q = c) :
    peak a v ∉ R := by
  intro m
  have w := bound _ m
  have unique (p) (hp : p ∈ R) (e : dot v p = c) : p = peak a v := by
    obtain ⟨l,r,b,d⟩ := sub hp
    have s := optimal (r := v.1) l r
    have k := optimal (r := v.2) b d
    dsimp only [peak,dot] at w e
    exact Prod.ext (summit u l r (by linarith only [w,e,k]))
      (summit t b d (by linarith only [w,e,s]))
  obtain ⟨p,hp,q,hq,ne,f,g⟩ := reach
  exact ne ((unique p hp f).trans (unique q hq g).symm)

theorem peaks_on_side {v : Plane} (u : v.1 ≠ 0) (t : v.2 ≠ 0)
    {R : Set Plane} (side : Base a R) : peak a v ∈ R ∨ peak a (-v) ∈ R := by
  obtain ⟨b,e,d⟩ := side
  obtain ⟨r,s,o,w⟩ := corners a
  have h : ((0,0) ∈ R ∨ (a,a) ∈ R) ∧ ((a,0) ∈ R ∨ (0,a) ∈ R) := by
    rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) b with rfl|rfl|rfl|rfl <;>
      simp only [show (0:Fin 4)+1 = 1 by decide,show (1:Fin 4)+1 = 2 by decide,
        show (2:Fin 4)+1 = 3 by decide,show (3:Fin 4)+1 = 0 by decide,r,s,o,w] at e d <;>
      exact ⟨by tauto,by tauto⟩
  rcases lt_or_gt_of_ne u with x|x <;> rcases lt_or_gt_of_ne t with y|y <;>
    simp only [peak,high,Prod.fst_neg,Prod.snd_neg,neg_pos] <;>
    split_ifs <;> first | linarith | exact h.1 | exact h.1.symm | exact h.2 | exact h.2.symm

theorem width (lim : a^2 < 3) (v : Plane) (norm : dot v v = 3)
    (p : x ∈ square a) (q : y ∈ square a) (gap : dot v x - dot v y = 3) : v.1 ≠ 0 ∧ v.2 ≠ 0 := by
  obtain ⟨d,e⟩ := fits p q
  dsimp only [dot,diff] at *
  constructor <;> intro h <;> rw [h] at norm gap
  · have n : v.2^2 = 3 := by nlinarith
    have s : v.2^2 * (x.2-y.2)^2 = 9 := by rw [← mul_pow,show v.2*(x.2-y.2)=3 by linarith];norm_num
    rw [n] at s
    linarith
  have n : v.1^2 = 3 := by nlinarith
  have s : v.1^2 * (x.1-y.1)^2 = 9 := by rw [← mul_pow,show v.1*(x.1-y.1)=3 by linarith];norm_num
  rw [n] at s
  linarith

def ExposedTwice (R : Set Plane) (g : Plane → ℝ) (c : ℝ) :=
  (∀ p ∈ R, g p ≤ c) ∧ ∃ p ∈ R, ∃ q ∈ R, p ≠ q ∧ g p = c ∧ g q = c

theorem strip {R : Set Plane} (sub : R ⊆ square a) (side : Base a R) (lim : a^2 < 3)
    (v : Plane) (norm : dot v v = 3) (c : ℝ)
    (p : ExposedTwice R (fun x => dot v x + c) (3/2))
    (q : ExposedTwice R (fun x => -(dot v x + c)) (3/2)) : False := by
  obtain ⟨x,hx,y,hy,nx,b,h⟩ := p.2
  obtain ⟨z,hz,w,hw,nz,t,l⟩ := q.2
  obtain ⟨u,r⟩ := width lim v norm (sub hx) (sub hz) (by linarith)
  rcases peaks_on_side u r side with i|i
  · exact missing_peak u r sub (c := 3/2-c) (fun x m => by linarith [p.1 x m])
      ⟨x,hx,y,hy,nx,by linarith,by linarith⟩ i
  have f (x) : dot (-v) x = -dot v x := by simp [dot];ring
  exact missing_peak (v := -v) (neg_ne_zero.mpr u) (neg_ne_zero.mpr r) sub (c := 3/2+c)
    (fun x m => by rw [f];linarith [q.1 x m])
    ⟨z,hz,w,hw,nz,by rw [f];linarith,by rw [f];linarith⟩ i

theorem pull (g : RigidMotion) (n : Plane) :
    ∃ v : Plane, dot v v = dot n n ∧
    ∀ x, dot n (g.toEquiv x) = dot v x + dot n (g.toEquiv 0) := by
  obtain ⟨u,h⟩ := g.toEquiv.surjective n
  obtain ⟨t,z⟩ := g.toEquiv.surjective 0
  refine ⟨diff u t,?_,?_⟩
  · rw [← rigid_dot g,h,z]
    simp [dot,diff]
  intro x
  have d := rigid_dot g u x t
  have e := rigid_dot g u 0 t
  rw [h,z] at d e
  dsimp [dot,diff] at d e ⊢
  linarith

theorem transfer {R S : Set Plane} (g : RigidMotion) (e : g.toEquiv '' R = S)
    {p : Plane → ℝ} {c : ℝ} (h : ExposedTwice S p c) :
    ExposedTwice R (fun x => p (g.toEquiv x)) c := by
  rw [← e] at h
  obtain ⟨b,u,⟨x,hx,rfl⟩,v,⟨y,hy,rfl⟩,n,f,t⟩ := h
  exact ⟨fun x m => b _ ⟨x,m,rfl⟩,x,hx,y,hy,fun a => n (congrArg _ a),f,t⟩

end
end PolygonDissection.Research.RowGraph.SquareHex
end

section
-- Source: PolygonDissection/Research/RowGraph/TreeCaps.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.RightPorts

/-! # A self-return at a corner isolates it in any vertex tree -/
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

local notation "R" => Side D.s
local notation "J" => nearEnd D.s D.hs

/-- The two ends in a class with opposite bits can be recovered
from their sites. This also handles coincident sites. -/
theorem cap_test {x y : D.V} {u v : D.Intervals}
    (a : (N).join (u,false) = (u,false)) (b : (N).join (v,true) = (v,true))
    (i : D.site (u,false) = x) (j : D.site (v,true) = y)
    (cl : (N).cut.cls (u,false) = (N).cut.cls (v,true))
    (d) (hd : (N).join d = d) :
    (N).cut.cls (u,false) = (N).cut.cls d ↔ D.site d = if d.2 then y else x := by
  subst x y
  let P : Leaf (N).join := ⟨_,a⟩
  let Q : Leaf (N).join := ⟨_,b⟩
  have ne : Q ≠ P := fun e => Bool.noConfusion
    (show true = false from congrArg (fun d : Leaf (N).join => d.val.2) e)
  have pair := (((N).cut.leaf_class P Q).mp cl).resolve_left ne
  constructor
  · intro e
    rcases ((N).cut.leaf_class P ⟨d,hd⟩).mp e with l|r
    · rw [show d = (u,false) from congrArg Subtype.val l]
      rfl
    rw [show d = (v,true) from congrArg Subtype.val (r.trans pair.symm)]
    rfl
  obtain ⟨z,(_|_)⟩ := d
  · intro e
    have t : z = u := (D.two_ends p _ (D.fixed_at_corner p _ _ a) false).unique
      ⟨hd,e⟩ ⟨a,rfl⟩
    rw [t]
  intro e
  have t : z = v := (D.two_ends p _ (D.fixed_at_corner p _ _ b) true).unique
    ⟨hd,e⟩ ⟨b,rfl⟩
  rw [t];exact cl

/-- A property of the corner sites that is also a property of
their cut classes is constant throughout a vertex tree. -/
theorem cap_constant {x y : D.V} (hx : x ∈ D.leftSet ∨ x ∈ D.rightSet)
    (hy : y ∈ D.leftSet ∨ y ∈ D.rightSet)
    {C} (tr : D.disk C) (i : D.cluster x = C) (j : D.cluster y = C)
    (col : F → Prop) (test : D.V → Prop)
    (ok : ∀ d, (N).join d = d → (col ((N).cut.cls d) ↔ test (D.site d))) :
    test x ↔ test y := by
  obtain ⟨u,⟨a,e⟩,_⟩ := D.two_ends p x hx false
  obtain ⟨v,⟨b,g⟩,_⟩ := D.two_ends p y hy false
  have q : col ((N).cut.cls (u,false)) = col ((N).cut.cls (v,false)) :=
    D.tree_paint p tr col (fun d z f h k => propext (by rw [ok d f,ok z h,k]))
      ((congrArg D.cluster e).trans i) ((congrArg D.cluster g).trans j)
  rw [← e,← g,← ok _ a,← ok _ b,q]

/-- If the two ports at a host corner already belong to one path,
the tree over this corner has no other host corner. -/
theorem isolated_cap {x : D.V} (hx : x ∈ D.leftSet ∨ x ∈ D.rightSet)
    (tr : D.disk (D.cluster x)) {u v : D.Intervals}
    (a : (N).join (u,false) = (u,false)) (b : (N).join (v,true) = (v,true))
    (i : D.site (u,false) = x) (j : D.site (v,true) = x)
    (cl : (N).cut.cls (u,false) = (N).cut.cls (v,true))
    {y : D.V} (hy : y ∈ D.leftSet ∨ y ∈ D.rightSet)
    (same : D.cluster y = D.cluster x) : y = x := by
  let col (c : F) := (N).cut.cls (u,false) = c
  have test (d) (hd : (N).join d = d) : col ((N).cut.cls d) ↔ D.site d = x := by
    simpa only [col,ite_self] using D.cap_test p a b i j cl d hd
  exact (D.cap_constant p hx hy tr rfl same col (· = x) test).mp rfl

def rightColour (s : R) := D.cluster (D.end₂ s false)

theorem colours (s : R) :
    (univ.filter (fun t => D.rightColour t = D.rightColour s)).card =
      D.sCount (D.rightColour s) := by
  apply card_bij (fun t _ => D.end₂ t false)
  · exact fun t h => mem_inter.mpr ⟨(D.cluster_iff _ _).mp (mem_filter.mp h).2,D.end₂_mem _ _⟩
  · exact fun _ _ _ _ h => D.end₂_inj h
  intro x m
  obtain ⟨t,rfl⟩ := D.end₂_all (mem_inter.mp m).2 false
  exact ⟨t,mem_filter.mpr ⟨mem_univ _,(D.cluster_iff _ _).mpr (mem_inter.mp m).1⟩,rfl⟩

theorem no_return {s t : R} (tr : D.disk (D.rightColour s)) (several : 1 < D.sCount (D.rightColour s))
    (cl : (N).cut.cls (D.rightPort s false) = (N).cut.cls (D.rightPort t true)) :
    D.end₂ s false ≠ D.end₂ t true := by
  intro e
  apply not_le_of_gt several
  apply card_le_one.mpr
  have one (x) (m : x ∈ (D.rightColour s).val ∩ D.rightSet) : x = D.end₂ s false :=
    D.isolated_cap p (.inr (D.end₂_mem s false)) tr (D.port_fixed p s false)
      (D.port_fixed p t true) rfl e.symm cl (.inr (mem_inter.mp m).2)
      ((D.cluster_iff _ _).mpr (mem_inter.mp m).1)
  exact fun x a y b => (one x a).trans (one y b).symm

end
end PolygonDissection.Research.RowGraph.Diagram
end
