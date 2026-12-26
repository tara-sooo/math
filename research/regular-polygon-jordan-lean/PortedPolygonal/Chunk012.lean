-- MODIFIED source layout, imports and proofs for Lean 4.32.2 by the RegularJordan port.
-- Based on Kaito Ariga, kanicoro0/regular-polygon-dissection, 757b4a18eea87584707afe09edc34cd3d36325cd.
-- Apache-2.0. See the vendor license and attribution.
import PolygonDissection.Research.RowGraph.OrbitSign
import PortedPolygonal.Chunk000
import PortedPolygonal.Chunk003
import PortedPolygonal.Chunk004
import PortedPolygonal.Chunk008
import PortedPolygonal.Chunk010
import PortedPolygonal.Chunk011
import Mathlib.Analysis.Convex.Between
section
-- Source: PolygonDissection/Research/RowGraph/Arrow.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.DoubleSide
-- import hoisted: import PolygonDissection.Research.RowGraph.Bends
-- import hoisted: import PolygonDissection.Research.RowGraph.Inward

/-! # Displaced pairs of sides

The second side is read locally. A short ray toward any point
of the line parallel to it through the centre enters its owner.
In the triangle this line crosses both arms at known coordinates.
-/
namespace PolygonDissection.Research.RowGraph.Hex
open ProblemStatement ProblemNormalization RegularHull TargetAcuteCone TargetCornerGeometry
open LeafRigidCorners LeafTrueEdges
noncomputable section
variable {a : ℝ} {x y z : Plane}
local notation "T" => TargetCornerOwnership.corner

variable {K : Type*} [Fintype K] {P Q : K → Set Plane} {f : K → RigidMotion}
    (D : Diagram (triangle a) hexagon P Q f) (pos : 0 < a) (eq : a^2 = 6)
    (three : Fintype.card K = 3)

variable {k : K} {i j : Fin 6} {t : Fin 3}
theorem adjacent_of_unit {l : Fin 6} (h : sqDist (V l) (V j) = 1) :
    trueEdge hexagon (V j) (V l) := by
  rcases choices j l with rfl|rfl|rfl|rfl|rfl|rfl
  · simp [sqDist] at h
  · exact full_six _
  · exact RegularHull.reverse (full_six _)
  · linarith [long j]
  · rw [dist_comm] at h
    linarith [long l]
  linarith [diam j]

theorem vector_sum (u : dot x x = 1) (v : dot y y = 1) (w : dot z z = 1)
    (h : sqDist y x = 1) (k : sqDist z y = 1) (e : sqDist z x = 3) : x+z = y := by
  apply ProblemNormalization.eq_of_sqDist_eq_zero
  simp only [dot,sqDist,Prod.fst_add,Prod.snd_add] at *
  linear_combination h+k-e-v+u+w

/-- The hexagon centre, placed back in the triangle, is the unit
point on the other arm. -/
theorem placed_center {g : RigidMotion} (a : ℝ)
    (eq : g.toEquiv x + g.toEquiv (bend a x y z) = g.toEquiv (arm a x y)) :
    g.toEquiv (arm a x z) = 0 := by
  have e : arm a x z = (bend a x y z -ᵥ arm a x y) +ᵥ x := by
    ext <;> simp [arm,bend,mix] <;> ring
  rw [e,← coe_asAffine,AffineMap.map_vadd,AffineMap.linearMap_vsub,coe_asAffine,← eq]
  change _ - (_ + _) + _ = (0:Plane)
  abel

/-- Two actual edges, together with approaches to the interior
at the second edge. -/
def Arrow (a : ℝ) (R : Set Plane) (t u v : Fin 3) :=
  trueEdge R (T a t) (arm a (T a t) (T a u)) ∧
  let b := arm a (T a t) (T a u)
  let c := bend a (T a t) (T a u) (T a v)
  trueEdge R b c ∧
    ∀ p ∈ openSegment ℝ b c, ∀ r : ℝ,
      Enters R p (arm a (T a t) (T a v) + r • (c-b))

include D pos eq three

theorem to_arrow {l : Fin 6} (im : (f k).toEquiv (T a t) = V i) (h : Hook (Q k) i j l) :
    ∃ u v : Fin 3, t ≠ u ∧ t ≠ v ∧ u ≠ v ∧ Arrow a (P k) t u v ∧
      (f k).toEquiv (arm a (T a t) (T a u)) = V j ∧
      (f k).toEquiv (bend a (T a t) (T a u) (T a v)) = V l := by
  obtain ⟨p,hp⟩ := (f k).toEquiv.surjective (V j)
  obtain ⟨q,hq⟩ := (f k).toEquiv.surjective (V l)
  obtain ⟨ab,bc,e,g,d⟩ := h
  have back := adjacent_of_unit g
  have center := vector_sum (unit i) (unit j) (unit l) e g d
  rw [← D.move,← im,← hp,trueEdge_image_iff] at ab
  rw [← D.move,← hp,← hq,trueEdge_image_iff] at bc
  rw [← im,← hp,(f k).preserves] at e
  rw [← hp,← hq,(f k).preserves] at g
  rw [← im,← hq,(f k).preserves] at d
  obtain ⟨u,n,r⟩ := on_arm D pos eq three ab
  have third : ∀ x y : Fin 3, ∃ v, x ≠ v ∧ y ≠ v := by decide
  obtain ⟨v,m,o⟩ := third t u
  have mem := D.left.piece_subset k (ends (D.left.pieces k) bc).2
  obtain ⟨rfl,rfl⟩ := bend_unique pos n m o r mem e g d
  refine ⟨u,v,n,m,o,⟨ab,bc,?_⟩,hp,hq⟩
  intro w hw r
  apply D.right.enters_image D.s (f k) (D.move k) _ _ hw _ r
  · rw [← D.move,trueEdge_image_iff]
    exact bc
  · rw [hp,hq]
    exact back.2.2.2.1
  rw [placed_center (y := T a u) _ (by rw [im,hq,hp,center])]
  exact center_inside 0 one_ne_zero (by decide : 3 ≤ 6)

end
end PolygonDissection.Research.RowGraph.Hex
end

section
-- Source: PolygonDissection/Research/RowGraph/RimSign.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.RowGraph.TreeCaps
-- import hoisted: import PolygonDissection.Research.RowGraph.OrbitSign

/-! # Read the sign on one rim without joining up the other -/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open Tiling EndpointGeometry LeafVDComponent LeafPairTransport

variable {L : ℝ} (p : 0 < L)
local notation "N" => D.wiring p
local notation "F" => Cut.Class (Wiring.cut (D.wiring p))
local notation "R" => Side D.s
local notation "P₂" => D.rightPort
local notation "path" => Cut.cls (Wiring.cut (D.wiring p))
def rightStep : Equiv.Perm (Side D.s) := (faceStep D.s none)⁻¹
local notation "σ" => D.rightStep
open Equiv Equiv.Perm

variable (g : Perm (Side D.s)) (x : Side D.s)
    (tr : ∀ C, 0 < D.sCount C → D.disk C)
    (arrows : ∀ s, s ≠ x →
      (D.wiring p).cut.cls (D.rightPort s false) = (D.wiring p).cut.cls (D.rightPort (g s) true))

local notation "τ" => D.rightStep * g

theorem right_next (s : R) : D.end₂ (σ s) false = D.end₂ s true := by
  rw [← D.end₂_step]
  exact congrArg (fun t : R => D.end₂ t true) ((faceStep D.s none).apply_symm_apply s)

include tr arrows in
/-- Complete one unspecified arrow by bijectivity. The orbits are
exactly the corner components, even if the missing connection goes
through the other shore. No ordering of the components is assumed. -/
theorem return_orbits (s t : R) :
    D.rightColour s = D.rightColour t ↔ (τ).SameCycle s t := by
  have step (r : R) : D.end₂ ((τ) r) false = D.end₂ (g r) true := D.right_next _
  have showColour (u v : R) (avoid : ¬ (τ).SameCycle u x)
      (same : D.rightColour u = D.rightColour v) : (τ).SameCycle u v := by
    let col (c : F) := ∃ r, (τ).SameCycle u r ∧ path (P₂ r false) = c
    let test (z) := ∃ r, (τ).SameCycle u r ∧ z = D.end₂ r false
    have ok (d) (h : (N).join d = d) : col (path d) ↔ test (D.site d) := by
      have k (r) (m : (τ).SameCycle u r) :
          path (P₂ r false) = path d ↔
            D.site d = if d.2 then D.end₂ ((τ) r) false else D.end₂ r false := by
        rw [step]
        exact D.cap_test p (D.port_fixed p r false) (D.port_fixed p (g r) true) rfl rfl
          (arrows r (fun e => avoid (e ▸ m))) d h
      constructor
      · rintro ⟨r,m,e⟩
        have a := (k r m).mp e
        cases w : d.2 <;> rw [w] at a
        · exact ⟨_,m,a⟩
        exact ⟨_,m.apply_right,a⟩
      rintro ⟨r,m,e⟩
      cases w : d.2
      · exact ⟨_,m,(k r m).mpr (by rwa [w])⟩
      exact ⟨_,(Equiv.Perm.sameCycle_inv_apply_right.mpr m),(k _ (Equiv.Perm.sameCycle_inv_apply_right.mpr m)).mpr (by rw [w,Equiv.Perm.inv_def,Equiv.apply_symm_apply];exact e)⟩
    have disk : D.disk (D.rightColour u) := tr _ (card_pos.mpr ⟨_,mem_inter.mpr
        ⟨(D.cluster_iff _ _).mp rfl,D.end₂_mem u false⟩⟩)
    obtain ⟨w,m,e⟩ := (D.cap_constant p (.inr (D.end₂_mem u false)) (.inr (D.end₂_mem v false))
      disk rfl same.symm col test ok).mp ⟨_,.rfl,rfl⟩
    rwa [D.end₂_inj e]
  constructor
  · intro same
    by_cases h : (τ).SameCycle s x
    · by_cases r : (τ).SameCycle t x
      · exact h.trans r.symm
      exact (showColour _ _ r same.symm).symm
    exact showColour _ _ h same
  have equal : ∀ r, D.rightColour ((τ) r) = D.rightColour r := by
    apply complete_colour _ _ x
    intro r ne
    rw [rightColour,step]
    exact congrArg (D.tag p) (arrows r ne).symm
  intro h
  obtain ⟨k,e⟩ := h.exists_nat_pow_eq
  clear h
  subst t
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',Perm.mul_apply,equal];exact ih

include tr arrows in
theorem rim_sign :
    Perm.sign g = (-1 : ℤˣ) ^ ((univ.image D.rightColour).card + 1) :=
  return_sign (σ) g D.rightColour x (isCycleOn_inv.mpr (face_cycle D.s none))
    (D.return_orbits p g x tr arrows)

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/TriangleMix.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.TriangleAccount
-- import hoisted: import PolygonDissection.Research.RowGraph.DoubleCross
-- import hoisted: import PolygonDissection.Research.RowGraph.TreeCaps
-- import hoisted: import PolygonDissection.Research.RowGraph.RimVisits

/-! # How the two shores must communicate -/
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

local notation "R" => Side D.s
local notation "V" => D.branches U
variable (split : ∀ s : Side D.s, s ∈ splitSides D.s D.hs)

include split

theorem split_right : (N).AllSplit true := by
  intro i g k
  have hd : (N).join (i,true) = (i,true) := ((N).join_eq _).mpr g
  obtain ⟨s,h⟩ := D.port_rep p hd k
  have e : (N).next i = .inr (nearEnd D.s D.hs s false) := by
    rw [← show (D.rightPort s true).1 = i from congrArg Prod.fst h,D.wire_track]
    rfl
  rw [e,D.mark_right,start_end]
  exact (mem_links _ _).mp (D.right.first_links _ _ (mem_image_of_mem _ (split s)))

omit split in
/-- On separated rows, each vertex tree requiring a straight mark
on a shore with no corners of its own uses a different mark from
the first cut of any side of that shore. -/
theorem off_rim_cost (sep : (N).Separated) (S : Finset D.Cluster)
    (need : ∀ C ∈ S, D.disk C ∧ D.sCount C = 0 ∧
      ∃ x ∈ C.val, x ∈ D.marks ∧ D.side x = true) :
    S.card + (splitSides D.s D.hs).card ≤ (Tiling.marks D.s).card := by
  have get (C : ↥S) : ∃ i : Loose D.s,
      i.val ∈ leftover D.s D.hs ∧ D.cluster (D.site (.inr i,true)) = C.val := by
    obtain ⟨tr,n,x,m,a,k⟩ := need _ C.property
    obtain ⟨i,⟨h,rfl⟩,_⟩ := D.single_mark p _ a
    cases i with
    | inl i => exact Bool.noConfusion k
    | inr i =>
      refine ⟨i,mem_sdiff.mpr ⟨(mem_links _ _).mpr ((D.mark_right p i).mp h),?_⟩,
        (D.cluster_iff _ _).mpr m⟩
      intro hit
      obtain ⟨s,_,e⟩ := mem_image.mp hit
      have id : nearEnd D.s D.hs s false = i := Subtype.ext ((start_end _ _ _).trans e)
      subst i
      have tag := (D.tag_eq p _ _).mpr m
      apply Nat.ne_of_gt ((D.tree_shore p sep tr tag true).mp _) n
      change ((N).part ((N).block (D.rightPort s false).1)).Meets true
      rw [D.port_block]
      exact D.block_meets p _
  choose i hi f using get
  have le := Fintype.card_le_of_injective
    (fun C : ↥S => (⟨(i C).val,hi C⟩ : ↥(leftover D.s D.hs))) (by
      intro A B e
      apply Subtype.ext
      have t := congrArg Subtype.val e
      rw [← f A,← f B,show i A = i B from Subtype.ext t])
  rw [Fintype.card_coe,Fintype.card_coe] at le
  exact (Nat.add_le_add_right le _).trans_eq (D.right.leftover_count D.s D.hs)

include a b tri three in
theorem separated_branch (sep : (N).Separated) : (V).card ≤ 1 := by
  have c := D.off_rim_cost p sep V (fun C h => by
    obtain ⟨ne,tr⟩ := D.in_branches.mp h
    exact ⟨tr,D.off_triangle b tri ne,(D.branch_pair p a b three tri h).2.2⟩)
  rw [eq_univ_of_forall split,card_univ,← Nat.card_eq_fintype_card,
    D.right.side_count,← D.right_count,D.right_size b] at c
  have e := D.right.mark_bound D.s D.count₂
  omega

omit split

include b tri in
theorem triangle_crossings : (N).crossings ≤ D.r U ∧
    ((N).crossings = D.r U →
      ∀ c, 0 < ((N).record c).visits false → (D.tag p c = U ↔ ((N).record c).Mixed)) := by
  have e : D.crossing p U = (N).tally WalkData.crosses := by
    rw [← D.sum_clusters]
    exact (sum_eq_single_of_mem U (mem_univ _) (fun C _ ne =>
      Nat.eq_zero_of_not_pos fun h =>
        Nat.ne_of_gt (D.cross_corners p h).2 (D.off_triangle b tri ne))).symm
  have t : (N).tally WalkData.crosses = 2 * (N).crossings :=
    (D.sum_clusters p WalkData.crosses).symm.trans (D.mixed_cross p)
  obtain ⟨le,eq⟩ := (N).crossing_fibre (D.tag p) U e
  have f : fibre (D.tag p) (fun c => ((N).record c).visits false) U = 2 * D.r U :=
    D.site_visits p U false
  exact ⟨by omega,fun h => eq (by omega)⟩

include split
variable {α : ℝ} (o : (D.wiring p).Ordered α) (tight : (D.wiring p).TightRight)
include o tight

theorem left_mark {C} {x : D.V} (mem : x ∈ C.val) (m : x ∈ D.marks) (k : D.side x = false) :
    ∃ c, D.tag p c = C ∧ (N).district c ∈ (N).leftBlocks := by
  obtain ⟨i,⟨_,rfl⟩,_⟩ := D.single_mark p _ m
  refine ⟨(N).cut.cls (i,true),(D.tag_eq p _ _).mpr mem,?_⟩
  change (N).block i ∈ _
  by_contra n
  have h := (N).in_right.mpr (mt (N).in_left.mpr n)
  have t := ((N).right_end o (D.split_right p split) tight h).1
  exact Bool.noConfusion (t.symm.trans (((D.wire_kind p (i,true))).trans k))

include b tri in
theorem triangle_mixes (tr : D.disk U) : ¬(N).Separated := by
  intro sep
  have r : D.r U = 0 := Nat.eq_zero_of_not_pos fun h =>
    D.no_mixed_tree p sep (C := U) ⟨h,by omega⟩ tr
  obtain ⟨x,m,h,k⟩ := D.opposite_mark U true (D.right_turn b) r (by
    change (U.val ∩ D.hostSet true).card = 3 at tri
    unfold disk at tr
    rw [tri,tr]
    push_cast
    linarith [(Nat.cast_nonneg (α := ℝ) (D.eCount U))])
  obtain ⟨c,e,t⟩ := D.left_mark p split o tight (C := U) m h k
  exact Nat.ne_of_gt ((D.tree_shore p sep tr e false).mp ((N).in_left.mp t)) r

/-- A missed component supporting a closed circuit over the second
rim must have a straight mark there. An Euler characteristic of zero
forces a first-shore mark on that very component. -/
theorem left_loop {j} (t : Equiangular G j) (vis : D.Visible)
    (empty : ∀ C, ¬D.disk C → D.r C = 0 ∧ D.sCount C = 0 ∧ chi D.source C.val = 0) :
    0 < (N).leftReserve := by
  obtain ⟨c,nd⟩ := D.visible_class p vis
  obtain ⟨⟨i,u⟩,rfl⟩ := (N).cut.cls_onto c
  let C := D.tag p ((N).cut.cls (i,u))
  obtain ⟨r,s,z⟩ := empty C nd
  have cl := D.no_corners_closed p _ r s
  by_cases m : (N).block i ∈ (N).leftBlocks
  · exact (N).loop_district cl m
  have n := (N).in_right.mpr (mt (N).in_left.mpr m)
  have ne := ((N).is_closed _).mp cl (i,u) rfl
  have h := ((N).right_end o (D.split_right p split) tight n).2.2 u ne
  have mark : D.site (i,u) ∈ D.marks := by
    cases u
    · rw [← D.site_join p (i,false),Track.join,if_neg (mt ((N).join_eq _).mpr ne)]
      exact D.actual_mark p _ h
    exact D.actual_mark p _ h
  have pos : 0 < D.eCount C :=
    card_pos.mpr ⟨_,mem_inter.mpr ⟨(D.tag_eq p _ _).mp rfl,mark⟩⟩
  obtain ⟨x,hx,k,l⟩ := D.opposite_mark C true (D.right_turn t) r (by
    change (C.val ∩ D.hostSet true).card = 0 at s
    rw [s,z]
    simp [pos])
  obtain ⟨d,e,v⟩ := D.left_mark p split o tight (C := C) hx k l
  exact (N).loop_district (D.no_corners_closed p d (e.symm ▸ r) (e.symm ▸ s)) v

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/TwoContacts.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.ArcOwners
-- import hoisted: import PolygonDissection.Research.RowGraph.Strip

/-! # Both placements cannot have just two boundary changes -/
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

def normal (i : Fin 6) := V i + V (i+1)

theorem normal_sq (i : Fin 6) : dot (normal i) (normal i) = 3 := by
  have e := plus_one i
  have p := unit i
  have q := unit (i+1)
  simp only [normal,dot,Prod.fst_add,Prod.snd_add] at *
  linarith

theorem normal_opposite (i : Fin 6) : normal (i+3) = -normal i := by
  rw [normal,normal,show i+3+1 = i+1+3 by abel,minus,minus,neg_add]

theorem on_face {x : Plane} (m : x ∈ segment ℝ (V i) (V (i+1))) : dot (normal i) x = 3/2 := by
  obtain ⟨a,b,_,_,e,rfl⟩ := m
  have h : dot (normal i) (V i) = 3/2 ∧ dot (normal i) (V (i+1)) = 3/2 := by
    have f := plus_one i
    have p := unit i
    have q := unit (i+1)
    simp only [normal,dot,Prod.fst_add,Prod.snd_add] at *
    constructor <;> linarith
  rw [show dot (normal i) (a • V i + b • V (i+1)) =
      a * dot (normal i) (V i) + b * dot (normal i) (V (i+1)) by simp [dot];ring,h.1,h.2]
  linarith

theorem reached {R : Set Plane} (sub : R ⊆ hexagon)
    (meet : Contact R (V i) (V (i+1))) : ExposedTwice R (dot (normal i)) (3/2) := by
  obtain ⟨u,v,n,p,q,m,r⟩ := meet
  refine ⟨fun x hx => ?_,u,p,v,q,n,on_face m,on_face r⟩
  have neq : i ≠ i+1 := (show ∀ i : Fin 6, i ≠ i+1 by decide) i
  have h := adjacent_sum neq (sub hx)
  simp only [normal,dot,Prod.fst_add,Prod.snd_add] at h ⊢
  linarith

include D eq

theorem base_excludes (s : Base a (P k)) (h : Across (Q k) i) : False := by
  have p := transfer (f k) (D.move k) (reached (D.right.piece_subset k) h.1)
  have q := transfer (f k) (D.move k) (reached (D.right.piece_subset k) h.2)
  obtain ⟨v,m,fv⟩ := pull (f k) (normal i)
  rw [normal_opposite] at q
  have op (p : Plane) : dot (-normal i) p = -dot (normal i) p := by simp [dot];ring
  have h : (fun x => dot (normal i) ((f k).toEquiv x)) =
      fun x => dot v x + dot (normal i) ((f k).toEquiv 0) := funext fv
  have r : (fun x => dot (-normal i) ((f k).toEquiv x)) =
      fun x => -(dot v x + dot (normal i) ((f k).toEquiv 0)) := by
    funext x
    exact (op _).trans (congrArg Neg.neg (fv x))
  rw [h] at p
  rw [r] at q
  exact strip (D.left.piece_subset k) s (by linarith [area_limit eq]) v
    (m.trans (normal_sq i)) _ p q

include pos three in
theorem joint_gap : 5 ≤ (D.joints false).card + (D.joints true).card := by
  have l := (D.left.joint_lower (by omega)).trans_eq (D.contact_count false)
  have r := (D.right.joint_lower (by omega)).trans_eq (D.contact_count true)
  by_contra! h
  obtain ⟨_,_,s,g⟩ := shared D pos eq three (by omega) (by omega)
  exact base_excludes D eq s g

end
end PolygonDissection.Research.RowGraph.SquareHex
end

section
-- Source: PolygonDissection/Research/RowGraph/WholePairs.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.TreeCaps
-- import hoisted: import PolygonDissection.Research.RowGraph.TotalEstimate
-- import hoisted: import PolygonDissection.Research.RowGraph.WholeRow

/-! # A reversal on every unmarked pair induces an involution on the sides -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)

theorem gap_block {α : ℝ} (o : W.Ordered α) {B}
    (n : (W.part B).tally WalkData.marks = 0)
    {i} (e : W.block i = B) :
    W.next i = i ∧ ∀ b, W.join (i,b) = (i,b) := by
  have all (j) (h : W.block j = W.block i) : ¬W.mark j := by
    have z := (W.part B).total_marks
    change (W.part B).tally WalkData.marks = _ at z
    have m := sum_eq_zero_iff.mp (z.symm.trans n) ⟨j,h.trans e⟩ (mem_univ _)
    intro t
    have hit := ((W.embedding B).mark ⟨j,h.trans e⟩).mp t
    simp only [if_pos hit] at m
    contradiction
  obtain ⟨g,k,_⟩ := W.unmarked o all
  refine ⟨k,fun b => (W.join_eq _).mpr ?_⟩
  cases b
  · simpa only [Track.node,Bool.false_eq_true,if_false,W.next.symm_apply_eq.mpr k.symm] using g
  exact g

end Wiring

end
end PolygonDissection.Research.RowGraph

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

variable {α : ℝ} (o : (D.wiring p).Ordered α)
include o

theorem right_single {s} (q : ((N).part (D.rightBlock p s)).tally WalkData.marks = 0) :
    (D.rightPort s false).1 = (D.rightPort s true).1 := by
  have e := ((N).gap_block o q (D.port_block p s true)).1
  rw [D.wire_track] at e
  exact e

variable (bounds : ∀ j, ((D.wiring p).part j).Bounds)
    (no : ∀ s t, (D.wiring p).move (D.rightPort s false) ≠ D.rightPort t false)
include bounds no

theorem reverse_port {s} (q : ((N).part (D.rightBlock p s)).tally WalkData.marks = 0) :
    ∃ t, D.rightBlock p t = D.rightBlock p s ∧ t ≠ s ∧
      (N).move (D.rightPort s false) = D.rightPort t true ∧
      (N).move (D.rightPort t false) = D.rightPort s true := by
  let i := (D.rightPort s false).1
  let d := (N).move (D.rightPort s false)
  have key : (N).block d.1 = D.rightBlock p s :=
    ((N).block_move _).trans (D.port_block p s false)
  have fixed : (N).join d = d := ((N).gap_block o q key).2 d.2
  have right : (N).kind d.1 = true := by
    cases e : (N).kind d.1
    · have l := (bounds _).mixing ⟨((N).meets_iff _ false).mpr ⟨d,key,fixed,e⟩,D.block_meets p s⟩
      omega
    rfl
  obtain ⟨t,et⟩ := D.port_rep p fixed right
  have bit : d.2 = true := by
    cases b : d.2
    · rw [b] at et
      exact (no s t et.symm).elim
    rfl
  rw [bit] at et
  have m := (D.port_block p t true).symm.trans ((congrArg (fun z => (N).block z.1) et).trans key)
  have n : t ≠ s := by
    rintro rfl
    exact (N).swap_ne i ((congrArg Prod.fst et.symm).trans (D.right_single p o q).symm)
  refine ⟨t,m,n,et.symm,?_⟩
  have flip : (N).flip i = true := by
    change xor false ((N).flip i) = true at bit
    simpa using bit
  have sw : (N).swap i = (D.rightPort t false).1 :=
    (congrArg Prod.fst et.symm).trans (D.right_single p o (s := t) (by rw [m];exact q)).symm
  change ((N).swap (D.rightPort t false).1,xor false ((N).flip (D.rightPort t false).1)) =
    ((D.rightPort s true).1,true)
  rw [← sw,(N).swap_inv i,(N).flip_swap,flip,← D.right_single p o q]
  rfl

/-- On the two exceptional rows the side permutation is fixed.
All other values come with actual paths and an actual inverse. -/
theorem side_pairing {x y : R}
    (sing : ∀ s, s = x ∨ s = y → ((N).part (D.rightBlock p s)).sides true = 1)
    (q : ∀ s, s ≠ x → s ≠ y → ((N).part (D.rightBlock p s)).tally WalkData.marks = 0) :
    ∃ P : Equiv.Perm R, Function.Involutive P ∧ (∀ s, P s = s ↔ s = x ∨ s = y) ∧
      ∀ s, s ≠ x → s ≠ y → (N).move (D.rightPort s false) = D.rightPort (P s) true := by
  have e (s) : ∃ t, (s = x ∨ s = y → t = s) ∧
      (s ≠ x → s ≠ y → D.rightBlock p t = D.rightBlock p s ∧ t ≠ s ∧
        (N).move (D.rightPort s false) = D.rightPort t true ∧
        (N).move (D.rightPort t false) = D.rightPort s true) := by
    by_cases b : s = x ∨ s = y
    · exact ⟨s,fun _ => rfl,fun l r => (b.elim l r).elim⟩
    push_neg at b
    obtain ⟨t,z⟩ := D.reverse_port p o bounds no (q s b.1 b.2)
    exact ⟨t,fun h => (h.elim b.1 b.2).elim,fun _ _ => z⟩
  choose f' fixed matched using e
  have inj (s t) (eq : D.rightPort s true = D.rightPort t true) : s = t :=
    D.end₂_inj (congrArg D.site eq)
  have inv : Function.Involutive f' := by
    intro s
    by_cases b : s = x ∨ s = y
    · rw [fixed s b,fixed s b]
    push_neg at b
    have a := matched s b.1 b.2
    by_cases u : f' s = x ∨ f' s = y
    · exact (a.2.1 ((D.one_right p (sing _ u)).unique
        (show D.rightBlock p (f' s) = D.rightBlock p (f' s) from rfl) a.1.symm)).elim
    push_neg at u
    exact inj _ _ ((matched _ u.1 u.2).2.2.1.symm.trans a.2.2.2)
  refine ⟨⟨f',f',inv,inv⟩,inv,fun s => ⟨?_,fixed s⟩,fun s l r => (matched s l r).2.2.1⟩
  intro z
  by_contra! h
  exact (matched s h.1 h.2).2.1 z

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/Arrival.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Arrow

/-! # Two displaced pairs force a local collision

Both pictures use a single line parameter and the same target
point. All coordinates are affine. Only the inequalities 2 < a < 3
are needed for the collision.
-/
namespace PolygonDissection.Research.RowGraph.Hex
open ProblemStatement ProblemNormalization RegularHull TargetAcuteCone TargetCornerGeometry
open LeafRigidCorners LeafTrueEdges
open scoped Classical Real BigOperators
noncomputable section
variable {a : ℝ} {x y z : Plane}
local notation "T" => TargetCornerOwnership.corner

variable {K : Type*} [Fintype K] {P Q : K → Set Plane} {f : K → RigidMotion}
    (D : Diagram (triangle a) hexagon P Q f) (pos : 0 < a) (eq : a^2 = 6)

variable {k : K} {i j : Fin 6} {t : Fin 3}
open Set
variable {u v : Fin 3}

/-- From the displaced bend one can always aim at the point one unit
from the other apex. In the parallel case the two open edges share
their intersection midpoint. -/
theorem hit_base (nz : a ≠ 0) (x y z : Plane) :
    arm a z x = arm a x z + (a-2) • (bend a x y z - arm a x y) := by
  ext <;> simp [arm,bend,mix] <;> field_simp <;> ring

/-- For two arrows pointing to the same apex the two edge
parameters sum to the side length minus one. -/
theorem opposed (nz : a ≠ 0) (x y z : Plane) (r : ℝ) :
    AffineMap.lineMap (arm a x y) (bend a x y z) r =
    AffineMap.lineMap (arm a z y) (bend a z y x) (a-1-r) := by
  ext <;> simp [AffineMap.lineMap_apply_module,arm,bend,mix] <;> field_simp <;> ring

theorem arrival_eq (h : a ≠ 0) (x y z : Plane) :
    bend a z y x = AffineMap.lineMap (arm a x y) (bend a x y z) (a-2) := by
  rw [opposed h,show a-1-(a-2) = 1 by ring,AffineMap.lineMap_apply_one]

/-- The only two relative orientations give either two simultaneous
approaches to open interiors or penetration by a true edge. -/
theorem collision {P Q : Set Plane} (s : SimplePolygon Q)
    (dis : Disjoint (interior P) (interior Q))
    (lo : 2 < a) (hi : a < 3)
    (one : Arrow a P t u v)
    (two : Arrow a Q v u t ∨ Arrow a Q v t u) : False := by
  let x := T a t
  let y := T a u
  let z := T a v
  have nz : a ≠ 0 := by linarith
  have enter (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
      Enters P (AffineMap.lineMap (arm a x y) (bend a x y z) r) (arm a z x) := by
    rw [hit_base nz x y z]
    apply one.2.2
    rw [openSegment_eq_image_lineMap]
    exact ⟨r,hr,rfl⟩
  rcases two with ⟨_,_,e⟩|⟨_,bc,_⟩
  · let r := (a-1)/2
    have hr : r ∈ Ioo (0:ℝ) 1 := by constructor <;> unfold r <;> linarith
    have q : Enters Q (AffineMap.lineMap (arm a z y) (bend a z y x) r) (arm a z x) := by
      have m : AffineMap.lineMap (arm a z y) (bend a z y x) r ∈
          openSegment ℝ (arm a z y) (bend a z y x) := by
        rw [openSegment_eq_image_lineMap]; exact ⟨r,hr,rfl⟩
      simpa only [zero_smul,add_zero] using e _ m 0
    have p := enter r hr
    rw [opposed nz,show a-1-r = r by unfold r; ring] at p
    exact p.separate q dis
  have p := enter (a-2) (by constructor <;> linarith)
  rw [← arrival_eq nz,bend_swap] at p
  have n := dis.closure_right isOpen_interior
  rw [Secant.simple_regular _ s] at n
  apply p.avoids n
  rw [segment_symm]
  exact bc.2.2.2.1.trans s.1.isClosed.frontier_subset

include D pos eq

theorem arrow_collision {b : K} (ne : k ≠ b)
    (a₁ : Arrow a (P k) t u v)
    (a₂ : Arrow a (P b) v u t ∨ Arrow a (P b) v t u) : False :=
  collision (D.left.pieces _) (D.left.disjoint ne) (by nlinarith) (by nlinarith) a₁ a₂

end
end PolygonDissection.Research.RowGraph.Hex
end

section
-- Source: PolygonDissection/Research/RowGraph/SeparatedHex.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.TwoContacts
-- import hoisted: import PolygonDissection.Research.RowGraph.ContactBudget
-- import hoisted: import PolygonDissection.Research.RowGraph.SideSites

/-! # The unmarked hexagon tree if the two rims do not communicate -/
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

open CornerDeletion LeafComponentBalance LeafPairTransport
local notation "N" => D.wiring pos
variable (sep : (D.wiring pos).Separated)

include D pos eq three

omit three in
theorem open_only (k : Bool) (two : (D.joints k).card = 2) : D.joints k ⊆ D.marks := by
  intro x hx
  obtain ⟨b,m⟩ := (D.mem_joints x k).mp hx
  cases k
  · obtain ⟨E⟩ := square_index D pos
    apply (D.mark₁ x b).mpr
    change Joint (square a) P (D.point x) at m
    exact D.left.exterior_mark _ m.1 (D.active₁ x b) (D.left.no_corner_joint _ E
      (two_square D eq E two).2 _ m)
  obtain ⟨E⟩ := hexagon_index D
  apply (D.mark₂ x b).mpr
  change Joint hexagon Q (D.point x) at m
  exact D.right.exterior_mark _ m.1 (D.active₂ x b) (D.right.no_corner_joint _ E
    (two_hex D eq E two).2 _ m)

include sep
theorem must_mix : ∃ C, D.mixed C := by
  by_contra! pure
  have e := joint_gap D pos eq three
  have l := D.no_pure_excess (square_regular pos).2.2.toEquiangular hexagon_regular.2.2.toEquiangular three pos sep pure false
    ((D.right.joint_lower (by omega)).trans_eq (D.contact_count true)) (open_only D pos eq true)
  have r := D.no_pure_excess (square_regular pos).2.2.toEquiangular hexagon_regular.2.2.toEquiangular three pos sep pure true
    ((D.left.joint_lower (by omega)).trans_eq (D.contact_count false)) (open_only D pos eq false)
  omega

variable {C : D.Cluster} (mix : D.mixed C)
include mix
omit eq in
theorem elsewhere {B : D.Cluster} (n : B ≠ C) : D.allowance B = 0 :=
  D.exhausted (square_regular pos).2.2.toEquiangular hexagon_regular.2.2.toEquiangular three (D.mixed_spent (square_regular pos).2.2.toEquiangular hexagon_regular.2.2.toEquiangular three pos sep mix).1 n

omit eq in
theorem only_joint {x k} (m : x ∈ D.joints k) : D.cluster x = C := by
  by_contra n
  have z := elsewhere D pos three sep mix n
  have h := D.spent_no_joint (square_regular pos).2.2.toEquiangular hexagon_regular.2.2.toEquiangular three pos sep (D.unspent (square_regular pos).2.2.toEquiangular hexagon_regular.2.2.toEquiangular z).1 z k
  exact Nat.ne_of_gt (card_pos.mpr ⟨x,mem_inter.mpr ⟨(D.cluster_iff _ _).mp rfl,m⟩⟩) h

theorem one_seam {x} (m : x ∈ D.marks) (e : D.cluster x = C) : x ∈ D.joints false := by
  have h := (D.mixed_spent (square_regular pos).2.2.toEquiangular hexagon_regular.2.2.toEquiangular three pos sep mix).2.2.1
  obtain ⟨s,t⟩ := card_pos.mp (square_mark D pos eq three)
  have j := D.mid₁_mem t
  have u := only_joint D pos three sep mix j.2
  have same := card_le_one.mp (show (C.val ∩ D.marks).card ≤ 1 from h)
    x (mem_inter.mpr ⟨(D.cluster_iff _ _).mp e,m⟩) _
    (mem_inter.mpr ⟨(D.cluster_iff _ _).mp u,j.1⟩)
  exact same.symm ▸ j.2

omit eq in
theorem unmarked_tree : ∃ B, D.disk B ∧ D.r B = 0 ∧ D.sCount B = 3 ∧ D.eCount B = 0 := by
  have u := (D.mixed_spent (square_regular pos).2.2.toEquiangular hexagon_regular.2.2.toEquiangular three pos sep mix).2.1
  have total := D.triple_count (square_regular pos).2.2.toEquiangular hexagon_regular.2.2.toEquiangular
  have sq := sum_erase_add _ D.hexTriples (mem_univ C)
  rw [total,u] at sq
  obtain ⟨B,hb,e⟩ : ∃ B ∈ univ.erase C, D.hexTriples B ≠ 0 := by
    by_contra! no
    have t := sum_eq_zero no
    omega
  have z := elsewhere D pos three sep mix (mem_erase.mp hb).1
  obtain ⟨p,t,g,_⟩ := D.unspent (square_regular pos).2.2.toEquiangular hexagon_regular.2.2.toEquiangular z
  have h : 0 < D.sCount B := by have := D.units46 (square_regular pos).2.2.toEquiangular hexagon_regular.2.2.toEquiangular B; omega
  unfold Diagram.mixed at p
  exact ⟨B,t (show 0 < D.r B + D.sCount B by omega),by omega,(g h).2,(g h).1⟩

theorem marks_reach_square {i} (m : (N).mark i) :
    ((N).part ((N).block i)).Meets false := by
  let c := (N).cut.cls (i,true)
  let B := D.tag pos c
  have mem : D.site (i,true) ∈ B.val := (D.tag_eq pos _ B).mp rfl
  have mark := D.actual_mark pos i m
  by_cases n : B = C
  · obtain ⟨d,v,k,w⟩ := D.joint_block pos m (one_seam D pos eq three sep mix mark
      (((D.cluster_iff _ _).mpr mem).trans n))
    exact ((N).meets_iff _ _).mpr ⟨d,k,v,w⟩
  have z := elsewhere D pos three sep mix n
  obtain ⟨_,tree,u,_⟩ := D.unspent (square_regular pos).2.2.toEquiangular
    hexagon_regular.2.2.toEquiangular z
  have h : 0 < D.eCount B := card_pos.mpr ⟨_,mem_inter.mpr ⟨mem,mark⟩⟩
  have zero := D.units46 (square_regular pos).2.2.toEquiangular hexagon_regular.2.2.toEquiangular B
  have l := D.chi_le B
  have s : D.sCount B = 0 := Nat.eq_zero_of_not_pos (fun e => (Nat.ne_of_gt h) (u e).1)
  have r : 0 < D.r B := by
    have a : D.allowance B = 0 := z
    have q := D.disk_corners B
    unfold Diagram.disk at q
    omega
  exact (D.tree_shore pos sep (tree (show 0 < D.r B + D.sCount B by omega)) (c := c)
    rfl false).mpr r

end
end PolygonDissection.Research.RowGraph.SquareHex
end

section
-- Source: PolygonDissection/Research/RowGraph/SixSides.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.WholePairs
-- import hoisted: import PolygonDissection.Research.RowGraph.RimSign

/-! # An odd turn on six sides forces a pair of starts -/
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

open Equiv Equiv.Perm

variable (six : Fintype.card (Side D.s) = 6)
variable (trees : ∀ C, 0 < D.sCount C → D.disk C ∧ D.sCount C = 3)

include six trees

theorem six_parity {x y : R} (ne : x ≠ y) (g : Perm R) (inv : Function.Involutive g)
    (fixed : ∀ z, g z = z ↔ z = x ∨ z = y)
    (path : ∀ s, s ≠ x →
      (N).cut.cls (D.rightPort s false) = (N).cut.cls (D.rightPort (g s) true)) : False := by
  have c := constant_fibre D.rightColour 3 (fun s => (D.colours s).trans ((trees _
    (card_pos.mpr ⟨_,mem_inter.mpr ⟨(D.cluster_iff _ _).mp rfl,D.end₂_mem s false⟩⟩)).2))
  have signs := D.rim_sign p g x (fun j m => (trees j m).1) path
  have h : g.supportᶜ = {x,y} := by
    ext z
    simp only [mem_compl,mem_support,not_not,mem_insert,mem_singleton,fixed]
  have n := congrArg card h
  rw [card_compl,card_pair ne] at n
  rw [sign_pairing g inv,show g.support.card = 4 by omega,
    show (univ.image D.rightColour).card = 2 by omega] at signs
  exact (by decide : (-1 : ℤˣ) ^ (4 / (2:ℕ)) ≠ (-1) ^ (2 + (1:ℕ))) signs

variable {α : ℝ} (o : (D.wiring p).Ordered α) (bounds : ∀ j, ((D.wiring p).part j).Bounds)
include o bounds

/-- The path preserving start order occurs among pairs of whole
hexagon edges. No path through the other rim has to be traced. -/
theorem six_same_start {f g : (N).Block} (diff : f ≠ g) (pure : ¬ ((N).part g).Meets false)
    (lf : ((N).part f).sides true = 1) (lg : ((N).part g).sides true = 1)
    (rest : ∀ t, t ≠ f → t ≠ g → ((N).part t).Meets true → ((N).part t).tally WalkData.marks = 0) :
    ∃ s t, (N).move (D.rightPort s false) = D.rightPort t false := by
  by_contra! no
  obtain ⟨x,hx,ux⟩ := D.one_right p lf
  obtain ⟨y,hy,uy⟩ := D.one_right p lg
  have ne : x ≠ y := by rintro rfl;exact diff (hx.symm.trans hy)
  have sing (s) (u : s = x ∨ s = y) : ((N).part (D.rightBlock p s)).sides true = 1 := by
    rcases u with rfl|rfl
    · rw [hx];exact lf
    rw [hy];exact lg
  have q (s) (u : s ≠ x) (v : s ≠ y) :=
    rest _ (fun a => u (ux _ a)) (fun b => v (uy _ b)) (D.block_meets p s)
  obtain ⟨π₀,inv,fixed,edge⟩ := D.side_pairing p o bounds no sing q
  apply D.six_parity p six trees ne π₀ inv fixed
  intro s sx
  by_cases sy : s = y
  · rw [(fixed s).mpr (.inr sy),sy]
    exact D.path_right p (sing y (.inr rfl)) (by rw [hy];exact pure)
  rw [← edge s sx sy]
  exact ((N).cut.cls_move _).symm

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/TriangleEquality.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.TriangleMix

/-! # The two budgets force equality on every row meeting the square -/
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

local notation "R" => Side D.s
local notation "V" => D.branches U
variable (split : ∀ s : Side D.s, s ∈ splitSides D.s D.hs)

variable {α : ℝ} (o : (D.wiring p).Ordered α) (bounds : ∀ b, ((D.wiring p).part b).Bounds)

include b in
theorem triangle_sides : (N).sides true = 3 := by
  rw [Wiring.sides,D.tally_visits]
  change 2 * D.rightSet.card / 2 = 3
  rw [D.right_size b]

include a b tri three split o bounds

theorem triangle_tight :
    (N).TightRight ∧ D.disk U ∧ (∀ C, ¬D.disk C → chi D.source C.val = 0) ∧
    (N).oddEnds false + (N).leftReserve + (N).taxes ≤ 2 * (V).card ∧
    ((N).oddEnds false + (N).leftReserve + (N).taxes = 2 * (V).card →
      ∀ B ∈ (N).leftBlocks, ((N).part B).OneSided) := by
  have sp := D.split_right p split
  obtain ⟨par,up,all⟩ := D.branch_marks a b three U
  have v := (D.branch_size a b tri).1
  have y := D.branch_bound p a b three tri
  have z := (N).even_excess bounds
  obtain ⟨lo,eq⟩ := (N).left_account o sp bounds
  rw [Wiring.paysLeft,D.triangle_sides p b,D.tally_marks] at lo eq
  have many (two : (V).card = 2) : 1 ≤ (N).taxes := by
    have n : ¬ (N).Separated := fun s => by
      have := D.separated_branch p a b three tri split s
      omega
    have m := (N).total_mix bounds n
    have x := (D.triangle_crossings p b tri).1
    have e := (D.triangle_cluster a b).2 U
    omega
  have zero : (N).rightExcess = 0 := by omega
  obtain ⟨t,j⟩ := all (by omega)
  exact ⟨(N).exact_right o sp zero,t,j,by omega,fun e => eq (by omega)⟩

/-- Necessary equalities in the two simultaneous partitions of the
same ports. They are consequences of the dissection, including
visibility, and are not part of the input to the final theorem. -/
structure TriangleEquality (T : D.Cluster) : Prop where
  tree : D.disk T
  right : (D.wiring p).TightRight
  mix : ¬(D.wiring p).Separated
  price : (D.wiring p).taxes + D.squarePairs T = 1
  circuits : (D.wiring p).leftReserve ≤ 1
  paid : ∀ B ∈ (D.wiring p).leftBlocks, ((D.wiring p).part B).OneSided
  odd : (D.wiring p).rightOdd % 2 = 1
  returns : (D.wiring p).oddEnds false + D.squarePairs T = (D.wiring p).leftReserve + 1

theorem triangle_equality (vis : D.Visible) : D.TriangleEquality p U := by
  obtain ⟨tight,tr,rank,cost,eq⟩ := D.triangle_tight p a b three tri split o bounds
  have mix := D.triangle_mixes p b tri split o tight tr
  have m := (N).total_mix bounds mix
  have x := (D.triangle_crossings p b tri).1
  have u := (D.triangle_cluster a b).2 U
  obtain ⟨le,full⟩ := D.branch_size a b tri
  have y := D.branch_bound p a b three tri
  have c (e : (V).card + D.squarePairs U = 2) : 0 < (N).leftReserve :=
    D.left_loop p split o tight b vis (fun C nd => by
      have ne : C ≠ U := fun l => nd (l.symm ▸ tr)
      exact ⟨full e C ne nd,D.off_triangle b tri ne,rank C nd⟩)
  have paid := eq (by omega)
  have small : (N).leftReserve ≤ 1 := by omega
  have par := D.branch_parity p a b tri tr (by omega)
  have odd := (N).odd_reserve small
  exact ⟨tr,tight,mix,by omega,small,paid,by omega,by omega⟩

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/TriangleTurn.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.ThreeElements
-- import hoisted: import PolygonDissection.Research.RowGraph.SelfReturns
-- import hoisted: import PolygonDissection.Research.RowGraph.RimSign
-- import hoisted: import PolygonDissection.Research.RowGraph.OneSeam

/-! # Order of returns on the three sides of a triangle -/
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

variable (b : Equiangular G 3) {U : D.Cluster} (tri : D.sCount U = 3) (tr : D.disk U)
local notation "P₂" => D.rightPort
local notation "path" => Cut.cls (Wiring.cut (D.wiring p))

include b tri

theorem tip_colour (s : R) (t : Bool) : D.cluster (D.end₂ s t) = U := by
  have h : U.val ∩ D.rightSet = D.rightSet :=
    eq_of_subset_of_card_le inter_subset_right (le_of_eq ((D.right_size b).trans tri.symm))
  exact (D.cluster_iff _ _).mpr
    (mem_inter.mp (show D.end₂ s t ∈ U.val ∩ D.rightSet by rw [h];exact D.end₂_mem s t)).1

include tr

/-- Completing a nontrivial return would give a transposition.
A single tree has even return sign. -/
theorem third_return {u s t : R}
    (one : path (P₂ u false) = path (P₂ u true))
    (ret : path (P₂ s false) = path (P₂ t true)) : s = t := by
  have pair (d) (h : (N).join d = d) :
      path (P₂ u false) = path d ↔ D.site d = if d.2 then D.end₂ u true else D.end₂ u false :=
    D.cap_test p (D.port_fixed p u false) (D.port_fixed p u true) rfl rfl one d h
  by_contra st
  have su : s ≠ u := by
    rintro rfl
    exact st (D.end₂_inj (s := t) (t := s) (b := true) ((pair _ (D.port_fixed p t true)).mp ret)).symm
  have tu : t ≠ u := by
    rintro rfl
    exact st (D.end₂_inj (s := s) (t := t) (b := false) ((pair _ (D.port_fixed p s false)).mp
      (one.trans ret.symm)))
  have size : Fintype.card R = 3 := by
    rw [← Nat.card_eq_fintype_card,D.right.side_count,← D.right_count,D.right_size b]
  have trees (C : D.Cluster) (h : 0 < D.sCount C) : D.disk C := by
    obtain ⟨v,m⟩ := card_pos.mp h
    obtain ⟨w,rfl⟩ := D.end₂_all (mem_inter.mp m).2 false
    rw [← (D.cluster_iff _ _).mpr (mem_inter.mp m).1,D.tip_colour b tri w false]
    exact tr
  have count : (univ.image D.rightColour).card = 1 := by
    rw [show D.rightColour = fun _ => U from funext fun v => D.tip_colour b tri v false,
      image_const (univ_nonempty_iff.mpr ⟨s⟩),card_singleton]
  have all := three_exhaust size st su tu
  have signs := D.rim_sign p (Equiv.swap s t) t trees (by
    intro z ne
    rcases all z with rfl|rfl|rfl
    · rw [Equiv.swap_apply_left]
      exact ret
    · exact (ne rfl).elim
    rw [Equiv.swap_apply_of_ne_of_ne su.symm tu.symm]
    exact one)
  rw [count,Equiv.Perm.sign_swap st] at signs
  exact (by decide : (-1 : ℤˣ) ≠ (-1) ^ (1 + (1:ℕ))) signs

theorem triangle_returns {u}
    (one : path (P₂ u false) = path (P₂ u true)) (no : ¬ (N).SameOrder true) :
    (N).SelfReturns true := by
  have opp (s t) (h : path (P₂ s false) = path (P₂ t true)) :
      (N).node (P₂ s false) = (N).node (P₂ t true) := by
    have r := D.third_return p b tri tr one h
    subst t
    change (N).next.symm (P₂ s false).1 = (P₂ s true).1
    apply (N).next.symm_apply_eq.mpr
    rw [D.wire_track]
    rfl
  intro d e f g v w h
  by_cases eq : e = d
  · rw [eq]
  have ne : d.2 ≠ e.2 := by
    obtain ⟨i,a⟩ := d
    obtain ⟨j,c⟩ := e
    rintro (a' : a = c)
    subst c
    exact no ⟨_,_,_,v,w,⟨a,f⟩,⟨a,g⟩,.inr ⟨f,g,eq,h⟩⟩
  obtain ⟨s,m⟩ := D.port_rep p f v
  obtain ⟨t,n⟩ := D.port_rep p g w
  have hb := Bool.eq_not_of_ne (Ne.symm ne)
  rw [hb] at n
  cases bd : d.2 <;> rw [bd] at n m <;> rw [← n,← m] at h ⊢
  · exact opp s t h
  exact (opp t s h.symm).symm

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/TriangleRim.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.RowGraph.TriangleTurn
-- import hoisted: import PolygonDissection.Research.RowGraph.TriangleEquality

/-! # The crossing block cannot close up on two corners -/
namespace PolygonDissection.Research.RowGraph.Diagram
open ProblemStatement CornerDeletion LeafComponentBalance Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane}
    {f : K → RigidMotion} (D : Diagram H G P Q f)

open Tiling EndpointGeometry LeafVDComponent

variable {L : ℝ} (p : 0 < L)
local notation "N" => D.wiring p

variable (a : Equiangular H 4) (b : Equiangular G 3)
    {U : D.Cluster} (tri : D.sCount U = 3)

variable (split : ∀ s : Side D.s, s ∈ splitSides D.s D.hs)

variable {α : ℝ} (o : (D.wiring p).Ordered α) (bounds : ∀ b, ((D.wiring p).part b).Bounds)

local notation "S" => Side D.t
local notation "I" => nearEnd D.t D.ht
/-- A nonempty set of corners closed under exterior succession
contains the entire rim, for any simple host. -/
theorem full_rim {C : D.Cluster} (pos : 0 < D.r C)
    (closed : ∀ s : S, D.cluster (D.end₁ s true) = C → D.cluster (D.end₁ s false) = C) :
    D.r C = D.leftSet.card := by
  obtain ⟨x,m⟩ := card_pos.mp pos
  obtain ⟨s,rfl⟩ := D.end₁_all (mem_inter.mp m).2 true
  suffices D.leftSet ⊆ C.val by rw [r,inter_eq_right.mpr this]
  intro y hy
  obtain ⟨t,rfl⟩ := D.end₁_all hy true
  apply (D.cluster_iff _ _).mp
  refine face_induction D.t none (p := fun u => D.cluster (D.end₁ u true) = C)
    ?_ (s := s) ((D.cluster_iff _ _).mpr (mem_inter.mp m).1) t
  intro u h
  rw [D.end₁_step,closed u h]

/-- The two ports of a side always belong to the same row block.
If every first-shore endpoint of one vertex component lies in one
block and conversely, this forces closure under the rim successor. -/
theorem closed_rim {C : D.Cluster} {B : (N).Block}
    (h : ∀ c, 0 < ((N).record c).visits false → (D.tag p c = C ↔ (N).district c = B)) :
    ∀ s : S, D.cluster (D.end₁ s true) = C → D.cluster (D.end₁ s false) = C := by
  intro s
  let i (k) : D.Intervals := .inl (I s k)
  have t (k) : D.cluster (D.end₁ s k) = C ↔ (N).block (i k) = B := by
    apply h ((N).cut.cls (i k,k))
    refine ((N).visit_iff _ _).mpr ⟨_,rfl,?_,by rw [D.wire_kind]; rfl⟩
    apply (D.fix₁ _ _ _).mpr
    cases k
    · exact (join_fixed_other _ _ _).mpr (missing_gap _ _ s)
    exact (join_fixed _ _ _).mpr (missing_gap _ _ s)
  have step : (N).next (i true) = i false := by rw [D.wire_track]; rfl
  rw [t,t,← step,Wiring.block_next]
  exact id

include a b tri split o bounds

/-- The budgets and parity force at least one passage between
exposed triangle intervals in the same order. -/
theorem same_order (irr : Irrational α) (E : D.TriangleEquality p U) : (N).SameOrder true := by
  by_contra no
  have sp := D.split_right p split
  have size := D.triangle_sides p b
  obtain ⟨B,m,t,rest⟩ := (N).right_singleton o sp bounds E.right E.mix size E.odd no
  obtain ⟨u,e,_⟩ := D.one_right p t
  have one := D.path_right p (s := u) (by rw [e,t]) (by rw [e];exact (N).in_right.mp m)
  have ret := D.triangle_returns p b tri E.tree one no
  have l := (N).return_cost bounds o irr ret E.paid
  have erase : (N).leftBlocks = univ.erase B := by
    ext j
    rw [mem_erase,and_iff_left (mem_univ _)]
    exact ⟨fun z q => (N).in_right.mp m ((N).in_left.mp (q ▸ z)),rest j⟩
  have q := sum_erase_add _ (fun j => ((N).part j).sides true) (mem_univ B)
  try dsimp only at q
  rw [← erase,t,(N).sum_sides bounds,size] at q
  obtain ⟨x,closed⟩ := D.triangle_crossings p b tri
  have u' := (D.triangle_cluster a b).2 U
  have price := E.price
  have eq : (N).crossings = 2 := by omega
  have r : D.r U = 2 := by omega
  have s := E.returns
  have c := E.circuits
  obtain ⟨j,hj⟩ := (N).double_cross bounds o irr ret E.paid eq c (by omega)
  have h := D.closed_rim p (C := U) (B := j) (fun i v =>
    (closed (eq.trans r.symm) i v).trans (hj i v).symm)
  have := (D.full_rim (by omega : 0 < D.r U) h).trans (D.left_size a)
  omega

end
end PolygonDissection.Research.RowGraph.Diagram
end

section
-- Source: PolygonDissection/Research/RowGraph/UniquePair.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.ThreeElements
-- import hoisted: import PolygonDissection.Research.RowGraph.Arrival

/-! # Only one piece owns more than one whole hexagon side -/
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
open ProblemNormalization
variable {u v : Fin 3}

theorem same_segment_end {R : Set Plane} {p q : Plane} (e : trueEdge R x p)
    (d : trueEdge R x q) (m : p ∈ segment ℝ x y) (r : q ∈ segment ℝ x y) : p = q := by
  rw [segment_eq_image_lineMap] at m r
  obtain ⟨a,ha,rfl⟩ := m
  obtain ⟨b,hb,rfl⟩ := r
  rcases wbtw_or_wbtw_smul_vadd_of_nonneg x (y -ᵥ x) ha.1 hb.1 with h|h
  · exact (d.2.2.2.2 _ h.mem_segment e.2.2.1).resolve_left e.1.symm
  exact ((e.2.2.2.2 _ h.mem_segment d.2.2.1).resolve_left d.1.symm).symm

theorem arm_in (h : 1 ≤ a) (x y : Plane) : arm a x y ∈ segment ℝ x y := by
  rw [arm,mix_eq_smul]
  exact ⟨_,_,sub_nonneg.mpr (inv_le_one_of_one_le₀ h),
    inv_nonneg.mpr (by linarith),by ring,rfl⟩

theorem reindex {p q r i j : Fin 3} (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (pi : p ≠ i) (pj : p ≠ j) (ij : i ≠ j) :
    (i = q ∧ j = r) ∨ (i = r ∧ j = q) := by
  rcases (three_exhaust (Fintype.card_fin 3) pq pr qr i).resolve_left pi.symm with h|h
  · exact .inl ⟨h,((three_exhaust (Fintype.card_fin 3) pq pr qr j).resolve_left pj.symm).resolve_left
      (fun e => ij (h.trans e.symm))⟩
  exact .inr ⟨h,((three_exhaust (Fintype.card_fin 3) pq pr qr j).resolve_left pj.symm).resolve_right
    (fun e => ij (h.trans e.symm))⟩

include D pos eq three
theorem not_mutual {b : K} (ne : t ≠ u)
    (e : trueEdge (P k) (T a t) (arm a (T a t) (T a u)))
    (d : trueEdge (P b) (T a u) (arm a (T a u) (T a t))) : False := by
  have reg := (triangle_regular pos).2.2
  have sm := small D eq
  have h := between_corners pos ne
  obtain ⟨p,q,r,_,m,f,g⟩ := D.left.arms D.t reg three sm D.count₁ h
  have hk := D.left.unsplit D.t reg three sm h.2.1 (ends (D.left.pieces k) e).1
    (ends (D.left.pieces p) f).1
  have hb := D.left.unsplit D.t reg three sm h.2.2.1 (ends (D.left.pieces b) d).1
    (ends (D.left.pieces q) g).2
  subst p q
  have lo : 1 ≤ a := by nlinarith
  have c := (same_segment_end e f (arm_in lo _ _) m).trans
    (same_segment_end d (RegularHull.reverse g) (arm_in lo _ _) (by rwa [segment_symm])).symm
  have l := congrArg (fun z => sqDist z (T a t)) c
  dsimp only [arm] at l
  rw [sqDist_mix_left,sqDist_mix_right,TargetCornerOwnership.corner_dist _ _ _ ne,
    TargetCornerOwnership.corner_dist _ _ _ ne.symm] at l
  have z : (a-1)^2 = 1 := by
    calc
      _ = (1-a⁻¹)^2 * a^2 := by field_simp
      _ = 1 := by rw [← l]; field_simp
  nlinarith

theorem unique_arrow {b : K} {p q r : Fin 3} (ne : k ≠ b)
    (tu : t ≠ u) (tv : t ≠ v) (uv : u ≠ v)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (one : Arrow a (P k) t u v) (two : Arrow a (P b) p q r) : False := by
  have tp : t ≠ p := by
    rintro rfl
    exact ne (D.left.unsplit D.t (triangle_regular pos).2.2 three (small D eq)
      ((triangle_corners pos _).mpr ⟨_,rfl⟩)
      (ends (D.left.pieces k) one.1).1 (ends (D.left.pieces b) two.1).1)
  have cases : (p = v ∧ ((q = t ∧ r = u) ∨ (q = u ∧ r = t))) ∨
      (t = r ∧ ((u = p ∧ v = q) ∨ (u = q ∧ v = p))) ∨ (p = u ∧ q = t) := by
    by_cases h : p = v
    · subst p
      exact .inl ⟨rfl,reindex tv.symm uv.symm tu pq pr qr⟩
    by_cases g : t = r
    · subst r
      exact .inr (.inl ⟨rfl,reindex pr.symm qr.symm pq tu tv uv⟩)
    exact .inr (.inr ⟨((three_exhaust (Fintype.card_fin 3) tu tv uv p).resolve_left tp.symm).resolve_right h,
      (((three_exhaust (Fintype.card_fin 3) pq pr qr t).resolve_left tp).resolve_right g).symm⟩)
  rcases cases with ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨rfl,rfl⟩
  · exact arrow_collision D pos eq ne one (.inr two)
  · exact arrow_collision D pos eq ne one (.inl two)
  · exact arrow_collision D pos eq ne.symm two (.inr one)
  · exact arrow_collision D pos eq ne.symm two (.inl one)
  exact not_mutual D pos eq three tu one.1 two.1

theorem pair_arrow (n : i ≠ j) (x : Owns (Q k) i) (y : Owns (Q k) j) :
    ∃ t u v : Fin 3, t ≠ u ∧ t ≠ v ∧ u ≠ v ∧ Arrow a (P k) t u v := by
  obtain ⟨t,h⟩ := assigned D pos eq three k
  obtain ⟨_,_,_,im,s⟩ := (pair_shape D pos eq three h n x y).2
  obtain ⟨u,v,m,o,r,g,_⟩ := to_arrow D pos eq three im s
  exact ⟨t,u,v,m,o,r,g⟩

theorem unique_pair {b : K} {r s : Fin 6}
    (n : i ≠ j) (x : Owns (Q k) i) (y : Owns (Q k) j)
    (m : r ≠ s) (z : Owns (Q b) r) (w : Owns (Q b) s) : k = b := by
  obtain ⟨_,_,_,p,q,t,u⟩ := pair_arrow D pos eq three n x y
  obtain ⟨_,_,_,f,g,h,v⟩ := pair_arrow D pos eq three m z w
  exact not_not.mp (fun h' => unique_arrow D pos eq three h' p q t f g h u v)

end
end PolygonDissection.Research.RowGraph.Hex
end

section
-- Source: PolygonDissection/Research/RowGraph/UnitBranches.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.SeparatedHex
-- import hoisted: import PolygonDissection.Research.RowGraph.WholeRow

/-! # Full-edge propagation to the branches of a separated tree -/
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

open CornerDeletion LeafComponentBalance LeafPairTransport
local notation "N" => D.wiring pos
variable (sep : (D.wiring pos).Separated)

include pos eq three sep
theorem unmarked_length {B : D.Cluster} (tree : D.disk B) (r : D.r B = 0)
    (d) (h : D.cluster (D.vertex d) = B) : D.slotLength d = 1 := by
  obtain ⟨C,mix⟩ := must_mix D pos eq three sep
  apply D.constant_length tree _ d h
  intro i b e
  let c := (N).cut.cls (i,b)
  have tag : D.tag pos c = B := e
  have only : ¬ ((N).part ((N).block i)).Meets false := fun meet =>
    Nat.ne_of_gt ((D.tree_shore pos sep tree tag false).mp meet) r
  have clean (j) (p : (N).block j = (N).block i) (m : (N).mark j) : False :=
    only (p ▸ marks_reach_square D pos eq three sep mix m)
  obtain ⟨gap,_,len⟩ := (N).unmarked
    (D.wiring_ordered (square_regular pos).2.2.toEquilateral hexagon_regular.2.2.toEquilateral) clean
  have fixed : (N).join (i,true) = (i,true) := ((N).join_eq _).mpr gap
  have hi : (N).kind i = true := by
    cases h : (N).kind i
    · exact (only (((N).meets_iff _ _).mpr ⟨_,rfl,fixed,h⟩)).elim
    rfl
  rw [hi,if_pos rfl,abs_of_pos (div_pos one_pos pos),D.wire_track,D.read_length pos] at len
  exact (div_left_inj' pos.ne').mp len

end
end PolygonDissection.Research.RowGraph.SquareHex
end

section
-- Source: PolygonDissection/Research/RowGraph/HexFan.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.UnitBranches
-- import hoisted: import PolygonDissection.Research.RowGraph.RegularFan
-- import hoisted: import PolygonDissection.Research.RowGraph.PureTrees

/-! # The two rims of a three-piece square and hexagon must communicate -/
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

open CornerDeletion LeafComponentBalance LeafPairTransport
local notation "N" => D.wiring pos
variable (sep : (D.wiring pos).Separated)

open Aligned

theorem third_distance {o x y : Plane} (u : ‖vector o x‖ = 1)
    (v : vector o y = Aligned.step 3 * vector o x) : sqDist y x = 3 := by
  have d : coord y - coord x = vector o y - vector o x := by
    rw [vector_diff,vector_diff,sub_sub_sub_cancel_right]
  rw [sq_norm,d,v,← sub_one_mul,norm_mul,u,mul_one,
    unit_distance (u := Aligned.step 3) (rot_norm _),step_three]
  norm_num

include pos eq three in
theorem separated_impossible : ¬(N).Separated := by
  intro h
  obtain ⟨C,mix⟩ := must_mix D pos eq three h
  obtain ⟨B,tree,r,s,e⟩ := unmarked_tree D pos three h mix
  obtain ⟨x,hx,side,fork⟩ := D.hex_branch tree hexagon_regular.2.2.toEquiangular r e s
  obtain ⟨full,ang⟩ := D.hex_angles tree hexagon_regular.2.2.toEquiangular r e hx side fork
  have one (d) (t : D.vertex d = x) : D.slotLength d = 1 :=
    unmarked_length D pos eq three h tree r d ((D.cluster_iff _ _).mpr (by rwa [t]))
  obtain ⟨u,hu,orbit⟩ := D.regular_fan side full ang one
  rw [show rot (2/3*π) = Aligned.step 3 by norm_num [Aligned.step]] at orbit
  obtain ⟨p,hp,t₀⟩ := orbit 0
  obtain ⟨q,hq,t₁⟩ := orbit 1
  obtain ⟨z,hz,t₂⟩ := orbit 2
  rw [pow_zero,one_mul] at t₀
  rw [pow_one] at t₁
  have unit : ‖Aligned.step 3‖ = 1 := rot_norm _
  have pq := third_distance (x := p) (y := q) (o := D.point x) (by rw [t₀,hu]) (by rw [t₁,t₀])
  have qz := third_distance (x := q) (y := z) (o := D.point x) (by rw [t₁,norm_mul,hu,unit,mul_one])
    (by rw [t₂,t₁,sq,mul_assoc])
  have zp := third_distance (x := z) (y := p) (o := D.point x)
    (by rw [t₂,norm_mul,norm_pow,unit,hu,one_pow,mul_one])
    (by rw [t₂,t₀,← mul_assoc,← pow_succ', (Conjugates.step_primitive (n := 3) (by decide)).pow_eq_one,
      one_mul])
  exact (not_le_of_gt (area_limit eq)) (equilateral_width hz hp hq qz
    ((Hex.dist_comm ..).trans pq) ((Hex.dist_comm ..).trans zp))

end
end PolygonDissection.Research.RowGraph.SquareHex
end

section
-- Source: PolygonDissection/Research/RowGraph/HexSplits.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.UniquePair
-- import hoisted: import PolygonDissection.Research.RowGraph.HexBudget

/-! # How many sides of the hexagon are split?

Count the actual owners of the unsplit sides. In the triangular case
the open rim joints already use up the entire two-placement budget.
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

open Tiling EndpointGeometry Finset

def held (R : Set Plane) := univ.filter (Owns R)

theorem holds {R} : i ∈ held R ↔ Owns R i := by simp [held]

theorem complete_count (B : Tiling hexagon Q) (w : LeafRawPlacement.Raw
    (CommonEdgeOwners.withExterior hexagon Q)) :
    6 ≤ (splitSides w (B.rays w)).card + ∑ k, (held (Q k)).card := by
  let S := splitSides w (B.rays w)
  let f := B.sideNumber w (by exact one_ne_zero) (by decide)
  have sub : univ ⊆ S.image f.symm ∪ univ.biUnion (fun k => held (Q k)) := by
    intro i _
    by_cases m : f i ∈ S
    · exact mem_union_left _ (mem_image.mpr ⟨f i,m,f.symm_apply_apply i⟩)
    obtain ⟨k,_,e,_⟩ := B.complete_side w (B.rays w) (s := f i) m
    unfold f at e
    erw [B.side_p w one_ne_zero (by decide) i,B.side_q w one_ne_zero (by decide) i,next_six] at e
    exact mem_union_right _ (mem_biUnion.mpr ⟨k,mem_univ _,holds.mpr e⟩)
  have n := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_biUnion_le))
  rwa [card_univ,Fintype.card_fin] at n

include D pos eq three
theorem count_pair (k : K) : (held (Q k)).card ≤ 2 := by
  by_cases h : 1 < (held (Q k)).card
  · obtain ⟨i,j,x,y,n⟩ := one_lt_card_iff.mp h
    obtain ⟨t,r⟩ := assigned D pos eq three k
    have u := (pair_shape D pos eq three r n (holds.mp x) (holds.mp y)).1
    have sub : held (Q k) ⊆ {i,j} := by
      intro l hl
      simpa only [mem_insert,mem_singleton] using u l (holds.mp hl)
    exact (card_le_card sub).trans (by simp [n])
  omega

theorem rest_single (d : 1 < (held (Q k)).card) {j : K} (ne : j ≠ k) :
    (held (Q j)).card ≤ 1 := by
  by_contra! h
  obtain ⟨i,l,x,y,n⟩ := one_lt_card_iff.mp d
  obtain ⟨p,q,u,v,m⟩ := one_lt_card_iff.mp h
  exact ne (unique_pair D pos eq three m (holds.mp u) (holds.mp v) n (holds.mp x) (holds.mp y))

theorem lower_splits : 2 ≤ (splitSides D.s D.hs).card := by
  have bound := complete_count D.right D.s
  have small : ∑ k, (held (Q k)).card ≤ 4 := by
    by_cases ex : ∃ k, 1 < (held (Q k)).card
    · obtain ⟨i,d⟩ := ex
      calc
        _ ≤ ∑ k : K, (1 + if i = k then 1 else 0 : ℕ) := by
          apply sum_le_sum
          intro k _
          split
          · exact count_pair D pos eq three k
          exact rest_single D pos eq three d (Ne.symm (by assumption))
        _ = 4 := by simp [sum_add_distrib,three]
    push_neg at ex
    exact (sum_le_sum (fun k (_ : k ∈ univ) => ex k)).trans (by simp [three])
  change 6 ≤ (splitSides D.s D.hs).card + _ at bound
  omega

theorem split_counts :
    (splitSides D.t D.ht).card = 3 ∧ (splitSides D.s D.hs).card = 2 ∧
    (marks D.t).card = 3 ∧ (marks D.s).card = 2 ∧ D.marks.card = 5 := by
  have p : (splitSides D.t D.ht).card = 3 :=
    D.left.three_splits D.t (triangle_regular pos).2.2 (small D eq) D.ht
  have m := lower_splits D pos eq three
  have l := D.left.split_le D.t D.ht
  have r := D.right.split_le D.s D.hs
  have b := D.hex_budget (triangle_regular pos).2.2.toEquiangular
    hexagon_regular.2.2.toEquiangular (.inl rfl) three
  have c := D.mark_count
  omega

theorem has_pair : ∃ (k : K) (i j : Fin 6), i ≠ j ∧ Owns (Q k) i ∧ Owns (Q k) j := by
  have p := (split_counts D pos eq three).2.1
  have r := complete_count D.right D.s
  change 6 ≤ (splitSides D.s D.hs).card + _ at r
  have e : ∃ k, 1 < (held (Q k)).card := by
    by_contra! h
    have n : ∑ k, (held (Q k)).card ≤ 3 :=
      (sum_le_sum (fun k (_ : k ∈ univ) => h k)).trans (by simp [three])
    omega
  obtain ⟨k,x⟩ := e
  obtain ⟨i,j,u,v,n⟩ := one_lt_card_iff.mp x
  exact ⟨k,i,j,n,holds.mp u,holds.mp v⟩

theorem rim_only :
    (∀ x : Loose D.t, Rim D.t x.val) ∧ (∀ x : Loose D.s, Rim D.s x.val) := by
  obtain ⟨p,q,u,v,_⟩ := split_counts D pos eq three
  exact ⟨D.left.all_rim D.t D.ht (p.trans u.symm),D.right.all_rim D.s D.hs (q.trans v.symm)⟩

end
end PolygonDissection.Research.RowGraph.Hex
end

section
-- Source: PolygonDissection/Research/RowGraph/TriangleSquare.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.TriangleRim
-- import hoisted: import PolygonDissection.Research.RowGraph.StandardDirections
-- import hoisted: import PolygonDissection.Research.RowGraph.Normalize

/-! # Three pieces cannot dissect a square to a triangle -/
namespace PolygonDissection.Research.RowGraph
open ProblemStatement RegularHull Aligned Conjugates Tiling
open scoped Classical BigOperators
noncomputable section

variable {H G : Set Plane} {L M : ℝ} {m n k : ℕ}

namespace Diagram
variable {K : Type*} [Fintype K] {P Q : K → Set Plane} {f : K → RigidMotion}
    (D : Diagram H G P Q f)

/-- A host side longer than the entire opposite host must be cut. -/
theorem split_of_diameter (b : Equilateral G M)
    (small : ∀ x ∈ H, ∀ y ∈ H, sqDist x y < M^2) :
    ∀ s : Side D.s, s ∈ splitSides D.s D.hs := by
  intro s
  by_contra no
  obtain ⟨i,_,_,u⟩ := D.right.complete_side D.s D.hs no
  rw [← D.move i] at u
  obtain ⟨x,hx,e⟩ := u (right_mem_segment ..)
  obtain ⟨y,hy,t⟩ := u (left_mem_segment ..)
  have l := b.length _ _ (D.right.true_side D.s s.property)
  rw [← e,← t,(f i).preserves] at l
  have sq := Real.sq_sqrt (show 0 ≤ sqDist x y by unfold sqDist; positivity)
  rw [l] at sq
  exact (small _ (D.left.piece_subset i hx) _ (D.left.piece_subset i hy)).ne sq.symm

theorem split_budget (b : Equiangular G n)
    (split : ∀ s : Side D.s, s ∈ splitSides D.s D.hs) : n + 2 ≤ 2 * Fintype.card K := by
  have e := D.right.split_le D.s D.hs
  rw [Finset.eq_univ_of_forall split,Finset.card_univ,← Nat.card_eq_fintype_card,
    D.right.side_count,D.right.intrinsic_count,b.count] at e
  exact (Nat.add_le_add_right e 2).trans (D.right.mark_bound D.s D.count₂)

include D in
theorem square_triangle (a : Regular H 4 L) (b : Regular G 3 M)
    (A : RationalSides H) (B : RationalSides G)
    (small : ∀ x ∈ H, ∀ y ∈ H, sqDist x y < M^2) : 4 ≤ Fintype.card K := by
  have sp := D.split_of_diameter b.toEquilateral small
  have low := D.split_budget b.toEquiangular sp
  by_contra! h
  have three : Fintype.card K = 3 := by omega
  obtain ⟨out,vis,irr⟩ := D.fifth_separates a b (.inl rfl)
  let W := D.wiring a.pos
  have o := D.wiring_ordered a.toEquilateral b.toEquilateral
  have bounds := W.bounds_part o irr
  obtain ⟨U,tri⟩ := (D.triangle_cluster a.toEquiangular b.toEquiangular).1
  have E := D.triangle_equality a.pos a.toEquiangular b.toEquiangular three tri sp o bounds vis
  have same := D.same_order a.pos a.toEquiangular b.toEquiangular tri sp o bounds irr E
  obtain ⟨j,y⟩ := not_forall.mp E.mix
  apply D.return_obstruction a b A B out three _ ⟨j,not_not.mp y⟩ _ same
  · intro l
    exact or_iff_not_imp_left.mpr fun u => W.right_meets bounds E.right (W.in_right.mpr u)
  have c := W.odd_reserve E.circuits
  have t : W.rightOdd % 2 = 1 := E.odd
  change 0 < W.oddCycles
  omega

end Diagram

theorem triangle_square (p : 0 < M) (q : 0 < L)
    (d : CommonDissection SimplePolygon (triangle M) (square L) k) : 4 ≤ k := by
  obtain ⟨s,v,a⟩ := square_regular q
  obtain ⟨t,u,b⟩ := triangle_regular p
  obtain ⟨_,_,_,⟨D⟩⟩ := diagram_of_dissection s t v u (swap_hosts d)
  have B : RationalSides (triangle M) := by
    rw [← standard_three]
    exact standard_rational (by decide) p
  rw [← Fintype.card_fin k]
  apply D.square_triangle a b (square_rational q) B
  have eq := D.area_eq a b
  push_cast at eq
  rw [slope_three,show Aligned.slope (Aligned.step 4) = 1 by simp [Aligned.slope],mul_one] at eq
  have root : Real.sqrt 3 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have wide : 2 * L^2 < M^2 := by linarith [mul_lt_mul_of_pos_right root (pow_pos p 2)]
  rintro x ⟨r,s,t,u⟩ y ⟨v,w,j,l⟩
  have f : (x.1 - y.1)^2 ≤ L^2 := sq_le_sq' (by linarith) (by linarith)
  have g : (x.2 - y.2)^2 ≤ L^2 := sq_le_sq' (by linarith) (by linarith)
  unfold sqDist
  linarith

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/ConnectedHex.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.SixSides
-- import hoisted: import PolygonDissection.Research.RowGraph.LinkedBudget
-- import hoisted: import PolygonDissection.Research.RowGraph.HexFan
-- import hoisted: import PolygonDissection.Research.RowGraph.StandardDirections

/-! # The connected case produces both orientation witnesses -/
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

open CornerDeletion LeafComponentBalance LeafPairTransport
local notation "N" => D.wiring pos

include pos eq three

theorem witnesses :
    1/a ∉ Conjugates.turnField ∧
    (∀ j, ((N).part j).Meets false ∨ ((N).part j).Meets true) ∧
    (∃ j, ((N).part j).Both) ∧ 0 < (N).oddCycles ∧
    ∃ s t, (N).move (D.rightPort s false) = D.rightPort t false := by
  have A := (square_regular pos).2.2
  have B := hexagon_regular.2.2
  obtain ⟨sep,vis,irr⟩ := D.fifth_separates A B (.inr rfl)
  have o := D.wiring_ordered A.toEquilateral B.toEquilateral
  have hs := (N).bounds_part o irr
  have mix := separated_impossible D pos eq three
  obtain ⟨trees,out,odd,j,k,diff,both,pure,u,v,rest⟩ :=
    D.linked_shape A.toEquiangular B.toEquiangular three pos vis hs mix
  have six : Fintype.card (Side D.s) = 6 := by
    rw [← Nat.card_eq_fintype_card,D.right.side_count,← D.right_count,D.right_size B.toEquiangular]
  exact ⟨sep,out,⟨j,both⟩,odd,D.six_same_start pos six trees o hs diff pure u v rest⟩

end
end PolygonDissection.Research.RowGraph.SquareHex
end

section
-- Source: PolygonDissection/Research/RowGraph/UnitArm.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.HexSplits
-- import hoisted: import PolygonDissection.Research.RowGraph.TreeSeam

/-! # A unit arm and a mixed vertex tree from the same double side -/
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

open Tiling EndpointGeometry Finset

local notation "L" => Side D.t
local notation "R" => Side D.s
local notation "I" => nearEnd D.t D.ht
local notation "J₀" => nearEnd D.s D.hs

include D pos eq three

theorem saturated :
    (splitSides D.t D.ht).card = (marks D.t).card ∧
    (splitSides D.s D.hs).card = (marks D.s).card := by
  obtain ⟨p,q,u,v,_⟩ := split_counts D pos eq three
  exact ⟨p.trans u.symm,q.trans v.symm⟩

theorem palette (C : D.Cluster) :
    (D.disk C ∧ D.r C + D.sCount C = 3 ∧ (D.r C + D.eCount C) % 2 = 0) ∨
    (D.r C = 0 ∧ D.sCount C = 0 ∧ D.eCount C % 2 = 0) :=
  (D.triangle_palette (triangle_regular pos).2.2.toEquiangular
    hexagon_regular.2.2.toEquiangular three (split_counts D pos eq three).2.2.2.2 C).imp_right And.right

theorem unit_mixed :
    (∃ x : Loose D.t, span D.t x = 1) ∧
    (∃ C : D.Cluster, 0 < D.r C ∧ 0 < D.sCount C) := by
  obtain ⟨k,i,j,n,x,y⟩ := has_pair D pos eq three
  obtain ⟨t,h⟩ := assigned D pos eq three k
  obtain ⟨p,q,l,im,s⟩ := (pair_shape D pos eq three h n x y).2
  constructor
  · obtain ⟨u,v,m,_,_,r,g,_⟩ := to_arrow D pos eq three im s
    have e := s.2.2.1
    rw [← im,← g,(f k).preserves] at e
    have sub : segment ℝ (arm a (T a t) (T a u)) (T a t) ⊆ frontier (triangle a) :=
      (Convex.segment_subset (convex_segment (T a t) (T a u))
        (arm_in (show 1 ≤ a by nlinarith) _ _) (left_mem_segment ..)).trans
        (between_corners pos m).2.2.2.1
    obtain ⟨d,o,_⟩ := D.left.rim_interval D.t D.ht (RegularHull.reverse r.1) sub
    exact ⟨d,by rw [o,e,Real.sqrt_one]⟩
  have c := at_corner D.left D.t ((triangle_corners pos _).mpr ⟨t,rfl⟩) h
  obtain ⟨d,u⟩ := D.leftCorner.surjective ⟨(k,T a t),c⟩
  have v : D.point (D.target d) = V p := by
    change (f (D.leftCorner d).val.1).toEquiv (D.leftCorner d).val.2 = _
    rw [u]
    exact im
  have w : D.point (D.source d) = T a t := congrArg (fun x => x.val.2) u
  refine ⟨D.cluster (D.target d),card_pos.mpr ⟨D.source d,mem_inter.mpr
    ⟨(D.cluster_iff _ _).mp (D.cluster_edge d),(D.mem_left _).mpr ⟨rfl,?_⟩⟩⟩,
    card_pos.mpr ⟨D.target d,mem_inter.mpr
    ⟨(D.cluster_iff _ _).mp rfl,(D.mem_right _).mpr ⟨rfl,?_⟩⟩⟩⟩
  · rw [w,D.left.mem_corners]
    exact (triangle_corners pos _).mpr ⟨t,rfl⟩
  rw [v,D.right.mem_corners]
  exact at_vertex p

omit three in
theorem split_all (s : L) : s ∈ splitSides D.t D.ht :=
  D.left.apex_split D.t (triangle_regular pos).2.2 (small D eq) _ s

theorem sides : Fintype.card L = 3 := by
  rw [← card_univ,← show splitSides D.t D.ht = univ from eq_univ_of_forall (split_all D pos eq)]
  exact (split_counts D pos eq three).1

theorem complement (s : L) (b : Bool) :
    span D.t (I s b) + span D.t (I s (!b)) = a :=
  D.left.span_pair _ _ (saturated D pos eq three).1 (triangle_regular pos).2.2.toEquilateral
    (split_all D pos eq s) b

theorem over_unit {i : Loose D.t} (h : 1 < span D.t i) :
    ∃ s b, D.paired (.inl i) = .inl (I s b) ∧ 1 < span D.t (I s b) := by
  obtain ⟨l,r⟩ := saturated D pos eq three
  have w := D.paired_span (.inl i)
  rw [D.span₁] at w
  cases e : D.paired (.inl i) with
  | inl j =>
    obtain ⟨s,b,rfl⟩ := D.left.every_interval _ _ l j
    rw [e,D.span₁] at w
    exact ⟨s,b,rfl,w.symm ▸ h⟩
  | inr j =>
    rw [e,D.span₂] at w
    exact (not_le_of_gt h (w ▸ D.right.span_bound _ _ r hexagon_regular.2.2.toEquilateral j)).elim

theorem second_arm {s : L} {b : Bool} (e : span D.t (I s b) = 1) :
    ∃ t c, s ≠ t ∧ span D.t (I t c) = 1 ∧ D.paired (.inl (I s (!b))) = .inl (I t (!c)) := by
  have sum := complement D pos eq three s b
  obtain ⟨t,c,w,h⟩ := over_unit D pos eq three (i := I s (!b)) (by nlinarith)
  have len := D.paired_span (.inl (I s (!b)))
  rw [w,D.span₁,D.span₁] at len
  refine ⟨t,!c,?_,by linarith [complement D pos eq three t c],by rwa [Bool.not_not]⟩
  intro u
  subst t
  have d : c = !b := Bool.eq_not_of_ne (by
    rintro rfl
    exact h.ne e.symm)
  rw [d] at w
  exact D.paired_ne _ w

end
end PolygonDissection.Research.RowGraph.Hex
end

section
-- Source: PolygonDissection/Research/RowGraph/MixedCorners.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.TransferBound
-- import hoisted: import PolygonDissection.Research.RowGraph.UnitArm
-- import hoisted: import PolygonDissection.Research.RowGraph.ThreeElements

/-! # The mixed trees consume every available endpoint of a short arm -/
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

open Tiling EndpointGeometry Finset

local notation "L" => Side D.t
local notation "R" => Side D.s
local notation "I" => nearEnd D.t D.ht
local notation "J₀" => nearEnd D.s D.hs

/-- The union of all vertex components meeting a triangle corner. -/
def hasTip (x : D.V) : Prop := 0 < D.r (D.cluster x)

omit pos eq three in
theorem right_count_on (M : Finset D.Cluster) :
    ∑ C ∈ M, D.sCount C = #{x ∈ D.rightSet | D.cluster x ∈ M} := by
  have h (C) : D.sCount C = #{x ∈ D.rightSet | D.cluster x = C} := by
    apply congrArg Finset.card
    ext x
    rw [mem_inter,mem_filter,D.cluster_iff,and_comm]
  simp_rw [h]
  convert sum_card_fiberwise_eq_card_filter D.rightSet M D.cluster using 1
  congr 1
  ext
  simp

include D pos eq three

theorem right_small (j : Loose D.s) : span D.s j ≤ 1 :=
  D.right.span_bound _ _ (saturated D pos eq three).2 hexagon_regular.2.2.toEquilateral j

/-- Two short arms cross. All four ends are on mixed trees,
which together contain just three original hexagon corners. -/
theorem full_transfers :
    (D.shortIntervals 1).card = 2 ∧
    (∀ i ∈ D.shortIntervals 1, (∃ j, D.paired (.inl i) = .inr j) ∧
      ∀ b, hasTip D (D.site (.inl i,b))) ∧
    (D.rightSet.filter (hasTip D)).card = 3 := by
  let M := univ.filter fun C => 0 < D.r C
  have size : ∑ C, D.r C = 3 :=
    (D.sum_card _).trans (D.left_size (triangle_regular pos).2.2.toEquiangular)
  have total : ∑ C ∈ M, D.r C = 3 := by
    rw [← size]
    exact sum_subset (subset_univ _) (fun C _ m =>
      Nat.eq_zero_of_not_pos fun h => m (mem_filter.mpr ⟨mem_univ _,h⟩))
  obtain ⟨W,x,y⟩ := (unit_mixed D pos eq three).2
  have trees (C) (m : C ∈ M) :
      D.disk C ∧ 0 < D.r C ∧ 0 < D.sCount C ∧ D.r C + D.sCount C = 3 := by
    have r := (mem_filter.mp m).2
    obtain ⟨t,e,_⟩ := (palette D pos eq three C).resolve_right (by rintro ⟨u,_⟩;omega)
    refine ⟨t,r,?_,e⟩
    by_cases a : W = C
    · exact a ▸ y
    have h := x.trans_le (single_le_sum (s := univ.erase C) (f := D.r) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨a,mem_univ _⟩))
    have add := sum_erase_add _ D.r (mem_univ C)
    omega
  have lo : 2 ≤ M.card := by
    have h : ∑ C ∈ M, D.r C ≤ ∑ _ ∈ M, 2 :=
      sum_le_sum (fun C m => by have := trees C m; omega)
    rw [total,sum_const,smul_eq_mul] at h
    omega
  have b := right_small D pos eq three
  have hi := D.short_bound b (by nlinarith : 2 * 1 < a) (triangle_regular pos).2.2.toEquilateral
    (saturated D pos eq three).1 (split_all D pos eq)
  rw [sides D pos eq three] at hi
  obtain ⟨n,u⟩ := D.transfer_bound M (fun C m => (trees C m).imp_right fun h => ⟨h.1,h.2.1⟩)
    _ (D.eligible b)
  refine ⟨by omega,fun i h => (u (by omega) i h).imp_right (fun m j => by
    have g := mem_filter.mp (m j)
    exact g.2),?_⟩
  have count := right_count_on D M
  have t := sum_congr (s₁ := M) rfl (fun C h => (trees C h).2.2.2)
  rw [sum_add_distrib,total,count,sum_const,smul_eq_mul] at t
  have k : D.rightSet.filter (fun x => D.cluster x ∈ M) = D.rightSet.filter (hasTip D) := by
    ext x
    simp only [M,hasTip,mem_filter,mem_univ,true_and]
  rw [k] at t
  omega

/-- At most one side of the triangle has a seam off this union. -/
theorem exceptional_seam : ∃ u : L, ∀ s : L, D.r (D.cluster (D.mid₁ s)) = 0 → s = u := by
  obtain ⟨size,hit,_⟩ := full_transfers D pos eq three
  obtain ⟨i,j,mi,mj,n⟩ := one_lt_card_iff.mp (show 1 < (D.shortIntervals 1).card by omega)
  have h (s : L) (b) (m : I s b ∈ D.shortIntervals 1) : 0 < D.r (D.cluster (D.mid₁ s)) := by
    rw [← D.mid_hue₁ (saturated D pos eq three).1 (split_all D pos eq s) b]
    exact (hit _ m).2 _
  obtain ⟨s,b,rfl⟩ := D.left.every_interval _ _ (saturated D pos eq three).1 i
  obtain ⟨t,c,rfl⟩ := D.left.every_interval _ _ (saturated D pos eq three).1 j
  have st : s ≠ t := by
    rintro rfl
    have e : c = !b := Bool.eq_not_of_ne (fun e => n (by rw [e]))
    subst c
    have l := (mem_filter.mp mi).2
    have r := (mem_filter.mp mj).2
    nlinarith [complement D pos eq three s b]
  obtain ⟨u,_,_,all⟩ := third_of_three (sides D pos eq three) st
  exact ⟨u,fun s e => ((all s).resolve_left (by rintro rfl; exact (h _ _ mi).ne' e)).resolve_left
    (by rintro rfl; exact (h _ _ mj).ne' e)⟩

end
end PolygonDissection.Research.RowGraph.Hex
end

section
-- Source: PolygonDissection/Research/RowGraph/SquareHexagon.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.ConnectedHex
-- import hoisted: import PolygonDissection.Research.RowGraph.ChordAngles

/-! # No three simple polygon pieces for a square and a hexagon -/
namespace PolygonDissection.Research.RowGraph
open ProblemStatement Aligned Conjugates EndpointGeometry
open scoped Classical Real ComplexConjugate
noncomputable section

namespace RegularHull
variable {m : ℕ} {L : ℝ}

theorem unit_rational (h : 3 ≤ m) (c : ℂ) : RationalSides (polygon c 1 m) := by
  intro x y edge
  obtain ⟨i,rfl⟩ := listed c one_ne_zero h edge.2.1
  obtain ⟨j,rfl⟩ := listed c one_ne_zero h edge.2.2.1
  have t := direction_power c 1 i j edge.1
  rw [map_one,one_pow,mul_one] at t
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2*m*2,by omega,?_⟩
  rw [pow_mul,pow_mul,t,← pow_mul,mul_comm m 2,pow_mul,neg_sq,one_pow,one_pow]

end RegularHull

open RegularHull

namespace SquareHex
variable {a : ℝ} {K : Type*} [Fintype K] {P Q : K → Set Plane} {f : K → RigidMotion}

theorem square_impossible (D : Diagram (square a) hexagon P Q f) (pos : 0 < a)
    (eq : 2*a^2 = 3*Real.sqrt 3) (three : Fintype.card K = 3) : False := by
  have A := (square_regular pos).2.2
  have B := hexagon_regular.2.2
  have right : RationalSides hexagon := unit_rational (by decide) _
  obtain ⟨out,vis,mix,odd,s,t,hit⟩ := witnesses D pos eq three
  exact D.direction_obstruction A B (square_rational pos) right out three vis mix odd
    (D.port_kind pos s false) (D.port_kind pos t false)
    (D.port_fixed pos s false) (D.port_fixed pos t false) hit

end SquareHex

theorem no_square_hexagon {H G : Set Plane} {L M : ℝ}
    (p : SimplePolygon H) (q : SimplePolygon G) (u : Convex ℝ H) (v : Convex ℝ G)
    (a : Regular H 4 L) (b : Regular G 6 M) :
    ¬CommonDissection SimplePolygon H G 3 := by
  intro d
  obtain ⟨x,pos,eq,m⟩ := square_hexagon p q u v a b d
  obtain ⟨t,c,_⟩ := square_regular pos
  obtain ⟨s,r,_⟩ := hexagon_regular
  obtain ⟨_,_,_,⟨D⟩⟩ := diagram_of_dissection t s c r m
  exact SquareHex.square_impossible D pos eq (Fintype.card_fin _)

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/LastSeam.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.MixedCorners
-- import hoisted: import PolygonDissection.Research.RowGraph.BalancedSeams
-- import hoisted: import PolygonDissection.Research.RowGraph.FromDissection

/-! # Only one split side of the hexagon is left on a vertex tree -/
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

open Tiling EndpointGeometry Finset

local notation "L" => Side D.t
local notation "R" => Side D.s
local notation "I" => nearEnd D.t D.ht
local notation "J₀" => nearEnd D.s D.hs
include D pos eq three

/-- A visible component off the trees must contain a hexagon seam.
Here the angle equation has already exhausted all the corner budget. -/
theorem outside :
    ∃ s ∈ splitSides D.s D.hs, ¬D.disk (D.cluster (D.mid₂ s)) := by
  obtain ⟨l,r⟩ := saturated D pos eq three
  have a := (triangle_regular pos).2.2
  have b := hexagon_regular.2.2
  have h := D.loaded a.toEquiangular b.toEquiangular (.inl rfl) three
    (split_counts D pos eq three).2.2.2.2
  obtain ⟨B,t,m⟩ := D.outside_mark l r (D.visible_of_regular a b (by decide))
    (fun C => (h C).2.1.mp)
  have z := (h B).2.2 (mt (h B).2.1.mp t)
  obtain ⟨u,v,_⟩ := (palette D pos eq three B).resolve_left (fun g => t g.1)
  obtain ⟨x,hx,mx,k⟩ := D.opposite_mark B false (D.left_turn a.toEquiangular) v (by
    change (B.val ∩ D.hostSet false).card = 0 at u
    simp [u,z,m])
  rcases D.mid_all l r mx with ⟨s,_,rfl⟩|⟨s,sp,rfl⟩
  · exact Bool.noConfusion (show false = true from k)
  exact ⟨s,sp,by rwa [(D.cluster_iff _ _).mpr hx]⟩

/-- A hexagon seam in a component without triangle corners forces
the remaining triangle seam there. The estimate holds also on a
tree with three hexagon corners, since their total angle is exactly
one full turn. -/
theorem off_tip (u : L) (miss : ∀ s, D.r (D.cluster (D.mid₁ s)) = 0 → s = u)
    {s : R} (sp : s ∈ splitSides D.s D.hs)
    (zero : D.r (D.cluster (D.mid₂ s)) = 0) :
    D.cluster (D.mid₁ u) = D.cluster (D.mid₂ s) ∧
    ((D.cluster (D.mid₂ s)).val ∩ D.joints true).card ≤ 1 := by
  let C := D.cluster (D.mid₂ s)
  let J := C.val ∩ D.joints true
  have jp : 0 < J.card := card_pos.mpr ⟨_,mem_inter.mpr
    ⟨(D.cluster_iff _ _).mp rfl,(D.mid₂_mem sp).2⟩⟩
  have cost : 2 * J.card ≤ D.eCount C := by
    have h := (D.loaded (triangle_regular pos).2.2.toEquiangular
      hexagon_regular.2.2.toEquiangular (.inl rfl) three
      (split_counts D pos eq three).2.2.2.2 C).1
    change D.r C = 0 at zero
    rw [Diagram.hexLoad,zero] at h
    simp only [Nat.cast_zero,mul_zero,zero_add] at h
    have e := congrArg (fun z : ℤ => (z : ℝ)) h
    push_cast at e
    have k := D.joint_budget C true (D.right_turn hexagon_regular.2.2.toEquiangular) zero
    rw [show (C.val ∩ D.hostSet true).card = D.sCount C from rfl] at k
    push_cast at k
    have k' : 2 * (J.card : ℝ) ≤ D.eCount C := by linarith only [k,e]
    exact_mod_cast k'
  have sub : C.val ∩ D.marks ⊆ insert (D.mid₁ u) J := by
    intro x hx
    obtain ⟨b,m⟩ := mem_inter.mp hx
    obtain ⟨l,r⟩ := saturated D pos eq three
    rcases D.mid_all l r m with ⟨v,_,rfl⟩|⟨v,vp,rfl⟩
    · exact mem_insert.mpr (.inl (congrArg D.mid₁ (miss _
        (((D.cluster_iff _ _).mpr b).symm ▸ zero))))
    exact mem_insert_of_mem (mem_inter.mpr ⟨b,(D.mid₂_mem vp).2⟩)
  have bound : D.eCount C ≤ J.card + 1 := (card_le_card sub).trans (card_insert_le _ _)
  refine ⟨?_,by change J.card ≤ 1; omega⟩
  by_contra miss
  have h : D.eCount C ≤ J.card := card_le_card (fun x hx =>
    (mem_insert.mp (sub hx)).resolve_left (fun e =>
      miss ((D.cluster_iff _ _).mpr (e ▸ (mem_inter.mp hx).1))))
  omega

theorem unique_tree_seam :
    ∃ t ∈ splitSides D.s D.hs, 0 < D.r (D.cluster (D.mid₂ t)) ∧
      ∀ s ∈ splitSides D.s D.hs, D.disk (D.cluster (D.mid₂ s)) → s = t := by
  obtain ⟨ex,w⟩ := exceptional_seam D pos eq three
  obtain ⟨s,sp,nd⟩ := outside D pos eq three
  have num := (split_counts D pos eq three).2.1
  obtain ⟨t,h⟩ := card_eq_one.mp (show ((splitSides D.s D.hs).erase s).card = 1 by
    rw [card_erase_of_mem sp,num])
  obtain ⟨ne,tp⟩ := mem_erase.mp (show t ∈ (splitSides D.s D.hs).erase s by simp [h])
  refine ⟨t,tp,?_,fun i hi tree => ?_⟩
  · obtain ⟨nil,_,_⟩ := (palette D pos eq three _).resolve_left (fun g => nd g.1)
    obtain ⟨u,low⟩ := off_tip D pos eq three ex w sp nil
    apply Nat.pos_of_ne_zero
    intro z
    have f := (off_tip D pos eq three ex w tp z).1.symm.trans u
    exact ne (D.mid₂_inj tp sp (card_le_one.mp low _
      (mem_inter.mpr ⟨(D.cluster_iff _ _).mp f,(D.mid₂_mem tp).2⟩) _
      (mem_inter.mpr ⟨(D.cluster_iff _ _).mp rfl,(D.mid₂_mem sp).2⟩)))
  have m := mem_erase.mpr (And.intro (show i ≠ s from fun e => nd (e ▸ tree)) hi)
  rwa [h,mem_singleton] at m

end
end PolygonDissection.Research.RowGraph.Hex
end

section
-- Source: PolygonDissection/Research/RowGraph/TriangleHexagon.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.LastSeam

/-! # No three simple polygon pieces for a triangle and a hexagon -/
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

open Tiling EndpointGeometry Finset

local notation "L" => Side D.t
local notation "R" => Side D.s
local notation "I" => nearEnd D.t D.ht
local notation "J₀" => nearEnd D.s D.hs

include D pos eq three
theorem right_tree (s : R) (b) : D.disk (D.cluster (D.end₂ s b)) := by
  have h : 0 < D.sCount (D.cluster (D.end₂ s b)) := card_pos.mpr
    ⟨_,mem_inter.mpr ⟨(D.cluster_iff _ _).mp rfl,D.end₂_mem s b⟩⟩
  exact ((palette D pos eq three _).resolve_right (fun k => Nat.ne_of_gt h k.2.1)).1

/-- At least one of the two portions of this side cannot cross,
since the unit interval accounts for one of the two transfers.
Its partner has to be the other portion. -/
theorem tied_seam {t : R} (tp : t ∈ splitSides D.s D.hs)
    (tree : D.disk (D.cluster (D.mid₂ t)))
    (only : ∀ s ∈ splitSides D.s D.hs, D.disk (D.cluster (D.mid₂ s)) → s = t) :
    D.paired (.inr (J₀ t false)) = .inr (J₀ t true) := by
  have r := (saturated D pos eq three).2
  obtain ⟨i,u⟩ := (unit_mixed D pos eq three).1
  obtain ⟨x,hx⟩ := card_eq_one.mp (show ((D.shortIntervals 1).erase i).card = 1 by
    have mi : i ∈ D.shortIntervals 1 := mem_filter.mpr ⟨mem_univ _,u.le⟩
    rw [card_erase_of_mem mi,(full_transfers D pos eq three).1])
  obtain ⟨c,n⟩ : ∃ c, D.paired (.inr (J₀ t c)) ≠ .inl x := by
    by_contra! no
    exact (split_iff _ _ t).mp tp (Sum.inr.inj
      (D.paired_inv.injective ((no false).trans (no true).symm)))
  suffices D.paired (.inr (J₀ t c)) = .inr (J₀ t (!c)) by
    cases c
    · exact this
    exact D.paired_symm this
  have len : span D.s (J₀ t c) < 1 :=
    (lt_add_of_pos_right _ (span_pos D.s _)).trans_eq
      (D.right.span_pair _ _ r hexagon_regular.2.2.toEquilateral tp c)
  have same := D.paired_span (.inr (J₀ t c))
  rw [D.span₂] at same
  cases h : D.paired (.inr (J₀ t c)) with
  | inl j =>
    rw [h,D.span₁] at same
    have lt := same.trans_lt len
    have m : j ∈ (D.shortIntervals 1).erase i := mem_erase.mpr
      ⟨by rintro rfl;exact lt.ne u,mem_filter.mpr ⟨mem_univ _,lt.le⟩⟩
    rw [hx,mem_singleton] at m
    exact (n (h.trans (congrArg Sum.inl m))).elim
  | inr j =>
    obtain ⟨s,b,rfl⟩ := D.right.every_interval _ _ r j
    rw [h,D.span₂] at same
    have sp : s ∈ splitSides D.s D.hs := by
      by_contra no
      exact len.ne (same.symm.trans (D.right.span_single _ _ hexagon_regular.2.2.toEquilateral no b))
    have hit : D.disk (D.hue (.inr (J₀ s b)) (!b)) := by
      rcases D.matched h c b with l|l
      · rwa [← l.2,D.mid_hue₂ r tp]
      rw [← l.1]
      exact right_tree D pos eq three t c
    rw [D.mid_hue₂ r sp] at hit
    have st := only s sp hit
    subst s
    have e : b = !c := Bool.eq_not_of_ne (by rintro rfl;exact D.paired_ne _ h)
    rw [e]

omit pos eq three in
/-- Fewer than four original vertices cannot support three sides. -/
theorem few_corners (B : Finset D.V) (small : B.card ≤ 3) {s t u : R}
    (st : s ≠ t) (su : s ≠ u) (tu : t ≠ u)
    (mem : ∀ i ∈ ({s,t,u} : Finset R), ∀ b, D.end₂ i b ∈ B) : False := by
  have e : ({s,t,u} : Finset R).card = 3 := by simp [st,su,tu]
  have six : Fintype.card R = 6 := by
    rw [← Nat.card_eq_fintype_card,D.right.side_count D.s,← D.right_count,
      D.right_size hexagon_regular.2.2.toEquiangular]
  have lt := face_incidence_lt D.s none (t := B) (fun i => D.end₂ i true)
    (fun _ _ h => D.end₂_inj h) (insert_nonempty s {t,u}) (by
      change _ < Fintype.card R
      exact lt_of_eq_of_lt e (by rw [six]; decide))
    (fun i h => ⟨mem i h true,by simpa only [D.end₂_step] using mem i h false⟩)
  exact (Nat.not_lt_of_ge (small.trans e.ge)) lt

theorem triangle_impossible : False := by
  obtain ⟨v,hv,h,only⟩ := unique_tree_seam D pos eq three
  have disk (x) (e : hasTip D x) : D.disk (D.cluster x) :=
    ((palette D pos eq three _).resolve_right (fun q => (Nat.ne_of_gt e) q.1)).1
  have tree := disk _ h
  have pair := tied_seam D pos eq three hv tree only
  have r := (saturated D pos eq three).2
  have last := D.paired_seam r hv tree pair
  obtain ⟨size,hit,small⟩ := full_transfers D pos eq three
  have cross (i) (m : i ∈ D.shortIntervals 1) :
      ∃ s : R, D.paired (.inl i) = .inr (J₀ s false) ∧ s ≠ v ∧ ∀ b, hasTip D (D.end₂ s b) := by
    obtain ⟨⟨j,p⟩,a⟩ := hit i m
    obtain ⟨s,c,rfl⟩ := D.right.every_interval _ _ r j
    have both (b) : 0 < D.r (D.hue (.inr (J₀ s c)) b) := by
      rcases D.matched p false b with x|x
      · rw [← x.1];exact a _
      rw [← x.2];exact a _
    have ne : s ≠ v := by
      rintro rfl
      have t := D.paired_symm p
      cases c
      · rw [pair] at t; contradiction
      rw [D.paired_symm pair] at t; contradiction
    have ns : s ∉ splitSides D.s D.hs := by
      intro sp
      have e := both (!c)
      rw [D.mid_hue₂ r sp] at e
      exact ne (only s sp (disk _ e))
    refine ⟨s,by rwa [single_end _ _ ns false c],ne,fun b => ?_⟩
    have e := both b
    rw [single_end _ _ ns c b] at e
    exact e
  obtain ⟨i,j,mi,mj,n⟩ := one_lt_card_iff.mp (show 1 < (D.shortIntervals 1).card by omega)
  obtain ⟨s,p,sv,l⟩ := cross i mi
  obtain ⟨t,q,tv,k⟩ := cross j mj
  have st : s ≠ t := by
    rintro rfl
    exact n (Sum.inl.inj (D.paired_inv.injective (p.trans q.symm)))
  let B := D.rightSet.filter (hasTip D)
  change B.card = 3 at small
  have mem (x) (e : x ∈ ({s,t,v} : Finset R)) (b) : D.end₂ x b ∈ B := by
    refine mem_filter.mpr ⟨D.end₂_mem _ _,?_⟩
    simp only [mem_insert,mem_singleton] at e
    rcases e with rfl|rfl|rfl
    · exact l b
    · exact k b
    rwa [hasTip,last]
  exact few_corners D B small.le st sv tv mem

end
end PolygonDissection.Research.RowGraph.Hex

namespace PolygonDissection.Research.RowGraph
open ProblemStatement RegularHull

theorem no_triangle_hexagon {H G : Set Plane} {L M : ℝ}
    (p : SimplePolygon H) (q : SimplePolygon G) (u : Convex ℝ H) (v : Convex ℝ G)
    (a : Regular H 3 L) (b : Regular G 6 M) :
    ¬CommonDissection SimplePolygon H G 3 := by
  intro d
  obtain ⟨x,pos,eq,m⟩ := triangle_hexagon p q u v a b d
  obtain ⟨t,c,_⟩ := triangle_regular pos
  obtain ⟨s,r,_⟩ := hexagon_regular
  obtain ⟨_,_,_,⟨D⟩⟩ := diagram_of_dissection t s c r m
  exact Hex.triangle_impossible D pos eq (Fintype.card_fin _)

end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RegularDissection.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.IntrinsicBound
-- import hoisted: import PolygonDissection.Research.RowGraph.Intrinsic
-- import hoisted: import PolygonDissection.Research.RowGraph.Candidates
-- import hoisted: import PolygonDissection.Research.RowGraph.TriangleHexagon
-- import hoisted: import PolygonDissection.Research.RowGraph.SquareHexagon
-- import hoisted: import PolygonDissection.Research.RowGraph.TriangleSquare

/-! # No three-piece dissection between regular polygons of different side counts

The bound and the minimum number of boundary changes leave three pairs. Each of the three arguments
uses the same dissection model, endpoint paths and geometric estimates.
-/
namespace PolygonDissection.Research.RowGraph
open ProblemStatement RegularHull
noncomputable section

variable {H G : Set Plane} {m n k : ℕ} {L M : ℝ}
    (p : SimplePolygon H) (q : SimplePolygon G) (u : Convex ℝ H) (v : Convex ℝ G)
include p q u v

theorem triangle_square_bound (a : Regular H 3 L) (b : Regular G 4 M)
    (d : CommonDissection SimplePolygon H G k) : 4 ≤ k := by
  have e := replace_hosts (standard_image p u a) (standard_image q v b) d
  rw [standard_three,standard_four b.pos.le] at e
  exact triangle_square a.pos b.pos e

theorem hexagon_candidates (a : Regular H m L) (b : Regular G n M)
    (lt : m < n) (hk : k ≤ 3) (d : CommonDissection SimplePolygon H G k) :
    k = 3 ∧ (m = 3 ∨ m = 4) ∧ n = 6 := by
  obtain ⟨e,h|h|h⟩ := regular_polygon_candidates p q u v a b lt hk d
  · obtain ⟨rfl,rfl⟩ := h
    exact (not_lt_of_ge (triangle_square_bound p q u v a b d) (by omega)).elim
  · exact ⟨e,.inl h.1,h.2⟩
  exact ⟨e,.inr h.1,h.2⟩

private theorem four_of_lt (a : Regular H m L) (b : Regular G n M) (lt : m < n)
    (d : CommonDissection SimplePolygon H G k) : 4 ≤ k := by
  by_contra! h
  obtain ⟨rfl,t,rfl⟩ := hexagon_candidates p q u v a b lt (by omega) d
  rcases t with rfl|rfl
  · exact no_triangle_hexagon p q u v a b d
  exact no_square_hexagon p q u v a b d

omit u v

/-- Different side counts require at least four simple polygon pieces.
The areas, scales and relative placement are unconstrained. Reflections
are allowed independently for each piece. There are no independent
convexity, angle-grid or equal-area assumptions. -/
theorem regular_polygon_four (a : Regular H m L) (b : Regular G n M) (ne : m ≠ n)
    (d : CommonDissection SimplePolygon H G k) : 4 ≤ k := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact four_of_lt p q (a.convex p) (b.convex q) a b lt d
  exact four_of_lt q p (b.convex q) (a.convex p) b a gt (swap_hosts d)

theorem no_three_regular (a : Regular H m L) (b : Regular G n M) (ne : m ≠ n) :
    ¬ AtMostThree SimplePolygon H G := by
  rintro ⟨k,hk,d⟩
  exact (not_lt_of_ge (regular_polygon_four p q a b ne d)) (by omega)

omit p q in
/-- Explicit regular polygons specified by nonzero radius vectors. -/
theorem RegularHull.no_three {c d x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hm : 3 ≤ m) (hn : 3 ≤ n) (ne : m ≠ n) :
    ¬ AtMostThree SimplePolygon (polygon c x m) (polygon d y n) :=
  no_three_regular (simple c hx hm) (simple d hy hn)
    (regular c hx hm) (regular d hy hn) ne

theorem regular_congruent (a : Regular H m L) (b : Regular G m L) : RigidImage H G := by
  obtain ⟨f,rfl⟩ := standard_image p (a.convex p) a
  obtain ⟨g,rfl⟩ := standard_image q (b.convex q) b
  let r := LeafRigidCorners.inverseMotion f
  let h : RigidMotion := ⟨r.toEquiv.trans g.toEquiv,by
    intro x y
    rw [Equiv.trans_apply,Equiv.trans_apply,g.preserves,r.preserves]⟩
  refine ⟨h,?_⟩
  change (g.toEquiv ∘ f.toEquiv.symm) '' (f.toEquiv '' standard m L) = _
  rw [Set.image_comp,Equiv.symm_image_image]

/-- If the side counts have not been specified to be different, a
witness with at most three pieces forces congruence of the two hosts. -/
theorem small_regular_congruent (a : Regular H m L) (b : Regular G n M)
    (d : AtMostThree SimplePolygon H G) : m = n ∧ L = M ∧ RigidImage H G := by
  have e : m = n := Classical.byContradiction fun h => no_three_regular p q a b h d
  subst n
  obtain ⟨k,_,d⟩ := d
  obtain ⟨_,_,_,⟨D⟩⟩ := diagram_of_dissection p q (a.convex p) (b.convex q) d
  have eq := D.area_eq a b
  have nz : 0 < (m:ℝ) * Aligned.slope (Aligned.step m) := by
    have := Aligned.slope_pos a.size
    have := a.size
    positivity
  have same := mul_left_cancel₀ nz.ne' eq
  have t : L = M := by nlinarith only [same,a.pos,b.pos]
  subst M
  exact ⟨rfl,rfl,regular_congruent p q a b⟩

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/InteriorDissection.lean
-- import hoisted: import PolygonDissection.Research.RegularDissection
-- import hoisted: import PolygonDissection.Research.Filling.Coarsen
-- import hoisted: import PolygonDissection.Research.Filling.Atomize

/-! # At most three pieces with connected interiors

Each piece may have holes and zero-width appendages. The last
statements also permit open and mixed boundary conventions, and
count connected components of interiors before taking closures.
-/
namespace PolygonDissection.Research.RowGraph
open ProblemStatement RegularHull
noncomputable section

variable {H G : Set Plane} {m n k : ℕ} {L M : ℝ}
    (p : SimplePolygon H) (q : SimplePolygon G)
    (a : Regular H m L) (b : Regular G n M)
include p q a b

theorem no_three_regular_interior (ne : m ≠ n) :
    ¬ AtMostThree InteriorConnectedPolygon H G :=
  fun d => no_three_regular p q a b ne (Filling.reduce p q d)

theorem regular_polygon_four_interior (ne : m ≠ n)
    (d : CommonDissection InteriorConnectedPolygon H G k) : 4 ≤ k :=
  le_of_not_gt fun h => no_three_regular_interior p q a b ne ⟨k,by omega,d⟩

theorem small_regular_congruent_interior
    (d : AtMostThree InteriorConnectedPolygon H G) : m = n ∧ L = M ∧ RigidImage H G :=
  small_regular_congruent p q a b (Filling.reduce p q d)

/-- The lower bound and its converse, including unequal scales
at the same number of sides. -/
theorem small_regular_iff : AtMostThree SimplePolygon H G ↔ m = n ∧ L = M := by
  refine ⟨fun d => (small_regular_congruent p q a b d).imp_right And.left,?_⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨1,by decide,Filling.one_piece p (regular_congruent p q a b)⟩

theorem small_regular_iff_interior :
    AtMostThree InteriorConnectedPolygon H G ↔ m = n ∧ L = M :=
  (Filling.at_most_iff p q (n := 3) le_rfl).trans (small_regular_iff p q a b)

omit p q a b in
/-- The input is just two centres, nonzero radius vectors and different
side counts of at least three. -/
theorem RegularHull.no_three_interior {c d x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hm : 3 ≤ m) (hn : 3 ≤ n) (ne : m ≠ n) :
    ¬ AtMostThree InteriorConnectedPolygon (polygon c x m) (polygon d y n) :=
  no_three_regular_interior (simple c hx hm) (simple d hy hn)
    (regular c hx hm) (regular d hy hn) ne

/-- Finite segment covers suffice. The count refers to connected
components of interiors, not the number of piece labels. The
finiteness of each component type is proved in `Filling.components_finite`. -/
theorem regular_components {ι : Type*} [Fintype ι] {P : ι → Set Plane}
    (ne : m ≠ n) (f : ι → RigidMotion)
    (seg : ∀ i, Filling.SegmentCover (frontier (P i)))
    (left : (⋃ i, P i) = H) (right : (⋃ i, (f i).toEquiv '' P i) = G)
    (dis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (moved : Pairwise (fun i j =>
      Disjoint (interior ((f i).toEquiv '' P i)) (interior ((f j).toEquiv '' P j)))) :
    4 ≤ ∑ i, Nat.card (ConnectedComponents (interior (P i))) :=
  regular_polygon_four_interior p q a b ne
    (Filling.atomize p q f seg left right dis moved)

/-- A piece can include or exclude any part of its boundary. It need
not be closed and may even have empty interior. -/
theorem regular_polygon_four_of_preconnected (ne : m ≠ n)
    (d : CommonDissection (fun A => Filling.SegmentCover (frontier A) ∧
      IsPreconnected (interior A)) H G k) : 4 ≤ k := by
  obtain ⟨_,h,c⟩ := Filling.reduce_components p q d
  exact (regular_polygon_four_interior p q a b ne c).trans h

omit p q a b in
theorem RegularHull.no_three_of_preconnected {c d x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hm : 3 ≤ m) (hn : 3 ≤ n) (ne : m ≠ n) :
    ¬ AtMostThree (fun A => Filling.SegmentCover (frontier A) ∧ IsPreconnected (interior A))
        (polygon c x m) (polygon d y n) := by
  rintro ⟨k,h,e⟩
  have := regular_polygon_four_of_preconnected (simple c hx hm) (simple d hy hn)
    (regular c hx hm) (regular d hy hn) ne e
  omega

end
end PolygonDissection.Research.RowGraph
end
