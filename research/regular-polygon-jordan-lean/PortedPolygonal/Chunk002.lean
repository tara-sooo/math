-- MODIFIED source layout / imports for Lean 4.32.2 by the RegularJordan port.
-- Based on Kaito Ariga, kanicoro0/regular-polygon-dissection, 757b4a18eea87584707afe09edc34cd3d36325cd.
-- Apache-2.0. See the vendor license and attribution.
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith
import PolygonDissection.ProblemStatement
import PortedPolygonal.Chunk000
import PortedPolygonal.Chunk001

section
-- Source: PolygonDissection/LeafGeometricPairing.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.LeafTrueEdges
-- import hoisted: import PolygonDissection.LeafSlotPairing

/-! Finite gluing on the disjoint union of two actual oriented edge sets.
All premises concern endpoint data. No chosen boundary path, direction
phase, angle certificate, or root is needed to obtain the leaf matching. -/
namespace PolygonDissection.LeafGeometricPairing
open ProblemStatement LeafTrueEdges LeafPairTransport LeafSlotPairing
noncomputable section

variable {X Y : Type*} (e : X ≃ Y) (rev : X → Bool)

def across : X ⊕ Y → X ⊕ Y
  | Sum.inl x => Sum.inr (e x)
  | Sum.inr y => Sum.inl (e.symm y)

def acrossReverse : X ⊕ Y → Bool
  | Sum.inl x => rev x
  | Sum.inr y => rev (e.symm y)

theorem across_involutive : Function.Involutive (across e) := by
  intro a
  cases a <;> simp [across]

theorem across_free (a : X ⊕ Y) : across e a ≠ a := by
  cases a <;> simp [across]

theorem across_reverse (a : X ⊕ Y) :
    acrossReverse e rev (across e a) = acrossReverse e rev a := by
  cases a <;> simp [across,acrossReverse]

def placement : X ⊕ Y → Bool
  | Sum.inl _ => false
  | Sum.inr _ => true

def starts (px : X → Plane) (py : Y → Plane) : X ⊕ Y → Plane
  | Sum.inl x => px x
  | Sum.inr y => py y

theorem opposite_length {Z B : Type*} (p q : Z → Plane) (side : Z → B)
    {a b : Z} (h : opposite p q side a b) :
    sqDist (p b) (q b) = sqDist (p a) (q a) := by
  rw [← h.2.2,← h.2.1]
  unfold sqDist
  ring

theorem overlap_length {Z B : Type*} (p q : Z → Plane) (side : Z → B)
    (hu : ∀ a b c, opposite p q side a b →
      opposite p q side a c → b = c) (a : Z) :
    sqDist (p (overlap p q side a)) (q (overlap p q side a)) =
      sqDist (p a) (q a) := by
  classical
  by_cases h : ∃ b, opposite p q side a b
  · obtain ⟨b,hb⟩ := h
    rw [overlap_of_opposite p q side hu hb]
    exact opposite_length p q side hb
  · unfold overlap
    rw [dif_neg h]

/-- The length invariant and lifted endpoint reach are delivered by the
same leaf matching, not by separate choices. -/
theorem pairing_with_length {Z B : Type*} [Fintype Z]
    (C : Z → Z) (revC : Z → Bool) (p q : Z → Plane) (side : Z → B)
    (hC : Function.Involutive C) (hfree : ∀ a, C a ≠ a)
    (hr : ∀ a, revC (C a) = revC a)
    (hLen : ∀ a, sqDist (p (C a)) (q (C a)) = sqDist (p a) (q a))
    (hu : ∀ a b c, opposite p q side a b →
      opposite p q side a c → b = c) :
    let I := overlap p q side
    ∃ f : Leaf I → Leaf I, ∃ revL : Leaf I → Bool,
      (∀ a, f a ≠ a) ∧ Function.Involutive f ∧
      (∀ a, revL (f a) = revL a) ∧
      (∀ a, sqDist (p (f a).val) (q (f a).val) =
        sqDist (p a.val) (q a.val)) ∧
      (∀ a b, Reach (lift C revC) (lift I (exactReverse I)) (a.val,b)
        ((f a).val,Bool.xor b (revL a))) := by
  try dsimp only
  obtain ⟨f,r,hf,hi,hr',hreach,hslot⟩ :=
    LeafComponentCount.pairing_data_of_involutions C (overlap p q side) revC
      hC (overlap_involutive p q side hu) hfree hr
  refine ⟨f,r,hf,hi,hr',?_,hslot⟩
  intro a
  exact reach_invariant C (overlap p q side)
    (fun x => sqDist (p x) (q x)) hLen (overlap_length p q side hu) (hreach a)

/-- Two actual placements: the only remaining cross-placement input
is the endpoint-preserving/reversing equivalence of the true edges. -/
theorem across_length (px qx : X → Plane) (py qy : Y → Plane)
    (h : ∀ x, sqDist (py (e x)) (qy (e x)) = sqDist (px x) (qx x))
    (a : X ⊕ Y) :
    sqDist (starts px py (across e a)) (starts qx qy (across e a)) =
      sqDist (starts px py a) (starts qx qy a) := by
  cases a with
  | inl x => exact h x
  | inr y =>
    change sqDist (px (e.symm y)) (qx (e.symm y)) = sqDist (py y) (qy y)
    simpa only [Equiv.apply_symm_apply] using (h (e.symm y)).symm

end
end PolygonDissection.LeafGeometricPairing
end

section
-- Source: PolygonDissection/LeafTreeCore.lean
-- import hoisted: import PolygonDissection.LeafSupportRank

/-! A single C/I core on a tree component: two distinct leaf vertices
are forced by its edge support. C and I act on the original slots;
the support graph is merely their image, not a new traversal. -/
namespace PolygonDissection.LeafTreeCore
open Set LeafPairTransport LeafTreeSupport LeafSupportRank
noncomputable section

variable {V E D : Type*} [Fintype V] [Fintype E] [Fintype D]
  [DecidableEq V] [DecidableEq E]
variable (u v : E → V) (vertex : D → V) (edge : D → E)
variable (C I : D → D) (r : D)

abbrev Core := {d : D // Reach C I r d}

def coreC (d : Core C I r) : Core C I r :=
  ⟨C d.val,d.property.tail (Or.inl rfl)⟩
def coreI (d : Core C I r) : Core C I r :=
  ⟨I d.val,d.property.tail (Or.inr rfl)⟩

def support : Finset E := by
  classical
  exact (Finset.univ : Finset E).filter (fun e => ∃ d : D, Reach C I r d ∧ edge d = e)

theorem support_mem (d : Core C I r) : edge d.val ∈ support edge C I r := by
  classical
  unfold support
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.val,d.property,rfl⟩

theorem support_occurs (e : SE (support edge C I r)) :
    ∃ d : Core C I r, edge d.val = e.val := by
  classical
  have h := e.property
  unfold support at h
  obtain ⟨d,hr,hd⟩ := (Finset.mem_filter.mp h).2
  exact ⟨⟨d,hr⟩,hd⟩

variable (hCedge : ∀ d, edge (C d) = edge d)
variable (hCends : ∀ d,
  (vertex d = u (edge d) ∧ vertex (C d) = v (edge d)) ∨
  (vertex d = v (edge d) ∧ vertex (C d) = u (edge d)))
variable (hIvertex : ∀ d, vertex (I d) = vertex d)
variable (hIdiff : ∀ d, I d ≠ d → edge (I d) ≠ edge d)

def supportEdge (d : Core C I r) : SE (support edge C I r) :=
  ⟨edge d.val,support_mem edge C I r d⟩

def supportVertex (d : Core C I r) : SV u v (support edge C I r) := by
  refine ⟨vertex d.val,?_⟩
  rcases hCends d.val with h | h
  · rw [h.1]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨edge d.val,support_mem edge C I r d,rfl⟩)
  · rw [h.1]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨edge d.val,support_mem edge C I r d,rfl⟩)

theorem supportVertex_surjective :
    Function.Surjective (supportVertex u v vertex edge C I r hCends) := by
  intro z
  have hz := z.property
  rcases Finset.mem_union.mp hz with hz | hz
  · obtain ⟨e,he,hz⟩ := Finset.mem_image.mp hz
    obtain ⟨d,hd⟩ := support_occurs edge C I r ⟨e,he⟩
    rcases hCends d.val with h | h
    · exact ⟨d,Subtype.ext (h.1.trans ((congrArg u hd).trans hz))⟩
    · exact ⟨coreC C I r d,Subtype.ext (h.2.trans ((congrArg u hd).trans hz))⟩
  · obtain ⟨e,he,hz⟩ := Finset.mem_image.mp hz
    obtain ⟨d,hd⟩ := support_occurs edge C I r ⟨e,he⟩
    rcases hCends d.val with h | h
    · exact ⟨coreC C I r d,Subtype.ext (h.2.trans ((congrArg v hd).trans hz))⟩
    · exact ⟨d,Subtype.ext (h.1.trans ((congrArg v hd).trans hz))⟩

include hCends hIvertex hIdiff in
/-- Under ambient tree rank, the original reachable slots include
two fixed I-slots at distinct vertices. No assumptions on the
connectedness or shape of the support are used. -/
theorem core_two_leaves
    (hconn : ∀ x, Relation.ReflTransGen (ReducedIncidence.Adj u v) (vertex r) x)
    (htree : Fintype.card E + 1 = Fintype.card V) :
    ∃ a b : D, Reach C I r a ∧ Reach C I r b ∧
      I a = a ∧ I b = b ∧ vertex a ≠ vertex b := by
  let S := support edge C I r
  let vr := supportVertex u v vertex edge C I r hCends
  let er := supportEdge edge C I r
  let z := vr ⟨r,Relation.ReflTransGen.refl⟩
  have hconn' : ∀ x, Relation.ReflTransGen (ReducedIncidence.Adj u v) z.val x := hconn
  have hcount := support_count u v S z (ambient_tree_injective u v z.val hconn' htree)
  have hIv : ∀ d, vr (coreI C I r d) = vr d :=
    fun d => Subtype.ext (hIvertex d.val)
  have hIe : ∀ d, coreI C I r d ≠ d → er (coreI C I r d) ≠ er d := by
    intro d hn he
    apply hIdiff d.val (fun h => hn (Subtype.ext h))
    exact congrArg Subtype.val he
  have hslot : ∀ d, incident (src u v S) (dst u v S) (vr d) (er d) := by
    intro d
    rcases hCends d.val with h | h
    · exact Or.inl (Subtype.ext h.1.symm)
    · exact Or.inr (Subtype.ext h.1.symm)
  obtain ⟨a,b,ha,hb,hab⟩ := two_leaves_distinct_vertices
    (src u v S) (dst u v S) vr er (coreI C I r)
    hIv hIe hslot (Fintype.card_pos_iff.mpr ⟨z⟩)
    hcount (incident_support u v S) (supportVertex_surjective u v vertex edge C I r hCends)
  exact ⟨a.val,b.val,a.property,b.property,congrArg Subtype.val ha,
    congrArg Subtype.val hb,fun h => hab (Subtype.ext h)⟩

include hCends hIvertex hIdiff in
/-- Both standard uses: no leafless core in a tree; any two distinct
reachable leaf slots have different vertex labels. The latter uses
the previously verified unique-other theorem, not an ordered path. -/
theorem tree_leaf_pair_distinct
    (hC : Function.Involutive C) (hI : Function.Involutive I)
    (hfree : ∀ d, C d ≠ d)
    (hconn : ∀ x, Relation.ReflTransGen (ReducedIncidence.Adj u v) (vertex r) x)
    (htree : Fintype.card E + 1 = Fintype.card V)
    (a b : Leaf I) (ha : Reach C I r a.val) (hb : Reach C I r b.val)
    (hne : a ≠ b) : vertex a.val ≠ vertex b.val := by
  obtain ⟨x,y,hx,hy,hIx,hIy,hxy⟩ :=
    core_two_leaves u v vertex edge C I r hCends hIvertex hIdiff hconn htree
  let xx : Leaf I := ⟨x,hIx⟩
  let yy : Leaf I := ⟨y,hIy⟩
  have hU := LeafComponentCount.uniqueOther_of_involutions C I hC hI hfree
  have hab : Reach C I a.val b.val :=
    (reach_symmetric C I hC hI ha).trans hb
  have H (z : Leaf I) (hz : Reach C I r z.val) : z = a ∨ z = b := by
    by_cases he : z = a
    · exact Or.inl he
    · exact Or.inr ((partner_eq C I hU a z he
        ((reach_symmetric C I hC hI ha).trans hz)).symm.trans
        (partner_eq C I hU a b hne.symm hab))
  rcases H xx hx with hx' | hx' <;> rcases H yy hy with hy' | hy'
  · exact False.elim (hxy (congrArg (fun z : Leaf I => vertex z.val) (hx'.trans hy'.symm)))
  · intro h
    apply hxy
    exact (congrArg (fun z : Leaf I => vertex z.val) hx').trans
      (h.trans (congrArg (fun z : Leaf I => vertex z.val) hy').symm)
  · intro h
    apply hxy
    exact (congrArg (fun z : Leaf I => vertex z.val) hx').trans
      (h.symm.trans (congrArg (fun z : Leaf I => vertex z.val) hy').symm)
  · exact False.elim (hxy (congrArg (fun z : Leaf I => vertex z.val) (hx'.trans hy'.symm)))

end
end PolygonDissection.LeafTreeCore
end

section
-- Source: PolygonDissection/LineBoundaryTransport.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.AffineSectorTransport

open Set
namespace PolygonDissection.LineBoundaryTransport
open LocalPolygonGeometry AffineSectorTransport
noncomputable section

theorem horizontal_segment (L R : ℝ) (h : L < R) :
    edgeSet (L,0) (R,0) = Icc L R ×ˢ ({0} : Set ℝ) := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    have h0 := mul_nonneg ht.1 (sub_nonneg.mpr (le_of_lt h))
    have h1 := mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr (le_of_lt h))
    constructor
    · constructor <;> dsimp [GeometricSubdivision.edgePoint] <;> linarith
    · simp [GeometricSubdivision.edgePoint]
  · rintro ⟨hz,hzero⟩
    have hy : z.2 = 0 := hzero
    let t := (z.1-L)/(R-L)
    have hd : 0 < R-L := sub_pos.mpr h
    refine ⟨t,⟨div_nonneg (sub_nonneg.mpr hz.1) (le_of_lt hd), ?_⟩,?_⟩
    · exact (div_le_one hd).mpr (sub_le_sub_right hz.2 L)
    · apply Prod.ext
      · dsimp [t,GeometricSubdivision.edgePoint]
        field_simp [ne_of_gt hd] <;> ring
      · simp [GeometricSubdivision.edgePoint,hy]

theorem edge_symmetric (a b : Plane) : edgeSet a b = edgeSet b a := by
  have h : ∀ a b : Plane, edgeSet a b ⊆ edgeSet b a := by
    intro a b z hz
    obtain ⟨t,ht,rfl⟩ := hz
    refine ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,?_⟩
    apply Prod.ext <;> dsimp [GeometricSubdivision.edgePoint] <;> ring
  exact Set.Subset.antisymm (h a b) (h b a)

theorem horizontal_split {L R : ℝ} (hL : L < 0) (hR : 0 < R) :
    edgeSet (L,0) (0,0) ∪ edgeSet (0,0) (R,0) = Icc L R ×ˢ ({0} : Set ℝ) := by
  rw [horizontal_segment L 0 hL,horizontal_segment 0 R hR]
  ext z
  simp only [mem_union,mem_prod,mem_Icc,mem_singleton_iff]
  constructor
  · rintro (⟨⟨hl,hz⟩,hy⟩ | ⟨⟨hz,hr⟩,hy⟩)
    · exact ⟨⟨hl,le_trans hz hR.le⟩,hy⟩
    · exact ⟨⟨le_trans hL.le hz,hr⟩,hy⟩
  · rintro ⟨⟨hl,hr⟩,hy⟩
    rcases le_total z.1 0 with hz | hz
    · exact Or.inl ⟨⟨hl,hz⟩,hy⟩
    · exact Or.inr ⟨⟨hz,hr⟩,hy⟩

theorem interval_in_box {L R r : ℝ} (hL : r ≤ -L) (hR : r ≤ R) :
    LocalSectors.box r ∩ (Icc L R ×ˢ ({0} : Set ℝ)) =
      LocalSectors.box r ∩ {z : Plane | z.2 = 0} := by
  ext z
  constructor
  · exact fun ⟨hz,_,hy⟩ => ⟨hz,hy⟩
  · rintro ⟨hz,hy⟩
    refine ⟨hz,⟨?_,?_⟩,hy⟩
    · have := hz.1.1; linarith
    · exact (le_of_lt hz.1.2).trans hR

/-- A single interval crossing the origin covers both flat vertices and points
in edge interiors. Its local sides are transported to the original plane. -/
theorem line_interval_local_sides (P : Set Plane) (F : Plane ≃ₜ Plane)
    (N : Set Plane) (hN : IsOpen N) (hpN : F (0,0) ∈ N)
    (L R : ℝ) (hL : L < 0) (hR : 0 < R)
    (hboundary : N ∩ frontier P = N ∩ F '' (Icc L R ×ˢ ({0} : Set ℝ))) :
    ∃ U A B : Set Plane, IsOpen U ∧ F (0,0) ∈ U ∧
      IsPreconnected A ∧ IsPreconnected B ∧ U \ frontier P = A ∪ B ∧
      U ∩ frontier P ⊆ closure A ∧ U ∩ frontier P ⊆ closure B := by
  have hopen : IsOpen (F ⁻¹' N) := F.isOpen_preimage.mpr hN
  obtain ⟨ε,hε,hεN⟩ := Metric.isOpen_iff.mp hopen (0,0) hpN
  let r := min ε (min (-L) R)
  have hr : 0 < r := lt_min hε (lt_min (neg_pos.mpr hL) hR)
  have hbox : LocalSectors.box r ⊆ F ⁻¹' N := by
    rw [box_eq_ball]
    exact (Metric.ball_subset_ball (min_le_left ε _)).trans hεN
  have hnorm : LocalSectors.box r ∩ frontier (F ⁻¹' P) =
      LocalSectors.box r ∩ {z : Plane | z.2 = 0} := by
    rw [← interval_in_box ((min_le_right ε _).trans (min_le_left (-L) R))
      ((min_le_right ε _).trans (min_le_right (-L) R)),← F.preimage_frontier]
    ext z
    apply and_congr_right
    intro hz
    have hn : F z ∈ N := hbox hz
    have he := Set.ext_iff.mp hboundary (F z)
    simpa only [mem_inter_iff,hn,true_and,mem_preimage,F.injective.mem_set_image] using he
  have hs := straight_local_sides (F ⁻¹' P) hr hnorm
  have ht := transport_two_sides F (frontier (F ⁻¹' P)) (0,0) hs
  have hΓ : F '' frontier (F ⁻¹' P) = frontier P := by
    rw [F.image_frontier,image_preimage_eq P F.surjective]
  simpa only [hΓ] using ht

/-- A point strictly between the endpoints uses one horizontal interval in its
perpendicular affine chart. No separate edge-splitting construction is needed. -/
theorem interior_edge_local_sides (P : Set Plane) (a b p : Plane)
    (hab : a ≠ b) (hp : p ∈ edgeSet a b) (hpa : p ≠ a) (hpb : p ≠ b)
    (N : Set Plane) (hN : IsOpen N) (hpN : p ∈ N)
    (hboundary : N ∩ frontier P = N ∩ edgeSet a b) :
    ∃ U A B : Set Plane, IsOpen U ∧ p ∈ U ∧
      IsPreconnected A ∧ IsPreconnected B ∧ U \ frontier P = A ∪ B ∧
      U ∩ frontier P ⊆ closure A ∧ U ∩ frontier P ⊆ closure B := by
  obtain ⟨t,ht,he⟩ := hp
  have ht0 : 0 < t := by
    by_contra h
    have hz : t = 0 := le_antisymm (le_of_not_gt h) ht.1
    apply hpa
    rw [← he,hz]
    simp [GeometricSubdivision.edgePoint]
  have ht1 : t < 1 := by
    by_contra h
    have hz : t = 1 := le_antisymm ht.2 (le_of_not_gt h)
    apply hpb
    rw [← he,hz]
    simp [GeometricSubdivision.edgePoint]
  let u : Plane := (b.1-a.1,b.2-a.2)
  let Ju : Plane := (-u.2,u.1)
  have hu : u ≠ 0 := by
    intro h
    apply hab
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    apply Prod.ext <;> dsimp [u] at hx hy <;> linarith
  let F := chart p u Ju (ne_of_gt (perpendicular_det_pos u hu))
  have hF0 : F (0,0) = p := by ext <;> simp [F,chart,affine]
  have hFa : F (-t,0) = a := by
    apply Prod.ext <;> dsimp [F,chart,affine,u,Ju]
    all_goals rw [← he]; dsimp [GeometricSubdivision.edgePoint]; ring
  have hFb : F (1-t,0) = b := by
    apply Prod.ext <;> dsimp [F,chart,affine,u,Ju]
    all_goals rw [← he]; dsimp [GeometricSubdivision.edgePoint]; ring
  have hseg : F '' (Icc (-t) (1-t) ×ˢ ({0} : Set ℝ)) = edgeSet a b := by
    rw [← horizontal_segment (-t) (1-t) (by linarith)]
    change affine p u Ju '' edgeSet (-t,0) (1-t,0) = _
    rw [affine_image_edge]
    change edgeSet (F (-t,0)) (F (1-t,0)) = _
    rw [hFa,hFb]
  have result := line_interval_local_sides P F N hN (by simpa only [hF0] using hpN)
    (-t) (1-t) (by linarith) (by linarith) (by simpa only [hseg] using hboundary)
  simpa only [hF0] using result

end
end PolygonDissection.LineBoundaryTransport

#print axioms PolygonDissection.LineBoundaryTransport.horizontal_segment

#print axioms PolygonDissection.LineBoundaryTransport.edge_symmetric

#print axioms PolygonDissection.LineBoundaryTransport.horizontal_split

#print axioms PolygonDissection.LineBoundaryTransport.interval_in_box

#print axioms PolygonDissection.LineBoundaryTransport.line_interval_local_sides

#print axioms PolygonDissection.LineBoundaryTransport.interior_edge_local_sides
end

section
-- Source: PolygonDissection/PolygonBoundaryConnected.lean
-- import hoisted: import PolygonDissection.AffineSectorTransport

open Set
namespace PolygonDissection.PolygonBoundaryConnected
open LocalPolygonGeometry

theorem right_endpoint_mem (a b : ℝ × ℝ) : b ∈ edgeSet a b := by
  refine ⟨1, ⟨zero_le_one,le_refl 1⟩, ?_⟩
  simp [GeometricSubdivision.edgePoint]

theorem edge_preconnected (a b : ℝ × ℝ) : IsPreconnected (edgeSet a b) := by
  apply (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).isPreconnected.image
  exact (((continuous_const.add (continuous_id.mul continuous_const)).prodMk
    (continuous_const.add (continuous_id.mul continuous_const))) :
      Continuous (GeometricSubdivision.edgePoint a b)).continuousOn

/-- The boundary of a finite edge chain is preconnected by shared endpoints. -/
theorem chain_preconnected (v : ℕ → ℝ × ℝ) (n : ℕ) :
    IsPreconnected (⋃ i ∈ Finset.range n, edgeSet (v i) (v (i+1))) := by
  induction n with
  | zero => simpa using (isPreconnected_empty : IsPreconnected (∅ : Set (ℝ × ℝ)))
  | succ n ih =>
    rw [Finset.range_add_one]
    simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
    by_cases hn : n = 0
    · subst n
      simpa using edge_preconnected (v 0) (v 1)
    · apply IsPreconnected.union (v n) (left_endpoint_mem _ _) _ (edge_preconnected _ _) ih
      have hi : n-1 ∈ Finset.range n := Finset.mem_range.mpr (Nat.sub_lt (Nat.pos_of_ne_zero hn) (by decide))
      apply mem_iUnion₂.mpr
      refine ⟨n-1,hi,?_⟩
      have he : n-1+1 = n := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)
      rw [he]
      exact right_endpoint_mem _ _

/-- The boundary-connectedness obligation follows directly from its finite
edge-chain presentation. The closing edge may return to the first vertex. -/
theorem boundary_preconnected (P : Set (ℝ × ℝ)) (v : ℕ → ℝ × ℝ) (n : ℕ)
    (hboundary : frontier P = ⋃ i ∈ Finset.range n, edgeSet (v i) (v (i+1))) :
    IsPreconnected (frontier P) := by
  rw [hboundary]
  exact chain_preconnected v n

/-- Compactness supplies the proper-interior hypothesis in the plane. -/
theorem compact_interior_ne_univ (P : Set (ℝ × ℝ)) (hP : IsCompact P) :
    interior P ≠ univ := by
  intro h
  have hPu : P = univ := Set.eq_univ_of_univ_subset (by rw [← h]; exact interior_subset)
  exact hP.ne_univ hPu

end PolygonDissection.PolygonBoundaryConnected

#print axioms PolygonDissection.PolygonBoundaryConnected.right_endpoint_mem

#print axioms PolygonDissection.PolygonBoundaryConnected.edge_preconnected

#print axioms PolygonDissection.PolygonBoundaryConnected.chain_preconnected

#print axioms PolygonDissection.PolygonBoundaryConnected.boundary_preconnected

#print axioms PolygonDissection.PolygonBoundaryConnected.compact_interior_ne_univ
end

section
-- Source: PolygonDissection/Research/RowGraph/Blocks.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Subtrack

/-! # Restricting the measured links to an actual connected component -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport
open scoped Classical BigOperators
noncomputable section

variable {I : Type*}

namespace Wiring
variable (W : Wiring I)

def Related (i j : I) := W.next i = j ∨ W.swap i = j

abbrev Block := Quotient (Relation.EqvGen.setoid W.Related)
def block : I → W.Block := Quotient.mk _

theorem block_eq (i j) : W.block i = W.block j ↔ Relation.EqvGen W.Related i j :=
  Quotient.eq

@[simp] theorem block_next (i : I) : W.block (W.next i) = W.block i :=
  ((W.block_eq _ _).mpr (.rel _ _ (.inl rfl))).symm
@[simp] theorem block_swap (i : I) : W.block (W.swap i) = W.block i :=
  ((W.block_eq _ _).mpr (.rel _ _ (.inr rfl))).symm
@[simp] theorem block_prev (i : I) : W.block (W.next.symm i) = W.block i :=
  by rw [← W.block_next (W.next.symm i),Equiv.apply_symm_apply]

abbrev Within (b : W.Block) := {i // W.block i = b}
variable (b : W.Block)
theorem inhabited : Nonempty (W.Within b) := by
  obtain ⟨i,rfl⟩ := Quotient.mk_surjective b
  exact ⟨⟨i,rfl⟩⟩

def part : Wiring (W.Within b) where
  next := W.next.subtypePerm (fun _ => by rw [W.block_next])
  l x := W.l x.val
  r x := W.r x.val
  kind x := W.kind x.val
  swap x := ⟨W.swap x.val,(W.block_swap x.val).trans x.property⟩
  flip x := W.flip x.val
  swap_inv x := Subtype.ext (W.swap_inv x.val)
  swap_ne x e := W.swap_ne x.val (congrArg Subtype.val e)
  flip_swap x := W.flip_swap x.val
  iso x := W.iso x.val

theorem embedding : Track.Embeds (W.part b).toTrack W.toTrack Subtype.val :=
  ⟨Subtype.val_injective,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem ordered_part [Finite I] {α : ℝ} (ok : W.Ordered α) : (W.part b).Ordered α :=
  (W.embedding b).ordered ok

theorem connected_part : (W.part b).Connected := by
  have lift {i j : I} (e : Relation.EqvGen W.Related i j) :
      ∀ (hi : W.block i = b) (hj : W.block j = b),
        Relation.EqvGen (W.part b).Related ⟨i,hi⟩ ⟨j,hj⟩ := by
    induction e with
    | rel i j u =>
      intro hi hj
      exact .rel _ _ (u.imp (fun c => Subtype.ext c) (fun c => Subtype.ext c))
    | refl => exact fun _ _ => .refl _
    | symm _ _ _ h => exact fun hi hj => .symm _ _ (h hj hi)
    | trans i k j e _ a c =>
      intro hi hj
      have hk := ((W.block_eq _ _).mpr e).symm.trans hi
      exact .trans _ _ _ (a hi hk) (c hk hj)
  exact fun x y => lift ((W.block_eq _ _).mp (x.property.trans y.property.symm)) x.property y.property

def includePort (d : W.Within b × Bool) : I × Bool := (d.1.val,d.2)

theorem include_inj : Function.Injective (W.includePort b) :=
  fun _ _ e => Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (fun t : I × Bool => t.2) e)

theorem include_move (d) : W.includePort b ((W.part b).move d) = W.move (W.includePort b d) := rfl

theorem include_link (d) : W.includePort b ((W.part b).join d) = W.join (W.includePort b d) := by
  suffices ∀ i t, W.includePort b ((W.part b).join ((W.part b).port i t)) =
      W.join (W.includePort b ((W.part b).port i t)) from
    (W.part b).port_at d ▸ this ((W.part b).node d) d.2
  intro i t
  have map (s) : W.includePort b ((W.part b).port i s) = W.port i.val s := by cases s <;> rfl
  rw [Track.join_port,map,Track.join_port]
  by_cases h : W.gap i.val
  · rw [if_pos h,if_pos ((W.embedding b).gap i |>.mp h),map]
  rw [if_neg h,if_neg (mt ((W.embedding b).gap i).mpr h),map]

theorem include_reach (x : W.Within b × Bool) (y : I × Bool) :
    Reach W.move W.join (W.includePort b x) y ↔
      ∃ z, Reach (W.part b).move (W.part b).join x z ∧ W.includePort b z = y := by
  constructor
  · intro r
    induction r with
    | refl => exact ⟨_,.refl,rfl⟩
    | tail _ step ih =>
      obtain ⟨z,hz,rfl⟩ := ih
      rcases step with e|e
      · exact ⟨_,hz.tail (.inl rfl),(W.include_move b z).trans e.symm⟩
      exact ⟨_,hz.tail (.inr rfl),(W.include_link b z).trans e.symm⟩
  rintro ⟨z,hz,rfl⟩
  exact map_reach _ _ _ _ _ (W.include_move b) (W.include_link b) hz

theorem reach_iff (x y : W.Within b × Bool) :
    Reach W.move W.join (W.includePort b x) (W.includePort b y) ↔
    Reach (W.part b).move (W.part b).join x y := by
  rw [W.include_reach]
  exact ⟨fun ⟨_,hz,e⟩ => W.include_inj b e ▸ hz,fun e => ⟨_,e,rfl⟩⟩

theorem block_move (d : I × Bool) : W.block (W.move d).1 = W.block d.1 := W.block_swap _

theorem block_join (d : I × Bool) : W.block (W.join d).1 = W.block d.1 := by
  let p : W.Within (W.block d.1) × Bool := (⟨d.1,rfl⟩,d.2)
  have a : W.block (W.includePort _ ((W.part _).join p)).1 = W.block d.1 :=
    ((W.part _).join p).1.property
  rw [include_link] at a
  exact a

end Wiring

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/ShoreCounts.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.RowGraph.WalkData

/-! # Separating odd returns on the two shores from odd closed circuits -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)

/-- Intrinsic counts on a wiring, independent of the chosen reading. -/
def sides (k : Bool) := W.tally (fun d => d.visits k) / 2
def crossings := W.tally WalkData.crosses / 2
def oddEnds (k : Bool) := W.tally (fun d => if 0 < d.visits k then d.odd else 0)
def oddCycles := W.tally (fun d => if d.Closed then d.odd else 0)
def toll : ℕ := if W.Both ∧ W.crossings = 0 then 1 else 0
def circuits := W.oddCycles + (if W.EvenCycles ∧ W.Loop then 2 else 0)
def bill := W.crossings + W.oddEnds false + W.oddEnds true + W.circuits + 2 * W.toll

theorem odd_split : W.tally WalkData.odd = W.oddEnds false + W.oddEnds true + W.oddCycles := by
  unfold oddEnds oddCycles tally
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  simp only [WalkData.Closed,WalkData.odd,WalkData.Mixed]
  split_ifs <;> omega

theorem odd_le : W.tally WalkData.odd ≤ W.tally WalkData.marks := by
  apply sum_le_sum
  intro c _
  unfold WalkData.odd
  split <;> omega

theorem odd_ends_zero (k) : W.oddEnds k = 0 ↔ W.Clean k := by
  unfold oddEnds tally
  constructor
  · intro h c t
    simpa [t] using (sum_eq_zero_iff.mp h c (mem_univ c))
  exact fun h => sum_eq_zero (fun i _ => by (try dsimp only); split; exact h _ ‹_›; rfl)

theorem odd_cycles_zero : W.oddCycles = 0 ↔ W.EvenCycles := by
  unfold oddCycles tally
  constructor
  · intro h c t
    simpa only [if_pos t] using (sum_eq_zero_iff.mp h c (mem_univ c))
  exact fun h => sum_eq_zero (fun i _ => by (try dsimp only); split; exact h _ ‹_›; rfl)

theorem no_ends {k} (n : ¬W.Meets k) : W.oddEnds k = 0 :=
  (W.odd_ends_zero k).mpr (fun c t => (n ⟨c,t⟩).elim)

theorem no_cross {k} (n : ¬W.Meets k) : W.NoCrossing := by
  intro c
  apply if_neg
  intro h
  exact n ⟨c,by cases k; exact h.1; exact h.2⟩

theorem crossings_zero (n : W.NoCrossing) : W.crossings = 0 := by
  simp [crossings,tally,n _]

theorem pure_count (n : ¬W.Both) : W.crossings = 0 ∧ W.toll = 0 := by
  rw [toll,if_neg (fun h => n h.1)]
  refine ⟨W.crossings_zero ?_,rfl⟩
  by_cases l : W.Meets false
  · exact W.no_cross (k := true) (fun t => n ⟨l,t⟩)
  exact W.no_cross l

theorem toll_pos (m : W.Both) : 1 ≤ W.crossings + W.toll := by
  rw [toll]
  split <;> simp_all only [true_and] <;> omega

theorem odd_of_single (nc : W.NoCrossing) (one : W.tally WalkData.marks = 1) :
    0 < W.tally WalkData.odd := by
  by_contra! n
  have even (c) (_ : c ∈ (univ : Finset W.cut.Class)) : 2 ∣ (W.record c).marks := by
    have p : (W.record c).odd ≤ W.tally WalkData.odd :=
      single_le_sum (f := fun j => (W.record j).odd) (fun _ _ => Nat.zero_le _) (mem_univ _)
    rw [WalkData.odd_eq _ (nc c)] at p
    omega
  have k : 2 ∣ W.tally WalkData.marks := dvd_sum even
  omega

end Wiring

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/LeafVDComponent.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.LeafVDComponentBase
-- import hoisted: import PolygonDissection.LeafTreeCore

/-! Tree-support extension of the common component restriction.
The graph, rank and component reachability are defined once in
LeafVDComponentBase and imported by both branches. -/
namespace PolygonDissection.LeafVDComponent
open ReducedIncidence LeafPairTransport
noncomputable section

variable {V E D : Type*}
variable (u v : E → V) (root : V)

section Slots
variable (vertex : D → V) (edge : D → E) (C I : D → D)
variable (hCends : ∀ d,
  (vertex d = u (edge d) ∧ vertex (C d) = v (edge d)) ∨
  (vertex d = v (edge d) ∧ vertex (C d) = u (edge d)))
variable (hIvertex : ∀ d, vertex (I d) = vertex d)
variable (hIdiff : ∀ d, I d ≠ d → edge (I d) ≠ edge d)

abbrev CD := {d : D // Connected u v root (vertex d)}


def slotVertex (d : CD u v root vertex) : CV u v root :=
  ⟨vertex d.val,d.property⟩
def slotEdge (d : CD u v root vertex) : CE u v root := by
  refine ⟨edge d.val,?_⟩
  rcases hCends d.val with h|h
  · exact h.1 ▸ d.property
  · exact (edge_connected_iff u v root _).mpr (h.1 ▸ d.property)
def slotC (d : CD u v root vertex) : CD u v root vertex :=
  ⟨C d.val,d.property.tail (C_adj u v vertex edge C hCends d.val)⟩
def slotI (d : CD u v root vertex) : CD u v root vertex :=
  ⟨I d.val,(hIvertex d.val).symm ▸ d.property⟩

theorem slotC_ends (d : CD u v root vertex) :
    (slotVertex u v root vertex d =
        src u v root (slotEdge u v root vertex edge C hCends d) ∧
      slotVertex u v root vertex (slotC u v root vertex edge C hCends d) =
        dst u v root (slotEdge u v root vertex edge C hCends d)) ∨
    (slotVertex u v root vertex d =
        dst u v root (slotEdge u v root vertex edge C hCends d) ∧
      slotVertex u v root vertex (slotC u v root vertex edge C hCends d) =
        src u v root (slotEdge u v root vertex edge C hCends d)) := by
  rcases hCends d.val with h|h
  · exact Or.inl ⟨Subtype.ext h.1,Subtype.ext h.2⟩
  · exact Or.inr ⟨Subtype.ext h.1,Subtype.ext h.2⟩

theorem slotI_vertex (d : CD u v root vertex) :
    slotVertex u v root vertex (slotI u v root vertex I hIvertex d) =
      slotVertex u v root vertex d :=
  Subtype.ext (hIvertex d.val)

include hIdiff in
theorem slotI_edge_ne (d : CD u v root vertex)
    (hn : slotI u v root vertex I hIvertex d ≠ d) :
    slotEdge u v root vertex edge C hCends (slotI u v root vertex I hIvertex d) ≠
      slotEdge u v root vertex edge C hCends d := by
  intro he
  exact hIdiff d.val (fun h => hn (Subtype.ext h)) (congrArg Subtype.val he)

include hCends hIvertex in
theorem slot_reach_mem {a b : D} (ha : Connected u v root (vertex a))
    (h : Reach C I a b) : Connected u v root (vertex b) := by
  induction h with
  | refl => exact ha
  | @tail b c _ hbc ih =>
    rcases hbc with h|h
    · rw [h]
      exact ih.tail (C_adj u v vertex edge C hCends b)
    · rw [h,hIvertex]
      exact ih

include hCends hIvertex in
theorem reach_restrict {a b : D} (ha : Connected u v root (vertex a))
    (h : Reach C I a b) :
    Reach (slotC u v root vertex edge C hCends)
      (slotI u v root vertex I hIvertex)
      ⟨a,ha⟩ ⟨b,slot_reach_mem u v root vertex edge C I hCends hIvertex ha h⟩ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hb hbc ih =>
    apply ih.tail
    rcases hbc with h|h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)

include hCends hIvertex hIdiff in
theorem tree_pair_distinct [Finite V] [Finite E] [Finite D]
    [Fintype (CV u v root)] [Fintype (CE u v root)]
    (htree : Fintype.card (CE u v root) + 1 = Fintype.card (CV u v root))
    (hC : Function.Involutive C) (hI : Function.Involutive I)
    (hfree : ∀ d, C d ≠ d)
    (a b : Leaf I) (ha : Connected u v root (vertex a.val))
    (hab : Reach C I a.val b.val) (hne : a ≠ b) :
    vertex a.val ≠ vertex b.val := by
  classical
  letI : Fintype (CD u v root vertex) := Fintype.ofFinite _
  let C' := slotC u v root vertex edge C hCends
  let I' := slotI u v root vertex I hIvertex
  let a' : Leaf I' := ⟨⟨a.val,ha⟩,Subtype.ext a.property⟩
  let b' : Leaf I' := ⟨⟨b.val,slot_reach_mem u v root vertex edge C I hCends hIvertex ha hab⟩,
    Subtype.ext b.property⟩
  have hc' : Function.Involutive C' := fun d => Subtype.ext (hC d.val)
  have hi' : Function.Involutive I' := fun d => Subtype.ext (hI d.val)
  have hf' : ∀ d, C' d ≠ d := fun d h => hfree d.val (congrArg Subtype.val h)
  have hn' : a' ≠ b' := fun h => hne (Subtype.ext (congrArg (fun z : Leaf I' => z.val.val) h))
  have hcroot : ∀ z, Relation.ReflTransGen (Adj (src u v root) (dst u v root))
      (slotVertex u v root vertex a'.val) z := by
    intro z
    exact (adj_reach_symm _ _ (connected u v root
      (slotVertex u v root vertex a'.val))).trans (connected u v root z)
  have h := LeafTreeCore.tree_leaf_pair_distinct
    (src u v root) (dst u v root) (slotVertex u v root vertex)
    (slotEdge u v root vertex edge C hCends) C' I' a'.val
    (slotC_ends u v root vertex edge C hCends)
    (slotI_vertex u v root vertex I hIvertex)
    (slotI_edge_ne u v root vertex edge C I hCends hIvertex hIdiff)
    hc' hi' hf' hcroot htree a' b' Relation.ReflTransGen.refl
    (reach_restrict u v root vertex edge C I hCends hIvertex ha hab) hn'
  exact fun he => h (Subtype.ext he)

include hCends hIvertex hIdiff in
theorem tree_core_has_leaf [Finite V] [Finite E] [Finite D]
    [Fintype (CV u v root)] [Fintype (CE u v root)]
    (htree : Fintype.card (CE u v root) + 1 = Fintype.card (CV u v root))
    (a : D) (ha : Connected u v root (vertex a)) :
    ∃ b : D, Reach C I a b ∧ I b = b := by
  classical
  letI : Fintype (CD u v root vertex) := Fintype.ofFinite _
  let C' := slotC u v root vertex edge C hCends
  let I' := slotI u v root vertex I hIvertex
  let a' : CD u v root vertex := ⟨a,ha⟩
  have hcroot : ∀ z, Relation.ReflTransGen (Adj (src u v root) (dst u v root))
      (slotVertex u v root vertex a') z := by
    intro z
    exact (adj_reach_symm _ _ (connected u v root
      (slotVertex u v root vertex a'))).trans (connected u v root z)
  obtain ⟨b,c,hb,hc,hIb,hIc,hne⟩ := LeafTreeCore.core_two_leaves
    (src u v root) (dst u v root) (slotVertex u v root vertex)
    (slotEdge u v root vertex edge C hCends) C' I' a'
    (slotC_ends u v root vertex edge C hCends)
    (slotI_vertex u v root vertex I hIvertex)
    (slotI_edge_ne u v root vertex edge C I hCends hIvertex hIdiff)
    hcroot htree
  refine ⟨b.val,?_,congrArg Subtype.val hIb⟩
  exact map_reach C I C' I' Subtype.val (fun _ => rfl) (fun _ => rfl) hb

end Slots

end
end PolygonDissection.LeafVDComponent
end

section
-- Source: PolygonDissection/Research/CornerDeletion/Components.lean
-- import hoisted: import PolygonDissection.LeafComponentRestriction

/-! # Euler characteristic of a finite multigraph on an active vertex set

The edge type counts occurrences, including parallel edges and loops. The
active set contains both endpoints of every edge. Isolated active vertices
give singleton components. We use the project's incidence connectivity and
cycle rank, with no valency or embedding assumption. -/

namespace PolygonDissection.Research.CornerDeletion
open LeafVDComponent
open scoped Classical BigOperators
noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] (u v : E → V)

/-- The finite version of the component key used in ShortEuler. -/
def component (x : V) : Finset V := Finset.univ.filter (Connected u v x)

omit [DecidableEq V] in
@[simp] theorem mem_component (x y : V) :
    y ∈ component u v x ↔ Connected u v x y := by simp [component]

omit [DecidableEq V] in
theorem component_eq_iff (x y : V) :
    component u v y = component u v x ↔ Connected u v x y := by
  constructor
  · intro eq
    have hy : y ∈ component u v y := (mem_component ..).mpr .refl
    rwa [eq,mem_component] at hy
  · intro h
    ext z
    simp only [mem_component]
    exact (connected_iff_of_reach u v x h z).symm

def components (A : Finset V) : Finset (Finset V) := A.image (component u v)

variable (A : Finset V) (hu : ∀ e, u e ∈ A) (hv : ∀ e, v e ∈ A)
include hu hv in
theorem component_subset {C : Finset V} (h : C ∈ components u v A) : C ⊆ A := by
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
  intro x hx
  rw [mem_component] at hx
  induction hx with
  | refl => exact hr
  | tail _ step _ =>
    obtain ⟨e,⟨_,rfl⟩|⟨rfl,_⟩⟩ := step
    · exact hv e
    · exact hu e

include hu hv in
theorem sum_components {M : Type*} [AddCommMonoid M] (f : V → M) :
    ∑ C ∈ components u v A, ∑ x ∈ C, f x = ∑ x ∈ A, f x := by
  have maps (x) (hx : x ∈ A) : component u v x ∈ components u v A :=
    Finset.mem_image_of_mem _ hx
  refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to maps f)
  apply Finset.sum_congr rfl
  intro C hC
  have sub := component_subset u v A hu hv hC
  obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hC
  apply congrArg (fun B : Finset V => ∑ x ∈ B, f x)
  ext x
  rw [Finset.mem_filter,component_eq_iff,← mem_component]
  exact ⟨fun h => ⟨sub h,h⟩,And.right⟩

variable [Fintype E]

/-- Euler characteristic on a specified set of vertices (edges counted
by their sources). Applied to a component, this is its vertex count
minus its internal edge count. -/
def chi (u : E → V) (C : Finset V) : ℤ :=
  (C.card : ℤ) - (Finset.univ.filter (fun e => u e ∈ C)).card

theorem chi_component (x : V) : chi u (component u v x) = 1 - (rank u v x : ℤ) := by
  have bound := ReducedIncidence.connected_edge_lower_bound (K := ℚ)
    (base u v x) (src u v x) (dst u v x) (connected u v x)
  have vert : (component u v x).card = Fintype.card (CV u v x) := by
    rw [Fintype.card_subtype]; rfl
  have edge : (Finset.univ.filter (fun e => u e ∈ component u v x)).card = Fintype.card (CE u v x) := by
    rw [Fintype.card_subtype]
    apply congrArg Finset.card
    ext e; simp
  unfold chi rank
  rw [vert,edge,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  omega

include hu hv in
theorem sum_chi :
    ∑ C ∈ components u v A, chi u C = (A.card : ℤ) - Fintype.card E := by
  have verts := sum_components u v A hu hv (fun _ => (1 : ℤ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at verts
  have maps (e : E) (_ : e ∈ Finset.univ) : component u v (u e) ∈ components u v A :=
    Finset.mem_image_of_mem _ (hu e)
  have edges := Finset.sum_fiberwise_of_maps_to maps (fun _ => (1 : ℤ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ] at edges
  unfold chi
  rw [Finset.sum_sub_distrib,verts,← edges]
  congr 1
  apply Finset.sum_congr rfl
  intro C hC
  obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hC
  simp only [component_eq_iff,mem_component]

include hu hv in
/-- Equality means every active component has cycle rank zero. This
criterion detects the two-edge cycle of a parallel pair as well. -/
theorem euler_bound :
    (A.card : ℤ) - Fintype.card E ≤ (components u v A).card ∧
    ((A.card : ℤ) - Fintype.card E = (components u v A).card ↔
      ∀ x ∈ A, rank u v x = 0) := by
  have le (C) (hC : C ∈ components u v A) : chi u C ≤ (1 : ℤ) := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hC
    rw [chi_component]; omega
  have total : (∑ _ ∈ components u v A, (1 : ℤ)) = (components u v A).card := by simp
  rw [← sum_chi u v A hu hv,← total]
  refine ⟨Finset.sum_le_sum le, (Finset.sum_eq_sum_iff_of_le le).trans ?_⟩
  constructor
  · intro h x hx
    have eq := h _ (Finset.mem_image_of_mem (component u v) hx)
    rw [chi_component] at eq; omega
  · intro h C hC
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hC
    rw [chi_component,h x hx]; simp

end
end PolygonDissection.Research.CornerDeletion
end

section
-- Source: PolygonDissection/Research/RowGraph/BlockEstimate.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.ShoreCounts

/-! # Both row estimates on components of the actual pairing -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)

/-- Consequences of a connected, ordered row component, expressed
entirely in terms of the original endpoints and their pairing. -/
structure Bounds : Prop where
  ends (k) : W.tally (fun d => d.visits k) = 2 * W.sides k
  cross : W.tally WalkData.crosses = 2 * W.crossings
  rim (k) : W.Meets k ↔ 0 < W.sides k
  parity : W.tally WalkData.marks % 2 = (W.sides false + W.sides true) % 2
  inside : ¬ W.Meets false → ¬ W.Meets true → 2 ≤ W.tally WalkData.marks
  loop : 0 < W.oddCycles → W.sides false + W.sides true ≤ W.tally WalkData.marks
  bound : W.bill ≤ W.tally WalkData.marks
  shore : W.Both → ∀ k, W.sides (!k) + W.oddEnds k + W.circuits + W.toll ≤ W.tally WalkData.marks

namespace Bounds
variable {W : Wiring I} (b : W.Bounds)
include b

theorem mixing (m : W.Both) : 2 ≤ W.tally WalkData.marks := by
  have i := b.shore m false
  have j := b.shore m true
  have l := (b.rim false).mp m.1
  have r := (b.rim true).mp m.2
  simp only [Bool.not_false,Bool.not_true] at i j
  have t := b.parity
  omega

theorem small (m : W.Both) (ls : 2 ∣ W.sides false) (rs : 2 ∣ W.sides true)
    (q : W.tally WalkData.marks ≤ 2) :
    0 < W.crossings ∧ W.oddEnds false = 0 ∧ W.oddEnds true = 0 ∧ W.circuits = 0 := by
  have i := b.shore m false
  have j := b.shore m true
  have l := (b.rim false).mp m.1
  have r := (b.rim true).mp m.2
  simp only [Bool.not_false,Bool.not_true] at i j
  have := W.toll_pos m
  omega

theorem singleton (n : ¬W.Meets false) (me : W.Meets true)
    (q : W.tally WalkData.marks = 1) (y : W.oddEnds true = 0) :
    W.sides true = 1 ∧ 0 < W.oddCycles := by
  have h := W.odd_of_single (W.no_cross n) q
  rw [W.odd_split,W.no_ends n,y] at h
  have s := (b.rim true).mp me
  have k := b.loop (by omega)
  omega

theorem one_side (m : W.Both) (eq : W.bill = W.tally WalkData.marks)
    (y : W.oddEnds true = 0) (unit : W.crossings + W.toll = 1) :
    W.sides true = 1 := by
  have side := b.shore m false
  rw [Bool.not_false] at side
  have l := (b.rim true).mp m.2
  unfold bill at eq
  omega

end Bounds

end Wiring

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/CircuitProduct.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.RowGraph.ShoreCounts

/-! # The product of directions on odd closed walks -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section

variable {X : Type*} [Fintype X]

theorem power_product {F : Type*} [CommGroupWithZero F] {u : F}
    (ne : u ≠ 0) (v : X → F) (h : ∀ x, ∃ n : ℤ, v x = u^n) :
    ∃ n : ℤ, (∏ x, v x) = u^n := by
  choose n eq using h
  refine ⟨∑ x, n x,?_⟩
  suffices ∀ s : Finset X, (∏ x ∈ s, v x) = u^(∑ x ∈ s, n x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s as ih => rw [prod_insert as,sum_insert as,ih,zpow_add₀ ne,eq]

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)

/-- On a closed circuit any multiplicative junction weight that
factors in both orders as a product at the two ports can instead
be read once per paired interval. The two factors need not be
units and there is no orientation premise. -/
theorem circuit_product {M : Type*} [CommMonoid M]
    (f g : I × Bool → M) (l : I → M)
    (link : ∀ i, ¬W.gap i →
      f (i,true) * g (W.next i,false) = l i ∧
      g (i,true) * f (W.next i,false) = l i)
    (c : W.cut.Class) (closed : (W.record c).Closed) :
    ∃ col : I × Bool → Bool, (∀ d, col (W.move d) = !col d) ∧
      (∀ d, col (W.across d) = !col d) ∧
      (∏ i ∈ univ.filter (fun i => W.cut.cls (i,true) = c), l i) =
        ∏ d, if col d ∧ W.cut.cls d = c then f d * g (W.move d) else 1 := by
  obtain ⟨col,a,b⟩ := alternating_coloring W.move W.across W.move_inv W.across_inv
    W.move_ne W.across_ne
  let z := fun d => if W.cut.cls d = c then (if col d then f d else g d) else 1
  refine ⟨col,a,b,Eq.trans (b := ∏ d, z d) ?_ ?_⟩
  · rw [prod_filter,W.port_product]
    apply prod_congr rfl
    intro i _
    by_cases h : W.gap i
    · have t (e : Bool) : W.cut.cls (W.port i e) ≠ c := by
        intro m
        exact (W.is_closed _).mp closed _ m (by rw [Track.join_port,if_pos h])
      have t₁ : W.cut.cls (i,true) ≠ c := t true
      have t₂ : W.cut.cls (W.next i,false) ≠ c := t false
      simp [z,t₁,t₂]
    have s := W.class_step h
    have col' : col (W.next i,false) = !col (i,true) := by
      have step := b (W.port i true)
      rw [Track.across_port] at step
      simpa [Track.port] using step
    by_cases t : W.cut.cls (i,true) = c
    · cases e : col (i,true) <;> simp [z,s,t,col',e,(link _ h).1,(link _ h).2]
    simp [z,s,t]
  rw [paired_product _ W.move_inv col a]
  apply prod_congr rfl
  intro d _
  have eq : W.cut.cls (W.move d) = W.cut.cls d := W.cut.cls_move _
  cases e : col d <;> by_cases t : W.cut.cls d = c <;> simp [z,eq,e,a,t]

variable {F : Type*} [Field F] {u : F} (w : I × Bool → Bool → F)
    (h0 : ∀ d b, w d b ≠ 0) (ne : u ≠ 0)
    (pair : ∀ d b, ∃ n : ℤ, w d b = u^n * w (W.move d) (!b))
    (link : ∀ i b, ¬W.gap i →
      w (W.next i,false) (!b) = (if W.mark i then -1 else 1) * w (i,true) b)

include h0 ne pair link

/-- A closed walk with j straight marks gives the rotation (-1)^j.
Each orientation state is transported to its opposite on crossing
a pair and on switching banks. The two products see the very same
set of ports. -/
theorem cycle_power (c : W.cut.Class) (closed : (W.record c).Closed) :
    ∃ n : ℤ, (-1 : F)^(W.record c).marks = u^n := by
  let l := fun i => if W.mark i then (-1:F) else 1
  have localProd (i) (h : ¬W.gap i) :
      w (i,true) true * (w (W.next i,false) false)⁻¹ = l i ∧
      (w (i,true) false)⁻¹ * w (W.next i,false) true = l i := by
    have t := link i true h
    have v := link i false h
    simp only [Bool.not_false,Bool.not_true] at t v
    by_cases m : W.mark i <;> simp [l,t,v,m,h0]
  obtain ⟨col,_,_,eq⟩ := W.circuit_product (fun d => w d true)
    (fun d => (w d false)⁻¹) l localProd c closed
  have mark : (-1:F)^(W.record c).marks =
      ∏ i ∈ univ.filter (fun i => W.cut.cls (i,true) = c), l i := by
    rw [record,fibre,← prod_pow_eq_pow_sum]
    exact prod_congr (by ext; simp) fun i _ => (show (-1:F)^(if W.mark i then (1:ℕ) else 0) = l i by
      by_cases h : W.mark i <;> simp [h,l])
  rw [mark,eq]
  apply power_product ne
  intro d
  split
  · obtain ⟨n,h⟩ := pair d true
    exact ⟨n,by rw [h,Bool.not_true,mul_assoc,mul_inv_cancel₀ (h0 _ _),mul_one]⟩
  exact ⟨0,(zpow_zero _).symm⟩

theorem half_turn (odd : 0 < W.oddCycles) : ∃ n : ℤ, (-1 : F) = u^n := by
  have no := mt W.odd_cycles_zero.mpr (ne_of_gt odd)
  unfold EvenCycles at no
  push_neg at no
  obtain ⟨c,closed,o⟩ := no
  rw [WalkData.odd,if_neg (fun h => h.1.ne' closed.1)] at o
  have j : Odd (W.record c).marks := Nat.odd_iff.mpr (by omega)
  rw [← j.neg_one_pow]
  exact W.cycle_power w h0 ne pair link c closed

end Wiring

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/ClassPartition.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Blocks
-- import hoisted: import PolygonDissection.Research.RowGraph.WalkData

/-! # Putting the connected row components back together

A path cannot leave its row component. Inclusion preserves both visits
and marks. The no-gap case in the connected estimate applies before
summing, so there is no global rim connectedness hypothesis.
-/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport
open scoped Classical BigOperators
noncomputable section

open Finset

namespace Wiring
variable {I : Type*} (W : Wiring I)

variable (b : W.Block)

def pieceClass : (W.part b).cut.Class → W.cut.Class :=
  Quotient.map (W.includePort b) (fun x y e => (W.reach_iff b x y).mpr e)

theorem class_inj : Function.Injective (W.pieceClass b) := by
  intro a c
  obtain ⟨x,rfl⟩ := (W.part b).cut.cls_onto a
  obtain ⟨y,rfl⟩ := (W.part b).cut.cls_onto c
  change W.cut.cls (W.includePort b x) = W.cut.cls (W.includePort b y) → _
  intro h
  exact ((W.part b).cut.cls_eq _ _).mpr ((W.reach_iff b x y).mp ((W.cut.cls_eq _ _).mp h))

def district : W.cut.Class → W.Block :=
  Quotient.lift (fun d : I × Bool => W.block d.1) (by
    intro x y e
    exact (reach_invariant W.move W.join (fun d => W.block d.1) W.block_move W.block_join e).symm)

theorem district_piece (c) : W.district (W.pieceClass b c) = b := by
  obtain ⟨x,rfl⟩ := (W.part b).cut.cls_onto c
  exact x.1.property

def partition : (Σ i : W.Block, (W.part i).cut.Class) ≃ W.cut.Class := by
  refine Equiv.ofBijective (fun a => W.pieceClass a.1 a.2) ⟨?_,?_⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩ e
    have eq := (W.district_piece i x).symm.trans ((congrArg W.district e).trans
      (W.district_piece j y))
    subst j
    exact congrArg (Sigma.mk i) (W.class_inj _ e)
  intro c
  obtain ⟨x,rfl⟩ := W.cut.cls_onto c
  exact ⟨⟨W.block x.1,(W.part _).cut.cls (⟨x.1,rfl⟩,x.2)⟩,rfl⟩

theorem restrict_iff (x) (c) :
    W.cut.cls (W.includePort b x) = W.pieceClass b c ↔ (W.part b).cut.cls x = c :=
  ⟨fun e => W.class_inj b e,fun e => congrArg (W.pieceClass b) e⟩

theorem in_part (d : I × Bool) {c} (e : W.cut.cls d = W.pieceClass b c) :
    W.block d.1 = b := (congrArg W.district e).trans (W.district_piece _ _)

private theorem transfer {X Y Z T : Type*} [Fintype X] [Fintype Y]
    {f : X → Z} {g : Y → T} {r : X → ℕ} {s : Y → ℕ} {z : Z} {t : T}
    (j : X → Y) (inj : Function.Injective j) (eq : ∀ x, g (j x) = t ↔ f x = z)
    (onto : ∀ y, g y = t → ∃ x, j x = y) (value : ∀ x, r x = s (j x)) :
    fibre f r z = fibre g s t := by
  apply sum_bij (fun a _ => j a)
  · exact fun _ hx => mem_filter.mpr ⟨mem_univ _,(eq _).mpr (mem_filter.mp hx).2⟩
  · exact fun _ _ _ _ e => inj e
  · intro d hd
    obtain ⟨x,rfl⟩ := onto d (mem_filter.mp hd).2
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,(eq _).mp (mem_filter.mp hd).2⟩,rfl⟩
  exact fun a _ => value a

variable [Fintype I]

theorem restrict_visits (c) (k) :
    ((W.part b).record c).visits k = (W.record (W.pieceClass b c)).visits k := by
  apply transfer (W.includePort b) (W.include_inj b) (fun x => W.restrict_iff b x c)
  · exact fun d eq => ⟨(⟨d.1,W.in_part b d eq⟩,d.2),rfl⟩
  intro a
  have e : W.join (W.includePort b a) = W.includePort b a ↔ (W.part b).join a = a := by
    rw [← W.include_link,(W.include_inj b).eq_iff]
  have k' : W.kind (W.includePort b a).1 = (W.part b).kind a.1 := rfl
  simp only [e,k']
  split_ifs <;> rfl

theorem restrict_marks (c) :
    ((W.part b).record c).marks = (W.record (W.pieceClass b c)).marks := by
  apply transfer Subtype.val Subtype.val_injective (fun a => W.restrict_iff b (a,true) c)
  · exact fun i eq => ⟨⟨i,W.in_part b (i,true) eq⟩,rfl⟩
  exact fun a => if_congr ((W.embedding b).mark a).symm rfl rfl

theorem record_piece (c) : W.record (W.pieceClass b c) = (W.part b).record c :=
  congrArg₂ WalkData.mk (funext fun k => (W.restrict_visits b c k).symm)
    (W.restrict_marks b c).symm

theorem tally_parts (f) : W.tally f = ∑ b, (W.part b).tally f := by
  rw [tally,← Equiv.sum_comp W.partition,Fintype.sum_sigma]
  exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => congrArg f (W.record_piece b c)

end Wiring

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/GroundedRows.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Bands
-- import hoisted: import PolygonDissection.Research.RowGraph.RelativeCuts
-- import hoisted: import PolygonDissection.Research.RowGraph.ShoreCounts

/-! # Grounding some rows and testing the actual unoriented paths

An open path may be used in the dual graph as long as both of its
ends are on grounded rows, or they belong to the same gap. Closing
the exterior and choosing an orientation on each circuit are unnecessary. -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section


namespace Wiring
variable {I : Type*} (W : Wiring I)

theorem constant {Z : Sort*} (conn : W.Connected) (f : I → Z)
    (step : ∀ i, f i = f (W.next i)) (pair : ∀ i, f i = f (W.swap i)) (i j : I) :
    f i = f j := by
  induction conn i j with
  | rel i j h => rcases h with rfl|rfl; exact step _; exact pair _
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ a b => exact a.trans b

/-- Deleting one link in a cycle does not destroy connectivity. -/
theorem unbroken [Finite I] {α : ℝ} (o : W.Ordered α)
    {Z : Sort*} (f : I → Z) (step : ∀ i, ¬W.gap i → f i = f (W.next i))
    (i : I) : f i = f (W.next i) := by
  by_cases h : W.gap i
  · by_contra ne
    obtain ⟨j,m,s,t⟩ := cycle_exit (show W.next.SameCycle (W.next i) i from
      sameCycle_apply_left.mpr .rfl) (fun j => f j = f (W.next i)) rfl ne
    have g : W.gap j := Classical.byContradiction fun n => t ((step j n).symm.trans s)
    exact ne (((o.rim i h j (sameCycle_apply_left.mp m)).2 g) ▸ s)
  exact step i h

end Wiring

namespace Bands
variable {I E : Type*} {W : Wiring I} (g : Bands W E)
variable {α : ℝ} (o : W.Ordered α) (h : W.Connected)
local notation "R" => Cycles W.next
local notation "F" => W.cut.Class

/-- Either endpoint of the band as a vertex in the path graph. -/
def strand (e : E) (b : Bool) := W.cut.cls (g.pos (e,false),b)

include g h in
theorem rows_connected {Z : Sort*} (p : R → Z)
    (equal : ∀ e, p (g.row (e,false)) = p (g.row (e,true))) (i j) : p i = p j := by
  obtain ⟨i,rfl⟩ := Quotient.mk_surjective i
  obtain ⟨j,rfl⟩ := Quotient.mk_surjective j
  refine W.constant h (fun x => p (cycle W.next x))
    (fun x => congrArg p ((cycle_eq _ _ _).mpr (sameCycle_apply_right.mpr .rfl))) ?_ i j
  intro x
  obtain ⟨⟨e,b⟩,rfl⟩ := g.pos.surjective x
  rw [← g.pair]
  cases b
  · exact equal e
  exact (equal e).symm

theorem class_swap (i : I) (b : Bool) :
    W.cut.cls (W.swap i,xor b (W.flip i)) = W.cut.cls (i,b) := W.cut.cls_move (i,b)

include g o h in
theorem paths_connected [Finite I] {Z : Sort*} (q : F → Z)
    (equal : ∀ e, q (g.strand e false) = q (g.strand e true)) (i j) : q i = q j := by
  let f (x) := q (W.cut.cls (x,false))
  have atBand (e : E) (b : Bool) : f (g.pos (e,false)) = q (g.strand e b) := by
    cases b
    · rfl
    exact equal e
  have lab (x b) : q (W.cut.cls (x,b)) = f x := by
    obtain ⟨⟨e,t⟩,rfl⟩ := g.pos.surjective x
    cases t
    · exact (atBand e b).symm
    let u := g.pos (e,false)
    have k (c) : q (W.cut.cls (W.swap u,c)) = f u := by
      have r := class_swap (W := W) u (xor c (W.flip u))
      rw [Bool.xor_assoc,Bool.xor_self,Bool.xor_false] at r
      rw [r]
      exact (atBand e _).symm
    change q (W.cut.cls (g.pos (mate (e,false)),b)) = q (W.cut.cls (g.pos (mate (e,false)),false))
    rw [g.pair]
    exact (k b).trans (k false).symm
  obtain ⟨⟨x,b⟩,rfl⟩ := W.cut.cls_onto i
  obtain ⟨⟨y,c⟩,rfl⟩ := W.cut.cls_onto j
  rw [lab,lab]
  refine W.constant h f (W.unbroken o f ?_) ?_ x y
  · intro i n
    rw [← lab i true,← lab (W.next i) false,W.class_step n]
  intro i
  rw [← lab i false,← lab (W.swap i) (xor false (W.flip i)),class_swap]

variable [Fintype I] [Fintype E]

/-- Sum by links or by bands. Every actual reversal just interchanges
the two terms at the second occurrence. -/
theorem double_count {K : Type*} [CommSemiring K] (p : I → K) (q : F → K) :
    ∑ e, (p (g.pos (e,false)) + p (g.pos (e,true))) * (q (g.strand e false) + q (g.strand e true)) =
      ∑ i, (p i * q (W.cut.cls (i,true)) +
        p (W.next i) * q (W.cut.cls (W.next i,false))) := by
  rw [sum_add_distrib (s := (univ : Finset I)),Equiv.sum_comp W.next
    (fun i => p i * q (W.cut.cls (i,false))),← sum_add_distrib,
    ← Equiv.sum_comp g.pos,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro e _
  let x := g.pos (e,false)
  have m (b) : W.cut.cls (g.pos (e,true),b) = W.cut.cls (x,xor b (W.flip x)) := by
    change W.cut.cls (g.pos (mate (e,false)),b) = _
    rw [g.pair,← class_swap (W := W) x (xor b (W.flip x)),Bool.xor_assoc,
      Bool.xor_self,Bool.xor_false]
  rw [Fintype.sum_bool,m,m]
  unfold strand
  cases W.flip x <;> simp only [Bool.xor_true,Bool.xor_false,Bool.not_true,Bool.not_false,x] <;> ring

def twist (e : E) : Bit := 1 + W.neg (g.pos (e,false)) + W.neg (g.pos (e,true))

include h o in
/-- Row variables on A and path variables on B are complementary
at equality. A gap with a free row variable may either miss B or
belong twice to the very same path. -/
theorem relative (A : Finset R) (B : Finset F) (a : ∃ i, i ∉ A) (b : ∃ c, c ∉ B)
    (compatible : ∀ i, W.gap i → cycle W.next i ∈ A →
      (W.cut.cls (i,true) ∈ B ∨ W.cut.cls (W.next i,false) ∈ B) →
        W.cut.cls (i,true) = W.cut.cls (W.next i,false)) :
    A.card + B.card ≤ Fintype.card E ∧
    (A.card + B.card = Fintype.card E →
      (∀ q : F → Bit, (∀ j ∉ B, q j = 0) →
        ∑ e, g.twist e * (q (g.strand e false) + q (g.strand e true)) = 0) →
      ∃ p : R → Bit, (∀ i ∉ A, p i = 0) ∧
        ∀ e, p (g.row (e,false)) + p (g.row (e,true)) = g.twist e) := by
  have orth (p : R → Bit) (q : F → Bit) (hp : ∀ i ∉ A, p i = 0)
      (hq : ∀ j ∉ B, q j = 0) :
      ∑ e, (p (g.row (e,false)) - p (g.row (e,true))) *
        (q (g.strand e false) - q (g.strand e true)) = 0 := by
    simp only [sub_eq_add_neg,ZMod.neg_eq_self_mod_two]
    refine (g.double_count (p ∘ cycle W.next) q).trans ?_
    apply sum_eq_zero
    intro i _
    have s : cycle W.next (W.next i) = cycle W.next i :=
      (cycle_eq _ _ _).mpr (sameCycle_apply_left.mpr .rfl)
    rw [Function.comp_apply,Function.comp_apply,s,← mul_add]
    by_cases m : cycle W.next i ∈ A
    · have e : q (W.cut.cls (i,true)) = q (W.cut.cls (W.next i,false)) := by
        by_cases t : W.gap i
        · by_cases z : W.cut.cls (i,true) ∈ B ∨ W.cut.cls (W.next i,false) ∈ B
          · rw [compatible i t m z]
          exact (hq _ (not_or.mp z).1).trans (hq _ (not_or.mp z).2).symm
        rw [W.class_step t]
      rw [e,CharTwo.add_self_eq_zero,mul_zero]
    rw [hp _ m,zero_mul]
  obtain ⟨le,test⟩ := RelativeCut.duality A B _ _ _ _ a b
    (K := Bit) (fun _ => g.rows_connected h _) (fun _ => g.paths_connected o h _) orth
  refine ⟨le,fun eq hz => ?_⟩
  specialize test eq g.twist
  simp only [sub_eq_add_neg,ZMod.neg_eq_self_mod_two] at test
  exact test hz

end Bands

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/TwoSegmentLocalSides.lean
-- import hoisted: import PolygonDissection.LineBoundaryTransport

open Set
namespace PolygonDissection.TwoSegmentLocalSides
open LocalPolygonGeometry AffineSectorTransport LineBoundaryTransport
noncomputable section

/-- Local two-sidedness follows from two nondegenerate segments meeting only
at their common endpoint. All direction cases are handled inside the proof. -/
theorem two_segments_local_sides (P : Set Plane) (p a b : Plane)
    (hpa : a ≠ p) (hpb : b ≠ p)
    (hinter : edgeSet p a ∩ edgeSet p b ⊆ {p})
    (N : Set Plane) (hN : IsOpen N) (hpN : p ∈ N)
    (hboundary : N ∩ frontier P = N ∩ (edgeSet p a ∪ edgeSet p b)) :
    ∃ U A B : Set Plane, IsOpen U ∧ p ∈ U ∧
      IsPreconnected A ∧ IsPreconnected B ∧ U \ frontier P = A ∪ B ∧
      U ∩ frontier P ⊆ closure A ∧ U ∩ frontier P ⊆ closure B := by
  let u : Plane := (b.1-p.1,b.2-p.2)
  let v : Plane := (a.1-p.1,a.2-p.2)
  have h0 : affine p u v (0,0) = p := by ext <;> simp [affine]
  have h1 : affine p u v (1,0) = b := by ext <;> simp [affine,u]
  have h2 : affine p u v (0,1) = a := by ext <;> simp [affine,v]
  by_cases hd : det u v ≠ 0
  · apply independent_segments_local_sides P p u v hd N hN hpN
    simpa only [h0,h1,h2,union_comm] using hboundary
  have hd0 : det u v = 0 := not_ne_iff.mp hd
  let Ju : Plane := (-u.2,u.1)
  have hu : u ≠ 0 := by
    intro h
    apply hpb
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    apply Prod.ext <;> dsimp [u] at hx hy <;> linarith
  let F := chart p u Ju (ne_of_gt (perpendicular_det_pos u hu))
  have hF0 : F (0,0) = p := by ext <;> simp [F,chart,affine]
  have hF1 : F (1,0) = b := by ext <;> simp [F,chart,affine,u]
  have hay : (F.symm a).2 = 0 := by
    change det u v / det u Ju = 0
    rw [hd0,zero_div]
  let s := (F.symm a).1
  have hFa : F (s,0) = a := by
    have he : (s,0) = F.symm a := Prod.ext rfl hay.symm
    rw [he,F.apply_symm_apply]
  have hs0 : s ≠ 0 := by
    intro hs
    apply hpa
    rw [← hFa,hs,hF0]
  have himage (c d : Plane) : F '' edgeSet c d = edgeSet (F c) (F d) :=
    affine_image_edge p u Ju c d
  have hs : s < 0 := by
    by_contra hn
    have hsp : 0 < s := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hs0)
    let t := min s 1 / 2
    have ht0 : 0 < t := by dsimp [t]; exact half_pos (lt_min hsp zero_lt_one)
    have hts : t < s := by
      have := min_le_left s 1
      dsimp [t]; linarith [lt_min hsp zero_lt_one]
    have ht1 : t < 1 := by
      have := min_le_right s 1
      dsimp [t]; linarith [lt_min hsp zero_lt_one]
    have hA : F (t,0) ∈ edgeSet p a := by
      rw [← hF0,← hFa,← himage]
      apply mem_image_of_mem
      rw [horizontal_segment 0 s hsp]
      exact ⟨⟨ht0.le,hts.le⟩,rfl⟩
    have hB : F (t,0) ∈ edgeSet p b := by
      rw [← hF0,← hF1,← himage]
      apply mem_image_of_mem
      rw [horizontal_segment 0 1 zero_lt_one]
      exact ⟨⟨ht0.le,ht1.le⟩,rfl⟩
    have he : F (t,0) = p := hinter ⟨hA,hB⟩
    have he0 : ((t,0) : Plane) = (0,0) := F.injective (he.trans hF0.symm)
    exact (ne_of_gt ht0) (congrArg Prod.fst he0)
  have hseg : F '' (Icc s 1 ×ˢ ({0} : Set ℝ)) = edgeSet p a ∪ edgeSet p b := by
    rw [← horizontal_split hs zero_lt_one,image_union,himage,himage,hFa,hF0,hF1]
    rw [edge_symmetric a p]
  have result := line_interval_local_sides P F N hN (by simpa only [hF0] using hpN)
    s 1 hs zero_lt_one (by simpa only [hseg] using hboundary)
  simpa only [hF0] using result

end
end PolygonDissection.TwoSegmentLocalSides

#print axioms PolygonDissection.TwoSegmentLocalSides.two_segments_local_sides
end

section
-- Source: PolygonDissection/Research/CornerDeletion/Deletion.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.CornerDeletion.Components

/-! # Deleting a set of sources

The remaining edges are a subtype of the original occurrences. We keep
the original vertex labels but take components only on the complement
of the deleted set. In particular a surviving isolated vertex is counted.
No connectivity is needed for the Euler formula. -/

namespace PolygonDissection.Research.CornerDeletion
open LeafVDComponent LeafTreeSupport
open scoped Classical BigOperators
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (u v : E → V) (D : Finset V)

abbrev Kept := {e : E // u e ∉ D}

def remaining : Finset (Finset V) :=
  components (fun e : Kept u D => u e.val) (fun e => v e.val) Dᶜ

/-- Vertex count minus edge count, with the sign retained even for a
component of cycle rank greater than one. -/
def euler (V E : Type*) [Fintype V] [Fintype E] : ℤ :=
  (Fintype.card V : ℤ) - Fintype.card E

def excess : ℤ := ∑ x ∈ D, ((degree u v x : ℤ) - 1)

def ForestAfter : Prop :=
  ∀ x ∉ D, rank (fun e : Kept u D => u e.val) (fun e => v e.val) x = 0

/-- Each original component meets the deletion set. -/
def MeetsEveryComponent : Prop := ∀ x, ∃ d ∈ D, Connected u v d x

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem meets_of_connected (hD : D.Nonempty) (all : ∀ x y, Connected u v x y) :
    MeetsEveryComponent u v D := by
  obtain ⟨d,hd⟩ := hD
  exact fun x => ⟨d,hd,all d x⟩

variable (away : ∀ e, v e ∉ D)
local notation "a" => (fun e : Kept u D => u (Subtype.val e))
local notation "b" => (fun e : Kept u D => v (Subtype.val e))

include away in
omit [Fintype E] in
theorem remaining_subset {C : Finset V} (hC : C ∈ remaining u v D) : C ⊆ Dᶜ :=
  component_subset a b Dᶜ (fun e => Finset.mem_compl.mpr e.property)
    (fun e => Finset.mem_compl.mpr (away e.val)) hC

include away in
omit [Fintype E] in
theorem sum_remaining {M : Type*} [AddCommMonoid M] (f : V → M) :
    ∑ C ∈ remaining u v D, ∑ x ∈ C, f x = ∑ x ∈ Dᶜ, f x :=
  sum_components a b Dᶜ (fun e => Finset.mem_compl.mpr e.property)
    (fun e => Finset.mem_compl.mpr (away e.val)) f

omit [Fintype V] [Fintype E] in
theorem sum_at_vertex {M : Type*} [AddCommMonoid M] (x : V)
    (m : M) :
    (∑ y ∈ D, @ite M (x = y) (Classical.typeDecidableEq V x y) m 0) = if x ∈ D then m else 0 := by
  by_cases h : x ∈ D
  · rw [if_pos h,Finset.sum_eq_single_of_mem x h]
    · simp
    · intro y _ ne; simp [Ne.symm ne]
  · rw [if_neg h]
    exact Finset.sum_eq_zero (fun y hy => if_neg (fun eq : x = y => h (eq.symm ▸ hy)))

omit [Fintype V] [Fintype E] in
/-- Decider-neutral finite support summation; inlining `if` has changed across Lean releases. -/
theorem sum_supported {M : Type*} [AddCommMonoid M] {x : V} {m : M} {f : V → M}
    (hit : f x = m) (miss : ∀ y, x ≠ y → f y = 0) :
    ∑ y ∈ D, f y = if x ∈ D then m else 0 := by
  by_cases h : x ∈ D
  · rw [if_pos h, Finset.sum_eq_single_of_mem x h]
    · exact hit
    · intro y _ hy
      exact miss y (Ne.symm hy)
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun y hy => miss y fun e => h (e.symm ▸ hy)

include away in
omit [Fintype V] in
theorem sum_degree_deleted :
    ∑ x ∈ D, degree u v x = (Finset.univ.filter (fun e => u e ∈ D)).card := by
  unfold degree
  rw [Finset.sum_comm]
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_add_distrib]
  calc
    _ = (if u e ∈ D then 1 else 0) + (if v e ∈ D then 1 else 0) := by
      apply congrArg₂ (· + ·)
      all_goals
        apply sum_supported
        · exact if_pos rfl
        · intro y ne; exact if_neg ne
    _ = _ := by rw [if_neg (away e), add_zero]

include away in
theorem euler_after :
    (Dᶜ.card : ℤ) - Fintype.card (Kept u D) = euler V E + excess u v D := by
  have edges := Finset.filter_card_add_filter_neg_card_eq_card (s := Finset.univ) (fun e => u e ∈ D)
  have vertices := Finset.card_le_univ D
  unfold euler excess Kept
  rw [Finset.sum_sub_distrib,← Nat.cast_sum,sum_degree_deleted u v D away,
    Finset.sum_const,nsmul_eq_mul,mul_one,Fintype.card_subtype,Finset.card_compl]
  rw [Finset.card_univ] at edges
  omega

include away in
/-- The Euler half of corner deletion, with its equality criterion. -/
theorem euler_le_remaining :
    euler V E + excess u v D ≤ (remaining u v D).card ∧
    (euler V E + excess u v D = (remaining u v D).card ↔ ForestAfter u v D) := by
  rw [← euler_after u v D away]
  simpa only [remaining,ForestAfter,Finset.mem_compl] using
    euler_bound a b Dᶜ (fun e => Finset.mem_compl.mpr e.property)
      (fun e => Finset.mem_compl.mpr (away e.val))

omit [Fintype E] in
theorem kept_iff {C : Finset V} (hC : C ∈ remaining u v D) (e : E) (he : u e ∉ D) :
    u e ∈ C ↔ v e ∈ C := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hC
  rw [mem_component,mem_component]
  exact edge_connected_iff a b x ⟨e,he⟩

include away in
omit [Fintype E] in
/-- The first entrance of a path from a deleted vertex into a surviving
component must use a deleted edge directed into that component. -/
theorem exists_cut (hits : MeetsEveryComponent u v D)
    {C : Finset V} (hC : C ∈ remaining u v D) : ∃ e, u e ∈ D ∧ v e ∈ C := by
  by_contra! no
  have step (e : E) : u e ∈ C ↔ v e ∈ C := by
    by_cases h : u e ∈ D
    · exact iff_of_false (fun k => Finset.mem_compl.mp (remaining_subset u v D away hC k) h) (no e h)
    · exact kept_iff u v D hC e h
  have stable {x y : V} (h : Connected u v x y) : x ∈ C ↔ y ∈ C := by
    induction h with
    | refl => rfl
    | tail _ edge ih =>
      obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := edge
      · exact ih.trans (step e)
      · exact ih.trans (step e).symm
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hC
  have inside : x ∈ C := hx ▸ (mem_component a b x x).mpr .refl
  obtain ⟨d,hd,path⟩ := hits x
  exact Finset.mem_compl.mp (remaining_subset u v D away hC ((stable path).mpr inside)) hd

end
end PolygonDissection.Research.CornerDeletion
end

section
-- Source: PolygonDissection/Research/RowGraph/PathTest.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.GroundedRows

/-! # Signed transport on unoriented path classes

The constant in the sign equation is picked up once per band,
including both hits of a loop. Counting the interval ends over ℕ
before passing to bits lets us divide by two without making any
choice of entrances. -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section


theorem weighted_fibre {X Y K : Type*} [Fintype X] [Fintype Y] [Semiring K]
    (v : X → Y) (a : X → ℕ) (q : Y → K) :
    ∑ y, (fibre v a y : K) * q y = ∑ x, (a x : K) * q (v x) := by
  simp only [fibre,Nat.cast_sum,sum_mul]
  rw [← sum_fiberwise (univ : Finset X) v (fun x => (a x : K) * q (v x))]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j h => by rw [(mem_filter.mp h).2]

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)
local notation "F" => W.cut.Class

theorem gap_ports (q : F → ℕ) :
    ∑ i, (if W.gap i then q (W.cut.cls (i,true)) + q (W.cut.cls (W.next i,false)) else 0) =
      2 * ∑ c, if (W.record c).Closed then 0 else q c := by
  have all (c) : ((W.record c).visits false + (W.record c).visits true) * q c =
      2 * (if (W.record c).Closed then 0 else q c) := by
    rcases W.visit_count c with h|h
    · rw [h.1,h.2,if_pos h]; simp
    have n : ¬(W.record c).Closed := by unfold WalkData.Closed; omega
    rw [h,if_neg n]
  rw [mul_sum,← sum_congr rfl (fun c (_ : c ∈ univ) => all c)]
  have weighted (k) : ∑ c, (W.record c).visits k * q c =
      ∑ d, if W.join d = d ∧ W.kind d.1 = k then q (W.cut.cls d) else 0 := by
    simpa only [record,Nat.cast_id,ite_mul,one_mul,zero_mul] using
      weighted_fibre W.cut.cls (fun d => if W.join d = d ∧ W.kind d.1 = k then 1 else 0) q
  simp only [add_mul,sum_add_distrib,weighted]
  rw [← sum_add_distrib,W.port_sum]
  apply sum_congr rfl
  intro i _
  have r : W.join (i,true) = (i,true) ↔ W.gap i := W.join_eq _
  have l : W.join (W.next i,false) = (W.next i,false) ↔ W.gap i := by
    rw [W.join_eq,Track.node]
    simp
  simp only [l,r]
  cases W.kind i <;> cases W.kind (W.next i) <;> by_cases t : W.gap i <;> simp [t]

end Wiring

namespace Bands
variable {I E : Type*} [Fintype I] [Fintype E] {W : Wiring I} (g : Bands W E)
local notation "F" => W.cut.Class

theorem strand_count (q : F → ℕ) :
    ∑ e, (q (g.strand e false) + q (g.strand e true)) =
      (∑ i, if W.gap i then 0 else q (W.cut.cls (i,true))) +
        ∑ c, if (W.record c).Closed then 0 else q c := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [mul_add,← W.gap_ports q,mul_sum,mul_sum]
  have u := g.double_count (fun _ => 1) q
  simp only [one_mul] at u
  rw [show (2:ℕ) = 1 + 1 by rfl]
  rw [u,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : W.gap i
  · simp [h]
  rw [W.class_step h,if_neg h,if_neg h]
  omega

theorem twist_sum {α : ℝ} (o : W.Ordered α) (q : F → Bit) :
    ∑ e, g.twist e * (q (g.strand e false) + q (g.strand e true)) =
      ∑ c, (((W.record c).marks : Bit) * q c + if (W.record c).Closed then 0 else q c) := by
  have bands := congrArg (fun n : ℕ => (n : Bit)) (g.strand_count (fun c => (q c).val))
  simp only [Nat.cast_sum,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,ZMod.natCast_zmod_val] at bands
  simp only [twist,add_assoc (1 : Bit),add_mul (1 : Bit),one_mul]
  rw [sum_add_distrib,bands,g.double_count W.neg,add_right_comm, sum_add_distrib (s := (univ : Finset F))]
  congr 1
  have h := weighted_fibre (fun i => W.cut.cls (i,true)) (fun i => if W.mark i then 1 else 0) q
  change (∑ c, ((W.record c).marks : Bit) * q c) = _ at h
  rw [h,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases m : W.gap i
  · have e := o.rim i m
    simp [Track.mark,m,(e _ .rfl).1,(e _ (sameCycle_apply_right.mpr .rfl)).1]
  rw [W.class_step m]
  have bit (a b x : Bit) : x + (a*x + b*x) = ((if a = b then (1:ℕ) else 0) : Bit) * x := by
    revert a b x; decide
  simpa only [Track.mark,m,not_false_eq_true,and_true,if_false,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using
    bit (W.neg i) (W.neg (W.next i)) (q (W.cut.cls (i,true)))

/-- Relative rank and its equality obstruction, before using any
irrationality or even the actual lengths of the matched intervals. -/
theorem test {α : ℝ} (o : W.Ordered α) (h : W.Connected)
    (A : Finset (Cycles W.next)) (B : Finset F)
    (a : ∃ i, i ∉ A) (b : ∃ c, c ∉ B)
    (compatible : ∀ i, W.gap i → cycle W.next i ∈ A →
      (W.cut.cls (i,true) ∈ B ∨ W.cut.cls (W.next i,false) ∈ B) →
        W.cut.cls (i,true) = W.cut.cls (W.next i,false)) :
    A.card + B.card ≤ Fintype.card E ∧
    (A.card + B.card = Fintype.card E →
      (∀ c ∈ B, (W.record c).marks % 2 = if (W.record c).Closed then 0 else 1) →
      ∃ p : Cycles W.next → Bit, (∀ i ∉ A, p i = 0) ∧
        ∀ e, p (g.row (e,false)) + p (g.row (e,true)) = g.twist e) := by
  obtain ⟨le,eq⟩ := g.relative o h A B a b compatible
  refine ⟨le,fun sat par => eq sat ?_⟩
  intro q off
  rw [g.twist_sum o]
  apply sum_eq_zero
  intro c _
  by_cases u : c ∈ B
  · have k : ((W.record c).marks : Bit) = if (W.record c).Closed then 0 else 1 := by
      apply (ZMod.val_injective _)
      rw [ZMod.val_natCast]
      rw [par c u]
      split <;> decide
    rw [k]
    split
    · simp
    rw [one_mul,CharTwo.add_self_eq_zero]
  simp [off c u]

end Bands

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/SimplePolygonLocal.lean
-- import hoisted: import PolygonDissection.TwoSegmentLocalSides
-- import hoisted: import PolygonDissection.PolygonBoundaryConnected
-- import hoisted: import PolygonDissection.ProblemStatement
-- import hoisted: import Mathlib.Logic.Equiv.Fin.Rotate

open Set
namespace PolygonDissection.SimplePolygonLocal
open LocalPolygonGeometry AffineSectorTransport LineBoundaryTransport TwoSegmentLocalSides
noncomputable section

theorem edgeSet_eq_segment (a b : Plane) : edgeSet a b = segment ℝ a b := by
  rw [segment_eq_image]
  unfold edgeSet
  apply congrArg (fun f : ℝ → Plane => f '' Icc 0 1)
  funext t
  apply Prod.ext <;> dsimp [GeometricSubdivision.edgePoint] <;> ring

theorem rotate_eq_next {n : ℕ} (i : Fin n) : finRotate n i = ProblemStatement.next i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    apply Fin.ext
    rw [coe_finRotate]
    change (if i = Fin.last n then 0 else i.val+1) = (i.val+1)%(n+1)
    split_ifs with h
    · subst i
      simp
    · rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ (Fin.val_lt_last h))]

theorem next_ne_self {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : ProblemStatement.next i ≠ i := by
  intro he
  have hval := congrArg Fin.val he
  dsimp [ProblemStatement.next] at hval
  by_cases hi : i.val+1 < n
  · rw [Nat.mod_eq_of_lt hi] at hval
    omega
  · have ht : i.val+1 = n := by omega
    rw [ht,Nat.mod_self] at hval
    omega

theorem next_next_ne_self {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ProblemStatement.next (ProblemStatement.next i) ≠ i := by
  intro he
  have hval := congrArg Fin.val he
  dsimp [ProblemStatement.next] at hval
  by_cases h1 : i.val+1 < n
  · rw [Nat.mod_eq_of_lt h1] at hval
    by_cases h2 : i.val+2 < n
    · have heq : i.val+1+1 = i.val+2 := by omega
      rw [heq,Nat.mod_eq_of_lt h2] at hval
      omega
    · have heq : i.val+1+1 = n := by omega
      rw [heq,Nat.mod_self] at hval
      omega
  · have heq : i.val+1 = n := by omega
    rw [heq,Nat.mod_self] at hval
    simp only [zero_add,Nat.mod_eq_of_lt (show 1 < n by omega)] at hval
    omega

theorem simple_boundary_preconnected (P : Set Plane) (hP : ProblemStatement.SimpleBoundary P) :
    IsPreconnected (frontier P) := by
  obtain ⟨n,hn,v,hv,hboundary,hsimple⟩ := hP
  have hn0 : 0 < n := by omega
  let w : ℕ → Plane := fun k => v ⟨k%n,Nat.mod_lt k hn0⟩
  apply PolygonBoundaryConnected.boundary_preconnected P w n
  rw [hboundary]
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    apply mem_iUnion₂.mpr
    refine ⟨i.val,Finset.mem_range.mpr i.isLt,?_⟩
    rw [edgeSet_eq_segment]
    simpa [w,ProblemStatement.edge,ProblemStatement.next,Nat.mod_eq_of_lt i.isLt] using hi
  · intro hu
    obtain ⟨k,hk,hx⟩ := mem_iUnion₂.mp hu
    have hkn : k < n := Finset.mem_range.mp hk
    refine mem_iUnion.mpr ⟨⟨k,hkn⟩,?_⟩
    rw [edgeSet_eq_segment] at hx
    simpa [w,ProblemStatement.edge,ProblemStatement.next,Nat.mod_eq_of_lt hkn] using hx


/-- Every boundary point of the original simple-boundary definition has local
sides. This derives the interface rather than adding it to SimplePolygon. -/
theorem simple_boundary_local_sides (P : Set Plane)
    (hP : ProblemStatement.SimpleBoundary P) :
    ∀ p ∈ frontier P, ∃ U A B : Set Plane,
      IsOpen U ∧ p ∈ U ∧ IsPreconnected A ∧ IsPreconnected B ∧
      U \ frontier P = A ∪ B ∧
      U ∩ frontier P ⊆ closure A ∧ U ∩ frontier P ⊆ closure B := by
  classical
  obtain ⟨n,hn,v,hv,hboundary,hsimple⟩ := hP
  let next := finRotate n
  have hraw : frontier P = ⋃ i, edgeSet (v i) (v (next i)) := by
    simpa only [next,edgeSet_eq_segment,rotate_eq_next,ProblemStatement.edge] using hboundary
  have hrawsimple : ∀ i j, i ≠ j →
      edgeSet (v i) (v (next i)) ∩ edgeSet (v j) (v (next j)) ⊆
        ({v i,v (next i)} : Set Plane) ∩ {v j,v (next j)} := by
    intro i j hij x hx
    have hh := hsimple i j hij x (by simpa only
      [next,edgeSet_eq_segment,rotate_eq_next,ProblemStatement.edge] using hx)
    simpa only [mem_inter_iff,mem_insert_iff,mem_singleton_iff,next,rotate_eq_next] using hh
  intro p hp
  by_cases hvp : ∃ k, p = v k
  · obtain ⟨k,rfl⟩ := hvp
    obtain ⟨r,hr,hloc⟩ := local_boundary_at_vertex v hv next hrawsimple k
    have hbk : v (next k) ≠ v k := by
      intro h
      exact next_ne_self hn k (by simpa only [next,rotate_eq_next] using hv h)
    have hak : v (next.symm k) ≠ v k := by
      intro h
      have he := congrArg next (hv h)
      have heq : next k = k := (by simpa using he.symm)
      exact next_ne_self hn k (by simpa only [next,rotate_eq_next] using heq)
    have hab : v (next.symm k) ≠ v (next k) := by
      intro h
      have he := congrArg next (hv h)
      have heq : next (next k) = k := by simpa using he.symm
      exact next_next_ne_self hn k (by simpa only [next,rotate_eq_next] using heq)
    have hkj : k ≠ next.symm k := by
      intro h
      exact hak (congrArg v h.symm)
    have hinter : edgeSet (v k) (v (next.symm k)) ∩ edgeSet (v k) (v (next k)) ⊆ {v k} := by
      intro x hx
      have hleft : x ∈ edgeSet (v (next.symm k)) (v k) := by
        rw [edge_symmetric]
        exact hx.1
      have hh := hrawsimple k (next.symm k) hkj ⟨hx.2,by simpa using hleft⟩
      simp only [mem_inter_iff,mem_insert_iff,mem_singleton_iff,next.apply_symm_apply] at hh
      rcases hh.1 with he | he
      · exact he
      rcases hh.2 with ha | ha
      · exact False.elim (hab (ha.symm.trans he))
      · exact ha
    apply two_segments_local_sides P (v k) (v (next.symm k)) (v (next k)) hak hbk hinter
      (Metric.ball (v k) r) Metric.isOpen_ball (Metric.mem_ball_self hr)
    ext x
    constructor
    · rintro ⟨hx,hxf⟩
      have he := (hloc x hx).mp (by rw [← hraw]; exact hxf)
      refine ⟨hx,?_⟩
      simpa only [edge_symmetric (v (next.symm k)) (v k),union_comm] using he
    · rintro ⟨hx,he⟩
      refine ⟨hx,?_⟩
      rw [hraw]
      apply (hloc x hx).mpr
      simpa only [edge_symmetric (v (next.symm k)) (v k),union_comm] using he
  · have hnov : ∀ i, p ≠ v i := fun i hi => hvp ⟨i,hi⟩
    obtain ⟨k,r,hr,hloc⟩ := local_boundary_off_vertices v next hrawsimple p
      (by rw [← hraw]; exact hp) hnov
    have hpk : p ∈ edgeSet (v k) (v (next k)) :=
      (hloc p (Metric.mem_ball_self hr)).mp (by rw [← hraw]; exact hp)
    have hab : v k ≠ v (next k) := by
      intro he
      exact next_ne_self hn k (by simpa only [next,rotate_eq_next] using (hv he).symm)
    apply interior_edge_local_sides P (v k) (v (next k)) p hab hpk (hnov k) (hnov (next k))
      (Metric.ball p r) Metric.isOpen_ball (Metric.mem_ball_self hr)
    ext x
    exact and_congr_right (fun hx => by rw [hraw]; exact hloc x hx)

/-- Regular closedness follows solely from the original SimplePolygon fields. -/
theorem simple_polygon_regular_closed (P : Set Plane)
    (hP : ProblemStatement.SimplePolygon P) : closure (interior P) = P := by
  obtain ⟨hcompact,hinterior,hboundary⟩ := hP
  exact RegularClosedFromSectors.regular_closed_of_local_sides P hcompact.isClosed
    hinterior (PolygonBoundaryConnected.compact_interior_ne_univ P hcompact)
    (simple_boundary_preconnected P hboundary) (simple_boundary_local_sides P hboundary)

/-- For an original simple polygon, interior-disjointness implies exclusion of
its entire closed set from the other part's interior. -/
theorem simple_polygon_no_intrusion (P Q : Set Plane)
    (hP : ProblemStatement.SimplePolygon P)
    (hdis : Disjoint (interior P) (interior Q)) : Disjoint P (interior Q) := by
  rw [← simple_polygon_regular_closed P hP]
  exact hdis.closure_left isOpen_interior

/-- Intersections of interior-disjoint original simple polygons lie on both
boundaries. The shared-boundary property is a conclusion. -/
theorem simple_polygon_intersection_boundary (P Q : Set Plane)
    (hP : ProblemStatement.SimplePolygon P) (hQ : ProblemStatement.SimplePolygon Q)
    (hdis : Disjoint (interior P) (interior Q)) :
    P ∩ Q ⊆ frontier P ∩ frontier Q := by
  have hPQ := simple_polygon_no_intrusion P Q hP hdis
  have hQP := simple_polygon_no_intrusion Q P hQ hdis.symm
  intro x hx
  rw [hP.1.isClosed.frontier_eq,hQ.1.isClosed.frontier_eq]
  exact ⟨⟨hx.1,fun hi => Set.disjoint_left.mp hQP hx.2 hi⟩,
    ⟨hx.2,fun hi => Set.disjoint_left.mp hPQ hx.1 hi⟩⟩

/-- For a family of original simple polygons, the closed-part/interior
exclusion follows from the original pairwise interior-disjointness. -/
theorem family_no_intrusion {I : Type*} (P : I → Set Plane)
    (hP : ∀ i, ProblemStatement.SimplePolygon (P i))
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    Pairwise (fun i j => Disjoint (P i) (interior (P j))) := by
  intro i j hij
  exact simple_polygon_no_intrusion (P i) (P j) (hP i) (hdis hij)

end
end PolygonDissection.SimplePolygonLocal

#print axioms PolygonDissection.SimplePolygonLocal.edgeSet_eq_segment

#print axioms PolygonDissection.SimplePolygonLocal.rotate_eq_next

#print axioms PolygonDissection.SimplePolygonLocal.next_ne_self

#print axioms PolygonDissection.SimplePolygonLocal.next_next_ne_self

#print axioms PolygonDissection.SimplePolygonLocal.simple_boundary_preconnected

#print axioms PolygonDissection.SimplePolygonLocal.simple_boundary_local_sides

#print axioms PolygonDissection.SimplePolygonLocal.simple_polygon_regular_closed

#print axioms PolygonDissection.SimplePolygonLocal.simple_polygon_no_intrusion

#print axioms PolygonDissection.SimplePolygonLocal.simple_polygon_intersection_boundary
#print axioms PolygonDissection.SimplePolygonLocal.family_no_intrusion
end

section
-- Source: PolygonDissection/Noncrossing.lean
-- import hoisted: import PolygonDissection.SimplePolygonLocal

open Set
namespace PolygonDissection.Noncrossing
open LocalPolygonGeometry AffineSectorTransport LineBoundaryTransport SimplePolygonLocal
noncomputable section

def upper (r : ℝ) : Set Plane := Ioo (-r) r ×ˢ Ioo 0 r
def lower (r : ℝ) : Set Plane := Ioo (-r) r ×ˢ Ioo (-r) 0

theorem small_segment_point (w : Plane) {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ GeometricSubdivision.edgePoint 0 w t ∈ LocalSectors.box r := by
  have hc : Continuous (GeometricSubdivision.edgePoint (0 : Plane) w) :=
    (continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.mul continuous_const))
  have ho : IsOpen ((GeometricSubdivision.edgePoint (0 : Plane) w) ⁻¹' LocalSectors.box r) :=
    (isOpen_Ioo.prod isOpen_Ioo).preimage hc
  have hz : (0 : ℝ) ∈ (GeometricSubdivision.edgePoint (0 : Plane) w) ⁻¹' LocalSectors.box r := by
    constructor <;> constructor <;> dsimp [GeometricSubdivision.edgePoint] <;> linarith
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp ho 0 hz
  let t := min ε 1 / 2
  have ht : 0 < t := half_pos (lt_min hε zero_lt_one)
  have htε : t < ε := by have := min_le_left ε 1; dsimp [t]; linarith [lt_min hε zero_lt_one]
  have ht1 : t ≤ 1 := by have := min_le_right ε 1; dsimp [t]; linarith [lt_min hε zero_lt_one]
  refine ⟨t,ht,ht1,hball ?_⟩
  simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht] using htε

/-- If both sides of a locally straight boundary meet Q, regular closedness
forces an intrusion into the interior of P. -/
theorem straight_box_excludes_both_sides (P Q : Set Plane) (hP : IsClosed P)
    (hreg : closure (interior P) = P) (hp : (0 : Plane) ∈ frontier P)
    {r : ℝ} (hr : 0 < r)
    (hchart : LocalSectors.box r ∩ frontier P = LocalSectors.box r ∩ {z : Plane | z.2=0})
    (hdis : Disjoint Q (interior P))
    (hup : (upper r ∩ Q).Nonempty) (hlo : (lower r ∩ Q).Nonempty) : False := by
  have hU : IsOpen (LocalSectors.box r) := isOpen_Ioo.prod isOpen_Ioo
  have h0 : (0 : Plane) ∈ LocalSectors.box r := by constructor <;> constructor <;> dsimp <;> linarith
  have hcl : (0 : Plane) ∈ closure (interior P) := by rw [hreg]; rw [hP.frontier_eq] at hp; exact hp.1
  obtain ⟨x,hxU,hxI⟩ := mem_closure_iff.mp hcl _ hU h0
  have havoid (S : Set Plane) (hS : S ⊆ LocalSectors.box r) (hy : ∀ z ∈ S, z.2 ≠ 0) :
      Disjoint S (frontier P) := by
    apply Set.disjoint_left.mpr
    intro z hz hf
    have hzero := ((Set.ext_iff.mp hchart z).mp ⟨hS hz,hf⟩).2
    exact hy z hz hzero
  have huavoid : Disjoint (upper r) (frontier P) := by
    apply havoid _ (fun z hz => ⟨hz.1,by constructor <;> linarith [hz.2.1,hz.2.2]⟩)
    exact fun z hz => ne_of_gt hz.2.1
  have hlavoid : Disjoint (lower r) (frontier P) := by
    apply havoid _ (fun z hz => ⟨hz.1,by constructor <;> linarith [hz.2.1,hz.2.2]⟩)
    exact fun z hz => ne_of_lt hz.2.2
  have huout : upper r ⊆ Pᶜ := by
    rcases RegularClosedFromSectors.side_dichotomy P (upper r) hP
      (((convex_Ioo (𝕜 := ℝ) (-r) r).prod (convex_Ioo 0 r)).isPreconnected) huavoid with hi | ho
    · obtain ⟨z,hzS,hzQ⟩ := hup
      exact False.elim (Set.disjoint_left.mp hdis hzQ (hi hzS))
    · exact ho
  have hlout : lower r ⊆ Pᶜ := by
    rcases RegularClosedFromSectors.side_dichotomy P (lower r) hP
      (((convex_Ioo (𝕜 := ℝ) (-r) r).prod (convex_Ioo (-r) 0)).isPreconnected) hlavoid with hi | ho
    · obtain ⟨z,hzS,hzQ⟩ := hlo
      exact False.elim (Set.disjoint_left.mp hdis hzQ (hi hzS))
    · exact ho
  have hxy : x.2 ≠ 0 := by
    intro hzero
    have hf : x ∈ frontier P := ((Set.ext_iff.mp hchart x).mpr ⟨hxU,hzero⟩).2
    rw [hP.frontier_eq] at hf
    exact hf.2 hxI
  rcases lt_or_gt_of_ne hxy with h | h
  · exact hlout ⟨hxU.1,hxU.2.1,h⟩ (interior_subset hxI)
  · exact huout ⟨hxU.1,h,hxU.2.2⟩ (interior_subset hxI)

/-- A transverse segment through the origin enters both sides of every small
straight-boundary neighborhood, contradicting closed-part/interior exclusion. -/
theorem normalized_transverse_segment (P Q : Set Plane) (hP : IsClosed P)
    (hreg : closure (interior P) = P) (hp : (0 : Plane) ∈ frontier P)
    {r : ℝ} (hr : 0 < r)
    (hchart : LocalSectors.box r ∩ frontier P = LocalSectors.box r ∩ {z : Plane | z.2=0})
    (hdis : Disjoint Q (interior P)) (c d : Plane) (s : ℝ)
    (hs0 : 0 < s) (hs1 : s < 1) (he : GeometricSubdivision.edgePoint c d s = 0)
    (htrans : c.2 ≠ d.2) (hseg : edgeSet c d ⊆ Q) : False := by
  have hz : (1-s)*c.2+s*d.2 = 0 := by
    have hh := congrArg Prod.snd he
    dsimp [GeometricSubdivision.edgePoint] at hh
    nlinarith
  have hc0 : c.2 ≠ 0 := by
    intro hc
    have hm : s*d.2=0 := by simpa [hc] using hz
    have hd0 := (mul_eq_zero.mp hm).resolve_left (ne_of_gt hs0)
    exact htrans (hc.trans hd0.symm)
  have hsign : (c.2 < 0 ∧ 0 < d.2) ∨ (0 < c.2 ∧ d.2 < 0) := by
    rcases lt_or_gt_of_ne hc0 with hc | hc
    · left
      refine ⟨hc,?_⟩
      by_contra hd
      have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr hs1) hc
      have hnonpos := mul_nonpos_of_nonneg_of_nonpos hs0.le (le_of_not_gt hd)
      linarith
    · right
      refine ⟨hc,?_⟩
      by_contra hd
      have hpos := mul_pos (sub_pos.mpr hs1) hc
      have hnonneg := mul_nonneg hs0.le (le_of_not_gt hd)
      linarith
  have hpseg : (0 : Plane) ∈ segment ℝ c d := by
    rw [← edgeSet_eq_segment]
    exact ⟨s,⟨hs0.le,hs1.le⟩,he⟩
  have hsubsetC : edgeSet 0 c ⊆ Q := by
    rw [edgeSet_eq_segment]
    exact ((convex_segment (𝕜 := ℝ) c d).segment_subset hpseg (left_mem_segment ℝ c d)).trans
      (by simpa only [edgeSet_eq_segment] using hseg)
  have hsubsetD : edgeSet 0 d ⊆ Q := by
    rw [edgeSet_eq_segment]
    exact ((convex_segment (𝕜 := ℝ) c d).segment_subset hpseg (right_mem_segment ℝ c d)).trans
      (by simpa only [edgeSet_eq_segment] using hseg)
  obtain ⟨tc,htc,htc1,hcbox⟩ := small_segment_point c hr
  obtain ⟨td,htd,htd1,hdbox⟩ := small_segment_point d hr
  have hcQ := hsubsetC (show GeometricSubdivision.edgePoint 0 c tc ∈ edgeSet 0 c from
    ⟨tc,⟨htc.le,htc1⟩,rfl⟩)
  have hdQ := hsubsetD (show GeometricSubdivision.edgePoint 0 d td ∈ edgeSet 0 d from
    ⟨td,⟨htd.le,htd1⟩,rfl⟩)
  have hcY : (GeometricSubdivision.edgePoint 0 c tc).2 = tc*c.2 := by simp [GeometricSubdivision.edgePoint]
  have hdY : (GeometricSubdivision.edgePoint 0 d td).2 = td*d.2 := by simp [GeometricSubdivision.edgePoint]
  apply straight_box_excludes_both_sides P Q hP hreg hp hr hchart hdis
  · rcases hsign with h | h
    · refine ⟨_,⟨hdbox.1,?_,hdbox.2.2⟩,hdQ⟩
      rw [hdY]; exact mul_pos htd h.2
    · refine ⟨_,⟨hcbox.1,?_,hcbox.2.2⟩,hcQ⟩
      rw [hcY]; exact mul_pos htc h.1
  · rcases hsign with h | h
    · refine ⟨_,⟨hcbox.1,hcbox.2.1,?_⟩,hcQ⟩
      rw [hcY]; exact mul_neg_of_pos_of_neg htc h.1
    · refine ⟨_,⟨hdbox.1,hdbox.2.1,?_⟩,hdQ⟩
      rw [hdY]; exact mul_neg_of_pos_of_neg htd h.2

/-- A transverse crossing of an actual locally straight part boundary and an
interior point of a second part's segment is impossible. -/
theorem no_transverse_crossing (P Q : Set Plane)
    (hP : ProblemStatement.SimplePolygon P) (hdis : Disjoint Q (interior P))
    (a b c d p : Plane) (hab : a ≠ b) (t s : ℝ)
    (ht0 : 0 < t) (ht1 : t < 1) (hs0 : 0 < s) (hs1 : s < 1)
    (heP : GeometricSubdivision.edgePoint a b t = p)
    (heQ : GeometricSubdivision.edgePoint c d s = p)
    (hsegQ : edgeSet c d ⊆ Q)
    (N : Set Plane) (hN : IsOpen N) (hpN : p ∈ N) (hp : p ∈ frontier P)
    (hboundary : N ∩ frontier P = N ∩ edgeSet a b) :
    det (b.1-a.1,b.2-a.2) (d.1-c.1,d.2-c.2) = 0 := by
  by_contra htrans
  let u : Plane := (b.1-a.1,b.2-a.2)
  let Ju : Plane := (-u.2,u.1)
  have hu : u ≠ 0 := by
    intro h
    apply hab
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    apply Prod.ext <;> dsimp [u] at hx hy <;> linarith
  have hd : det u Ju ≠ 0 := ne_of_gt (perpendicular_det_pos u hu)
  let F := chart p u Ju hd
  have hF0 : F (0,0) = p := by ext <;> simp [F,chart,affine]
  have hFa : F (-t,0) = a := by
    apply Prod.ext <;> dsimp [F,chart,affine,u,Ju]
    all_goals rw [← heP]; dsimp [GeometricSubdivision.edgePoint]; ring
  have hFb : F (1-t,0) = b := by
    apply Prod.ext <;> dsimp [F,chart,affine,u,Ju]
    all_goals rw [← heP]; dsimp [GeometricSubdivision.edgePoint]; ring
  have hseg : F '' (Icc (-t) (1-t) ×ˢ ({0} : Set ℝ)) = edgeSet a b := by
    rw [← horizontal_segment (-t) (1-t) (by linarith)]
    change affine p u Ju '' edgeSet (-t,0) (1-t,0) = _
    rw [affine_image_edge]
    change edgeSet (F (-t,0)) (F (1-t,0)) = _
    rw [hFa,hFb]
  obtain ⟨ε,hε,hεN⟩ := Metric.isOpen_iff.mp (F.isOpen_preimage.mpr hN)
    (0,0) (by change F (0,0) ∈ N; simpa only [hF0] using hpN)
  let r := min ε (min t (1-t))
  have hr : 0 < r := lt_min hε (lt_min ht0 (sub_pos.mpr ht1))
  have hbox : LocalSectors.box r ⊆ F ⁻¹' N := by
    rw [box_eq_ball]
    exact (Metric.ball_subset_ball (min_le_left ε _)).trans hεN
  have hnorm : LocalSectors.box r ∩ frontier (F ⁻¹' P) =
      LocalSectors.box r ∩ {z : Plane | z.2=0} := by
    rw [← interval_in_box (L := -t) (R := 1-t)
      (by simp only [neg_neg]; exact (min_le_right ε _).trans (min_le_left t (1-t)))
      ((min_le_right ε _).trans (min_le_right t (1-t))),← F.preimage_frontier]
    ext z
    apply and_congr_right
    intro hz
    have hn : F z ∈ N := hbox hz
    have hh := Set.ext_iff.mp hboundary (F z)
    rw [← hseg] at hh
    simpa only [mem_inter_iff,hn,true_and,mem_preimage,F.injective.mem_set_image] using hh
  have hclosed : IsClosed (F ⁻¹' P) := hP.1.isClosed.preimage F.continuous
  have hreg : closure (interior (F ⁻¹' P)) = F ⁻¹' P := by
    rw [← F.preimage_interior,← F.preimage_closure,simple_polygon_regular_closed P hP]
  have hfp : (0 : Plane) ∈ frontier (F ⁻¹' P) := by
    rw [← F.preimage_frontier]
    change F (0,0) ∈ frontier P
    rwa [hF0]
  have hdis' : Disjoint (F ⁻¹' Q) (interior (F ⁻¹' P)) := by
    rw [← F.preimage_interior]
    exact Set.disjoint_left.mpr (fun z hzQ hzP => Set.disjoint_left.mp hdis hzQ hzP)
  have he : GeometricSubdivision.edgePoint (F.symm c) (F.symm d) s = 0 := by
    apply F.injective
    change affine p u Ju (GeometricSubdivision.edgePoint (F.symm c) (F.symm d) s) = _
    rw [affine_edgePoint]
    change GeometricSubdivision.edgePoint (F (F.symm c)) (F (F.symm d)) s = F (0,0)
    rw [F.apply_symm_apply,F.apply_symm_apply,heQ,hF0]
  have hym : (F.symm c).2 ≠ (F.symm d).2 := by
    intro hh
    change (u.1*(c.2-p.2)-u.2*(c.1-p.1))/det u Ju =
      (u.1*(d.2-p.2)-u.2*(d.1-p.1))/det u Ju at hh
    have hnum := congrArg (fun z : ℝ => z * det u Ju) hh
    simp only [div_mul_cancel₀ _ hd] at hnum
    apply htrans
    dsimp [det,u] at hnum ⊢
    nlinarith
  have himage : F '' edgeSet (F.symm c) (F.symm d) = edgeSet c d := by
    change affine p u Ju '' edgeSet (F.symm c) (F.symm d) = _
    rw [affine_image_edge]
    change edgeSet (F (F.symm c)) (F (F.symm d)) = _
    rw [F.apply_symm_apply,F.apply_symm_apply]
  apply normalized_transverse_segment (F ⁻¹' P) (F ⁻¹' Q) hclosed hreg hfp hr hnorm hdis'
    (F.symm c) (F.symm d) s hs0 hs1 he hym
  intro z hz
  apply hsegQ
  rw [← himage]
  exact mem_image_of_mem F hz

/-- From the original SimplePolygon definitions, choose a raw boundary list
and prove every crossing away from its vertices is collinear. -/
theorem simple_polygon_boundary_non_crossing (P Q : Set Plane)
    (hP : ProblemStatement.SimplePolygon P) (hQ : ProblemStatement.SimplePolygon Q)
    (hdis : Disjoint (interior P) (interior Q)) :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ v : Fin n → Plane, Function.Injective v ∧
      frontier P = (⋃ i, ProblemStatement.edge v i) ∧
      ∀ p ∈ frontier P, (∀ i, p ≠ v i) →
        ∀ c d : Plane, ∀ s : ℝ, 0 < s → s < 1 →
          GeometricSubdivision.edgePoint c d s = p → edgeSet c d ⊆ Q →
          ∃ k : Fin n, ∃ t : ℝ, 0 < t ∧ t < 1 ∧
            GeometricSubdivision.edgePoint (v k) (v (ProblemStatement.next k)) t = p ∧
            det ((v (ProblemStatement.next k)).1-(v k).1,
                 (v (ProblemStatement.next k)).2-(v k).2) (d.1-c.1,d.2-c.2) = 0 := by
  classical
  obtain ⟨n,hn,v,hv,hboundary,hsimple⟩ := hP.2.2
  refine ⟨n,hn,v,hv,hboundary,?_⟩
  intro p hp hnov c d s hs0 hs1 heQ hsegQ
  let next := finRotate n
  have hraw : frontier P = ⋃ i, edgeSet (v i) (v (next i)) := by
    simpa only [next,edgeSet_eq_segment,rotate_eq_next,ProblemStatement.edge] using hboundary
  have hrawsimple : ∀ i j, i ≠ j →
      edgeSet (v i) (v (next i)) ∩ edgeSet (v j) (v (next j)) ⊆
        ({v i,v (next i)} : Set Plane) ∩ {v j,v (next j)} := by
    intro i j hij x hx
    have hh := hsimple i j hij x (by simpa only
      [next,edgeSet_eq_segment,rotate_eq_next,ProblemStatement.edge] using hx)
    simpa only [mem_inter_iff,mem_insert_iff,mem_singleton_iff,next,rotate_eq_next] using hh
  obtain ⟨k,r,hr,hloc⟩ := local_boundary_off_vertices v next hrawsimple p
    (by rw [← hraw]; exact hp) hnov
  have hpseg : p ∈ edgeSet (v k) (v (next k)) :=
    (hloc p (Metric.mem_ball_self hr)).mp (by rw [← hraw]; exact hp)
  obtain ⟨t,ht,heP⟩ := hpseg
  have ht0 : 0 < t := by
    by_contra h
    have hz : t=0 := le_antisymm (le_of_not_gt h) ht.1
    apply hnov k
    rw [← heP,hz]
    simp [GeometricSubdivision.edgePoint]
  have ht1 : t < 1 := by
    by_contra h
    have hz : t=1 := le_antisymm ht.2 (le_of_not_gt h)
    apply hnov (next k)
    rw [← heP,hz]
    simp [GeometricSubdivision.edgePoint]
  have hab : v k ≠ v (next k) := by
    intro h
    exact next_ne_self hn k (by simpa only [next,rotate_eq_next] using (hv h).symm)
  have hN : Metric.ball p r ∩ frontier P = Metric.ball p r ∩ edgeSet (v k) (v (next k)) := by
    ext x
    exact and_congr_right (fun hx => by rw [hraw]; exact hloc x hx)
  have hzero := no_transverse_crossing P Q hP
    (simple_polygon_no_intrusion Q P hQ hdis.symm) (v k) (v (next k)) c d p hab t s
    ht0 ht1 hs0 hs1 heP heQ hsegQ (Metric.ball p r) Metric.isOpen_ball
    (Metric.mem_ball_self hr) hp hN
  refine ⟨k,t,ht0,ht1,?_,?_⟩
  · simpa only [next,rotate_eq_next] using heP
  · simpa only [next,rotate_eq_next] using hzero

end
end PolygonDissection.Noncrossing

#print axioms PolygonDissection.Noncrossing.small_segment_point

#print axioms PolygonDissection.Noncrossing.straight_box_excludes_both_sides

#print axioms PolygonDissection.Noncrossing.normalized_transverse_segment

#print axioms PolygonDissection.Noncrossing.no_transverse_crossing

#print axioms PolygonDissection.Noncrossing.simple_polygon_boundary_non_crossing
end

section
-- Source: PolygonDissection/Research/CornerDeletion/CutAngle.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.CornerDeletion.Deletion
-- import hoisted: import Mathlib.Tactic.Linarith

/-! # Quantized cuts after deleting sources

Weights and exterior turns are measured in units of π. The signed incidence
sum is outgoing minus incoming. Only deleted edges need positive weights.
The surviving local rule is an integral congruence. No bipartition of the
surviving graph or bound on its vertex degrees is required. -/

namespace PolygonDissection.Research.CornerDeletion
open LeafComponentBalance
open scoped BigOperators Classical
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (u v : E → V) (D : Finset V) (w : E → ℝ) (turn : V → ℝ)

def cutWeight (C : Finset V) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e => u e ∈ D ∧ v e ∈ C), w e

/-- Each residual component must pay at least one unit. -/
def charge (C : Finset V) : ℝ := cutWeight u v D w C + ∑ x ∈ C, turn x

variable (away : ∀ e, v e ∉ D) (hits : MeetsEveryComponent u v D)
variable (pos : ∀ e, u e ∈ D → 0 < w e) (nonneg : ∀ x ∉ D, 0 ≤ turn x)
variable (integral : ∀ x ∉ D, ∃ z : ℤ, turn x - demand u v w x = (z : ℝ))

include away hits pos in
theorem cutWeight_pos {C : Finset V} (hC : C ∈ remaining u v D) :
    0 < cutWeight u v D w C := by
  obtain ⟨e,hu,hv⟩ := exists_cut u v D away hits hC
  exact Finset.sum_pos (fun i hi => pos i (Finset.mem_filter.mp hi).2.1)
    ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,hv⟩⟩

include away in
/-- Cancellation takes place separately at every *occurrence* with
both endpoints in the component. -/
theorem demand_on_remaining {C : Finset V} (hC : C ∈ remaining u v D) :
    ∑ x ∈ C, demand u v w x = -cutWeight u v D w C := by
  unfold demand cutWeight
  rw [Finset.sum_comm,Finset.sum_filter,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_sub_distrib]
  calc
    _ = (if u e ∈ C then w e else 0) - (if v e ∈ C then w e else 0) := by
      apply congrArg₂ (· - ·)
      all_goals
        apply sum_supported
        · exact if_pos rfl
        · intro y ne; exact if_neg ne
    _ = _ := by
      by_cases he : u e ∈ D
      · have out : u e ∉ C := fun hx => Finset.mem_compl.mp (remaining_subset u v D away hC hx) he
        simp [he,out]
      · simp only [kept_iff u v D hC e he,he,false_and,if_false,sub_self,neg_zero]

/-- Integrality can be summed without fixing a single global choice
of the integer lifts. -/
theorem integral_sum {X : Type*} (S : Finset X) (f : X → ℝ)
    (h : ∀ x ∈ S, ∃ z : ℤ, f x = (z : ℝ)) :
    ∃ z : ℤ, (∑ x ∈ S, f x) = (z : ℝ) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x S hx ih =>
    obtain ⟨a,ha⟩ := h x (Finset.mem_insert_self _ _)
    obtain ⟨b,hb⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    exact ⟨a+b,by rw [Finset.sum_insert hx,ha,hb,Int.cast_add]⟩

include away integral in
theorem charge_integral {C : Finset V} (hC : C ∈ remaining u v D) :
    ∃ z : ℤ, charge u v D w turn C = (z : ℝ) := by
  obtain ⟨z,hz⟩ := integral_sum C (fun x => turn x - demand u v w x)
    (fun x hx => integral x (Finset.mem_compl.mp (remaining_subset u v D away hC hx)))
  rw [Finset.sum_sub_distrib,demand_on_remaining u v D w away hC,sub_neg_eq_add,add_comm] at hz
  exact ⟨z,hz⟩

include away hits pos nonneg integral in
theorem charge_pos_int {C : Finset V} (hC : C ∈ remaining u v D) :
    ∃ z : ℤ, 0 < z ∧ charge u v D w turn C = (z : ℝ) := by
  have positive : 0 < charge u v D w turn C :=
    add_pos_of_pos_of_nonneg (cutWeight_pos u v D w away hits pos hC)
      (Finset.sum_nonneg (fun x hx => nonneg x (Finset.mem_compl.mp (remaining_subset u v D away hC hx))))
  obtain ⟨z,hz⟩ := charge_integral u v D w turn away integral hC
  rw [hz] at positive
  exact ⟨z,by exact_mod_cast positive,hz⟩

include away in
theorem sum_charge :
    ∑ C ∈ remaining u v D, charge u v D w turn C =
      (∑ x ∈ D, demand u v w x) + ∑ x ∈ Dᶜ, turn x := by
  have each (C) (hC : C ∈ remaining u v D) :
      charge u v D w turn C = ∑ x ∈ C, (turn x - demand u v w x) := by
    rw [Finset.sum_sub_distrib,demand_on_remaining u v D w away hC,sub_neg_eq_add,add_comm]; rfl
  rw [Finset.sum_congr rfl each,sum_remaining u v D away,Finset.sum_sub_distrib]
  have eq := Finset.sum_add_sum_compl D (demand u v w)
  rw [demand_sum] at eq
  linarith

include away hits pos nonneg integral in
/-- The combinatorial and angular estimates meet at the exact number
of surviving components. Both directions of the equality test are included. -/
theorem remaining_le_angles :
    ((remaining u v D).card : ℝ) ≤ (∑ x ∈ D, demand u v w x) + ∑ x ∈ Dᶜ, turn x ∧
    (((remaining u v D).card : ℝ) = (∑ x ∈ D, demand u v w x) + ∑ x ∈ Dᶜ, turn x ↔
      ∀ C ∈ remaining u v D, charge u v D w turn C = 1) := by
  have le (C) (hC : C ∈ remaining u v D) : (1 : ℝ) ≤ charge u v D w turn C := by
    obtain ⟨z,hz,eq⟩ := charge_pos_int u v D w turn away hits pos nonneg integral hC
    rw [eq]
    exact_mod_cast (show (1 : ℤ) ≤ z by omega)
  have count : (∑ _ ∈ remaining u v D, (1 : ℝ)) = (remaining u v D).card := by simp
  rw [← sum_charge u v D w turn away,← count]
  exact ⟨Finset.sum_le_sum le,(Finset.sum_eq_sum_iff_of_le le).trans
    (forall_congr' fun _ => forall_congr' fun _ => eq_comm)⟩

include away hits pos nonneg integral in
/-- Source deletion in its general form. -/
theorem deletion_bound :
    ((euler V E : ℝ) + excess u v D) ≤ (∑ x ∈ D, demand u v w x) + ∑ x ∈ Dᶜ, turn x ∧
    ((euler V E : ℝ) + excess u v D = (∑ x ∈ D, demand u v w x) + ∑ x ∈ Dᶜ, turn x ↔
      ForestAfter u v D ∧ ∀ C ∈ remaining u v D, charge u v D w turn C = 1) := by
  obtain ⟨lo,loEq⟩ := euler_le_remaining u v D away
  obtain ⟨hi,hiEq⟩ := remaining_le_angles u v D w turn away hits pos nonneg integral
  have low : (euler V E : ℝ) + excess u v D ≤ (remaining u v D).card := by exact_mod_cast lo
  refine ⟨low.trans hi,?_⟩
  rw [← loEq,← hiEq]
  constructor
  · intro eq
    exact ⟨by exact_mod_cast low.antisymm (hi.trans_eq eq.symm),hi.antisymm (eq.symm.trans_le low)⟩
  · rintro ⟨h,k⟩
    rw [← k]
    exact_mod_cast h

end
end PolygonDissection.Research.CornerDeletion
end

section
-- Source: PolygonDissection/Research/RowGraph/PinBalance.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.RowGraph.PathTest

/-! # The actual row lengths and the cost of pinning a shore -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section


namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)
local notation "R" => Cycles W.next
local notation "F" => W.cut.Class
variable {α : ℝ} (o : W.Ordered α)

def gaps (k : Bool) := univ.filter fun i => W.gap i ∧ W.kind i = k

theorem gaps_mem (k i) : i ∈ W.gaps k ↔ W.gap i ∧ W.kind i = k :=
  mem_filter.trans (and_iff_right (mem_univ i))

include o

theorem gap_visits (k) : W.tally (fun d => d.visits k) = 2 * (W.gaps k).card := by
  have sum : W.tally (fun d => d.visits k) =
      ∑ d, if W.join d = d ∧ W.kind d.1 = k then 1 else 0 := sum_fibre _ _
  rw [sum,W.port_sum,gaps,card_eq_sum_ones,sum_filter,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [W.join_eq,Track.node,if_true,Bool.false_eq_true,if_false,
    Equiv.symm_apply_apply,o.shore]
  split <;> decide

theorem gaps_card (k) : (W.gaps k).card = W.sides k := by
  rw [sides,W.gap_visits o]
  omega

theorem sees (k) : W.Meets k ↔ 0 < W.sides k := by
  rw [← W.gaps_card o,card_pos]
  constructor
  · intro h
    obtain ⟨⟨i,b⟩,fix,s⟩ := (W.meets_port k).mp h
    refine ⟨W.node (i,b),(W.gaps_mem _ _).mpr ⟨(W.join_eq _).mp fix,?_⟩⟩
    cases b
    · exact (o.shore _).symm.trans ((congrArg W.kind (W.next.apply_symm_apply i)).trans s)
    exact s
  rintro ⟨i,m⟩
  obtain ⟨a,b⟩ := (W.gaps_mem k i).mp m
  exact (W.meets_port _).mpr ⟨(i,true),(W.join_eq _).mpr a,b⟩

end Wiring

namespace Bands
variable {I E : Type*} [Fintype I] [Fintype E] {W : Wiring I} (g : Bands W E)
local notation "R" => Cycles W.next
local notation "F" => W.cut.Class
variable {α : ℝ} (o : W.Ordered α)

include o in
/-- Cancellation of whole bands and telescoping along each row
recover the signed lengths at the gaps. -/
theorem signed_gap (p : R → Bit)
    (hp : ∀ e, p (g.row (e,false)) + p (g.row (e,true)) = g.twist e) :
    ((∑ i ∈ W.gaps false, sign (p (cycle W.next i)) : ℤ) : ℝ) +
      ((∑ i ∈ W.gaps true, sign (p (cycle W.next i)) : ℤ) : ℝ) * α = 0 := by
  let u (i : I) : ℝ := sign (p (cycle W.next i))
  have t : ∑ i, u i * (W.r i - W.l i) = 0 := by
    have len (i) : W.r (g.pos i) - W.l (g.pos i) = (sign (W.neg (g.pos i)) : ℝ) * g.length i.1 := by
      rw [← g.length_eq]
      simp only [Track.len,Track.neg]
      split
      · rename_i h
        simp [sign,abs_of_neg (sub_neg.mpr h)]
      rename_i h
      simp [sign,abs_of_nonneg (sub_nonneg.mpr (not_lt.mp h))]
    rw [← Equiv.sum_comp g.pos,Fintype.sum_prod_type]
    apply sum_eq_zero
    intro e _
    have cancel := cancel_sign _ _ _ _ (hp e).symm
    have z := congrArg (fun i : ℤ => (i : ℝ)) cancel
    try dsimp only at z
    push_cast at z
    rw [Fintype.sum_bool,len,len,← mul_assoc,← mul_assoc,← add_mul,add_comm]
    exact (congrArg (· * g.length e) z).trans (zero_mul _)
  have telesc : ∑ i, u i * W.l (W.next i) = ∑ i, u i * W.l i := by
    refine Eq.trans ?_ (Equiv.sum_comp W.next (fun i => u i * W.l i))
    apply sum_congr rfl
    intro i _
    simp only [u,(cycle_eq W.next (W.next i) i).mpr (sameCycle_apply_left.mpr .rfl)]
  simp only [mul_sub,sum_sub_distrib] at t
  rw [← telesc,← sum_sub_distrib] at t
  refine Eq.trans ?_ t
  push_cast
  rw [Wiring.gaps,Wiring.gaps,sum_filter,sum_filter,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← mul_sub]
  by_cases m : W.gap i
  · rw [o.reset i m]
    cases h : W.kind i <;> simp [h,m,u]
  rw [not_ne_iff.mp m]
  simp [m]

include o in
/-- No set of fixed rows can contain a whole nonempty shore, and
each shore must have even size. This is where the length ratio matters. -/
theorem varied (irr : Irrational α) (p : R → Bit)
    (hp : ∀ e, p (g.row (e,false)) + p (g.row (e,true)) = g.twist e) (k : Bool) :
    2 ∣ W.sides k ∧ (W.Meets k → ∃ i ∈ W.gaps k, p (cycle W.next i) ≠ 0) := by
  have z := separate irr (g.signed_gap o p hp)
  have b : ∑ i ∈ W.gaps k, sign (p (cycle W.next i)) = 0 := by
    cases k; exact z.1; exact z.2
  rw [← W.gaps_card o]
  constructor
  · rw [← ZMod.natCast_eq_zero_iff]
    have r := congrArg (fun n : ℤ => (n : Bit)) b
    have one (x : Bit) : (sign x : Bit) = 1 := by
      unfold sign
      split <;> simp [ZMod.neg_eq_self_mod_two]
    simpa only [Int.cast_sum,Int.cast_zero,one,sum_const,nsmul_eq_mul,mul_one] using r
  intro t
  by_contra! no
  rw [sum_congr rfl (g := fun _ => (1:ℤ)) (fun i m => by rw [no i m];rfl),
    sum_const,nsmul_eq_mul,mul_one] at b
  exact (Nat.ne_of_gt ((W.sees o k).mp t)) ((W.gaps_card o k).symm.trans (by exact_mod_cast b))

end Bands

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/Rooted.lean
-- import hoisted: import PolygonDissection.Research.CornerDeletion.Deletion

/-! # Finite functional graphs with a sink and their subtree sums

Only the source map is required to be injective. Nothing is assumed
about components not meeting a sink. We keep the oriented occurrences,
including the two half edges of any subdivided arrow.
-/
namespace PolygonDissection.Research.RowGraph.Rooted
open LeafVDComponent LeafComponentBalance CornerDeletion Finset
open scoped Classical BigOperators
noncomputable section

variable {V E : Type*} (s t : E → V)

/-- Each arc points from its source to its target. -/
def Arc (x y : V) := ∃ e, s e = x ∧ t e = y

abbrev To (x y : V) := Relation.ReflTransGen (Arc s t) x y
def Sink (x : V) := ∀ e, s e ≠ x

variable {s t} {r x y z : V}

theorem step (e : E) : Arc s t (s e) (t e) := ⟨e,rfl,rfl⟩

theorem To.weak (h : To s t x y) : Connected s t x y := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨e,u,v⟩ := h
    exact ih.tail ⟨e,.inl ⟨u,v⟩⟩

theorem Sink.stop (h : Sink s r) (p : To s t r y) : r = y := by
  rcases p.cases_head with e|⟨z,⟨a,u,_⟩,_⟩
  · exact e
  exact (h a u).elim

variable (inj : Function.Injective s)
include inj

theorem towards (e : E) (h : s e ≠ x) : To s t (s e) x ↔ To s t (t e) x := by
  refine ⟨fun p => ?_,fun p => p.head (step _)⟩
  rcases p.cases_head with eq|⟨z,⟨f,u,v⟩,q⟩
  · exact (h eq).elim
  obtain rfl := inj u
  rwa [v]

theorem sink_reached (hr : Sink s r) (p : Connected s t r x) : To s t x r := by
  induction p with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
    · exact (towards inj _ (hr e)).mp ih
    exact ih.head (step _)

theorem sink_unique (hr : Sink s r) (hx : Sink s x) (p : Connected s t r x) : x = r :=
  hx.stop (sink_reached inj hr p)

theorem no_return (hr : Sink s r) {e : E} (p : Connected s t r (s e)) :
    ¬ To s t (t e) (s e) := by
  intro ret
  have same (f : E) : To s t (s f) (s e) ↔ To s t (t f) (s e) := by
    by_cases h : f = e
    · subst f
      exact iff_of_true .refl ret
    exact towards inj f (inj.ne h)
  have stable {x y} (a : Connected s t x y) : To s t x (s e) ↔ To s t y (s e) := by
    induction a with
    | refl => rfl
    | tail _ g ih =>
      obtain ⟨f,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := g
      · exact ih.trans (same f)
      exact ih.trans (same f).symm
  exact hr e (hr.stop ((stable p).mpr .refl)).symm

variable [Fintype V]

/-- All vertices upstream of x, including x. -/
def below (s t : E → V) (x : V) := univ.filter (fun y => To s t y x)

omit inj in
@[simp] theorem mem_below : y ∈ below s t x ↔ To s t y x := by simp [below]

variable [Fintype E]

theorem tree (hr : Sink s r) : rank s t r = 0 := by
  have h := chi_component s t r
  have less : (univ.filter (fun e => s e ∈ component s t r)).card < (component s t r).card := by
    rw [← card_image_of_injective _ inj]
    apply Finset.card_lt_card
    refine ⟨?_,fun sub => ?_⟩
    · intro x hx
      obtain ⟨e,h,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp h).2
    obtain ⟨e,_,eq⟩ := mem_image.mp (sub ((mem_component ..).mpr .refl))
    exact hr e eq
  unfold chi at h
  omega

omit inj [Fintype V] in
theorem demand_on (s t : E → V) (f : E → ℝ) (B : Finset V) :
    ∑ x ∈ B, demand s t f x =
      ∑ e, ((if s e ∈ B then f e else 0) - (if t e ∈ B then f e else 0)) := by
  unfold demand
  rw [sum_comm]
  exact sum_congr rfl (fun e _ => by rw [sum_sub_distrib,sum_ite_eq,sum_ite_eq])

omit inj in
theorem demand_zero (s t : E → V) (f : E → ℝ) (r : V) :
    ∑ x ∈ component s t r, demand s t f x = 0 := by
  rw [demand_on]
  apply sum_eq_zero
  intro e _
  simp only [mem_component,edge_connected_iff s t r e,sub_self]

theorem subtree_sum (hr : Sink s r) {e : E} (p : Connected s t r (s e))
    (f : E → ℝ) : ∑ x ∈ below s t (s e), demand s t f x = f e := by
  rw [demand_on,sum_eq_single_of_mem e (mem_univ _)]
  · rw [if_pos (mem_below.mpr .refl),if_neg (mt mem_below.mp (no_return inj hr p)),sub_zero]
  intro g _ h
  simp only [mem_below,towards (t := t) inj g (inj.ne h),sub_self]

/-- The weights point toward the sink. Supply at a vertex is the mass
injected from outside the graph. -/
def Flow (s t : E → V) (cut : V → ℝ) (f : E → ℝ) :=
  ∀ x, ¬ Sink s x → demand s t f x = cut x

variable {cut : V → ℝ} {f : E → ℝ} (flow : Flow s t cut f)
include flow

omit inj in
theorem has_sink (x : V) (hit : 0 < ∑ y ∈ component s t x, cut y) :
    ∃ r, Connected s t x r ∧ Sink s r := by
  by_contra! h
  have eq := sum_congr (s₁ := component s t x) rfl (fun y hy =>
    flow y (h y ((mem_component ..).mp hy)))
  rw [demand_zero] at eq
  exact hit.ne eq

theorem forced (hr : Sink s r) {e : E} (p : Connected s t r (s e)) :
    f e = ∑ x ∈ below s t (s e), cut x := by
  rw [← subtree_sum inj hr p f]
  apply sum_congr rfl
  intro x hx
  exact flow x fun no => no e (no.stop (mem_below.mp hx)).symm

theorem total (hr : Sink s r) :
    ∑ x ∈ component s t r, cut x = cut r - demand s t f r := by
  have z := demand_zero s t f r
  have self := (mem_component s t r r).mpr .refl
  have eq := sum_eq_single_of_mem (f := fun x => cut x - demand s t f x) r self
    (fun x hx h => sub_eq_zero.mpr (flow x fun bad =>
      h (sink_unique inj hr bad ((mem_component ..).mp hx))).symm)
  rwa [sum_sub_distrib,z,sub_zero] at eq

omit flow inj in
theorem exists_flow (r : V) (conn : ∀ y, Connected s t r y) (hr : Sink s r) (cut : V → ℝ) :
    ∃ f, Flow s t cut f := by
  obtain ⟨f,hf⟩ := ReducedIncidence.surjective_boundary r s t conn
    (fun y => -cut y.val)
  refine ⟨f,fun x live => ?_⟩
  have ne : x ≠ r := fun e => live (e.symm ▸ hr)
  let z : {x // x ≠ r} := ⟨x,ne⟩
  have eq := congrFun hf z
  rw [ReducedIncidence.boundary_apply] at eq
  have twist : - demand s t f x = -cut x := by
    rw [← show _ = -cut x from eq]
    unfold demand
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro e _
    change _ = f e * ((if t e = x then 1 else 0) - (if s e = x then 1 else 0))
    split_ifs <;> ring
  exact neg_inj.mp twist

omit flow in
/-- Exact feasibility test for a specified orientation and specified
injections on a connected graph with a sink. The solution is unique. -/
theorem feasible (r : V) (conn : ∀ y, Connected s t r y) (hr : Sink s r) (cut : V → ℝ) :
    (∃! f : E → ℝ, Flow s t cut f ∧ ∀ e, f e ∈ Set.Ioo (0:ℝ) 1) ↔
      ∀ e, (∑ x ∈ below s t (s e), cut x) ∈ Set.Ioo (0:ℝ) 1 := by
  constructor
  · rintro ⟨f,⟨h,w⟩,_⟩ e
    rw [← forced inj h hr (conn (s e))]
    exact w e
  intro h
  obtain ⟨f,hf⟩ := exists_flow r conn hr cut
  refine ⟨f,⟨hf,fun e => ?_⟩,fun g hg => ?_⟩
  · rw [forced inj hf hr (conn (s e))]
    exact h e
  funext e
  rw [forced inj hg.1 hr (conn (s e)),forced inj hf hr (conn (s e))]

end
end PolygonDissection.Research.RowGraph.Rooted
end

section
-- Source: PolygonDissection/CommonEdgeOwners.lean
-- import hoisted: import PolygonDissection.Noncrossing

open Set
namespace PolygonDissection.CommonEdgeOwners
open LocalPolygonGeometry AffineSectorTransport Noncrossing
noncomputable section

/-- The auxiliary exterior has the same boundary and is regular closed. -/
theorem exterior_data {X : Type*} [TopologicalSpace X] (P : Set X)
    (hc : IsClosed P) (hr : closure (interior P) = P) :
    interior ((interior P)ᶜ) = Pᶜ ∧
    closure (interior ((interior P)ᶜ)) = (interior P)ᶜ ∧
    frontier ((interior P)ᶜ) = frontier P := by
  have hi : interior ((interior P)ᶜ) = Pᶜ := by rw [interior_compl,hr]
  refine ⟨hi,?_,?_⟩
  · rw [hi,closure_compl]
  · rw [frontier_compl]
    change closure (interior P) \ interior (interior P) = closure P \ interior P
    rw [hr,interior_interior,hc.closure_eq]

/-- At a common straight-boundary chart, exactly two closed regions contain the
point. Their two labels are derived using unique_interior_owner on each side. -/
theorem exactly_two_at_common_chart {I : Type*} (P : I → Set Plane)
    (hc : ∀ i, IsClosed (P i)) (hreg : ∀ i, closure (interior (P i)) = P i)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (hcover : (⋃ i, P i) = univ) {r : ℝ} (hr : 0 < r)
    (hchart : ∀ i, (0 : Plane) ∈ P i →
      LocalSectors.box r ∩ frontier (P i) = LocalSectors.box r ∩ {z : Plane | z.2=0})
    (habsent : ∀ i, (0 : Plane) ∉ P i → Disjoint (LocalSectors.box r) (P i)) :
    ∃ i j : I, i ≠ j ∧ (∀ k, (0 : Plane) ∈ P k ↔ k=i ∨ k=j) ∧
      upper r ⊆ interior (P i) ∧ lower r ⊆ interior (P j) := by
  have hU : IsOpen (LocalSectors.box r) := isOpen_Ioo.prod isOpen_Ioo
  have h0U : (0 : Plane) ∈ LocalSectors.box r := by
    constructor <;> constructor <;> dsimp <;> linarith
  have hupper : (upper r).Nonempty := by
    refine ⟨(0,r/2),?_⟩
    constructor <;> constructor <;> dsimp <;> linarith
  have hlower : (lower r).Nonempty := by
    refine ⟨(0,-r/2),?_⟩
    constructor <;> constructor <;> dsimp <;> linarith
  have huU : upper r ⊆ LocalSectors.box r := by
    rintro z ⟨hx,hy⟩; exact ⟨hx,by constructor <;> linarith [hy.1,hy.2]⟩
  have hlU : lower r ⊆ LocalSectors.box r := by
    rintro z ⟨hx,hy⟩; exact ⟨hx,by constructor <;> linarith [hy.1,hy.2]⟩
  have hsideAvoid (S : Set Plane) (hSU : S ⊆ LocalSectors.box r)
      (hy : ∀ z ∈ S, z.2 ≠ 0) (i : I) : Disjoint S (frontier (P i)) := by
    apply Set.disjoint_left.mpr
    intro z hz hf
    by_cases hi : (0 : Plane) ∈ P i
    · exact hy z hz (((Set.ext_iff.mp (hchart i hi) z).mp ⟨hSU hz,hf⟩).2)
    · exact Set.disjoint_left.mp (habsent i hi) (hSU hz)
        (by rw [(hc i).frontier_eq] at hf; exact hf.1)
  have huAvoid := hsideAvoid (upper r) huU (fun z hz => ne_of_gt hz.2.1)
  have hlAvoid := hsideAvoid (lower r) hlU (fun z hz => ne_of_lt hz.2.2)
  obtain ⟨i,hi,_⟩ := unique_interior_owner P hc hdis (upper r) hupper
    (((convex_Ioo (𝕜 := ℝ) (-r) r).prod (convex_Ioo 0 r)).isPreconnected)
    (by rw [hcover]; exact subset_univ _) huAvoid
  obtain ⟨j,hj,_⟩ := unique_interior_owner P hc hdis (lower r) hlower
    (((convex_Ioo (𝕜 := ℝ) (-r) r).prod (convex_Ioo (-r) 0)).isPreconnected)
    (by rw [hcover]; exact subset_univ _) hlAvoid
  have hclu : (0 : Plane) ∈ closure (upper r) := by
    change (0 : Plane) ∈ closure (Ioo (-r) r ×ˢ Ioo 0 r)
    rw [closure_prod_eq,closure_Ioo (show -r ≠ r by linarith),closure_Ioo (ne_of_gt hr).symm]
    constructor <;> constructor <;> dsimp <;> linarith
  have hcll : (0 : Plane) ∈ closure (lower r) := by
    change (0 : Plane) ∈ closure (Ioo (-r) r ×ˢ Ioo (-r) 0)
    rw [closure_prod_eq,closure_Ioo (show -r ≠ r by linarith),closure_Ioo (show -r ≠ 0 by linarith)]
    constructor <;> constructor <;> dsimp <;> linarith
  have hi0 : (0 : Plane) ∈ P i := closure_minimal (hi.trans interior_subset) (hc i) hclu
  have hj0 : (0 : Plane) ∈ P j := closure_minimal (hj.trans interior_subset) (hc j) hcll
  have hne : i ≠ j := by
    intro he
    subst j
    have hsub : LocalSectors.box r ⊆ P i := by
      intro z hz
      rcases lt_trichotomy z.2 0 with hy | hy | hy
      · exact interior_subset (hj ⟨hz.1,hz.2.1,hy⟩)
      · have hf := ((Set.ext_iff.mp (hchart i hi0) z).mpr ⟨hz,hy⟩).2
        rw [(hc i).frontier_eq] at hf
        exact hf.1
      · exact interior_subset (hi ⟨hz.1,hy,hz.2.2⟩)
    have hint := interior_maximal hsub hU h0U
    have hf := ((Set.ext_iff.mp (hchart i hi0) 0).mpr ⟨h0U,rfl⟩).2
    rw [(hc i).frontier_eq] at hf
    exact hf.2 hint
  refine ⟨i,j,hne,?_,hi,hj⟩
  intro k
  constructor
  · intro hk
    have hcl : (0 : Plane) ∈ closure (interior (P k)) := by rw [hreg k]; exact hk
    obtain ⟨z,hzU,hzI⟩ := mem_closure_iff.mp hcl _ hU h0U
    have hzy : z.2 ≠ 0 := by
      intro hzero
      have hf := ((Set.ext_iff.mp (hchart k hk) z).mpr ⟨hzU,hzero⟩).2
      rw [(hc k).frontier_eq] at hf
      exact hf.2 hzI
    rcases lt_or_gt_of_ne hzy with h | h
    · right
      by_contra hkj
      exact Set.disjoint_left.mp (hdis hkj) hzI (hj ⟨hzU.1,hzU.2.1,h⟩)
    · left
      by_contra hki
      exact Set.disjoint_left.mp (hdis hki) hzI (hi ⟨hzU.1,h,hzU.2.2⟩)
  · rintro (rfl | rfl)
    · exact hi0
    · exact hj0

/-- The extra label denotes the exterior of the target, not an extra part. -/
def withExterior {I : Type*} (X : Set Plane) (P : I → Set Plane) : Option I → Set Plane
  | none => (interior X)ᶜ
  | some i => P i

/-- Original simple parts and their simple target give a regular-closed cover
of the entire plane with pairwise disjoint interiors. -/
theorem withExterior_data {I : Type*} (X : Set Plane) (P : I → Set Plane)
    (hX : ProblemStatement.SimplePolygon X) (hP : ∀ i, ProblemStatement.SimplePolygon (P i))
    (hcover : (⋃ i, P i) = X)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    (∀ i, IsClosed (withExterior X P i)) ∧
    (∀ i, closure (interior (withExterior X P i)) = withExterior X P i) ∧
    (⋃ i, withExterior X P i) = univ ∧
    Pairwise (fun i j => Disjoint (interior (withExterior X P i))
      (interior (withExterior X P j))) := by
  have hext := exterior_data X hX.1.isClosed (SimplePolygonLocal.simple_polygon_regular_closed X hX)
  have hsub (i : I) : P i ⊆ X := by
    rw [← hcover]
    exact subset_iUnion P i
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    cases i with
    | none => exact isOpen_interior.isClosed_compl
    | some i => exact (hP i).1.isClosed
  · intro i
    cases i with
    | none => exact hext.2.1
    | some i => exact SimplePolygonLocal.simple_polygon_regular_closed (P i) (hP i)
  · apply Set.eq_univ_of_forall
    intro x
    by_cases hx : x ∈ X
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover ▸ hx)
      exact mem_iUnion.mpr ⟨some i,hi⟩
    · exact mem_iUnion.mpr ⟨none,fun h => hx (interior_subset h)⟩
  · intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact False.elim (hij rfl)
      | some j =>
        change Disjoint (interior ((interior X)ᶜ)) (interior (P j))
        rw [hext.1]
        exact Set.disjoint_left.mpr (fun x hx hpi => hx (interior_subset (interior_mono (hsub j) hpi)))
    | some i =>
      cases j with
      | none =>
        change Disjoint (interior (P i)) (interior ((interior X)ᶜ))
        rw [hext.1]
        exact Set.disjoint_left.mpr (fun x hpi hx => hx (interior_subset (interior_mono (hsub i) hpi)))
      | some j => exact hdis (fun h => hij (congrArg some h))

end
end PolygonDissection.CommonEdgeOwners

#print axioms PolygonDissection.CommonEdgeOwners.exterior_data
#print axioms PolygonDissection.CommonEdgeOwners.exactly_two_at_common_chart

#print axioms PolygonDissection.CommonEdgeOwners.withExterior_data
end

section
-- Source: PolygonDissection/Research/CornerDeletion/Corners.lean
-- import hoisted: import PolygonDissection.Research.CornerDeletion.CutAngle

/-! # Corner deletion for nonconstant exterior angles

The hypotheses below are local data on the incidence graph, in units of π.
They allow reflex *piece* angles, interior flat junctions and arbitrary
multiplicities. The opposite target has nonnegative exterior turns. The
deleted target only needs strictly positive interior angles. -/

namespace PolygonDissection.Research.CornerDeletion
open LeafVDComponent LeafComponentBalance LeafTreeSupport
open scoped BigOperators Classical
noncomputable section

variable {V E : Type*} [Fintype E]
variable (u v : E → V) (P Q : Finset V) (w : E → ℝ) (turn : V → ℝ)

/-- Signed angle data for deleting the corners `P` and retaining `Q`.
Only the noncorner sums modulo one are used. -/
structure CornerBalance : Prop where
  disjoint : Disjoint P Q
  away : ∀ e, v e ∉ P
  positive : ∀ e, u e ∈ P → 0 < w e
  interior : ∀ x ∈ P, turn x < 1
  convex : ∀ x ∈ Q, 0 ≤ turn x
  first : ∀ x ∈ P, demand u v w x = 1 - turn x
  second : ∀ x ∈ Q, demand u v w x = turn x - 1
  ordinary : ∀ x ∉ P, x ∉ Q → ∃ z : ℤ, demand u v w x = (z : ℝ)

/-- Unsplit corners in the graph, counted by position. -/
def unsplit : Finset V := P.filter (fun x => degree u v x = 1)

variable {u v P Q w turn}

theorem CornerBalance.degree_pos [Fintype V] (h : CornerBalance u v P Q w turn) (x : V) (hx : x ∈ P) :
    0 < degree u v x := by
  by_contra! small
  have empty : demand u v w x = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    have no : ¬ incident u v x e := fun inc => not_le_of_gt (LeafTreeSupport.degree_pos u v inc) small
    simp [show u e ≠ x from fun eq => no (.inl eq),show v e ≠ x from fun eq => no (.inr eq)]
  linarith [h.first x hx,h.interior x hx]

/-- Unsplit count versus the degree excess, with the exact equality
condition. A corner of degree at least three yields strict improvement. -/
theorem unsplit_bound (hd : ∀ x ∈ P, 0 < degree u v x) :
    (P.card : ℤ) - excess u v P ≤ (unsplit u v P).card ∧
    ((P.card : ℤ) - excess u v P = (unsplit u v P).card ↔ ∀ x ∈ P, degree u v x ≤ 2) := by
  have lower (x) (hx : x ∈ P) :
      (1 : ℤ) - ((degree u v x : ℤ) - 1) ≤ if degree u v x = 1 then 1 else 0 := by
    have := hd x hx
    split <;> omega
  have count : (∑ x ∈ P, if degree u v x = 1 then (1 : ℤ) else 0) = (unsplit u v P).card :=
    Finset.sum_boole _ _
  have diff : (∑ x ∈ P, ((1 : ℤ) - ((degree u v x : ℤ) - 1))) = (P.card : ℤ) - excess u v P := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]; rfl
  rw [← count,← diff]
  refine ⟨Finset.sum_le_sum lower,(Finset.sum_eq_sum_iff_of_le lower).trans ?_⟩
  apply forall_congr'; intro x
  apply forall_congr'; intro hx
  have := hd x hx
  split <;> omega

variable [Fintype V] [DecidableEq V]

/-- Extend turns on the second target's corners by zero. -/
def oppositeTurn (Q : Finset V) (turn : V → ℝ) (x : V) : ℝ := if x ∈ Q then turn x else 0

omit [Fintype V] in
theorem CornerBalance.local_integral (h : CornerBalance u v P Q w turn) (x : V) (hx : x ∉ P) :
    ∃ z : ℤ, oppositeTurn Q turn x - demand u v w x = (z : ℝ) := by
  by_cases q : x ∈ Q
  · refine ⟨1,?_⟩
    rw [oppositeTurn,if_pos q,h.second x q,Int.cast_one]; ring
  · obtain ⟨z,hz⟩ := h.ordinary x hx q
    exact ⟨-z,by simp [oppositeTurn,q,hz]⟩

omit [Fintype V] in
theorem CornerBalance.turn_nonneg (h : CornerBalance u v P Q w turn) (x : V) :
    0 ≤ oppositeTurn Q turn x := by
  unfold oppositeTurn
  split
  · exact h.convex x (by assumption)
  · exact le_rfl

omit [Fintype V] in
theorem sum_oppositeTurn (C Q : Finset V) (turn : V → ℝ) :
    ∑ x ∈ C, oppositeTurn Q turn x = ∑ x ∈ C ∩ Q, turn x := by
  unfold oppositeTurn
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter]

theorem CornerBalance.total (h : CornerBalance u v P Q w turn) :
    (∑ x ∈ P, demand u v w x) + ∑ x ∈ Pᶜ, oppositeTurn Q turn x =
      (P.card : ℝ) - (∑ x ∈ P, turn x) + ∑ x ∈ Q, turn x := by
  have sub : Q ⊆ Pᶜ := fun _ hx => Finset.mem_compl.mpr (Finset.disjoint_right.mp h.disjoint hx)
  rw [Finset.sum_congr rfl h.first,sum_oppositeTurn,Finset.inter_eq_right.mpr sub,
    Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]

/-- Convex corner deletion. The excess bound is sharp exactly when
every residual component is a tree of unit corrected cut angle. -/
theorem CornerBalance.excess_bound (h : CornerBalance u v P Q w turn)
    (hits : MeetsEveryComponent u v P) :
    (excess u v P : ℝ) ≤ (P.card : ℝ) - (∑ x ∈ P, turn x) + (∑ x ∈ Q, turn x) - euler V E ∧
    ((excess u v P : ℝ) = (P.card : ℝ) - (∑ x ∈ P, turn x) + (∑ x ∈ Q, turn x) - euler V E ↔
      ForestAfter u v P ∧ ∀ C ∈ remaining u v P, cutWeight u v P w C + ∑ x ∈ C ∩ Q, turn x = 1) := by
  have main := deletion_bound u v P w (oppositeTurn Q turn) h.away hits h.positive
    (fun x _ => h.turn_nonneg x) h.local_integral
  rw [h.total] at main
  simp only [charge,sum_oppositeTurn] at main
  rw [le_sub_iff_add_le,eq_sub_iff_add_eq,add_comm (excess u v P : ℝ)]
  exact main

theorem CornerBalance.unsplit_bound (h : CornerBalance u v P Q w turn)
    (hits : MeetsEveryComponent u v P) :
    (euler V E : ℝ) + (∑ x ∈ P, turn x) - (∑ x ∈ Q, turn x) ≤ (unsplit u v P).card := by
  have bound : (P.card : ℝ) - excess u v P ≤ (unsplit u v P).card := by
    exact_mod_cast (CornerDeletion.unsplit_bound h.degree_pos).1
  linarith [(h.excess_bound hits).1]

theorem CornerBalance.turn_lt_one_of_eq (h : CornerBalance u v P Q w turn)
    (hits : MeetsEveryComponent u v P)
    (eq : (excess u v P : ℝ) = (P.card : ℝ) - (∑ x ∈ P, turn x) + (∑ x ∈ Q, turn x) - euler V E)
    {C : Finset V} (hC : C ∈ remaining u v P) : ∑ x ∈ C ∩ Q, turn x < 1 := by
  have one := ((h.excess_bound hits).2.mp eq).2 C hC
  linarith [cutWeight_pos u v P w h.away hits h.positive hC]

end
end PolygonDissection.Research.CornerDeletion
end

section
-- Source: PolygonDissection/Research/RowGraph/RowEuler.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.PinBalance

/-! # The row Euler count with arbitrary prescribed outer rows -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section


namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)
local notation "R" => Cycles W.next
local notation "F" => W.cut.Class
variable {α : ℝ} (o : W.Ordered α)

/-- At a link the weight is zero at a mark, two at a rim gap and
one at a fold. Every row has total two. -/
def endWeight (i : I) : ℕ := if W.gap i then 2 else if W.mark i then 0 else 1

include o

theorem two_weight (r : R) : fibre (cycle W.next) W.endWeight r = 2 := by
  obtain ⟨j,rfl⟩ := Quotient.mk_surjective r
  letI : DecidableEq (Cycles W.next) := fun _ _ => Classical.propDecidable _
  simp only [fibre,sum_filter]
  change (∑ i, if cycle W.next i = cycle W.next j then W.endWeight i else 0) = 2
  by_cases m : ∃ d, W.next.SameCycle j d ∧ W.gap d
  · obtain ⟨d,s,h⟩ := m
    rw [sum_eq_single d]
    · simp [cycle_eq,s.symm,endWeight,h]
    · intro i _ ne
      split
      · next e =>
        have z := s.symm.trans ((cycle_eq _ _ _).mp e).symm
        have no : ¬W.gap i := fun w => ne ((o.rim d h i z).2 w)
        have mark : W.mark i := ⟨(o.rim d h i z).1.trans
          (o.rim d h _ (sameCycle_apply_right.mpr z)).1.symm,no⟩
        simp [endWeight,no,mark]
      rfl
    simp
  push_neg at m
  obtain ⟨a,b,sa,sb,ne,turn,_⟩ := o.folds j m
  have t (i : I) : (if cycle W.next i = cycle W.next j then W.endWeight i else 0) =
      if i = a ∨ i = b then 1 else 0 := by
    simp only [cycle_eq]
    by_cases e : W.next.SameCycle i j
    · simp only [if_pos e,endWeight,if_neg (m _ e.symm),← turn _ e.symm]
      simp only [Track.mark,m i e.symm,not_false_eq_true,and_true]
      by_cases t : W.neg i = W.neg (W.next i) <;> simp [t]
    exact (if_neg e).trans (if_neg (by rintro (rfl|rfl); exact e sa.symm; exact e sb.symm)).symm
  simp only [t,sum_boole,Nat.cast_id]
  exact card_eq_two.mpr ⟨a,b,ne,by ext; simp⟩

variable [Fintype (Cycles W.next)]

theorem row_euler :
    W.tally WalkData.marks + 2 * Fintype.card R =
      W.sides false + W.sides true + Fintype.card I := by
  have total := sum_fibre (cycle W.next) W.endWeight
  rw [sum_congr rfl (fun i _ => W.two_weight o i),sum_const,card_univ,
    smul_eq_mul,mul_comm] at total
  rw [total,tally,W.total_marks,← W.gaps_card o,← W.gaps_card o,gaps,gaps,← card_univ,
    card_eq_sum_ones,card_eq_sum_ones,card_eq_sum_ones, sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases m : W.gap i
  · cases h : W.kind i <;> simp [endWeight,m,h,Track.mark]
  simp only [endWeight,m,false_and,if_false]
  split <;> decide

omit [Fintype (Cycles W.next)] in
/-- Choose any nonempty set U of rim gaps. In the path set B one
can use closed circuits, paths between pinned rows, and self-returns
at any other gap. Equality with coherent parities forces a balance
on both shores, with a nonpinned gap on every nonempty shore. -/
theorem pinned_bound (conn : W.Connected)
    (U : Finset I) (B : Finset F)
    (gap : ∀ i ∈ U, W.gap i) (u : U.Nonempty) (b : ∃ c, c ∉ B)
    (compat : ∀ i, W.gap i → i ∉ U →
      (W.cut.cls (i,true) ∈ B ∨ W.cut.cls (W.next i,false) ∈ B) →
        W.cut.cls (i,true) = W.cut.cls (W.next i,false)) :
    2 * B.card + W.sides false + W.sides true ≤ W.tally WalkData.marks + 2 * U.card ∧
    (2 * B.card + W.sides false + W.sides true = W.tally WalkData.marks + 2 * U.card →
      (∀ c ∈ B, (W.record c).marks % 2 = if (W.record c).Closed then 0 else 1) →
      Irrational α → ∀ k, 2 ∣ W.sides k ∧ (W.Meets k → ¬ W.gaps k ⊆ U)) := by
  obtain ⟨E,fin,⟨g⟩⟩ := W.number
  letI := Fintype.ofFinite E
  letI := Fintype.ofFinite (Cycles W.next)
  let A := univ \ U.image (cycle W.next)
  have lift (i) (hi : i ∈ U) : cycle W.next i ∉ A :=
    fun m => (mem_sdiff.mp m).2 (mem_image_of_mem _ hi)
  have cnt : A.card + U.card = Fintype.card R := by
    have inj : Set.InjOn (cycle W.next) U := fun i mi j mj e =>
      ((o.rim i (gap i mi) j ((cycle_eq _ _ _).mp e)).2 (gap j mj)).symm
    exact (congrArg (A.card + ·) (card_image_of_injOn inj).symm).trans
      ((card_sdiff_add_card_eq_card (subset_univ _)).trans card_univ)
  obtain ⟨i,m⟩ := u
  obtain ⟨le,test⟩ := g.test o conn A B ⟨_,lift i m⟩ b
    (fun j t h => compat j t (fun e => lift j e h))
  have eq := W.row_euler o
  have n := Fintype.card_congr g.pos
  rw [Fintype.card_prod,Fintype.card_bool] at n
  refine ⟨by omega,?_⟩
  intro sat good irr k
  obtain ⟨p,off,solve⟩ := test (by omega) good
  obtain ⟨even,changes⟩ := g.varied o irr p solve k
  refine ⟨even,fun meets sub => ?_⟩
  obtain ⟨j,hj,ne⟩ := changes meets
  exact ne (off _ (lift _ (sub hj)))

omit [Fintype (Cycles W.next)] in
theorem marks_mod : W.tally WalkData.marks % 2 = (W.sides false + W.sides true) % 2 := by
  letI := Fintype.ofFinite (Cycles W.next)
  have eq := W.row_euler o
  obtain ⟨E,fin,⟨g⟩⟩ := W.number
  letI := Fintype.ofFinite E
  have n := Fintype.card_congr g.pos
  rw [Fintype.card_prod,Fintype.card_bool] at n
  omega

end Wiring

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/CommonStraightChart.lean
-- import hoisted: import PolygonDissection.CommonEdgeOwners

open Set
namespace PolygonDissection.CommonStraightChart
open LocalPolygonGeometry AffineSectorTransport LineBoundaryTransport SimplePolygonLocal Noncrossing
noncomputable section

/-- A specified original boundary list yields a straight neighborhood at every
point away from its vertices. Endpoints and the interior parameter are retained. -/
theorem raw_straight_at_point (P : Set Plane) {n : ℕ} (hn : 3 ≤ n)
    (v : Fin n → Plane) (hv : Function.Injective v)
    (hb : frontier P = ⋃ i, ProblemStatement.edge v i)
    (hs : ∀ i j, i ≠ j → ∀ x ∈ ProblemStatement.edge v i ∩ ProblemStatement.edge v j,
      (x=v i ∨ x=v (ProblemStatement.next i)) ∧ (x=v j ∨ x=v (ProblemStatement.next j)))
    (p : Plane) (hp : p ∈ frontier P) (hnov : ∀ i, p ≠ v i) :
    ∃ a b : Plane, a ≠ b ∧ edgeSet a b ⊆ frontier P ∧
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ GeometricSubdivision.edgePoint a b t = p ∧
      ∃ N : Set Plane, IsOpen N ∧ p ∈ N ∧ N ∩ frontier P = N ∩ edgeSet a b := by
  classical
  let next := finRotate n
  have hraw : frontier P = ⋃ i, edgeSet (v i) (v (next i)) := by
    simpa only [next,edgeSet_eq_segment,rotate_eq_next,ProblemStatement.edge] using hb
  have hsimple : ∀ i j, i ≠ j →
      edgeSet (v i) (v (next i)) ∩ edgeSet (v j) (v (next j)) ⊆
        ({v i,v (next i)} : Set Plane) ∩ {v j,v (next j)} := by
    intro i j hij x hx
    have he := hs i j hij x (by simpa only
      [next,edgeSet_eq_segment,rotate_eq_next,ProblemStatement.edge] using hx)
    simpa only [mem_inter_iff,mem_insert_iff,mem_singleton_iff,next,rotate_eq_next] using he
  obtain ⟨k,r,hr,hloc⟩ := local_boundary_off_vertices v next hsimple p
    (by rw [← hraw]; exact hp) hnov
  obtain ⟨t,ht,he⟩ := (hloc p (Metric.mem_ball_self hr)).mp (by rw [← hraw]; exact hp)
  have ht0 : 0 < t := by
    by_contra h
    have hz : t=0 := le_antisymm (le_of_not_gt h) ht.1
    apply hnov k
    rw [← he,hz]; simp [GeometricSubdivision.edgePoint]
  have ht1 : t < 1 := by
    by_contra h
    have hz : t=1 := le_antisymm ht.2 (le_of_not_gt h)
    apply hnov (next k)
    rw [← he,hz]; simp [GeometricSubdivision.edgePoint]
  refine ⟨v k,v (next k),?_,?_,t,ht0,ht1,he,Metric.ball p r,
    Metric.isOpen_ball,Metric.mem_ball_self hr,?_⟩
  · intro heq
    exact next_ne_self hn k (by simpa only [next,rotate_eq_next] using (hv heq).symm)
  · rw [hraw]
    exact subset_iUnion (fun i => edgeSet (v i) (v (next i))) k
  · ext x
    exact and_congr_right (fun hx => by rw [hraw]; exact hloc x hx)

/-- Pointwise straight neighborhoods and closedness supply a uniform chart
for a finite family, including the neighborhoods excluding absent regions. -/
theorem uniform_straight_chart {I : Type*} [Fintype I]
    (P : I → Set Plane) (hc : ∀ i, IsClosed (P i))
    (hloc : ∀ i, (0 : Plane) ∈ P i → ∃ N : Set Plane,
      IsOpen N ∧ (0 : Plane) ∈ N ∧ N ∩ frontier (P i) = N ∩ {z : Plane | z.2=0}) :
    ∃ r : ℝ, 0 < r ∧
      (∀ i, (0 : Plane) ∈ P i → LocalSectors.box r ∩ frontier (P i) =
        LocalSectors.box r ∩ {z : Plane | z.2=0}) ∧
      (∀ i, (0 : Plane) ∉ P i → Disjoint (LocalSectors.box r) (P i)) := by
  classical
  have hex : ∀ i, ∃ N : Set Plane, IsOpen N ∧ (0 : Plane) ∈ N ∧
      ((0 : Plane) ∈ P i → N ∩ frontier (P i) = N ∩ {z : Plane | z.2=0}) ∧
      ((0 : Plane) ∉ P i → Disjoint N (P i)) := by
    intro i
    by_cases hi : (0 : Plane) ∈ P i
    · obtain ⟨N,hN,h0,he⟩ := hloc i hi
      exact ⟨N,hN,h0,fun _ => he,fun h => False.elim (h hi)⟩
    · refine ⟨(P i)ᶜ,(hc i).isOpen_compl,hi,fun h => False.elim (hi h),?_⟩
      exact fun _ => disjoint_compl_left
  choose N hN h0 hline habsent using hex
  have hopen : IsOpen (⋂ i, N i) := isOpen_iInter_of_finite hN
  have hz : (0 : Plane) ∈ ⋂ i, N i := mem_iInter.mpr h0
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hopen 0 hz
  have hsub (i : I) : LocalSectors.box r ⊆ N i := by
    rw [box_eq_ball]
    exact hball.trans (iInter_subset N i)
  refine ⟨r,hr,?_,?_⟩
  · intro i hi
    ext z
    apply and_congr_right
    intro hz
    have he := Set.ext_iff.mp (hline i hi) z
    simpa only [mem_inter_iff,hsub i hz,true_and] using he
  · intro i hi
    exact (habsent i hi).mono_left (hsub i)

theorem scalar_endpoints_straddle (c d t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (he : (1-t)*c+t*d=0) (hne : c ≠ d) : min c d < 0 ∧ 0 < max c d := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_left h.le,max_eq_right h.le]
    constructor
    · nlinarith [mul_pos ht0 (sub_pos.mpr h)]
    · nlinarith [mul_pos (sub_pos.mpr ht1) (sub_pos.mpr h)]
  · rw [min_eq_right h.le,max_eq_left h.le]
    constructor
    · nlinarith [mul_pos (sub_pos.mpr ht1) (sub_pos.mpr h)]
    · nlinarith [mul_pos ht0 (sub_pos.mpr h)]

/-- A horizontal segment through the origin supplies a straight neighborhood
without choosing new local coordinates. -/
theorem horizontal_neighborhood (P : Set Plane) (c d : Plane) (hcd : c ≠ d)
    (hc : c.2=0) (hd : d.2=0) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (he : GeometricSubdivision.edgePoint c d t = 0)
    (N : Set Plane) (hN : IsOpen N) (h0N : (0 : Plane) ∈ N)
    (hboundary : N ∩ frontier P = N ∩ edgeSet c d) :
    ∃ U : Set Plane, IsOpen U ∧ (0 : Plane) ∈ U ∧
      U ∩ frontier P = U ∩ {z : Plane | z.2=0} := by
  have hcx : c.1 ≠ d.1 := fun h => hcd (Prod.ext h (hc.trans hd.symm))
  have hx0 : (1-t)*c.1+t*d.1=0 := by
    have hx := congrArg Prod.fst he
    dsimp [GeometricSubdivision.edgePoint] at hx
    nlinarith
  have hs := scalar_endpoints_straddle c.1 d.1 t ht0 ht1 hx0 hcx
  let L := min c.1 d.1
  let R := max c.1 d.1
  have hseg : edgeSet c d = Icc L R ×ˢ ({0} : Set ℝ) := by
    have ec : c=(c.1,0) := Prod.ext rfl hc
    have ed : d=(d.1,0) := Prod.ext rfl hd
    rw [ec,ed]
    rcases lt_or_gt_of_ne hcx with h | h
    · simpa [L,R,min_eq_left h.le,max_eq_right h.le] using horizontal_segment c.1 d.1 h
    · rw [edge_symmetric]
      simpa [L,R,min_eq_right h.le,max_eq_left h.le] using horizontal_segment d.1 c.1 h
  let r := min (-L) R
  have hr : 0 < r := lt_min (neg_pos.mpr hs.1) hs.2
  refine ⟨N ∩ LocalSectors.box r,hN.inter (isOpen_Ioo.prod isOpen_Ioo),?_,?_⟩
  · refine ⟨h0N,?_⟩
    constructor <;> constructor <;> dsimp <;> linarith
  · have hbox := interval_in_box (L := L) (R := R) (r := r)
      (min_le_left (-L) R) (min_le_right (-L) R)
    rw [hseg] at hboundary
    ext z
    apply and_congr_right
    intro hz
    have he1 := Set.ext_iff.mp hboundary z
    have he2 := Set.ext_iff.mp hbox z
    simp only [mem_inter_iff,hz.1,hz.2,true_and] at he1 he2
    exact he1.trans he2

/-- One affine chart works simultaneously for all raw boundaries at a point
away from all their vertices. Its existence is derived using noncrossing. -/
theorem raw_boundaries_common_chart {I : Type*} [Fintype I]
    (P : I → Set Plane) (hc : ∀ i, IsClosed (P i))
    (hreg : ∀ i, closure (interior (P i)) = P i)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (n : I → ℕ) (hn : ∀ i, 3 ≤ n i) (v : ∀ i, Fin (n i) → Plane)
    (hv : ∀ i, Function.Injective (v i))
    (hb : ∀ i, frontier (P i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hs : ∀ i, ∀ k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
      (x=v i k ∨ x=v i (ProblemStatement.next k)) ∧ (x=v i l ∨ x=v i (ProblemStatement.next l)))
    (p : Plane) (hnov : ∀ i k, p ≠ v i k)
    (anchor : I) (hanchor : ProblemStatement.SimplePolygon (P anchor))
    (hpanchor : p ∈ frontier (P anchor)) :
    ∃ F : Plane ≃ₜ Plane, F (0,0)=p ∧ ∃ r : ℝ, 0 < r ∧
      (∀ i, p ∈ P i → LocalSectors.box r ∩ frontier (F ⁻¹' P i) =
        LocalSectors.box r ∩ {z : Plane | z.2=0}) ∧
      (∀ i, p ∉ P i → Disjoint (LocalSectors.box r) (F ⁻¹' P i)) := by
  classical
  obtain ⟨a,b,hab,_,t,ht0,ht1,heP,N,hN,hpN,hNline⟩ :=
    raw_straight_at_point (P anchor) (hn anchor) (v anchor) (hv anchor)
      (hb anchor) (hs anchor) p hpanchor (hnov anchor)
  let u : Plane := (b.1-a.1,b.2-a.2)
  let Ju : Plane := (-u.2,u.1)
  have hu : u ≠ 0 := by
    intro h
    apply hab
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    apply Prod.ext <;> dsimp [u] at hx hy <;> linarith
  have hd : det u Ju ≠ 0 := ne_of_gt (perpendicular_det_pos u hu)
  let F := chart p u Ju hd
  have hF0 : F (0,0)=p := by ext <;> simp [F,chart,affine]
  have hpointwise : ∀ i, (0 : Plane) ∈ F ⁻¹' P i → ∃ U : Set Plane,
      IsOpen U ∧ (0 : Plane) ∈ U ∧
        U ∩ frontier (F ⁻¹' P i) = U ∩ {z : Plane | z.2=0} := by
    intro i hi
    have hpi : p ∈ P i := by
      change F (0,0) ∈ P i at hi
      rwa [hF0] at hi
    have hfrontdis : Disjoint (frontier (P i)) (interior (P anchor)) := by
      by_cases he : i=anchor
      · subst i
        exact Set.disjoint_left.mpr (fun x hf hx => by
          rw [(hc anchor).frontier_eq] at hf; exact hf.2 hx)
      · have hdi := (hdis he).closure_left isOpen_interior
        rw [hreg i] at hdi
        exact hdi.mono_left (by rw [(hc i).frontier_eq]; exact fun x hx => hx.1)
    have hpf : p ∈ frontier (P i) := by
      rw [(hc i).frontier_eq]
      refine ⟨hpi,?_⟩
      intro hint
      by_cases he : i=anchor
      · subst i
        rw [(hc anchor).frontier_eq] at hpanchor
        exact hpanchor.2 hint
      · have hdi := (hdis (Ne.symm he)).closure_left isOpen_interior
        rw [hreg anchor] at hdi
        have hpA : p ∈ P anchor := by rw [(hc anchor).frontier_eq] at hpanchor; exact hpanchor.1
        exact Set.disjoint_left.mp hdi hpA hint
    obtain ⟨c,d,hcd,hseg,s,hs0,hs1,heQ,M,hM,hpM,hMline⟩ :=
      raw_straight_at_point (P i) (hn i) (v i) (hv i) (hb i) (hs i) p hpf (hnov i)
    have hdet := no_transverse_crossing (P anchor) (frontier (P i)) hanchor hfrontdis
      a b c d p hab t s ht0 ht1 hs0 hs1 heP heQ hseg N hN hpN hpanchor hNline
    have hym : (F.symm c).2 = (F.symm d).2 := by
      change (u.1*(c.2-p.2)-u.2*(c.1-p.1))/det u Ju =
        (u.1*(d.2-p.2)-u.2*(d.1-p.1))/det u Ju
      congr 1
      dsimp [det,u] at hdet ⊢
      nlinarith
    have he0 : GeometricSubdivision.edgePoint (F.symm c) (F.symm d) s = 0 := by
      apply F.injective
      change affine p u Ju (GeometricSubdivision.edgePoint (F.symm c) (F.symm d) s) = _
      rw [affine_edgePoint]
      change GeometricSubdivision.edgePoint (F (F.symm c)) (F (F.symm d)) s = F (0,0)
      rw [F.apply_symm_apply,F.apply_symm_apply,heQ,hF0]
    have hc0 : (F.symm c).2 = 0 := by
      have he := congrArg Prod.snd he0
      dsimp [GeometricSubdivision.edgePoint] at he
      rw [← hym] at he
      nlinarith
    have hd0 : (F.symm d).2 = 0 := hym.symm.trans hc0
    have himage : F '' edgeSet (F.symm c) (F.symm d) = edgeSet c d := by
      change affine p u Ju '' edgeSet (F.symm c) (F.symm d) = _
      rw [affine_image_edge]
      change edgeSet (F (F.symm c)) (F (F.symm d)) = _
      rw [F.apply_symm_apply,F.apply_symm_apply]
    have hline : (F ⁻¹' M) ∩ frontier (F ⁻¹' P i) =
        (F ⁻¹' M) ∩ edgeSet (F.symm c) (F.symm d) := by
      rw [← F.preimage_frontier]
      ext z
      apply and_congr_right
      intro hz
      have he := Set.ext_iff.mp hMline (F z)
      rw [← himage] at he
      have hm : F z ∈ M := hz
      simpa only [mem_inter_iff,hm,true_and,mem_preimage,F.injective.mem_set_image] using he
    exact horizontal_neighborhood (F ⁻¹' P i) (F.symm c) (F.symm d)
      (fun he => hcd (F.symm.injective he)) hc0 hd0 s hs0 hs1 he0
      (F ⁻¹' M) (F.isOpen_preimage.mpr hM) (by change F (0,0) ∈ M; rwa [hF0]) hline
  obtain ⟨r,hr,hline,habs⟩ := uniform_straight_chart (fun i => F ⁻¹' P i)
    (fun i => (hc i).preimage F.continuous) hpointwise
  refine ⟨F,hF0,r,hr,?_,?_⟩
  · intro i hi
    apply hline i
    change F (0,0) ∈ P i
    rwa [hF0]
  · intro i hi
    apply habs i
    change F (0,0) ∉ P i
    rwa [hF0]

/-- Exactly two owners follow from the raw boundary data at any nonvertex
boundary point. No common-chart certificate is an input. -/
theorem raw_boundaries_exactly_two {I : Type*} [Fintype I]
    (P : I → Set Plane) (hc : ∀ i, IsClosed (P i))
    (hreg : ∀ i, closure (interior (P i)) = P i)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (hcover : (⋃ i, P i) = univ)
    (n : I → ℕ) (hn : ∀ i, 3 ≤ n i) (v : ∀ i, Fin (n i) → Plane)
    (hv : ∀ i, Function.Injective (v i))
    (hb : ∀ i, frontier (P i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hs : ∀ i, ∀ k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
      (x=v i k ∨ x=v i (ProblemStatement.next k)) ∧ (x=v i l ∨ x=v i (ProblemStatement.next l)))
    (p : Plane) (hnov : ∀ i k, p ≠ v i k)
    (anchor : I) (hanchor : ProblemStatement.SimplePolygon (P anchor))
    (hpanchor : p ∈ frontier (P anchor)) :
    ∃ i j : I, i ≠ j ∧ ∀ k, p ∈ P k ↔ k=i ∨ k=j := by
  obtain ⟨F,hF0,r,hr,hline,habs⟩ := raw_boundaries_common_chart P hc hreg hdis
    n hn v hv hb hs p hnov anchor hanchor hpanchor
  have hc' (i : I) : IsClosed (F ⁻¹' P i) := (hc i).preimage F.continuous
  have hreg' (i : I) : closure (interior (F ⁻¹' P i)) = F ⁻¹' P i := by
    rw [← F.preimage_interior,← F.preimage_closure,hreg i]
  have hdis' : Pairwise (fun i j => Disjoint (interior (F ⁻¹' P i)) (interior (F ⁻¹' P j))) := by
    intro i j hij
    rw [← F.preimage_interior,← F.preimage_interior]
    exact Set.disjoint_left.mpr (fun z hzi hzj => Set.disjoint_left.mp (hdis hij) hzi hzj)
  have hcover' : (⋃ i, F ⁻¹' P i) = univ := by
    ext z
    simp only [mem_iUnion,mem_preimage,mem_univ,iff_true]
    have hmem : F z ∈ ⋃ i, P i := by rw [hcover]; trivial
    exact mem_iUnion.mp hmem
  have hl' : ∀ i, (0 : Plane) ∈ F ⁻¹' P i → LocalSectors.box r ∩ frontier (F ⁻¹' P i) =
      LocalSectors.box r ∩ {z : Plane | z.2=0} := by
    intro i hi
    apply hline i
    change F (0,0) ∈ P i at hi
    rwa [hF0] at hi
  have ha' : ∀ i, (0 : Plane) ∉ F ⁻¹' P i → Disjoint (LocalSectors.box r) (F ⁻¹' P i) := by
    intro i hi
    apply habs i
    intro hpi
    apply hi
    change F (0,0) ∈ P i
    rwa [hF0]
  obtain ⟨i,j,hij,hlabels,_,_⟩ := CommonEdgeOwners.exactly_two_at_common_chart
    (fun i => F ⁻¹' P i) hc' hreg' hdis' hcover' hr hl' ha'
  refine ⟨i,j,hij,?_⟩
  intro k
  have he := hlabels k
  change (F (0,0) ∈ P k ↔ _) at he
  simpa only [hF0] using he

end
end PolygonDissection.CommonStraightChart

#print axioms PolygonDissection.CommonStraightChart.raw_straight_at_point

#print axioms PolygonDissection.CommonStraightChart.uniform_straight_chart

#print axioms PolygonDissection.CommonStraightChart.scalar_endpoints_straddle

#print axioms PolygonDissection.CommonStraightChart.horizontal_neighborhood

#print axioms PolygonDissection.CommonStraightChart.raw_boundaries_common_chart

#print axioms PolygonDissection.CommonStraightChart.raw_boundaries_exactly_two
end

section
-- Source: PolygonDissection/Research/CornerDeletion/Bipartite.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.CornerDeletion.Corners

/-! # From positive angles in a bipartite multigraph to signed corner balances

`side x = false` designates the first shore. All incidences of an edge
have the same weight. The numbers 1 and 2 denote a straight and a full
angle respectively. No part of the model fixes the number of pieces. -/

namespace PolygonDissection.Research.CornerDeletion
open LeafComponentBalance LeafTreeSupport LeafVDComponent
open scoped Classical BigOperators
noncomputable section

variable {V E : Type*} [Fintype E]
variable (u v : E → V) (w : E → ℝ)

/-- Uncentered sum of the angles of true piece corners at a position. -/
def angleSum (x : V) : ℝ := ∑ e, if incident u v x e then w e else 0

variable (side : V → Bool) (P Q : Finset V) (turn : V → ℝ)

/-- The local geometric input. The definition neither constructs a
dissection nor assumes it can be recovered from the graph. -/
structure BipartiteAngles : Prop where
  srcSide : ∀ e, side (u e) = false
  dstSide : ∀ e, side (v e) = true
  left : ∀ x ∈ P, side x = false
  right : ∀ x ∈ Q, side x = true
  positive : ∀ e, 0 < w e
  convex : ∀ x, x ∈ P ∨ x ∈ Q → 0 ≤ turn x ∧ turn x < 1
  corner : ∀ x, x ∈ P ∨ x ∈ Q → angleSum u v w x = 1 - turn x
  other : ∀ x ∉ P, x ∉ Q → angleSum u v w x = 1 ∨ angleSum u v w x = 2

variable {u v w side P Q turn}

namespace BipartiteAngles

variable (h : BipartiteAngles u v w side P Q turn)
include h

theorem demand_eq (x : V) :
    demand u v w x = if side x then -angleSum u v w x else angleSum u v w x := by
  unfold demand angleSum
  cases hx : side x
  · simp only [Bool.false_eq_true,if_false]
    apply Finset.sum_congr rfl
    intro e _
    have ne : v e ≠ x := fun eq => Bool.noConfusion ((h.dstSide e).symm.trans ((congrArg side eq).trans hx))
    simp [incident,ne]
  · rw [if_pos rfl,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro e _
    have ne : u e ≠ x := fun eq => Bool.noConfusion ((h.srcSide e).symm.trans ((congrArg side eq).trans hx))
    simp [incident,ne]

theorem balance : CornerBalance u v P Q w turn where
  disjoint := Finset.disjoint_left.mpr fun x hp hq => Bool.noConfusion ((h.left x hp).symm.trans (h.right x hq))
  away := fun e he => Bool.noConfusion ((h.left _ he).symm.trans (h.dstSide e))
  positive := fun e _ => h.positive e
  interior := fun x hx => (h.convex x (.inl hx)).2
  convex := fun x hx => (h.convex x (.inr hx)).1
  first := by
    intro x hp
    simp [h.demand_eq,h.left x hp,h.corner x (.inl hp)]
  second := by
    intro x hq
    simp [h.demand_eq,h.right x hq,h.corner x (.inr hq)]
  ordinary := by
    intro x hp hq
    obtain ⟨z,hz⟩ : ∃ z : ℤ, angleSum u v w x = (z : ℝ) := by
      rcases h.other x hp hq with one|two
      · exact ⟨1,by simpa using one⟩
      · exact ⟨2,by simpa using two⟩
    rw [h.demand_eq,hz]
    cases side x
    · exact ⟨z,rfl⟩
    · exact ⟨-z,(Int.cast_neg z).symm⟩

/-- The other direction uses the same edge occurrences and angles. -/
theorem swap : BipartiteAngles v u w (fun x => !side x) Q P turn := by
  have eq (x) : angleSum v u w x = angleSum u v w x := by
    apply Finset.sum_congr rfl
    intro e _
    unfold incident
    split_ifs <;> first | rfl | tauto
  exact {
    srcSide := fun e => by simp [h.dstSide]
    dstSide := fun e => by simp [h.srcSide]
    left := fun x hx => by simp [h.right x hx]
    right := fun x hx => by simp [h.left x hx]
    positive := h.positive
    convex := fun x hx => h.convex x hx.symm
    corner := fun x hx => (eq x).trans (h.corner x hx.symm)
    other := fun x hq hp => by rw [eq]; exact h.other x hp hq }

end BipartiteAngles

variable [Fintype V]

/-- A vertex set viewed on the actual component, without choosing new names. -/
def onComponent (u v : E → V) (r : V) (A : Finset V) : Finset (CV u v r) :=
  Finset.univ.filter (fun x => x.val ∈ A)

omit [Fintype E] in
@[simp] theorem mem_onComponent (r : V) (x : CV u v r) (A : Finset V) :
    x ∈ onComponent u v r A ↔ x.val ∈ A := by simp [onComponent]

/-- Local data pass to every original component, with the old incidence
weights. This reuses the same restriction maps as the geometric VD graph. -/
theorem CornerBalance.restrict (h : CornerBalance u v P Q w turn) (r : V) :
    CornerBalance (src u v r) (dst u v r) (onComponent u v r P) (onComponent u v r Q)
      (fun e => w e.val) (fun x => turn x.val) where
  disjoint := Finset.disjoint_left.mpr fun _ hp hq => Finset.disjoint_left.mp h.disjoint
    ((mem_onComponent ..).mp hp) ((mem_onComponent ..).mp hq)
  away := fun e he => h.away e.val ((mem_onComponent ..).mp he)
  positive := fun e he => h.positive e.val ((mem_onComponent ..).mp he)
  interior := fun x hx => h.interior x.val ((mem_onComponent ..).mp hx)
  convex := fun x hx => h.convex x.val ((mem_onComponent ..).mp hx)
  first := fun x hx => (LeafComponentRestriction.demand_restrict u v r w x).trans
    (h.first x.val ((mem_onComponent ..).mp hx))
  second := fun x hx => (LeafComponentRestriction.demand_restrict u v r w x).trans
    (h.second x.val ((mem_onComponent ..).mp hx))
  ordinary := by
    intro x hp hq
    rw [LeafComponentRestriction.demand_restrict]
    exact h.ordinary x.val (mt (mem_onComponent ..).mpr hp) (mt (mem_onComponent ..).mpr hq)

omit [Fintype V] [Fintype E] in
theorem component_meets (u v : E → V) (r : V) (D : Finset (CV u v r)) (pos : D.Nonempty) :
    MeetsEveryComponent (src u v r) (dst u v r) D := by
  apply meets_of_connected _ _ _ pos
  intro x y
  exact (adj_reach_symm _ _ (connected u v r x)).trans (connected u v r y)

end
end PolygonDissection.Research.CornerDeletion
end

section
-- Source: PolygonDissection/Research/RowGraph/ReturnCount.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.RowEuler

/-! # Counting returns and closed walks without a reading -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section


namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)
local notation "R" => Cycles W.next
local notation "F" => W.cut.Class
variable {α : ℝ} (o : W.Ordered α)

/-- All paths avoiding the other shore, including closed ones. -/
def confined (k : Bool) := univ.filter fun c => (W.record c).visits (!k) = 0

def loops := univ.filter fun c => (W.record c).Closed

theorem in_confined (c k) : c ∈ W.confined k ↔ (W.record c).visits (!k) = 0 := by
  simp [confined]

theorem in_loops (c) : c ∈ W.loops ↔ (W.record c).Closed := by simp [loops]

theorem has_loop : W.Loop ↔ 0 < W.loops.card := by
  simp only [Loop,card_pos,Finset.Nonempty,W.in_loops]

theorem last_visit (c) (k) (hc : c ∈ W.confined k) (u : ¬(W.record c).Closed) :
    (W.record c).visits k = 2 := by
  have eq := (W.visit_count c).resolve_left u
  rw [W.in_confined] at hc
  cases k <;> simp only [Bool.not_true,Bool.not_false] at * <;> omega

theorem closed_count : W.oddCycles ≤ W.loops.card ∧
    (W.oddCycles = 0 → ∀ c ∈ W.loops, (W.record c).marks % 2 = 0) := by
  refine ⟨?_,fun z c m => ?_⟩
  · rw [loops,card_eq_sum_ones,sum_filter]
    apply sum_le_sum
    intro c _
    simp only [WalkData.odd]
    split_ifs <;> omega
  have u := (W.in_loops c).mp m
  have k := W.odd_cycles_zero.mp z c u
  rw [WalkData.odd,if_neg (fun v => (Nat.ne_of_gt v.1) u.1)] at k
  exact k

theorem signs_count (k) :
    W.oddEnds k + W.loops.card ≤ (W.confined k).card ∧
    (W.oddEnds k + W.loops.card = (W.confined k).card → W.oddCycles = 0 →
      ∀ c ∈ W.confined k, (W.record c).marks % 2 = if (W.record c).Closed then 0 else 1) := by
  let r := W.record
  have le (c : F) (_ : c ∈ univ) :
      (if 0 < (r c).visits k then (r c).odd else 0) +
        (if (r c).Closed then 1 else 0) ≤
        if (r c).visits (!k) = 0 then 1 else 0 := by
    simp only [WalkData.Closed,WalkData.odd,WalkData.Mixed]
    cases k <;> simp only [Bool.not_true,Bool.not_false] <;> split_ifs <;> omega
  simp only [oddEnds,tally,loops,confined,card_eq_sum_ones,sum_filter,← sum_add_distrib]
  refine ⟨sum_le_sum le,fun eq z c m => ?_⟩
  split
  · next u => exact W.closed_count.2 z c ((W.in_loops _).mpr u)
  next n =>
    have pos := W.last_visit c k m n
    have h := (sum_eq_sum_iff_of_le le).mp eq c (mem_univ _)
    have zero := (mem_filter.mp m).2
    have pure : ¬(W.record c).Mixed := by
      unfold WalkData.Mixed
      cases k <;> simp only [Bool.not_true,Bool.not_false] at * <;> omega
    simpa only [r,n,pos,zero,pure,WalkData.odd,if_false,if_true,add_zero,
      show (0:ℕ) < 2 by decide] using h

include o
theorem twice_sides (k) : W.tally (fun d => d.visits k) = 2 * W.sides k := by
  rw [W.gap_visits o,W.gaps_card o]

theorem counted (k) :
    W.tally WalkData.crosses = 2 * W.crossings ∧
    (W.confined k).card + W.crossings = W.loops.card + W.sides k := by
  have balance : 2 * (W.confined k).card + W.tally WalkData.crosses =
      2 * W.loops.card + W.tally (fun d => d.visits k) := by
    simp only [tally,loops,confined,card_eq_sum_ones,sum_filter,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro c _
    have h := W.visit_count c
    unfold WalkData.Closed at h
    unfold WalkData.Closed WalkData.crosses WalkData.Mixed
    cases k <;> simp only [Bool.not_false,Bool.not_true] <;> split_ifs <;> omega
  rw [W.twice_sides o] at balance
  unfold crossings
  omega

end Wiring

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/DissectionEdgeOwners.lean
-- import hoisted: import PolygonDissection.CommonStraightChart
-- import hoisted: import PolygonDissection.ExactEdgeSubdivision

open Set
namespace PolygonDissection.DissectionEdgeOwners
open LocalPolygonGeometry AffineSectorTransport CommonEdgeOwners CommonStraightChart
noncomputable section

/-- The original simple target and parts supply boundary lists for all labels,
including the exterior. Every nonvertex point on a part boundary has two owners. -/
theorem dissection_boundary_two_owners {I : Type*} [Fintype I]
    (X : Set Plane) (P : I → Set Plane)
    (hX : ProblemStatement.SimplePolygon X) (hP : ∀ i, ProblemStatement.SimplePolygon (P i))
    (hcover : (⋃ i, P i)=X)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    ∃ n : Option I → ℕ, ∃ v : ∀ i, Fin (n i) → Plane,
      (∀ i, 3 ≤ n i ∧ Function.Injective (v i) ∧
        frontier (withExterior X P i) = ⋃ k, ProblemStatement.edge (v i) k) ∧
      ∀ p : Plane, (∀ i k, p ≠ v i k) → ∀ a : I, p ∈ frontier (P a) →
        ∃ i j : Option I, i ≠ j ∧ ∀ k, p ∈ withExterior X P k ↔ k=i ∨ k=j := by
  classical
  let Q := withExterior X P
  have hext := exterior_data X hX.1.isClosed (SimplePolygonLocal.simple_polygon_regular_closed X hX)
  have hbnd (i : Option I) : ProblemStatement.SimpleBoundary (Q i) := by
    cases i with
    | none =>
      obtain ⟨n,hn,v,hv,hb,hs⟩ := hX.2.2
      exact ⟨n,hn,v,hv,hext.2.2.trans hb,hs⟩
    | some i => exact (hP i).2.2
  choose n hn v hv hb hs using hbnd
  obtain ⟨hc,hreg,hall,hpair⟩ := withExterior_data X P hX hP hcover hdis
  refine ⟨n,v,fun i => ⟨hn i,hv i,hb i⟩,?_⟩
  intro p hnov a hpa
  exact raw_boundaries_exactly_two Q hc hreg hpair hall n hn v hv hb hs p hnov
    (some a) (hP a) hpa

/-- The midpoint of any exact cell on a raw edge avoids all specified raw
vertices. This is a direct consequence of the already constructed exact cells. -/
theorem cell_midpoint_not_vertex (V : Finset Plane) (a b : Plane)
    (s : Finset ℝ)
    (hs : ∀ t, t ∈ s ↔ 0 ≤ t ∧ t ≤ 1 ∧ GeometricSubdivision.edgePoint a b t ∈ V)
    (u w : ℝ) (hu : u ∈ s) (hw : w ∈ s) (huw : u < w)
    (hgap : ∀ t ∈ s, ¬ (u < t ∧ t < w)) :
    GeometricSubdivision.edgePoint a b ((u+w)/2) ∉ V := by
  intro hmid
  have hu0 := ((hs u).mp hu).1
  have hw1 := ((hs w).mp hw).2.1
  have hm0 : 0 ≤ (u+w)/2 := by linarith
  have hm1 : (u+w)/2 ≤ 1 := by linarith
  exact hgap ((u+w)/2) ((hs _).mpr ⟨hm0,hm1,hmid⟩) ⟨by linarith,by linarith⟩

/-- Avoidance of the finite raw vertex union is exactly the nonvertex condition
required by the two-owner theorem. -/
theorem raw_vertex_union_avoidance {I : Type*} [Fintype I]
    (n : I → ℕ) (v : ∀ i, Fin (n i) → Plane) (p : Plane)
    (hp : p ∉ (Finset.univ.biUnion (fun i => Finset.univ.image (v i)))) :
    ∀ i k, p ≠ v i k := by
  classical
  intro i k he
  apply hp
  apply Finset.mem_biUnion.mpr
  refine ⟨i,Finset.mem_univ i,?_⟩
  exact Finset.mem_image.mpr ⟨k,Finset.mem_univ k,he.symm⟩

/-- Raw edge cells, their closed-interval coverage, and their two owners are
constructed from the original target/part definitions in one theorem. -/
theorem raw_edge_cells_two_owners {I : Type*} [Fintype I]
    (X : Set Plane) (P : I → Set Plane)
    (hX : ProblemStatement.SimplePolygon X) (hP : ∀ i, ProblemStatement.SimplePolygon (P i))
    (hcover : (⋃ i, P i)=X)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    ∃ n : Option I → ℕ, ∃ v : ∀ i, Fin (n i) → Plane,
      ∀ a : I, ∀ k : Fin (n (some a)), ∃ s : Finset ℝ,
        let V := Finset.univ.biUnion (fun i => Finset.univ.image (v i))
        let A := v (some a) k
        let B := v (some a) (ProblemStatement.next k)
        (∀ t, t ∈ s ↔ 0 ≤ t ∧ t ≤ 1 ∧ GeometricSubdivision.edgePoint A B t ∈ V) ∧
        (∀ t, 0 ≤ t → t ≤ 1 → ∃ u ∈ s, ∃ w ∈ s, u ≤ t ∧ t ≤ w ∧ u < w ∧
          ∀ z ∈ s, ¬ (u < z ∧ z < w)) ∧
        ∀ u ∈ s, ∀ w ∈ s, u < w → (∀ z ∈ s, ¬ (u < z ∧ z < w)) →
          ∃ i j : Option I, i ≠ j ∧ ∀ l,
            GeometricSubdivision.edgePoint A B ((u+w)/2) ∈ withExterior X P l ↔ l=i ∨ l=j := by
  classical
  obtain ⟨n,v,hbound,howners⟩ := dissection_boundary_two_owners X P hX hP hcover hdis
  let V : Finset Plane := Finset.univ.biUnion (fun i => Finset.univ.image (v i))
  have hvmem (i : Option I) (k : Fin (n i)) : v i k ∈ V := by
    apply Finset.mem_biUnion.mpr
    exact ⟨i,Finset.mem_univ i,Finset.mem_image.mpr ⟨k,Finset.mem_univ k,rfl⟩⟩
  refine ⟨n,v,?_⟩
  intro a k
  let A := v (some a) k
  let B := v (some a) (ProblemStatement.next k)
  have hab : A ≠ B := by
    intro he
    have hk := (hbound (some a)).2.1 he
    exact SimplePolygonLocal.next_ne_self (hbound (some a)).1 k hk.symm
  obtain ⟨s,hs,hcells⟩ := ExactEdgeSubdivision.plane_subdivision V A B hab
    (hvmem (some a) k) (hvmem (some a) (ProblemStatement.next k))
  refine ⟨s,hs,hcells,?_⟩
  intro u hu w hw huw hgap
  let p := GeometricSubdivision.edgePoint A B ((u+w)/2)
  have hpnov : ∀ i l, p ≠ v i l := raw_vertex_union_avoidance n v p
    (cell_midpoint_not_vertex V A B s hs u w hu hw huw hgap)
  have hpedge : p ∈ edgeSet A B := by
    have hu0 := ((hs u).mp hu).1
    have hw1 := ((hs w).mp hw).2.1
    exact ⟨(u+w)/2,⟨by linarith,by linarith⟩,rfl⟩
  have hpboundary : p ∈ frontier (P a) := by
    have he : p ∈ ProblemStatement.edge (v (some a)) k := by
      simpa only [ProblemStatement.edge,← SimplePolygonLocal.edgeSet_eq_segment] using hpedge
    have hfull := (hbound (some a)).2.2
    change frontier (P a) = _ at hfull
    rw [hfull]
    exact mem_iUnion.mpr ⟨k,he⟩
  exact howners p hpnov a hpboundary

end
end PolygonDissection.DissectionEdgeOwners

#print axioms PolygonDissection.DissectionEdgeOwners.dissection_boundary_two_owners

#print axioms PolygonDissection.DissectionEdgeOwners.cell_midpoint_not_vertex

#print axioms PolygonDissection.DissectionEdgeOwners.raw_vertex_union_avoidance

#print axioms PolygonDissection.DissectionEdgeOwners.raw_edge_cells_two_owners
end

section
-- Source: PolygonDissection/Research/CornerDeletion/Regular.lean
-- import hoisted: import PolygonDissection.Research.CornerDeletion.Bipartite

/-! # Regular polygon bounds, including a component of a larger graph

The counts in `regular_component` are computed on the original vertex
and edge occurrences. The restriction retains the full incident angle
and degree at each of the component's vertices. -/

namespace PolygonDissection.Research.CornerDeletion
open LeafVDComponent LeafTreeSupport LeafComponentRestriction
open scoped BigOperators Classical
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable {u v : E → V} {P Q : Finset V} {w : E → ℝ} {turn : V → ℝ} {side : V → Bool}
variable {m n : ℕ}

omit [Fintype V] [DecidableEq V] in
theorem sum_regular_turn (P : Finset V) (h : ∀ x ∈ P, turn x = 2 / (m : ℝ)) :
    ∑ x ∈ P, turn x = 2 * (P.card : ℝ) / m := by
  rw [Finset.sum_eq_card_nsmul h,nsmul_eq_mul,← mul_div_assoc,mul_comm]

/-- This also works on a union of components all meeting the first target's
corners. A single nonempty connected component is the usual application. -/
theorem CornerBalance.regular (h : CornerBalance u v P Q w turn)
    (hits : MeetsEveryComponent u v P)
    (hp : ∀ x ∈ P, turn x = 2 / (m : ℝ)) (hq : ∀ x ∈ Q, turn x = 2 / (n : ℝ)) :
    (excess u v P : ℝ) ≤ (P.card : ℝ) - 2 * P.card / m + 2 * Q.card / n - euler V E ∧
    (euler V E : ℝ) + 2 * P.card / m - 2 * Q.card / n ≤ (unsplit u v P).card := by
  rw [← sum_regular_turn P hp,← sum_regular_turn Q hq]
  exact ⟨(h.excess_bound hits).1,h.unsplit_bound hits⟩

/-- Equality forces fewer than half the opposite corners in each tree. -/
theorem CornerBalance.regular_equality (h : CornerBalance u v P Q w turn)
    (hits : MeetsEveryComponent u v P)
    (hp : ∀ x ∈ P, turn x = 2 / (m : ℝ)) (hq : ∀ x ∈ Q, turn x = 2 / (n : ℝ))
    (hn : 0 < n)
    (eq : (excess u v P : ℝ) = (P.card : ℝ) - 2 * P.card / m + 2 * Q.card / n - euler V E) :
    ForestAfter u v P ∧ ∀ C ∈ remaining u v P,
      cutWeight u v P w C + 2 * (C ∩ Q).card / n = 1 ∧ 2 * (C ∩ Q).card < n := by
  rw [← sum_regular_turn P hp,← sum_regular_turn Q hq] at eq
  obtain ⟨forest,unit⟩ := (h.excess_bound hits).2.mp eq
  refine ⟨forest,?_⟩
  intro C hC
  have sum := sum_regular_turn (C ∩ Q) (fun x hx => hq x (Finset.mem_inter.mp hx).2)
  have lt := h.turn_lt_one_of_eq hits eq hC
  rw [sum,div_lt_one (by exact_mod_cast hn : 0 < (n : ℝ))] at lt
  exact ⟨by rw [← sum]; exact unit C hC,by exact_mod_cast lt⟩

section Restriction
variable (u v) (r : V)

omit [Fintype E] in
theorem sum_onComponent {M : Type*} [AddCommMonoid M] (A : Finset V) (f : V → M) :
    (∑ x ∈ onComponent u v r A, f x.val) = ∑ x ∈ component u v r ∩ A, f x := by
  apply Finset.sum_bij (fun x _ => x.val)
  · intro x hx
    exact Finset.mem_inter.mpr ⟨(mem_component ..).mpr x.property,(mem_onComponent ..).mp hx⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro x hx
    obtain ⟨hc,ha⟩ := Finset.mem_inter.mp hx
    exact ⟨⟨x,(mem_component ..).mp hc⟩,(mem_onComponent ..).mpr ha,rfl⟩
  · intros; rfl

omit [Fintype E] in
theorem card_onComponent (A : Finset V) :
    (onComponent u v r A).card = (component u v r ∩ A).card := by
  simpa using sum_onComponent u v r A (fun _ => (1 : ℕ))

theorem excess_onComponent (A : Finset V) :
    excess (src u v r) (dst u v r) (onComponent u v r A) = excess u v (component u v r ∩ A) := by
  unfold excess
  simp_rw [degree_restrict]
  exact sum_onComponent u v r A (fun x => (degree u v x : ℤ) - 1)

theorem unsplit_onComponent (A : Finset V) :
    (unsplit (src u v r) (dst u v r) (onComponent u v r A)).card =
      (unsplit u v (component u v r ∩ A)).card := by
  unfold unsplit
  rw [Finset.card_filter,Finset.card_filter]
  simp_rw [degree_restrict]
  exact sum_onComponent u v r A (fun x => if degree u v x = 1 then 1 else 0)

theorem euler_onComponent :
    euler (CV u v r) (CE u v r) = chi u (component u v r) := by
  unfold euler chi
  rw [Fintype.card_subtype,Fintype.card_subtype]
  simp only [mem_component]
  rfl
end Restriction

/-- The vertex-deletion lemma of square-decagon-four §1, on the component
of any given vertex of the original bipartite multigraph. -/
theorem BipartiteAngles.regular_component (h : BipartiteAngles u v w side P Q turn)
    (hp : ∀ x ∈ P, turn x = 2 / (m : ℝ)) (hq : ∀ x ∈ Q, turn x = 2 / (n : ℝ))
    (z : V) (pos : 0 < (component u v z ∩ P).card) :
    let C := component u v z
    let r := (C ∩ P).card
    let s := (C ∩ Q).card
    (excess u v (C ∩ P) : ℝ) ≤ (r : ℝ) - 2 * r / m + 2 * s / n - chi u C ∧
    (chi u C : ℝ) + 2 * r / m - 2 * s / n ≤ (unsplit u v (C ∩ P)).card := by
  rw [← card_onComponent] at pos
  have hits := component_meets u v z _ (Finset.card_pos.mp pos)
  have bound := (h.balance.restrict z).regular hits
    (fun x hx => hp _ ((mem_onComponent ..).mp hx))
    (fun x hx => hq _ ((mem_onComponent ..).mp hx))
  rw [excess_onComponent,unsplit_onComponent,euler_onComponent,card_onComponent,card_onComponent] at bound
  exact bound

end
end PolygonDissection.Research.CornerDeletion
end

section
-- Source: PolygonDissection/Research/RowGraph/ShorePin.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.ReturnCount

/-! # Pinning one gap or one shore -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section


namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)
local notation "R" => Cycles W.next
local notation "F" => W.cut.Class
variable {α : ℝ} (o : W.Ordered α)

local notation "M" => W.tally WalkData.marks
local notation "L" => (W.sides false + W.sides true)
local notation "C" => W.loops.card

include o
theorem gap_hits {i} (g : W.gap i) {c} (hc : c = W.cut.cls (i,true) ∨
    c = W.cut.cls (W.next i,false)) : 0 < (W.record c).visits (W.kind i) := by
  apply (W.visit_iff _ _).mpr
  rcases hc with rfl|rfl
  · exact ⟨(i,true),rfl,(W.join_eq _).mpr g,rfl⟩
  exact ⟨(W.next i,false),rfl,(W.join_eq _).mpr (by simpa [Track.node] using g),o.shore i⟩

theorem gap_on {k} (m : W.Meets k) : (W.gaps k).Nonempty :=
  card_pos.mp ((W.gaps_card o k).symm ▸ (W.sees o k).mp m)

variable (conn : W.Connected)
include conn

/-- One grounded gap. Every self-return and every loop can be
tested against the cycle space of the original row graph. -/
theorem single_pin {k} (m : W.Meets k) (B : Finset F)
    (off : ∃ c, c ∉ B)
    (ret : ∀ i, W.gap i →
      (W.cut.cls (i,true) ∈ B ∨ W.cut.cls (W.next i,false) ∈ B) →
      W.cut.cls (i,true) = W.cut.cls (W.next i,false)) :
    2 * B.card + L ≤ M + 2 ∧
    (2 * B.card + L = M + 2 →
      (∀ c ∈ B, (W.record c).marks % 2 = if (W.record c).Closed then 0 else 1) →
      Irrational α → ∀ j, 2 ∣ W.sides j) := by
  obtain ⟨i,h⟩ := W.gap_on o m
  have g := ((W.gaps_mem _ _).mp h).1
  have e := W.pinned_bound o conn {i} B (by simpa using g) (singleton_nonempty _) off
    (fun i t _ => ret i t)
  simp only [card_singleton,mul_one,add_assoc] at e
  exact ⟨e.1,fun sat parity irr j => (e.2 sat parity irr j).1⟩

/-- Equality at the ordinary cycle-rank bound with all closed
circuits even forces both shore counts to be even. -/
theorem loops_bound {k} (m : W.Meets k) :
    2 * C + L ≤ M + 2 ∧
    (2 * C + L = M + 2 → W.oddCycles = 0 → Irrational α → ∀ j, 2 ∣ W.sides j) := by
  have no (d) (f : W.join d = d) : W.cut.cls d ∉ W.loops :=
    fun l => (W.is_closed _).mp ((W.in_loops _).mp l) d rfl f
  obtain ⟨d,f,_⟩ := (W.meets_port _).mp m
  have e := W.single_pin o conn m W.loops ⟨_,no d f⟩ (by
    intro i g h
    rcases h with l|r
    · exact (no (i,true) ((W.join_eq _).mpr g) l).elim
    exact (no (W.next i,false) ((W.join_eq _).mpr (by simpa [Track.node] using g)) r).elim)
  exact ⟨e.1,fun sat z => e.2 sat fun c h => (W.closed_count.2 z c h).trans
    (if_pos ((W.in_loops c).mp h)).symm⟩

/-- Charge all returns to k at once, pinning all of its gaps. On
a pure shore we omit one test, the constant vector relation. -/
theorem shore_bound {k} (m : W.Meets k) :
    2 * C + L ≤ M + 2 * W.crossings + (if W.Meets (!k) then 0 else 2) ∧
    (2 * C + L = M + 2 * W.crossings + (if W.Meets (!k) then 0 else 2) →
      W.oddCycles = 0 → Irrational α → W.oddEnds k + W.crossings < W.sides k) := by
  let S := W.confined k
  obtain ⟨B,sub,off,size⟩ : ∃ B : Finset F, B ⊆ S ∧ (∃ c, c ∉ B) ∧
      2 * B.card + (if W.Meets (!k) then 0 else 2) = 2 * S.card := by
    by_cases n : W.Meets (!k)
    · obtain ⟨c,v⟩ := n
      exact ⟨S,Subset.rfl,⟨c,fun h => (Nat.ne_of_gt v) ((W.in_confined _ _).mp h)⟩,
        by rw [if_pos (show W.Meets (!k) from ⟨c,v⟩),add_zero]⟩
    obtain ⟨c,t⟩ := m
    have h : c ∈ S := (W.in_confined _ _).mpr (Nat.eq_zero_of_not_pos fun e => n ⟨c,e⟩)
    exact ⟨S.erase c,erase_subset _ _,⟨c,by simp⟩,
      by rw [if_neg n]; have := card_erase_add_one h; omega⟩
  have same : ∀ i, W.gap i → i ∉ W.gaps k →
      (W.cut.cls (i,true) ∈ B ∨ W.cut.cls (W.next i,false) ∈ B) →
        W.cut.cls (i,true) = W.cut.cls (W.next i,false) := by
    intro i g n t
    have e : W.kind i = (!k) := by
      have h : W.kind i ≠ k := fun eq => n ((W.gaps_mem _ _).mpr ⟨g,eq⟩)
      exact Bool.eq_not_of_ne h
    have no (c) (m' : c ∈ B) (v : 0 < (W.record c).visits (W.kind i)) : False := by
      rw [e,(W.in_confined _ _).mp (sub m')] at v
      exact Nat.lt_irrefl _ v
    rcases t with t|t
    · exact (no _ t (W.gap_hits o g (.inl rfl))).elim
    exact (no _ t (W.gap_hits o g (.inr rfl))).elim
  obtain ⟨le,eq⟩ := W.pinned_bound o conn (W.gaps k) B (fun i h => ((W.gaps_mem _ _).mp h).1)
    (W.gap_on o m) off same
  have d := W.gaps_card o k
  have count := (W.counted o k).2
  unfold S at size
  refine ⟨by omega,?_⟩
  intro sat z irr
  obtain ⟨money,test⟩ := W.signs_count k
  by_contra! ne
  have full : W.oddEnds k + W.loops.card = (W.confined k).card := by omega
  exact (eq (by omega) (fun c h => test full z c (sub h)) irr k).2 m Subset.rfl

end Wiring

end
end PolygonDissection.Research.RowGraph
end
