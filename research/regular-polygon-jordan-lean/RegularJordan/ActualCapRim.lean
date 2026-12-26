import RegularJordan.ActualCapFull
import RegularJordan.ActualCapAccess
import RegularJordan.ActualClasses
import CurvedJ3.PairedCaps
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.List.Rotate

/-! A single kernel replay for the physical cyclic cap layout and matching. -/

-- API: ActualCapPairing.lean



/-! # Matched actual rim records preserve their two neighboring gap components

Use one of the two original trim parameters and follow its whole legal
path. A reflection is harmless: the two neighboring components are matched
by that parameter, not by an assumed common clockwise orientation.
-/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function Relation
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

theorem contains_site_iff (p : Pieces d) (a : ActualSlots.State d) :
    contains p (site a) ↔ linked p a.slot := by
  constructor
  · rintro ⟨c,hc,eq⟩
    exact extend (a := c) (c := a) hc eq
  · exact fun h => ⟨a,h,rfl⟩

theorem same_component (p : Pieces d) {a c : ActualSlots.State d} (h : ReflTransGen (Move d) a c) :
    contains p (site a) ↔ contains p (site c) := by
  have step : linked a.slot c.slot := walk_stays (p := a.slot) .refl h
  rw [contains_site_iff,contains_site_iff]
  exact ⟨fun hp => hp.trans step,fun hp => hp.trans (linked_symm step)⟩

def tipSite (v : CapPort.End d) (e : Bool) :=
  (CapPort.tag v,CapPort.point v (Flags.time v.1 e))

/-- The two outer trim sites are joined by a genuine path in the residual
system. These sites are true cap points, not just assigned colors. -/
theorem band_side_path (B : Band d) (e : Bool) :
    ∃ a c : ActualSlots.State d, site a=tipSite (B,false) e ∧ site c=tipSite (B,true) e ∧
      ReflTransGen (Move d) a c := by
  let t := Flags.time B e
  have ht : t∈B.1.1 := Flags.inside _ _
  obtain ⟨u,eu,bu,hp,_,cu⟩ := CapPort.state (B,false) ht
  obtain ⟨v,ev,bv,hq,_,_⟩ := CapPort.state (B,true) ht
  have ex : encode d u=t := eu.trans (B.route.eval 0 ht).symm
  have last : (F d)^[B.route.time] u=v := by
    apply encode_injective d
    rw [← Conjugacy.iterates (encode d) (realF_encode d),ex,(B.route.first t ht).2.2.2.1]
    exact ev.symm
  obtain ⟨j,hj⟩ := cu
  have hu := flags_survive u (z := (⟨B,j⟩,e)) hj
  obtain ⟨a,c,ha,hc,path⟩ := follow_survivor u hu B.route.time
  rw [last] at hc
  exact ⟨a,c,Prod.ext (ha.1.trans bu) (ha.2.2.trans hp),Prod.ext (hc.1.trans bv) (hc.2.2.trans hq),path⟩

def InComponent (p : Pieces d) {b : Bool} (g : Gap0 d b) :=
  ∃ x ∈ (arc g).carrier, contains p (b,x)

theorem inComponent_at (p : Pieces d) {b : Bool} (g : Gap0 d b) {x : Plane} (hx : x∈(arc g).carrier) :
    InComponent p g ↔ contains p (b,x) := ⟨fun h => gap_contains p ⟨g,h⟩ hx,fun h => ⟨x,hx,h⟩⟩

def neighboringGap (v : CapPort.End d) (e : Bool) : Gap0 d (CapPort.tag v) :=
  adjacent (⟨v,rfl⟩,e)

theorem neighboring_mark (v : CapPort.End d) (e : Bool) :
    (tipSite v e).2 ∈ (arc (neighboringGap v e)).carrier := trimTip_adjacent (⟨v,rfl⟩,e)

theorem paired_gap_components (p : Pieces d) (B : Band d) (e : Bool) :
    InComponent p (neighboringGap (B,false) e) ↔ InComponent p (neighboringGap (B,true) e) := by
  obtain ⟨a,c,ha,hc,path⟩ := band_side_path B e
  rw [inComponent_at p _ (neighboring_mark (B,false) e),inComponent_at p _ (neighboring_mark (B,true) e)]
  change contains p (tipSite (B,false) e) ↔ contains p (tipSite (B,true) e)
  rw [← ha,← hc]
  exact same_component p path

#print axioms band_side_path
#print axioms paired_gap_components
end RegularJordan.ActualSlots.Cap

-- API: ActualCapCycle.lean



/-! # One physical cyclic order on a true cap

On a regular rim the distinct untrimmed record closures are straight,
so two different records cannot have the same two endpoints. The actual
finite incidence graph is therefore simple, connected and 2-regular.
Its one circuit visits all genuine refined vertices.
-/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {b : Bool}

abbrev Vertex0 (d : System D) (b : Bool) := ↥(refined d b)
def src (v : Port d b) : Vertex0 d b := ⟨head v,center_refined (v,false)⟩
def dst (v : Port d b) : Vertex0 d b := ⟨foot v,center_refined (v,true)⟩
theorem ends_ne (v : Port d b) : src v ≠ dst v := fun h => proper v (congrArg Subtype.val h)

def between (v : Port d b) (x y : Vertex0 d b) :=
  (x=src v ∧ y=dst v) ∨ (x=dst v ∧ y=src v)

def rimGraph (d : System D) (b : Bool) : SimpleGraph (Vertex0 d b) where
  Adj x y := ∃ v : Port d b, between v x y
  symm := ⟨by rintro x y ⟨v,h|h⟩; exact ⟨v,Or.inr ⟨h.2,h.1⟩⟩; exact ⟨v,Or.inl ⟨h.2,h.1⟩⟩⟩
  loopless := ⟨by rintro x ⟨v,h|h⟩; exact ends_ne v (h.1.symm.trans h.2); exact ends_ne v (h.2.symm.trans h.1)⟩

theorem full_eq_segment (v : Port d b) : fullClosed v = segment ℝ (head v) (foot v) :=
  CapPort.point_segment _ (limits_spec _).1.le

theorem full_index {v w : Port d b} (h : fullClosed v = fullClosed w) : v=w := by
  by_contra hn
  let t := v.1.1.lo
  have ht : t ∈ v.1.1.1.1 := Flags.inside v.1.1 false
  have hx : CapPort.point v.1 t ∈ fullOpen v := ⟨t,ht,rfl⟩
  exact disjoint_left.mp (full_sep v w hn) hx (h ▸ ((full_trim v).le hx).1)

theorem at_end (v : Port d b) {x : Vertex0 d b} :
    x.val ∈ fullClosed v ↔ x=src v ∨ x=dst v := by
  constructor
  · intro h
    by_contra hp
    have hn : x.val ∉ ({head v,foot v} : Set Plane) := fun e =>
      hp (e.elim (fun eq => Or.inl (Subtype.ext eq)) (fun eq => Or.inr (Subtype.ext eq)))
    exact x.2.2 (mem_iUnion.mpr ⟨v,(full_trim v).ge ⟨h,hn⟩⟩)
  · rintro (rfl|rfl)
    · exact (full_arc v).left_mem
    · exact (full_arc v).right_mem

theorem other_exists {v : Port d b} {x : Vertex0 d b} (h : x.1∈fullClosed v) :
    ∃! y : Vertex0 d b, between v x y := by
  rcases (at_end v).mp h with rfl|rfl
  · refine ⟨dst v,Or.inl ⟨rfl,rfl⟩,?_⟩
    rintro y (h|h)
    · exact h.2
    · exact (ends_ne v h.1).elim
  · refine ⟨src v,Or.inr ⟨rfl,rfl⟩,?_⟩
    rintro y (h|h)
    · exact (ends_ne v h.1.symm).elim
    · exact h.2

theorem segment_of_between {v : Port d b} {x y : Vertex0 d b} (h : between v x y) :
    fullClosed v=segment ℝ x.val y.val := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact full_eq_segment v
  · rw [segment_symm]; exact full_eq_segment v

theorem two_neighbors (full : (⋃ z : Port d b, fullClosed z)=rim d b) (x : Vertex0 d b) :
    ∃ y w : Vertex0 d b, y≠w ∧ (rimGraph d b).neighborSet x = {y,w} := by
  obtain ⟨u,v,ne,incident⟩ := true_degree_two full x.2
  have hu := (incident u).mpr (Or.inl rfl)
  have hv := (incident v).mpr (Or.inr rfl)
  obtain ⟨y,hy,uy⟩ := other_exists (x := x) hu
  obtain ⟨w,hw,uw⟩ := other_exists (x := x) hv
  refine ⟨y,w,?_,?_⟩
  · rintro rfl
    exact ne (full_index ((segment_of_between hy).trans (segment_of_between hw).symm))
  · ext a
    change (∃ z, between z x a) ↔ a=y ∨ a=w
    constructor
    · rintro ⟨z,hz⟩
      have inc := (at_end z).mpr (hz.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
      rcases (incident z).mp inc with rfl|rfl
      · exact Or.inl (uy a hz)
      · exact Or.inr (uw a hz)
    · rintro (rfl|rfl)
      · exact ⟨u,hy⟩
      · exact ⟨v,hw⟩

theorem shared_vertex {u v : Port d b} (ne : u≠v) {x : Plane} (hu : x∈fullClosed u) (hv : x∈fullClosed v) :
    x∈refined d b := by
  refine ⟨full_rim _ hu,?_⟩
  intro h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  have eq : i=u := by
    by_contra hn
    exact disjoint_left.mp (full_sep i u hn) hi hu
  exact disjoint_left.mp (full_sep u v ne) (eq ▸ hi) hv

theorem cap_preconnected (full : (⋃ z : Port d b, fullClosed z)=rim d b) :
    (rimGraph d b).Preconnected := by
  let G := rimGraph d b
  let K (z : Port d b) := G.connectedComponentMk (src z)
  have incolor (v : Port d b) (x : Vertex0 d b) (hx : x.val∈fullClosed v) :
      K v = G.connectedComponentMk x := by
    rcases (at_end v).mp hx with rfl|rfl
    · rfl
    · exact SimpleGraph.ConnectedComponent.sound (show G.Adj (src v) (dst v) from ⟨v,Or.inl ⟨rfl,rfl⟩⟩).reachable
  have same (i j : Port d b) (h : (fullClosed i ∩ fullClosed j).Nonempty) : K i=K j := by
    by_cases eq : i=j
    · rw [eq]
    obtain ⟨x,hi,hj⟩ := h
    let v : Vertex0 d b := ⟨x,shared_vertex eq hi hj⟩
    exact (incolor i v hi).trans (incolor j v hj).symm
  intro x y
  obtain ⟨i,hi⟩ := mem_iUnion.mp (full.ge x.2.1)
  obtain ⟨j,hj⟩ := mem_iUnion.mp (full.ge y.2.1)
  have path := ClosedIncidence.slot_reach fullClosed closed_full
    (fun z => (full_arc z).isArc.isConnected.isPreconnected)
    (Alpha.jordanCurve_iff_upstream.mp (rim_jordan d b)).isConnected.isPreconnected full.ge hi x.2.1 hj y.2.1
  have invariant {a c : Port d b} (h : ClosedIncidence.reach fullClosed a c) : K a=K c := by
    induction h with
    | refl => rfl
    | tail _ h ih => exact ih.trans (same _ _ h)
  have eq : K i=K j := invariant path
  exact SimpleGraph.ConnectedComponent.exact ((incolor i x hi).symm.trans (eq.trans (incolor j y hj)))

theorem actual_tour (full : (⋃ z : Port d b, fullClosed z)=rim d b) (x : Vertex0 d b) :
    ∃ w : (rimGraph d b).Walk x x, w.IsCycle ∧ w.toSubgraph.verts=univ := by
  letI : Fintype (Vertex0 d b) := (refined_finite full).fintype
  let G := rimGraph d b
  have cycles : G.IsCycles := by
    intro y _
    obtain ⟨z,w,ne,h⟩ := two_neighbors full y
    rw [h,Set.ncard_pair ne]
  let C := G.connectedComponentMk x
  have hx : x∈C.supp := rfl
  obtain ⟨u,v,_,nn⟩ := two_neighbors full x
  have hn : (G.neighborSet x).Nonempty := ⟨u,nn.ge (Or.inl rfl)⟩
  obtain ⟨w,cy,hv⟩ := cycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hx hn
  refine ⟨w,cy,hv.trans (eq_univ_iff_forall.mpr ?_)⟩
  intro y
  exact SimpleGraph.ConnectedComponent.sound ((cap_preconnected full) y x)

#print axioms two_neighbors
#print axioms cap_preconnected
#print axioms actual_tour
end RegularJordan.ActualSlots.Cap

-- API: ActualCapColors.lean




/-! # One honest component color per cap gap and exact tip counts -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {b : Bool}

abbrev Color (d : System D) := Accounting.Component d
abbrev component (p : Pieces d) : Color d := Accounting.component p
theorem same_color {p q : Pieces d} : component p=component q ↔ linked p q :=
  Accounting.component_eq

def origin (g : Gap0 d b) := (residual_realized (arc_sub g (Alpha.arc_start_mem _))).choose
theorem origin_spec (g : Gap0 d b) : site (origin g) = (b,(arc g).start) :=
  (residual_realized (arc_sub g (Alpha.arc_start_mem _))).choose_spec
def gapColor (g : Gap0 d b) := component (origin g).slot

theorem inComponent_color (p : Pieces d) (g : Gap0 d b) :
    InComponent p g ↔ component p = gapColor g := by
  rw [inComponent_at p g (Alpha.arc_start_mem _),← origin_spec,contains_site_iff]
  exact same_color.symm

theorem band_side_color (B : Band d) (e : Bool) :
    gapColor (neighboringGap (B,false) e) = gapColor (neighboringGap (B,true) e) := by
  let p := (origin (neighboringGap (B,false) e)).slot
  have h : InComponent p (neighboringGap (B,false) e) := (inComponent_color _ _).mpr rfl
  exact (inComponent_color p _).mp ((paired_gap_components p B e).mp h)

theorem vertex_one_gap (full : (⋃ z : Port d b, fullClosed z)=rim d b) (x : ↥(refined d b)) :
    ∃! g : Gap0 d b, x.val∈(arc g).carrier := by
  obtain ⟨g,hg⟩ := mem_iUnion.mp ((all_gaps (covered_has_ports full)).ge (refined_remaining x.2))
  refine ⟨g,hg,?_⟩
  intro k hk
  by_contra ne
  exact disjoint_left.mp (gap0_apart k g ne) hk hg

def vertexGap (full : (⋃ z : Port d b, fullClosed z)=rim d b) (x : ↥(refined d b)) :=
  (vertex_one_gap full x).choose
def vertexColor (full : (⋃ z : Port d b, fullClosed z)=rim d b) (x : ↥(refined d b)) :=
  gapColor (vertexGap full x)

theorem tip_component (full : (⋃ z : Port d b, fullClosed z)=rim d b) (x : ↥(refined d b))
    (p : Pieces d) : contains p (b,x.1) ↔ vertexColor full x=component p := by
  have hx := (vertex_one_gap full x).choose_spec.1
  rw [← inComponent_at p (vertexGap full x) hx,inComponent_color,eq_comm]
  rfl

theorem neighboring_vertex (full : (⋃ z : Port d b, fullClosed z)=rim d b) (w : WingIndex d b) :
    vertexColor full ⟨center w,center_refined w⟩=gapColor (adjacent w) := by
  apply congrArg gapColor
  apply (vertex_one_gap full ⟨center w,center_refined w⟩).unique
  · exact (vertex_one_gap full _).choose_spec.1
  · exact (adjacent_ends full w).2.1 (center_mem w)

/-- No deformation or counting the underlying set with multiplicity:
the refined physical points over the true corner marks are exactly the
original distinct vertices, including roots at a split corner. -/
def originalTips (m : Bool → Finset Plane) (d : System D) (b : Bool) :=
  {x : ↥(refined d b) // x.1∈m b}

def tips_equiv_marks {m : Bool → Finset Plane} (hm : Retains d m) (sides : Sides d m b)
    (ex : ∀ x ∈ m b, x ∈ (Dynamics.host X Y b).extremePoints ℝ) :
    originalTips m d b ≃ ↥(m b) where
  toFun z := ⟨z.1.1,z.2⟩
  invFun z := by
    have h := ex z.1 z.2
    have rim' : z.1 ∈ rim d b := ⟨subset_closure h.1,fun hi => disjoint_left.mp
      (disjoint_interior_extremePoints _) hi h⟩
    exact ⟨⟨z.1,(refined_iff hm sides ex rim').mpr (Or.inr (Or.inl z.2))⟩,z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem counts_regular_tips (c u e v : ℂ) (hu : u≠0) (hv : v≠0) (n m : ℕ)
    {D' : Dissection (RegularJordan.host c u n) (RegularJordan.host e v m) 3} (s : System D')
    (retain : Retains s (regularMarks c u e v n m)) (k : Bool) (side : Sides s (regularMarks c u e v n m) k) :
    Nat.card (originalTips (regularMarks c u e v n m) s k) = if k then m else n := by
  rw [Nat.card_congr (tips_equiv_marks retain side (regular_extreme _ _ _ _ _ _ k)),Nat.card_eq_fintype_card,Fintype.card_coe]
  cases k
  · rw [regularMarks,Finset.card_image_of_injective _ (RegularJordan.vertex_injective c hu n)]
    simp
  · rw [regularMarks,Finset.card_image_of_injective _ (RegularJordan.vertex_injective e hv m)]
    simp

#print axioms band_side_color
#print axioms neighboring_vertex
#print axioms counts_regular_tips
end RegularJordan.ActualSlots.Cap

-- API: ActualCapWalk.lean



/-! Read the physical rim circuit as a cyclic list of actual vertices and
a permutation of the true band ends, with position-sensitive orientation. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {b : Bool}

def edgeKey (v : Port d b) : Sym2 (Vertex0 d b) := Sym2.mk (src v) (dst v)
theorem edgeKey_injective : Injective (edgeKey (d := d) (b := b)) := by
  intro v w he
  apply full_index
  have h := Sym2.eq_iff.mp he
  have bv : between v (src v) (dst v) := Or.inl ⟨rfl,rfl⟩
  exact (segment_of_between bv).trans (segment_of_between (v := w) h).symm

def fromEnd (z : Port d b × Bool) := if z.2 then dst z.1 else src z.1
def toEnd (z : Port d b × Bool) := if z.2 then src z.1 else dst z.1
theorem oriented_exists {x y : Vertex0 d b} (h : (rimGraph d b).Adj x y) :
    ∃ z : Port d b × Bool, fromEnd z=x ∧ toEnd z=y := by
  obtain ⟨z,h|h⟩ := h
  · exact ⟨(z,false),h.1.symm,h.2.symm⟩
  · exact ⟨(z,true),h.1.symm,h.2.symm⟩

def reading {x y : Vertex0 d b} (h : (rimGraph d b).Adj x y) := (oriented_exists h).choose
theorem reading_spec {x y : Vertex0 d b} (h : (rimGraph d b).Adj x y) :
    fromEnd (reading h)=x ∧ toEnd (reading h)=y := (oriented_exists h).choose_spec

theorem key_reading {x y : Vertex0 d b} (h : (rimGraph d b).Adj x y) : edgeKey (reading h).1=Sym2.mk x y := by
  obtain ⟨p,q⟩ := reading_spec h
  generalize reading h = z at p q ⊢
  obtain ⟨v,k⟩ := z
  cases k
  · exact congrArg₂ Sym2.mk p q
  · exact Sym2.eq_swap.trans (congrArg₂ Sym2.mk p q)

def orientedWalk : {x y : Vertex0 d b} → (rimGraph d b).Walk x y → List (Port d b × Bool)
  | _,_,.nil => []
  | _,_,.cons h w => reading h :: orientedWalk w

theorem keys_walk {x y : Vertex0 d b} (w : (rimGraph d b).Walk x y) :
    ((orientedWalk w).map Prod.fst).map edgeKey = w.edges := by
  induction w with
  | nil => rfl
  | cons h w ih => simp only [orientedWalk,List.map_cons,SimpleGraph.Walk.edges_cons,key_reading,ih]

def occ {α : Type*} (f : Vertex0 d b → α) (a : Port d b × Bool) : CurvedJ3.PairedCaps.Occ α :=
  ⟨!b,f (fromEnd a),f (toEnd a)⟩

private theorem support_first {x y : Vertex0 d b} (w : (rimGraph d b).Walk x y) :
    w.support=x::w.support.tail := by cases w <;> rfl

theorem record_line {α : Type*} (f : Vertex0 d b → α) {x y : Vertex0 d b}
    (w : (rimGraph d b).Walk x y) (t : α) :
    CurvedJ3.PairedCaps.walk (!b) (f x) (w.support.tail.map f) t =
      (orientedWalk w).map (occ f) ++ [⟨!b,f y,t⟩] := by
  induction w with
  | nil => rfl
  | @cons x z y h p ih =>
    change CurvedJ3.PairedCaps.walk (!b) (f x) (p.support.map f) t = _
    conv_lhs => rw [support_first p]
    simp only [List.map_cons,CurvedJ3.PairedCaps.walk,orientedWalk,List.cons_append,occ,
      (reading_spec h).1,(reading_spec h).2]
    exact congrArg (List.cons _) ih

theorem cyclic_order {α : Type*} (f : Vertex0 d b → α) {x : Vertex0 d b}
    (w : (rimGraph d b).Walk x x) (cy : w.IsCycle) :
    ((orientedWalk w).map (occ f)).Perm (CurvedJ3.PairedCaps.cycle (!b) (w.support.tail.map f)) := by
  cases w with
  | nil => exact (cy.ne_nil rfl).elim
  | @cons x z _ h w =>
    change (_ :: _).Perm (CurvedJ3.PairedCaps.cycle (!b) (w.support.map f))
    conv_rhs => rw [support_first w]
    simp only [List.map_cons,CurvedJ3.PairedCaps.cycle,record_line]
    have read : occ f (reading h) = ⟨!b,f x,f z⟩ := by simp only [occ,(reading_spec h).1,(reading_spec h).2]
    rw [read]
    exact List.perm_append_comm (l₁ := [⟨!b,f x,f z⟩]) (l₂ := (orientedWalk w).map (occ f))

theorem true_edge_in_tour (full : (⋃ z : Port d b, fullClosed z)=rim d b) {x : Vertex0 d b}
    (w : (rimGraph d b).Walk x x) (cy : w.IsCycle) (allv : w.toSubgraph.verts=univ)
    (z : Port d b) : edgeKey z ∈ w.edges := by
  let g := rimGraph d b
  letI : Fintype (Vertex0 d b) := (refined_finite full).fintype
  have hs : src z ∈ w.support := w.mem_verts_toSubgraph.mp (allv.ge (mem_univ _))
  have nc := cy.ncard_neighborSet_toSubgraph_eq_two hs
  have gc : (g.neighborSet (src z)).ncard=2 := by
    obtain ⟨a,c,ne,eq⟩ := two_neighbors full (src z)
    rw [eq,Set.ncard_pair ne]
  have nn := Set.eq_of_subset_of_ncard_le (w.toSubgraph.neighborSet_subset (src z)) (gc.trans nc.symm).le
  exact SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp (nn.ge
    (show (rimGraph d b).Adj (src z) (dst z) from ⟨z,Or.inl ⟨rfl,rfl⟩⟩))

structure Layout (d : System D) (b : Bool) where
  vertices : List (Vertex0 d b)
  ports : List (Port d b × Bool)
  once_vertices : vertices.Nodup
  all_vertices : ∀ x, x∈vertices
  once_ports : (ports.map Prod.fst).Nodup
  all_ports : ∀ v, v∈ports.map Prod.fst
  ordered : ∀ {α : Type} (f : Vertex0 d b → α),
    (ports.map (occ f)).Perm (CurvedJ3.PairedCaps.cycle (!b) (vertices.map f))

theorem layout_exists (full : (⋃ z : Port d b, fullClosed z)=rim d b) : Nonempty (Layout d b) := by
  let x := src (covered_has_ports full).some
  obtain ⟨w,cy,h⟩ := actual_tour full x
  refine ⟨⟨w.support.tail,orientedWalk w,cy.support_nodup,?_,?_,?_,fun f => cyclic_order f w cy⟩⟩
  · intro v
    have inw := w.mem_verts_toSubgraph.mp (h.ge (mem_univ v))
    cases w with
    | nil => exact (cy.ne_nil rfl).elim
    | cons ha w =>
      rcases List.mem_cons.mp inw with rfl|hh
      · exact w.end_mem_support
      · exact hh
  · exact List.Nodup.of_map edgeKey ((keys_walk w).symm ▸ cy.isTrail.edges_nodup)
  · intro v
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp ((keys_walk w).symm ▸ true_edge_in_tour full w cy h v)
    exact edgeKey_injective eq ▸ hu

#print axioms true_edge_in_tour
#print axioms layout_exists
end RegularJordan.ActualSlots.Cap

-- API: ActualCapMatching.lean



/-! # Honest cyclic cap data and the pairing of the actual geometric bands

The order on each cap is the unique rim circuit, up to the arbitrary choice
of direction and starting point. Its edges are reindexed by the physical
bands and the two actual ends, not by a guessed multiset of color pairs.
The source cap has physical tag false but the numeric interface calls it true.
-/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function
open CurvedJ3.PairedCaps
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {b : Bool}

def orientation (A : Layout d b) (v : Port d b) : Bool :=
  (List.mem_map.mp (A.all_ports v)).choose.2
theorem oriented_member (A : Layout d b) (v : Port d b) :
    (v,orientation A v)∈A.ports := by
  let z := (List.mem_map.mp (A.all_ports v)).choose
  have spec : z∈A.ports ∧ z.1=v := (List.mem_map.mp (A.all_ports v)).choose_spec
  rw [show (v,orientation A v)=z from Prod.ext spec.2.symm rfl]
  exact spec.1

theorem oriented_unique (A : Layout d b) {z : Port d b × Bool} (h : z∈A.ports) :
    orientation A z.1 = z.2 := by
  have hz : (z.1,orientation A z.1)=z := List.inj_on_of_nodup_map A.once_ports (oriented_member A z.1) h rfl
  have e := congrArg (fun k : Port d b × Bool => k.2) hz
  exact e

abbrev Complete (d : System D) := ∀ b, (⋃ z : Port d b, fullClosed z)=rim d b

def entries (A : ∀ k, Layout d k) (b : Bool) := (A b).ports.map (fun z => z.1.1)
theorem entries_nd (A : ∀ k, Layout d k) (b : Bool) : (entries A b).Nodup := by
  let f : Port d b → CapPort.End d := Subtype.val
  have e : entries A b = ((A b).ports.map Prod.fst).map f := by
    rw [List.map_map]
    rfl
  rw [e]
  exact (A b).once_ports.map (show Injective f from Subtype.val_injective)

theorem mem_entries (A : ∀ k, Layout d k) (v : CapPort.End d) (b : Bool) :
    v∈entries A b ↔ CapPort.tag v=b := by
  constructor
  · rintro hn
    obtain ⟨z,_,e⟩ := List.mem_map.mp hn
    exact e ▸ z.1.2
  · intro h
    let w : Port d b := ⟨v,h⟩
    exact List.mem_map.mpr ⟨(w,orientation (A b) w),oriented_member (A b) _,rfl⟩

def encoded (C : Complete d) (A : ∀ k, Layout d k) (v : CapPort.End d) : Occ (Color d) :=
  let t := CapPort.tag v
  let p : Port d t := ⟨v,rfl⟩
  occ (vertexColor (C t)) (p,orientation (A t) p)

theorem encoded_read (C : Complete d) (A : ∀ k, Layout d k) (z : Port d b × Bool) (h : z∈(A b).ports) :
    encoded C A z.1.1 = occ (vertexColor (C b)) z := by
  obtain ⟨⟨v,hv⟩,e⟩ := z
  subst b
  have eq := oriented_unique (A (CapPort.tag v)) h
  change occ _ (_,orientation _ _) = _
  rw [eq]

def shades (C : Complete d) (A : ∀ k, Layout d k) (b : Bool) :=
  (A b).vertices.map (vertexColor (C b))

theorem encoded_cycle (C : Complete d) (A : ∀ k, Layout d k) (b : Bool) :
    ((entries A b).map (encoded C A)).Perm (cycle (!b) (shades C A b)) := by
  have h : (entries A b).map (encoded C A) = (A b).ports.map (occ (vertexColor (C b))) := by
    rw [entries,List.map_map]
    exact List.map_congr_left (fun z hz => encoded_read C A z hz)
  rw [h]
  exact (A b).ordered _

def bandList (d : System D) : List (Band d) := by
  letI := Fintype.ofFinite (Band d)
  exact Finset.univ.toList

theorem bands_nd (d : System D) : (bandList d).Nodup := Finset.nodup_toList _
theorem band_in_list (v : Band d) : v∈bandList d := by
  letI := Fintype.ofFinite (Band d)
  exact Finset.mem_toList.mpr (Finset.mem_univ v)

def allEnds (l : List (Band d)) := l.flatMap (fun v => [(v,false),(v,true)])
theorem allEnds_nd {l : List (Band d)} (h : l.Nodup) : (allEnds l).Nodup :=
  h.product (show ([false,true] : List Bool).Nodup by decide)

theorem allEnds_perm (A : ∀ k, Layout d k) :
    (allEnds (bandList d)).Perm (entries A false ++ entries A true) := by
  have disj : List.Disjoint (entries A false) (entries A true) := by
    intro v hl hr
    have zero := (mem_entries A v false).mp hl
    have one := (mem_entries A v true).mp hr
    exact Bool.noConfusion (zero.symm.trans one)
  apply (List.perm_ext_iff_of_nodup (allEnds_nd (bands_nd d)) ((entries_nd A false).append (entries_nd A true) disj)).mpr
  intro v
  constructor
  · intro _
    cases h : CapPort.tag v
    · exact List.mem_append_left _ ((mem_entries A v false).mpr h)
    · exact List.mem_append_right _ ((mem_entries A v true).mpr h)
  · intro _
    rcases v with ⟨B,k⟩
    apply List.mem_flatMap.mpr
    exact ⟨B,band_in_list B,by cases k <;> simp⟩

def readingPair (C : Complete d) (A : ∀ k, Layout d k) (B : Band d) :=
  (encoded C A (B,false),encoded C A (B,true))

def pairs (C : Complete d) (A : ∀ k, Layout d k) := (bandList d).map (readingPair C A)

theorem pair_read (C : Complete d) (A : ∀ k, Layout d k) (l : List (Band d)) :
    occurrences (l.map (readingPair C A)) = (allEnds l).map (encoded C A) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    exact congrArg (fun q => encoded C A (a,false) :: encoded C A (a,true) :: q) ih

theorem reading_sides (C : Complete d) (A : ∀ k, Layout d k) (v : CapPort.End d) :
    agrees (encoded C A v) ⟨!(CapPort.tag v),gapColor (neighboringGap v false),gapColor (neighboringGap v true)⟩ := by
  let p : Port d (CapPort.tag v) := ⟨v,rfl⟩
  have s : vertexColor (C _) (src p) = gapColor (neighboringGap v false) :=
    neighboring_vertex (C _) (p,false)
  have t : vertexColor (C _) (dst p) = gapColor (neighboringGap v true) :=
    neighboring_vertex (C _) (p,true)
  change agrees (occ _ (p,orientation _ p)) _
  cases e : orientation (A (CapPort.tag v)) p
  · exact Or.inl ⟨s,t⟩
  · exact Or.inr ⟨t,s⟩

theorem agree_pair (C : Complete d) (A : ∀ k, Layout d k) (B : Band d) :
    agrees (readingPair C A B).1 (readingPair C A B).2 := by
  have p := reading_sides C A (B,false)
  have q := reading_sides C A (B,true)
  have s := band_side_color B false
  have t := band_side_color B true
  change agrees (encoded C A (B,false)) (encoded C A (B,true))
  unfold agrees at *
  dsimp only at p q
  rcases p with ⟨p,r⟩|⟨p,r⟩ <;> rcases q with ⟨q,u⟩|⟨q,u⟩ <;> grind

/-- The complete real cyclic pairing required by the finite port test,
not an additional certificate hypothesis. -/
theorem actual_matches (C : Complete d) (A : ∀ k, Layout d k) :
    Matches (shades C A false) (shades C A true) (pairs C A) := by
  constructor
  · rw [pairs,pair_read]
    have perm := (allEnds_perm A).map (encoded C A)
    rw [List.map_append] at perm
    exact perm.trans ((encoded_cycle C A false).append (encoded_cycle C A true))
  · intro p h
    obtain ⟨B,_,rfl⟩ := List.mem_map.mp h
    exact agree_pair C A B

theorem exists_actual_matches (C : Complete d) :
    ∃ A : ∀ k, Layout d k, Matches (shades C A false) (shades C A true) (pairs C A) :=
  ⟨fun k => (layout_exists (C k)).some,actual_matches _ _⟩

#print axioms actual_matches
#print axioms exists_actual_matches
end RegularJordan.ActualSlots.Cap

-- API: ActualCapAccounting.lean


/-! Read the true component, numerical gap counts and the zero-cross
hypothesis back from the two certified cyclic lists. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function
open CurvedJ3.PairedCaps
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {b : Bool}

theorem shade_present (C : Complete d) (A : ∀ k, Layout d k) (p : Pieces d) (b : Bool) :
    component p ∈ shades C A b ↔ Nonempty (Gaps p b) := by
  constructor
  · intro h
    obtain ⟨x,_,eq⟩ := List.mem_map.mp h
    let y : Vertices p b := ⟨x.1,x.2,(tip_component (C b) x p).mpr eq⟩
    exact ⟨(gapVertices p (C b)).symm y⟩
  · rintro ⟨g⟩
    let y := gapVertices p (C b) g
    let x : Vertex0 d b := ⟨y.1,y.2.1⟩
    exact List.mem_map.mpr ⟨x,(A b).all_vertices x,(tip_component (C b) x p).mp y.2.2⟩

theorem actual_mixed_color (C : Complete d) (A : ∀ k, Layout d k) (p : Pieces d)
    (hs : Nonempty (Gaps p false)) (ht : Nonempty (Gaps p true)) :
    ∃ k∈shades C A false, k∈shades C A true :=
  ⟨component p,(shade_present C A p false).mpr hs,(shade_present C A p true).mpr ht⟩

private theorem count_enum {ι : Type*} (l : List ι) (hn : l.Nodup) (ha : ∀ x, x∈l)
    (P : ι → Prop) [DecidablePred P] :
    l.countP (fun x => decide (P x)) = Nat.card {x // P x} := by
  classical
  let Q := (l.filter (fun x => decide (P x))).toFinset
  have eq (x : ι) : x∈Q ↔ P x := by simp [Q,ha]
  let equiv : ↥Q ≃ {x // P x} := ⟨fun x => ⟨x.1,(eq x.1).mp x.2⟩,
    fun x => ⟨x.1,(eq x.1).mpr x.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [← Nat.card_congr equiv,Nat.card_eq_fintype_card,Fintype.card_coe,List.countP_eq_length_filter]
  exact (List.toFinset_card_of_nodup (hn.filter _)).symm

def selectedVertices (C : Complete d) (p : Pieces d) (b : Bool) :
    {x : Vertex0 d b // vertexColor (C b) x=component p} ≃ Vertices p b where
  toFun x := ⟨x.1.1,x.1.2,(tip_component (C b) x.1 p).mpr x.2⟩
  invFun x := ⟨⟨x.1,x.2.1⟩,(tip_component (C b) ⟨x.1,x.2.1⟩ p).mp x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem counted_map {α β : Type*} [DecidableEq β] (f : α→β) (y : β) (l : List α) :
    gapCount y (l.map f) = l.countP (fun x => decide (f x=y)) := by
  simp only [gapCount,List.countP_map,Function.comp_def,id_eq]

/-- This is a cardinal of actual complementary arcs, not of all original
cap points satisfying the same component color. -/
theorem count_shades (C : Complete d) (A : ∀ k, Layout d k) (p : Pieces d) (b : Bool) :
    gapCount (component p) (shades C A b) = Nat.card (Gaps p b) := by
  rw [shades,counted_map,count_enum (A b).vertices (A b).once_vertices (A b).all_vertices
    (fun x => vertexColor (C b) x=component p)]
  exact Nat.card_congr ((selectedVertices C p b).trans (gapVertices p (C b)).symm)

def siteLabel (C : Complete d) (m : Bool → Finset Plane) (b : Bool) (v : Vertex0 d b) : Color d × Bool :=
  (vertexColor (C b) v,decide (v.1∈m b))

def tagged (C : Complete d) (A : ∀ k, Layout d k) (m : Bool → Finset Plane) (b : Bool) :=
  (A b).vertices.map (siteLabel C m b)

def taggedFiber (C : Complete d) (m : Bool → Finset Plane) (p : Pieces d) (b bit : Bool) :
    {x : Vertex0 d b // siteLabel C m b x=(component p,bit)} ≃
      {x : Vertices p b // decide (x.1∈m b)=bit} where
  toFun x := ⟨⟨x.1.1,x.1.2,(tip_component (C b) x.1 p).mpr (congrArg Prod.fst x.2)⟩,congrArg Prod.snd x.2⟩
  invFun x := ⟨⟨x.1.1,x.1.2.1⟩,Prod.ext ((tip_component (C b) _ p).mp x.1.2.2) x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem tagged_count (C : Complete d) (A : ∀ k, Layout d k) (m : Bool → Finset Plane)
    (p : Pieces d) (b bit : Bool) :
    (tagged C A m b).count (component p,bit) = Nat.card {x : Vertices p b // decide (x.1∈m b)=bit} := by
  classical
  let v := component p
  have test (x : Vertex0 d b) :
      (siteLabel C m b x == (v,bit)) = decide (siteLabel C m b x=(v,bit)) := by
    by_cases eq : siteLabel C m b x=(v,bit) <;> simp [eq]
  rw [tagged,List.count_eq_countP,List.countP_map]
  change (A b).vertices.countP (fun x => siteLabel C m b x == (v,bit))=_
  simp_rw [test]
  rw [count_enum (A b).vertices (A b).once_vertices (A b).all_vertices (fun x => siteLabel C m b x=(v,bit))]
  exact Nat.card_congr (taggedFiber C m p b bit)

private theorem cross_member {α ι : Type*} (read : ι → Occ α × Occ α) (l : List ι)
    {x : ι} (mem : x∈l) (cross : (read x).1.cap ≠ (read x).2.cap) :
    0 < crossNumber (l.map read) := by
  induction l with
  | nil => cases mem
  | cons a l ih =>
    change 0 < (if (read a).1.cap=(read a).2.cap then 0 else 1) + crossNumber (l.map read)
    rcases List.mem_cons.mp mem with eq|m
    · subst a
      simp [cross]
    · have hp := ih m
      omega

/-- Cross number zero in the certified abstract matching means every
physical band returns to its very same tagged cap. -/
theorem uncrossed (C : Complete d) (A : ∀ k, Layout d k) (h : crossNumber (pairs C A)=0) :
    ∀ B : Band d, CapPort.tag (B,false)=CapPort.tag (B,true) := by
  intro B
  by_contra ne
  have diff : (readingPair C A B).1.cap≠(readingPair C A B).2.cap := by
    change Bool.not (CapPort.tag (B,false)) ≠ Bool.not (CapPort.tag (B,true))
    simpa using ne
  have hpos := cross_member (readingPair C A) (bandList d) (band_in_list B) diff
  change 0 < crossNumber (pairs C A) at hpos
  omega

theorem complete_of_sides {m : Bool → Finset Plane} (hm : Retains d m) (h : ∀ b, Sides d m b) :
    Complete d := fun b => full_cover hm (h b)

/-- The rim input is only the actual polygon side coverage, not hypothetical
colors, orders on arbitrary labels, or a matching of such labels. -/
theorem matched_from_sides {m : Bool → Finset Plane} (hm : Retains d m) (h : ∀ b, Sides d m b) :
    let C := complete_of_sides hm h
    ∃ A : ∀ b, Layout d b, Matches (shades C A false) (shades C A true) (pairs C A) :=
  exists_actual_matches _

#print axioms matched_from_sides
#print axioms actual_mixed_color
#print axioms tagged_count
#print axioms count_shades
#print axioms uncrossed
end RegularJordan.ActualSlots.Cap

-- API: ActualCapPointed.lean



/-! # A true-tip-starting, position-sensitive reading of the actual rim

The outgoing physical port belongs to precisely this index, before any
canonical rotation or reversal is performed. The next index is its actual
other endpoint, including the last-to-first adjacency. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function
open CurvedJ3.PairedCaps
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {b : Bool}

theorem from_path {x y : Vertex0 d b} (w : (rimGraph d b).Walk x y) :
    (orientedWalk w).map fromEnd = w.support.dropLast := by
  induction w with
  | nil => rfl
  | cons h w ih =>
    rw [orientedWalk,List.map_cons,(reading_spec h).1,ih,SimpleGraph.Walk.support_cons,
      List.dropLast_cons_of_ne_nil w.support_ne_nil]

theorem to_path {x y : Vertex0 d b} (w : (rimGraph d b).Walk x y) :
    (orientedWalk w).map toEnd=w.support.tail := by
  induction w with
  | nil => rfl
  | cons h w ih =>
    rw [orientedWalk,List.map_cons,(reading_spec h).2,ih]
    exact w.cons_tail_support

theorem turn_path {x : Vertex0 d b} (w : (rimGraph d b).Walk x x) :
    w.support.tail=w.support.dropLast.rotate 1 := by
  cases w with
  | nil => rfl
  | @cons x z _ h w =>
    change w.support = (x :: w.support).dropLast.rotate 1
    rw [List.dropLast_cons_of_ne_nil w.support_ne_nil,List.rotate_cons_succ,List.rotate_zero]
    exact w.dropLast_support_concat.symm

private theorem zip_walk {α : Type*} (b : Bool) (x y : α) (l : List α) :
    walk b x l y = List.zipWith (fun x z => (⟨b,x,z⟩ : Occ α)) (x::l) (l++[y]) := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons ⟨b,x,a⟩) (ih a)

theorem zip_cycle {α : Type*} (b : Bool) (l : List α) :
    cycle b l=List.zipWith (fun x z => (⟨b,x,z⟩ : Occ α)) l (l.rotate 1) := by
  cases l with
  | nil => rfl
  | cons x t =>
    rw [List.rotate_cons_succ,List.rotate_zero]
    exact zip_walk b x x t

theorem slots_determined {α : Type*} (f : Vertex0 d b→α) (l : List (Port d b × Bool)) :
    List.zipWith (fun x y => (⟨!b,x,y⟩ : Occ α)) ((l.map fromEnd).map f) ((l.map toEnd).map f) = l.map (occ f) := by
  induction l with
  | nil => rfl
  | cons z l ih => exact congrArg (List.cons (occ f z)) ih

structure PointedLayout (d : System D) (b : Bool) (x : Vertex0 d b) extends Layout d b where
  first : vertices.head?=some x
  sources : ports.map fromEnd=vertices
  targets : ports.map toEnd=vertices.rotate 1

theorem reading_exact {x : Vertex0 d b} (A : PointedLayout d b x) {α : Type*} (f : Vertex0 d b→α) :
    A.ports.map (occ f) = cycle (!b) (A.vertices.map f) := by
  rw [← slots_determined f A.ports,A.sources,A.targets,zip_cycle,List.map_rotate]

theorem pointed_exists (full : (⋃ z : Port d b, fullClosed z)=rim d b) (x : Vertex0 d b) :
    Nonempty (PointedLayout d b x) := by
  obtain ⟨w,cy,h⟩ := actual_tour full x
  let L := orientedWalk w
  let V := w.support.dropLast
  have srcs : L.map fromEnd=V := from_path w
  have dests : L.map toEnd=V.rotate 1 := (to_path w).trans (turn_path w)
  have f : V.head?=some x := by
    cases w with
    | nil => exact (cy.ne_nil rfl).elim
    | cons h p =>
      unfold V
      rw [SimpleGraph.Walk.support_cons,List.dropLast_cons_of_ne_nil p.support_ne_nil]
      rfl
  have allV (v : Vertex0 d b) : v∈V := by
    apply w.tail_support_perm_dropLast_support.mem_iff.mp
    have hv := w.mem_verts_toSubgraph.mp (h.ge (mem_univ v))
    cases w with
    | nil => exact (cy.ne_nil rfl).elim
    | cons hp u =>
      rcases List.mem_cons.mp hv with rfl|hv
      · exact u.end_mem_support
      · exact hv
  refine ⟨⟨⟨V,L,cy.nodup_dropLast_support,allV,?_,?_,?_⟩,f,srcs,dests⟩⟩
  · exact List.Nodup.of_map edgeKey ((keys_walk w).symm ▸ cy.isTrail.edges_nodup)
  · intro v
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp ((keys_walk w).symm ▸ true_edge_in_tour full w cy h v)
    exact edgeKey_injective eq ▸ hu
  · intro α color
    apply List.Perm.of_eq
    rw [← slots_determined color L,srcs,dests,zip_cycle,List.map_rotate]

/-- One-to-one physical interval numbers. Neither the color nor the
underlying isometry distinguishes the index; the true tagged port does. -/
def portNumbering (A : Layout d b) : Fin A.ports.length ≃ Port d b := by
  let m := A.ports.map Prod.fst
  have me : m.length=A.ports.length := by simp [m]
  let q : Fin A.ports.length → Port d b := fun i => m.get (Fin.cast me.symm i)
  apply Equiv.ofBijective q
  constructor
  · intro i j eq
    have h := A.once_ports.injective_get eq
    have hh := congrArg (fun k : Fin m.length => k.val) h
    exact Fin.ext hh
  · intro v
    obtain ⟨j,eq⟩ := List.mem_iff_get.mp (A.all_ports v)
    exact ⟨Fin.cast me j,by simpa [q,m] using eq⟩

theorem numbered_get (A : Layout d b) (j : Fin A.ports.length) : portNumbering A j = (A.ports.get j).1 := by
  change (A.ports.map Prod.fst).get _ = _
  simp

#print axioms pointed_exists
#print axioms reading_exact
#print axioms portNumbering
end RegularJordan.ActualSlots.Cap
