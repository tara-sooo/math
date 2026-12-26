import RegularJordan.ActualCapSideOrder
import Mathlib.Combinatorics.SimpleGraph.Matching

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
  have eq : K i=K j := by
    induction path with
    | refl => rfl
    | tail _ h ih => exact ih.trans (same _ _ h)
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
