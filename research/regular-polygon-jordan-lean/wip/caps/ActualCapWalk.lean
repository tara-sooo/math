import RegularJordan.ActualCapCycle
import CurvedJ3.PairedCaps

/-! Read the physical rim circuit as a cyclic list of actual vertices and
a permutation of the true band ends, with position-sensitive orientation. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {b : Bool}

def edgeKey (v : Port d b) : Sym2 (Vertex0 d b) := Sym2.mk (src v,dst v)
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

theorem key_reading {x y : Vertex0 d b} (h : (rimGraph d b).Adj x y) : edgeKey (reading h).1=Sym2.mk (x,y) := by
  obtain ⟨p,q⟩ := reading_spec h
  generalize reading h = z at p q ⊢
  obtain ⟨v,k⟩ := z
  cases k
  · exact congrArg Sym2.mk (Prod.ext p q)
  · exact Sym2.eq_swap.trans (congrArg Sym2.mk (Prod.ext p q))

def orientedWalk : {x y : Vertex0 d b} → (rimGraph d b).Walk x y → List (Port d b × Bool)
  | _,_,.nil => []
  | _,_,.cons h w => reading h :: orientedWalk w

theorem keys_walk {x y : Vertex0 d b} (w : (rimGraph d b).Walk x y) :
    ((orientedWalk w).map Prod.fst).map edgeKey = w.edges := by
  induction w with
  | nil => rfl
  | cons h w ih => simp only [orientedWalk,List.map_cons,SimpleGraph.Walk.edges_cons,key_reading,ih]

def occ {α : Type*} (f : Vertex0 d b → α) (a : Port d b × Bool) : CurvedJ3.PairedCaps.Occ α :=
  ⟨b,f (fromEnd a),f (toEnd a)⟩

private theorem support_first {x y : Vertex0 d b} (w : (rimGraph d b).Walk x y) :
    w.support=x::w.support.tail := by cases w <;> rfl

theorem record_line {α : Type*} (f : Vertex0 d b → α) {x y : Vertex0 d b}
    (w : (rimGraph d b).Walk x y) (t : α) :
    CurvedJ3.PairedCaps.walk b (f x) (w.support.tail.map f) t =
      (orientedWalk w).map (occ f) ++ [⟨b,f y,t⟩] := by
  induction w with
  | nil => rfl
  | @cons x z y h p ih =>
    change CurvedJ3.PairedCaps.walk b (f x) (p.support.map f) t = _
    conv_lhs => rw [support_first p]
    simp only [List.map_cons,CurvedJ3.PairedCaps.walk,orientedWalk,List.cons_append,occ,
      (reading_spec h).1,(reading_spec h).2]
    exact congrArg (List.cons _) ih

theorem cyclic_order {α : Type*} (f : Vertex0 d b → α) {x : Vertex0 d b}
    (w : (rimGraph d b).Walk x x) (cy : w.IsCycle) :
    ((orientedWalk w).map (occ f)).Perm (CurvedJ3.PairedCaps.cycle b (w.support.tail.map f)) := by
  cases w with
  | nil => exact (cy.ne_nil rfl).elim
  | @cons x z _ h w =>
    change (_ :: _).Perm (CurvedJ3.PairedCaps.cycle b (w.support.map f))
    conv_rhs => rw [support_first w]
    simp only [List.map_cons,CurvedJ3.PairedCaps.cycle,record_line]
    change ((occ f (reading h)) :: (orientedWalk w).map (occ f)).Perm _
    have read : occ f (reading h) = ⟨b,f x,f z⟩ := by simp only [occ,(reading_spec h).1,(reading_spec h).2]
    rw [read]
    exact List.perm_append_comm (l₁ := [⟨b,f x,f z⟩]) (l₂ := (orientedWalk w).map (occ f))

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
    (ports.map (occ f)).Perm (CurvedJ3.PairedCaps.cycle b (vertices.map f))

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
