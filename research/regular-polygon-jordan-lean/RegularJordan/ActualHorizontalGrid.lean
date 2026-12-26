import CurvedJ3.RealStarArms
import RegularJordan.PolyAnchoredCuts

/-! The three actual host curves have one joint subdivision. Every closed arc
in their union whose endpoints are kept is a union of *these same edges*.
Thus a rectangle or a removed middle does not introduce overlaps or fresh
oriented copies of a physical edge. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.Horizontal
open Set CurvedDudeney RegularPolygonJordan.Physical RegularPolygonJordan.Straight
open scoped Classical
variable {E F : Type*} {S T M : Set Plane}

structure Mesh (S M : Set Plane) (E : Type*) where
  edge : E → Arc
  sub : ∀ i,(edge i).carrier ⊆ S
  cover : ∀ x∈S,∃ i,x∈(edge i).carrier
  sep : ∀ i j,i≠j → Disjoint (Beta.arcOpen (edge i)) (edge j).carrier
  free : ∀ i,Disjoint (Beta.arcOpen (edge i)) M
  ends : ∀ i,(edge i).start∈M ∧ (edge i).finish∈M

def Mesh.join (A : Mesh S M E) (B : Mesh T M F) (seams : S ∩ T ⊆ M) : Mesh (S∪T) M (E⊕F) where
  edge := Sum.elim A.edge B.edge
  sub := fun i => by cases i with
    | inl u => exact (A.sub u).trans subset_union_left
    | inr u => exact (B.sub u).trans subset_union_right
  cover := fun x hx => by
    rcases hx with h|h
    · obtain ⟨u,hu⟩ := A.cover x h; exact ⟨.inl u,hu⟩
    · obtain ⟨v,hv⟩ := B.cover x h; exact ⟨.inr v,hv⟩
  sep := fun i j hij => by
    cases i with
    | inl u =>
      cases j with
      | inl v => exact A.sep u v (fun eq => hij (congrArg Sum.inl eq))
      | inr v => exact disjoint_left.mpr fun _ hu hv =>
          disjoint_left.mp (A.free u) hu (seams ⟨A.sub u hu.1,B.sub v hv⟩)
    | inr u =>
      cases j with
      | inl v => exact disjoint_left.mpr fun _ hu hv =>
          disjoint_left.mp (B.free u) hu (seams ⟨A.sub v hv,B.sub u hu.1⟩)
      | inr v => exact B.sep u v (fun eq => hij (congrArg Sum.inr eq))
  free := fun i => by cases i with | inl u => exact A.free u | inr u => exact B.free u
  ends := fun i => by cases i with | inl u => exact A.ends u | inr u => exact B.ends u

theorem arc_mesh (a : Arc) (M : Set Plane) (h : M.Finite) (l : a.start∈M) (r : a.finish∈M) :
    ∃ n, Nonempty (Mesh a.carrier M (Fin n)) := by
  obtain ⟨n,e,hs,hc,hd,hf,he⟩ := Delta.marked_arc_partition a M h l r
  exact ⟨n,⟨e,hs,hc,hd,hf,he⟩⟩

theorem circle_mesh (hC : IsJordanCurve S) (M : Set Plane) (h : M.Finite) {p q : Plane}
    (hc : p∈S) (hc' : q∈S) (ne : p≠q) (hm : p∈M) (hm' : q∈M) :
    ∃ n, Nonempty (Mesh S M (Fin n)) := by
  obtain ⟨n,e,hs,hv,hd,hf,he⟩ := CurvedJ3.PolyReplace.jordan_partition_with_ends hC M h p q hc hc' ne hm hm'
  exact ⟨n,⟨e,hs,hv,hd,hf,he⟩⟩

theorem Mesh.at_mark (G : Mesh S M E) (e : E) {x : Plane} (hx : x∈(G.edge e).carrier)
    (hm : x∈M) : x=(G.edge e).start ∨ x=(G.edge e).finish := by
  by_contra h
  exact disjoint_left.mp (G.free e) ⟨hx,h⟩ hm

theorem Mesh.open_of_off (G : Mesh S M E) (e : E) {x : Plane} (hx : x∈(G.edge e).carrier)
    (hm : x∉M) : x∈Beta.arcOpen (G.edge e) :=
  ⟨hx,fun he => he.elim (fun eq => hm (eq ▸ (G.ends e).1))
    (fun eq => hm (mem_singleton_iff.mp eq ▸ (G.ends e).2))⟩

/-- An arc avoiding marks inside sits in just one of the real open edges.
If its two endpoints are marked, no strict subarc remains possible. -/
theorem Mesh.recovers [Finite E] (G : Mesh S M E) (a : Arc) (sub : a.carrier ⊆ S)
    (avoid : Disjoint (Beta.arcOpen a) M) (l : a.start∈M) (r : a.finish∈M) :
    ∃ e, a.carrier=(G.edge e).carrier := by
  have one (x : Plane) (hx : x∈Beta.arcOpen a) : ∃! i, x∈(G.edge i).carrier := by
    obtain ⟨e,he⟩ := G.cover x (sub hx.1)
    refine ⟨e,he,fun j hj => ?_⟩
    by_contra ne
    exact disjoint_left.mp (G.sep j e ne) (G.open_of_off j hj (disjoint_left.mp avoid hx)) he
  obtain ⟨e,he⟩ := connected_unique_label (Alpha.arc_upstream a).isConnected_diff
    (fun i => (Alpha.arc_upstream (G.edge i)).isArc.isClosed) one
  have sub' := arc_subset_of_open_subset_closed a (Alpha.arc_upstream (G.edge e)).isArc.isClosed he
  have hs := G.at_mark e (sub' (Alpha.arc_start_mem a)) l
  have ht := G.at_mark e (sub' (Alpha.arc_finish_mem a)) r
  refine ⟨e,?_⟩
  rcases hs with hl|hl <;> rcases ht with hr|hr
  · exact (Alpha.arc_start_ne_finish a (hl.trans hr.symm)).elim
  · exact (Alpha.arc_upstream (G.edge e)).eq_of_subset (by simpa only [hl,hr] using Alpha.arc_upstream a) sub'
  · exact (Alpha.arc_upstream (G.edge e)).reverse.eq_of_subset (by simpa only [hl,hr] using Alpha.arc_upstream a) sub'
  · exact (Alpha.arc_start_ne_finish a (hl.trans hr.symm)).elim

/-- Exact union by (whole) edges from the original, fixed grid. -/
def Tiled (G : Mesh S M E) (Z : Set Plane) := ∀ x∈Z,∃ e,x∈(G.edge e).carrier ∧ (G.edge e).carrier⊆Z

theorem Mesh.tiles_mesh [Finite E] (G : Mesh S M E) (H : Mesh T M F) (sub : T ⊆ S) : Tiled G T := by
  intro x hx
  obtain ⟨f,hf⟩ := H.cover x hx
  obtain ⟨e,eq⟩ := G.recovers (H.edge f) ((H.sub f).trans sub) (H.free f) (H.ends f).1 (H.ends f).2
  exact ⟨e,eq ▸ hf,eq ▸ H.sub f⟩

theorem Mesh.tiles_arc [Finite E] (G : Mesh S M E) (hM : M.Finite) (a : Arc) (sub : a.carrier⊆S)
    (l : a.start∈M) (r : a.finish∈M) : Tiled G a.carrier := by
  obtain ⟨_,⟨H⟩⟩ := arc_mesh a M hM l r
  exact G.tiles_mesh H sub

theorem Mesh.tiles_circle [Finite E] (G : Mesh S M E) (hM : M.Finite) {C : Set Plane}
    (hc : IsJordanCurve C) (sub : C ⊆ S) {x y : Plane}
    (hx : x∈C) (hy : y∈C) (ne : x≠y) (hm : x∈M) (hm' : y∈M) : Tiled G C := by
  obtain ⟨_,⟨H⟩⟩ := circle_mesh hc M hM hx hy ne hm hm'
  exact G.tiles_mesh H sub

theorem Tiled.on_open {G : Mesh S M E} {Z : Set Plane} (z : Tiled G Z) (e : E) {x : Plane}
    (h : x∈Beta.arcOpen (G.edge e)) (hz : x∈Z) : (G.edge e).carrier⊆Z := by
  obtain ⟨f,hf,hs⟩ := z x hz
  by_cases eq : e=f
  · exact eq ▸ hs
  · exact (disjoint_left.mp (G.sep e f eq) h hf).elim

#print axioms Mesh.recovers
#print axioms Mesh.tiles_arc
#print axioms Mesh.tiles_circle
end RegularJordan.Horizontal
