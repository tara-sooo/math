import RegularJordan.ActualHorizontalRegionGeometry
/-! The region quotient of the actual retained plane mesh is exactly the bipartite incidence level. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.HLevel
open Set Function CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Horizontal Incidence
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}
variable (p : Pieces d) (b : Bool) (extra : Finset Plane)

def witness (v : Vert p b extra) : Pieces d :=
  ((in_level p b _).mp (coordinates p b extra v).2.2).choose
theorem witness_spec (v : Vert p b extra) :
    linked p (witness p b extra v) ∧ point p b extra v∈placed d b (witness p b extra v) :=
  ((in_level p b _).mp (coordinates p b extra v).2.2).choose_spec

def value (v : Vert p b extra) : Graph.Level p b :=
  ⟨Graph.reg d b (witness p b extra v),⟨witness p b extra v,(witness_spec p b extra v).1⟩,rfl⟩

theorem value_at {v : Vert p b extra} {q : Pieces d} (h : point p b extra v∈placed d b q) :
    (value p b extra v).1=Graph.reg d b q :=
  touching b (witness_spec p b extra v).2 h

theorem value_end (e : Edge p b extra) :
    value p b extra (start p b extra e)=value p b extra (stop p b extra e) := by
  let G := shape b extra (d:=d)
  obtain ⟨x,hx⟩ := (Alpha.arc_upstream (G.edge e.1)).isConnected_diff.nonempty
  obtain ⟨q,_,hq⟩ := (in_level p b x).mp (e.property hx.1)
  have all := (tile_slot G (fm d b extra) (sitesM d b extra) (endsM d b extra) q).on_open e.1 hx hq
  exact Subtype.ext ((value_at p b extra ((start_pos p b extra e) ▸ all (Alpha.arc_start_mem _))).trans
    (value_at p b extra ((stop_pos p b extra e) ▸ all (Alpha.arc_finish_mem _))).symm)

theorem value_iff (u v : Vert p b extra) :
    value p b extra u=value p b extra v ↔ vcls p b extra u=vcls p b extra v := by
  constructor
  · intro e
    have ru := in_region b _ (witness_spec p b extra u).2
    have rv := in_region b _ (witness_spec p b extra v).2
    have hr : Graph.reg d b (witness p b extra u)=Graph.reg d b (witness p b extra v) :=
      congrArg (fun z : Graph.Level p b => z.val) e
    exact region_class p b extra (witness_spec p b extra u).1 ru ((Set.ext_iff.mp hr _).mpr rv)
  · intro ce
    obtain ⟨walk⟩ := cls_eq.mp ce
    induction walk with
    | nil => rfl
    | forward e path ih => exact (ih path.same).trans (value_end p b extra e)
    | back e path ih => exact (ih path.same).trans (value_end p b extra e).symm

theorem value_onto : Surjective (value p b extra) := by
  rintro ⟨_,⟨q,link⟩,rfl⟩
  obtain ⟨x,hx⟩ := slot_nonempty b q
  let G := shape b extra (d:=d)
  obtain ⟨e,_,sub⟩ := tile_slot G (fm d b extra) (sitesM d b extra) (endsM d b extra) q x hx
  let localEdge : Edge p b extra := ⟨e,fun y hy => (in_level p b y).mpr ⟨q,link,sub hy⟩⟩
  refine ⟨start p b extra localEdge,Subtype.ext (value_at p b extra ?_)⟩
  rw [start_pos]
  exact sub (Alpha.arc_start_mem _)

def regionEquiv : HComp p b extra ≃ Graph.Level p b := by
  let f : HComp p b extra → Graph.Level p b := Quotient.lift (value p b extra)
    (fun u v h => (value_iff p b extra u v).mpr (cls_eq.mpr h))
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro c e
    refine Quotient.inductionOn₂ c e (fun u v h => (value_iff p b extra u v).mp h)
  · intro z
    obtain ⟨u,hu⟩ := value_onto p b extra z
    exact ⟨vcls p b extra u,hu⟩

#print axioms regionEquiv
end RegularJordan.ActualSlots.HLevel
