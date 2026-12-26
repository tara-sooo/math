import RegularJordan.ActualHorizontalEuler
import RegularJordan.ActualIncidenceGraph
import RegularJordan.EmbeddedLevel
import RegularJordan.UncutCircle
import RegularJordan.ActualJordanEuler
import RegularJordan.ActualUncut

-- Section: ActualHorizontalRegionGeometry

/-! Actual horizontal graph components and the genuine physical level
vertices of the vertical slot-incidence graph are equivalent, not merely
of the same cardinality. No assumption of connectedness of the entire
horizontal cut level is imposed. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.HLevel
open Set Function CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Horizontal Incidence
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}
variable (p : Pieces d) (b : Bool) (extra : Finset Plane)

theorem region_formula (q : Pieces d) :
    Graph.reg d b q=ClosedIncidence.region (placed d b) q := by cases b <;> rfl
theorem slot_nonempty (q : Pieces d) : (placed d b q).Nonempty :=
  ((parts d q.1).connected q.2).nonempty.image _
theorem slot_closed (q : Pieces d) : IsClosed (placed d b q) :=
  (put D b q.1).toHomeomorph.isClosedMap _ (support_closed d q)
theorem slot_connected (q : Pieces d) : IsPreconnected (placed d b q) :=
  (support_connected d q).image _ (put D b q.1).continuous.continuousOn

theorem in_region (q : Pieces d) : placed d b q⊆Graph.reg d b q :=
  (region_formula b q).symm ▸ ClosedIncidence.subset_region _ q
theorem touching {q r : Pieces d} {x : Plane} (qx : x∈placed d b q) (rx : x∈placed d b r) :
    Graph.reg d b q=Graph.reg d b r := by
  rw [region_formula,region_formula,←ClosedIncidence.real_component (placed d b) (slot_closed b)
    (slot_connected b) q qx,←ClosedIncidence.real_component (placed d b) (slot_closed b)
    (slot_connected b) r rx]

theorem region_inside {q : Pieces d} (link : linked p q) : Graph.reg d b q⊆level p b := by
  rw [region_formula]
  intro x hx
  obtain ⟨r,path,rx⟩ := ClosedIncidence.mem_region.mp hx
  have ride {j : Pieces d} (h : ClosedIncidence.reach (placed d b) q j) : linked p j := by
    induction h with
    | refl => exact link
    | tail _ h ih =>
      obtain ⟨y,a,c⟩ := h
      exact linked_of_placed ((in_level p b y).mpr ⟨_,ih,a⟩) c
  exact (in_level p b x).mpr ⟨r,ride path,rx⟩

theorem region_connected (q : Pieces d) : IsPreconnected (Graph.reg d b q) := by
  obtain ⟨x,hx⟩ := slot_nonempty b q
  rw [region_formula,←ClosedIncidence.real_component (placed d b) (slot_closed b) (slot_connected b) q hx]
  exact isPreconnected_connectedComponentIn

abbrev HComp := Comp (start p b extra) (stop p b extra)
abbrev vcls := cls (start p b extra) (stop p b extra)
abbrev carrierE (e : Edge p b extra) := ((graph p b extra).edge e).carrier

theorem region_class {q : Pieces d} (link : linked p q) {u v : Vert p b extra}
    (hx : point p b extra u∈Graph.reg d b q) (hy : point p b extra v∈Graph.reg d b q) :
    vcls p b extra u=vcls p b extra v := by
  let g := graph p b extra
  apply EmbeddedLevel.slot_class (point p b extra) (point_injective p b extra) (carrierE p b extra)
      (fun e => (Alpha.arc_upstream (g.edge e)).isArc.isClosed)
      (fun e => (Alpha.arc_upstream (g.edge e)).isArc.isConnected.isPreconnected) _ _
      (region_connected b q) _ hx hy
  · intro w e he
    exact (g.at_mark e he ((coordinates p b extra w).2.1)).imp
      (fun h => point_injective p b extra (h.trans (start_pos p b extra e).symm))
      (fun h => point_injective p b extra (h.trans (stop_pos p b extra e).symm))
  · intro e f ne x ex fx
    by_cases l : x=(g.edge e).start
    · exact ⟨start p b extra e,(start_pos p b extra e).trans l.symm⟩
    by_cases r : x=(g.edge e).finish
    · exact ⟨stop p b extra e,(stop_pos p b extra e).trans r.symm⟩
    · exact (disjoint_left.mp (g.sep e f ne) ⟨ex,fun h => h.elim l r⟩ fx).elim
  · intro x xq
    obtain ⟨e,he⟩ := g.cover x (region_inside p b link xq)
    exact mem_iUnion.mpr ⟨Sum.inr e,he⟩

#print axioms region_class
end RegularJordan.ActualSlots.HLevel

-- Section: ActualHorizontalRegion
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

-- Section: ActualHorizontalRank
/-! Rank on the actual horizontal incidence graph. An unused cylindrical
slot contains its entire true Jordan circle and so forces positive rank
on each level, not just in an unrelated covering graph. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.HLevel
open Set Function CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Horizontal Incidence
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}
variable (p : Pieces d) (b : Bool) (extra : Finset Plane)

noncomputable local instance compFintype : Fintype (HComp p b extra) := Fintype.ofFinite _
def rankSum : ℤ := ∑ c : HComp p b extra,(localRank c:ℤ)

theorem chi_rank :
    chi p b extra=(Nat.card (Graph.Level p b):ℤ)-rankSum p b extra := by
  have hu := horizontal_euler (s:=start p b extra) (t:=stop p b extra)
  change (Nat.card (Vert p b extra):ℤ)-Nat.card (Edge p b extra)=_ 
  rw [hu,Nat.card_congr (regionEquiv p b extra)]; rfl

theorem rank_nonneg : 0≤rankSum p b extra := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)

private theorem whole_circle (w : Graph.Whole p) :
    Schoenflies.IsJordanCurve (placed d b w.1.1) := by
  have eq : placed d b w.1.1=frontier (piece D b w.1.1.1) := by
    change put D b _ '' (parts d w.1.1.1).part w.1.1.2=_
    rw [((parts d _).whole w.2).2 w.1.1.2,put_frontier]
  rw [eq]
  exact Alpha.jordanCurve_iff_upstream.mp (Alpha.jordanPieceTopology _ ((partition D b).jordan _)).2.2.2.2

theorem vertex_edge (v : Vert p b extra) (e : Edge p b extra)
    (h : point p b extra v∈carrierE p b extra e) : v=start p b extra e ∨ v=stop p b extra e :=
  ((graph p b extra).at_mark e h (coordinates p b extra v).2.1).imp
    (fun hv => point_injective p b extra (hv.trans (start_pos p b extra e).symm))
    (fun hv => point_injective p b extra (hv.trans (stop_pos p b extra e).symm))

theorem intersect_end {e f : Edge p b extra} (ne : e≠f) {x : Plane}
    (he : x∈carrierE p b extra e) (hf : x∈carrierE p b extra f) :
    x=point p b extra (start p b extra e) ∨ x=point p b extra (stop p b extra e) := by
  rw [start_pos,stop_pos]
  by_contra both
  exact disjoint_left.mp ((graph p b extra).sep e f ne) ⟨he,both⟩ hf

theorem rank_from_whole (w : Graph.Whole p) : 1≤rankSum p b extra := by
  classical
  let q := w.1.1
  let C := placed d b q
  let G := shape b extra (d:=d)
  let g := graph p b extra
  let S := start p b extra
  let T := stop p b extra
  let pos := point p b extra
  have sub : C⊆level p b := fun y hy => (in_level p b y).mpr ⟨q,w.1.2,hy⟩
  have tiledC (x : Plane) (xc : x∈C) : ∃ e : Edge p b extra,x∈(g.edge e).carrier ∧ (g.edge e).carrier⊆C := by
    obtain ⟨e,hx,all⟩ := tile_slot G (fm d b extra) (sitesM d b extra) (endsM d b extra) q x xc
    exact ⟨⟨e,all.trans sub⟩,hx,all⟩
  obtain ⟨x,xc⟩ := slot_nonempty b q
  obtain ⟨e,_,ec⟩ := tiledC x xc
  let c := vcls p b extra (S e)
  let sl := localS (s:=S) (t:=T) c
  let tr := localT (s:=S) (t:=T) c
  let loc (v : CV c) := pos v.val
  let edge (j : CE c) := (g.edge j.val).carrier
  let est : CE c := ⟨e,rfl⟩
  have atE (v : CV c) (z : CE c) (h : loc v∈edge z) : v=sl z ∨ v=tr z :=
    (vertex_edge p b extra v.1 z.1 h).imp Subtype.ext Subtype.ext
  have contact (e f : CE c) (ne : e≠f) (x : Plane) (he : x∈edge e) (hf : x∈edge f) :
      ∃ v : CV c,loc v=x := by
    rcases intersect_end p b extra (fun h => ne (Subtype.ext h)) he hf with q|q
    · exact ⟨sl e,q.symm⟩
    · exact ⟨tr e,q.symm⟩
  have wholeInside : C⊆⋃ i,EmbeddedLevel.patch loc edge i := by
    intro y hy
    obtain ⟨f,yf,fc⟩ := tiledC y hy
    have eIn : pos (S e)∈C := by
      rw [show pos (S e)=(g.edge e).start from start_pos p b extra e]
      exact ec (Alpha.arc_start_mem _)
    have fIn : pos (S f)∈C := by
      rw [show pos (S f)=(g.edge f).start from start_pos p b extra f]
      exact fc (Alpha.arc_start_mem _)
    have cf : vcls p b extra (S f)=c := region_class p b extra w.1.2 (in_region b q fIn) (in_region b q eIn)
    exact mem_iUnion.mpr ⟨Sum.inr (⟨f,cf⟩ : CE c),yf⟩
  have positive : 0<localRank c := by
    apply UncutCircle.rank_positive loc ((point_injective p b extra).comp Subtype.val_injective) edge
      (fun z => (Alpha.arc_upstream (g.edge z.1)).isArc.isClosed)
      (fun z => (Alpha.arc_upstream (g.edge z.1)).isArc.isConnected.isPreconnected)
      atE contact (local_connected c) (whole_circle p b w) wholeInside est
    · change pos (S e)≠pos (T e)
      rw [show pos (S e)=(g.edge e).start from start_pos p b extra e,
        show pos (T e)=(g.edge e).finish from stop_pos p b extra e]; exact Alpha.arc_start_ne_finish _
    · change Schoenflies.IsArcBetween (g.edge e).carrier (pos (S e)) (pos (T e))
      rw [show pos (S e)=(g.edge e).start from start_pos p b extra e,
        show pos (T e)=(g.edge e).finish from stop_pos p b extra e]; exact Alpha.arc_upstream _
    · exact ec
  have small := Finset.single_le_sum (f:=fun a : HComp p b extra => (localRank a:ℤ))
    (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ c)
  change 1≤∑ a : HComp p b extra,(localRank a : ℤ)
  exact (show (1:ℤ)≤localRank c by exact_mod_cast positive).trans small

#print axioms chi_rank
#print axioms rank_from_whole
end RegularJordan.ActualSlots.HLevel

-- Section: ActualHorizontalBoundCore

/-! A component of the actual trimmed dissection has Euler characteristic
at most one. At equality its vertical incidence multigraph is a tree, and
every *actual* connected horizontal region has cycle rank zero. Mere
classification as a "disk" is not assumed. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.HLevel
open Set CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Incidence
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}
variable (p : Pieces d) (extra : Bool → Finset Plane)

theorem vertical_budget :
    (Nat.card (Graph.Level p false):ℤ)+Nat.card (Graph.Level p true) ≤
      Nat.card (Rect.Selected p)+Nat.card (Graph.Whole p)+1 := by
  classical
  letI := Fintype.ofFinite (Graph.Vertex p)
  letI := Fintype.ofFinite (Graph.Edge p)
  have hh := connected_card (Graph.root p) (Graph.connected p)
  rw [←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,Graph.edge_count] at hh
  change Nat.card (Graph.Level p false ⊕ Graph.Level p true) ≤ _ at hh
  rw [Nat.card_sum] at hh
  exact_mod_cast hh

theorem ranks_when_whole (h : 0<Nat.card (Graph.Whole p)) :
    1≤rankSum p false (extra false) ∧ 1≤rankSum p true (extra true) := by
  obtain ⟨w⟩ := (Nat.card_pos_iff.mp h).1
  exact ⟨rank_from_whole p false (extra false) w,rank_from_whole p true (extra true) w⟩

theorem incidence_bound (one : Nat.card (Graph.Whole p) ≤ 1) :
    (Nat.card (Graph.Edge p):ℤ) - Nat.card (Graph.Vertex p) + 1 ≤
      1-residualChi p extra := by
  have h := PhysicalEuler.incidence_rank (rect := (Nat.card (Rect.Selected p):ℤ)) (chi_rank p false (extra false)) (chi_rank p true (extra true))
    (rank_nonneg p false (extra false)) (rank_nonneg p true (extra true))
    (Nat.cast_nonneg (Nat.card (Graph.Whole p))) (by exact_mod_cast one)
    (fun e => ranks_when_whole p extra (by omega))
  unfold residualChi
  rw [Graph.edge_count]
  change (↑(Nat.card (Rect.Selected p)+Nat.card (Graph.Whole p)):ℤ) -
     Nat.card (Graph.Level p false ⊕ Graph.Level p true)+1≤_
  rw [Nat.card_sum,Nat.cast_add,Nat.cast_add]
  omega

theorem chi_le_one {m : Bool → Finset Plane} {b : Bool} (keep : Retains d m)
    (sides : Cap.Sides d m b) : residualChi p extra ≤ 1 := by
  have one := Cap.at_most_one_whole p keep sides
  have bnd := vertical_budget p
  have ib := incidence_bound p extra one
  change (Nat.card (Graph.Edge p):ℤ) - Nat.card (Graph.Level p false ⊕ Graph.Level p true)+1≤_ at ib
  rw [Graph.edge_count,Nat.card_sum,Nat.cast_add,Nat.cast_add] at ib
  omega

private theorem local_zero (b : Bool) (hr : rankSum p b (extra b)=0) (c : HComp p b (extra b)) : localRank c=0 := by
  classical
  letI : Fintype (HComp p b (extra b)) := Fintype.ofFinite _
  have h := Finset.single_le_sum (f:=fun a : HComp p b (extra b) => (localRank a:ℤ))
    (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ c)
  change (localRank c:ℤ)≤rankSum p b (extra b) at h
  omega

theorem forest_of_euler_one {m : Bool → Finset Plane} {b : Bool} (keep : Retains d m)
    (sides : Cap.Sides d m b) (he : residualChi p extra=1) :
    Nat.card (Graph.Whole p)=0 ∧
    (∀ t,∀ c : HComp p t (extra t),localRank c=0) ∧
    Nat.card (Graph.Edge p)+1=Nat.card (Graph.Vertex p) := by
  have one := Cap.at_most_one_whole p keep sides
  have vb := vertical_budget p
  have hs := chi_rank p false (extra false)
  have ht := chi_rank p true (extra true)
  have s := rank_nonneg p false (extra false)
  have t := rank_nonneg p true (extra true)
  change chi p false (extra false)+chi p true (extra true)-(Nat.card (Rect.Selected p):ℤ)=1 at he
  have none : Nat.card (Graph.Whole p)=0 := by
    by_contra h
    have ⟨_,_⟩ := ranks_when_whole p extra (Nat.pos_of_ne_zero h)
    omega
  refine ⟨none,?_,?_⟩
  · intro t c
    apply local_zero p extra t _ c
    cases t <;> omega
  · change Nat.card (Graph.Edge p)+1=Nat.card (Graph.Level p false ⊕ Graph.Level p true)
    rw [Graph.edge_count,Nat.card_sum]
    omega

/-- With nonnegative actual Euler class, an intact material circle on both
levels consumes enough rank that the connected *vertical* diagram is a
tree. In particular no nontrivial holonomy generator has to be considered
on this branch. -/
theorem whole_nonnegative_forest {m : Bool → Finset Plane} {b : Bool} (keep : Retains d m)
    (sides : Cap.Sides d m b) (nonneg : 0≤residualChi p extra)
    (whole : Nonempty (Graph.Whole p)) :
    Nat.card (Graph.Edge p)<Nat.card (Graph.Vertex p) := by
  have one := Cap.at_most_one_whole p keep sides
  obtain ⟨ls,lt⟩ := ranks_when_whole p extra (Nat.card_pos_iff.mpr ⟨whole,inferInstance⟩)
  have hs := chi_rank p false (extra false)
  have ht := chi_rank p true (extra true)
  change 0≤chi p false (extra false)+chi p true (extra true)-(Nat.card (Rect.Selected p):ℤ) at nonneg
  change Nat.card (Graph.Edge p)<Nat.card (Graph.Level p false ⊕ Graph.Level p true)
  rw [Graph.edge_count,Nat.card_sum]
  omega

#print axioms whole_nonnegative_forest
#print axioms chi_le_one
#print axioms forest_of_euler_one
end RegularJordan.ActualSlots.HLevel
