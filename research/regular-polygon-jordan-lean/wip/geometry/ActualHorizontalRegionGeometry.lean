import RegularJordan.ActualHorizontalEuler
import RegularJordan.ActualIncidenceGraph
import RegularJordan.EmbeddedLevel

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
