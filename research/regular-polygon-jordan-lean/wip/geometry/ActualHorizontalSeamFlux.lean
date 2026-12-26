import RegularJordan.ActualHorizontalWallGeometry
import RegularJordan.ActualHorizontalBound
import RegularJordan.ActualHorizontalVertical
/-! Once vertical tree parity identifies a rectangle's two sides, combine
its wall and the named cap gap walls. Their signed modulo-two geometric
boundary cancels at every retained physical vertex. On a horizontal
forest their flux vanishes on each real edge, forcing its exact two
incident sides to have the same boundary colour, including tangencies. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.HLevel
open Set Function CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Horizontal Incidence
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}
variable (p : Pieces d) (b : Bool) (extra : Finset Plane)
variable (color : GlobalGap d → ZMod 2)
variable (stable : ∀ (B : Band d) (e : Bool),color (nextGap (B,false) e)=color (nextGap (B,true) e))
variable (tree : Nat.card (Graph.Edge p)+1=Nat.card (Graph.Vertex p))

def paint : Cell p b → ZMod 2
 | .inl a => sideColor color (side p (a,false))
 | .inr g => color ⟨b,g.1⟩

noncomputable local instance cf : Fintype (Cell p b) := Fintype.ofFinite _
noncomputable local instance rf : Fintype (Rect.Selected p) := Fintype.ofFinite _
noncomputable local instance gf : Fintype (Cap.Gaps p b) := Fintype.ofFinite _

include stable tree in
theorem rectangle_at (a : Rect.Ends p) : paint p b color (.inl a.1)=sideColor color (side p a) := by
  rcases a with ⟨a,e⟩
  cases e
  · rfl
  · exact rect_same_end p color stable tree a

include stable tree in
theorem closed_walls (v : Vert p b extra) :
    (∑ e : Edge p b extra,if point p b extra v∈((graph p b extra).edge e).carrier then
      weight p b extra (paint p b color) e else 0)=0 := by
  rw [wall_boundary]
  let x := point p b extra v
  let f (y : range (Rect.coord p b)) := if y.1=x then sideColor color (innerSide p b y) else 0
  have raw := boundary_is_rim p b f
  let contribution (k : Cell p b) (e : Bool) := if endAt p b k e=x then paint p b color k else 0
  have rect (a : Rect.Ends p) : f (tipPoint p b a)=contribution (.inl a.1) a.2 := by
    change (if Rect.coord p b a=x then sideColor color (innerSide p b (tipPoint p b a)) else 0)=_
    rw [innerSide_eq p b _ a rfl,←rectangle_at p b color stable tree a]
    rfl
  have cap (g : Cap.Gaps p b) (e : Bool) : f (rimPoint p b g e)=contribution (.inr g) e := by
    unfold f
    rw [mark_reads_gap color stable p b g e]
    rfl
  have addzero : (∑ a : Rect.Selected p,contribution (.inl a) false+contribution (.inl a) true)+
      (∑ g : Cap.Gaps p b,contribution (.inr g) false+contribution (.inr g) true)=0 := by
    change (∑ a : Rect.Selected p × Bool, _)=_ at raw
    simp_rw [rect,cap] at raw
    simp only [Fintype.sum_prod_type,Fintype.sum_bool] at raw
    simp_rw [add_comm (contribution _ false) (contribution _ true)]
    rw [raw]; exact TreeFlux.two_occurrences
  change (∑ z : Rect.Selected p ⊕ Cap.Gaps p b, _)=0
  rw [Fintype.sum_sum_type]
  simpa only [contribution,x,eq_comm] using addzero

include stable tree in
theorem zero_on_seam (forest : ∀ c : HComp p b extra, localRank c=0) (e : Edge p b extra) :
    weight p b extra (paint p b color) e=0 := by
  classical
  letI := Fintype.ofFinite (Vert p b extra)
  let w := weight p b extra (paint p b color)
  let S := start p b extra
  let T := stop p b extra
  let c := vcls p b extra (S e)
  apply TreeFlux.local_vanish c (forest c) w _ (⟨e,rfl⟩ : CE c)
  intro v
  have step (z : Edge p b extra) :
      (if S z=v then w z else 0)+(if T z=v then w z else 0)=
      (if point p b extra v∈((graph p b extra).edge z).carrier then w z else 0) := by
    let h := graph p b extra
    have ne : S z≠T z := by
      intro st
      exact Alpha.arc_start_ne_finish _ ((start_pos p b extra z).symm.trans
        ((congrArg (point p b extra) st).trans (stop_pos p b extra z)))
    by_cases sz : S z=v
    · have tz : T z≠v := fun he => ne (sz.trans he.symm)
      have mem : point p b extra v∈(h.edge z).carrier := sz ▸ ((start_pos p b extra z) ▸ Alpha.arc_start_mem _)
      simp [sz,tz,mem,h]
    · by_cases tz : T z=v
      · have mem : point p b extra v∈(h.edge z).carrier := tz ▸ ((stop_pos p b extra z) ▸ Alpha.arc_finish_mem _)
        simp [sz,tz,mem,h]
      · have no : point p b extra v∉(h.edge z).carrier :=
          fun he => (vertex_edge p b extra v z he).elim (fun t=>sz t.symm) (fun t=>tz t.symm)
        simp [sz,tz,no,h]
  simp_rw [step]
  exact closed_walls p b extra color stable tree v

include stable tree in
theorem seam_pair_agree (ports : Nonempty (Cap.Port d b)) (unused : IsEmpty (Graph.Whole p))
    (forest : ∀ c : HComp p b extra, localRank c=0) :
    ∀ e u v,((graph p b extra).edge e).carrier⊆wall p b u →
      ((graph p b extra).edge e).carrier⊆wall p b v → paint p b color u=paint p b color v := by
  classical
  intro e u v eu ev
  obtain ⟨a,c,ac,which⟩ := two_walls p b extra ports unused e
  have vanish := zero_on_seam p b extra color stable tree forest e
  let f := paint p b color
  have filter : Finset.univ.filter (fun k : Cell p b => ((graph p b extra).edge e).carrier⊆wall p b k)={a,c} := by
    ext k; simpa only [Finset.mem_filter, Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton] using which k
  change (∑ k : Cell p b, if ((graph p b extra).edge e).carrier⊆wall p b k then f k else 0)=0 at vanish
  rw [←Finset.sum_filter,filter,Finset.sum_pair ac] at vanish
  have equal := eq_neg_of_add_eq_zero_left vanish
  rw [ZMod.neg_eq_self_mod_two] at equal
  rcases (which u).mp eu with rfl|rfl <;> rcases (which v).mp ev with rfl|rfl
  all_goals first | rfl | exact equal | exact equal.symm

#print axioms rect_same_end
#print axioms seam_pair_agree
end RegularJordan.ActualSlots.HLevel
