import RegularJordan.ActualHorizontalBound
import RegularJordan.ActualHorizontalParity
import RegularJordan.ActualHorizontalFluxBase
import RegularJordan.ActualHorizontalWallGeometry

-- Section: ActualHorizontalRegionalFlux
/-! Parity of the named vertical rectangle flux, separately at each
*true* horizontal region of a single residual component. Both trim
endpoints of a given rectangle lie in the same horizontal region. A
cap gap belongs to one region as an actual connected subset of the
real union, rather than by a chosen abstract label. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.HLevel
open Set Function CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}
variable (p : Pieces d) (b : Bool)

theorem region_concentration (r : Graph.Level p b) {K : Set Plane} (conn : IsPreconnected K)
    (within : K⊆level p b) {x : Plane} (xK : x∈K) (xr : x∈r.val) : K⊆r.val := by
  obtain ⟨_,⟨q,pq⟩,rfl⟩ := r
  obtain ⟨y,hy⟩ := slot_nonempty b q
  have eq := (ClosedIncidence.real_component (placed d b) (slot_closed b) (slot_connected b) q hy).trans
    (region_formula b q).symm
  change x ∈ Graph.reg d b q at xr
  change K ⊆ Graph.reg d b q
  rw [←eq] at xr ⊢
  rw [connectedComponentIn_eq xr]
  apply conn.subset_connectedComponentIn xK
  intro z hz
  obtain ⟨a,_,az⟩ := (in_level p b z).mp (within hz)
  exact mem_iUnion.mpr ⟨a,az⟩

theorem region_id (r : Graph.Level p b) {q : Pieces d} {x : Plane} (qx : x∈placed d b q) :
    x∈r.val ↔ Graph.reg d b q=r.val := by
  obtain ⟨_,⟨a,_⟩,rfl⟩ := r
  obtain ⟨y,ay⟩ := slot_nonempty b a
  have e1 := (ClosedIncidence.real_component (placed d b) (slot_closed b) (slot_connected b) q qx).trans
    (region_formula b q).symm
  have e2 := (ClosedIncidence.real_component (placed d b) (slot_closed b) (slot_connected b) a ay).trans
    (region_formula b a).symm
  constructor
  · intro hh
    have h : x∈connectedComponentIn (⋃ j,placed d b j) y := e2.ge hh
    exact e1.symm.trans ((connectedComponentIn_eq h).symm.trans e2)
  · intro he
    exact he ▸ in_region b q qx

variable (color : GlobalGap d → ZMod 2)
variable (stable : ∀ (B : Band d) (e : Bool),color (nextGap (B,false) e)=color (nextGap (B,true) e))
def rectFlux (a : Rect.Selected p) :=
  sideColor color (side p (a,true))+sideColor color (side p (a,false))

-- Testing all boundary classes will eventually allow an arbitrary single
-- selected physical gap as the base point; no connectivity of gaps is an input.
include stable in
theorem regional_flux (r : Graph.Level p b) :
    letI := Fintype.ofFinite (Rect.Selected p)
    (∑ a : Rect.Selected p, if Graph.reg d b a.1.1=r.val then rectFlux p color a else 0)=0 := by
  classical
  letI := Fintype.ofFinite (Rect.Selected p)
  let f (x : range (Rect.coord p b)) := if x.1∈r.val then sideColor color (innerSide p b x) else 0
  have agree (g : Cap.Gaps p b) : f (rimPoint p b g false)=f (rimPoint p b g true) := by
    let K := (Cap.arc g.1).carrier
    have inK (k : Bool) : (rimPoint p b g k).1∈K := (Cap.flag_mem g.1 k).1
    have same : (rimPoint p b g false).1∈r.val ↔ (rimPoint p b g true).1∈r.val := by
      have cc := (Alpha.arc_upstream (Cap.arc g.1)).isArc.isConnected.isPreconnected
      exact ⟨fun h=>region_concentration p b r cc (fun _ hz => Cap.gap_contains p g hz) (inK false) h (inK true),
        fun h=>region_concentration p b r cc (fun _ hz => Cap.gap_contains p g hz) (inK true) h (inK false)⟩
    have read (k : Bool) : sideColor color (innerSide p b (rimPoint p b g k))=color ⟨b,g.1⟩ :=
      mark_reads_gap color stable p b g k
    simp only [f,same,read]
  have h := double_rim_cancels p b f agree
  have iff (a : Rect.Ends p) : (tipPoint p b a).1∈r.val ↔ Graph.reg d b a.1.1.1=r.val := by
    apply region_id p b r
    exact ⟨Rect.tip (Rect.full p a),Rect.tip_mem (Rect.full p a),(pos_formula (Rect.point b (Rect.full p a))).symm⟩
  change (∑ a : Rect.Selected p × Bool,f (tipPoint p b a))=0 at h
  rw [Fintype.sum_prod_type] at h
  have term (a : Rect.Selected p) :
      (∑ k : Bool,f (tipPoint p b (a,k)))=(if Graph.reg d b a.1.1=r.val then rectFlux p color a else 0) := by
    have tip (z : Rect.Ends p) : innerSide p b (tipPoint p b z) = side p z :=
      innerSide_eq p b (tipPoint p b z) z rfl
    simp only [Fintype.sum_bool,f,iff,tip]
    by_cases atR : Graph.reg d b a.1.1=r.val <;> simp [atR,rectFlux]
  simpa only [term] using h

#print axioms regional_flux
end RegularJordan.ActualSlots.HLevel

-- Section: ActualHorizontalVertical
/-! An arbitrary cap-boundary colour has identical values on the two
real intrinsic tips of each residual rectangle whenever the actual
vertical incidence graph is a tree. Whole slots (if any) contribute
zero, rather than receiving fictitious endpoints. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.HLevel
open Set Function CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Incidence
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}
variable (p : Pieces d) (color : GlobalGap d → ZMod 2)
variable (stable : ∀ (B : Band d) (e : Bool),color (nextGap (B,false) e)=color (nextGap (B,true) e))

def delta (e : Graph.Edge p) : ZMod 2 :=
  Sum.elim (rectFlux p color) (fun _ => 0) (Graph.kind p e)

private theorem chosen (a : Rect.Selected p) :
    (Graph.kind p).symm (.inl a) = ⟨a.1.1,a.2⟩ := rfl
private theorem unchosen (a : Graph.Whole p) :
    (Graph.kind p).symm (.inr a) = a.1 := rfl

include stable in
theorem rect_same_end (tree : Nat.card (Graph.Edge p)+1=Nat.card (Graph.Vertex p)) (a : Rect.Selected p) :
    sideColor color (side p (a,false))=sideColor color (side p (a,true)) := by
  classical
  letI := Fintype.ofFinite (Graph.Vertex p)
  letI := Fintype.ofFinite (Graph.Edge p)
  letI := Fintype.ofFinite (Graph.Whole p)
  letI := Fintype.ofFinite (Rect.Selected p)
  let code (v : Graph.Vertex p) (e : Graph.Edge p) :=
    (if Graph.src p e=v then delta p color e else 0)-(if Graph.dst p e=v then delta p color e else 0)
  have balance (v : Graph.Vertex p) : (∑ k,code v k)=0 := by
    rw [←Equiv.sum_comp (Graph.kind p).symm (code v),Fintype.sum_sum_type]
    have zero (w : Graph.Whole p) : code v ((Graph.kind p).symm (.inr w))=0 := by
      simp [code,delta]
    simp only [zero,Finset.sum_const_zero,add_zero]
    rcases v with r|r
    · have h := regional_flux p false color stable r
      convert h using 1
      apply Finset.sum_congr rfl
      intro k _
      have src : Graph.src p ((Graph.kind p).symm (.inl k))=Sum.inl r ↔ Graph.reg d false k.1.1=r.1 := by
        change Sum.inl (α:=Graph.Level p false) (β:=Graph.Level p true) ⟨_,_⟩=.inl r ↔ _
        simp [Subtype.ext_iff]
        rfl
      simp [code,src,Graph.dst,delta]
    · have h := regional_flux p true color stable r
      convert h using 1
      apply Finset.sum_congr rfl
      intro k _
      have dst : Graph.dst p ((Graph.kind p).symm (.inl k))=Sum.inr r ↔ Graph.reg d true k.1.1=r.1 := by
        change Sum.inr (α:=Graph.Level p false) (β:=Graph.Level p true) ⟨_,_⟩=.inr r ↔ _
        simp [Subtype.ext_iff]
        rfl
      simp [code,dst,Graph.src,delta,ZMod.neg_eq_self_mod_two]
  have hh := TreeFlux.tree_zero (Graph.src p) (Graph.dst p) (Graph.root p) (Graph.connected p)
    tree (delta p color) (fun v => by
      refine Eq.trans ?_ (balance v)
      apply Finset.sum_congr rfl
      intro e _
      by_cases hs : Graph.src p e = v <;> by_cases ht : Graph.dst p e = v <;> simp [code,hs,ht])
      ((Graph.kind p).symm (.inl a))
  simp only [delta,Equiv.apply_symm_apply,Sum.elim_inl,rectFlux] at hh
  have e := eq_neg_of_add_eq_zero_left hh
  rw [ZMod.neg_eq_self_mod_two] at e
  exact e.symm

#print axioms rect_same_end
end RegularJordan.ActualSlots.HLevel

-- Section: ActualHorizontalSeamFlux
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
    unfold f rimPoint
    rw [mark_reads_gap color stable p b g e]
    rfl
  have addzero : (∑ a : Rect.Selected p,(contribution (.inl a) false+contribution (.inl a) true))+
      (∑ g : Cap.Gaps p b,(contribution (.inr g) false+contribution (.inr g) true))=0 := by
    change (∑ a : Rect.Selected p × Bool, _)=_ at raw
    simp_rw [rect,cap] at raw
    simp only [Fintype.sum_prod_type,Fintype.sum_bool] at raw
    simp_rw [add_comm (contribution _ false) (contribution _ true)]
    rw [raw]; exact TreeFlux.two_occurrences
  have split := Fintype.sum_sum_type (fun z : Rect.Selected p ⊕ Cap.Gaps p b =>
    contribution z false + contribution z true)
  have zero := split.trans addzero
  refine Eq.trans ?_ zero
  apply Fintype.sum_equiv (Equiv.refl (Cell p b))
  intro z
  simp only [Equiv.refl_apply,contribution,x,eq_comm]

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
  refine Eq.trans ?_ (closed_walls p b extra color stable tree v)
  apply Finset.sum_congr rfl
  intro z _
  refine Eq.trans ?_ (step z)
  by_cases sz : S z=v <;> by_cases tz : T z=v <;>
    simp only [S,T] at sz tz ⊢ <;> simp [sz,tz]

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

-- Section: ActualHorizontalFinalCore
/-! A component of Euler characteristic one has a single *real* boundary
orbit: traversal of an actual band side connects its two actual neighboring
cap gaps, and these moves alone connect any two gaps in the component.
This is not graph connectedness of the component itself or a classification
as a topological disk. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.HLevel
open Set Function Relation CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Horizontal Incidence
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}
variable (p : Pieces d) (extra : Bool → Finset Plane)

def cutOf (unused : IsEmpty (Graph.Whole p)) (q : Graph.Edge p) : Rect.Selected p := by
  refine ⟨⟨q.1,?_⟩,q.2⟩
  by_contra h
  exact unused.false ⟨q,not_nonempty_iff.mp h⟩

theorem state_at {q : Pieces d} {b : Bool} {x : Plane} (h : (b,x)∈traceSites q) : x∈placed d b q := by
  obtain ⟨u,uq,eu⟩ := h
  have tag : u.level=b := congrArg Prod.fst eu
  have place : position d u=x := congrArg Prod.snd eu
  exact ⟨u.intrinsic,uq ▸ u.inside,by rw [←tag,←uq,←pos_formula,place]⟩

variable (color : GlobalGap d → ZMod 2)
variable (stable : ∀ (B : Band d) (e : Bool),color (nextGap (B,false) e)=color (nextGap (B,true) e))
include stable in
theorem color_spreads (ports : ∀ b,Nonempty (Cap.Port d b)) (unused : IsEmpty (Graph.Whole p))
    (tree : Nat.card (Graph.Edge p)+1=Nat.card (Graph.Vertex p))
    (forest : ∀ b,∀ c : HComp p b (extra b),localRank c=0)
    {b t : Bool} (g : Cap.Gaps p b) (h : Cap.Gaps p t) :
    color ⟨b,g.1⟩=color ⟨t,h.1⟩ := by
  let val (q : Graph.Edge p) := sideColor color (side p (cutOf p unused q,false))
  have atContact (b : Bool) {u v : Cell p b} {x : Plane} (ux : x∈wall p b u) (vx : x∈wall p b v) :
      paint p b color u=paint p b color v := by
    let indicator (w : Cell p b) := decide (paint p b color w=paint p b color u)
    have across := seam_pair_agree p b (extra b) color stable tree (ports b) unused (forest b)
    have h := seam_colors p b (extra b) (ports b) unused indicator
      (fun e l r h₁ h₂ => by simp only [indicator,across e l r h₁ h₂]) ux vx
    by_contra hn
    simp [indicator,Ne.symm hn] at h
  have agree {q : Pieces d} (link : linked p q) : val (Graph.seed p)=val ⟨q,link⟩ := by
    induction link with
    | refl => rfl
    | @tail v w prev step ih =>
      have linkW := prev.tail step
      obtain ⟨⟨b,x⟩,vx,wx⟩ := step
      have cp := atContact b (u:=.inl (cutOf p unused ⟨v,prev⟩))
        (v:=.inl (cutOf p unused ⟨w,linkW⟩)) (x:=x) (state_at vx) (state_at wx)
      exact ih.trans cp
  have every {c : Bool} (z : Cap.Gaps p c) : color ⟨c,z.1⟩=val (Graph.seed p) := by
    let x := (Cap.arc z.1).start
    have atx : x∈(Cap.arc z.1).carrier := Alpha.arc_start_mem _
    obtain ⟨q,hq,qx⟩ := (in_level p c x).mp (Cap.gap_contains p z atx)
    have cp := atContact c (u:=.inr z) (v:=.inl (cutOf p unused ⟨q,hq⟩)) atx qx
    exact cp.trans (agree hq).symm
  exact (every g).trans (every h).symm

def boundaryStep (u v : GlobalGap d) : Prop :=
  ∃ (B : Band d) (e : Bool),u=nextGap (B,false) e ∧ v=nextGap (B,true) e

/-- For the orbit of unoriented band sides it is enough to ask about the
undirected equivalence relation generated by the real matched side pairs:
the uncut gap intervals themselves are already single vertices here. -/
theorem one_boundary_of_euler {m : Bool → Finset Plane} (keep : Retains d m)
    (sides : ∀ b,Cap.Sides d m b) (he : residualChi p extra=1)
    {b t : Bool} (g : Cap.Gaps p b) (h : Cap.Gaps p t) :
    EqvGen boundaryStep (Sigma.mk b g.1) (Sigma.mk t h.1) := by
  obtain ⟨none,forests,tree⟩ := forest_of_euler_one p extra keep (sides false) he
  have unused : IsEmpty (Graph.Whole p) := by
    refine ⟨fun w => ?_⟩
    have pos : 0 < Nat.card (Graph.Whole p) := Nat.card_pos_iff.mpr ⟨⟨w⟩,inferInstance⟩
    omega
  let base : GlobalGap d := ⟨b,g.1⟩
  let col (v : GlobalGap d) : ZMod 2 := if EqvGen boundaryStep base v then 1 else 0
  have preserve (B : Band d) (e : Bool) : col (nextGap (B,false) e)=col (nextGap (B,true) e) := by
    have edge : EqvGen boundaryStep (nextGap (B,false) e) (nextGap (B,true) e) := .rel _ _ ⟨B,e,rfl,rfl⟩
    have iff : EqvGen boundaryStep base (nextGap (B,false) e) ↔ EqvGen boundaryStep base (nextGap (B,true) e) :=
      ⟨fun a=>.trans _ _ _ a edge,fun a=>.trans _ _ _ a (.symm _ _ edge)⟩
    simp only [col,iff]
  have same := color_spreads p extra col preserve (fun tag => Cap.ports_exist keep (sides tag)) unused tree forests g h
  by_contra bad
  have left : EqvGen boundaryStep base base := .refl _
  change col base=col ⟨t,h.1⟩ at same
  simp [col,left,bad,base] at same

#print axioms color_spreads
#print axioms one_boundary_of_euler
end RegularJordan.ActualSlots.HLevel
