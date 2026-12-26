import RegularJordan.ActualHorizontalShape
import RegularJordan.ActualHorizontalLink
import RegularJordan.ActualCapFull
import RegularJordan.ActualIncidenceGraph
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

-- Section: ActualHorizontalCells

/-! Real sector arcs of the retained mesh. Every former material incident
at a live point is still present there, even across a seam. When no
cylinder is whole, each incident face (the three pieces or the exterior)
is therefore read by a unique actual rectangle/actual gap. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.HLevel
open Set Function CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Horizontal
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}
variable (p : Pieces d) (b : Bool)

theorem live_owner {i : Fin 3} {x : Plane} (live : x∈level p b) (own : x∈frontier (piece D b i)) :
    ∃ q : Pieces d,q.1=i ∧ x∈placed d b q := by
  obtain ⟨other,_,also⟩ := (in_level p b x).mp live
  obtain ⟨z,zi,rfl⟩ := (put_frontier b i).ge own
  have rem : z∈remaining d i := by
    refine ⟨zi,?_⟩
    intro bad
    obtain ⟨j,⟨t,ic,eq⟩,off⟩ := mem_iUnion.mp bad
    change j.1.coord t=z at eq
    have pass : t∈Ioo j.1.1.lo j.1.1.hi := by
      refine ⟨lt_of_le_of_ne ic.1 ?_,lt_of_le_of_ne ic.2 ?_⟩
      · intro e
        exact off (Or.inl (eq.symm.trans (congrArg j.1.coord e.symm)))
      · intro e
        exact off (Or.inr (eq.symm.trans (congrArg j.1.coord e)))
    apply open_middle_out b j.1 pass other
    change put D b j.1.owner (j.1.coord t) ∈ _
    rw [j.2,eq]; exact also
  obtain ⟨j,jh,_⟩ := (unique_piece d i z).mp rem
  exact ⟨⟨i,j⟩,rfl,z,jh,rfl⟩

theorem live_cap {x : Plane} (live : x∈level p b) (rim : x∈Cap.rim d b) : x∈Cap.residual d b := by
  refine ⟨rim,?_⟩
  intro gone
  obtain ⟨w,hw⟩ := mem_iUnion.mp gone
  obtain ⟨t,ht,eq⟩ := (Cap.open_mid (z:=w)).ge hw
  obtain ⟨q,_,hq⟩ := (in_level p b x).mp live
  have reg := w.1.1.trim.2 (show t∈Icc w.1.1.lo w.1.1.hi from ⟨ht.1.le,ht.2.le⟩)
  obtain ⟨u,_,tag,pos,_,j,key⟩ := CapPort.state w.1 reg
  let v : Visit d := ⟨w.1.1,j⟩
  apply open_middle_out b v ht q
  have whereAt := (key_position (tag.trans w.2) key).2
  have ev : atTime b v t=x := whereAt.symm.trans (pos.trans eq)
  rw [ev]; exact hq

abbrev Cell := Rect.Selected p ⊕ Cap.Gaps p b
def wall : Cell p b → Set Plane
 | .inl a => placed d b a.1.1
 | .inr g => (Cap.arc g.1).carrier
def face : Cell p b → Horizontal.Face
 | .inl a => some a.1.1.1
 | .inr _ => none
def endAt (w : Cell p b) (k : Bool) : Plane :=
  match w with
  | .inl a => Rect.coord p b (a,k)
  | .inr g => Cap.flag g.1 k

theorem cell_arc (w : Cell p b) :
    Schoenflies.IsArcBetween (wall p b w) (endAt p b w false) (endAt p b w true) := by
  rcases w with a|g
  · let iso := put D b a.1.1.1
    have h := Alpha.arcBetween_image iso.toHomeomorph (Alpha.arc_upstream (Rect.arc a.1))
    change Schoenflies.IsArcBetween (iso '' support d a.1.1) _ _
    rw [(Rect.spec a.1).1]
    have l : endAt p b (.inl a) false=iso (Rect.arc a.1).start := pos_formula (Rect.point b (a.1,false))
    have r : endAt p b (.inl a) true=iso (Rect.arc a.1).finish := pos_formula (Rect.point b (a.1,true))
    exact l.symm ▸ r.symm ▸ h
  · exact Alpha.arc_upstream _

theorem cell_level (w : Cell p b) : wall p b w⊆level p b := by
  rcases w with a|g
  · exact fun y hy => (in_level p b y).mpr ⟨a.1.1,a.2,hy⟩
  · intro y hy
    exact Cap.gap_contains p g hy

theorem cell_mark (w : Cell p b) (k : Bool) : endAt p b w k∈range (Rect.coord p b) := by
  rcases w with a|g
  · exact ⟨(a,k),rfl⟩
  · exact (Cap.readGap p b (g,k)).1.2

theorem cell_face (w : Cell p b) :
    wall p b w⊆Physical.neighborBoundary (Dynamics.host X Y b) (piece D b) (face p b w) := by
  rcases w with a|g
  · exact placed_frontier _ _
  · exact (Cap.arc_sub g.1).trans sdiff_subset

theorem tile_cell (extra : Finset Plane) (w : Cell p b) :
    Tiled (graph p b extra) (wall p b w) :=
  (graph p b extra).tiles_between (fm d b extra) (cell_arc p b w) (cell_level p b w)
    (cut_in p b extra (cell_mark p b w false)).1 (cut_in p b extra (cell_mark p b w true)).1

theorem unique_for_face {x : Plane} (cell : x∈level p b) (ports : Nonempty (CapPort.Port d b))
    (unused : IsEmpty (Graph.Whole p)) (f : Horizontal.Face)
    (incident : x∈Physical.neighborBoundary (Dynamics.host X Y b) (piece D b) f) :
    ∃! w : Cell p b, face p b w=f ∧ x∈wall p b w := by
  cases f with
  | none =>
    obtain ⟨g,gx⟩ := mem_iUnion.mp ((Cap.all_gaps ports).ge (live_cap p b cell incident))
    let w : Cap.Gaps p b := ⟨g,x,gx,cell⟩
    refine ⟨.inr w,⟨rfl,gx⟩,?_⟩
    rintro (a|g') ⟨eq,h⟩
    · contradiction
    · apply congrArg Sum.inr
      apply Subtype.ext
      by_contra ne
      exact disjoint_left.mp (Cap.gap0_apart g'.1 g ne) h gx
  | some i =>
    obtain ⟨q,qi,qx⟩ := live_owner p b cell incident
    have link := linked_of_placed cell qx
    have heat : Nonempty (Index d q.1) := by
      by_contra nh
      exact unused.false (⟨⟨q,link⟩,not_nonempty_iff.mp nh⟩ : Graph.Whole p)
    let a : Rect.Selected p := ⟨⟨q,heat⟩,link⟩
    refine ⟨.inl a,⟨congrArg some qi,qx⟩,?_⟩
    rintro (a'|g) ⟨eq,h⟩
    · apply congrArg Sum.inl
      apply Subtype.ext
      apply Subtype.ext
      have ij : a'.1.1.1=q.1 := (Option.some.inj eq).trans qi.symm
      obtain ⟨r,h',er⟩ := h
      obtain ⟨z,hz,ez⟩ := qx
      have same (m n : Pieces d) (owner : m.1=n.1) {y z : Plane} (hy : y∈support d m)
          (hz : z∈support d n) (e : put D b m.1 y=put D b n.1 z) : m=n := by
        obtain ⟨i,k⟩ := m; obtain ⟨j,l⟩ := n
        change i=j at owner
        subst j
        have yz := (put D b i).injective e
        have kl : k=l := by
          by_contra ne
          exact disjoint_left.mp ((parts d i).apart k l ne) hy (yz ▸ hz)
        subst l; rfl
      exact same a'.1.1 q ij h' hz (er.trans ez.symm)
    · contradiction

#print axioms unique_for_face
#print axioms tile_cell
end RegularJordan.ActualSlots.HLevel

-- Section: ActualHorizontalSectors
/-! The two walls along each real retained edge exhaust all of its
incidences. Colour equality on these two sides propagates to *every real
contact* in the specified level. At a trim leaf use its single
surviving arm; at all other points use the genuine welded planar star. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.HLevel
open Set Function CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Horizontal
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}
variable (p : Pieces d) (b : Bool) (extra : Finset Plane)
variable (ports : Nonempty (Cap.Port d b)) (unused : IsEmpty (Graph.Whole p))

include ports unused

theorem two_walls (e : Edge p b extra) :
    ∃ u v : Cell p b,u≠v ∧ ∀ k : Cell p b,((graph p b extra).edge e).carrier⊆wall p b k ↔ k=u ∨ k=v := by
  let g := graph p b extra
  obtain ⟨x,xe⟩ := (Alpha.arc_upstream (g.edge e)).isConnected_diff.nonempty
  have lx := g.sub e xe.1
  have fresh : x∉Physical.sites (d.cuts b) := fun s => disjoint_left.mp (g.free e) xe (sitesM d b extra s)
  obtain ⟨q,_,qx⟩ := (in_level p b x).mp lx
  have front := placed_frontier b q qx
  obtain ⟨f,⟨fne,fx⟩,theF⟩ := Physical.unique_neighbor (partition D b) (d.cuts b) front fresh
  obtain ⟨u,⟨uf,ux⟩,theU⟩ := unique_for_face p b lx ports unused (some q.1) front
  obtain ⟨v,⟨vf,vx⟩,theV⟩ := unique_for_face p b lx ports unused f fx
  have uv : u≠v := fun eq => fne (vf.symm.trans ((congrArg (face p b) eq).symm.trans uf))
  refine ⟨u,v,uv,fun k => ⟨?_,?_⟩⟩
  · intro hh
    have xk := hh xe.1
    by_cases same : face p b k=some q.1
    · exact Or.inl (theU k ⟨same,xk⟩)
    · exact Or.inr (theV k ⟨theF _ ⟨same,cell_face p b k xk⟩,xk⟩)
  · rintro (rfl|rfl)
    · exact (tile_cell p b extra _).on_open e xe ux
    · exact (tile_cell p b extra _).on_open e xe vx

theorem seam_colors (color : Cell p b → Bool)
    (across : ∀ e u v, ((graph p b extra).edge e).carrier⊆wall p b u →
      ((graph p b extra).edge e).carrier⊆wall p b v → color u=color v)
    {x : Plane} {u v : Cell p b} (ux : x∈wall p b u) (vx : x∈wall p b v) : color u=color v := by
  let G := shape b extra (d:=d)
  let g := graph p b extra
  have live := cell_level p b u ux
  by_cases cut : x∈range (Rect.coord p b)
  · let z : All p b extra := ⟨x,cut_in p b extra cut⟩
    let vertex := (coordinates p b extra).symm z
    have pv : point p b extra vertex=x := congrArg Subtype.val ((coordinates p b extra).apply_symm_apply z)
    have h := degree_at_trim p b extra (v:=vertex) (pv ▸ cut)
    rw [degree_eq,pv] at h
    have m : mass g x=1 := by exact_mod_cast h
    obtain ⟨e,ex,eu⟩ := tile_cell p b extra u x ux
    obtain ⟨f,fx,fv⟩ := tile_cell p b extra v x vx
    have one := Finset.card_eq_one.mp m
    obtain ⟨a,ha⟩ := one
    have sel (i : Edge p b extra) (hi : x∈(g.edge i).carrier) : i=a := by
      exact Finset.mem_singleton.mp (ha ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩)
    exact across e u v eu ((sel e ex).trans (sel f fx).symm ▸ fv)
  · let col (f : Face) := if h : ∃ k : Cell p b,face p b k=f ∧ x∈wall p b k then color h.choose else false
    have reads (w : Cell p b) (wx : x∈wall p b w) : col (face p b w)=color w := by
      let h : ∃ k : Cell p b,face p b k=face p b w ∧ x∈wall p b k := ⟨w,rfl,wx⟩
      have uniq := unique_for_face p b live ports unused (face p b w) (cell_face p b w wx)
      simpa only [col,dif_pos h] using congrArg color (uniq.unique h.choose_spec ⟨rfl,wx⟩)
    rw [← reads u ux,← reads v vx]
    apply G.star_color (partition D b) ((partition D b).jordan_of_convex (d.convex b))
      (d.cuts b) (fm d b extra) (sitesM d b extra) x col _ (cell_face p b u ux) (cell_face p b v vx)
    intro e ex a c ea ec
    let edge : Edge p b extra := ⟨e,old_full G (fm d b extra) (sitesM d b extra) (endsM d b extra) p live cut e ex⟩
    obtain ⟨y,ye⟩ := (Alpha.arc_upstream (g.edge edge)).isConnected_diff.nonempty
    have ly := g.sub edge ye.1
    obtain ⟨k,⟨ka,ky⟩,_⟩ := unique_for_face p b ly ports unused a (ea ye.1)
    obtain ⟨l,⟨lc,ly'⟩,_⟩ := unique_for_face p b ly ports unused c (ec ye.1)
    have kfull := (tile_cell p b extra k).on_open edge ye ky
    have lfull := (tile_cell p b extra l).on_open edge ye ly'
    rw [←ka,←lc,reads k (kfull ex),reads l (lfull ex)]
    exact across edge k l kfull lfull

#print axioms two_walls
#print axioms seam_colors
end RegularJordan.ActualSlots.HLevel

-- Section: ActualHorizontalChains

/-! Boundary of each real oriented-or-reflected wall, computed on the
actual horizontal edge subdivision. Working modulo two means that its
interior subdivision vertices contribute zero without a chosen turning
angle or a compatible orientation of the two placements. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.HLevel
open Set Function CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Horizontal
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}
variable (p : Pieces d) (b : Bool) (extra : Finset Plane)

noncomputable local instance cellFintype : Fintype (Cell p b) := Fintype.ofFinite _

private theorem mass_between {M A : Set Plane} {l r : Plane} {E : Type*} [Fintype E]
    (a : Schoenflies.IsArcBetween A l r) (G : Mesh A M E) (fm : M.Finite)
    (lm : l∈M) (rm : r∈M) {x : Plane} (xm : x∈M) :
    mass G x = if x=l ∨ x=r then 1 else if x∈A then 2 else 0 := by
  obtain ⟨c,carrier,left,right⟩ := Alpha.arc_of_upstream a
  subst A; subst l; subst r
  exact Horizontal.arc_mass c G fm lm rm xm

theorem cell_boundary (c : Cell p b) (v : Vert p b extra) :
    (∑ e : Edge p b extra, if point p b extra v∈((graph p b extra).edge e).carrier ∧
      ((graph p b extra).edge e).carrier⊆wall p b c then (1 : ZMod 2) else 0) =
    (if point p b extra v=endAt p b c false then 1 else 0)+
      (if point p b extra v=endAt p b c true then 1 else 0) := by
  classical
  let x := point p b extra v
  let g := graph p b extra
  let til := tile_cell p b extra c
  let L := endAt p b c false
  let R := endAt p b c true
  have e := mass_between (cell_arc p b c) (submesh g til) (fm d b extra)
    (cut_in p b extra (cell_mark p b c false)).1 (cut_in p b extra (cell_mark p b c true)).1
    ((coordinates p b extra v).2.1)
  rw [mass_sub,Finset.card_filter] at e
  change (∑ a : Edge p b extra, if x∈(g.edge a).carrier ∧ (g.edge a).carrier⊆wall p b c
    then 1 else 0)=(if x=L ∨ x=R then 1 else if x∈wall p b c then 2 else 0) at e
  have casted := congrArg (fun z : ℕ => (z : ZMod 2)) e
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat] at casted
  have ne : L≠R := (cell_arc p b c).ne
  have two : (2:ZMod 2)=0 := by decide
  rw [two] at casted
  change _=(if x=L then 1 else 0)+(if x=R then 1 else 0)
  rw [casted]
  by_cases l : x=L
  · have r : x≠R := fun h => ne (l.symm.trans h)
    rw [if_pos (Or.inl l),if_pos l,if_neg r,add_zero]
  · by_cases r : x=R
    · rw [if_pos (Or.inr r),if_neg l,if_pos r,zero_add]
    · rw [if_neg (not_or.mpr ⟨l,r⟩),if_neg l,if_neg r,add_zero,ite_self]

def weight (f : Cell p b → ZMod 2) (e : Edge p b extra) : ZMod 2 :=
  ∑ c : Cell p b, if ((graph p b extra).edge e).carrier⊆wall p b c then f c else 0

theorem wall_boundary (f : Cell p b → ZMod 2) (v : Vert p b extra) :
    (∑ e : Edge p b extra, if point p b extra v∈((graph p b extra).edge e).carrier then
      weight p b extra f e else 0) =
    ∑ c : Cell p b, ((if point p b extra v=endAt p b c false then f c else 0)+
      (if point p b extra v=endAt p b c true then f c else 0)) := by
  classical
  let hit (e : Edge p b extra) := point p b extra v∈((graph p b extra).edge e).carrier
  let sub (e : Edge p b extra) (c : Cell p b) := ((graph p b extra).edge e).carrier⊆wall p b c
  let I (q : Prop) [Decidable q] := if q then (1 : ZMod 2) else 0
  have expand (e : Edge p b extra) :
      (if hit e then weight p b extra f e else 0)=∑ c : Cell p b,I (hit e ∧ sub e c) * f c := by
    by_cases h : hit e
    · simp only [weight,h,true_and,↓reduceIte,I]
      apply Finset.sum_congr rfl
      intro c _
      by_cases sc : sub e c <;> simp [sub] at sc ⊢
    · simp [h,I]
  change (∑ e : Edge p b extra,if hit e then _ else 0)=_
  simp_rw [expand]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Finset.sum_mul]
  have h := cell_boundary p b extra c v
  change (∑ e : Edge p b extra,I (hit e ∧ sub e c))=_ at h
  rw [h,add_mul]
  by_cases a : point p b extra v=endAt p b c false <;>
    by_cases k : point p b extra v=endAt p b c true <;> simp [a,k]

#print axioms cell_boundary
#print axioms wall_boundary
end RegularJordan.ActualSlots.HLevel
