import RegularJordan.ActualHorizontalCells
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
