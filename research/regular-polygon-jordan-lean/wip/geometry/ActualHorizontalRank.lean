import RegularJordan.ActualHorizontalRegion
import RegularJordan.UncutCircle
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
  rw [hu,Nat.card_congr (regionEquiv p b extra)] <;> rfl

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
    have eIn : pos (S e)∈C := (start_pos p b extra e) ▸ ec (Alpha.arc_start_mem _)
    have fIn : pos (S f)∈C := (start_pos p b extra f) ▸ fc (Alpha.arc_start_mem _)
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
