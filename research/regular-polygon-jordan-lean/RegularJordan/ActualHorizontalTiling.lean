import RegularJordan.ActualHorizontalSkeleton
import RegularJordan.ActualHorizontalLocation
/-! All surviving slots and all removed strips at a given level are unions
of the same finite, unlabelled-by-owner physical edges. A closed retained
interval is assigned to one true complement component by its *actual*
geometric location. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.HLevel
open Set Function CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Horizontal
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {E : Type*} {M : Set Plane}
abbrev skeleton (D : Dissection X Y 3) (b : Bool) :=
  Physical.skeleton (Dynamics.host X Y b) (piece D b)

theorem tip_eq (b : Bool) {a : Rect.R d × Bool} {v : Visit d} {k : Bool}
    (h : Rect.key a=Flags.key (v,k)) :
    position d (Rect.point b a)=atTime b v (Flags.time v.1 k) := by
  rw [pos_formula]
  exact congrArg (fun z : Fin 3 × Plane => put D b z.1 z.2) h

theorem mark_time (b : Bool) (v : Visit d) (k : Bool) : atTime b v (Flags.time v.1 k)∈tips d b := by
  obtain ⟨a,ha⟩ := Rect.reaches (v,k)
  exact ⟨a,tip_eq b ha⟩

theorem time_at_mark (b : Bool) {x : Plane} (hx : x∈tips d b) :
    ∃ v : Visit d, ∃ k : Bool, x=atTime b v (Flags.time v.1 k) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨⟨v,k⟩,h⟩ := Rect.actual a
  exact ⟨v,k,tip_eq b h.symm⟩

theorem mid_mem (b : Bool) (v : Visit d) (k : Bool) :
    atTime b v (Flags.time v.1 k)∈middle b v := by
  refine ⟨v.coord _,?_,rfl⟩
  exact ⟨_,(by cases k <;> simp [Flags.time,v.1.trim.1.le] : Flags.time v.1 k∈Icc v.1.lo v.1.hi),rfl⟩

theorem tile_middle [Finite E] {b : Bool} (G : Mesh (skeleton D b) M E) (fm : M.Finite)
    (hm : tips d b⊆M) (v : Visit d) : Tiled G (middle b v) := by
  apply G.tiles_between fm (Alpha.arcBetween_image (put D b v.owner).toHomeomorph v.arc)
  · exact (middle_frontier b v).trans ((subset_iUnion (fun i => frontier (piece D b i)) _).trans subset_union_right)
  · exact hm (mark_time b v false)
  · exact hm (mark_time b v true)

theorem tile_slot [Finite E] {b : Bool} (G : Mesh (skeleton D b) M E) (fm : M.Finite)
    (hs : (Physical.sites (d.cuts b) : Set Plane)⊆M) (hm : tips d b⊆M) (q : Pieces d) :
    Tiled G (placed d b q) := by
  let C := frontier (piece D b q.1)
  have inGraph : C⊆skeleton D b := (subset_iUnion (fun i => frontier (piece D b i)) _).trans subset_union_right
  rcases isEmpty_or_nonempty (Index d q.1) with no|yes
  · have eq : placed d b q=C := by
      change put D b q.1 '' (parts d q.1).part q.2=_
      rw [((parts d q.1).whole no).2 q.2,put_frontier]
    rw [eq]
    obtain ⟨x,xm,y,ym,xc,yc,ne⟩ := Physical.two_anchors (partition D b) (d.cuts b) q.1
    exact G.tiles_circle fm (Alpha.jordanPieceTopology _ ((partition D b).jordan q.1)).2.2.2.2
      inGraph xc yc ne (hs xm) (hs ym)
  · let r : Rect.R d := ⟨q,yes⟩
    have sub := (placed_frontier b q).trans inGraph
    let g := put D b q.1
    have shape : Schoenflies.IsArcBetween (placed d b q) (g (Rect.arc r).start) (g (Rect.arc r).finish) := by
      change Schoenflies.IsArcBetween (g '' support d r.val) _ _
      rw [(Rect.spec r).1]
      exact Alpha.arcBetween_image g.toHomeomorph (Alpha.arc_upstream _)
    exact G.tiles_between fm shape sub (hm ⟨(r,false),pos_formula (Rect.point b (r,false))⟩)
      (hm ⟨(r,true),pos_formula (Rect.point b (r,true))⟩)

theorem tile_level [Finite E] {b : Bool} (G : Mesh (skeleton D b) M E) (fm : M.Finite)
    (hs : (Physical.sites (d.cuts b) : Set Plane)⊆M) (hm : tips d b⊆M) (p : Pieces d) :
    Tiled G (level p b) := by
  intro x hx
  obtain ⟨q,hq,hx⟩ := (in_level p b x).mp hx
  obtain ⟨e,ex,eq⟩ := tile_slot G fm hs hm q x hx
  exact ⟨e,ex,fun z hz => (in_level p b z).mpr ⟨q,hq,eq hz⟩⟩

theorem mark_or_middle (b : Bool) {x : Plane} (h : x∈skeleton D b) :
    (∃ q : Pieces d, x∈placed d b q) ∨ (∃ v : Visit d, x∈middle b v) := by
  have owner : ∃ i, x∈frontier (piece D b i) := by
    rcases h with rim|inside
    · let H := partition D b
      obtain ⟨i,hi⟩ := mem_iUnion.mp (H.cover.ge (H.closed_host.closure_eq.le rim.1))
      refine ⟨i,?_⟩
      rw [(H.closed i).frontier_eq]
      exact ⟨hi,fun h => rim.2 (interior_mono (H.subset_host i) h)⟩
    · exact mem_iUnion.mp inside
  obtain ⟨i,hi⟩ := owner
  obtain ⟨z,hz,rfl⟩ := (put_frontier b i).ge hi
  by_cases live : z∈remaining d i
  · obtain ⟨j,jh,_⟩ := (unique_piece d i z).mp live
    exact Or.inl ⟨⟨i,j⟩,z,jh,rfl⟩
  · have onMid : z∈⋃ j : Index d i, mid d i j \ {l d i j,r d i j} := by
      by_contra out; exact live ⟨hz,out⟩
    obtain ⟨v,hv⟩ := mem_iUnion.mp onMid
    exact Or.inr ⟨v.val,z,hv.1,by rw [v.2]⟩

/-- At every old vertex in this *particular* real component, every real
incident arm remains. No separation of the old marks from arbitrarily
chosen auxiliary subdivisions is assumed. -/
theorem old_full [Finite E] {b : Bool} (G : Mesh (skeleton D b) M E) (fm : M.Finite)
    (hs : (Physical.sites (d.cuts b) : Set Plane)⊆M) (hm : tips d b⊆M) (p : Pieces d)
    {x : Plane} (live : x∈level p b) (old : x∉range (Rect.coord p b)) (e : E)
    (atx : x∈(G.edge e).carrier) : (G.edge e).carrier⊆level p b := by
  obtain ⟨y,hy⟩ := (Alpha.arc_upstream (G.edge e)).isConnected_diff.nonempty
  rcases mark_or_middle (d:=d) b (G.sub e hy.1) with ⟨q,qy⟩|⟨v,vy⟩
  · have all := (tile_slot G fm hs hm q).on_open e hy qy
    have hit := linked_of_placed live (all atx)
    exact fun z hz => (in_level p b z).mpr ⟨q,hit,all hz⟩
  · have midx := (tile_middle G fm hm v).on_open e hy vy atx
    have inTips : x∈tips d b := (middle_hits_end p b v midx live).elim
      (fun eq => eq ▸ mark_time b v false) (fun eq => eq ▸ mark_time b v true)
    exact (old ((component_tips p b x).mpr ⟨inTips,live⟩)).elim

/-- A trim tip has an incident physical edge on each side of the cut:
one wholly in the real remaining component, and one not retained. -/
theorem cut_both [Finite E] {b : Bool} (G : Mesh (skeleton D b) M E) (fm : M.Finite)
    (hs : (Physical.sites (d.cuts b) : Set Plane)⊆M) (hm : tips d b⊆M) (p : Pieces d)
    {x : Plane} (cut : x∈range (Rect.coord p b)) :
    (∃ i,x∈(G.edge i).carrier ∧ (G.edge i).carrier⊆level p b) ∧
    (∃ j,x∈(G.edge j).carrier ∧ ¬(G.edge j).carrier⊆level p b) := by
  obtain ⟨tip,here⟩ := (component_tips p b x).mp cut
  refine ⟨tile_level G fm hs hm p x here,?_⟩
  obtain ⟨v,k,hx⟩ := time_at_mark b tip
  obtain ⟨j,hj,jm⟩ := tile_middle G fm hm v x (hx ▸ mid_mem b v k)
  refine ⟨j,hj,?_⟩
  intro all
  obtain ⟨y,hy⟩ := (Alpha.arc_upstream (G.edge j)).isConnected_diff.nonempty
  have inTips : y∈tips d b := (middle_hits_end p b v (jm hy.1) (all hy.1)).elim
    (fun eq => eq ▸ mark_time b v false) (fun eq => eq ▸ mark_time b v true)
  exact disjoint_left.mp (G.free j) hy (hm inTips)

#print axioms tile_slot
#print axioms old_full
#print axioms cut_both
end RegularJordan.ActualSlots.HLevel
