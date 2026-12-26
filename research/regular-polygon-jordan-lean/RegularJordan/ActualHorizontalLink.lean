import RegularJordan.ActualHorizontalSkeleton
import Schoenflies.SkeletonAccess
/-! The link of a physical vertex is connected even at a tangency. A
colour preserved across each of its incident real arms cannot separate
two sectors: the two unions of closed genuine faces would disconnect a
small punctured plane ball. No straightening or choice of local angular
coordinates is necessary. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.Horizontal
open Set CurvedDudeney RegularPolygonJordan.Physical
open scoped Classical
abbrev Face := Option (Fin 3)
variable {X M : Set Plane} {P : Fin 3 → Set Plane} {E : Type*}

def room (X : Set Plane) (P : Fin 3 → Set Plane) : Face → Set Plane
 | none => (interior X)ᶜ
 | some i => P i
theorem room_closed (h : Partition X P) (f : Face) : IsClosed (room X P f) := by
  cases f with | none => exact isOpen_interior.isClosed_compl | some i => exact h.closed i
theorem room_cover (h : Partition X P) (x : Plane) : ∃ f : Face,x∈room X P f := by
  by_cases hx : x∈X
  · obtain ⟨i,hi⟩ := mem_iUnion.mp (h.cover.ge hx)
    exact ⟨some i,hi⟩
  · exact ⟨none,fun hi => hx (interior_subset hi)⟩

theorem boundary_room (h : Partition X P) (f : Face) :
    neighborBoundary X P f⊆room X P f := by
  cases f with
  | none => exact fun _ hx => hx.2
  | some i => exact frontier_subset_closure.trans (h.closed i).closure_eq.le

theorem common_room (h : Partition X P) {f g : Face} (ne : f≠g) {y : Plane}
    (fy : y∈room X P f) (gy : y∈room X P g) :
    y∈neighborBoundary X P f ∧ y∈neighborBoundary X P g := by
  have rim (i : Fin 3) (hi : y∈P i) (out : y∉interior X) : y∈frontier X ∧ y∈frontier (P i) :=
    ⟨⟨subset_closure (h.subset_host i hi),out⟩,⟨subset_closure hi,fun yi=>out (interior_mono (h.subset_host i) yi)⟩⟩
  cases f with
  | none => cases g with
    | none => exact (ne rfl).elim
    | some j => exact rim j gy fy
  | some i => cases g with
    | none => exact (rim i fy gy).symm
    | some j =>
      have ij : i≠j := fun e => ne (congrArg some e)
      exact ⟨h.common_frontier ij fy gy,h.common_frontier ij.symm gy fy⟩

theorem face_data (h : Partition X P) (hx : IsJordanPiece X) (T : TwoCuts X P) (f : Face) :
    IsJordanCurve (neighborBoundary X P f) ∧ neighborBoundary X P f⊆skeleton X P ∧
      ∃ u∈sites T,∃ v∈sites T,u∈neighborBoundary X P f ∧ v∈neighborBoundary X P f ∧ u≠v := by
  cases f with
  | none =>
    obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp (show 1<(Alpha.firstEndpoints T).card by
      rw [Alpha.firstEndpoints_card]; decide)
    exact ⟨(Alpha.jordanPieceTopology X hx).2.2.2.2,subset_union_left,u,(firstEndpoint_site h T hu).1,
      v,(firstEndpoint_site h T hv).1,Alpha.firstEndpoints_frontier T hu,Alpha.firstEndpoints_frontier T hv,ne⟩
  | some i =>
    exact ⟨(Alpha.jordanPieceTopology _ (h.jordan i)).2.2.2.2,
      (subset_iUnion (fun k=>frontier (P k)) i).trans subset_union_right,two_anchors h T i⟩

theorem Mesh.tiles_face [Finite E] (G : Mesh (skeleton X P) M E) (h : Partition X P)
    (hx : IsJordanPiece X) (T : TwoCuts X P) (fm : M.Finite) (hs : (sites T : Set Plane)⊆M) (f : Face) :
    Tiled G (neighborBoundary X P f) := by
  obtain ⟨curve,sub,u,us,v,vs,uc,vc,ne⟩ := face_data h hx T f
  exact G.tiles_circle fm curve sub uc vc ne (hs us) (hs vs)

theorem face_approach (h : Partition X P) (hx : IsJordanPiece X) (T : TwoCuts X P) (f : Face)
    {x : Plane} (fx : x∈neighborBoundary X P f) : x∈closure (room X P f \ {x}) := by
  obtain ⟨curve,_,u,_,v,_,uc,vc,ne⟩ := face_data h hx T f
  have other : ∃ y∈neighborBoundary X P f,x≠y := by
    by_cases e : x=u
    · exact ⟨v,vc,e ▸ ne⟩
    · exact ⟨u,uc,e⟩
  obtain ⟨y,yc,ne'⟩ := other
  obtain ⟨A,B,ha,_,eq,_⟩ := (Alpha.jordanCurve_iff_upstream.mp curve).two_arcs fx yc ne'
  apply closure_mono (s:=A \ {x,y}) _ ha.left_mem_closure_diff
  exact fun z hz => ⟨boundary_room h f (eq.le (Or.inl hz.1)),
    fun zy => hz.2 (Or.inl (mem_singleton_iff.mp zy))⟩

/-- Equality of the colours on real closed-edge adjacencies is sufficient
for equality on every incident real face at an actual retained vertex. -/
theorem Mesh.star_color [Finite E] (G : Mesh (skeleton X P) M E) (h : Partition X P)
    (hx : IsJordanPiece X) (T : TwoCuts X P) (fm : M.Finite) (hs : (sites T : Set Plane)⊆M)
    (x : Plane) (color : Face → Bool)
    (across : ∀ e, x∈(G.edge e).carrier → ∀ f g : Face,
      (G.edge e).carrier⊆neighborBoundary X P f → (G.edge e).carrier⊆neighborBoundary X P g → color f=color g)
    {f g : Face} (xf : x∈neighborBoundary X P f) (xg : x∈neighborBoundary X P g) :
    color f=color g := by
  classical
  let notHere := ⋃ i : {e : E // x∉(G.edge e).carrier}, (G.edge i.1).carrier
  have nc : IsClosed notHere := isClosed_iUnion_of_finite fun i => (Alpha.arc_upstream (G.edge i.1)).isArc.isClosed
  let bad := (M \ {x}) ∪ notHere
  have bc : IsClosed bad := (fm.subset sdiff_subset).isClosed.union nc
  have nx : x∉bad := by
    rintro (m|old)
    · exact m.2 rfl
    · obtain ⟨i,hi⟩ := mem_iUnion.mp old; exact i.2 hi
  obtain ⟨r,hr,near⟩ := Metric.isOpen_iff.mp bc.isOpen_compl x nx
  let U := Metric.ball x r \ {x}
  have uc : IsPreconnected U := (Schoenflies.isConnected_ball_diff_singleton (x:=x) hr).isPreconnected
  have same {y : Plane} (yu : y∈U) {a c : Face} (ya : y∈room X P a) (yc : y∈room X P c) :
      color a=color c := by
    by_cases eq : a=c
    · exact congrArg color eq
    obtain ⟨ab,cb⟩ := common_room h eq ya yc
    have no : y∉bad := near yu.1
    have ym : y∉M := fun m => no (Or.inl ⟨m,yu.2⟩)
    obtain ⟨e,ey⟩ := G.cover y ((face_data h hx T a).2.1 ab)
    have ex : x∈(G.edge e).carrier := by
      by_contra out
      exact no (Or.inr (mem_iUnion.mpr ⟨⟨e,out⟩,ey⟩))
    exact across e ex a c ((G.tiles_face h hx T fm hs a).on_open e (G.open_of_off e ey ym) ab)
      ((G.tiles_face h hx T fm hs c).on_open e (G.open_of_off e ey ym) cb)
  let A := ⋃ i : {i : Face // color i=color f}, room X P i.1
  let B := ⋃ i : {i : Face // color i≠color f}, room X P i.1
  have ac : IsClosed A := isClosed_iUnion_of_finite (fun i => room_closed h i.1)
  have bc' : IsClosed B := isClosed_iUnion_of_finite (fun i => room_closed h i.1)
  have cov : U⊆A∪B := by
    intro y _
    obtain ⟨i,yi⟩ := room_cover h y
    by_cases v : color i=color f
    · exact Or.inl (mem_iUnion.mpr ⟨⟨i,v⟩,yi⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i,v⟩,yi⟩)
  by_contra neq
  have touch (k : Face) (hk : x∈neighborBoundary X P k) : (U∩room X P k).Nonempty := by
    obtain ⟨y,hy,dist⟩ := Metric.mem_closure_iff.mp (face_approach h hx T k hk) r hr
    exact ⟨y,⟨(by simpa only [Metric.mem_ball,dist_comm] using dist),hy.2⟩,hy.1⟩
  obtain ⟨y,yu,yr⟩ := touch f xf
  obtain ⟨z,zu,zr⟩ := touch g xg
  obtain ⟨w,wu,wa,wb⟩ := isPreconnected_closed_iff.mp uc A B ac bc' cov
    ⟨y,yu,mem_iUnion.mpr ⟨⟨f,rfl⟩,yr⟩⟩ ⟨z,zu,mem_iUnion.mpr ⟨⟨g,Ne.symm neq⟩,zr⟩⟩
  obtain ⟨i,wi⟩ := mem_iUnion.mp wa
  obtain ⟨j,wj⟩ := mem_iUnion.mp wb
  exact j.2 ((same wu wj wi).trans i.2)

#print axioms Mesh.star_color
end RegularJordan.Horizontal
