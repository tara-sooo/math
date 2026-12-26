import RegularJordan.PolyCycleRaw
import RegularJordan.PolyOneOwnerCollars

/-! One bit on a single genuine oriented owner circle, not independent choices
at its straight observation collars. The cyclic presentation lives on the PL
model. Its entire traversal is pulled back along the homeomorphism which fixes
the old observed arcs pointwise. The side asserted below is membership in
the interior of the *old* owner, in the same geometric plane. -/
noncomputable section
open Set Metric CurvedDudeney CurvedDudeney.Alpha
open JordanDissection.PolygonalCoordinates
open PolygonDissection PolygonDissection.ProblemStatement
namespace CurvedJ3.PolyReplace
namespace CycleRaw

theorem plane_edge_coord (a b : EPlane) (t : ℝ) :
    coords (AffineMap.lineMap a b t)=GeometricSubdivision.edgePoint (coords a) (coords b) t := by
  apply Prod.ext <;> simp [coords_apply,GeometricSubdivision.edgePoint,AffineMap.lineMap_apply] <;> ring

theorem point_on_open_edge {m : ℕ} (R : Schoenflies.ClosedPolygon m) (x : EPlane)
    (hx : x∈R.carrier) (straight : Schoenflies.IsStraightAt R.carrier x) :
    ∃ (k : Fin (m+3)) (t : ℝ), 0<t ∧ t<1 ∧
      coords x=GeometricSubdivision.edgePoint (vertex R k) (vertex R (next k)) t := by
  obtain ⟨k,hk⟩ := mem_iUnion.mp hx
  have ne (j : ZMod (m+3)) : R.vertex j≠x := fun eq =>
    (R.isCornerAt_vertex j).2 (eq ▸ straight)
  have ho := mem_openSegment_of_ne_left_right (ne k) (ne (k+1)) hk
  rw [openSegment_eq_image_lineMap] at ho
  obtain ⟨t,ht,htx⟩ := ho
  refine ⟨k,t,ht.1,ht.2,?_⟩
  change coords x=GeometricSubdivision.edgePoint (coords (R.vertex (zi k))) (coords (R.vertex (zi (next k)))) t
  rw [zi_next,←plane_edge_coord]
  exact congrArg coords htx.symm

theorem sideAt_of_same_interior_near {A B : Set EPlane} {a b : ℝ×ℝ} {x : EPlane}
    {bit : Bool} {r : ℝ} (hr : 0<r)
    (same : ∀ y∈ball x r,y∈interior A ↔ y∈interior B)
    (sb : CellOrientation.SideAt (coords '' B) a b (coords x) bit) :
    CellOrientation.SideAt (coords '' A) a b (coords x) bit := by
  obtain ⟨U,ho,hx,hside⟩ := sb
  refine ⟨U ∩ coords '' ball x r,ho.inter (coords.isOpenMap _ isOpen_ball),
    ⟨hx,mem_image_of_mem coords (mem_ball_self hr)⟩,?_⟩
  rintro z ⟨hz,⟨y,hy,rfl⟩⟩
  have he : coords y∈interior (coords '' A) ↔ coords y∈interior (coords '' B) := by
    rw [←coords.image_interior,←coords.image_interior,
      coords.injective.mem_set_image,coords.injective.mem_set_image]
    exact same y hy
  exact he.trans (hside _ hz)

theorem original_owner_common_bit {E I : Type*} [Finite E] [Finite I]
    (P : Set EPlane) (hp : IsJordanPiece P) (A : E→Arc)
    (cover : (⋃ e,(A e).carrier)=frontier P)
    (cross : ∀ e f,e≠f→∀ x∈(A e).carrier,x∈(A f).carrier→
      (x=(A e).start ∨ x=(A e).finish) ∧ (x=(A f).start ∨ x=(A f).finish))
    (edge : I→E) (x : I→EPlane) (straight : ∀ i,(A (edge i)).IsStraight)
    (center : ∀ i,x i∈Beta.arcOpen (A (edge i))) :
    ∃ (m : ℕ) (R : Schoenflies.ClosedPolygon m) (bit : Bool) (h : ↥(frontier P) ≃ₜ ↥R.carrier),
      (∀ i y,y∈(A (edge i)).carrier→∀ hy : y∈frontier P,(h ⟨y,hy⟩).val=y) ∧
      ∀ i,∃ (k : Fin (m+3)) (t : ℝ), 0<t ∧ t<1 ∧
        coords (x i)=GeometricSubdivision.edgePoint (vertex R k) (vertex R (next k)) t ∧
        CellOrientation.SideAt (coords '' P) (vertex R k) (vertex R (next k)) (coords (x i)) bit := by
  obtain ⟨Q,hQ,hpoly,⟨b,bfix⟩,localQ⟩ := single_owner_retains_collars P hp A cover cross edge x straight center
  have qt := jordanPieceTopology _ hQ
  obtain ⟨m,R,bit,hR,rb⟩ := bit_of_polygon
    (jordanCurve_iff_upstream.mp qt.2.2.2.2) hpoly qt.1.isClosed qt.2.2.2.1
  let h := b.trans (Homeomorph.setCongr hR.symm)
  refine ⟨m,R,bit,h,fun i y hy hyp => bfix i y hy hyp,?_⟩
  intro i
  have xp : x i∈frontier P := cover.le (mem_iUnion.mpr ⟨edge i,(center i).1⟩)
  have oldfix := bfix i (x i) (center i).1 xp
  have hx : x i∈R.carrier := hR.ge (oldfix ▸ (b ⟨x i,xp⟩).property)
  obtain ⟨hs,r,hr,src⟩ := localQ i
  obtain ⟨k,t,ht,ht',eq⟩ := point_on_open_edge R _ hx (hR ▸ hs)
  refine ⟨k,t,ht,ht',eq,sideAt_of_same_interior_near hr src ?_⟩
  rw [eq]; exact rb k t ht ht'
end CycleRaw
end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.CycleRaw.original_owner_common_bit
