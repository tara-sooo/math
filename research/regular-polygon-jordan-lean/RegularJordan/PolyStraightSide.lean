import CurvedJ3.PhysicalSkeleton
import JordanDissection.PolygonalVolume
import PortedPolygonal.Chunk003

/-! Along any actual straight open part of a Jordan-piece frontier the
old side exists and is constant. An entire open segment can consequently
be read using any one of its test points; no smoothness or angle
assumption is made on the rest of the boundary. -/
noncomputable section
open Set CurvedDudeney JordanDissection.PolygonalCoordinates
open PolygonDissection PolygonDissection.ProblemStatement
namespace CurvedJ3.PolyReplace.StraightSide
open GeometricSubdivision

def Along (K : Set (ℝ×ℝ)) (a b : ℝ×ℝ) (l : Bool) : Prop :=
  ∀ t : ℝ,0<t→t<1→CellOrientation.SideAt K a b (edgePoint a b t) l

theorem coordinates (a b : EPlane) (u : ℝ) :
    coords (AffineMap.lineMap a b u)=edgePoint (coords a) (coords b) u := by
  apply Prod.ext <;> simp [coords_apply,edgePoint,AffineMap.lineMap_apply] <;> ring

theorem exists_along {P : Set EPlane} (hP : IsJordanPiece P) {a b : EPlane} (hn : a≠b)
    (sub : segment ℝ a b ⊆frontier P) : ∃ l,Along (coords '' P) (coords a) (coords b) l := by
  have top := Alpha.jordanPieceTopology _ hP
  let A := Beta.segmentArc a b hn
  have arcEq : A.carrier=segment ℝ a b := Beta.segmentArc_carrier _ _ _
  have ends : A.start=a ∧ A.finish=b := ⟨Beta.segmentArc_start _ _ _,Beta.segmentArc_finish _ _ _⟩
  obtain ⟨U,opU,eqU⟩ := RegularPolygonJordan.Straight.arcOpen_in_curve A top.2.2.2.2
    (arcEq.le.trans sub)
  have rP : closure (interior (coords '' P))=coords '' P := by
    rw [←coords.image_interior,←coords.image_closure,top.2.2.2.1]
  apply CellOrientation.sideAt_constant _ _ _ (coords.injective.ne hn)
  intro t ht ht'
  let z := AffineMap.lineMap a b t
  have inside : z∈openSegment ℝ a b := by
    rw [openSegment_eq_image_lineMap]; exact ⟨t,⟨ht,ht'⟩,rfl⟩
  have zA : z∈Beta.arcOpen A := by
    refine ⟨arcEq.ge (openSegment_subset_segment _ _ _ inside),?_⟩
    rw [ends.1,ends.2]
    rintro (rz|rz)
    · exact hn (left_mem_openSegment_iff.mp (rz ▸ inside))
    · exact hn (right_mem_openSegment_iff.mp (rz ▸ inside))
  have zU := eqU.ge zA
  have pz : edgePoint (coords a) (coords b) t=coords z := (coordinates a b t).symm
  refine CellOrientation.sideAt_of_raw_neighborhood _ _ _ (coords.injective.ne hn)
    (coords.isClosedMap _ top.1.isClosed) rP t ht ht' ?_ (coords '' U)
    (coords.isOpenMap _ opU) ?_ ?_
  · rw [pz,←coords.image_frontier]; exact mem_image_of_mem _ zU.1
  · rw [pz]; exact mem_image_of_mem _ zU.2
  · rw [SimplePolygonLocal.edgeSet_eq_segment,←coords_segment,←coords.image_frontier]
    apply Subset.antisymm
    · rintro _ ⟨⟨y,yU,rfl⟩,hy⟩
      have yF := coords.injective.mem_set_image.mp hy
      exact ⟨mem_image_of_mem _ yU,mem_image_of_mem _ (arcEq.le (eqU.le ⟨yF,yU⟩).1)⟩
    · rintro _ ⟨u,⟨y,hy,rfl⟩⟩
      exact ⟨u,mem_image_of_mem _ (sub hy)⟩

theorem edge_interpolate (a b : ℝ×ℝ) (s t v : ℝ) :
    edgePoint (edgePoint a b s) (edgePoint a b t) v=edgePoint a b (s+v*(t-s)) := by
  apply Prod.ext <;> dsimp [edgePoint] <;> ring

theorem open_near_start (a b : EPlane) {r : ℝ} (hr : 0<r) :
    ∃ v : ℝ,0<v ∧ v<1 ∧ AffineMap.lineMap a b v∈Metric.ball a r := by
  have hc : Continuous (AffineMap.lineMap a b : ℝ→EPlane) := AffineMap.lineMap_continuous
  have hU : IsOpen ((AffineMap.lineMap a b : ℝ → EPlane) ⁻¹' Metric.ball a r) :=
    Metric.isOpen_ball.preimage hc
  have h0 : (0:ℝ)∈(AffineMap.lineMap a b) ⁻¹' Metric.ball a r := by
    simpa only [mem_preimage,AffineMap.lineMap_apply_zero] using Metric.mem_ball_self hr
  obtain ⟨s,hs,inc⟩ := Metric.isOpen_iff.mp hU _ h0
  let v := min (1/2:ℝ) (s/2)
  have hv : 0<v := lt_min (by norm_num) (half_pos hs)
  refine ⟨v,hv,lt_of_le_of_lt (min_le_left _ _) (by norm_num),inc ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hv]
  exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hs)

end CurvedJ3.PolyReplace.StraightSide
#print axioms CurvedJ3.PolyReplace.StraightSide.exists_along
