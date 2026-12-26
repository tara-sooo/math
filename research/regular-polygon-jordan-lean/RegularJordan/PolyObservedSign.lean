import RegularJordan.PolyMarkedSide
import RegularJordan.PolySideTransfer
import RegularJordan.PolyStraightSide

/-! A genuine oriented elementary edge leaving a chosen observation
point, if it points in the forward half of the old straight arc,
determines the actual interior side all along that old arc. -/
noncomputable section
open Set Metric CurvedDudeney JordanDissection.PolygonalCoordinates
open PolygonDissection PolygonDissection.ProblemStatement
namespace CurvedJ3.PolyReplace.MarkedSide.Drawing
open GeometricSubdivision StraightSide
variable {E I : Type*} {P : Set EPlane} {A : E→Arc} {probe : I→E} {x : I→EPlane}
  {marks : Finset EPlane} (w : Drawing P A probe x marks)

theorem observed_positive (hp : IsJordanPiece P) {a b : EPlane} (ne : a≠b)
    (sub : segment ℝ a b ⊆ frontier P) (i : I) (j : Fin (w.m+3)) (s t : ℝ)
    (sl : 0 ≤ s) (th : t≤1) (st : s<t)
    (ctr : x i=w.raw.vertex (CycleRaw.zi j))
    (src : w.raw.vertex (CycleRaw.zi j)=AffineMap.lineMap a b s)
    (dst : w.raw.vertex (CycleRaw.zi (next j))=AffineMap.lineMap a b t) :
    Along (coords '' P) (coords a) (coords b) w.bit := by
  obtain ⟨c,hc⟩ := exists_along hp ne sub
  let p := w.raw.vertex (CycleRaw.zi j)
  let q := w.raw.vertex (CycleRaw.zi (next j))
  have pn : p≠q := by
    dsimp [p,q]; rw [CycleRaw.zi_next]; exact Schoenflies.PrePolygon.vertex_ne_succ _
  have es : coords p=edgePoint (coords a) (coords b) s := by rw [show p=_ from src,coordinates]
  have et : coords q=edgePoint (coords a) (coords b) t := by rw [show q=_ from dst,coordinates]
  obtain ⟨r,hr,ballSame⟩ := w.compared i
  obtain ⟨u,hu,hu',near⟩ := open_near_start p q hr
  let z := AffineMap.lineMap p q u
  have near' : z∈ball (x i) r := ctr.symm ▸ near
  obtain ⟨δ,hδ,within⟩ := Metric.isOpen_iff.mp isOpen_ball z near'
  have old : CellOrientation.SideAt (coords '' P) (coords p) (coords q)
      (coords z) w.bit := by
    apply CycleRaw.sideAt_of_same_interior_near hδ (fun y hy => ballSame y (within hy))
    rw [show coords z=edgePoint (coords p) (coords q) u from coordinates ..]
    exact w.side j u hu hu'
  have arg : 0<s+u*(t-s) ∧ s+u*(t-s)<1 := by
    constructor
    · linarith only [sl,mul_pos hu (sub_pos.mpr st)]
    · nlinarith only [th,mul_pos (sub_pos.mpr hu') (sub_pos.mpr st)]
  have atp : CellOrientation.SideAt (coords '' P) (coords a) (coords b)
      (edgePoint (coords p) (coords q) u) c := by
    rw [es,et,edge_interpolate]
    exact hc _ arg.1 arg.2
  have flat := CellOrientation.sideAt_subsegment _ _ _ _ s t st c atp
  rw [←es,←et] at flat
  rw [show coords z=edgePoint (coords p) (coords q) u from coordinates ..] at old
  have eq := CellOrientation.sideAt_unique _ _ _ u (coords.injective.ne pn) _ _ old flat
  exact eq.symm ▸ hc

theorem affine_mid_half (a b : EPlane) (v : ℝ) :
    AffineMap.lineMap (AffineMap.lineMap a b (1/2:ℝ)) b v=
      AffineMap.lineMap a b ((1/2:ℝ)+v*(1-1/2)) := by
  apply coords.injective
  rw [coordinates,coordinates,coordinates]
  have one : edgePoint (coords a) (coords b) 1=coords b := by
    rw [←coordinates,AffineMap.lineMap_apply_one]
  rw [← edge_interpolate, one]

/-- Membership of the outgoing raw edge in the old forward half is
enough: its successor is automatically strictly forward, because
consecutive raw vertices are distinct. -/
theorem positive_half (hp : IsJordanPiece P) {a b : EPlane} (ne : a≠b)
    (sub : segment ℝ a b⊆frontier P) (i : I)
    (ctr : x i=AffineMap.lineMap a b (1/2:ℝ))
    (same : ∀ y∈segment ℝ a b,w.move y=y)
    (leaves : w.Leaves (x i) (segment ℝ (x i) b)) :
    Along (coords '' P) (coords a) (coords b) w.bit := by
  have hx : x i∈segment ℝ a b := by
    rw [ctr,segment_eq_image_lineMap]
    exact ⟨1/2,⟨by norm_num,by norm_num⟩,rfl⟩
  have half : segment ℝ (x i) b⊆segment ℝ a b :=
    (convex_segment a b).segment_subset hx (right_mem_segment ℝ _ _)
  obtain ⟨j,hj,edge⟩ := leaves
  have fid : w.raw.vertex j=x i := hj.trans (same _ hx)
  have ends : w.raw.vertex (j+1)∈segment ℝ (x i) b := by
    obtain ⟨v,hv,eq⟩ := edge (right_mem_segment ℝ _ _)
    exact ((same v (half hv)).symm.trans eq) ▸ hv
  rw [segment_eq_image_lineMap] at ends
  obtain ⟨v,hv,eq⟩ := ends
  have pos : 0<v := hv.1.lt_of_ne (fun h => by
    subst v; rw [AffineMap.lineMap_apply_zero] at eq
    exact (Schoenflies.PrePolygon.vertex_ne_succ j) (fid.trans eq))
  have eq' : w.raw.vertex (j+1)=
      AffineMap.lineMap a b ((1/2:ℝ)+v*(1-1/2)) := by
    rw [←eq,ctr,affine_mid_half]
  apply observed_positive w hp ne sub i j (1/2) ((1/2:ℝ)+v*(1-1/2)) (by norm_num)
    (by linarith only [hv.2]) (by linarith only [pos]) fid.symm (fid.trans ctr)
  rw [CycleRaw.zi_next]
  exact eq'

end CurvedJ3.PolyReplace.MarkedSide.Drawing
#print axioms CurvedJ3.PolyReplace.MarkedSide.Drawing.positive_half
