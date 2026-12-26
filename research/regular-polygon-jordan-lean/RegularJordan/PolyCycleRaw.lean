import Schoenflies.Realization
import PortedPolygonal.Chunk003
import JordanDissection.PolygonalVolume

/-! Use the actual polygon's cyclic realization, not a supplied rotation
system. The ported orientation theorem allows redundant collinear edges;
our realized polygon even has genuine corners. -/
noncomputable section
open Set Schoenflies JordanDissection.PolygonalCoordinates
open PolygonDissection PolygonDissection.ProblemStatement
namespace CurvedJ3.PolyReplace
namespace CycleRaw
def zi {m : ℕ} (i : Fin (m+3)) : ZMod (m+3) := i

theorem zi_next {m : ℕ} (i : Fin (m+3)) : zi (next i) = zi i + 1 := by
  apply Fin.ext
  change (i.val+1)%(m+3)=(i.val+(1 : Fin (m+3)).val)%(m+3)
  simp only [Fin.val_one]

def preVertex {m : ℕ} (R : PrePolygon m) (i : Fin (m+3)) := coords (R.vertex (zi i))

theorem pre_edge_image {m : ℕ} (R : PrePolygon m) (i : Fin (m+3)) :
    edge (preVertex R) i=coords '' segment ℝ (R.vertex (zi i)) (R.vertex (zi i+1)) := by
  rw [coords_segment]
  change segment ℝ (coords (R.vertex (zi i))) (coords (R.vertex (zi (next i))))=_
  rw [zi_next]

theorem pre_realization_raw {m : ℕ} (R : PrePolygon m) {A : Set EPlane}
    (h : frontier A=R.carrier) :
    Function.Injective (preVertex R) ∧ frontier (coords '' A)=⋃ i,edge (preVertex R) i ∧
    ∀ k l, k≠l→∀ x∈edge (preVertex R) k ∩ edge (preVertex R) l,
    (x=preVertex R k ∨ x=preVertex R (next k)) ∧ (x=preVertex R l ∨ x=preVertex R (next l)) := by
  refine ⟨fun _ _ eq => R.vertex_inj (coords.injective eq),?_,?_⟩
  · rw [←coords.image_frontier,h]
    change coords '' (⋃ i : Fin (m+3),segment ℝ (R.vertex (zi i)) (R.vertex (zi i+1)))=_
    rw [image_iUnion]
    exact iUnion_congr fun i => (pre_edge_image R i).symm
  · intro i j ne x hx
    rw [pre_edge_image,pre_edge_image] at hx
    obtain ⟨p,hp,rfl⟩ := hx.1
    obtain ⟨q,hq,hqp⟩ := hx.2
    have he : q=p := coords.injective hqp
    subst q
    have hi := R.edges_meet (zi i) (zi j) (fun h => ne h) ⟨hp,hq⟩
    have hj := R.edges_meet (zi j) (zi i) (fun h => ne h.symm) ⟨hq,hp⟩
    have endpoints (u : Fin (m+3)) (hu : p ∈ ({R.vertex (zi u), R.vertex (zi u+1)} : Set EPlane)) :
        coords p=preVertex R u ∨ coords p=preVertex R (next u) := by
      rcases hu with h|h
      · exact Or.inl (congrArg coords h)
      · exact Or.inr (by rw [preVertex,zi_next]; exact congrArg coords h)
    exact ⟨endpoints i hi,endpoints j hj⟩

def vertex {m : ℕ} (R : ClosedPolygon m) (i : Fin (m+3)) := preVertex R.toPre i

theorem realization_raw {m : ℕ} (R : ClosedPolygon m) {A : Set EPlane}
    (h : frontier A=R.carrier) :
    Function.Injective (vertex R) ∧ frontier (coords '' A)=⋃ i,edge (vertex R) i ∧
    ∀ k l, k≠l→∀ x∈edge (vertex R) k ∩ edge (vertex R) l,
    (x=vertex R k ∨ x=vertex R (next k)) ∧ (x=vertex R l ∨ x=vertex R (next l)) :=
  pre_realization_raw R.toPre h

theorem bit_of_pre {m : ℕ} (R : PrePolygon m) {A : Set EPlane}
    (h : frontier A=R.carrier) (hc : IsClosed A) (hreg : closure (interior A)=A) :
    ∃ b : Bool,∀ (i : Fin (m+3)) (t : ℝ),0<t → t<1 →
      CellOrientation.SideAt (coords '' A) (preVertex R i) (preVertex R (next i))
        (GeometricSubdivision.edgePoint (preVertex R i) (preVertex R (next i)) t) b := by
  obtain ⟨hv,hb,hs⟩ := pre_realization_raw R h
  have reg : closure (interior (coords '' A))=coords '' A := by
    rw [←coords.image_interior,←coords.image_closure,hreg]
  exact CornerOrientation.raw_face_side _ (preVertex R) (by omega) hv hb hs (coords.isClosedMap _ hc) reg

/-- A literal, globally consistent interior-left/right bit along every
open edge in a cyclic traversal of the chosen polygonal drawing. -/
theorem bit_of_polygon {A : Set EPlane} (hJ : Schoenflies.IsJordanCurve (frontier A))
    (hp : Schoenflies.IsPolygonal (frontier A)) (hc : IsClosed A)
    (hreg : closure (interior A)=A) :
    ∃ (m : ℕ) (R : ClosedPolygon m) (b : Bool), R.carrier=frontier A ∧
      ∀ (k : Fin (m+3)) (t : ℝ), 0<t → t<1 →
      CellOrientation.SideAt (coords '' A) (vertex R k) (vertex R (next k))
        (GeometricSubdivision.edgePoint (vertex R k) (vertex R (next k)) t) b := by
  obtain ⟨m,R,hR⟩ := Schoenflies.exists_closedPolygon hJ hp
  obtain ⟨hv,hb,hs⟩ := realization_raw R hR.symm
  have reg : closure (interior (coords '' A))=coords '' A := by
    rw [←coords.image_interior,←coords.image_closure,hreg]
  obtain ⟨b,hbit⟩ := CornerOrientation.raw_face_side _ (vertex R) (by omega)
    hv hb hs (coords.isClosedMap _ hc) reg
  exact ⟨m,R,b,hR,hbit⟩
end CycleRaw
end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.CycleRaw.bit_of_polygon
