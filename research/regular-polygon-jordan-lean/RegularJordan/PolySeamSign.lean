import RegularJordan.PolyGermKernel
import JordanDissection.PolygonalCoordinates
import PortedPolygonal.Chunk003

/-! Two actual disjoint interiors admitting positive-left germs at a
single common point have opposite *unit* boundary vectors.  It is not
necessary for the two supplied straight strips to have equal lengths or
the same endpoints, or even to supply collinearity separately. -/
noncomputable section
namespace CurvedJ3.PolyReplace.SeamSign
open Set Metric JordanDissection.PolygonalCoordinates PolygonDissection
open PolygonDissection.ProblemStatement
abbrev V := ℝ×ℝ

theorem signed_ray (p u z : V) :
    CellOrientation.signedLine p (p+u) z=GermKernel.signed p u z := by
  dsimp [CellOrientation.signedLine,AffineSectorTransport.det,GermKernel.signed]; ring

theorem old_left {K : Set V} {p u : V} (h : CellOrientation.SideAt K p (p+u) p true) :
    GermKernel.Germ K p u := by
  obtain ⟨U,o,m,f⟩ := h
  refine ⟨U,o,m,fun z hz => ?_⟩
  rw [←signed_ray]; exact f z hz

theorem antipodal {P Q : Set V} (hd : Disjoint (interior P) (interior Q))
    (p u v : V) (hu : u.1^2+u.2^2=1) (hv : v.1^2+v.2^2=1)
    (pu : CellOrientation.SideAt P p (p+u) p true)
    (qv : CellOrientation.SideAt Q p (p+v) p true) : u= -v :=
  GermKernel.antipodal hd p u v hu hv (old_left pu) (old_left qv)

def Left (K : Set EPlane) (p u : EPlane) :=
  CellOrientation.SideAt (coords '' K) (coords p) (coords p+coords u) (coords p) true

theorem sq_norm (u : EPlane) : (coords u).1^2+(coords u).2^2=‖u‖^2 := by
  simpa [sqDist,coords_apply] using sqDist_coords u 0

theorem actual_antipodal {P Q : Set EPlane} (hd : Disjoint (interior P) (interior Q))
    (p u v : EPlane) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (pu : Left P p u) (qv : Left Q p v) : u= -v := by
  have hd' : Disjoint (interior (coords '' P)) (interior (coords '' Q)) := by
    rw [←coords.image_interior,←coords.image_interior]
    apply disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
    exact disjoint_left.mp hd hz (coords.injective he ▸ hw)
  have hu' : (coords u).1^2+(coords u).2^2=1 := by rw [sq_norm,hu]; norm_num
  have hv' : (coords v).1^2+(coords v).2^2=1 := by rw [sq_norm,hv]; norm_num
  apply coords.injective
  exact antipodal hd' (coords p) (coords u) (coords v) hu' hv' pu qv

theorem wall {K : Set V} (p u v : V) (hu : u.1^2+u.2^2=1) (hv : v.1^2+v.2^2=1)
    (ku : CellOrientation.SideAt K p (p+u) p true)
    (side : ∀ z∈K,0≤CellOrientation.signedLine p (p+v) z) : u=v := by
  apply GermKernel.wall p u v hu hv (old_left ku)
  intro z hz; rw [←signed_ray]; exact side z hz

theorem actual_wall {K H : Set EPlane} (inHost : K⊆H) (p u v : EPlane)
    (hu : ‖u‖=1) (hv : ‖v‖=1) (ku : Left K p u)
    (side : ∀ z∈H,0≤CellOrientation.signedLine (coords p) (coords p+coords v) (coords z)) :
    u=v := by
  apply coords.injective
  apply wall (coords p) (coords u) (coords v)
  · rw [sq_norm,hu]; norm_num
  · rw [sq_norm,hv]; norm_num
  · exact ku
  · rintro _ ⟨y,hy,rfl⟩
    exact side y (inHost hy)

end CurvedJ3.PolyReplace.SeamSign
#print axioms CurvedJ3.PolyReplace.SeamSign.actual_antipodal

#print axioms CurvedJ3.PolyReplace.SeamSign.actual_wall
