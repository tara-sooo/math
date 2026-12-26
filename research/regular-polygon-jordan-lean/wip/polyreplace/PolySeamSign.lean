import JordanDissection.PolygonalVolume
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

theorem antipodal {P Q : Set V} (hd : Disjoint (interior P) (interior Q))
    (p u v : V) (hu : u.1^2+u.2^2=1) (hv : v.1^2+v.2^2=1)
    (pu : CellOrientation.SideAt P p (p+u) p true)
    (qv : CellOrientation.SideAt Q p (p+v) p true) : u= -v := by
  by_contra ne
  have pos : 0<(u.1+v.1)^2+(u.2+v.2)^2 := by
    by_contra! hn
    have e1 : (u.1+v.1)^2=0 := by linarith [sq_nonneg (u.1+v.1),sq_nonneg (u.2+v.2)]
    have e2 : (u.2+v.2)^2=0 := by linarith [sq_nonneg (u.1+v.1),sq_nonneg (u.2+v.2)]
    have h1 := sq_eq_zero_iff.mp e1
    have h2 := sq_eq_zero_iff.mp e2
    apply ne; apply Prod.ext
    · change u.1= -v.1; linarith only [h1]
    · change u.2= -v.2; linarith only [h2]
  have posU : 0<u.1*(u.1+v.1)+u.2*(u.2+v.2) := by nlinarith only [hu,hv,pos]
  have posV : 0<v.1*(u.1+v.1)+v.2*(u.2+v.2) := by nlinarith only [hu,hv,pos]
  let f (t : ℝ) : V := (p.1-t*(u.2+v.2),p.2+t*(u.1+v.1))
  have fc : Continuous f := by dsimp [f]; fun_prop
  have zero : f 0=p := by ext <;> simp [f]
  obtain ⟨U,uo,up,ug⟩ := pu
  obtain ⟨V',vo,vp,vg⟩ := qv
  have ho := (uo.inter vo).preimage fc
  have hm : (0:ℝ)∈f ⁻¹' (U∩V') := by rw [mem_preimage,zero]; exact ⟨up,vp⟩
  obtain ⟨r,hr,within⟩ := Metric.isOpen_iff.mp ho _ hm
  let t := r/2
  have ht : 0<t := half_pos hr
  have hz : f t∈U∩V' := within (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]; exact half_lt_self hr)
  have su : CellOrientation.signedLine p (p+u) (f t)=t*(u.1*(u.1+v.1)+u.2*(u.2+v.2)) := by
    dsimp [CellOrientation.signedLine,AffineSectorTransport.det,f]; ring
  have sv : CellOrientation.signedLine p (p+v) (f t)=t*(v.1*(u.1+v.1)+v.2*(u.2+v.2)) := by
    dsimp [CellOrientation.signedLine,AffineSectorTransport.det,f]; ring
  exact disjoint_left.mp hd ((ug _ hz.1).mpr (su.symm ▸ mul_pos ht posU))
    ((vg _ hz.2).mpr (sv.symm ▸ mul_pos ht posV))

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

/-- A true positive-left piece germ in a closed left supporting half-plane
must point forward along that wall, not just parallel to it. The host
need not supply a second side germ or a boundary-length comparison. -/
theorem wall {K : Set V} (p u v : V) (hu : u.1^2+u.2^2=1) (hv : v.1^2+v.2^2=1)
    (ku : CellOrientation.SideAt K p (p+u) p true)
    (side : ∀ z∈K,0≤CellOrientation.signedLine p (p+v) z) : u=v := by
  let negHalf := {z : V | 0<CellOrientation.signedLine p (p+(-v)) z}
  have op : IsOpen negHalf := by
    apply isOpen_lt continuous_const
    dsimp [CellOrientation.signedLine,AffineSectorTransport.det]
    fun_prop
  have law (z : V) : CellOrientation.signedLine p (p+(-v)) z=
      -CellOrientation.signedLine p (p+v) z := by
    dsimp [CellOrientation.signedLine,AffineSectorTransport.det]; ring
  have dis : Disjoint (interior K) (interior negHalf) := by
    apply disjoint_left.mpr
    intro z hz hy
    have neg : 0<CellOrientation.signedLine p (p+(-v)) z := interior_subset hy
    rw [law] at neg
    linarith only [neg,side z (interior_subset hz)]
  have b : CellOrientation.SideAt negHalf p (p+(-v)) p true := by
    refine ⟨univ,isOpen_univ,mem_univ _,?_⟩
    intro z _
    rw [op.interior_eq]
    rfl
  have nv : (-v).1^2+(-v).2^2=1 := by
    change (-v.1)^2+(-v.2)^2=1; nlinarith only [hv]
  simpa only [neg_neg] using antipodal dis p u (-v) hu nv ku b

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
