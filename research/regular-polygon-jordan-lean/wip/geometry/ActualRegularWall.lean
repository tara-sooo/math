import RegularJordan.ActualRegularChords
import JordanDissection.PolygonalRegularHosts
import PortedPolygonal.Chunk008

/-! In the actual regular host all material lies on the left of
every positively enumerated side. The normal support inequality is for
the convex hull, not for an independently supplied polygonal piece. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualRegularChords
open Set PolygonDissection PolygonDissection.Research.RowGraph
open JordanDissection.PolygonalCoordinates Rim
local notation "nxt" => PolygonDissection.ProblemStatement.next
def crossC (a b : ℂ) : ℝ := a.re*b.im-a.im*b.re
theorem mul_cross (u a b : ℂ) : crossC (u*a) (u*b)=Complex.normSq u*crossC a b := by
  simp only [crossC,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem forward_wall (c : ℂ) {u : ℂ} {n : ℕ} (hu : u≠0) (hn : 3≤n) (i : Fin n)
    {z : ℂ} (hz : RegularJordan.coord z∈host c u n) :
    0≤crossC (chord c u n i.val) (z-point c u n i.val) := by
  let a := u*(step n)^i.val
  let s := step n
  let w := (z-c)/a
  have ha : a≠0 := mul_ne_zero hu (pow_ne_zero _ (Complex.exp_ne_zero _))
  have im : 0<s.im := Aligned.step_pos hn
  have inp : RegularHull.pt z∈RegularHull.polygon c u n :=
    (coords_host c u n).le ⟨RegularJordan.coord z,hz,rfl⟩
  have wall := RegularHull.wall_le hu hn i inp
  change w.re+(1-s.re)/s.im*w.im≤1 at wall
  have eq : crossC (s-1) (w-1)=s.im*(1-(w.re+(1-s.re)/s.im*w.im)) := by
    simp only [crossC,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero]
    field_simp [im.ne']
    <;> ring
  have targ : z-point c u n i.val=a*(w-1) := by
    change z-(c+a)=a*((z-c)/a-1)
    field_simp [ha]
    <;> ring
  rw [chord_fact,targ,mul_cross,eq]
  exact mul_nonneg (Complex.normSq_nonneg _) (mul_nonneg im.le (sub_nonneg.mpr wall))

theorem actual_left (c : ℂ) {u : ℂ} {n : ℕ} (hu : u≠0) (hn : 3≤n) (i : Fin n)
    {x : CurvedDudeney.Plane} (hx : x∈host c u n) :
    0≤CellOrientation.signedLine (coords (vertex c u n i)) (coords (vertex c u n (nxt i))) (coords x) := by
  let z := Complex.orthonormalBasisOneI.repr.symm x
  have hz : RegularJordan.coord z=x := Complex.orthonormalBasisOneI.repr.apply_symm_apply x
  have k := forward_wall c hu hn i (hz.symm ▸ hx)
  rw [←hz]
  change 0≤crossC (point c u n (nxt i).val-point c u n i.val) (z-point c u n i.val)
  rw [nextPoint]
  exact k

/-- For a geometric side germ already known for an actual owner, being
on the closed left half-plane excludes the right-interior bit. -/
theorem bit_of_left (P : Set (ℝ×ℝ)) (a b : ℝ×ℝ) (ne : a≠b) (t : ℝ) {bit : Bool}
    (h : CellOrientation.SideAt P a b (GeometricSubdivision.edgePoint a b t) bit)
    (one : ∀ z∈P,0≤CellOrientation.signedLine a b z) : bit=true := by
  cases bit
  · obtain ⟨U,op,mem,sign⟩ := CellOrientation.sideAt_reverse _ _ _ _ _ h
    have swap : GeometricSubdivision.edgePoint b a (1-t)=GeometricSubdivision.edgePoint a b t := by
      apply Prod.ext <;> dsimp [GeometricSubdivision.edgePoint] <;> ring
    obtain ⟨z,hz,hpos⟩ := CellOrientation.positive_sample b a (1-t) ne.symm U op (swap.symm ▸ mem)
    have inside : z∈interior P := (sign z hz).mpr hpos
    have nonneg := one z (interior_subset inside)
    rw [CellOrientation.signedLine_reverse] at hpos
    linarith
  · rfl

#print axioms actual_left
#print axioms bit_of_left
end RegularJordan.ActualRegularChords
