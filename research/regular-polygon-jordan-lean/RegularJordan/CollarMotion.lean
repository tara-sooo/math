import RegularJordan.HostCorners
import JordanDissection.PolygonalCoordinates
import PortedPolygonal.Chunk005
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Geometry.Euclidean.Angle.Oriented.Basic

/-! Single orientation sign for one original material, in the same two
models. The signed determinant used for the planar interior-side test
agrees with the action on the actual Euclidean complex orientation. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.CollarMotion
open CurvedDudeney Set PolygonDissection JordanDissection.PolygonalCoordinates
open scoped Classical ComplexConjugate
attribute [local instance] Complex.finrank_real_complex_fact
abbrev Z : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
theorem reZ (p : Plane) : (Z p).re=(coords p).1 := by
  obtain ⟨z,rfl⟩ := Complex.orthonormalBasisOneI.repr.surjective p
  rw [show Z (Complex.orthonormalBasisOneI.repr z)=z from Complex.orthonormalBasisOneI.repr.symm_apply_apply _]
  rfl
theorem imZ (p : Plane) : (Z p).im=(coords p).2 := by
  obtain ⟨z,rfl⟩ := Complex.orthonormalBasisOneI.repr.surjective p
  rw [show Z (Complex.orthonormalBasisOneI.repr z)=z from Complex.orthonormalBasisOneI.repr.symm_apply_apply _]
  rfl

def inComplex (f : Plane ≃ᵢ Plane) : ℂ ≃ᵢ ℂ :=
  (Z.symm.toIsometryEquiv.trans f).trans Z.toIsometryEquiv
def linear (f : Plane ≃ᵢ Plane) : ℂ ≃ₗᵢ[ℝ] ℂ := (inComplex f).toRealLinearIsometryEquiv

theorem linear_apply (f : Plane ≃ᵢ Plane) (x : ℂ) :
    linear f x=Z (f (coord x))-Z (f (coord 0)) :=
  (inComplex f).toRealLinearIsometryEquiv_apply x

theorem displacements (f : Plane ≃ᵢ Plane) (x y : Plane) :
    linear f (Z x-Z y)=Z (f x)-Z (f y) := by
  rw [map_sub,linear_apply,linear_apply,show coord (Z x)=x from Z.symm_apply_apply x,
    show coord (Z y)=y from Z.symm_apply_apply y]
  abel

theorem linear_on_plane (f : Plane ≃ᵢ Plane) (x : Plane) :
    linear f (Z x)=Z (f.toRealAffineIsometryEquiv.linearIsometryEquiv x) := by
  have h := f.toRealAffineIsometryEquiv.map_vsub x (0:Plane)
  change f.toRealAffineIsometryEquiv.linearIsometryEquiv (x-0)=f x-f 0 at h
  rw [sub_zero] at h
  rw [h,map_sub]
  simpa only [map_zero,sub_zero] using displacements f x 0

theorem area_complex (x y : ℂ) :
    Complex.orientation.areaForm x y=x.re*y.im-x.im*y.re := by
  simp only [Complex.areaForm,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem actual_sign (f : Plane ≃ᵢ Plane) :
    LeafRigidOrientation.orientation (rigid f)=Complex.orientation.areaForm (linear f 1) (linear f Complex.I) := by
  rw [area_complex,linear_apply,linear_apply]
  simp only [Complex.sub_re,Complex.sub_im,reZ,imZ]
  unfold LeafRigidOrientation.orientation LeafRigidOrientation.colX LeafRigidOrientation.colY
    AffineSectorTransport.det
  rw [←show coords (coord 1)=(1,0) from rfl,←show coords (coord Complex.I)=(0,1) from rfl,
    ←show coords (coord 0)=(0,0) from rfl,rigid_coords,rigid_coords,rigid_coords]
  rfl

/-- The reflection bit used to choose a positive old-owner traversal
is *the same one* which reverses its actual angular increment. -/
theorem original_orientation (f : Plane ≃ᵢ Plane) :
    (LeafRigidOrientation.orientation (rigid f)=1 ∧
      Orientation.map (Fin 2) (linear f).toLinearEquiv Complex.orientation=Complex.orientation) ∨
    (LeafRigidOrientation.orientation (rigid f)= -1 ∧
      Orientation.map (Fin 2) (linear f).toLinearEquiv Complex.orientation= -Complex.orientation) := by
  let h := Complex.orientation.areaForm_map (linear f) (linear f 1) (linear f Complex.I)
  rw [LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.symm_apply_apply] at h
  have o : Complex.orientation.areaForm (1:ℂ) Complex.I=1 := by simp
  rcases Orientation.eq_or_eq_neg (Orientation.map (Fin 2) (linear f).toLinearEquiv Complex.orientation)
    Complex.orientation (by simp) with same|rev
  · rw [same,←actual_sign,o] at h
    exact Or.inl ⟨h,same⟩
  · rw [rev,Orientation.areaForm_neg_orientation,o] at h
    change -(Complex.orientation.areaForm (linear f 1) (linear f Complex.I))=1 at h
    rw [←actual_sign] at h
    exact Or.inr ⟨by linarith,rev⟩

#print axioms displacements
#print axioms original_orientation
end RegularJordan.CollarMotion
