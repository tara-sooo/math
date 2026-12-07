import CurvedDudeney.Delta.EnumerationFree.CornerTransport

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Delta
open EnumerationFree
open scoped Classical Matrix

section MatrixMotion

/-- Interpret the coordinate function as a matrix before choosing
multiplication, transpose or determinant instances. -/
def motionMatrix (f : Plane ≃ᵢ Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (Gamma.motionCoef f)

theorem motionMatrix_apply (f : Plane ≃ᵢ Plane) (i j : Fin 2) :
    motionMatrix f i j = Gamma.motionCoef f i j := rfl

theorem motionMatrix_refl :
    motionMatrix (IsometryEquiv.refl Plane) = 1 := by
  have h (i j : Fin 2) :
      motionMatrix (IsometryEquiv.refl Plane) i j = (Zeta.unitVec j) i := by
    change ((Zeta.unitVec j - (0 : Plane)) : Plane) i = _
    rw [sub_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [h,Zeta.unitVec,PiLp.single_apply,Matrix.one_apply]

theorem motionMatrix_trans (f g : Plane ≃ᵢ Plane) :
    motionMatrix (f.trans g)=motionMatrix g * motionMatrix f := by
  ext i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two,motionMatrix_apply]
  exact Gamma.motionCoef_trans f g i j

/-- The actual linear part, a matrix unit with inverse the linear part
of the inverse isometry. Translation does not affect this construction. -/
def motionUnit (f : Plane ≃ᵢ Plane) : LinearGroup where
  val := motionMatrix f
  inv := motionMatrix f.symm
  val_inv := by
    rw [← motionMatrix_trans]
    have h : f.symm.trans f=IsometryEquiv.refl Plane := by
      ext x : 1
      exact f.apply_symm_apply x
    rw [h,motionMatrix_refl]
  inv_val := by
    rw [← motionMatrix_trans]
    have h : f.trans f.symm=IsometryEquiv.refl Plane := by
      ext x : 1
      exact f.symm_apply_apply x
    rw [h,motionMatrix_refl]

theorem motionUnit_refl : motionUnit (IsometryEquiv.refl Plane)=1 := by
  apply Units.ext
  exact motionMatrix_refl

theorem motionUnit_trans (f g : Plane ≃ᵢ Plane) :
    motionUnit (f.trans g)=motionUnit g*motionUnit f := by
  apply Units.ext
  exact motionMatrix_trans f g

theorem motionUnit_symm (f : Plane ≃ᵢ Plane) :
    motionUnit f.symm=(motionUnit f)⁻¹ := by
  apply Units.ext
  rfl

theorem motionUnit_orthogonal (f : Plane ≃ᵢ Plane) :
    (motionUnit f).val.transpose*(motionUnit f).val=1 := by
  obtain ⟨h0,h1,h2⟩ := Gamma.motion_orthogonal f
  change (motionMatrix f).transpose * motionMatrix f = 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply,Matrix.one_apply,motionMatrix_apply] <;>
    norm_num <;> nlinarith only [h0,h1,h2]

theorem motionUnit_det (f : Plane ≃ᵢ Plane) :
    (motionUnit f).val.det=motionDet f := by
  change (motionMatrix f).det=_
  rw [Matrix.det_fin_two]
  simp only [motionMatrix_apply]
  exact (Gamma.motionDet_coef f).symm

end MatrixMotion

section Relative
variable (D : Three)

/-- The genuine theta-graph linear representation, with reference
owner zero contracted. Multiplication reads rightmost motion first. -/
def relativeLinear : Word →* LinearGroup :=
  FreeGroup.lift (fun i : Fin 2 =>
    motionUnit ((D.motion (if i=0 then 1 else 2)).trans (D.motion 0).symm))

theorem relativeLinear_owner (i : Fin 3) :
    relativeLinear D (ownerWord i)=
      (motionUnit (D.motion 0))⁻¹*motionUnit (D.motion i) := by
  have h (j : Fin 3) :
      motionUnit ((D.motion j).trans (D.motion 0).symm)=
        (motionUnit (D.motion 0))⁻¹*motionUnit (D.motion j) := by
    rw [motionUnit_trans,motionUnit_symm]
  fin_cases i
  · simp [ownerWord]
  · simpa [ownerWord,relativeLinear,FreeGroup.lift_apply_of] using h (1 : Fin 3)
  · simpa [ownerWord,relativeLinear,FreeGroup.lift_apply_of] using h (2 : Fin 3)

def placementGauge (c : Placement) : LinearGroup :=
  if c=.source then 1 else motionUnit (D.motion 0)

/-- Gauge identity for every initial segment of an actual alternating
path, not just for closed paths. The reference factor cancels at each
congruence step and the ordinary overlap steps preserve the gauge. -/
theorem relativeLinear_path {G : RetainedDiagram D} {O : Overlap G}
    (P : EdgePath O) (n : ℕ) (hn : n≤P.length) :
    relativeLinear D (pathWord P n)=
      (placementGauge D (P.edge n).1)⁻¹*motionUnit (pathMotion P n)*
        placementGauge D (P.edge 0).1 := by
  induction n with
  | zero =>
    simp [pathWord,pathMotion,motionUnit_refl]
  | succ n ih =>
    have hlt : n<P.length := by omega
    by_cases he : n%2=0
    · rw [pathWord,pathMotion,if_pos he,if_pos he,P.step n hlt,if_pos he]
      cases hp : (P.edge n).1
      · simp [hp,relativeLinear_owner,ih (by omega),
          motionUnit_trans,placementGauge,congruent,Placement.other]; group
      · simp [hp,relativeLinear_owner,ih (by omega),
          motionUnit_trans,motionUnit_symm,placementGauge,congruent,Placement.other]; group
    · rw [pathWord,pathMotion,if_neg he,if_neg he,P.step n hlt,if_neg he,
        O.samePlacement,ih (by omega)]

/-- Orthogonality is closed under products and inversion in the matrix
unit group. These facts are independent of the number of owners. -/
theorem orthogonal_unit_mul (a b : LinearGroup)
    (ha : a.val.transpose*a.val=1) (hb : b.val.transpose*b.val=1) :
    (a*b).val.transpose*(a*b).val=1 := by
  change (a.val*b.val).transpose*(a.val*b.val)=1
  rw [Matrix.transpose_mul]
  calc
    _ = b.val.transpose*(a.val.transpose*a.val)*b.val := by simp only [mul_assoc]
    _ = 1 := by rw [ha,mul_one,hb]

theorem orthogonal_unit_inv (a : LinearGroup)
    (ha : a.val.transpose*a.val=1) :
    (a⁻¹).val.transpose*(a⁻¹).val=1 := by
  have he : a.val.transpose=(a⁻¹).val := by
    calc
      _ = a.val.transpose*(a.val*(a⁻¹).val) := by rw [a.mul_inv,mul_one]
      _ = (a.val.transpose*a.val)*(a⁻¹).val := by rw [mul_assoc]
      _ = _ := by rw [ha,one_mul]
  calc
    _ = a.val*(a⁻¹).val := by rw [← he,Matrix.transpose_transpose]
    _ = 1 := a.mul_inv

theorem relativeLinear_orthogonal (w : Word) :
    (relativeLinear D w).val.transpose*(relativeLinear D w).val=1 := by
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · simp
  · intro i
    rw [relativeLinear,FreeGroup.lift_apply_of]
    exact motionUnit_orthogonal _
  · intro i ih
    rw [map_inv]
    exact orthogonal_unit_inv _ ih
  · intro x y hx hy
    rw [map_mul]
    exact orthogonal_unit_mul _ _ hx hy

def relativeDeterminant : Word →* ℝˣ :=
  (Units.map Matrix.detMonoidHom).comp (relativeLinear D)

theorem relativeDeterminant_exact (w : Word) :
    (relativeDeterminant D w).val=(relativeLinear D w).val.det := rfl

theorem relativeDeterminant_sign (w : Word) :
    (relativeDeterminant D w).val=1 ∨ (relativeDeterminant D w).val= -1 := by
  rw [relativeDeterminant_exact]
  have h := congrArg Matrix.det (relativeLinear_orthogonal D w)
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at h
  have hz : ((relativeLinear D w).val.det-1)*
      ((relativeLinear D w).val.det+1)=0 := by nlinarith only [h]
  rcases mul_eq_zero.mp hz with h | h
  · left; linarith
  · right; linarith

end Relative

section Aligned
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W} (E : ExteriorData S)

def actualReturnMotion (i : Fin (2*E.m)) : Plane ≃ᵢ Plane :=
  pathMotion (syncPath S (E.leaf i)) (syncPath S (E.leaf i)).length

theorem returnWord_gauge (i : Fin (2*E.m)) :
    relativeLinear D (returnWord E i)=
      (placementGauge D (E.leaf (E.mate i)).val.1)⁻¹*
        motionUnit (actualReturnMotion E i)*placementGauge D (E.leaf i).val.1 := by
  let P := syncPath S (E.leaf i)
  have h0 : P.edge 0=(E.leaf i).val := occurrencePath_start _ _
  have h1 : P.edge P.length=(E.leaf (E.mate i)).val := by
    change (occurrencePath S.overlap (E.leaf i)).edge
      (occurrencePath S.overlap (E.leaf i)).length=_
    exact (occurrencePath_finish S.overlap (E.leaf i)).trans
      (congrArg Subtype.val (E.mateExact i).symm)
  have h := relativeLinear_path D P P.length (le_refl _)
  rw [h0,h1] at h
  exact h

/-- The word of an aligned owner is obtained by returning along the
chosen actual cross path. This proves the alignedOwnerExact equation
without postulating a second independent representation. -/
theorem aligned_owner_word (a : Fin (2*E.m))
    (ha : E.onSource a ∧ ¬ E.onSource (E.mate a)) (i : Fin 3) :
    relativeLinear D ((returnWord E a)⁻¹*ownerWord i)=
      motionUnit ((D.motion i).trans (actualReturnMotion E a).symm) := by
  have hg := returnWord_gauge E a
  have hs : (E.leaf a).val.1=.source := ha.1
  have ht : (E.leaf (E.mate a)).val.1=.target := by
    have hn := ha.2
    unfold ExteriorData.onSource at hn
    cases h : (E.leaf (E.mate a)).val.1
    · exact (hn h).elim
    · rfl
  rw [hs,ht] at hg
  simp [placementGauge] at hg
  rw [map_mul,map_inv,hg,relativeLinear_owner,motionUnit_trans,motionUnit_symm]
  group

end Aligned
end CurvedDudeney.Delta
