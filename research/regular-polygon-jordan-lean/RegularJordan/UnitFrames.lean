import RegularJordan.RimAngles
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases

/-! Explicit regular boundary vertices are calculated only for the three
side counts needed by the residual side-length tests. No facts about
areas of the old Jordan pieces or their boundaries are used. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.UnitFrames
open Set Complex RegularJordan.Rim
open scoped Real
abbrev P := ℝ × ℝ
def xy (z : ℂ) : P := (z.re,z.im)
def h : ℝ := Real.sqrt 3
theorem h2 : h^2=3 := Real.sq_sqrt (by norm_num)
theorem hpos : 0<h := Real.sqrt_pos.2 (by norm_num)

theorem step3 : step 3=⟨-1/2,h/2⟩ := by
  have eq : 2/(3:ℝ)*π=π-π/3 := by ring
  change exp (((2/(3:ℝ)*π:ℝ):ℂ)*I) = _
  rw [eq]
  apply Complex.ext
  · calc
      _ = -(1/2:ℝ) := by rw [Complex.exp_ofReal_mul_I_re,Real.cos_pi_sub,Real.cos_pi_div_three]
      _ = _ := by norm_num
  · exact (Complex.exp_ofReal_mul_I_im _).trans ((Real.sin_pi_sub _).trans Real.sin_pi_div_three)

theorem step4 : step 4=I := by
  have eq : 2/(4:ℝ)*π=π/2 := by ring
  change exp (((2/(4:ℝ)*π:ℝ):ℂ)*I)=I
  rw [eq,Complex.exp_mul_I]
  simp

theorem step6 : step 6=⟨1/2,h/2⟩ := by
  have eq : 2/(6:ℝ)*π=π/3 := by ring
  change exp (((2/(6:ℝ)*π:ℝ):ℂ)*I)=_
  rw [eq]
  apply Complex.ext
  · exact (Complex.exp_ofReal_mul_I_re _).trans Real.cos_pi_div_three
  · exact (Complex.exp_ofReal_mul_I_im _).trans Real.sin_pi_div_three

theorem step3sq : (step 3)^2=⟨-1/2,-h/2⟩ := by
  rw [step3,pow_two]
  apply Complex.ext <;> simp only [mul_re,mul_im] <;> nlinarith [h2]

theorem step6sq : (step 6)^2=⟨-1/2,h/2⟩ := by
  rw [step6,pow_two]
  apply Complex.ext <;> simp only [mul_re,mul_im] <;> nlinarith [h2]

theorem step6cube : (step 6)^3 = -1 := by
  rw [show 3=2+1 by decide,pow_succ,step6sq,step6]
  apply Complex.ext <;> simp only [mul_re,mul_im,neg_re,neg_im,one_re,one_im] <;> nlinarith [h2]

theorem step6four : (step 6)^4 = -step 6 := by
  rw [show 4=3+1 by decide,pow_succ,step6cube,neg_one_mul]

theorem step6five : (step 6)^5 = -(step 6)^2 := by
  rw [show 5=4+1 by decide,pow_succ,step6four,neg_mul,pow_two]

def base (n : ℕ) (i : Fin n) : P := xy ((step n)^i.val)
def frame (c u : ℂ) (n : ℕ) : Set P := convexHull ℝ (range (fun i : Fin n => xy (c+u*(step n)^i.val)))
def normalized (n : ℕ) : Set P := convexHull ℝ (range (base n))

theorem points3 : base 3 = ![(1,0),(-1/2,h/2),(-1/2,-h/2)] := by
  funext i
  fin_cases i
  · change xy ((step 3)^0)=(1,0); norm_num [xy]
  · change xy ((step 3)^1)=(-1/2,h/2); rw [pow_one,step3]; rfl
  · change xy ((step 3)^2)=(-1/2,-h/2); rw [step3sq]; rfl

theorem points4 : base 4 = ![(1,0),(0,1),(-1,0),(0,-1)] := by
  funext i
  fin_cases i <;> norm_num [base,xy,step4,pow_succ]

theorem points6 : base 6 =
    ![(1,0),(1/2,h/2),(-1/2,h/2),(-1,0),(-1/2,-h/2),(1/2,-h/2)] := by
  funext i
  fin_cases i
  · change xy ((step 6)^0)=(1,0); norm_num [xy]
  · change xy ((step 6)^1)=(1/2,h/2); rw [pow_one,step6]; rfl
  · change xy ((step 6)^2)=(-1/2,h/2); rw [step6sq]; rfl
  · change xy ((step 6)^3)=(-1,0); rw [step6cube]; norm_num [xy]
  · change xy ((step 6)^4)=(-1/2,-h/2); rw [step6four,step6]; norm_num [xy,neg_div]
  · change xy ((step 6)^5)=(1/2,-h/2); rw [step6five,step6sq]; norm_num [xy,neg_div]

theorem unit_side_squares :
    ‖step 3-1‖^2=3 ∧ ‖step 4-1‖^2=2 ∧ ‖step 6-1‖^2=1 := by
  rw [step3,step4,step6]
  simp only [Complex.sq_norm,Complex.normSq_apply,sub_re,sub_im,one_re,one_im,I_re,I_im]
  exact ⟨by nlinarith [h2],by norm_num,by nlinarith [h2]⟩

#print axioms points6
#print axioms unit_side_squares
end RegularJordan.UnitFrames
