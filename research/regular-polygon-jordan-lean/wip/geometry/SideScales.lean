import RegularJordan.UnitFrames

/-! The only length exclusions required by the residual tables.  They use
ordinary positive real side lengths, not cyclotomic or irrationality theory. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.UnitFrames
open RegularJordan.Rim

def side (u : ℂ) (n : ℕ) : ℝ := ‖u‖*‖step n-1‖

theorem chord_norm (c u : ℂ) (n j : ℕ) : ‖chord c u n j‖ = side u n := by
  have h : ‖step n‖=1 := by rw [step,Complex.norm_exp]; simp
  simp only [chord_fact,norm_mul,norm_pow,h,one_pow,mul_one,side]

theorem side_pos {u : ℂ} (hu : u≠0) {n : ℕ} (hn : 3≤n) : 0<side u n :=
  chord_norm 0 u n 0 ▸ norm_pos_iff.mpr (chord_nonzero 0 hu hn 0)

theorem side_sq3 (u : ℂ) : (side u 3)^2 = 3*‖u‖^2 := by
  rw [side,mul_pow,unit_side_squares.1,mul_comm]
theorem side_sq4 (u : ℂ) : (side u 4)^2 = 2*‖u‖^2 := by
  rw [side,mul_pow,unit_side_squares.2.1,mul_comm]
theorem side_sq6 (u : ℂ) : (side u 6)^2 = ‖u‖^2 := by
  rw [side,mul_pow,unit_side_squares.2.2,mul_one]

theorem triangle_square_scales {u v : ℂ} (hu : u≠0) (hv : v≠0)
    (areas : ‖u‖^2 * (3*h/4) = ‖v‖^2*2) :
    side v 4 < side u 3 ∧ side u 3 < 2*side v 4 := by
  have pa := side_pos hu (n:=3) (by decide)
  have pb := side_pos hv (n:=4) (by decide)
  have sh : h*(side u 3)^2 = 4*(side v 4)^2 := by
    rw [side_sq3,side_sq4]; nlinarith only [areas]
  have ha : 1<h := by nlinarith [h2,hpos]
  have hb : h<4 := by nlinarith [h2,hpos]
  have positive := sq_pos_of_pos pa
  have ab : (side v 4)^2 < (side u 3)^2 := by
    nlinarith only [sh,mul_pos (sub_pos.mpr hb) positive]
  have ba : (side u 3)^2 < (2*side v 4)^2 := by
    nlinarith only [sh,mul_pos (sub_pos.mpr ha) positive]
  exact ⟨(sq_lt_sq₀ pb.le pa.le).mp ab,(sq_lt_sq₀ pa.le (by positivity)).mp ba⟩

theorem triangle_hex_scales {u v : ℂ} (hu : u≠0) (hv : v≠0)
    (areas : ‖v‖^2*h < ‖u‖^2 * (3*h/4)) : 2*side v 6 < side u 3 := by
  have pa := side_pos hu (n:=3) (by decide)
  have pb := side_pos hv (n:=6) (by decide)
  have hh : (4*‖v‖^2)*h < (3*‖u‖^2)*h := by nlinarith only [areas]
  have he := (mul_lt_mul_iff_left₀ hpos).mp hh
  apply (sq_lt_sq₀ (by positivity) pa.le).mp
  rw [mul_pow,side_sq6,side_sq3]
  norm_num
  exact he

#print axioms triangle_square_scales
#print axioms triangle_hex_scales
end RegularJordan.UnitFrames
