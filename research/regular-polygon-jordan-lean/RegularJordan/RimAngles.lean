import Mathlib.Geometry.Euclidean.Angle.Oriented.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! True rim direction changes in the explicit regular-host model. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.Rim
open Complex
open scoped Real ComplexConjugate
attribute [local instance] Complex.finrank_real_complex_fact

def step (n : ℕ) : ℂ := exp ((((2 / (n:ℝ) * π : ℝ) : ℂ))*I)
def point (c u : ℂ) (n j : ℕ) : ℂ := c + u * (step n)^j
def chord (c u : ℂ) (n j : ℕ) : ℂ := point c u n (j+1) - point c u n j

theorem angle_pos {n : ℕ} (hn : 3 ≤ n) : 0 < 2/(n:ℝ)*π := by
  have h : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact mul_pos (div_pos (by norm_num) h) Real.pi_pos

theorem step_arg {n : ℕ} (hn : 3 ≤ n) : arg (step n) = 2/(n:ℝ)*π := by
  have h : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h' : 2/(n:ℝ) ≤ 1 := (div_le_one h).mpr (by exact_mod_cast (show 2 ≤ n by omega))
  rw [step, Complex.arg_exp_mul_I, toIocMod_eq_self]
  constructor
  · linarith [angle_pos hn, Real.pi_pos]
  · linarith only [mul_le_mul_of_nonneg_right h' Real.pi_pos.le]

theorem step_pow {n : ℕ} (hn : 0 < n) : (step n)^n = 1 := by
  rw [step, ← Complex.exp_nat_mul]
  have h : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  convert Complex.exp_two_pi_mul_I using 2
  push_cast
  field_simp

theorem periodic_point (c u : ℂ) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    point c u n (j+n) = point c u n j := by simp [point, pow_add, step_pow hn]

theorem chord_fact (c u : ℂ) (n j : ℕ) :
    chord c u n j = u*(step n)^j*(step n-1) := by
  simp only [chord, point, pow_succ]
  ring

theorem chord_rotate (c u : ℂ) (n j : ℕ) :
    chord c u n (j+1) = step n * chord c u n j := by
  simp only [chord_fact, pow_succ]
  ring

theorem chord_nonzero (c : ℂ) {u : ℂ} (hu : u ≠ 0) {n : ℕ} (hn : 3 ≤ n) (j : ℕ) :
    chord c u n j ≠ 0 := by
  have hs : step n ≠ 1 := by
    intro he
    have h := step_arg hn
    rw [he, arg_one] at h
    linarith [angle_pos hn]
  rw [chord_fact]
  exact mul_ne_zero (mul_ne_zero hu (pow_ne_zero _ (exp_ne_zero _))) (sub_ne_zero.mpr hs)

/-- A genuine pair of successive oriented side vectors, including the
wraparound by periodicity, has the regular positive exterior angle mod 2π. -/
theorem chord_turn (c : ℂ) {u : ℂ} (hu : u ≠ 0) {n : ℕ} (hn : 3 ≤ n) (j : ℕ) :
    Complex.orientation.oangle (chord c u n j) (chord c u n (j+1)) =
      ((2/(n:ℝ)*π : ℝ) : Real.Angle) := by
  rw [chord_rotate, Complex.oangle]
  let z := chord c u n j
  have H : conj z*(step n*z) = (normSq z : ℂ)*step n := by
    rw [← Complex.mul_conj]
    ring
  change (arg (conj z*(step n*z)) : Real.Angle) = _
  rw [H, Complex.arg_real_mul _ (normSq_pos.mpr (chord_nonzero c hu hn j)), step_arg hn]

#print axioms chord_turn
end RegularJordan.Rim
