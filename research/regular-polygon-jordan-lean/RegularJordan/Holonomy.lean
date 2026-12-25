import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Tactic.LinearCombination

/-! Actual plane holonomies used by the rank-zero or rank-one residual
argument. Only endpoint equality of actual lifted motions is used, not
equality of two unlabeled words in place of equality of endpoints. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.Holonomy
open Complex Set
open scoped ComplexConjugate

/-- The alternatives are precisely direct and conjugate-affine motions, with
a unit-modulus coefficient. The full isometry group is permitted. -/
theorem planeMotion (f : ℂ ≃ᵢ ℂ) :
    ∃ a : Circle, (∀ z, f z = (a:ℂ)*z + f 0) ∨
                  (∀ z, f z = (a:ℂ)*conj z + f 0) := by
  let F := f.toRealAffineIsometryEquiv
  let L := F.linearIsometryEquiv
  have aff (z : ℂ) : f z = L z + f 0 := by
    simpa [F,L] using F.map_vadd (0 : ℂ) z
  obtain ⟨a, ha | ha⟩ := linear_isometry_complex L
  · exact ⟨a,Or.inl (fun z => by rw [aff, ha]; rfl)⟩
  · exact ⟨a,Or.inr (fun z => by rw [aff, ha]; rfl)⟩

/-- A nonidentity orientation-preserving motion cannot be the common core
holonomy at two distinct actual endpoint positions. -/
theorem direct_two_fixed {f : ℂ → ℂ} {a t x y : ℂ}
    (hf : ∀ z, f z = a*z+t) (hx : f x = x) (hy : f y = y) (hne : x ≠ y) :
    ∀ z, f z = z := by
  rw [hf] at hx hy
  have ha : (a-1)*(x-y) = 0 := by linear_combination hx - hy
  have h1 : a = 1 := sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right (sub_ne_zero.mpr hne))
  subst a
  have ht : t = 0 := by simpa using hx
  simp [hf, ht]

/-- Twice following a negative-handed core is a translation. An actual
fixed point of that square forces every point to be fixed by the square. -/
theorem reverse_square_fixed {f : ℂ → ℂ} {a : Circle} {t z₀ : ℂ}
    (hf : ∀ z, f z = (a:ℂ)*conj z+t) (hz : f (f z₀) = z₀) :
    Function.Involutive f := by
  have unit : (a:ℂ)*conj (a:ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj]
    change ((a*a⁻¹ : Circle) : ℂ)=1
    simp
  have h2 (z : ℂ) : f (f z) = z + ((a:ℂ)*conj t+t) := by
    rw [hf (f z), hf z, map_add, map_mul, starRingEnd_self_apply]
    linear_combination z * unit
  rw [h2] at hz
  have ht : (a:ℂ)*conj t + t = 0 := by
    linear_combination hz
  exact fun z => by rw [h2,ht,add_zero]

/-- Consequently the actual orbit under any number of passes has at most
two positions, with no assumption on the order of the full motion group. -/
theorem orbit_bound {α : Type*} (f : α → α) (inv : Function.Involutive f)
    (x : α) (n : ℕ) : f^[n] x = x ∨ f^[n] x = f x := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h
    · exact Or.inr (congrArg f h)
    · exact Or.inl ((congrArg f h).trans (inv x))

#print axioms direct_two_fixed
#print axioms reverse_square_fixed
end RegularJordan.Holonomy
