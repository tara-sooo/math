import RegularJordan.Holonomy
import Mathlib.Dynamics.PeriodicPts.Defs

/-! A generator of a rank-one residual group needs no orientation case
in the surface model: an infinite-order Euclidean plane isometry has
at most one periodic point, which, if present, is a fixed point. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.Holonomy
open Set Function

theorem two_fixed_square (f : ℂ ≃ᵢ ℂ) {x y : ℂ} (hx : f x=x) (hy : f y=y) (hne : x≠y) :
    Involutive (f : ℂ → ℂ) := by
  obtain ⟨a, h | h⟩ := planeMotion f
  · have all := direct_two_fixed h hx hy hne
    intro z
    rw [all, all]
  · exact reverse_square_fixed h (by rw [hx,hx])

theorem pow_act (f : ℂ ≃ᵢ ℂ) (n : ℕ) (z : ℂ) :
    (f ^ n) z = f^[n] z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [pow_succ, IsometryEquiv.mul_apply, ih, iterate_succ_apply]

/-- Two periodic points would yield two fixed points of a common power.
The square of that power is the identity on the whole plane, including
when that common power reverses orientation. -/
theorem infiniteOrder_periodic_subsingleton (f : ℂ ≃ᵢ ℂ)
    (hinf : ∀ N : ℕ, 0 < N → ∃ z : ℂ, f^[N] z ≠ z) :
    {z : ℂ | ∃ a : ℕ, 0 < a ∧ IsPeriodicPt (f : ℂ → ℂ) a z}.Subsingleton := by
  rintro x ⟨a,ha,hx⟩ y ⟨b,hb,hy⟩
  by_contra hxy
  have hx' : f^[a*b] x = x := hx.mul_const b
  have hy' : IsPeriodicPt (f : ℂ → ℂ) (a*b) y := by
    rw [Nat.mul_comm a b]
    exact hy.mul_const a
  have inv := two_fixed_square (f^(a*b)) ((pow_act _ _ _).trans hx')
    ((pow_act _ _ _).trans hy') hxy
  obtain ⟨z,h⟩ := hinf (a*b*2) (by positivity)
  apply h
  rw [iterate_mul]
  change f^[a*b] (f^[a*b] z) = z
  simpa only [pow_act] using inv z

theorem infiniteOrder_periodic_fixed (f : ℂ ≃ᵢ ℂ)
    (hinf : ∀ N : ℕ, 0 < N → ∃ z : ℂ, f^[N] z ≠ z) {x : ℂ} {n : ℕ}
    (hn : 0 < n) (h : IsPeriodicPt (f : ℂ → ℂ) n x) : f x = x := by
  exact infiniteOrder_periodic_subsingleton f hinf ⟨n,hn,h.apply⟩ ⟨n,hn,h⟩

#print axioms infiniteOrder_periodic_subsingleton
end RegularJordan.Holonomy
