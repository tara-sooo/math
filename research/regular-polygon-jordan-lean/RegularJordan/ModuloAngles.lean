import Mathlib.Geometry.Euclidean.Angle.Oriented.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Directed angles at marked germs are taken in R/(2πZ). Nonzero vectors
may be assigned arbitrarily to nonsmooth interior edge germs. No tangent
or real-valued turn of an arbitrary Jordan arc is defined here. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ModuloAngles
open Module Finset
open scoped Real
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 2)] (o : Orientation ℝ V (Fin 2))

/-- No order, tangent, or injectivity assumptions on the chosen nonzero rays.
The identities apply after the cyclic incidence order has been extracted. -/
theorem walk (r : ℕ → V) (hr : ∀ i, r i ≠ 0) (d : ℕ) :
    (∑ i ∈ range d, o.oangle (r i) (r (i+1))) = o.oangle (r 0) (r d) := by
  induction d with
  | zero => simp
  | succ d ih => rw [sum_range_succ, ih, o.oangle_add (hr 0) (hr d) (hr (d+1))]

/-- At a real sector, the incoming *forward* direction is the negative
of its inward edge's outward ray. -/
theorem sectors (r : ℕ → V) (hr : ∀ i, r i ≠ 0) (d : ℕ) :
    (∑ i ∈ range d, o.oangle (-(r i)) (r (i+1))) =
      o.oangle (r 0) (r d) + d • (π : Real.Angle) := by
  calc
    _ = ∑ i ∈ range d, (o.oangle (r i) (r (i+1)) + π) := by
      apply sum_congr rfl
      intro i _
      exact o.oangle_neg_left (hr i) (hr (i+1))
    _ = _ := by rw [sum_add_distrib, walk o r hr]; simp

/-- At an internal site the cyclic star telescopes to (degree−2) half turns.
Using d+2 for the degree avoids natural subtraction. -/
theorem internalStar (r : ℕ → V) (hr : ∀ i, r i ≠ 0) (d : ℕ)
    (close : r (d+2) = r 0) :
    (∑ i ∈ range (d+2), o.oangle (-(r i)) (r (i+1))) = d • (π : Real.Angle) := by
  rw [sectors o r hr, close, o.oangle_self]
  simp [add_nsmul, two_nsmul]

/-- The open rim chain leaves only the direction change of the two genuine
oriented rim rays, besides its (number of owners−1) half turns. -/
theorem rimStar (r : ℕ → V) (hr : ∀ i, r i ≠ 0) (d : ℕ) :
    (∑ i ∈ range (d+1), o.oangle (-(r i)) (r (i+1))) =
      o.oangle (-(r 0)) (r (d+1)) + d • (π : Real.Angle) := by
  rw [sectors o r hr, o.oangle_neg_left (hr 0) (hr (d+1)), add_nsmul, one_nsmul]
  abel

/-- The two traversals of the same physical arc contribute opposite turns.
Here its endpoint vectors are the outward rays at the two vertices. -/
theorem edgeCancel (x y : V) :
    o.oangle x (-y) + o.oangle y (-x) = 0 := o.oangle_add_oangle_rev_neg_right x y

/-- Frozen collar directions under one rigid motion. If orientation is
reversed, positive boundary traversal reverses and negates both vectors. -/
theorem transported (f : V ≃ₗᵢ[ℝ] V) (x y : V) :
    (Orientation.map (Fin 2) f.toLinearEquiv o = o →
      o.oangle (f x) (f y) = o.oangle x y) ∧
    (Orientation.map (Fin 2) f.toLinearEquiv o = -o →
      o.oangle (-(f y)) (-(f x)) = o.oangle x y) := by
  have H := o.oangle_map (f x) (f y) f
  simp only [LinearIsometryEquiv.symm_apply_apply] at H
  constructor
  · intro h; simpa only [h] using H
  · intro h
    rw [h, o.oangle_neg_orientation_eq_neg] at H
    rw [o.oangle_neg_neg, o.oangle_rev]
    exact H

/-- Convert the modulo-angle identity into precisely the integral input of
the weak Euler ledger. Both degree counts remain the actual physical counts;
the integer d measures only the difference of the two total tip deficits. -/
theorem weakInput {m n r v p q : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : ((((p : ℝ) + 2*r/m) * π : ℝ) : Real.Angle) =
      ((((q : ℝ) + 2*v/n) * π : ℝ) : Real.Angle)) :
    ∃ d : ℤ, d * ((m : ℤ)*n) = 2*((r : ℤ)*n-(v : ℤ)*m) ∧
      d%2=((p:ℤ)+(q:ℤ))%2 := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h
  have zero : (((p : ℝ)+2*r/m) - (q+2*v/n) - 2*(k:ℝ)) * π = 0 := by
    linear_combination hk
  have z := (mul_eq_zero.mp zero).resolve_right Real.pi_ne_zero
  let d : ℤ := (q:ℤ) - p + 2*k
  have hd : (d : ℝ) = 2*r/m - 2*v/n := by
    dsimp [d]
    push_cast
    linarith only [z]
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have scaled : (d:ℝ)*((m:ℝ)*n) = 2*((r:ℝ)*n-(v:ℝ)*m) := by
    rw [hd]
    field_simp
  refine ⟨d, ?_, ?_⟩
  · exact_mod_cast scaled
  · dsimp [d]
    omega

#print axioms weakInput
#print axioms transported
end RegularJordan.ModuloAngles
