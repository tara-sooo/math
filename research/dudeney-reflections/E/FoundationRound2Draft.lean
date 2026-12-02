import Mathlib

/-! Independent round 2 draft, not compiled. No upstream import or solver oracle.
Run: lake env lean research/dudeney-reflections/E/FoundationRound2Draft.lean
-/
namespace DudeneyReflections.E.Round2

/-- The only radical comparison needed by the length rejection certificate. -/
theorem length_cut_sign (a : ℝ) (ha : 1 < a) (hb : a < 4 / 3)
    (p q : ℤ) (hp1 : -3 ≤ p) (hp2 : p ≤ 3)
    (hq1 : -4 ≤ q) (hq2 : q ≤ 4) :
    (0 < 2 * (p : ℝ) + a * (q : ℝ)) ↔ 0 < 8 * p + 5 * q := by
  interval_cases p <;> interval_cases q <;> norm_num at * <;>
    constructor <;> intro h <;> linarith

/-- Integral strict cut slack permits lower and upper angle bounds. -/
theorem angle_scaled_cut (m o i w : ℤ)
    (hm : 0 < m) (ho : 0 ≤ o) (hi : 0 ≤ i)
    (hc : o + i ≤ m) (hw : w < 6 * o) :
    m * w ≤ (6 * m - 1) * o - i := by
  have hgap : w ≤ 6 * o - 1 := by omega
  have hh := mul_le_mul_of_nonneg_left hgap (le_of_lt hm)
  nlinarith

/-- Last step of F1, without trigonometry; input scalar identities derived
    from the nonnegative square-frame coordinates of the two triangle edges. -/
theorem diagonal_scalar_obstruction
    (a h s t : ℝ) (ha : 0 ≤ a) (hh : 0 < h)
    (ha2 : a^2 = h) (hh2 : h^2 = 3)
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hn : s^2 + t^2 = 12)
    (hs2 : 3 ≤ s^2) (ht2 : 3 ≤ t^2) :
    6 < a * (s+t) := by
  have hprod := mul_nonneg (sub_nonneg.mpr hs2) (sub_nonneg.mpr ht2)
  have hst : 0 ≤ s*t := mul_nonneg hs ht
  have hst2 : (s*t)^2 ≥ 27 := by nlinarith
  have hlow : 3*h ≤ s*t := by
    by_contra! hneg
    have hmul : 0 < (3*h-s*t)*(3*h+s*t) :=
      mul_pos (sub_pos.mpr hneg) (by linarith)
    nlinarith
  have hhalf : 3/2 < h := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hlow (le_of_lt hh)
  have heq : (a*(s+t))^2 = h*(12+2*(s*t)) := by
    calc
      (a*(s+t))^2 = a^2 * (s^2+t^2+2*(s*t)) := by ring
      _ = h*(12+2*(s*t)) := by rw [ha2, hn]
  have hgt : 36 < (a*(s+t))^2 := by nlinarith
  by_contra! hneg
  have hpos : 0 ≤ a*(s+t) := mul_nonneg ha (add_nonneg hs ht)
  have hb := mul_nonneg (sub_nonneg.mpr hneg) (show 0 ≤ 6+a*(s+t) by linarith)
  nlinarith

#print axioms length_cut_sign
#print axioms angle_scaled_cut
#print axioms diagonal_scalar_obstruction
end DudeneyReflections.E.Round2
