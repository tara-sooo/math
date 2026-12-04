import CurvedDudeney.Finite

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Zeta

/-- Angle units are pi, so integer multiples of 2 are full turns. -/
def RationalPhase (x : ℝ) : Prop := ∃ q : ℚ, x = (q : ℝ)

theorem half_rational (delta : ℝ) (n k : ℤ)
    (h : 1 = (n : ℝ) * delta + 2 * (k : ℝ)) : RationalPhase delta := by
  have hn : n ≠ 0 := by
    intro hz
    subst n
    have hk : (1 : ℝ) = 2 * (k : ℝ) := by simpa using h
    have hk' : (1 : ℤ) = 2 * k := by exact_mod_cast hk
    omega
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  refine ⟨(1 - 2 * (k : ℚ)) / (n : ℚ), ?_⟩
  push_cast
  apply (eq_div_iff hnR).2
  linarith

theorem anchor_rational (x delta : ℝ) (q q' : ℚ) (n k : ℤ)
    (hd : RationalPhase delta)
    (h : x + (q' : ℝ) = -(x + (q : ℝ)) + (n : ℝ) * delta + 2 * (k : ℝ)) :
    RationalPhase x := by
  obtain ⟨d, rfl⟩ := hd
  refine ⟨(-(q + q') + (n : ℚ) * d + 2 * (k : ℚ)) / 2, ?_⟩
  push_cast
  linarith

theorem transport_rational (x y delta : ℝ) (q q' : ℚ) (eta n k z : ℤ)
    (hx : RationalPhase x) (hd : RationalPhase delta)
    (h : y + (q' : ℝ) + (z : ℝ) =
      (eta : ℝ) * (x + (q : ℝ)) + (n : ℝ) * delta + 2 * (k : ℝ)) :
    RationalPhase y := by
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨d, rfl⟩ := hd
  refine ⟨(eta : ℚ) * (r + q) + (n : ℚ) * d + 2 * (k : ℚ) - q' - (z : ℚ), ?_⟩
  push_cast
  linarith

def endpointShift {M : Model} (P : Pairing M) (i : Fin M.leaves.length) : ℤ :=
  if P.reverseEnds i then 1 else 0

/-- The algebraic phase equation for the SAME pairing. Its actual derivation
requires the oriented slot transport of the finite witness, not just a model.
The sign fields are the consequences of the determinant parity computation. -/
structure PhaseEquations {M : Model} (P : Pairing M) where
  phase : ℕ → ℝ
  offset : Fin M.leaves.length → ℚ
  delta : ℝ
  eta : Fin M.leaves.length → ℤ
  n : Fin M.leaves.length → ℤ
  k : Fin M.leaves.length → ℤ
  signs : ∀ i, eta i = 1 ∨ eta i = -1
  equation : ∀ i,
    phase (leafAt M (P.mate i)).group + (offset (P.mate i) : ℝ) +
      (endpointShift P i : ℝ) =
      (eta i : ℝ) * (phase (leafAt M i).group + (offset i : ℝ)) +
      (n i : ℝ) * delta + 2 * (k i : ℝ)
  halfOffset : ∀ i, (leafAt M i).group = 0 →
    (leafAt M (P.mate i)).group = 0 →
    (leafAt M i).row = (leafAt M (P.mate i)).row →
    offset (P.mate i) = offset i
  reverseSame : ∀ i, (leafAt M i).group = (leafAt M (P.mate i)).group →
    P.reverseEnds i = true → eta i = 1
  forwardSame : ∀ i, (leafAt M i).group = (leafAt M (P.mate i)).group →
    P.reverseEnds i = false → eta i = -1

theorem PhaseEquations.rational {M : Model} {P : Pairing M}
    (Q : PhaseEquations P) (hM : M.WellFormed) (hE : Events P) :
    RationalPhase Q.delta ∧ ∀ a : ℕ, a < M.groups → RationalPhase (Q.phase a) := by
  obtain ⟨⟨i, hi, hj, hr, hb⟩, ⟨j, hja, hsame, hbj⟩, hconn⟩ := hE
  have hsamei : (leafAt M i).group = (leafAt M (P.mate i)).group := hi.trans hj.symm
  have ei := Q.equation i
  simp only [hi, hj, Q.halfOffset i hi hj hr, Q.reverseSame i hsamei hb] at ei
  norm_num [endpointShift, hb] at ei
  have hd : RationalPhase Q.delta := half_rational Q.delta (Q.n i) (Q.k i) (by linarith)
  have ej := Q.equation j
  rw [← hsame, Q.forwardSame j hsame hbj] at ej
  norm_num [endpointShift, hbj] at ej
  have ha : RationalPhase (Q.phase (leafAt M j).group) :=
    anchor_rational (Q.phase (leafAt M j).group) Q.delta (Q.offset j)
      (Q.offset (P.mate j)) (Q.n j) (Q.k j) hd (by linarith only [ej])
  have haBound : (leafAt M j).group < M.groups :=
    lt_of_lt_of_le hja hM.2.2.1
  have step : ∀ a b : ℕ, GroupEdge P a b →
      RationalPhase (Q.phase a) → RationalPhase (Q.phase b) := by
    intro a b hab hx
    obtain ⟨e, he, he'⟩ := hab
    have eq := Q.equation e
    rw [he, he'] at eq
    exact transport_rational _ _ _ _ _ _ _ _ _ hx hd eq
  refine ⟨hd, ?_⟩
  intro a ha'
  have path := hconn (leafAt M j).group a haBound ha'
  clear ha'
  induction path with
  | refl => exact ha
  | tail _ edge ih => exact step _ _ edge ih

end CurvedDudeney.Zeta
