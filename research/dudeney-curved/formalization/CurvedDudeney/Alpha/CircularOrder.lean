import CurvedDudeney.Alpha.PositiveSector

set_option autoImplicit false

noncomputable section
namespace CurvedDudeney.Alpha

private theorem sin_pos_iff_of_between_neg_pi_pi {t : ℝ}
    (hlo : -Real.pi < t) (hhi : t < Real.pi) : 0 < Real.sin t ↔ 0 < t := by
  constructor
  · intro hs
    by_contra! ht
    rcases lt_or_eq_of_le ht with hneg | hzero
    · have h := Real.sin_pos_of_pos_of_lt_pi (show 0 < -t by linarith)
        (show -t < Real.pi by linarith)
      rw [Real.sin_neg] at h
      linarith
    · rw [hzero, Real.sin_zero] at hs
      exact (lt_irrefl _ hs).elim
  · intro ht
    exact Real.sin_pos_of_pos_of_lt_pi ht hhi

private theorem sin_nonpos_of_pi_le_of_lt_two_pi {t : ℝ}
    (hlo : Real.pi ≤ t) (hhi : t < 2 * Real.pi) : Real.sin t ≤ 0 := by
  rcases lt_or_eq_of_le hlo with ht | ht
  · have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < t - Real.pi by linarith)
      (show t - Real.pi < Real.pi by linarith)
    have h : Real.sin t = -Real.sin (t - Real.pi) := by
      rw [← Real.sin_add_pi]
      congr 1
      ring
    linarith
  · rw [← ht, Real.sin_pi]

/-- Within one positive turn, the signs of the three cyclic
determinants decide whether the intervening point precedes the end.
The sine characterization includes a straight (half-turn) sector. -/
theorem circular_sine_between {t θ : ℝ}
    (ht : 0 < t) (ht' : t < 2 * Real.pi) (hθ : 0 < θ) (hθ' : θ < 2 * Real.pi) :
    ((0 < Real.sin t ∧ 0 < Real.sin (θ - t)) ∨
      (0 < Real.sin (θ - t) ∧ 0 < Real.sin (-θ)) ∨
      (0 < Real.sin (-θ) ∧ 0 < Real.sin t)) ↔ t < θ := by
  have before_pi (h : 0 < Real.sin t) : t < Real.pi := by
    by_contra! hge
    exact (not_lt_of_ge (sin_nonpos_of_pi_le_of_lt_two_pi hge ht')) h
  by_cases hshort : θ ≤ Real.pi
  · have hneg : ¬ 0 < Real.sin (-θ) := by
      rw [Real.sin_neg]
      have hs : 0 ≤ Real.sin θ := by
        rcases lt_or_eq_of_le hshort with hh | hh
        · exact (Real.sin_pos_of_pos_of_lt_pi hθ hh).le
        · rw [hh, Real.sin_pi]
      linarith
    have hlogic :
        ((0 < Real.sin t ∧ 0 < Real.sin (θ - t)) ∨
          (0 < Real.sin (θ - t) ∧ 0 < Real.sin (-θ)) ∨
          (0 < Real.sin (-θ) ∧ 0 < Real.sin t)) ↔
          0 < Real.sin t ∧ 0 < Real.sin (θ - t) := by tauto
    rw [hlogic]
    constructor
    · rintro ⟨h1, h2⟩
      have htp := before_pi h1
      have h := (sin_pos_iff_of_between_neg_pi_pi
        (show -Real.pi < θ - t by linarith) (show θ - t < Real.pi by linarith)).mp h2
      linarith
    · intro h
      exact ⟨Real.sin_pos_of_pos_of_lt_pi ht (h.trans_le hshort),
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩
  · have hlarge : Real.pi < θ := lt_of_not_ge hshort
    have hneg : 0 < Real.sin (-θ) := by
      have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < θ - Real.pi by linarith)
        (show θ - Real.pi < Real.pi by linarith)
      have he : Real.sin θ = -Real.sin (θ - Real.pi) := by
        rw [← Real.sin_add_pi]
        congr 1
        ring
      rwa [Real.sin_neg, he, neg_neg]
    have hlogic :
        ((0 < Real.sin t ∧ 0 < Real.sin (θ - t)) ∨
          (0 < Real.sin (θ - t) ∧ 0 < Real.sin (-θ)) ∨
          (0 < Real.sin (-θ) ∧ 0 < Real.sin t)) ↔
          0 < Real.sin t ∨ 0 < Real.sin (θ - t) := by tauto
    rw [hlogic]
    by_cases htp : t < Real.pi
    · exact ⟨fun _ => htp.trans hlarge,
        fun _ => Or.inl (Real.sin_pos_of_pos_of_lt_pi ht htp)⟩
    · have htp' := le_of_not_gt htp
      have hd := sin_pos_iff_of_between_neg_pi_pi
        (show -Real.pi < θ - t by linarith) (show θ - t < Real.pi by linarith)
      constructor
      · intro h
        have hs := hd.mp (h.resolve_left (fun hh => htp (before_pi hh)))
        linarith
      · intro h
        exact Or.inr (hd.mpr (by linarith))

/-- The actual point reached by rotating the radius from x to p
counterclockwise through t. -/
def circleTrace (x p : Plane) (t : ℝ) : Plane :=
  Schoenflies.Plane.mk
    (x 0 + Real.cos t * (p 0 - x 0) - Real.sin t * (p 1 - x 1))
    (x 1 + Real.sin t * (p 0 - x 0) + Real.cos t * (p 1 - x 1))

@[simp] theorem circleTrace_zero_coord (x p : Plane) (t : ℝ) :
    circleTrace x p t 0 = x 0 + Real.cos t * (p 0 - x 0) - Real.sin t * (p 1 - x 1) := rfl

@[simp] theorem circleTrace_one_coord (x p : Plane) (t : ℝ) :
    circleTrace x p t 1 = x 1 + Real.sin t * (p 0 - x 0) + Real.cos t * (p 1 - x 1) := rfl

theorem circleTrace_zero (x p : Plane) : circleTrace x p 0 = p := by
  ext j
  fin_cases j <;> simp <;> ring

theorem exitDot_circleTrace (x p : Plane) (s t : ℝ) :
    exitDot x (circleTrace x p s) (circleTrace x p t) =
      dist p x ^ 2 * Real.cos (t - s) := by
  rw [dist_sq_coords, Real.cos_sub]
  simp only [exitDot, circleTrace_zero_coord, circleTrace_one_coord]
  ring

theorem exitDet_circleTrace (x p : Plane) (s t : ℝ) :
    exitDet x (circleTrace x p s) (circleTrace x p t) =
      dist p x ^ 2 * Real.sin (t - s) := by
  rw [dist_sq_coords, Real.sin_sub]
  simp only [exitDet, circleTrace_zero_coord, circleTrace_one_coord]
  ring

theorem eq_circleTrace_of_exitAngle {x p q : Plane} {r θ : ℝ} (hr : 0 < r)
    (hp : dist p x = r) (hc : exitDot x p q = r ^ 2 * Real.cos θ)
    (hs : exitDet x p q = r ^ 2 * Real.sin θ) : q = circleTrace x p θ := by
  have hd : exitDot x p q = exitDot x p (circleTrace x p θ) := by
    have h := exitDot_circleTrace x p 0 θ
    rw [circleTrace_zero, sub_zero, hp] at h
    exact hc.trans h.symm
  have he : exitDet x p q = exitDet x p (circleTrace x p θ) := by
    have h := exitDet_circleTrace x p 0 θ
    rw [circleTrace_zero, sub_zero, hp] at h
    exact hs.trans h.symm
  unfold exitDot at hd
  unfold exitDet at he
  have hr2 : dist p x ^ 2 ≠ 0 := by rw [hp]; exact pow_ne_zero _ (ne_of_gt hr)
  have h0 : dist p x ^ 2 * (q 0 - circleTrace x p θ 0) = 0 := by
    rw [dist_sq_coords]
    linear_combination (p 0 - x 0) * hd - (p 1 - x 1) * he
  have h1 : dist p x ^ 2 * (q 1 - circleTrace x p θ 1) = 0 := by
    rw [dist_sq_coords]
    linear_combination (p 1 - x 1) * hd + (p 0 - x 0) * he
  ext j
  fin_cases j
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hr2)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hr2)

theorem exitCCWBetween_circleTrace {x p q : Plane} {r t θ : ℝ}
    (hr : 0 < r) (hp : dist p x = r)
    (ht : 0 < t) (ht' : t < 2 * Real.pi) (hθ : 0 < θ) (hθ' : θ < 2 * Real.pi)
    (hc : exitDot x p q = r ^ 2 * Real.cos θ)
    (hs : exitDet x p q = r ^ 2 * Real.sin θ) :
    ExitCCWBetween x p (circleTrace x p t) q ↔ t < θ := by
  have hq := eq_circleTrace_of_exitAngle hr hp hc hs
  have h1 : exitDet x p (circleTrace x p t) = r ^ 2 * Real.sin t := by
    simpa only [circleTrace_zero, sub_zero, hp] using exitDet_circleTrace x p 0 t
  have h2 : exitDet x (circleTrace x p t) q = r ^ 2 * Real.sin (θ - t) := by
    rw [hq, exitDet_circleTrace, hp]
  have h3 : exitDet x q p = r ^ 2 * Real.sin (-θ) := by
    rw [hq]
    simpa only [circleTrace_zero, zero_sub, hp] using exitDet_circleTrace x p θ 0
  have hPos (v : ℝ) : 0 < r ^ 2 * v ↔ 0 < v := by
    have hr2 : 0 < r ^ 2 := by positivity
    exact mul_pos_iff_of_pos_left hr2
  simpa only [ExitCCWBetween, h1, h2, h3, hPos] using circular_sine_between ht ht' hθ hθ'

end CurvedDudeney.Alpha
