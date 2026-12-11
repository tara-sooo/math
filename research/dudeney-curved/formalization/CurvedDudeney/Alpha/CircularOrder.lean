import CurvedDudeney.Alpha.PositiveSector
import CurvedDudeney.Delta.RoundTwoArcs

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
  fin_cases j <;> simp

theorem circleTrace_two_pi (x p : Plane) : circleTrace x p (2 * Real.pi) = p := by
  ext j
  fin_cases j
  · change circleTrace x p (2 * Real.pi) 0 = p 0
    rw [circleTrace_zero_coord, Real.cos_two_pi, Real.sin_two_pi]
    ring
  · change circleTrace x p (2 * Real.pi) 1 = p 1
    rw [circleTrace_one_coord, Real.cos_two_pi, Real.sin_two_pi]
    ring

theorem circleTrace_continuous (x p : Plane) : Continuous (circleTrace x p) := by
  let n := Schoenflies.Plane.mk (-(p 1 - x 1)) (p 0 - x 0)
  have he : circleTrace x p = fun t => x + Real.cos t • (p - x) + Real.sin t • n := by
    funext t
    ext j
    fin_cases j
    · change circleTrace x p t 0 =
        x 0 + Real.cos t * (p 0 - x 0) + Real.sin t * (-(p 1 - x 1))
      rw [circleTrace_zero_coord]
      ring
    · change circleTrace x p t 1 =
        x 1 + Real.cos t * (p 1 - x 1) + Real.sin t * (p 0 - x 0)
      rw [circleTrace_one_coord]
      ring
  rw [he]
  fun_prop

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

theorem circleTrace_dist (x p : Plane) (t : ℝ) :
    dist (circleTrace x p t) x = dist p x := by
  have hdot (y : Plane) : exitDot x y y = dist y x ^ 2 := by
    rw [dist_sq_coords]
    unfold exitDot
    ring
  have hs := exitDot_circleTrace x p t t
  rw [sub_self, Real.cos_zero, mul_one, hdot] at hs
  have hp : (dist (circleTrace x p t) x - dist p x) *
      (dist (circleTrace x p t) x + dist p x) = 0 := by
    nlinarith only [hs]
  rcases mul_eq_zero.mp hp with h | h
  · exact sub_eq_zero.mp h
  · linarith [show 0 ≤ dist (circleTrace x p t) x from dist_nonneg,
      show 0 ≤ dist p x from dist_nonneg]

theorem circleTrace_injOn {x p : Plane} (hp : p ≠ x) {l u : ℝ}
    (hwidth : u - l < 2 * Real.pi) :
    Set.InjOn (circleTrace x p) (Set.Icc l u) := by
  intro s hs t ht he
  have hhi : t - s < 2 * Real.pi := by linarith [hs.1, ht.2]
  have hlo : -(2 * Real.pi) < t - s := by linarith [hs.2, ht.1]
  have hdot := exitDot_circleTrace x p s t
  rw [← he] at hdot
  have hs0 := exitDot_circleTrace x p s s
  rw [sub_self, Real.cos_zero, mul_one] at hs0
  have hzero : dist p x ^ 2 ≠ 0 := pow_ne_zero _ (ne_of_gt (dist_pos.mpr hp))
  have hc : Real.cos (t - s) = 1 := mul_left_cancel₀ hzero (by
    rw [mul_one, ← hdot, hs0])
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp hc
  have hn0 : n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hle : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      have hmul := mul_le_mul_of_nonneg_right hle (show 0 ≤ 2 * Real.pi by positivity)
      linarith
    · have hle : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have hmul := mul_le_mul_of_nonneg_right hle (show 0 ≤ 2 * Real.pi by positivity)
      linarith
  rw [hn0, Int.cast_zero, zero_mul] at hn
  linarith

private theorem circleAffine_mem {l u : ℝ} (hlu : l < u) (t : ↥(Set.Icc (0 : ℝ) 1)) :
    l + (u - l) * t.val ∈ Set.Icc l u := by
  constructor
  · have h := mul_nonneg (sub_nonneg.mpr hlu.le) t.property.1
    linarith
  · have h := mul_nonneg (sub_nonneg.mpr hlu.le) (sub_nonneg.mpr t.property.2)
    nlinarith

/-- A positively traversed circular subarc of less than a full turn. -/
def circleSubarc (x p : Plane) {l u : ℝ} (hp : p ≠ x)
    (hlu : l < u) (hwidth : u - l < 2 * Real.pi) : Arc where
  point := fun t => circleTrace x p (l + (u - l) * t.val)
  continuous := (circleTrace_continuous x p).comp
    (continuous_const.add (continuous_const.mul continuous_subtype_val))
  injective := by
    intro s t h
    have he := circleTrace_injOn hp hwidth (circleAffine_mem hlu s) (circleAffine_mem hlu t) h
    have hm : (u - l) * (s.val - t.val) = 0 := by nlinarith only [he]
    exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hlu.ne')))

theorem circleSubarc_start (x p : Plane) {l u : ℝ} (hp : p ≠ x)
    (hlu : l < u) (hwidth : u - l < 2 * Real.pi) :
    (circleSubarc x p hp hlu hwidth).start = circleTrace x p l := by
  change circleTrace x p (l + (u - l) * 0) = circleTrace x p l
  rw [mul_zero, add_zero]

theorem circleSubarc_finish (x p : Plane) {l u : ℝ} (hp : p ≠ x)
    (hlu : l < u) (hwidth : u - l < 2 * Real.pi) :
    (circleSubarc x p hp hlu hwidth).finish = circleTrace x p u := by
  change circleTrace x p (l + (u - l) * 1) = circleTrace x p u
  congr 1
  ring

theorem circleSubarc_carrier (x p : Plane) {l u : ℝ} (hp : p ≠ x)
    (hlu : l < u) (hwidth : u - l < 2 * Real.pi) :
    (circleSubarc x p hp hlu hwidth).carrier = circleTrace x p '' Set.Icc l u := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, circleAffine_mem hlu t, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    have hd : 0 < u - l := sub_pos.mpr hlu
    let t : ↥(Set.Icc (0 : ℝ) 1) := ⟨(v - l) / (u - l), div_nonneg (sub_nonneg.mpr hv.1) hd.le,
      (div_le_iff₀ hd).mpr (by linarith [hv.2])⟩
    refine ⟨t, ?_⟩
    change circleTrace x p (l + (u - l) * ((v - l) / (u - l))) = circleTrace x p v
    congr 1
    rw [mul_comm (u - l), div_mul_cancel₀ _ (ne_of_gt hd)]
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

private theorem circleTrace_rep {x p y : Plane} {r : ℝ}
    (hr : 0 < r) (hp : dist p x = r) (hy : y ∈ Metric.sphere x r) :
    ∃ t ∈ Set.Ico (0 : ℝ) (2 * Real.pi), circleTrace x p t = y := by
  by_cases he : p = y
  · exact ⟨0, ⟨le_rfl, by positivity⟩, (circleTrace_zero x p).trans he⟩
  · obtain ⟨t, ht, ht', hc, hs⟩ := exitAngle_exists hr hp (Metric.mem_sphere.mp hy) he
    exact ⟨t, ⟨ht.le, ht'⟩, (eq_circleTrace_of_exitAngle hr hp hc hs).symm⟩

/-- The determinant definition selects the actual positively traversed
closed subarc of the circle. -/
theorem exitCCWArc_eq_trace {x p q : Plane} {r θ : ℝ}
    (hr : 0 < r) (hp : dist p x = r) (hθ : 0 < θ) (hθ' : θ < 2 * Real.pi)
    (hc : exitDot x p q = r ^ 2 * Real.cos θ)
    (hs : exitDet x p q = r ^ 2 * Real.sin θ) :
    exitCCWArc x r p q = circleTrace x p '' Set.Icc 0 θ := by
  have hq := eq_circleTrace_of_exitAngle hr hp hc hs
  ext y
  constructor
  · rintro (hy | ⟨hy, ht⟩)
    · rcases Set.mem_insert_iff.mp hy with hp' | hq'
      · exact ⟨0, ⟨le_rfl, hθ.le⟩, (circleTrace_zero x p).trans hp'.symm⟩
      · exact ⟨θ, ⟨hθ.le, le_rfl⟩, hq.symm.trans (Set.mem_singleton_iff.mp hq').symm⟩
    · obtain ⟨t, htRange, hty⟩ := circleTrace_rep hr hp hy
      by_cases hzero : t = 0
      · exact ⟨t, ⟨htRange.1, by rw [hzero]; exact hθ.le⟩, hty⟩
      · have hpos := lt_of_le_of_ne htRange.1 (Ne.symm hzero)
        have hlt := (exitCCWBetween_circleTrace hr hp hpos htRange.2 hθ hθ' hc hs).mp
          (hty.symm ▸ ht)
        exact ⟨t, ⟨htRange.1, hlt.le⟩, hty⟩
  · rintro ⟨t, ht, rfl⟩
    by_cases hzero : t = 0
    · exact Or.inl (Set.mem_insert_iff.mpr (Or.inl (by rw [hzero, circleTrace_zero])))
    by_cases he : t = θ
    · exact Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (by rw [he, ← hq])))
    · have hlt := lt_of_le_of_ne ht.2 he
      exact Or.inr ⟨Metric.mem_sphere.mpr ((circleTrace_dist x p t).trans hp),
        (exitCCWBetween_circleTrace hr hp (lt_of_le_of_ne ht.1 (Ne.symm hzero))
          (hlt.trans hθ') hθ hθ' hc hs).mpr hlt⟩

/-- The positive subarc and the remaining negatively traversed subarc
are the two actual sides of the boundary circle cut at p and q. -/
theorem circleTrace_cutPair {x p q : Plane} {r θ : ℝ}
    (hr : 0 < r) (hp : dist p x = r) (hθ : 0 < θ) (hθ' : θ < 2 * Real.pi)
    (hc : exitDot x p q = r ^ 2 * Real.cos θ)
    (hs : exitDet x p q = r ^ 2 * Real.sin θ) :
    Schoenflies.IsCutPair (Metric.sphere x r) p q (exitCCWArc x r p q)
      (circleTrace x p '' Set.Icc θ (2 * Real.pi)) := by
  have hpn : p ≠ x := fun h => (ne_of_gt hr) (hp.symm.trans (dist_eq_zero.mpr h))
  have hq := eq_circleTrace_of_exitAngle hr hp hc hs
  have hArc := exitCCWArc_eq_trace hr hp hθ hθ' hc hs
  let a := circleSubarc x p hpn hθ (show θ - 0 < 2 * Real.pi by linarith)
  let b := circleSubarc x p hpn hθ' (show 2 * Real.pi - θ < 2 * Real.pi by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have ha := arc_upstream a
    dsimp only [a] at ha
    rwa [circleSubarc_carrier, circleSubarc_start, circleSubarc_finish,
      circleTrace_zero, ← hq, ← hArc] at ha
  · have hb := arc_upstream (Delta.reverseArc b)
    dsimp only [b] at hb
    rwa [Delta.reverseArc_carrier, Delta.reverseArc_start, Delta.reverseArc_finish,
      circleSubarc_carrier, circleSubarc_start, circleSubarc_finish, circleTrace_two_pi, ← hq] at hb
  · rw [hArc]
    ext y
    constructor
    · rintro (⟨t, _, rfl⟩ | ⟨t, _, rfl⟩) <;>
        exact Metric.mem_sphere.mpr ((circleTrace_dist x p t).trans hp)
    · intro hy
      obtain ⟨t, ht, rfl⟩ := circleTrace_rep hr hp hy
      by_cases h : t ≤ θ
      · exact Or.inl ⟨t, ⟨ht.1, h⟩, rfl⟩
      · exact Or.inr ⟨t, ⟨le_of_not_ge h, ht.2.le⟩, rfl⟩
  · rw [hArc]
    ext y
    constructor
    · rintro ⟨⟨s, hsI, hsy⟩, ⟨t, htI, hty⟩⟩
      by_cases hend : s = 0 ∧ t = 2 * Real.pi
      · exact Set.mem_insert_iff.mpr (Or.inl (hsy.symm.trans (by rw [hend.1, circleTrace_zero])))
      · have hwidth : t - s < 2 * Real.pi := by
          by_contra! h
          exact hend ⟨by linarith [hsI.1, htI.2], by linarith [hsI.1, htI.2]⟩
        have hst : s ≤ t := hsI.2.trans htI.1
        have he : s = t := circleTrace_injOn hpn hwidth ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩
          (hsy.trans hty.symm)
        have hsθ : s = θ := le_antisymm hsI.2 (by rw [he]; exact htI.1)
        exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr
          (hsy.symm.trans (by rw [hsθ, ← hq])))
    · intro hy
      rcases Set.mem_insert_iff.mp hy with hp' | hq'
      · exact ⟨⟨0, ⟨le_rfl, hθ.le⟩, (circleTrace_zero x p).trans hp'.symm⟩,
          ⟨2 * Real.pi, ⟨hθ'.le, le_rfl⟩, (circleTrace_two_pi x p).trans hp'.symm⟩⟩
      · have he := hq.symm.trans (Set.mem_singleton_iff.mp hq').symm
        exact ⟨⟨θ, ⟨hθ.le, le_rfl⟩, he⟩, ⟨θ, ⟨le_rfl, hθ'.le⟩, he⟩⟩

end CurvedDudeney.Alpha
