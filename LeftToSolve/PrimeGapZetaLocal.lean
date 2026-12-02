import Mathlib

/-
MIT License

Copyright (c) 2026 Scott McColm

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Ported portions of Scott McColm, Riemann Zeta/GuthMaynard/ZetaBounds.lean
and ZeroCount.lean, revision 2ace9e7c09a69fdcd1edae1ab6deb7cb3b4df1be:
https://github.com/smccolm/Lean/tree/2ace9e7c09a69fdcd1edae1ab6deb7cb3b4df1be/Riemann%20Zeta
Adaptation for Lean/mathlib v4.33.1 and the MO429783 local-density task.
The new bin estimate covers Re rho >= 1/2 and either sign of the ordinate.
-/

open Complex Filter Set MeasureTheory Asymptotics MeromorphicOn
open scoped Topology ArithmeticFunction.Moebius ComplexOrder BigOperators

namespace RiemannZeta.GuthMaynard

/-- The bounded fractional-part kernel used in Abel's integral continuation of zeta.
It is cut off below one so its Mellin transform has no singularity at zero. -/
noncomputable def abelZetaKernel (x : ℝ) : ℂ :=
  if 1 < x then ((Int.fract x : ℝ) : ℂ) else 0

lemma abelZetaKernel_eq_of_one_lt {x : ℝ} (hx : 1 < x) :
    abelZetaKernel x = ((Int.fract x : ℝ) : ℂ) := by
  simp [abelZetaKernel, hx]

lemma abelZetaKernel_eq_zero_of_le_one {x : ℝ} (hx : x ≤ 1) :
    abelZetaKernel x = 0 := by
  simp [abelZetaKernel, not_lt.mpr hx]

lemma norm_abelZetaKernel_le_one (x : ℝ) : ‖abelZetaKernel x‖ ≤ 1 := by
  by_cases hx : 1 < x
  · rw [abelZetaKernel_eq_of_one_lt hx, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Int.fract_nonneg x)]
    exact (Int.fract_lt_one x).le
  · rw [abelZetaKernel_eq_zero_of_le_one (not_lt.mp hx), norm_zero]
    norm_num

lemma measurable_abelZetaKernel : Measurable abelZetaKernel := by
  apply Measurable.ite measurableSet_Ioi
  · exact Complex.measurable_ofReal.comp measurable_fract
  · exact measurable_const

lemma locallyIntegrableOn_abelZetaKernel :
    LocallyIntegrableOn abelZetaKernel (Ioi 0) := by
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
  intro k hk hkCompact
  apply IntegrableOn.of_bound hkCompact.measure_lt_top
  · exact measurable_abelZetaKernel.aestronglyMeasurable.restrict
  · filter_upwards with x
    exact norm_abelZetaKernel_le_one x

lemma abelZetaKernel_isBigO_atTop :
    abelZetaKernel =O[atTop] (fun x : ℝ => x ^ (0 : ℝ)) := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.rpow_zero, norm_one, one_mul]
  exact norm_abelZetaKernel_le_one x

lemma abelZetaKernel_isBigO_zero (b : ℝ) :
    abelZetaKernel =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ (-b)) := by
  apply IsBigO.of_bound 1
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
  rw [abelZetaKernel_eq_zero_of_le_one hx.2.le, norm_zero]
  positivity

/-- Abel's remainder integral, represented as a Mellin transform. -/
noncomputable def abelZetaRemainder (s : ℂ) : ℂ :=
  mellin abelZetaKernel (-s)

lemma differentiableAt_abelZetaRemainder {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ abelZetaRemainder s := by
  unfold abelZetaRemainder
  have hMellin : DifferentiableAt ℂ (mellin abelZetaKernel) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -s.re - 1)
      locallyIntegrableOn_abelZetaKernel (by simpa using abelZetaKernel_isBigO_atTop)
      (by simpa using hs) (abelZetaKernel_isBigO_zero (-s.re - 1)) (by simp)
  exact hMellin.comp s (hasDerivAt_neg s).differentiableAt

lemma mellinConvergent_abelZetaKernel {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent abelZetaKernel (-s) :=
  mellinConvergent_of_isBigO_rpow (a := 0) (b := -s.re - 1)
    locallyIntegrableOn_abelZetaKernel (by simpa using abelZetaKernel_isBigO_atTop)
    (by simpa using hs) (abelZetaKernel_isBigO_zero (-s.re - 1)) (by simp)

/-- Abel's Mellin remainder is the usual fractional-part integral over `(1, ∞)`. -/
lemma abelZetaRemainder_eq_integral {s : ℂ} (hs : 0 < s.re) :
    abelZetaRemainder s =
      ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  let F : ℝ → ℂ := fun t => (t : ℂ) ^ (-s - 1) * abelZetaKernel t
  have hF : IntegrableOn F (Ioi (0 : ℝ)) := by
    simpa [MellinConvergent, F, smul_eq_mul] using mellinConvergent_abelZetaKernel hs
  have hFleft : IntegrableOn F (Ioc (0 : ℝ) 1) :=
    hF.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by norm_num)))
  have hFright : IntegrableOn F (Ioi (1 : ℝ)) :=
    hF.mono_set (Ioi_subset_Ioi (by norm_num))
  rw [abelZetaRemainder, mellin]
  change (∫ t in Ioi (0 : ℝ), F t) = _
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hFleft hFright]
  have hLeft : ∫ t in Ioc (0 : ℝ) 1, F t = 0 := by
    rw [show (∫ t in Ioc (0 : ℝ) 1, F t) = ∫ _t in Ioc (0 : ℝ) 1, (0 : ℂ) by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      simp [F, abelZetaKernel_eq_zero_of_le_one ht.2]]
    simp
  rw [hLeft, zero_add]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only [F]
  rw [abelZetaKernel_eq_of_one_lt ht]
  rw [mul_comm]
  congr 1
  ring_nf

lemma integrableOn_abelZetaRemainder_integrand {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn
      (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (Ioi (1 : ℝ)) := by
  have hF : IntegrableOn
      (fun t : ℝ => (t : ℂ) ^ (-s - 1) * abelZetaKernel t) (Ioi (0 : ℝ)) := by
    simpa [MellinConvergent, smul_eq_mul] using mellinConvergent_abelZetaKernel hs
  have hF' := hF.mono_set (Ioi_subset_Ioi (show (0 : ℝ) ≤ 1 by norm_num))
  rw [integrableOn_congr_fun (s := Ioi (1 : ℝ)) (g := fun t : ℝ =>
      (t : ℂ) ^ (-s - 1) * abelZetaKernel t) (fun t ht => by
        dsimp only
        rw [abelZetaKernel_eq_of_one_lt ht, mul_comm]
        congr 1
        ring_nf) measurableSet_Ioi]
  exact hF'

/-- The pole-removed zeta function, with its removable value filled in at one. -/
noncomputable def regularizedRiemannZeta (s : ℂ) : ℂ :=
  Function.update (fun z => (z - 1) * riemannZeta z) 1 1 s

/-- The holomorphic Abel-continuation expression on `Re(s) > 0`. -/
noncomputable def regularizedAbelZeta (s : ℂ) : ℂ :=
  s - s * (s - 1) * abelZetaRemainder s

lemma differentiableAt_regularizedRiemannZeta (s : ℂ) :
    DifferentiableAt ℂ regularizedRiemannZeta s := by
  change DifferentiableAt ℂ
    (Function.update (fun z : ℂ => (z - 1) * riemannZeta z) 1 1) s
  by_cases hs : s = 1
  · subst s
    refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hbase : DifferentiableAt ℂ (fun w : ℂ => (w - 1) * riemannZeta w) z :=
        (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hz)
      apply hbase.congr_of_eventuallyEq
      filter_upwards [eventually_ne_nhds hz] with w hw
      simpa using Function.update_of_ne (f := fun w : ℂ => (w - 1) * riemannZeta w)
        (v := (1 : ℂ)) hw
    · rw [continuousAt_update_same]
      exact riemannZeta_residue_one
  · have hbase : DifferentiableAt ℂ (fun w : ℂ => (w - 1) * riemannZeta w) s :=
      (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)
    apply hbase.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hs] with w hw
    simpa using Function.update_of_ne (f := fun w : ℂ => (w - 1) * riemannZeta w)
      (v := (1 : ℂ)) hw

lemma differentiableAt_regularizedAbelZeta {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ regularizedAbelZeta s := by
  unfold regularizedAbelZeta
  exact differentiableAt_id.sub
    ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
      (differentiableAt_abelZetaRemainder hs))

lemma sum_one_Icc (n : ℕ) :
    ∑ _k ∈ Finset.Icc 1 n, (1 : ℂ) = n := by
  simp

lemma sum_one_Icc_isBigO :
    (fun n : ℕ => ∑ _k ∈ Finset.Icc 1 n, (1 : ℂ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
  apply IsBigO.of_bound 1
  filter_upwards with n
  simp

lemma natFloor_cast_complex (t : ℝ) (ht : 1 < t) :
    ((⌊t⌋₊ : ℕ) : ℂ) = (t : ℂ) - ((Int.fract t : ℝ) : ℂ) := by
  have hfloor : (⌊t⌋₊ : ℝ) = t - Int.fract t := by
    rw [natCast_floor_eq_intCast_floor (zero_le_one.trans ht.le)]
    linarith [Int.floor_add_fract t]
  exact_mod_cast hfloor

lemma integral_Ioi_cpow_neg {s : ℂ} (hs : 1 < s.re) :
    (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s)) = 1 / (s - 1) := by
  rw [integral_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one]
  simp only [ofReal_one, one_cpow]
  rw [show -s + 1 = -(s - 1) by ring, neg_div_neg_eq]

lemma riemannZeta_eq_abel_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * (1 / (s - 1) - abelZetaRemainder s) := by
  have hSeries := LSeries_eq_mul_integral (1 : ℕ → ℂ) zero_le_one hs
    (LSeriesSummable_one_iff.mpr hs) sum_one_Icc_isBigO
  rw [LSeries_one_eq_riemannZeta hs] at hSeries
  have hPower : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi (1 : ℝ)) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one
  have hRemainder := integrableOn_abelZetaRemainder_integrand (zero_lt_one.trans hs)
  rw [hSeries]
  congr 1
  calc
    (∫ t in Ioi (1 : ℝ),
        (∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℂ)) * (t : ℂ) ^ (-(s + 1))) =
        ∫ t in Ioi (1 : ℝ),
          ((t : ℂ) ^ (-s) - ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [sum_one_Icc, natFloor_cast_complex t ht, sub_mul]
      congr 1
      have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt (zero_lt_one.trans ht))
      calc
        (t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
            (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-(s + 1)) := by rw [cpow_one]
        _ = (t : ℂ) ^ ((1 : ℂ) + (-(s + 1))) := (cpow_add _ _ ht0).symm
        _ = (t : ℂ) ^ (-s) := by congr 1; ring
    _ = (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s)) -
        ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
      rw [integral_sub hPower hRemainder]
    _ = 1 / (s - 1) - abelZetaRemainder s := by
      rw [integral_Ioi_cpow_neg hs, abelZetaRemainder_eq_integral (zero_lt_one.trans hs)]

lemma regularized_zeta_eq_abel_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    regularizedRiemannZeta s = regularizedAbelZeta s := by
  have hs1 : s ≠ 1 := ne_of_apply_ne re (by simp; linarith)
  rw [regularizedRiemannZeta, Function.update_of_ne hs1, regularizedAbelZeta,
    riemannZeta_eq_abel_of_one_lt_re hs]
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp [hsub]

/-- Abel's expression analytically continues the pole-removed zeta function throughout
the right half-plane. -/
theorem regularized_zeta_eq_abel {s : ℂ} (hs : 0 < s.re) :
    regularizedRiemannZeta s = regularizedAbelZeta s := by
  let U : Set ℂ := {z | 0 < z.re}
  have hUOpen : IsOpen U := isOpen_lt continuous_const continuous_re
  have hZetaDiff : DifferentiableOn ℂ regularizedRiemannZeta U := fun z _hz =>
    (differentiableAt_regularizedRiemannZeta z).differentiableWithinAt
  have hZeta : AnalyticOnNhd ℂ regularizedRiemannZeta U :=
    hZetaDiff.analyticOnNhd hUOpen
  have hAbelDiff : DifferentiableOn ℂ regularizedAbelZeta U := fun z hz =>
    (differentiableAt_regularizedAbelZeta hz).differentiableWithinAt
  have hAbel : AnalyticOnNhd ℂ regularizedAbelZeta U :=
    hAbelDiff.analyticOnNhd hUOpen
  have hEventually : regularizedRiemannZeta =ᶠ[𝓝 (2 : ℂ)] regularizedAbelZeta := by
    have hOpen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hOpen.mem_nhds (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    exact regularized_zeta_eq_abel_of_one_lt_re hz
  exact hZeta.eqOn_of_preconnected_of_eventuallyEq hAbel
    (convex_halfSpace_re_gt 0).isPreconnected (by change (0 : ℝ) < 2; norm_num) hEventually hs

/-- Abel's integral formula for zeta in `Re(s) > 0`, away from its pole. -/
theorem riemannZeta_eq_abel {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = s / (s - 1) - s * abelZetaRemainder s := by
  have h := regularized_zeta_eq_abel hs
  rw [regularizedRiemannZeta, Function.update_of_ne hs1, regularizedAbelZeta] at h
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp [hsub] at h ⊢
  linear_combination h

/-- The fractional-part remainder in Abel's zeta formula is at most `1 / Re(s)`. -/
theorem norm_abelZetaRemainder_le {s : ℂ} (hs : 0 < s.re) :
    ‖abelZetaRemainder s‖ ≤ 1 / s.re := by
  have hInt := integrableOn_abelZetaRemainder_integrand hs
  have hPower : IntegrableOn (fun t : ℝ => t ^ (-s.re - 1)) (Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  rw [abelZetaRemainder_eq_integral hs]
  calc
    ‖∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤
        ∫ t in Ioi (1 : ℝ), ‖((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (1 : ℝ), t ^ (-s.re - 1) := by
      apply setIntegral_mono_on hInt.norm hPower measurableSet_Ioi
      intro t ht
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t),
        norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht)]
      change Int.fract t * t ^ (-(s.re + 1)) ≤ t ^ (-s.re - 1)
      rw [show -(s.re + 1) = -s.re - 1 by ring]
      have hpow : 0 ≤ t ^ (-s.re - 1) := Real.rpow_nonneg (zero_lt_one.trans ht).le _
      exact mul_le_of_le_one_left hpow (Int.fract_lt_one t).le
    _ = 1 / s.re := by
      rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
      rw [show -s.re - 1 + 1 = -s.re by ring, neg_div_neg_eq]

/-- A deliberately coarse pointwise zeta bound in the pole-free part of the right half-plane.
It is tailored to the Jensen discs used in the zero-count argument. -/
theorem norm_riemannZeta_le_five_mul_norm {s : ℂ} (hre : (1 / 4 : ℝ) ≤ s.re)
    (him : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 5 * ‖s‖ := by
  have hrePos : 0 < s.re := lt_of_lt_of_le (by norm_num) hre
  have hs1 : s ≠ 1 := by
    intro h
    subst s
    norm_num at him
  have hDen : 1 ≤ ‖s - 1‖ := by
    calc
      1 ≤ |(s - 1).im| := by simpa using him
      _ ≤ ‖s - 1‖ := abs_im_le_norm _
  have hRem : ‖abelZetaRemainder s‖ ≤ 4 := by
    calc
      ‖abelZetaRemainder s‖ ≤ 1 / s.re := norm_abelZetaRemainder_le hrePos
      _ ≤ 4 := (div_le_iff₀ hrePos).2 (by nlinarith)
  rw [riemannZeta_eq_abel hrePos hs1]
  calc
    ‖s / (s - 1) - s * abelZetaRemainder s‖ ≤
        ‖s / (s - 1)‖ + ‖s * abelZetaRemainder s‖ := norm_sub_le _ _
    _ = ‖s‖ / ‖s - 1‖ + ‖s‖ * ‖abelZetaRemainder s‖ := by rw [norm_div, norm_mul]
    _ ≤ ‖s‖ + ‖s‖ * 4 := by
      gcongr
      exact div_le_self (norm_nonneg s) hDen
    _ = 5 * ‖s‖ := by ring


noncomputable def analyticVanishingOrder (f : ℂ → ℂ) (s : ℂ) : ℕ :=
  analyticOrderNatAt f s

/-- A finite sum of analytic multiplicities inside a compact preconnected domain is bounded by
the corresponding divisor finsum.  This is the bridge between the project's `Finset` zero counts
and Mathlib's Jensen inequality. -/
theorem finset_analyticVanishingOrder_le_finsum_divisor {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsCompact U) (hpre : IsPreconnected U)
    {c : ℂ} (hc : c ∈ U) (hcOrder : analyticOrderAt f c ≠ ⊤)
    (S : Finset ℂ) (hSU : ∀ u ∈ S, u ∈ U) :
    ((∑ u ∈ S, analyticVanishingOrder f u : ℕ) : ℝ) ≤
      ((∑ᶠ u, divisor f U u : ℤ) : ℝ) := by
  let g : ℂ → ℝ := fun u => if u ∈ S then (analyticOrderNatAt f u : ℝ) else 0
  let d : ℂ → ℝ := fun u => (divisor f U u : ℝ)
  have hgFin : Function.HasFiniteSupport g := by
    apply Set.Finite.subset S.finite_toSet
    intro u hu
    simp only [Function.mem_support, ne_eq] at hu
    by_contra huS
    have huS' : u ∉ S := by simpa using huS
    exact hu (by simp [g, huS'])
  have hdFin : Function.HasFiniteSupport d := by
    have hfin := (divisor f U).finiteSupport hU
    exact hfin.subset (by
      intro u hu
      simpa only [Function.mem_support, d, Int.cast_eq_zero, ne_eq] using hu)
  have hgd : g ≤ d := by
    intro u
    by_cases huS : u ∈ S
    · have huU := hSU u huS
      have huOrder := hf.analyticOrderAt_ne_top_of_isPreconnected hpre hc huU hcOrder
      simp only [g, d, if_pos huS]
      rw [hf.divisor_apply huU, ← Nat.cast_analyticOrderNatAt huOrder]
      simp
    · simp only [g, if_neg huS]
      change 0 ≤ (divisor f U u : ℝ)
      exact_mod_cast hf.divisor_nonneg u
  have hle := finsum_le_finsum' hgFin hdFin hgd
  have hgSum : ∑ᶠ u, g u = ∑ u ∈ S, g u :=
    finsum_eq_sum_of_support_subset g (by
      intro u hu
      simp only [Function.mem_support, ne_eq] at hu
      by_contra huS
      have huS' : u ∉ S := by simpa using huS
      exact hu (by simp [g, huS']))
  have hdSum : ((∑ᶠ u, divisor f U u : ℤ) : ℝ) = ∑ᶠ u, d u := by
    simpa [d] using map_finsum (Int.castRingHom ℝ) ((divisor f U).finiteSupport hU)
  change ((∑ u ∈ S, analyticOrderNatAt f u : ℕ) : ℝ) ≤ _
  calc
    ((∑ u ∈ S, analyticOrderNatAt f u : ℕ) : ℝ) = ∑ u ∈ S, g u := by simp [g]
    _ = ∑ᶠ u, g u := hgSum.symm
    _ ≤ ∑ᶠ u, d u := hle
    _ = ((∑ᶠ u, divisor f U u : ℤ) : ℝ) := hdSum.symm


lemma moebius_coeff_norm_le_one (n : ℕ) :
    ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ ‖(1 : ℂ)‖ := by
  rw [Complex.norm_intCast, norm_one]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

/-- On the line `Re(s) = 2`, the Möbius Dirichlet series has norm less than
`5 / 3`, by comparison with `ζ(2) = π² / 6`. -/
lemma moebius_LSeries_norm_lt_five_thirds (u : ℝ) :
    ‖LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) (2 + u * I)‖ <
      (5 / 3 : ℝ) := by
  let s : ℂ := 2 + u * I
  have hsRe : s.re = 2 := by simp [s]
  have hs : 1 < s.re := by rw [hsRe]; norm_num
  have hSumM : LSeriesSummable
      (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  have hSumTwo : LSeriesSummable 1 (2 : ℂ) :=
    LSeriesSummable_one_iff.mpr (by norm_num)
  rw [LSeries]
  calc
    ‖∑' n, LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖ ≤
        ∑' n, ‖LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖ :=
      norm_tsum_le_tsum_norm hSumM.norm
    _ ≤ ∑' n, ‖LSeries.term 1 (2 : ℂ) n‖ := by
      apply hSumM.norm.tsum_le_tsum _ hSumTwo.norm
      intro n
      calc
        ‖LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖ ≤
            ‖LSeries.term 1 s n‖ :=
          LSeries.norm_term_le s (moebius_coeff_norm_le_one n)
        _ = ‖LSeries.term 1 (2 : ℂ) n‖ := by
          rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hsRe]
          norm_num
    _ = (LSeries 1 (2 : ℂ)).re := by
      rw [LSeries, Complex.re_tsum hSumTwo]
      apply tsum_congr
      intro n
      have hn : (0 : ℂ) ≤ LSeries.term 1 (2 : ℝ) n :=
        LSeries.term_nonneg (by simp) 2
      have heq := congrArg Complex.re (Complex.norm_of_nonneg' hn)
      simpa using heq
    _ = Real.pi ^ 2 / 6 := by
      rw [LSeries_one_eq_riemannZeta (by norm_num), riemannZeta_two]
      norm_cast
    _ < 5 / 3 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]

/-- Lower bound on the line `Re(s) = 2`, obtained from the absolutely
convergent Möbius inverse of the zeta Dirichlet series. -/
theorem euler_product_lower_bound_2 (t : ℝ) :
    (0.6 : ℝ) ≤ ‖riemannZeta (2 + I * (t + 1 / 2))‖ := by
  let s : ℂ := 2 + I * (t + 1 / 2)
  have hsRe : s.re = 2 := by simp [s]
  have hs : 1 < s.re := by rw [hsRe]; norm_num
  have hprod :
      riemannZeta s * LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s = 1 := by
    rw [← LSeries_one_eq_riemannZeta hs]
    exact LSeries_one_mul_Lseries_moebius hs
  have hnormprod := congrArg norm hprod
  rw [norm_mul, norm_one] at hnormprod
  have hM : ‖LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s‖ ≤ 5 / 3 := by
    have h := moebius_LSeries_norm_lt_five_thirds (t + 1 / 2)
    simpa [s, mul_comm] using h.le
  have hone : (1 : ℝ) ≤ ‖riemannZeta s‖ * (5 / 3) := by
    calc
      (1 : ℝ) = ‖riemannZeta s‖ *
          ‖LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s‖ := hnormprod.symm
      _ ≤ ‖riemannZeta s‖ * (5 / 3) := by gcongr
  change (0.6 : ℝ) ≤ ‖riemannZeta s‖
  nlinarith [norm_nonneg (riemannZeta s)]



/-! ## Actual zeta zero counts, with analytic multiplicity

The Jensen disks of radii 13/8 and 7/4 centered at 2+it cover the
whole right half of the critical strip in a unit-height bin. This
variant uses absolute height and so covers positive and negative bins.
-/

noncomputable section

open Finset Metric MeromorphicOn
open scoped BigOperators ArithmeticFunction.Moebius ComplexOrder

def binCenter (t : ℝ) : ℂ := 2 + Complex.I * (t : ℂ)

theorem binCenter_re (t : ℝ) : (binCenter t).re = 2 := by
  simp [binCenter]

theorem binCenter_im (t : ℝ) : (binCenter t).im = t := by
  simp [binCenter]

theorem binCenter_lower (t : ℝ) :
    (3/5 : ℝ) ≤ ‖riemannZeta (binCenter t)‖ := by
  have h := euler_product_lower_bound_2 (t - 1/2)
  have he : (2 : ℂ) + Complex.I * (((t - 1/2 : ℝ) : ℂ) + 1/2) = binCenter t := by
    unfold binCenter
    push_cast <;> ring
  rw [he] at h
  have hq : (3/5 : ℝ) = 0.6 := by norm_num
  rw [hq]
  exact h

theorem bin_disk_avoids_pole (t : ℝ) (ht : 4 ≤ |t|)
    {z : ℂ} (hz : z ∈ closedBall (binCenter t) (7/4 : ℝ)) :
    1 ≤ |z.im| := by
  have hd : ‖z - binCenter t‖ ≤ 7/4 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hi : |z.im - t| ≤ 7/4 := by
    simpa [Complex.sub_im, binCenter_im] using (Complex.abs_im_le_norm (z - binCenter t)).trans hd
  have htri : |t| ≤ |z.im| + |z.im - t| := by
    calc
      |t| = |z.im + (t - z.im)| := by rw [show z.im + (t - z.im) = t by ring]
      _ ≤ |z.im| + |t - z.im| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm t z.im]
  linarith

theorem analyticOn_bin_disk (t : ℝ) (ht : 4 ≤ |t|) :
    AnalyticOnNhd ℂ riemannZeta (closedBall (binCenter t) (7/4 : ℝ)) := by
  apply analyticOn_riemannZeta.mono
  intro z hz
  have h := bin_disk_avoids_pole t ht hz
  intro h1
  have he : z = 1 := Set.mem_singleton_iff.mp h1
  rw [he] at h
  norm_num at h

theorem bin_sphere_growth (t : ℝ) (ht : 4 ≤ |t|)
    {z : ℂ} (hz : z ∈ sphere (binCenter t) (7/4 : ℝ)) :
    ‖riemannZeta z‖ ≤ 5 * (|t| + 4) := by
  have hd : ‖z - binCenter t‖ = 7/4 := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hz
  have hre : |z.re - 2| ≤ 7/4 := by
    simpa [Complex.sub_re, binCenter_re] using
      (Complex.abs_re_le_norm (z - binCenter t)).trans hd.le
  have hzre : (1/4 : ℝ) ≤ z.re := by
    linarith [(abs_le.mp hre).1]
  have hzi := bin_disk_avoids_pole t ht (sphere_subset_closedBall hz)
  have hc : ‖binCenter t‖ ≤ 2 + |t| := by
    unfold binCenter
    calc
      _ ≤ ‖(2 : ℂ)‖ + ‖Complex.I * (t : ℂ)‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hn : ‖z‖ ≤ |t| + 4 := by
    calc
      ‖z‖ = ‖(z - binCenter t) + binCenter t‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - binCenter t‖ + ‖binCenter t‖ := norm_add_le _ _
      _ ≤ |t| + 4 := by linarith
  exact (norm_riemannZeta_le_five_mul_norm hzre hzi).trans (by linarith)

theorem right_bin_mem_disk (t : ℝ) {z : ℂ}
    (hr₁ : 1/2 ≤ z.re) (hr₂ : z.re ≤ 1)
    (hi : |z.im - t| ≤ 1/2) :
    z ∈ closedBall (binCenter t) (13/8 : ℝ) := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hre : |(z - binCenter t).re| ≤ 3/2 := by
    rw [Complex.sub_re, binCenter_re, abs_le]
    constructor <;> linarith
  have him : |(z - binCenter t).im| ≤ 1/2 := by
    simpa [Complex.sub_im, binCenter_im] using hi
  have hsre : (z - binCenter t).re ^ 2 ≤ (3/2 : ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hre 2
  have hsim : (z - binCenter t).im ^ 2 ≤ (1/2 : ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) him 2
  have hsq : ‖z - binCenter t‖ ^ 2 ≤ (13/8 : ℝ)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  nlinarith [norm_nonneg (z - binCenter t)]

/-- Explicit, unconditional local multiplicity bound for actual Riemann
zeta zeros on the right half of the critical strip. The input finset
may contain every distinct zero in the bin; the weight counts its
analytic order, not just distinct ordinates. -/
theorem right_bin_multiplicity_le (t : ℝ) (ht : 4 ≤ |t|)
    (S : Finset ℂ)
    (hS : ∀ z ∈ S, riemannZeta z = 0 ∧
      1/2 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im - t| ≤ 1/2) :
    ((∑ z ∈ S, analyticOrderNatAt riemannZeta z : ℕ) : ℝ) ≤
      Real.log (5 * (|t| + 4) / (3/5)) / Real.log ((7/4 : ℝ) / (13/8)) := by
  let c := binCenter t
  let V := closedBall c (13/8 : ℝ)
  have hA := analyticOn_bin_disk t ht
  have hV : AnalyticOnNhd ℂ riemannZeta V :=
    hA.mono (Metric.closedBall_subset_closedBall (by norm_num))
  have hcV : c ∈ V := by
    change c ∈ Metric.closedBall c (13/8 : ℝ)
    rw [Metric.mem_closedBall, dist_self]
    norm_num
  have hcLower : (3/5 : ℝ) ≤ ‖riemannZeta c‖ := binCenter_lower t
  have hcNe : riemannZeta c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hcLower
    norm_num at hcLower
  have hcOrder : analyticOrderAt riemannZeta c ≠ ⊤ := by
    rw [analyticOrderAt_eq_zero.mpr (Or.inr hcNe)]
    exact ENat.natCast_ne_top 0
  have hSV : ∀ z ∈ S, z ∈ V := by
    intro z hz
    obtain ⟨_, hr₁, hr₂, hi⟩ := hS z hz
    exact right_bin_mem_disk t hr₁ hr₂ hi
  have hBridge := finset_analyticVanishingOrder_le_finsum_divisor hV
    (isCompact_closedBall c (13/8 : ℝ)) (convex_closedBall c (13/8 : ℝ)).isPreconnected
    hcV hcOrder S hSV
  have hM : 1 ≤ 5 * (|t| + 4) := by linarith
  have hA' : AnalyticOnNhd ℂ riemannZeta (closedBall c |(7/4 : ℝ)|) := by
    simpa [c, abs_of_pos (by norm_num : (0 : ℝ) < 7/4)] using hA
  have hJ := hA'.sum_divisor_le (r := (13/8 : ℝ)) (R := (7/4 : ℝ))
    (M := 5 * (|t| + 4)) (by norm_num) (by norm_num) hM hcNe (by
      intro z hz
      exact bin_sphere_growth t ht (by
        simpa [c, abs_of_pos (by norm_num : (0 : ℝ) < 7/4)] using hz))
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 13/8)] at hJ
  have hD : 0 < Real.log ((7/4 : ℝ) / (13/8)) := Real.log_pos (by norm_num)
  have hratio : 5 * (|t| + 4) / ‖riemannZeta c‖ ≤ 5 * (|t| + 4) / (3/5) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hcLower
  change ((∑ z ∈ S, analyticVanishingOrder riemannZeta z : ℕ) : ℝ) ≤ _
  refine hBridge.trans ((show ((∑ᶠ u, divisor riemannZeta V u : ℤ) : ℝ) ≤
    Real.log (5 * (|t| + 4) / ‖riemannZeta c‖) / Real.log ((7/4 : ℝ) / (13/8))
      from hJ).trans ?_)
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (div_pos (by positivity) (norm_pos_iff.mpr hcNe)) hratio) hD.le

#print axioms RiemannZeta.GuthMaynard.riemannZeta_eq_abel
#print axioms RiemannZeta.GuthMaynard.norm_riemannZeta_le_five_mul_norm
#print axioms RiemannZeta.GuthMaynard.right_bin_multiplicity_le


/-! ### Uniform bin bound, including small ordinates -/

theorem zeta_order_pos {z : ℂ} (hz : riemannZeta z = 0) :
    0 < analyticOrderNatAt riemannZeta z := by
  have hz1 : z ≠ 1 := by
    intro he
    subst z
    exact riemannZeta_one_ne_zero hz
  have hzmem : z ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by
    simpa using hz1
  have hpre : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have h2ne : riemannZeta (2 : ℂ) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by norm_num)
  have h2mem : (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by norm_num
  have h2order : analyticOrderAt riemannZeta (2 : ℂ) ≠ ⊤ := by
    rw [analyticOrderAt_eq_zero.mpr (Or.inr h2ne)]
    exact ENat.natCast_ne_top 0
  have htop := analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected
    hpre h2mem hzmem h2order
  have hne := (analyticOn_riemannZeta z hzmem).analyticOrderAt_ne_zero.mpr hz
  by_contra hn
  have hz0 : analyticOrderNatAt riemannZeta z = 0 := by omega
  have hcast := Nat.cast_analyticOrderNatAt htop
  rw [hz0] at hcast
  exact hne (by simpa using hcast.symm)

/-- A single finite set of zeros containing every bounded-height bin
in the right half strip whose center has absolute value below 4. -/
noncomputable def smallZetaZeros : Finset ℂ :=
  ((isCompact_closedBall (0 : ℂ) (6 : ℝ)).inter_riemannZetaZeros_finite).toFinset

noncomputable def smallZeroMass : ℝ :=
  ((∑ z ∈ smallZetaZeros, analyticOrderNatAt riemannZeta z : ℕ) : ℝ)

theorem smallZeroMass_nonneg : 0 ≤ smallZeroMass := by
  unfold smallZeroMass
  positivity

noncomputable def rightBinBound (T : ℝ) : ℝ :=
  smallZeroMass +
    Real.log (5 * (T + 5) / (3/5)) / Real.log ((7/4 : ℝ) / (13/8))

theorem rightBinBound_nonneg {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ rightBinBound T := by
  unfold rightBinBound
  apply add_nonneg smallZeroMass_nonneg
  apply div_nonneg
  · apply Real.log_nonneg
    linarith
  · exact (Real.log_pos (by norm_num : (1 : ℝ) < (7/4)/(13/8))).le

/-- Bound the multiplicity in any closed unit-height bin, for a finite
subset of actual zeros of height at most T. The center is arbitrary. -/
theorem right_bin_multiplicity_uniform (T t : ℝ) (hT : 0 ≤ T)
    (S : Finset ℂ)
    (hS : ∀ z ∈ S, riemannZeta z = 0 ∧
      1/2 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im| ≤ T ∧ |z.im - t| ≤ 1/2) :
    ((∑ z ∈ S, analyticOrderNatAt riemannZeta z : ℕ) : ℝ) ≤ rightBinBound T := by
  classical
  rcases S.eq_empty_or_nonempty with hEmpty | hNonempty
  · rw [hEmpty, Finset.sum_empty, Nat.cast_zero]
    exact rightBinBound_nonneg hT
  · obtain ⟨w, hw⟩ := hNonempty
    obtain ⟨_, _, _, hwT, hwt⟩ := hS w hw
    have htT : |t| ≤ T + 1/2 := by
      calc
        |t| = |w.im + (t - w.im)| := by
          rw [show w.im + (t - w.im) = t by ring]
        _ ≤ |w.im| + |t - w.im| := abs_add_le _ _
        _ = |w.im| + |w.im - t| := by rw [abs_sub_comm t w.im]
        _ ≤ T + 1/2 := add_le_add hwT hwt
    have hD : 0 < Real.log ((7/4 : ℝ) / (13/8)) := Real.log_pos (by norm_num)
    have hlog0 : 0 ≤ Real.log (5 * (T + 5) / (3/5)) :=
      Real.log_nonneg (by linarith)
    by_cases ht : 4 ≤ |t|
    · have hloc := right_bin_multiplicity_le t ht S (by
        intro z hz
        obtain ⟨hz0, hr1, hr2, _, hzIm⟩ := hS z hz
        exact ⟨hz0, hr1, hr2, hzIm⟩)
      have hl : Real.log (5 * (|t| + 4) / (3/5)) ≤
          Real.log (5 * (T + 5) / (3/5)) :=
        Real.log_le_log (by positivity) (by linarith)
      unfold rightBinBound
      calc
        _ ≤ Real.log (5 * (|t| + 4) / (3/5)) /
            Real.log ((7/4 : ℝ) / (13/8)) := hloc
        _ ≤ Real.log (5 * (T + 5) / (3/5)) /
            Real.log ((7/4 : ℝ) / (13/8)) :=
          div_le_div_of_nonneg_right hl hD.le
        _ ≤ _ := le_add_of_nonneg_left smallZeroMass_nonneg
    · have hsub : S ⊆ smallZetaZeros := by
        intro z hz
        obtain ⟨hz0, hr1, hr2, _, hzIm⟩ := hS z hz
        have hzi : |z.im| ≤ |t| + |z.im - t| := by
          calc
            |z.im| = |t + (z.im - t)| := by
              rw [show t + (z.im - t) = z.im by ring]
            _ ≤ |t| + |z.im - t| := abs_add_le _ _
        have hnorm : ‖z‖ ≤ 6 := by
          have hre : |z.re| ≤ 1 := by
            rw [abs_of_nonneg (by linarith : 0 ≤ z.re)]
            exact hr2
          have h := Complex.norm_le_abs_re_add_abs_im z
          linarith
        unfold smallZetaZeros
        rw [Set.Finite.mem_toFinset, Set.mem_inter_iff]
        exact ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm,
          mem_riemannZetaZeros.mpr hz0⟩
      have hs : (∑ z ∈ S, analyticOrderNatAt riemannZeta z) ≤
          ∑ z ∈ smallZetaZeros, analyticOrderNatAt riemannZeta z :=
        Finset.sum_le_sum_of_subset hsub
      have hs' : ((∑ z ∈ S, analyticOrderNatAt riemannZeta z : ℕ) : ℝ) ≤
          smallZeroMass := by
        unfold smallZeroMass
        exact_mod_cast hs
      exact hs'.trans (le_add_of_nonneg_right (div_nonneg hlog0 hD.le))

theorem right_bin_card_uniform (T t : ℝ) (hT : 0 ≤ T)
    (S : Finset ℂ)
    (hS : ∀ z ∈ S, riemannZeta z = 0 ∧
      1/2 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im| ≤ T ∧ |z.im - t| ≤ 1/2) :
    (S.card : ℝ) ≤ rightBinBound T := by
  have hcard : S.card ≤ ∑ z ∈ S, analyticOrderNatAt riemannZeta z := by
    calc
      S.card = ∑ _z ∈ S, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun z hz => zeta_order_pos (hS z hz).1)
  exact (show (S.card : ℝ) ≤ ((∑ z ∈ S, analyticOrderNatAt riemannZeta z : ℕ) : ℝ)
    from by exact_mod_cast hcard).trans (right_bin_multiplicity_uniform T t hT S hS)

#print axioms RiemannZeta.GuthMaynard.zeta_order_pos
#print axioms RiemannZeta.GuthMaynard.right_bin_multiplicity_uniform
#print axioms RiemannZeta.GuthMaynard.right_bin_card_uniform

end

end RiemannZeta.GuthMaynard
