import LeftToSolve.MO429783

/-!
# Transfer of an almost-all short-interval PNT to MO429783

The required short-interval exponent is 1/6, above the threshold 2/15
of Gafni--Tao's Theorem 1.1. The real exceptional set is converted to a
discrete preceding-prime estimate using disjoint unit cells. Prime powers
are removed using Mathlib's Chebyshev psi-minus-theta bound.
-/

noncomputable section
open Finset Filter Topology MeasureTheory Set
open scoped BigOperators ArithmeticFunction

namespace MO429783.AlmostAll

/-- The specific positive Mangoldt sum and real density conclusion used
from the almost-all short-interval PNT. -/
def Input : Prop :=
  ∃ E : Set ℝ, MeasurableSet E ∧
    Tendsto (fun X : ℝ => volume.real (E ∩ Set.Ico 1 X) / X) atTop (𝓝 0) ∧
    ∀ᶠ y : ℝ in atTop, y ∉ E →
      0 < ∑ m ∈ Finset.Ioc ⌊y⌋₊ ⌊y + y ^ (1/6 : ℝ)⌋₊, Λ m

theorem prime_le_lastPrime {p x : ℕ} (hp : p.Prime) (hpx : p ≤ x) :
    p ≤ lastPrime x := by
  have hc : Nat.count Nat.Prime p < Nat.count Nat.Prime (x+1) :=
    Nat.count_strict_mono hp (by omega)
  change Nat.count Nat.Prime p < x.primeCounting at hc
  have hx : x.primeCounting ≠ 0 := by omega
  unfold lastPrime
  rw [if_neg hx, ← Nat.nth_count hp]
  exact Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)

def tailSet (n : ℕ) : Finset ℕ :=
  ((Finset.Ioc 0 n).filter fun p => ¬ p.Prime ∧ Λ p ≠ 0)

theorem mangoldt_ge_log_two {p : ℕ} (hp : Λ p ≠ 0) :
    Real.log 2 ≤ Λ p := by
  have hp1 : p ≠ 1 := by
    intro he
    subst p
    exact hp (by simp)
  have hm := Nat.minFac_prime hp1
  rw [ArithmeticFunction.vonMangoldt_apply,
    if_pos (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hp)]
  exact Real.log_le_log (by norm_num) (by exact_mod_cast hm.two_le)

theorem tail_card_bound (n : ℕ) (hn : 1 ≤ n) :
    ((tailSet n).card : ℝ) * Real.log 2 ≤
      2 * Real.sqrt (n : ℝ) * Real.log n := by
  have hsum : ((tailSet n).card : ℝ) * Real.log 2 ≤
      ∑ p ∈ tailSet n, Λ p := by
    calc
      _ = ∑ _p ∈ tailSet n, Real.log 2 := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum
        (fun p hp => mangoldt_ge_log_two (Finset.mem_filter.mp hp).2.2)
  have hsub : tailSet n ⊆ ((Finset.Ioc 0 n).filter fun p => ¬ p.Prime) := by
    intro p hp
    obtain ⟨hpI, hpnp, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpI, hpnp⟩
  have hle : (∑ p ∈ tailSet n, Λ p) ≤
      ∑ p ∈ (Finset.Ioc 0 n).filter (fun p => ¬ p.Prime), Λ p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have he : Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) =
      ∑ p ∈ (Finset.Ioc 0 n).filter (fun p => ¬ p.Prime), Λ p := by
    simpa only [Nat.floor_natCast] using Chebyshev.psi_sub_theta_eq_sum_not_prime (n : ℝ)
  rw [← he] at hle
  exact hsum.trans (hle.trans (Chebyshev.psi_sub_theta_le (show (1 : ℝ) ≤ n by exact_mod_cast hn)))

/-- Upper bound on the integer fourth-root window. -/
theorem window_le_two_rpow (n : ℕ) (hn : 1 ≤ n) :
    (window n : ℝ) ≤ 2 * (n : ℝ) ^ (1/4 : ℝ) := by
  have h1 : n.sqrt.sqrt ^ 2 ≤ n.sqrt := by
    simpa only [pow_two] using Nat.sqrt_le n.sqrt
  have h2 : n.sqrt ^ 2 ≤ n := by
    simpa only [pow_two] using Nat.sqrt_le n
  have h3 : n.sqrt.sqrt ^ 4 ≤ n := by
    calc
      n.sqrt.sqrt ^ 4 = (n.sqrt.sqrt ^ 2)^2 := by ring
      _ ≤ n.sqrt ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ n := h2
  have hR : ((n.sqrt.sqrt : ℕ) : ℝ)^4 ≤ (n : ℝ) := by exact_mod_cast h3
  have hroot : (n.sqrt.sqrt : ℝ) ≤ (n : ℝ) ^ (1/4 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hR (by norm_num : (0 : ℝ) ≤ 1/4)
    have he : (((n.sqrt.sqrt : ℕ) : ℝ)^4) ^ (1/4 : ℝ) = (n.sqrt.sqrt : ℝ) := by
      rw [← Real.rpow_natCast_mul (by positivity : (0 : ℝ) ≤ n.sqrt.sqrt) 4]
      norm_num
    rw [he] at h
    exact h
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hone : 1 ≤ (n : ℝ) ^ (1/4 : ℝ) := Real.one_le_rpow hnR (by norm_num)
  simp only [window, Nat.cast_add, Nat.cast_one]
  linarith only [hroot, hone]

/-- At large n the forward interval of length n^(1/6), with one unit of
slack, fits inside the fourth-root window. -/
theorem eventually_forward_fits :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1/6 : ℝ) + 1 ≤ (window n : ℝ) := by
  have ht := (tendsto_rpow_atTop (show (0 : ℝ) < 1/12 by norm_num)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  change Tendsto (fun n : ℕ => (n : ℝ) ^ (1/12 : ℝ)) atTop atTop at ht
  have htwo : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (n : ℝ) ^ (1/12 : ℝ) :=
    ht.eventually_ge_atTop 2
  filter_upwards [htwo, eventually_ge_atTop (1 : ℕ)] with n hn12 hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnPos : 0 < (n : ℝ) := by linarith
  have h16 : 1 ≤ (n : ℝ) ^ (1/6 : ℝ) := Real.one_le_rpow hnR (by norm_num)
  calc
    _ ≤ (n : ℝ) ^ (1/6 : ℝ) * 2 := by linarith
    _ ≤ (n : ℝ) ^ (1/6 : ℝ) * (n : ℝ) ^ (1/12 : ℝ) :=
      mul_le_mul_of_nonneg_left hn12 (by positivity)
    _ = (n : ℝ) ^ (1/4 : ℝ) := by rw [← Real.rpow_add hnPos]; norm_num
    _ ≤ _ := rpow_quarter_le_window n

/-- The tail's total length when each proper prime power is enlarged by
one fourth-root window is o(n). This uses only the classical Chebyshev
bound (also available in the upstream Lean 4.30 mathlib revision). -/
theorem tail_ratio_tendsto :
    Tendsto (fun n : ℕ => (window n : ℝ) * (tailSet n).card / n) atTop (𝓝 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/8 by norm_num)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  change Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1/8) : ℝ)) atTop (𝓝 0) at ht
  have hu : Tendsto (fun n : ℕ => (32 / Real.log 2) * (n : ℝ) ^ (-(1/8) : ℝ))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := 32 / Real.log 2)).mul ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnPos : 0 < (n : ℝ) := by linarith
    have hlog : Real.log n ≤ (n : ℝ) ^ (1/8 : ℝ) / (1/8) :=
      Real.log_le_rpow_div (Nat.cast_nonneg n) (by norm_num)
    have hc := tail_card_bound n hn
    have hs : 2 * Real.sqrt (n : ℝ) * Real.log n ≤
        16 * (n : ℝ) ^ (5/8 : ℝ) := by
      calc
        _ ≤ 2 * Real.sqrt (n : ℝ) * ((n : ℝ) ^ (1/8 : ℝ) / (1/8)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = 16 * ((n : ℝ) ^ (1/2 : ℝ) * (n : ℝ) ^ (1/8 : ℝ)) := by
          rw [Real.sqrt_eq_rpow]
          ring
        _ = _ := by rw [← Real.rpow_add hnPos]; norm_num
    have hcard : ((tailSet n).card : ℝ) ≤
        (16 / Real.log 2) * (n : ℝ) ^ (5/8 : ℝ) := by
      have hc' := (le_div_iff₀ hlog2).mpr hc
      calc
        _ ≤ (2 * Real.sqrt (n : ℝ) * Real.log n) / Real.log 2 := hc'
        _ ≤ (16 * (n : ℝ) ^ (5/8 : ℝ)) / Real.log 2 :=
          div_le_div_of_nonneg_right hs hlog2.le
        _ = _ := by ring
    calc
      _ ≤ (2 * (n : ℝ) ^ (1/4 : ℝ) *
        ((16 / Real.log 2) * (n : ℝ) ^ (5/8 : ℝ))) / n :=
        div_le_div_of_nonneg_right
          (mul_le_mul (window_le_two_rpow n hn) hcard (by positivity) (by positivity)) hnPos.le
      _ = (32 / Real.log 2) * ((n : ℝ) ^ (1/4 : ℝ) * (n : ℝ) ^ (5/8 : ℝ)) / n := by ring
      _ = (32 / Real.log 2) * (n : ℝ) ^ (7/8 : ℝ) / n := by
        rw [← Real.rpow_add hnPos]; norm_num
      _ = _ := by
        have he : (n : ℝ) ^ (7/8 : ℝ) / (n : ℝ) = (n : ℝ) ^ (-(1/8) : ℝ) := by
          calc
            _ = (n : ℝ) ^ (7/8 : ℝ) / (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_sub hnPos]; norm_num
        rw [mul_div_assoc, he]

def cellUnion (A : Finset ℕ) (h : ℕ) : Set ℝ :=
  ⋃ x ∈ A, Set.Ico ((x : ℝ) - h) ((x : ℝ) - h + 1)

theorem cellUnion_measure (A : Finset ℕ) (h : ℕ) :
    volume.real (cellUnion A h) = (A.card : ℝ) := by
  unfold cellUnion
  have hd : Set.PairwiseDisjoint (↑A : Set ℕ)
      (fun x : ℕ => Set.Ico ((x : ℝ)-h) ((x : ℝ)-h+1)) := by
    intro a ha b hb hab
    apply Set.disjoint_left.mpr
    intro y hya hyb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have h : (a : ℝ) + 1 ≤ (b : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [hya.2, hyb.1]
    · have h : (b : ℝ) + 1 ≤ (a : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [hyb.2, hya.1]
  rw [measureReal_biUnion_finset hd
    (fun _ _ => measurableSet_Ico) (fun _ _ => by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)]
  simp [Real.volume_real_Ico]

def tailRegion (n h : ℕ) : Set ℝ :=
  ⋃ p ∈ tailSet n, Set.Ico ((p : ℝ)-h) (p : ℝ)

theorem tailRegion_measure (n h : ℕ) :
    volume.real (tailRegion n h) ≤ (h : ℝ) * (tailSet n).card := by
  unfold tailRegion
  calc
    _ ≤ ∑ p ∈ tailSet n, volume.real (Set.Ico ((p : ℝ)-h) (p : ℝ)) :=
      measureReal_biUnion_finset_le _ _
    _ = (h : ℝ) * (tailSet n).card := by
      simp [Real.volume_real_Ico, mul_comm, nsmul_eq_mul]

/-- If the last prime is too far to the left, a unit cell shifted back
by h is covered by the initial interval, the density-zero exceptional
set, or a proper-prime-power interval. -/
theorem bad_cells_bound (E : Set ℝ) (R : ℝ) (hR : 1 ≤ R)
    (hP : ∀ y : ℝ, R ≤ y → y ∉ E →
      0 < ∑ m ∈ Finset.Ioc ⌊y⌋₊ ⌊y + y ^ (1/6 : ℝ)⌋₊, Λ m)
    (n : ℕ) (hn : 1 ≤ n)
    (hfit : (n : ℝ) ^ (1/6 : ℝ) + 1 ≤ (window n : ℝ)) :
    (badCount n (window n) : ℝ) ≤
      ((window n : ℝ) + R) + volume.real (E ∩ Set.Ico 1 n) +
      (window n : ℝ) * (tailSet n).card := by
  classical
  let h := window n
  let A := (Finset.Icc 1 n).filter fun x => ¬ Good h x
  let B := Set.Ico (-(h : ℝ)) R
  let D := E ∩ Set.Ico (1 : ℝ) (n : ℝ)
  let P := tailRegion n h
  have hh : 1 ≤ h := by dsimp [h, window]; omega
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hcover : cellUnion A h ⊆ (B ∪ D) ∪ P := by
    intro y hy
    change y ∈ ⋃ x ∈ A, Set.Ico ((x : ℝ)-h) ((x : ℝ)-h+1) at hy
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨hxI, hxBad⟩ := Finset.mem_filter.mp (show x ∈ A from hx)
    have hxn := (Finset.mem_Icc.mp hxI).2
    have hxnR : (x : ℝ) ≤ n := by exact_mod_cast hxn
    have hylo : (x : ℝ) - h ≤ y := hyx.1
    have hyhi : y < (x : ℝ) - h + 1 := hyx.2
    have hyn : y < (n : ℝ) := by linarith
    have hyneg : -(h : ℝ) ≤ y := by linarith [Nat.cast_nonneg (α := ℝ) x]
    by_cases hyR : y < R
    · exact Or.inl (Or.inl ⟨hyneg, hyR⟩)
    have hyR' : R ≤ y := le_of_not_gt hyR
    have hy1 : 1 ≤ y := hR.trans hyR'
    by_cases hyE : y ∈ E
    · exact Or.inl (Or.inr ⟨hyE, hy1, hyn⟩)
    have hpos := hP y hyR' hyE
    have hpow : y ^ (1/6 : ℝ) ≤ (n : ℝ) ^ (1/6 : ℝ) :=
      Real.rpow_le_rpow (by linarith) hyn.le (by norm_num)
    have hfit' : y + y ^ (1/6 : ℝ) ≤ (x : ℝ) := by
      change (n : ℝ) ^ (1/6 : ℝ) + 1 ≤ (h : ℝ) at hfit
      linarith
    have hpExists : ∃ p ∈ Finset.Ioc ⌊y⌋₊ ⌊y + y ^ (1/6 : ℝ)⌋₊, Λ p ≠ 0 := by
      by_contra! hnone
      have hz : (∑ p ∈ Finset.Ioc ⌊y⌋₊ ⌊y + y ^ (1/6 : ℝ)⌋₊, Λ p) = 0 :=
        Finset.sum_eq_zero hnone
      linarith
    obtain ⟨p, hpI, hpM⟩ := hpExists
    obtain ⟨hplo, hphi⟩ := Finset.mem_Ioc.mp hpI
    have hyp : y < (p : ℝ) := (Nat.floor_lt (by linarith : 0 ≤ y)).mp hplo
    have hy0 : 0 ≤ y := by linarith
    have hpy : (p : ℝ) ≤ y + y ^ (1/6 : ℝ) :=
      (Nat.le_floor_iff (add_nonneg hy0 (Real.rpow_nonneg hy0 _))).mp hphi
    have hpx : p ≤ x := by exact_mod_cast hpy.trans hfit'
    have hpn : p ≤ n := hpx.trans hxn
    have hp0 : 0 < p := by omega
    have hpnp : ¬ p.Prime := by
      intro hpPrime
      have hl := prime_le_lastPrime hpPrime hpx
      change ¬ x - lastPrime x < h at hxBad
      have hxgap : lastPrime x + h ≤ x := by omega
      have hlR : (p : ℝ) ≤ (lastPrime x : ℝ) := by exact_mod_cast hl
      have hgR : (lastPrime x : ℝ) + h ≤ (x : ℝ) := by exact_mod_cast hxgap
      linarith
    have htail : p ∈ tailSet n :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp0,hpn⟩, hpnp, hpM⟩
    have hpowh : y ^ (1/6 : ℝ) ≤ (h : ℝ) := by
      change (n : ℝ) ^ (1/6 : ℝ) + 1 ≤ (h : ℝ) at hfit
      linarith
    apply Or.inr
    change y ∈ ⋃ p ∈ tailSet n, Set.Ico ((p : ℝ)-h) (p : ℝ)
    exact Set.mem_iUnion₂.mpr ⟨p, htail, by constructor <;> linarith⟩
  have hfinite : volume ((B ∪ D) ∪ P) ≠ ⊤ := by
    let Q := Set.Ico (-(h : ℝ)) (max R (n : ℝ))
    have hsub : (B ∪ D) ∪ P ⊆ Q := by
      intro y hy
      rcases hy with (hyB | hyD) | hyP
      · exact ⟨hyB.1, hyB.2.trans_le (le_max_left _ _)⟩
      · exact ⟨by linarith [hyD.2.1, Nat.cast_nonneg (α := ℝ) h],
          hyD.2.2.trans_le (le_max_right _ _)⟩
      · change y ∈ ⋃ p ∈ tailSet n, Set.Ico ((p : ℝ)-h) (p : ℝ) at hyP
        obtain ⟨p, hp, hyp⟩ := Set.mem_iUnion₂.mp hyP
        have hpI := (Finset.mem_filter.mp hp).1
        have hpn : (p : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ioc.mp hpI).2
        exact ⟨by linarith [hyp.1, Nat.cast_nonneg (α := ℝ) p],
          hyp.2.trans_le (hpn.trans (le_max_right _ _))⟩
    have hQ : volume Q ≠ ⊤ := by
      dsimp [Q]
      rw [Real.volume_Ico]
      exact ENNReal.ofReal_ne_top
    exact measure_ne_top_of_subset hsub hQ
  have hB : volume.real B = (h : ℝ) + R := by
    change volume.real (Set.Ico (-(h : ℝ)) R) = _
    rw [Real.volume_real_Ico_of_le (by linarith : -(h : ℝ) ≤ R)]
    ring
  have hPmeasure : volume.real P ≤ (h : ℝ) * (tailSet n).card := by
    exact tailRegion_measure n h
  have hA : A.card = badCount n h := rfl
  calc
    (badCount n (window n) : ℝ) = volume.real (cellUnion A h) := by
      rw [cellUnion_measure, hA]
    _ ≤ volume.real ((B ∪ D) ∪ P) := measureReal_mono hcover hfinite
    _ ≤ volume.real (B ∪ D) + volume.real P := measureReal_union_le _ _
    _ ≤ (volume.real B + volume.real D) + volume.real P :=
      by
        have hm : volume.real (B ∪ D) ≤ volume.real B + volume.real D :=
          measureReal_union_le B D
        linarith only [hm]
    _ ≤ _ := by
      rw [hB]
      change (h : ℝ) + R + volume.real D + volume.real P ≤
        (h : ℝ) + R + volume.real D + (h : ℝ) * (tailSet n).card
      linarith only [hPmeasure]

/-- The real density-zero conclusion from the short-interval theorem
implies the exact discrete input used in MO429783. -/
theorem shortGapDensity_of_almostAll (hinput : Input) : ShortGapDensity := by
  obtain ⟨E, _hEm, hE, hPos⟩ := hinput
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hPos
  let R := max R₀ 1
  have hR : 1 ≤ R := le_max_right _ _
  have hPos' : ∀ y : ℝ, R ≤ y → y ∉ E →
      0 < ∑ m ∈ Finset.Ioc ⌊y⌋₊ ⌊y + y ^ (1/6 : ℝ)⌋₊, Λ m :=
    fun y hy => hR₀ y ((le_max_left _ _).trans hy)
  have hED : Tendsto (fun n : ℕ => volume.real (E ∩ Set.Ico 1 (n : ℝ)) / n) atTop (𝓝 0) :=
    hE.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hw : Tendsto (fun n : ℕ => (window n : ℝ) / n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds window_ratio_tendsto ?_ ?_
    · exact Eventually.of_forall (fun n => by positivity)
    · apply Eventually.of_forall
      intro n
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      have h : (1 : ℝ) ≤ ((n.sqrt + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ n.sqrt + 1 by omega)
      calc
        (window n : ℝ) = 1 * (window n : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
  have hRlim := tendsto_const_div_atTop_nhds_zero_nat R
  have hU := ((hw.add hRlim).add hED).add tail_ratio_tendsto
  simp only [add_zero] at hU
  unfold ShortGapDensity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_forward_fits] with n hn hfit
    have h := bad_cells_bound E R hR hPos' n hn hfit
    simpa only [add_div] using div_le_div_of_nonneg_right h (Nat.cast_nonneg n)

theorem main_of_almostAll (hinput : Input) :
    Tendsto (fun n : ℕ => (tau n : ℝ) / n) atTop (𝓝 0) :=
  main_of_shortGapDensity (shortGapDensity_of_almostAll hinput)

#print axioms MO429783.AlmostAll.tail_card_bound
#print axioms MO429783.AlmostAll.tail_ratio_tendsto
#print axioms MO429783.AlmostAll.bad_cells_bound
#print axioms MO429783.AlmostAll.main_of_almostAll

end MO429783.AlmostAll
