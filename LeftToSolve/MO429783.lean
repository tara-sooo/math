import Mathlib

/-!
# MathOverflow 429783: density of prime-count coincidences

Source: https://mathoverflow.net/questions/429783
Registered target: https://lefttosolve.com/p/mo-429783

The definitions S and tau agree with the registered statement.
The square-root identity below follows the finite argument in upstream PR
https://github.com/lefttosolve2/open-math-agents/pull/179887
(statement @jarrettbranch, reduction @willtucker42, proof @follperson).

This file develops a different sufficient analytic condition: the proportion
of integers whose preceding prime is at distance at least n^(1/4) tends
to zero. The finite injection and the limiting implication are proved
separately. The analytic condition is an explicit hypothesis, not an axiom
or a claimed proof of the original conjecture.
-/

namespace MO429783

open Finset Filter Topology

def S (x : ℕ) : ℕ :=
  ∑ p ∈ (Finset.range (x + 1)).filter (fun p => p.Prime ∧ p ^ 2 ≤ x), p

def tau (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun x => S x = Nat.primeCounting x).card

def primeSum (r : ℕ) : ℕ := ∑ p ∈ (range (r + 1)).filter Nat.Prime, p

theorem S_eq (x : ℕ) : S x = primeSum x.sqrt := by
  have he : (range (x+1)).filter (fun p => p.Prime ∧ p^2 ≤ x) =
      (range (x.sqrt+1)).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨_, hp, hp2⟩
      have := Nat.le_sqrt'.mpr hp2
      exact ⟨by omega, hp⟩
    · rintro ⟨hps, hp⟩
      have hpx := Nat.sqrt_le_self x
      exact ⟨by omega, hp, Nat.le_sqrt'.mp (by omega)⟩
  unfold S primeSum
  rw [he]

/-- Zero before the first prime, otherwise the last prime at or below x. -/
noncomputable def lastPrime (x : ℕ) : ℕ :=
  if x.primeCounting = 0 then 0 else Nat.nth Nat.Prime (x.primeCounting - 1)

theorem lastPrime_le (x : ℕ) : lastPrime x ≤ x := by
  unfold lastPrime
  split
  · omega
  · rename_i h
    have hc : Nat.count Nat.Prime (x+1) = x.primeCounting := rfl
    have hk : x.primeCounting - 1 < Nat.count Nat.Prime (x+1) := by omega
    have hl := (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mp hk
    exact Nat.lt_succ_iff.mp hl

/-- A point is close to the preceding prime (with 0 as the initial boundary). -/
noncomputable def Good (h x : ℕ) : Prop := x - lastPrime x < h

noncomputable instance (h x : ℕ) : Decidable (Good h x) :=
  inferInstanceAs (Decidable (x - lastPrime x < h))

noncomputable def badCount (n h : ℕ) : ℕ := by
  classical
  exact ((Icc 1 n).filter fun x => ¬ Good h x).card

/-- All good coincidences inject into sqrt-level × distance from the last prime. -/
theorem good_card_le (n h : ℕ) :
    (((Icc 1 n).filter fun x => S x = x.primeCounting).filter (Good h)).card
      ≤ (n.sqrt + 1) * h := by
  classical
  let A := ((Icc 1 n).filter fun x => S x = x.primeCounting).filter (Good h)
  let B := range (n.sqrt + 1) ×ˢ range h
  let f : ℕ → ℕ × ℕ := fun x => (x.sqrt, x - lastPrime x)
  have hmap : Set.MapsTo f (↑A : Set ℕ) (↑B : Set (ℕ × ℕ)) := by
    intro x hx
    have hx' : x ∈ A := hx
    have hx₁ := (mem_filter.mp (mem_filter.mp hx').1).1
    have hxn := (mem_Icc.mp hx₁).2
    have hdist : x - lastPrime x < h := (mem_filter.mp hx').2
    change f x ∈ B
    apply mem_product.mpr
    constructor
    · apply mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.sqrt_le_sqrt hxn)
    · exact mem_range.mpr hdist
  have hinj : (↑A : Set ℕ).InjOn f := by
    intro x hx y hy hxy
    have hx' : x ∈ A := hx
    have hy' : y ∈ A := hy
    have hxS := (mem_filter.mp (mem_filter.mp hx').1).2
    have hyS := (mem_filter.mp (mem_filter.mp hy').1).2
    have hr : x.sqrt = y.sqrt := congrArg Prod.fst hxy
    have hd : x - lastPrime x = y - lastPrime y := congrArg Prod.snd hxy
    have hc : x.primeCounting = y.primeCounting := by
      rw [← hxS, ← hyS, S_eq, S_eq, hr]
    have hp : lastPrime x = lastPrime y := by
      unfold lastPrime
      rw [hc]
    have hpx := lastPrime_le x
    have hpy := lastPrime_le y
    omega
  simpa only [A, B, card_product, card_range] using
    (card_le_card_of_injOn f hmap hinj)

/-- Deterministic finite inequality, with no prime-gap estimate assumed. -/
theorem tau_le (n h : ℕ) : tau n ≤ (n.sqrt + 1) * h + badCount n h := by
  classical
  let A := (Icc 1 n).filter fun x => S x = x.primeCounting
  have hpartition := card_filter_add_card_filter_not (s := A) (Good h)
  have hb : (A.filter fun x => ¬ Good h x).card ≤ badCount n h := by
    unfold badCount
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩
  have hg : (A.filter (Good h)).card ≤ (n.sqrt + 1) * h := good_card_le n h
  change A.card ≤ _
  omega

def window (n : ℕ) : ℕ := n.sqrt.sqrt + 1

theorem sqrtSqrt_atTop : Tendsto (fun n : ℕ => n.sqrt.sqrt) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop ((b ^ 2) ^ 2)] with n hn
  exact Nat.le_sqrt'.mpr (Nat.le_sqrt'.mpr hn)

/-- The combinatorial contribution is O(1 / n^(1/4)). -/
theorem window_ratio_tendsto :
    Tendsto (fun n : ℕ => ((n.sqrt + 1 : ℕ) : ℝ) * window n / n)
      atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (4 : ℝ) / (n.sqrt.sqrt : ℕ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).comp sqrtSqrt_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    let r : ℝ := (n.sqrt : ℕ)
    let t : ℝ := (n.sqrt.sqrt : ℕ)
    have hr : 1 ≤ r := by
      dsimp [r]
      exact_mod_cast (show 1 ≤ n.sqrt from Nat.sqrt_pos.mpr (by omega))
    have ht1 : 1 ≤ t := by
      dsimp [t]
      exact_mod_cast (show 1 ≤ n.sqrt.sqrt from Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr (by omega)))
    have htr : t * t ≤ r := by
      dsimp [r, t]
      exact_mod_cast Nat.sqrt_le n.sqrt
    have hrn : r * r ≤ (n : ℝ) := by
      dsimp [r]
      exact_mod_cast Nat.sqrt_le n
    have h1 : t * (t + 1) ≤ 2 * r := by nlinarith
    have h2 : (r + 1) * (t * (t + 1)) ≤ (2 * r) * (2 * r) :=
      mul_le_mul (by linarith) h1 (by positivity) (by positivity)
    have h3 : (r + 1) * (t + 1) * t ≤ 4 * (n : ℝ) := by
      calc
        _ = (r + 1) * (t * (t + 1)) := by ring
        _ ≤ (2 * r) * (2 * r) := h2
        _ ≤ 4 * (n : ℝ) := by nlinarith
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have htR : 0 < t := by linarith
    simp only [window, Nat.cast_add, Nat.cast_one]
    change (r + 1) * (t + 1) / (n : ℝ) ≤ 4 / t
    exact (div_le_div_iff₀ hnR htR).mpr h3

/-- Remaining analytic task: almost all points have a recent prime within
the fourth-root window. No unproved declaration of this proposition is made. -/
def ShortGapDensity : Prop :=
  Tendsto (fun n : ℕ => (badCount n (window n) : ℝ) / n) atTop (𝓝 0)

/-- The exact registered conclusion follows from the explicit analytic input. -/
theorem main_of_shortGapDensity (hgap : ShortGapDensity) :
    Tendsto (fun n : ℕ => (tau n : ℝ) / n) atTop (𝓝 0) := by
  have hupper := window_ratio_tendsto.add hgap
  rw [add_zero] at hupper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Eventually.of_forall (fun n => by positivity)
  · apply Eventually.of_forall
    intro n
    have h : (tau n : ℝ) ≤ ((n.sqrt + 1 : ℕ) : ℝ) * window n + badCount n (window n) := by
      exact_mod_cast tau_le n (window n)
    simpa only [add_div] using div_le_div_of_nonneg_right h (Nat.cast_nonneg n)

#print axioms MO429783.tau_le
#print axioms MO429783.main_of_shortGapDensity

/-! ## Discrete prime-gap estimate

The following section relates the remaining short-window problem to the
classical second moment of prime gaps. The artificial first interval [0,2)
contributes at most 4. All other gaps are genuine consecutive-prime gaps.

Reference for the analytic second moment (not yet formalized here):
J. Stadlmann, On the mean square gap between primes,
https://arxiv.org/abs/2212.10867, Theorem 1.
-/

noncomputable def boundary (k : ℕ) : ℕ :=
  if k = 0 then 0 else Nat.nth Nat.Prime (k - 1)

noncomputable def gap (k : ℕ) : ℕ := boundary (k + 1) - boundary k

def fiber (n k : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun x => x.primeCounting = k)

noncomputable def gapMoment (n : ℕ) : ℕ :=
  ∑ k ∈ range (n.primeCounting + 1), gap k ^ 2

theorem lastPrime_eq_boundary (x : ℕ) :
    lastPrime x = boundary x.primeCounting := rfl

theorem boundary_le_of_mem_fiber {n k x : ℕ} (hx : x ∈ fiber n k) :
    boundary k ≤ x := by
  have hc := (mem_filter.mp hx).2
  have hl := lastPrime_le x
  rw [lastPrime_eq_boundary, hc] at hl
  exact hl

theorem lt_boundary_succ_of_mem_fiber {n k x : ℕ} (hx : x ∈ fiber n k) :
    x < boundary (k + 1) := by
  have hc : Nat.count Nat.Prime (x+1) = k := (mem_filter.mp hx).2
  have hu := (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp hc.le
  simpa only [boundary, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] using
    (Nat.lt_of_succ_le hu)

theorem fiber_card_le_gap (n k : ℕ) : (fiber n k).card ≤ gap k := by
  have hsub : fiber n k ⊆ Ico (boundary k) (boundary (k+1)) := by
    intro x hx
    exact mem_Ico.mpr ⟨boundary_le_of_mem_fiber hx, lt_boundary_succ_of_mem_fiber hx⟩
  simpa only [Nat.card_Ico, gap] using card_le_card hsub

/-- Every integer between the preceding boundary and x has the same prime
count as x. This also covers the initial interval before 2. -/
theorem primeCounting_eq_of_lastPrime_le {x y : ℕ}
    (hl : lastPrime x ≤ y) (hu : y ≤ x) :
    y.primeCounting = x.primeCounting := by
  apply le_antisymm (Nat.monotone_primeCounting hu)
  by_cases hk : x.primeCounting = 0
  · omega
  · have hp : Nat.nth Nat.Prime (x.primeCounting - 1) ≤ y := by
      simpa [lastPrime, hk] using hl
    have hc := (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mpr
      (show Nat.nth Nat.Prime (x.primeCounting - 1) < y + 1 by omega)
    change x.primeCounting - 1 < y.primeCounting at hc
    omega

/-- A bad point certifies h distinct members of its own prime-count fiber. -/
theorem window_le_fiber_card {n h x : ℕ}
    (hx : x ∈ Icc 1 n) (hb : ¬ Good h x) :
    h ≤ (fiber n x.primeCounting).card := by
  have hd : h ≤ x - lastPrime x := Nat.le_of_not_gt hb
  have hxn := (mem_Icc.mp hx).2
  have hs : Icc (x-h+1) x ⊆ fiber n x.primeCounting := by
    intro y hy
    have hylo := (mem_Icc.mp hy).1
    have hyhi := (mem_Icc.mp hy).2
    apply mem_filter.mpr
    exact ⟨mem_Icc.mpr ⟨by omega, le_trans hyhi hxn⟩,
      primeCounting_eq_of_lastPrime_le (by omega) hyhi⟩
  have hcard := card_le_card hs
  rw [Nat.card_Icc] at hcard
  omega

/-- Each bad point contributes at least h to the second moment, so the
number of such points is at most the moment divided by h. -/
theorem badCount_mul_le_gapMoment (n h : ℕ) :
    badCount n h * h ≤ gapMoment n := by
  classical
  let A := Icc 1 n
  let B := A.filter (fun x => ¬ Good h x)
  have hB : B.card = badCount n h := rfl
  have hmaps : ∀ x ∈ A, x.primeCounting ∈ range (n.primeCounting + 1) := by
    intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.monotone_primeCounting (mem_Icc.mp hx).2))
  have heq : (∑ x ∈ A, (fiber n x.primeCounting).card) =
      ∑ k ∈ range (n.primeCounting + 1), (fiber n k).card ^ 2 := by
    rw [← sum_fiberwise_of_maps_to' hmaps (fun k => (fiber n k).card)]
    apply sum_congr rfl
    intro k hk
    change (∑ x ∈ fiber n k, (fiber n k).card) = (fiber n k).card ^ 2
    simp [pow_two]
  calc
    badCount n h * h = ∑ x ∈ B, h := by rw [← hB]; simp
    _ ≤ ∑ x ∈ B, (fiber n x.primeCounting).card := by
      apply sum_le_sum
      intro x hx
      exact window_le_fiber_card (mem_filter.mp hx).1 (mem_filter.mp hx).2
    _ ≤ ∑ x ∈ A, (fiber n x.primeCounting).card := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intros
      exact Nat.zero_le _
    _ = ∑ k ∈ range (n.primeCounting + 1), (fiber n k).card ^ 2 := heq
    _ ≤ gapMoment n := by
      unfold gapMoment
      apply sum_le_sum
      intro k hk
      exact Nat.pow_le_pow_left (fiber_card_le_gap n k) 2

/-- Normalized classical gap moment sufficient for the fourth-root window.
Stadlmann's exponent 1.23 + epsilon is strictly below 5/4. -/
def GapMomentSmall : Prop :=
  Tendsto (fun n : ℕ => (gapMoment n : ℝ) / ((n : ℝ) * window n))
    atTop (𝓝 0)

theorem shortGapDensity_of_gapMoment (hm : GapMomentSmall) :
    ShortGapDensity := by
  unfold ShortGapDensity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm ?_ ?_
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hw : 0 < (window n : ℝ) := by
      exact_mod_cast (show 0 < window n by unfold window; omega)
    have hb : (badCount n (window n) : ℝ) * window n ≤ gapMoment n := by
      exact_mod_cast badCount_mul_le_gapMoment n (window n)
    apply (div_le_div_iff₀ hnR (mul_pos hnR hw)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hb hnR.le]

theorem main_of_gapMoment (hm : GapMomentSmall) :
    Tendsto (fun n : ℕ => (tau n : ℝ) / n) atTop (𝓝 0) :=
  main_of_shortGapDensity (shortGapDensity_of_gapMoment hm)

#print axioms MO429783.badCount_mul_le_gapMoment
#print axioms MO429783.shortGapDensity_of_gapMoment
#print axioms MO429783.main_of_gapMoment

/-- The integer fourth-root window is at least the real fourth root. -/
theorem rpow_quarter_le_window (n : ℕ) :
    (n : ℝ) ^ (1/4 : ℝ) ≤ (window n : ℝ) := by
  have h1 : n ≤ (n.sqrt + 1)^2 :=
    le_of_lt (Nat.lt_succ_sqrt' n)
  have h2 : n.sqrt + 1 ≤ window n ^ 2 := by
    unfold window
    exact Nat.succ_le_succ_sqrt' n.sqrt
  have h3 : n ≤ window n ^ 4 := by
    calc
      n ≤ (n.sqrt + 1)^2 := h1
      _ ≤ (window n ^ 2)^2 := Nat.pow_le_pow_left h2 2
      _ = window n ^ 4 := by ring
  have hR : (n : ℝ) ≤ (window n : ℝ)^4 := by exact_mod_cast h3
  calc
    (n : ℝ) ^ (1/4 : ℝ) ≤ ((window n : ℝ)^4) ^ (1/4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hR (by norm_num)
    _ = (window n : ℝ) := by
      rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (window n : ℝ)) 4]
      norm_num

/-- Stadlmann, Theorem 1, with epsilon = 0.01, yields this bound
(up to the harmless initial interval). The analytic estimate itself is
the remaining unformalized input. -/
def GapMomentPowerBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    (gapMoment n : ℝ) ≤ C * (n : ℝ) ^ (31/25 : ℝ)

theorem gapMomentSmall_of_powerBound (hm : GapMomentPowerBound) :
    GapMomentSmall := by
  obtain ⟨C, hC, hbound⟩ := hm
  unfold GapMomentSmall
  have hlim : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-(1/100) : ℝ))
      atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/100 by norm_num)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    change Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1/100) : ℝ)) atTop (𝓝 0) at h
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [hbound, eventually_ge_atTop (1 : ℕ)] with n hn hpos
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hw := rpow_quarter_le_window n
    have hd : 0 < (n : ℝ) * (n : ℝ) ^ (1/4 : ℝ) :=
      mul_pos hnR (Real.rpow_pos_of_pos hnR _)
    have hden : (n : ℝ) * (n : ℝ) ^ (1/4 : ℝ) ≤ (n : ℝ) * window n :=
      mul_le_mul_of_nonneg_left hw hnR.le
    calc
      (gapMoment n : ℝ) / ((n : ℝ) * window n)
          ≤ (C * (n : ℝ) ^ (31/25 : ℝ)) / ((n : ℝ) * window n) :=
        div_le_div_of_nonneg_right hn (by positivity)
      _ ≤ (C * (n : ℝ) ^ (31/25 : ℝ)) /
          ((n : ℝ) * (n : ℝ) ^ (1/4 : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hd hden
      _ = C * (n : ℝ) ^ (-(1/100) : ℝ) := by
        have he : (n : ℝ) * (n : ℝ) ^ (1/4 : ℝ) =
            (n : ℝ) ^ (5/4 : ℝ) := by
          rw [show (5/4 : ℝ) = 1 + 1/4 by norm_num, Real.rpow_add hnR, Real.rpow_one]
        rw [he, mul_div_assoc, ← Real.rpow_sub hnR]
        norm_num

theorem main_of_powerBound (hm : GapMomentPowerBound) :
    Tendsto (fun n : ℕ => (tau n : ℝ) / n) atTop (𝓝 0) :=
  main_of_gapMoment (gapMomentSmall_of_powerBound hm)

#print axioms MO429783.gapMomentSmall_of_powerBound
#print axioms MO429783.main_of_powerBound

end MO429783
