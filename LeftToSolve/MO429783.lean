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

end MO429783
