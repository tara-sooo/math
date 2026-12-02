import Mathlib

open scoped BigOperators

/-!
# Randomized Pascal triangle: local potential framework

This file formalizes parts of the reduction used by the exact C++ certificate.
The certificate's geometric completeness, arithmetic verification, and the
connection to the finite-row probability distribution are separate obligations.
No assertion of the unconditional threshold theorem is made here.
-/

noncomputable section

namespace RandomPascal

/-- The two possible values of one child, mixed with addition probability p. -/
def mix (p u v : ℝ) : ℝ := p * u + (1 - p) * v

/-- Expectation of a function of three children with independent coins.
The three probabilities are allowed to differ for polarization. -/
def expect3 (f : ℝ → ℝ → ℝ → ℝ) (p q r a b c d : ℝ) : ℝ :=
  mix p
    (mix q
      (mix r (f (a+b) (b+c) (c+d)) (f (a+b) (b+c) |c-d|))
      (mix r (f (a+b) |b-c| (c+d)) (f (a+b) |b-c| |c-d|)))
    (mix q
      (mix r (f |a-b| (b+c) (c+d)) (f |a-b| (b+c) |c-d|))
      (mix r (f |a-b| |b-c| (c+d)) (f |a-b| |b-c| |c-d|)))

def gap (f h : ℝ → ℝ → ℝ → ℝ) (p q r a b c d : ℝ) : ℝ :=
  expect3 f p q r a b c d - (f a b c + f b c d) / 2 +
    h a b c - h b c d

/-- Cubic Bernstein polynomial, with the usual binomial factors. -/
def bernstein (t b0 b1 b2 b3 : ℝ) : ℝ :=
  (1-t)^3*b0 + 3*t*(1-t)^2*b1 + 3*t^2*(1-t)*b2 + t^3*b3

theorem bernstein_ge (t b0 b1 b2 b3 m : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h0 : m ≤ b0) (h1 : m ≤ b1) (h2 : m ≤ b2) (h3 : m ≤ b3) :
    m ≤ bernstein t b0 b1 b2 b3 := by
  have hs : 0 ≤ 1-t := sub_nonneg.mpr ht1
  have w0 : 0 ≤ (1-t)^3 := pow_nonneg hs _
  have w1 : 0 ≤ 3*t*(1-t)^2 := by positivity
  have w2 : 0 ≤ 3*t^2*(1-t) := by positivity
  have w3 : 0 ≤ t^3 := pow_nonneg ht0 _
  have e0 := mul_le_mul_of_nonneg_left h0 w0
  have e1 := mul_le_mul_of_nonneg_left h1 w1
  have e2 := mul_le_mul_of_nonneg_left h2 w2
  have e3 := mul_le_mul_of_nonneg_left h3 w3
  have hm : (1-t)^3*m + 3*t*(1-t)^2*m +
      3*t^2*(1-t)*m + t^3*m = m := by ring
  unfold bernstein
  linarith

/-- The four polarized coefficients: the two mixed coefficients are
averages over the three ways to choose one or two high probabilities. -/
set_option maxHeartbeats 2000000 in
theorem gap_polarization (f h : ℝ → ℝ → ℝ → ℝ)
    (L U t a b c d : ℝ) :
    gap f h (L+(U-L)*t) (L+(U-L)*t) (L+(U-L)*t) a b c d =
      bernstein t
        (gap f h L L L a b c d)
        ((gap f h U L L a b c d + gap f h L U L a b c d +
          gap f h L L U a b c d)/3)
        ((gap f h L U U a b c d + gap f h U L U a b c d +
          gap f h U U L a b c d)/3)
        (gap f h U U U a b c d) := by
  unfold gap expect3 mix bernstein
  ring

theorem gap_ge_of_polarized (f h : ℝ → ℝ → ℝ → ℝ)
    (L U t a b c d m : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h0 : m ≤ gap f h L L L a b c d)
    (h1 : 3*m ≤ gap f h U L L a b c d + gap f h L U L a b c d +
        gap f h L L U a b c d)
    (h2 : 3*m ≤ gap f h L U U a b c d + gap f h U L U a b c d +
        gap f h U U L a b c d)
    (h3 : m ≤ gap f h U U U a b c d) :
    m ≤ gap f h (L+(U-L)*t) (L+(U-L)*t) (L+(U-L)*t) a b c d := by
  rw [gap_polarization]
  apply bernstein_ge t _ _ _ _ m ht0 ht1 h0
  · linarith
  · linarith
  · exact h3

/-- Traverse successive four-element windows, starting with a prefix of three. -/
def walk (g : ℝ → ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) : List ℝ → ℝ
  | [] => 0
  | d :: ds => g a b c d + walk g b c d ds

/-- Value of a function of the final three entries of the traversal. -/
def endValue (g : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) : List ℝ → ℝ
  | [] => g a b c
  | d :: ds => endValue g b c d ds

/-- A useful combined boundary term. The linear correction converts the
sum of each four-window's mass into four times the mass of the appended row. -/
def boundary (f h : ℝ → ℝ → ℝ → ℝ) (ε a b c : ℝ) : ℝ :=
  f a b c / 2 - h a b c + ε * (a+2*b+3*c)

theorem walk_drift (f h : ℝ → ℝ → ℝ → ℝ)
    (E : ℝ → ℝ → ℝ → ℝ → ℝ) (ε : ℝ)
    (hlocal : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
      ε*(a+b+c+d) ≤ E a b c d - (f a b c+f b c d)/2 +
        h a b c - h b c d)
    (xs : List ℝ) (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : ∀ x ∈ xs, 0 ≤ x) :
    walk (fun a b c d => f b c d) a b c xs + 4*ε*xs.sum +
      boundary f h ε a b c - endValue (boundary f h ε) a b c xs
      ≤ walk E a b c xs := by
  induction xs generalizing a b c with
  | nil =>
    simp [walk, endValue]
  | cons d ds ih =>
    have hd : 0 ≤ d := hx d (by simp)
    have hds : ∀ x ∈ ds, 0 ≤ x := by
      intro x hx'
      exact hx x (by simp [hx'])
    have hl := hlocal a b c d ha hb hc hd
    have hr := ih b c d hb hc hd hds
    simp only [walk, endValue, List.sum_cons]
    unfold boundary at hr ⊢
    nlinarith

theorem endValue_pad (g : ℝ → ℝ → ℝ → ℝ)
    (xs : List ℝ) (a b c : ℝ) :
    endValue g a b c (xs ++ [0,0,0]) = g 0 0 0 := by
  induction xs generalizing a b c with
  | nil => rfl
  | cons d ds ih =>
    exact ih b c d

/-- The deterministic sum of potentials over a row padded by zeros. -/
def rowPotential (f : ℝ → ℝ → ℝ → ℝ) (xs : List ℝ) : ℝ :=
  walk (fun _ b c d => f b c d) 0 0 0 (xs ++ [0,0,0])

/-- Sum of the expected three-child potentials. This is a sum of marginal
expectations; identifying it with the full row transition expectation is a
separate probability-model lemma. -/
def expectedWindowSum (f : ℝ → ℝ → ℝ → ℝ) (p : ℝ)
    (xs : List ℝ) : ℝ :=
  walk (expect3 f p p p) 0 0 0 (xs ++ [0,0,0])

theorem padded_drift (f h : ℝ → ℝ → ℝ → ℝ) (p ε : ℝ)
    (hlocal : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
      ε*(a+b+c+d) ≤ gap f h p p p a b c d)
    (xs : List ℝ) (hx : ∀ x ∈ xs, 0 ≤ x) :
    rowPotential f xs + 4*ε*xs.sum ≤ expectedWindowSum f p xs := by
  have hp : ∀ x ∈ xs ++ [0,0,0], 0 ≤ x := by
    intro x hm
    rcases List.mem_append.mp hm with hmem | hmem
    · exact hx x hmem
    · simp at hmem
      subst x
      exact le_rfl
  have H := walk_drift f h (expect3 f p p p) ε
    (by
      intro a b c d ha hb hc hd
      exact hlocal a b c d ha hb hc hd)
    (xs ++ [0,0,0]) 0 0 0 le_rfl le_rfl le_rfl hp
  rw [endValue_pad] at H
  simpa [rowPotential, expectedWindowSum, List.sum_append] using H

/-- Once the expected potential is positive, positive drift and a linear
upper bound by mass imply geometric growth. Here F and S denote expectations,
not random variables. -/
theorem geometric_from_drift (F S : ℕ → ℝ) (δ K : ℝ)
    (hδ : 0 < δ) (hK : 0 < K)
    (hstep : ∀ n, F n + δ*S n ≤ F (n+1))
    (hbound : ∀ n, F n ≤ K*S n)
    (n₀ : ℕ) (hstart : 0 ≤ F n₀) (n : ℕ) :
    F n₀ * (1+δ/K)^n ≤ F (n₀+n) := by
  have hratio : 0 ≤ 1+δ/K := by positivity
  induction n with
  | zero => simp
  | succ n ih =>
    have hmass : F (n₀+n)/K ≤ S (n₀+n) :=
      (div_le_iff₀ hK).2 (by simpa [mul_comm] using hbound (n₀+n))
    have hmul := mul_le_mul_of_nonneg_left hmass hδ.le
    have hs := hstep (n₀+n)
    have hi := mul_le_mul_of_nonneg_right ih hratio
    rw [pow_succ, ← mul_assoc]
    have heq : F (n₀+n)*(1+δ/K) =
        F (n₀+n) + δ*(F (n₀+n)/K) := by ring
    rw [heq] at hi
    rw [Nat.add_succ]
    linarith

/-- A positive mass lower bound brings the expected potential above zero
in finitely many steps, even if it initially has negative values. -/
theorem linear_from_drift (F S : ℕ → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hstep : ∀ n, F n + δ*S n ≤ F (n+1))
    (hmass : ∀ n, 1 ≤ S n) (n : ℕ) :
    F 0 + (n : ℝ)*δ ≤ F n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left (hmass n) hδ.le
    have hs := hstep n
    push_cast
    nlinarith


/-- General-degree version using the existing Mathlib Bernstein basis.
Unlike the hand-expanded cubic lemma, the degree is arbitrary. -/
theorem bernstein_weighted_ge (n : ℕ) (t : Set.Icc (0 : ℝ) 1)
    (b : Fin (n+1) → ℝ) (m : ℝ) (hb : ∀ k, m ≤ b k) :
    m ≤ ∑ k : Fin (n+1), _root_.bernstein n k t * b k := by
  calc
    m = ∑ k : Fin (n+1), _root_.bernstein n k t * m := by
      rw [← Finset.sum_mul, _root_.bernstein.probability, one_mul]
    _ ≤ ∑ k : Fin (n+1), _root_.bernstein n k t * b k := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_left (hb k) _root_.bernstein_nonneg

end RandomPascal
