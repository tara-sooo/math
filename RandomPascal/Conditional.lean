import RandomPascal.ProbabilityBridge

/-!
Concrete potential bounds and conditional headline theorems.
No finite certificate acceptance or ray completeness is assumed to have been proved.
-/

open Finset Filter Topology
noncomputable section
namespace RandomPascal

def vectorCost (v : V3) : ℝ :=
  |(v.a : ℝ)| + |(v.b : ℝ)| + |(v.c : ℝ)|

theorem vectorCost_nonneg (v : V3) : 0 ≤ vectorCost v := by
  unfold vectorCost
  positivity

theorem abs_realDot_le (v : V3) (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    |realDot v a b c| ≤ vectorCost v * (a+b+c) := by
  unfold realDot vectorCost
  calc |(v.a : ℝ)*a + (v.b : ℝ)*b + (v.c : ℝ)*c|
      ≤ |(v.a : ℝ)*a| + |(v.b : ℝ)*b| + |(v.c : ℝ)*c| :=
        (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ = |(v.a : ℝ)| *a + |(v.b : ℝ)| *b + |(v.c : ℝ)| *c := by
      simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hc]
    _ ≤ _ := by
      have h1 := mul_le_mul_of_nonneg_left (show a ≤ a+b+c by linarith)
        (abs_nonneg (v.a : ℝ))
      have h2 := mul_le_mul_of_nonneg_left (show b ≤ a+b+c by linarith)
        (abs_nonneg (v.b : ℝ))
      have h3 := mul_le_mul_of_nonneg_left (show c ≤ a+b+c by linarith)
        (abs_nonneg (v.c : ℝ))
      nlinarith

def termCost (t : Term) : ℝ :=
  |(t.f : ℝ)| * (vectorCost t.v + vectorCost t.w) / (2*100000)

def termValue (t : Term) (a b c : ℝ) : ℝ :=
  (t.f : ℝ) * (|realDot t.v a b c| + |realDot t.w a b c|) / (2*100000)

theorem termCost_nonneg (t : Term) : 0 ≤ termCost t := by
  unfold termCost
  exact div_nonneg (mul_nonneg (abs_nonneg _) (add_nonneg
    (vectorCost_nonneg t.v) (vectorCost_nonneg t.w))) (by norm_num)

theorem termValue_le (t : Term) (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    termValue t a b c ≤ termCost t * (a+b+c) := by
  unfold termValue termCost
  have h1 := abs_realDot_le t.v a b c ha hb hc
  have h2 := abs_realDot_le t.w a b c ha hb hc
  have h3 : |realDot t.v a b c| + |realDot t.w a b c| ≤
      (vectorCost t.v+vectorCost t.w)*(a+b+c) := by linarith [h1,h2,add_mul (vectorCost t.v) (vectorCost t.w) (a+b+c)]
  have h4 := mul_le_mul_of_nonneg_right (le_abs_self (t.f : ℝ))
    (show 0 ≤ |realDot t.v a b c| + |realDot t.w a b c| by positivity)
  have h5 := mul_le_mul_of_nonneg_left h3 (abs_nonneg (t.f : ℝ))
  calc _ ≤ |(t.f : ℝ)| * (|realDot t.v a b c| + |realDot t.w a b c|) /
      (2*100000) := div_le_div_of_nonneg_right h4 (by norm_num)
    _ ≤ |(t.f : ℝ)| * ((vectorCost t.v+vectorCost t.w)*(a+b+c)) /
      (2*100000) := div_le_div_of_nonneg_right h5 (by norm_num)
    _ = _ := by ring

theorem fold_terms_le (ts : List Term) (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ts.foldr (fun t acc => termValue t a b c + acc) 0 ≤
      (ts.map termCost).sum * (a+b+c) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, add_mul]
    exact add_le_add (termValue_le t a b c ha hb hc) ih

def potentialBound (cert : Certificate) : ℝ :=
  1 + (cert.terms.toList.map termCost).sum

theorem sum_cost_nonneg (ts : List Term) : 0 ≤ (ts.map termCost).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (termCost_nonneg t) ih

theorem potentialBound_pos (cert : Certificate) : 0 < potentialBound cert := by
  unfold potentialBound
  linarith [sum_cost_nonneg cert.terms.toList]

theorem potential_le (cert : Certificate) (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    potential cert a b c ≤ potentialBound cert * (a+b+c) := by
  have H := fold_terms_le cert.terms.toList a b c ha hb hc
  unfold termValue at H
  unfold potential potentialBound
  rw [add_mul, one_mul]
  linarith

private theorem fold_zero (ts : List Term) (g : Term → ℝ) (hg : ∀ t, g t = 0) :
    ts.foldr (fun t acc => g t+acc) 0 = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [List.foldr_cons, hg, ih]

theorem potential_zero (cert : Certificate) : potential cert 0 0 0 = 0 := by
  unfold potential
  rw [fold_zero _ _ (by intro t; simp [realDot])]
  norm_num

theorem correction_zero (cert : Certificate) : correction cert 0 0 0 = 0 := by
  unfold correction
  rw [fold_zero _ _ (by intro t; simp [realDot])]
  norm_num

/- For the concrete rational coefficients, the initial potential is positive.
The values are the sum of f on (0,0,1), (0,1,0), and (1,0,0).
These proof scripts still require elaboration under the pinned toolchain. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cert1_initial :
    rowF (potential cert1) 0 RandPascal.x0 = 6829294 / 200000 := by
  norm_num [rowF, RandPascal.x0, sum_range_succ, potential, cert1, realDot,
    List.foldr, Array.toList]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cert2_initial :
    rowF (potential cert2) 0 RandPascal.x0 = 7546158 / 200000 := by
  norm_num [rowF, RandPascal.x0, sum_range_succ, potential, cert2, realDot,
    List.foldr, Array.toList]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cert3_initial :
    rowF (potential cert3) 0 RandPascal.x0 = 2039196 / 200000 := by
  norm_num [rowF, RandPascal.x0, sum_range_succ, potential, cert3, realDot,
    List.foldr, Array.toList]

theorem cert1Extended_initial :
    rowF (potential cert1Extended) 0 RandPascal.x0 = 6829294 / 200000 := by
  exact cert1_initial

theorem mean_diverges_of_certificate (cert : Certificate) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hinit : 0 < rowF (potential cert) 0 RandPascal.x0)
    (hloc : LocalCertificate cert p) :
    Tendsto (RandPascal.meanN p) atTop atTop := by
  apply mean_diverges_of_local (potential cert) (correction cert)
    (ε := 1/100000) (C := potentialBound cert)
    hp0 hp1 (by norm_num) (potentialBound_pos cert)
    (potential_zero cert) (correction_zero cert) hinit (potential_le cert)
  intro a b c d ha hb hc hd
  have H := hloc a b c d ha hb hc hd
  linarith

/-- The target theorem reduced to exactly the three local certificate obligations.
This is a conditional theorem, not a proof that those obligations hold. -/
theorem mean_diverges_one_fifth
    (h1 : ∀ p : ℝ, 1/5 ≤ p → p ≤ 203/1000 → LocalCertificate cert1 p)
    (h2 : ∀ p : ℝ, 203/1000 ≤ p → p ≤ 206/1000 → LocalCertificate cert2 p)
    (h3 : ∀ p : ℝ, 206/1000 ≤ p → p ≤ 1 → LocalCertificate cert3 p)
    (p : ℝ) (hp : 1/5 ≤ p) (hp' : p ≤ 1) :
    Tendsto (RandPascal.meanN p) atTop atTop := by
  have hp0 : 0 ≤ p := by linarith
  by_cases h : p ≤ 203/1000
  · apply mean_diverges_of_certificate cert1 p hp0 hp'
    · rw [cert1_initial]; norm_num
    · exact h1 p hp h
  by_cases h' : p ≤ 206/1000
  · apply mean_diverges_of_certificate cert2 p hp0 hp'
    · rw [cert2_initial]; norm_num
    · exact h2 p (by linarith) h'
  · apply mean_diverges_of_certificate cert3 p hp0 hp'
    · rw [cert3_initial]; norm_num
    · exact h3 p (by linarith) hp'

/-- Optional extension, with the first local certificate interval extended. -/
theorem mean_diverges_extended
    (h1 : ∀ p : ℝ, 19964/100000 ≤ p → p ≤ 203/1000 →
      LocalCertificate cert1Extended p)
    (h2 : ∀ p : ℝ, 203/1000 ≤ p → p ≤ 206/1000 → LocalCertificate cert2 p)
    (h3 : ∀ p : ℝ, 206/1000 ≤ p → p ≤ 1 → LocalCertificate cert3 p)
    (p : ℝ) (hp : 19964/100000 ≤ p) (hp' : p ≤ 1) :
    Tendsto (RandPascal.meanN p) atTop atTop := by
  have hp0 : 0 ≤ p := by linarith
  by_cases h : p ≤ 203/1000
  · apply mean_diverges_of_certificate cert1Extended p hp0 hp'
    · rw [cert1Extended_initial]; norm_num
    · exact h1 p hp h
  by_cases h' : p ≤ 206/1000
  · apply mean_diverges_of_certificate cert2 p hp0 hp'
    · rw [cert2_initial]; norm_num
    · exact h2 p (by linarith) h'
  · apply mean_diverges_of_certificate cert3 p hp0 hp'
    · rw [cert3_initial]; norm_num
    · exact h3 p (by linarith) hp'

end RandomPascal
