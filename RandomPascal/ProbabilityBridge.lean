import RandomPascal.Certificate
import RandomPascal.Upstream.Mean

/-!
# Bridge from width-three local certificates to the upstream probability model

The theorem at the end is conditional on the local certificate inequalities.
The finite ray checker and its geometric completeness must discharge those
hypotheses before this becomes an unconditional threshold theorem.
-/

open Finset Filter Topology
noncomputable section
namespace RandomPascal

/-- The two definitions of the independent three-coin expectation agree. -/
theorem expect3_eq_E3 (f : ℝ → ℝ → ℝ → ℝ) (p a b c d : ℝ) :
    expect3 f p p p a b c d = RandPascal.E3 p f a b c d := by
  simp [expect3, mix, RandPascal.E3, RandPascal.w, RandPascal.cell] <;> ring

/-- The row potential in the upstream zero-padded coordinate convention. -/
def rowF (f : ℝ → ℝ → ℝ → ℝ) (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (n+4), f (x j) (x (j+1)) (x (j+2))

theorem triple_shift (f : ℝ → ℝ → ℝ → ℝ) (hf : f 0 0 0 = 0)
    {n N : ℕ} {x : ℕ → ℝ} (hx : RandPascal.Valid n x) (hN : n+4 ≤ N) :
    (∑ j ∈ range N, f (x (j+1)) (x (j+2)) (x (j+3))) =
    ∑ j ∈ range N, f (x j) (x (j+1)) (x (j+2)) := by
  have e := RandPascal.sum_shift
    (fun j => f (x j) (x (j+1)) (x (j+2))) N 1
    (fun j hj => by
      rw [hx.2.1 j (by omega), hx.2.1 (j+1) (by omega),
        hx.2.1 (j+2) (by omega), hf])
    (fun j hj => by
      rw [hx.2.2 j (by omega), hx.2.2 (j+1) (by omega),
        hx.2.2 (j+2) (by omega), hf])
  simpa [Nat.add_assoc] using e

theorem rowF_extend (f : ℝ → ℝ → ℝ → ℝ) (hf : f 0 0 0 = 0)
    {n : ℕ} {x : ℕ → ℝ} (hx : RandPascal.Valid n x) :
    (∑ j ∈ range (n+5), f (x j) (x (j+1)) (x (j+2))) = rowF f n x := by
  unfold rowF
  rw [show n+5 = (n+4)+1 by omega, sum_range_succ]
  rw [hx.2.2 (n+4) (by omega), hx.2.2 (n+4+1) (by omega),
    hx.2.2 (n+4+2) (by omega), hf, add_zero]

theorem P_rowF (f : ℝ → ℝ → ℝ → ℝ) (hf : f 0 0 0 = 0)
    (p : ℝ) {n : ℕ} {x : ℕ → ℝ} (hx : RandPascal.Valid n x) :
    RandPascal.P p n (rowF f (n+1)) x =
      ∑ j ∈ range (n+5), expect3 f p p p (x j) (x (j+1)) (x (j+2)) (x (j+3)) := by
  rw [RandPascal.P_congr
    (g := rowF f (n+1))
    (h := fun y => ∑ j ∈ range (n+5), f (y (j+1)) (y (j+2)) (y (j+3)))
    (fun y hy => (triple_shift f hf hy (by omega : n+1+4 ≤ n+5)).symm) hx]
  rw [RandPascal.P_window]
  apply sum_congr rfl
  intro j _
  exact (expect3_eq_E3 f p _ _ _ _).symm

/-- The antisymmetric correction cancels for any zero-preserving h;
antisymmetry itself is only needed for the C++ reflection shortcut. -/
theorem P_rowF_drift (f h : ℝ → ℝ → ℝ → ℝ) (p ε : ℝ)
    (hf : f 0 0 0 = 0) (hh : h 0 0 0 = 0)
    (hloc : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
      ε*(a+b+c+d) ≤ gap f h p p p a b c d)
    {n : ℕ} {x : ℕ → ℝ} (hx : RandPascal.Valid n x) :
    rowF f n x + 4*ε*RandPascal.S (n+4) x ≤
      RandPascal.P p n (rowF f (n+1)) x := by
  have H := sum_le_sum (s := range (n+5))
    (fun j _ => hloc (x j) (x (j+1)) (x (j+2)) (x (j+3))
      (hx.1 _) (hx.1 _) (hx.1 _) (hx.1 _))
  have hm : (∑ j ∈ range (n+5), ε*(x j+x (j+1)+x (j+2)+x (j+3))) =
      4*ε*RandPascal.S (n+4) x := by
    rw [← mul_sum]
    simp only [sum_add_distrib]
    rw [RandPascal.sum_x_zero hx, RandPascal.sum_x_shift hx 1 (by omega),
      RandPascal.sum_x_shift hx 2 (by omega), RandPascal.sum_x_shift hx 3 (by omega)]
    ring
  have hg : (∑ j ∈ range (n+5), gap f h p p p (x j) (x (j+1)) (x (j+2)) (x (j+3))) =
      RandPascal.P p n (rowF f (n+1)) x - rowF f n x := by
    simp only [gap, sum_add_distrib, sum_sub_distrib, ← sum_div]
    rw [← P_rowF f hf p hx, triple_shift f hf hx (by omega),
      rowF_extend f hf hx, triple_shift h hh hx (by omega)]
    ring
  rw [hm, hg] at H
  linarith

/-- A linear upper bound for f gives a row-mass bound with factor 3. -/
theorem rowF_le_mass (f : ℝ → ℝ → ℝ → ℝ) (C : ℝ)
    (hf : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → f a b c ≤ C*(a+b+c))
    {n : ℕ} {x : ℕ → ℝ} (hx : RandPascal.Valid n x) :
    rowF f n x ≤ 3*C*RandPascal.S (n+4) x := by
  have hs (k : ℕ) (hk : k ≤ 2) :
      ∑ j ∈ range (n+4), x (j+k) = RandPascal.S (n+4) x := by
    rw [RandPascal.sum_shift x (n+4) k
      (fun j hj => hx.2.1 j (by omega)) (fun j hj => hx.2.2 j (by omega))]
    rfl
  unfold rowF
  calc (∑ j ∈ range (n+4), f (x j) (x (j+1)) (x (j+2)))
      ≤ ∑ j ∈ range (n+4), C*(x j+x (j+1)+x (j+2)) :=
        sum_le_sum fun j _ => hf _ _ _ (hx.1 _) (hx.1 _) (hx.1 _)
    _ = _ := by
      rw [← mul_sum]
      simp only [sum_add_distrib]
      rw [hs 1 (by omega), hs 2 (by omega)]
      unfold RandPascal.S
      ring

/-- Abstract local certificate theorem with a positive initial potential.
All probability and asymptotic arguments use the ported upstream model. -/
theorem mean_diverges_of_local
    (f h : ℝ → ℝ → ℝ → ℝ) {p ε C : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (he : 0 < ε) (hC : 0 < C)
    (hf : f 0 0 0 = 0) (hh : h 0 0 0 = 0)
    (hinit : 0 < rowF f 0 RandPascal.x0)
    (hbound : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → f a b c ≤ C*(a+b+c))
    (hloc : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
      ε*(a+b+c+d) ≤ gap f h p p p a b c d) :
    Tendsto (RandPascal.meanN p) atTop atTop := by
  let M : ℝ := 3*C
  let lam : ℝ := 1+4*ε/M
  have hM : 0 < M := by dsimp [M]; positivity
  have hlam : 1 < lam := by dsimp [lam]; linarith [div_pos (by positivity : 0 < 4*ε) hM]
  have hmul : ∀ n x, RandPascal.Valid n x →
      lam * rowF f n x ≤ RandPascal.P p n (rowF f (n+1)) x := by
    intro n x hx
    have hb : rowF f n x ≤ M*RandPascal.S (n+4) x := rowF_le_mass f C hbound hx
    have hb' : rowF f n x / M ≤ RandPascal.S (n+4) x :=
      (div_le_iff₀ hM).2 (by simpa [mul_comm] using hb)
    have hd := P_rowF_drift f h p ε hf hh hloc hx
    have hm := mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ 4*ε)
    dsimp [lam]
    calc (1+4*ε/M)*rowF f n x = rowF f n x + 4*ε*(rowF f n x/M) := by ring
      _ ≤ _ := by linarith
  apply RandPascal.meanN_tendsto_atTop_scaled hlam (div_pos hinit hM)
  intro n
  have hg := RandPascal.Exp_growth hp0 hp1 (by linarith : 0 ≤ lam) (rowF f) hmul n
  have hb := RandPascal.Exp_mono hp0 hp1 n (g := rowF f n)
    (h := fun x => M*RandPascal.S (n+4) x)
    (fun x hx => rowF_le_mass f C hbound hx)
  rw [RandPascal.Exp_smul] at hb
  have h := hg.trans hb
  calc rowF f 0 RandPascal.x0 / M * lam^n =
      (lam^n * rowF f 0 RandPascal.x0) / M := by ring
    _ ≤ _ := (div_le_iff₀ hM).2 (by simpa [mul_comm] using h)

end RandomPascal
