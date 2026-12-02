import RandomPascal.SignLinearity
import RandomPascal.ActiveRank

/-! Exact normalization preserves the real line of an integer normal.
For a ray, normalization selects the nonnegative orientation. -/

noncomputable section
namespace RandomPascal

def gcd4 (v : V4) : Nat :=
  v.a.natAbs.gcd (v.b.natAbs.gcd (v.c.natAbs.gcd v.d.natAbs))

def divide4 (v : V4) (g : Nat) : V4 :=
  ⟨v.a / Int.ofNat g,v.b / Int.ofNat g,v.c / Int.ofNat g,v.d / Int.ofNat g⟩

def first4 (v : V4) : Int :=
  if v.a != 0 then v.a else if v.b != 0 then v.b else if v.c != 0 then v.c else v.d

theorem normalize_eq (v : V4) :
    normalize v = if gcd4 v = 0 then v else
      if first4 (divide4 v (gcd4 v)) < 0 then scale4 (-1) (divide4 v (gcd4 v))
      else divide4 v (gcd4 v) := by
  simp [normalize,gcd4,divide4,first4]

theorem realV4_scale (v : V4) (s : Int) :
    realV4 (scale4 s v) = (s : ℝ) • realV4 v := by
  ext i
  fin_cases i <;> simp [realV4,scale4,Pi.smul_apply,smul_eq_mul,Int.cast_mul]

theorem realV4_cross (a b c : V4) :
    realV4 (cross a b c) = realCross (realV4 a) (realV4 b) (realV4 c) := by
  funext i
  fin_cases i <;> simp [realV4,cross,realCross] <;> push_cast <;> ring

theorem gcd4_dvd (v : V4) :
    (Int.ofNat (gcd4 v) ∣ v.a) ∧ (Int.ofNat (gcd4 v) ∣ v.b) ∧
    (Int.ofNat (gcd4 v) ∣ v.c) ∧ (Int.ofNat (gcd4 v) ∣ v.d) := by
  have h1 := Nat.gcd_dvd_left v.a.natAbs (v.b.natAbs.gcd (v.c.natAbs.gcd v.d.natAbs))
  have h2 := Nat.gcd_dvd_right v.a.natAbs (v.b.natAbs.gcd (v.c.natAbs.gcd v.d.natAbs))
  have h3 := Nat.gcd_dvd_right v.b.natAbs (v.c.natAbs.gcd v.d.natAbs)
  exact ⟨Int.natCast_dvd.mpr h1,
    Int.natCast_dvd.mpr (dvd_trans h2 (Nat.gcd_dvd_left _ _)),
    Int.natCast_dvd.mpr (dvd_trans h2 (dvd_trans h3 (Nat.gcd_dvd_left _ _))),
    Int.natCast_dvd.mpr (dvd_trans h2 (dvd_trans h3 (Nat.gcd_dvd_right _ _)))⟩

theorem scale_divide4 (v : V4) :
    scale4 (Int.ofNat (gcd4 v)) (divide4 v (gcd4 v)) = v := by
  obtain ⟨ha,hb,hc,hd⟩ := gcd4_dvd v
  cases v
  simp only [scale4,divide4,V4.mk.injEq]
  exact ⟨by rw [mul_comm]; exact Int.ediv_mul_cancel_of_dvd ha,
    by rw [mul_comm]; exact Int.ediv_mul_cancel_of_dvd hb,
    by rw [mul_comm]; exact Int.ediv_mul_cancel_of_dvd hc,
    by rw [mul_comm]; exact Int.ediv_mul_cancel_of_dvd hd⟩

theorem normalize_line (v : V4) :
    ∃ t : ℝ, t ≠ 0 ∧ realV4 v = t • realV4 (normalize v) := by
  rw [normalize_eq]
  split_ifs with h0 hs
  · exact ⟨1,one_ne_zero,by simp⟩
  · have H := congrArg realV4 (scale_divide4 v)
    rw [realV4_scale] at H
    refine ⟨-(gcd4 v : ℝ), by exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr h0), ?_⟩
    rw [realV4_scale,smul_smul]
    simpa using H.symm
  · have H := congrArg realV4 (scale_divide4 v)
    rw [realV4_scale] at H
    exact ⟨(gcd4 v : ℝ),Nat.cast_ne_zero.mpr h0,by simpa using H.symm⟩

theorem realV4_eq_zero (v : V4) (h : realV4 v = 0) :
    v.a = 0 ∧ v.b = 0 ∧ v.c = 0 ∧ v.d = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [realV4] at h0 h1 h2 h3
  exact ⟨h0,h1,h2,h3⟩

theorem first4_nonzero (v : V4) (hv : realV4 v ≠ 0) : first4 v ≠ 0 := by
  unfold first4
  split_ifs with ha hb hc
  · simpa using ha
  · simpa using hb
  · simpa using hc
  · intro hd
    apply hv
    have ha' : v.a = 0 := by simpa using ha
    have hb' : v.b = 0 := by simpa using hb
    have hc' : v.c = 0 := by simpa using hc
    simp [realV4,ha',hb',hc',hd]

theorem first4_nonneg (v : V4) (h : ∀ i, 0 ≤ realV4 v i) :
    0 ≤ first4 v := by
  unfold first4
  split_ifs
  · exact_mod_cast (show (0 : ℝ) ≤ v.a from h 0)
  · exact_mod_cast (show (0 : ℝ) ≤ v.b from h 1)
  · exact_mod_cast (show (0 : ℝ) ≤ v.c from h 2)
  · exact_mod_cast (show (0 : ℝ) ≤ v.d from h 3)

theorem first4_nonpos (v : V4) (h : ∀ i, realV4 v i ≤ 0) :
    first4 v ≤ 0 := by
  unfold first4
  split_ifs
  · exact_mod_cast (show (v.a : ℝ) ≤ 0 from h 0)
  · exact_mod_cast (show (v.b : ℝ) ≤ 0 from h 1)
  · exact_mod_cast (show (v.c : ℝ) ≤ 0 from h 2)
  · exact_mod_cast (show (v.d : ℝ) ≤ 0 from h 3)

theorem isRay_of_collinear (v : V4) (y : R4) (s : ℝ)
    (hy : ∀ i, 0 ≤ y i) (hm : mass4 y = 1) (hs : s ≠ 0)
    (hv : realV4 v = s • y) : isRay v = true := by
  have hne : realV4 v ≠ 0 := by
    rw [hv]
    intro H
    have e := congrArg mass4 H
    rw [mass4_smul,hm,mul_one] at e
    exact hs (by simpa [mass4] using e)
  have hcoord : v.a ≠ 0 ∨ v.b ≠ 0 ∨ v.c ≠ 0 ∨ v.d ≠ 0 := by
    by_contra! hz
    apply hne
    simp [realV4,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2]
  have sign : (0 ≤ v.a ∧ 0 ≤ v.b ∧ 0 ≤ v.c ∧ 0 ≤ v.d) ∨
      (v.a ≤ 0 ∧ v.b ≤ 0 ∧ v.c ≤ 0 ∧ v.d ≤ 0) := by
    rcases le_total 0 s with hp | hn
    · left
      have h (i : Fin 4) : 0 ≤ realV4 v i := by
        rw [hv]; exact mul_nonneg hp (hy i)
      exact ⟨by exact_mod_cast (show (0 : ℝ) ≤ v.a from h 0),
        by exact_mod_cast (show (0 : ℝ) ≤ v.b from h 1),
        by exact_mod_cast (show (0 : ℝ) ≤ v.c from h 2),
        by exact_mod_cast (show (0 : ℝ) ≤ v.d from h 3)⟩
    · right
      have h (i : Fin 4) : realV4 v i ≤ 0 := by
        rw [hv]; exact mul_nonpos_of_nonpos_of_nonneg hn (hy i)
      exact ⟨by exact_mod_cast (show (v.a : ℝ) ≤ 0 from h 0),
        by exact_mod_cast (show (v.b : ℝ) ≤ 0 from h 1),
        by exact_mod_cast (show (v.c : ℝ) ≤ 0 from h 2),
        by exact_mod_cast (show (v.d : ℝ) ≤ 0 from h 3)⟩
  simpa [isRay,coordinates] using And.intro hcoord sign

/-- Normalization of any signed, nonzero integer multiple of a
nonnegative unit-mass vector is positively proportional to the vector. -/
theorem normalize_collinear (v : V4) (y : R4) (s : ℝ)
    (hy : ∀ i, 0 ≤ y i) (hm : mass4 y = 1) (hs : s ≠ 0)
    (hv : realV4 v = s • y) :
    ∃ t : ℝ, 0 < t ∧ y = t • realV4 (normalize v) := by
  have hne : realV4 v ≠ 0 := by
    rw [hv]
    intro H
    have e := congrArg mass4 H
    rw [mass4_smul,hm,mul_one] at e
    exact hs (by simpa [mass4] using e)
  have hg : gcd4 v ≠ 0 := by
    intro hz
    have H := congrArg realV4 (scale_divide4 v)
    rw [realV4_scale,hz] at H
    exact hne (by simpa using H.symm)
  have hgp : 0 < (gcd4 v : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hg
  let q := divide4 v (gcd4 v)
  have H := congrArg realV4 (scale_divide4 v)
  rw [realV4_scale,hv] at H
  have hq : realV4 q = (s/(gcd4 v : ℝ)) • y := by
    funext i
    have e := congrFun H i
    change (gcd4 v : ℝ) * realV4 q i = s * y i at e
    change realV4 q i = (s / (gcd4 v : ℝ)) * y i
    field_simp [ne_of_gt hgp]
    linarith
  have hqn : realV4 q ≠ 0 := by
    intro hz
    have e : realV4 v = 0 := by rw [← scale_divide4 v,realV4_scale]; simp [q] at hz; rw [hz,smul_zero]
    exact hne e
  have hfirst := first4_nonzero q hqn
  rw [normalize_eq,if_neg hg]
  rcases lt_or_gt_of_ne hs with hn | hp
  · have hqneg (i : Fin 4) : realV4 q i ≤ 0 := by
      rw [hq]
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hn.le hgp.le) (hy i)
    have hf : first4 q < 0 := lt_of_le_of_ne (first4_nonpos q hqneg) hfirst
    rw [if_pos (show first4 (divide4 v (gcd4 v)) < 0 from hf),realV4_scale,hq]
    refine ⟨-(gcd4 v : ℝ)/s,div_pos_of_neg_of_neg (neg_neg_of_pos hgp) hn,?_⟩
    funext i
    change y i = -(gcd4 v : ℝ)/s * ((-1 : ℝ) * ((s/(gcd4 v : ℝ)) * y i))
    field_simp [hs,ne_of_gt hgp] <;> ring
  · have hqpos (i : Fin 4) : 0 ≤ realV4 q i := by
      rw [hq]; exact mul_nonneg (div_nonneg hp.le hgp.le) (hy i)
    rw [if_neg (not_lt.mpr (first4_nonneg q hqpos)),hq]
    refine ⟨(gcd4 v : ℝ)/s,div_pos hgp hp,?_⟩
    rw [smul_smul]
    have e : (gcd4 v : ℝ)/s * (s/(gcd4 v : ℝ)) = 1 := by field_simp [hs,ne_of_gt hgp]
    rw [e,one_smul]

end RandomPascal
