import CurvedDudeney.Finite

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Zeta
open Polynomial

def quartic : ℚ[X] := X ^ 4 - C 3

/-- Eisenstein at the integer prime 3, then Gauss's lemma. -/
theorem quartic_irreducible : Irreducible quartic := by
  let p : ℤ[X] := X ^ 4 - C 3
  let J : Ideal ℤ := Ideal.span {(3 : ℤ)}
  have hm : p.Monic := monic_X_pow_sub_C 3 (by decide)
  have hn : p.natDegree = 4 := natDegree_X_pow_sub_C
  have hp : Prime (3 : ℤ) := Nat.prime_iff_prime_int.1 (by decide)
  have hJ : J.IsPrime := (Ideal.span_singleton_prime (by norm_num : (3 : ℤ) ≠ 0)).2 hp
  have he : p.IsEisensteinAt J := by
    apply hm.isEisensteinAt_of_mem_of_notMem hJ.ne_top
    · intro n h
      rw [hn] at h
      have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl <;>
        norm_num [p, J, coeff_sub, coeff_X_pow, Ideal.mem_span_singleton]
    · change p.coeff 0 ∉ Ideal.span {(3 : ℤ)} ^ 2
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      norm_num [p, coeff_sub, coeff_X_pow]
  have hirr : Irreducible p := he.irreducible hJ hm.isPrimitive (by omega)
  have hmap := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hirr
  simpa [p, quartic, Polynomial.C_ofNat] using hmap

theorem equalAreaSide_pow_four : equalAreaSide ^ 4 = 3 := by
  have h : (Real.sqrt (Real.sqrt 3)) ^ 2 = Real.sqrt 3 :=
    Real.sq_sqrt (Real.sqrt_nonneg 3)
  have h' : Real.sqrt (3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold equalAreaSide
  calc
    Real.sqrt (Real.sqrt 3) ^ 4 = (Real.sqrt (Real.sqrt 3) ^ 2) ^ 2 := by ring
    _ = 3 := by rw [h, h']

theorem equalAreaSide_pos : 0 < equalAreaSide := by
  unfold equalAreaSide
  exact Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num))

theorem quartic_minpoly : quartic = minpoly ℚ equalAreaSide := by
  apply minpoly.eq_of_irreducible_of_monic quartic_irreducible
  · simp [quartic, equalAreaSide_pow_four]
  · exact monic_X_pow_sub_C 3 (by decide)

/-- Total reality of an element is expressed directly through its
rational minimal polynomial, including algebraicity. -/
def TotallyRealElement (x : ℝ) : Prop :=
  IsAlgebraic ℚ x ∧ ∀ z : ℂ, aeval z (minpoly ℚ x) = 0 → z.im = 0

theorem equalAreaSide_not_totallyReal : ¬ TotallyRealElement equalAreaSide := by
  intro h
  let z : ℂ := (equalAreaSide : ℂ) * Complex.I
  have hi : Complex.I ^ 4 = 1 := by
    calc
      Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  have hz : z ^ 4 = 3 := by
    dsimp only [z]
    rw [mul_pow, hi, mul_one]
    exact_mod_cast equalAreaSide_pow_four
  have hr : aeval z (minpoly ℚ equalAreaSide) = 0 := by
    rw [← quartic_minpoly]
    simp [quartic, hz]
  have him := h.2 z hr
  have him' : z.im = equalAreaSide := by simp [z, Complex.mul_im]
  rw [him'] at him
  exact (ne_of_gt equalAreaSide_pos) him

/-- The purely field-theoretic implication needed by the projection.
A real cyclotomic field still has to be proved to satisfy the hypothesis. -/
theorem unitSquareSide_not_mem (K : Subfield ℝ)
    (hK : ∀ x ∈ K, TotallyRealElement x) : UnitSquareSide ∉ K := by
  intro h
  have hp : equalAreaSide ≠ 0 := ne_of_gt equalAreaSide_pos
  have hb : (2 : ℝ) / UnitSquareSide = equalAreaSide := by
    unfold UnitSquareSide
    field_simp [hp]
  have ha : equalAreaSide ∈ K := by
    rw [← hb]
    exact K.div_mem (by norm_num) h
  exact equalAreaSide_not_totallyReal (hK _ ha)

end CurvedDudeney.Zeta
