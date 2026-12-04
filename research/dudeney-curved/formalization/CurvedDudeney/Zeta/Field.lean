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


/-- The compositum of all complex cyclotomic fields. -/
def cyclotomicComplex : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ
    {z : ℂ | ∃ n ∈ (Set.univ : Set ℕ), n ≠ 0 ∧ z ^ n = 1}

instance cyclotomicComplex_extension :
    IsCyclotomicExtension (Set.univ : Set ℕ) ℚ cyclotomicComplex :=
  IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot
    Set.univ ℚ ℂ (fun n _ hn => ⟨_, Complex.isPrimitiveRoot_exp n hn⟩)

def realCyclotomic : Subfield ℝ :=
  cyclotomicComplex.toSubfield.comap Complex.ofRealHom

theorem realCyclotomic_totallyReal (x : ℝ) (hx : x ∈ realCyclotomic) :
    TotallyRealElement x := by
  let E := cyclotomicComplex
  letI : IsGalois ℚ E :=
    IsCyclotomicExtension.isGalois (Set.univ : Set ℕ) ℚ E
  letI : IsMulCommutative (E ≃ₐ[ℚ] E) :=
    IsCyclotomicExtension.isMulCommutative (Set.univ : Set ℕ) ℚ E
  let a : E := ⟨(x : ℂ), hx⟩
  have ha : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have hmp : minpoly ℚ a = minpoly ℚ x := by
    calc
      minpoly ℚ a = minpoly ℚ (x : ℂ) :=
        (minpoly.algHom_eq E.val E.val.injective a).symm
      _ = minpoly ℚ x :=
        minpoly.algHom_eq (IsScalarTower.toAlgHom ℚ ℝ ℂ)
          (IsScalarTower.toAlgHom ℚ ℝ ℂ).injective x
  refine ⟨⟨minpoly ℚ x, hmp ▸ minpoly.ne_zero ha, minpoly.aeval ℚ x⟩, ?_⟩
  intro z hz
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
    (fun y : E => ⟨Algebra.IsIntegral.isIntegral y, IsAlgClosed.splits _⟩)
    (hmp.symm ▸ hz : aeval z (minpoly ℚ a) = 0)
  let σ : E ≃ₐ[ℚ] E := φ.restrictNormal' E
  let c : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ
  let τ : E ≃ₐ[ℚ] E := c.restrictNormal E
  have hσ : (σ a : ℂ) = z := by
    exact (φ.restrictNormal_commutes E a).trans hφ
  have hτ (y : E) : (τ y : ℂ) = (starRingEnd ℂ) (y : ℂ) :=
    c.restrictNormal_commutes E y
  have hfix : τ a = a := by
    apply Subtype.ext
    rw [hτ]
    exact Complex.conj_ofReal x
  have hcomm : τ (σ a) = σ (τ a) := by
    exact congrArg (fun f : E ≃ₐ[ℚ] E => f a) (mul_comm' τ σ)
  have hf : τ (σ a) = σ a := hcomm.trans (congrArg σ hfix)
  apply Complex.conj_eq_iff_im.mp
  rw [← hσ, ← hτ, hf]

theorem exp_rat_pi_mem (q : ℚ) :
    Complex.exp ((q : ℂ) * (Real.pi : ℂ) * Complex.I) ∈ cyclotomicComplex := by
  apply IntermediateField.subset_adjoin
  have h := (Complex.isPrimitiveRoot_exp_rat (q / 2)).pow_eq_one
  refine ⟨(q / 2).den, Set.mem_univ _, (q / 2).den_nz, ?_⟩
  have he : (q : ℂ) * (Real.pi : ℂ) * Complex.I =
      2 * (Real.pi : ℂ) * Complex.I * ((q / 2 : ℚ) : ℂ) := by
    push_cast
    ring
  rw [he]
  exact h

theorem cos_rat_pi_mem (q : ℚ) :
    Real.cos ((q : ℝ) * Real.pi) ∈ realCyclotomic := by
  change (Real.cos ((q : ℝ) * Real.pi) : ℂ) ∈ cyclotomicComplex
  rw [Complex.ofReal_cos]
  push_cast
  unfold Complex.cos
  have h := exp_rat_pi_mem q
  have h' := exp_rat_pi_mem (-q)
  push_cast at h'
  exact cyclotomicComplex.div_mem
    (cyclotomicComplex.add_mem h (by convert h' using 2; ring))
    (by norm_num)

theorem sin_rat_pi_mem (q : ℚ) :
    Real.sin ((q : ℝ) * Real.pi) ∈ realCyclotomic := by
  have h := cos_rat_pi_mem (1 / 2 - q)
  push_cast at h
  rw [show (1 / 2 - (q : ℝ)) * Real.pi = Real.pi / 2 - (q : ℝ) * Real.pi by ring,
    Real.cos_pi_div_two_sub] at h
  exact h

theorem sqrt_three_mem_realCyclotomic : Real.sqrt 3 ∈ realCyclotomic := by
  have h := cos_rat_pi_mem (1 / 6)
  norm_num at h
  rw [show (1 / 6 : ℝ) * Real.pi = Real.pi / 6 by ring, Real.cos_pi_div_six] at h
  have h' := realCyclotomic.mul_mem (show (2 : ℝ) ∈ realCyclotomic by norm_num) h
  rwa [show 2 * (Real.sqrt 3 / 2) = Real.sqrt 3 by ring] at h'

theorem unitSquareSide_not_mem_realCyclotomic : UnitSquareSide ∉ realCyclotomic :=
  unitSquareSide_not_mem realCyclotomic realCyclotomic_totallyReal

end CurvedDudeney.Zeta
