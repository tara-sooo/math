import CurvedDudeney.Zeta.Field
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.EnumerationFree
open scoped BigOperators Matrix Classical

/-- Finite-dimensional exactness from injectivity, surjectivity,
zero composite and the dimension identity. No geometric hypothesis. -/
theorem finite_vector_completeness
    {K U V W : Type} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K U] [FiniteDimensional K V] [FiniteDimensional K W]
    (d0 : U →ₗ[K] V) (d1 : V →ₗ[K] W)
    (hi : Function.Injective d0) (hs : Function.Surjective d1)
    (hz : d1.comp d0 = 0)
    (hd : Module.finrank K U + Module.finrank K W = Module.finrank K V) :
    LinearMap.range d0 = LinearMap.ker d1 := by
  have hle : LinearMap.range d0 ≤ LinearMap.ker d1 := by
    rintro v ⟨u,rfl⟩
    change d1 (d0 u) = 0
    exact congrArg (fun f : U →ₗ[K] W => f u) hz
  have h0 := d0.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr hi, Submodule.finrank_bot, add_zero] at h0
  have h1 := d1.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, Submodule.finrank_top] at h1
  exact Submodule.eq_of_le_of_finrank_le hle (by omega)

/-- Independence of 1 and an external scalar, over the given subfield. -/
theorem separate_scalar (K : Subfield ℝ) (a : ℝ) (ha : a ∉ K)
    (u v : K) (h : (u : ℝ) + a * (v : ℝ) = 0) : u = 0 ∧ v = 0 := by
  by_cases hv : v = 0
  · subst v
    constructor
    · apply Subtype.ext
      simpa using h
    · rfl
  · have hv' : (v : ℝ) ≠ 0 := fun he => hv (Subtype.ext he)
    have he : a = -(u : ℝ) / (v : ℝ) := by
      apply (eq_div_iff hv').2
      linarith only [h]
    exfalso
    apply ha
    rw [he]
    exact K.div_mem (K.neg_mem u.property) v.property

def realVector {K : Subfield ℝ} {n : Type} (x : n → K) : n → ℝ :=
  fun i => (x i : ℝ)

def realMatrix {K : Subfield ℝ} {m n : Type} (M : Matrix m n K) : Matrix m n ℝ :=
  fun i j => (M i j : ℝ)

theorem real_dot {K : Subfield ℝ} {n : Type} [Fintype n] (x y : n → K) :
    (↑(x ⬝ᵥ y) : ℝ) = realVector x ⬝ᵥ realVector y := by
  change (↑(∑ i : n, x i * y i) : ℝ) = ∑ i : n, (x i : ℝ)*(y i : ℝ)
  norm_cast

/-- Finite system coefficient separation, by finite left-nullspace
duality. No linear functional on the entire real vector space. -/
theorem separate_finite_system {m n : Type} [Fintype m] [Fintype n]
    (K : Subfield ℝ) (a : ℝ) (ha : a ∉ K)
    (M : Matrix m n K) (b0 b1 : m → K) (x : n → ℝ)
    (h : realMatrix M *ᵥ x = fun i => (b0 i : ℝ)+a*(b1 i : ℝ)) :
    (∃ x0 : n → K, M *ᵥ x0 = b0) ∧
    (∃ x1 : n → K, M *ᵥ x1 = b1) := by
  classical
  let W := LinearMap.range M.mulVecLin
  have hann (φ : Module.Dual K (m → K)) (hφ : φ ∈ W.dualAnnihilator) :
      φ b0 = 0 ∧ φ b1 = 0 := by
    obtain ⟨y,hy⟩ := (dotProductEquiv K m).surjective φ
    have hnull : y ᵥ* M = 0 := by
      funext j
      have hz := (Submodule.mem_dualAnnihilator φ).mp hφ
        (M.mulVecLin (Pi.single j 1)) ⟨Pi.single j 1,rfl⟩
      rw [← hy] at hz
      change y ⬝ᵥ (M *ᵥ Pi.single j 1) = 0 at hz
      rw [Matrix.dotProduct_mulVec,dotProduct_single_one] at hz
      exact hz
    have hnullR : realVector y ᵥ* realMatrix M = 0 := by
      funext j
      have he := congrArg (fun v : n → K => (v j : ℝ)) hnull
      change (↑(y ⬝ᵥ fun i => M i j) : ℝ) = 0 at he
      rw [real_dot] at he
      exact he
    have he : realVector y ⬝ᵥ (realMatrix M *ᵥ x) = 0 := by
      rw [Matrix.dotProduct_mulVec,hnullR]
      simp
    rw [h] at he
    have hsep : (↑(y ⬝ᵥ b0) : ℝ) + a * (↑(y ⬝ᵥ b1) : ℝ) = 0 := by
      rw [real_dot,real_dot]
      calc
        _ = realVector y ⬝ᵥ (fun i => (b0 i : ℝ)+a*(b1 i : ℝ)) := by
          simp only [dotProduct,realVector,Finset.mul_sum,← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = 0 := he
    have hzero := separate_scalar K a ha _ _ hsep
    rw [← hy]
    exact hzero
  have hb0 : b0 ∈ W :=
    (Submodule.forall_mem_dualAnnihilator_apply_eq_zero_iff W b0).mp
      (fun φ hφ => (hann φ hφ).1)
  have hb1 : b1 ∈ W :=
    (Submodule.forall_mem_dualAnnihilator_apply_eq_zero_iff W b1).mp
      (fun φ hφ => (hann φ hφ).2)
  exact ⟨hb0,hb1⟩

/-- The scale exclusion is inherited from the verified Eisenstein and
total reality argument; this theorem does not use the old projection. -/
theorem scale_not_totally_real_field (K : Subfield ℝ)
    (hK : ∀ x ∈ K, Zeta.TotallyRealElement x) :
    equalAreaSide ∉ K := fun h => Zeta.equalAreaSide_not_totallyReal (hK _ h)

theorem scale_not_realCyclotomic : equalAreaSide ∉ Zeta.realCyclotomic :=
  scale_not_totally_real_field Zeta.realCyclotomic Zeta.realCyclotomic_totallyReal

/-- A generic determinant identity in finite coordinate variables. -/
def coordDet (p q : ℝ × ℝ) : ℝ := p.1*q.2-p.2*q.1

theorem coordDet_reverse (p q : ℝ × ℝ) : coordDet q p = -coordDet p q := by
  unfold coordDet
  ring

theorem coordDet_collinear (u v : ℝ × ℝ) (s t : ℝ) :
    coordDet (u.1+s*v.1,u.2+s*v.2) (u.1+t*v.1,u.2+t*v.2) =
      (t-s)*coordDet u v := by
  unfold coordDet
  ring

/-- Signed steps, even zero steps, telescope on a full side. -/
theorem side_det_telescope (u v : ℝ × ℝ) (p q r : ℝ) :
    coordDet (u.1+p*v.1,u.2+p*v.2) (u.1+q*v.1,u.2+q*v.2) +
      coordDet (u.1+q*v.1,u.2+q*v.2) (u.1+r*v.1,u.2+r*v.2) =
    coordDet (u.1+p*v.1,u.2+p*v.2) (u.1+r*v.1,u.2+r*v.2) := by
  simp only [coordDet_collinear]
  ring

end CurvedDudeney.EnumerationFree
