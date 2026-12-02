import Mathlib

/-!
# MathOverflow 360654: finite-codimensional almost complements

Original question: https://mathoverflow.net/questions/360654
Left to Solve: https://lefttosolve.com/p/mo-360654

A finite collection of norm-one-or-smaller functionals norms the unit sphere
of a finite-dimensional subspace up to the desired factor. The kernel of the
associated map into a finite product of the scalar field is the required
finite-codimensional subspace.

The auxiliary theorem does not require completeness or infinite dimension.
The final theorem has the exact quantifiers and hypotheses of the registered
Lean target. No proof from a conjecture declaration is used.
-/

namespace MO360654

open Set
open Metric

theorem almostComplement
    (𝕜 : Type*) [RCLike 𝕜]
    (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (U : Submodule 𝕜 X) [FiniteDimensional 𝕜 U]
    (ε : ℝ) (hε : 0 < ε) :
    ∃ V : Submodule 𝕜 X, FiniteDimensional 𝕜 (X ⧸ V) ∧ U ⊓ V = ⊥ ∧
      ∀ u ∈ U, ∀ v ∈ V, ‖u‖ ≤ (1 + ε) * ‖u + v‖ := by
  classical
  letI : ProperSpace U := FiniteDimensional.proper 𝕜 U
  let D := {f : X →L[𝕜] 𝕜 // ‖f‖ ≤ 1}
  let O : D → Set U := fun f => {w | 1 < (1 + ε) * ‖f.val (w : X)‖}
  have hO : ∀ f, IsOpen (O f) := by
    intro f
    change IsOpen {w : U | 1 < (1 + ε) * ‖f.val (w : X)‖}
    exact isOpen_lt continuous_const
      (continuous_const.mul ((f.val.continuous.comp continuous_subtype_val).norm))
  have hcover : sphere (0 : U) 1 ⊆ ⋃ f, O f := by
    intro w hw
    have hw' : ‖(w : X)‖ = 1 := by
      change ‖w‖ = 1
      simpa [Metric.mem_sphere, dist_eq_norm] using hw
    obtain ⟨f, hf, hfw⟩ := exists_dual_vector'' 𝕜 (w : X)
    refine Set.mem_iUnion.mpr ⟨⟨f, hf⟩, ?_⟩
    change 1 < (1 + ε) * ‖f (w : X)‖
    have hnorm : ‖f (w : X)‖ = 1 := by
      rw [hfw, hw']
      simp
    rw [hnorm, mul_one]
    linarith
  obtain ⟨t, ht⟩ := (isCompact_sphere (0 : U) 1).elim_finite_subcover O hO hcover
  let T : X →ₗ[𝕜] (t → 𝕜) := LinearMap.pi fun f : t => f.val.val.toLinearMap
  let V : Submodule 𝕜 X := LinearMap.ker T
  have hfin : FiniteDimensional 𝕜 (X ⧸ V) := by
    change FiniteDimensional 𝕜 (X ⧸ LinearMap.ker T)
    exact FiniteDimensional.of_injective T.quotKerEquivRange.toLinearMap
      T.quotKerEquivRange.injective
  have hineq : ∀ u ∈ U, ∀ v ∈ V, ‖u‖ ≤ (1 + ε) * ‖u + v‖ := by
    intro u hu v hv
    by_cases hu0 : u = 0
    · subst u
      simp only [norm_zero, zero_add]
      positivity
    let a : 𝕜 := (‖u‖ : 𝕜)
    have ha_norm : ‖a‖ = ‖u‖ := by
      simp [a, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg u)]
    have ha : a ≠ 0 := by
      intro h
      rw [h, norm_zero] at ha_norm
      exact hu0 (norm_eq_zero.mp ha_norm.symm)
    let w : U := a⁻¹ • (⟨u, hu⟩ : U)
    have hw : ‖w‖ = 1 := by
      change ‖a⁻¹ • (⟨u, hu⟩ : U)‖ = 1
      rw [norm_smul, norm_inv, ha_norm]
      change ‖u‖⁻¹ * ‖u‖ = 1
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)
    have hws : w ∈ sphere (0 : U) 1 := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hw
    obtain ⟨f, hft, hf⟩ := Set.mem_iUnion₂.mp (ht hws)
    change 1 < (1 + ε) * ‖f.val (w : X)‖ at hf
    have hv' : T v = 0 := LinearMap.mem_ker.mp hv
    have hz : f.val v = 0 := congrFun hv' (⟨f, hft⟩ : t)
    have hs : a • (w : X) = u := by
      change a • (a⁻¹ • u) = u
      rw [smul_smul, mul_inv_cancel₀ ha, one_smul]
    have hfu : ‖f.val u‖ = ‖u‖ * ‖f.val (w : X)‖ := by
      calc
        ‖f.val u‖ = ‖f.val (a • (w : X))‖ := by rw [hs]
        _ = ‖u‖ * ‖f.val (w : X)‖ := by rw [map_smul, norm_smul, ha_norm]
    have hb : ‖f.val u‖ ≤ ‖u + v‖ := by
      calc
        ‖f.val u‖ = ‖f.val (u + v)‖ := by rw [map_add, hz, add_zero]
        _ ≤ ‖f.val‖ * ‖u + v‖ := f.val.le_opNorm _
        _ ≤ ‖u + v‖ := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right f.property (norm_nonneg (u + v))
    calc
      ‖u‖ = ‖u‖ * 1 := by ring
      _ ≤ ‖u‖ * ((1 + ε) * ‖f.val (w : X)‖) :=
        mul_le_mul_of_nonneg_left hf.le (norm_nonneg u)
      _ = (1 + ε) * ‖f.val u‖ := by rw [hfu]; ring
      _ ≤ (1 + ε) * ‖u + v‖ := mul_le_mul_of_nonneg_left hb (by positivity)
  have hdisj : U ⊓ V = ⊥ := by
    apply le_antisymm _ bot_le
    intro u hu
    obtain ⟨huU, huV⟩ := Submodule.mem_inf.mp hu
    have h := hineq u huU (-u) (V.neg_mem huV)
    have hzero : ‖u‖ ≤ 0 := by simpa using h
    exact Submodule.mem_bot.mpr (norm_eq_zero.mp (le_antisymm hzero (norm_nonneg u)))
  exact ⟨V, hfin, hdisj, hineq⟩

/-- The exact registered Left to Solve target (without importing its conjecture). -/
theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
      [CompleteSpace X], ¬ FiniteDimensional 𝕜 X →
      ∀ (U : Submodule 𝕜 X), FiniteDimensional 𝕜 U → ∀ ε : ℝ, 0 < ε →
        ∃ V : Submodule 𝕜 X, FiniteDimensional 𝕜 (X ⧸ V) ∧ U ⊓ V = ⊥ ∧
          ∀ u ∈ U, ∀ v ∈ V, ‖u‖ ≤ (1 + ε) * ‖u + v‖ := by
  intro 𝕜 _ X _ _ _ _ U hU ε hε
  letI : FiniteDimensional 𝕜 U := hU
  exact almostComplement 𝕜 X U ε hε

#print axioms MO360654.almostComplement
#print axioms MO360654.main

end MO360654
