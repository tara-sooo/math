import Mathlib

/-! Round 9: exact terminal obstructions for the two flat-free octagon
signatures A32.1. The ED endpoint transport and A39 forced-return
lemma remain geometric inputs, not new axioms. -/
namespace DudeneyReflections.E.Round9

theorem octagon_square_side_gt_two (a : ℝ) (ha : 0<a)
    (h : a^2=2+2*Real.sqrt 2) : 2<a := by
  have hs : Real.sqrt 2 ^ 2=2 := Real.sq_sqrt (by norm_num)
  have hn : 0≤Real.sqrt 2 := Real.sqrt_nonneg _
  have hroot : 1 < Real.sqrt 2 := by
    by_contra! hle
    have hh := mul_nonneg (sub_nonneg.mpr hle) (show 0≤1+Real.sqrt 2 by linarith)
    nlinarith
  by_contra! hb
  have hp := mul_nonneg (sub_nonneg.mpr hb) (show 0≤2+a by linarith)
  nlinarith

/-- Whole square sides have already paired and been removed.
If the two proper terminals on one side have total length >2,
some terminal there cannot have any source mate (source side length 1).
No limit on the number of ordinary ED steps. -/
theorem proper_side_requires_square_pair {P S : Type*}
    (mate : P ⊕ S → P ⊕ S) (len : P ⊕ S → ℝ)
    (hp : ∀ p, len (.inl p)≤1)
    (hm : ∀ u, len (mate u)=len u)
    (i j : S) (hside : 2<len (.inr i)+len (.inr j)) :
    ∃ u v : S, (u=i ∨ u=j) ∧ mate (.inr u)=.inr v := by
  have h : 1<len (.inr i) ∨ 1<len (.inr j) := by
    by_contra! hh
    linarith [hh.1,hh.2]
  rcases h with hi|hj
  · cases he : mate (.inr i) with
    | inl p =>
      have h' := hm (.inr i)
      rw [he] at h'
      linarith [hp p]
    | inr v => exact ⟨i,v,Or.inl rfl,he⟩
  · cases he : mate (.inr j) with
    | inl p =>
      have h' := hm (.inr j)
      rw [he] at h'
      linarith [hp p]
    | inr v => exact ⟨j,v,Or.inr rfl,he⟩

/-- H+A+B: two open-side roots are in distinct A and B components;
both rooted sides join H to B. Their four endpoint-color pairs are
HA, AB, BB, BH, all different. Use Finsets for unordered colors
(the equal-endpoint BB pair is represented by the singleton). -/
def habColor (i : Fin 4) : Finset (Fin 3) :=
  ![{0,1},{1,2},{2},{0,2}] i

theorem hab_color_injective : Function.Injective habColor := by decide

theorem octagon_hab_flat_free_impossible {P : Type*}
    (mate : P ⊕ Fin 4 → P ⊕ Fin 4)
    (len : P ⊕ Fin 4 → ℝ) (col : P ⊕ Fin 4 → Finset (Fin 3))
    (hp : ∀ p, len (.inl p)≤1)
    (hm : ∀ u, len (mate u)=len u) (hcol : ∀ u,col (mate u)=col u)
    (hfix : ∀ u,mate u≠u)
    (hs : ∀ i,col (.inr i)=habColor i)
    (hside : 2<len (.inr 0)+len (.inr 1)) : False := by
  obtain ⟨u,v,_,hv⟩ := proper_side_requires_square_pair mate len hp hm 0 1 hside
  have hc := hcol (.inr u)
  simp only [hv,hs] at hc
  have he := hab_color_injective hc
  exact hfix (.inr u) (he ▸ hv)

/-- 2A+2C: proper square terminal colors contain exactly one of the
two A root colors. A same-color square mate must be on the same
rooted side. The forced-return lemma A39 excludes that mate because
the root component is a tree. This theorem consumes that exact
geometric premise, not an assumed blanket prohibition of matches. -/
theorem octagon_aacc_flat_free_impossible {P S C R : Type*}
    (mate : P ⊕ S → P ⊕ S) (len : P ⊕ S → ℝ)
    (col : P ⊕ S → C) (root : S → R)
    (hp : ∀ p, len (.inl p)≤1)
    (hm : ∀ u,len (mate u)=len u)
    (hcol : ∀ u,col (mate u)=col u)
    (hroot : ∀ u v,col (.inr u)=col (.inr v) → root u=root v)
    (hreturn : ∀ u v,root u=root v → mate (.inr u)≠.inr v)
    (i j : S) (hside : 2<len (.inr i)+len (.inr j)) : False := by
  obtain ⟨u,v,_,hv⟩ := proper_side_requires_square_pair mate len hp hm i j hside
  have hc := hcol (.inr u)
  rw [hv] at hc
  exact hreturn u v (hroot u v hc.symm) hv

#print axioms octagon_square_side_gt_two
#print axioms proper_side_requires_square_pair
#print axioms hab_color_injective
#print axioms octagon_hab_flat_free_impossible
#print axioms octagon_aacc_flat_free_impossible
end DudeneyReflections.E.Round9
