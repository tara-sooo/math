import RandomPascal.Geometry

/-!
# Finite sign cells and their active constraints

On a normalized sign cell, every extreme point has no nonzero tangent
direction annihilating its active normals and the mass functional.
This is the perturbation step of the extreme-ray completeness argument.
-/

open Set
noncomputable section
namespace RandomPascal

abbrev R4 := Fin 4 → ℝ

def mass4 (x : R4) : ℝ := x 0+x 1+x 2+x 3

def signCell (ns : List R4) : Set R4 :=
  {x | mass4 x = 1 ∧ ∀ u ∈ ns, 0 ≤ dot4 u x}

theorem dot4_add (u x y : R4) :
    dot4 u (x+y) = dot4 u x+dot4 u y := by
  simp [dot4, Pi.add_apply] <;> ring

theorem dot4_sub (u x y : R4) :
    dot4 u (x-y) = dot4 u x-dot4 u y := by
  simp [dot4, Pi.sub_apply] <;> ring

theorem dot4_smul (u x : R4) (t : ℝ) :
    dot4 u (t • x) = t*dot4 u x := by
  simp [dot4, Pi.smul_apply, smul_eq_mul] <;> ring

theorem mass4_add (x y : R4) : mass4 (x+y) = mass4 x+mass4 y := by
  simp [mass4, Pi.add_apply] <;> ring

theorem mass4_sub (x y : R4) : mass4 (x-y) = mass4 x-mass4 y := by
  simp [mass4, Pi.sub_apply] <;> ring

theorem mass4_smul (x : R4) (t : ℝ) : mass4 (t • x) = t*mass4 x := by
  simp [mass4, Pi.smul_apply, smul_eq_mul] <;> ring

theorem continuous_dot4 (u : R4) : Continuous (dot4 u) := by
  unfold dot4
  fun_prop

theorem continuous_mass4 : Continuous mass4 := by
  unfold mass4
  fun_prop

theorem signCell_closed (ns : List R4) : IsClosed (signCell ns) := by
  have e : signCell ns = {x | mass4 x = 1} ∩
      ⋂ u : R4, ⋂ (_ : u ∈ ns), {x | 0 ≤ dot4 u x} := by
    ext x
    simp [signCell]
  rw [e]
  exact (isClosed_eq continuous_mass4 continuous_const).inter
    (isClosed_iInter fun u => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_dot4 u))

theorem signCell_convex (ns : List R4) : Convex ℝ (signCell ns) := by
  intro x hx y hy a b ha hb hab
  change mass4 x = 1 ∧ _ at hx
  change mass4 y = 1 ∧ _ at hy
  change mass4 (a • x+b • y) = 1 ∧ _
  constructor
  · rw [mass4_add, mass4_smul, mass4_smul, hx.1, hy.1]
    simpa using hab
  · intro u hu
    rw [dot4_add, dot4_smul, dot4_smul]
    exact add_nonneg (mul_nonneg ha (hx.2 u hu)) (mul_nonneg hb (hy.2 u hu))

/-- Compactness once the sign cell includes coordinate nonnegativity. -/
theorem signCell_compact (ns : List R4)
    (hn : ∀ x ∈ signCell ns, ∀ i, 0 ≤ x i) :
    IsCompact (signCell ns) := by
  apply IsCompact.of_isClosed_subset (s := Set.Icc (0 : R4) 1) isCompact_Icc
    (signCell_closed ns)
  intro x hx
  refine ⟨hn x hx, ?_⟩
  intro i
  have hm : mass4 x = 1 := hx.1
  unfold mass4 at hm
  fin_cases i
  · change x 0 ≤ 1
    linarith [hn x hx 1, hn x hx 2, hn x hx 3]
  · change x 1 ≤ 1
    linarith [hn x hx 0, hn x hx 2, hn x hx 3]
  · change x 2 ≤ 1
    linarith [hn x hx 0, hn x hx 1, hn x hx 3]
  · change x 3 ≤ 1
    linarith [hn x hx 0, hn x hx 1, hn x hx 2]

/-- Finiteness gives a single positive step size small enough for every
inactive inequality. Active inequalities are preserved exactly. -/
theorem exists_safe_step (ns : List R4) (x v : R4)
    (hx : ∀ u ∈ ns, 0 ≤ dot4 u x)
    (hv : ∀ u ∈ ns, dot4 u x = 0 → dot4 u v = 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ u ∈ ns, |t*dot4 u v| ≤ dot4 u x := by
  induction ns with
  | nil => exact ⟨1, by norm_num, by simp⟩
  | cons u us ih =>
    have hx0 := hx u (by simp)
    have hv0 := hv u (by simp)
    obtain ⟨t, ht, hts⟩ := ih
      (fun w hw => hx w (by simp [hw]))
      (fun w hw => hv w (by simp [hw]))
    have hsmall : ∃ s : ℝ, 0 < s ∧ |s*dot4 u v| ≤ dot4 u x := by
      by_cases h : dot4 u x = 0
      · exact ⟨1, by norm_num, by rw [hv0 h, mul_zero, abs_zero, h]⟩
      · have hp : 0 < dot4 u x := lt_of_le_of_ne hx0 (Ne.symm h)
        let s := dot4 u x / (|dot4 u v|+1)
        have hd : 0 < |dot4 u v|+1 := by positivity
        have hs : 0 < s := div_pos hp hd
        refine ⟨s, hs, ?_⟩
        rw [abs_mul, abs_of_pos hs]
        have he : s*(|dot4 u v|+1) = dot4 u x := by
          dsimp [s]
          exact div_mul_cancel₀ _ (ne_of_gt hd)
        linarith
    obtain ⟨s, hs, hsu⟩ := hsmall
    refine ⟨min s t, lt_min hs ht, ?_⟩
    intro w hw
    have hm : 0 ≤ min s t := (lt_min hs ht).le
    rcases List.mem_cons.mp hw with rfl | hw
    · rw [abs_mul, abs_of_nonneg hm]
      exact (mul_le_mul_of_nonneg_right (min_le_left s t) (abs_nonneg _)).trans
        (by simpa [abs_mul, abs_of_pos hs] using hsu)
    · rw [abs_mul, abs_of_nonneg hm]
      exact (mul_le_mul_of_nonneg_right (min_le_right s t) (abs_nonneg _)).trans
        (by simpa [abs_mul, abs_of_pos ht] using hts w hw)

/-- An extreme point has no nonzero direction preserving its active
constraints and its unit mass. This is independent of the certificate. -/
theorem extreme_active_tangent_zero (ns : List R4) (x v : R4)
    (hx : x ∈ (signCell ns).extremePoints ℝ)
    (hm : mass4 v = 0)
    (hv : ∀ u ∈ ns, dot4 u x = 0 → dot4 u v = 0) :
    v = 0 := by
  have h := mem_extremePoints.mp hx
  have hx' : mass4 x = 1 ∧ ∀ u ∈ ns, 0 ≤ dot4 u x := h.1
  obtain ⟨t, ht, ht'⟩ := exists_safe_step ns x v hx'.2 hv
  have hplus : x+t • v ∈ signCell ns := by
    constructor
    · rw [mass4_add, mass4_smul, hx'.1, hm, mul_zero, add_zero]
    · intro u hu
      rw [dot4_add, dot4_smul]
      have H := (abs_le.mp (ht' u hu)).1
      linarith
  have hminus : x-t • v ∈ signCell ns := by
    constructor
    · rw [mass4_sub, mass4_smul, hx'.1, hm, mul_zero, sub_zero]
    · intro u hu
      rw [dot4_sub, dot4_smul]
      have H := (abs_le.mp (ht' u hu)).2
      linarith
  have hseg : x ∈ openSegment ℝ (x+t • v) (x-t • v) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  have he := (h.2 _ hplus _ hminus hseg).1
  have hz : t • v = 0 := add_left_cancel (show x+t • v = x+0 by simpa using he)
  ext i
  have hi := congrFun hz i
  change t*v i = 0 at hi
  exact (mul_eq_zero.mp hi).resolve_left (ne_of_gt ht)

/-- Sign-cell linear inequalities can be certified at extreme points. -/
theorem signCell_bound_of_extremes (ns : List R4) (u : R4) (b : ℝ)
    (hn : ∀ x ∈ signCell ns, ∀ i, 0 ≤ x i)
    (he : ∀ x ∈ (signCell ns).extremePoints ℝ, b ≤ dot4 u x) :
    ∀ x ∈ signCell ns, b ≤ dot4 u x := by
  apply compact_cell_subset_of_extreme (signCell ns) {x | b ≤ dot4 u x}
    (signCell_compact ns hn) (signCell_convex ns)
    (isClosed_le continuous_const (continuous_dot4 u))
  · intro x hx y hy a c ha hc hac
    change b ≤ dot4 u x at hx
    change b ≤ dot4 u y at hy
    change b ≤ dot4 u (a • x+c • y)
    rw [dot4_add, dot4_smul, dot4_smul]
    have h1 := mul_le_mul_of_nonneg_left hx ha
    have h2 := mul_le_mul_of_nonneg_left hy hc
    nlinarith [congrArg (fun z : ℝ => z*b) hac]
  · exact he

end RandomPascal
