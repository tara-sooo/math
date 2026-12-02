import RandomPascal.Polyhedral

/-! At every extreme point of a unit-mass cell, three active normals
have a nonzero four-dimensional cross product with nonzero mass. -/

open Set
open scoped BigOperators
noncomputable section
namespace RandomPascal

def activeNormals (ns : List R4) (y : R4) : Set R4 :=
  {u | u ∈ ns ∧ dot4 u y = 0}

theorem dot4_one (v : R4) : dot4 (1 : R4) v = mass4 v := by
  simp [dot4, mass4]

/-- A family of normals with trivial common kernel spans the ambient space. -/
theorem span_top_of_trivial_annihilator (S : Set R4)
    (h : ∀ v : R4, (∀ u ∈ S, dot4 u v = 0) → v = 0) :
    Submodule.span ℝ S = ⊤ := by
  let f : Fin 4 → S → ℝ := fun i u => u.val i
  have hr : Set.range (fun u : S => fun i : Fin 4 => f i u) = S := by
    ext u
    constructor
    · rintro ⟨v, rfl⟩
      exact v.property
    · intro hu
      exact ⟨⟨u, hu⟩, rfl⟩
  have hi : LinearIndependent ℝ f := by
    apply Fintype.linearIndependent_iff.mpr
    intro v hv
    have hdot (u : R4) (hu : u ∈ S) : dot4 u v = 0 := by
      have H := congrFun hv (⟨u,hu⟩ : S)
      simp [f, Fin.sum_univ_succ, Pi.smul_apply, smul_eq_mul] at H
      unfold dot4
      linarith
    have hz := h v hdot
    intro i
    exact congrFun hz i
  rw [← hr]
  exact span_flip_eq_top_iff_linearIndependent.mpr hi

/-- The active normals together with the mass normal span the ambient space. -/
theorem active_span_top (ns : List R4) (y : R4)
    (hy : y ∈ (signCell ns).extremePoints ℝ) :
    Submodule.span ℝ (insert (1 : R4) (activeNormals ns y)) = ⊤ := by
  apply span_top_of_trivial_annihilator
  intro v hdot
  have hm : mass4 v = 0 := by
    rw [← dot4_one]
    exact hdot 1 (by simp)
  have ha : ∀ u ∈ ns, dot4 u y = 0 → dot4 u v = 0 := by
    intro u hu hz
    exact hdot u (Set.mem_insert_of_mem _ (show u ∈ activeNormals ns y from ⟨hu,hz⟩))
  exact extreme_active_tangent_zero ns y v hy hm ha

def massCross (a b c : R4) : ℝ := mass4 (realCross a b c)

private theorem span_vanish (S : Set R4) (f : R4 → ℝ)
    (hz : f 0 = 0) (ha : ∀ a b, f (a+b) = f a+f b)
    (hm : ∀ (t : ℝ) a, f (t • a) = t*f a)
    (h : ∀ a ∈ S, f a = 0) (x : R4) (hx : x ∈ Submodule.span ℝ S) :
    f x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact hz
  | add a b ha' hb' ih₁ ih₂ => rw [ha, ih₁, ih₂, add_zero]
  | smul t a ha' ih => rw [hm, ih, mul_zero]

/-- A spanning set cannot have every mass cross product zero. -/
theorem exists_massCross_of_span_top (S : Set R4)
    (hS : Submodule.span ℝ S = ⊤) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, massCross a b c ≠ 0 := by
  by_contra! h
  have extend₁ (a b : R4) (ha : a ∈ S) (hb : b ∈ S) (c : R4) :
      massCross a b c = 0 := by
    apply span_vanish S (massCross a b)
    · simp [massCross, mass4, realCross]
    · intro x y
      simp [massCross, mass4, realCross, Pi.add_apply] <;> ring
    · intro t x
      simp [massCross, mass4, realCross, Pi.smul_apply, smul_eq_mul] <;> ring
    · exact h a ha b hb
    · rw [hS]; exact Submodule.mem_top
  have extend₂ (a : R4) (ha : a ∈ S) (b c : R4) :
      massCross a b c = 0 := by
    apply span_vanish S (fun b => massCross a b c)
    · simp [massCross, mass4, realCross]
    · intro x y
      simp [massCross, mass4, realCross, Pi.add_apply] <;> ring
    · intro t x
      simp [massCross, mass4, realCross, Pi.smul_apply, smul_eq_mul] <;> ring
    · intro b hb
      exact extend₁ a b ha hb c
    · rw [hS]; exact Submodule.mem_top
  have extend₃ (a b c : R4) : massCross a b c = 0 := by
    apply span_vanish S (fun a => massCross a b c)
    · simp [massCross, mass4, realCross]
    · intro x y
      simp [massCross, mass4, realCross, Pi.add_apply] <;> ring
    · intro t x
      simp [massCross, mass4, realCross, Pi.smul_apply, smul_eq_mul] <;> ring
    · intro a ha
      exact extend₂ a ha b c
    · rw [hS]; exact Submodule.mem_top
  have H := extend₃ (![1,0,0,0]) (![0,1,0,0]) (![0,0,1,0])
  simp [massCross, mass4, realCross] at H
  <;> norm_num at H

theorem exists_active_triple (ns : List R4) (y : R4)
    (hy : y ∈ (signCell ns).extremePoints ℝ) :
    ∃ a ∈ activeNormals ns y, ∃ b ∈ activeNormals ns y,
      ∃ c ∈ activeNormals ns y, massCross a b c ≠ 0 := by
  obtain ⟨a,ha,b,hb,c,hc,hn⟩ :=
    exists_massCross_of_span_top _ (active_span_top ns y hy)
  have horth := cross_orthogonal a b c
  have ha' : a ∈ activeNormals ns y := by
    rcases Set.mem_insert_iff.mp ha with rfl | hm
    · exact False.elim (hn (by simpa [massCross, dot4_one] using horth.1))
    · exact hm
  have hb' : b ∈ activeNormals ns y := by
    rcases Set.mem_insert_iff.mp hb with h | hm
    · subst b
      exact False.elim (hn (by simpa [massCross, dot4_one] using horth.2.1))
    · exact hm
  have hc' : c ∈ activeNormals ns y := by
    rcases Set.mem_insert_iff.mp hc with h | hm
    · subst c
      exact False.elim (hn (by simpa [massCross, dot4_one] using horth.2.2))
    · exact hm
  exact ⟨a,ha',b,hb',c,hc',hn⟩

/-- Scalar triple products transform by the product of the three scales. -/
theorem massCross_smul (a b c : R4) (r s t : ℝ) :
    massCross (r • a) (s • b) (t • c) = r*s*t*massCross a b c := by
  simp [massCross, mass4, realCross, Pi.smul_apply, smul_eq_mul] <;> ring

theorem massCross_repeat₁ (a b : R4) : massCross a a b = 0 := by
  simp [massCross, mass4, realCross] <;> ring
theorem massCross_repeat₂ (a b : R4) : massCross a b a = 0 := by
  simp [massCross, mass4, realCross] <;> ring
theorem massCross_repeat₃ (a b : R4) : massCross a b b = 0 := by
  simp [massCross, mass4, realCross] <;> ring

/-- Cramer's identity, expanded in four coordinates. This avoids a
separate determinant/rank library dependency. -/
theorem cross_mass_identity (a b c y : R4)
    (ha : dot4 a y = 0) (hb : dot4 b y = 0) (hc : dot4 c y = 0) :
    massCross a b c • y = mass4 y • realCross a b c := by
  funext i
  fin_cases i
  · change massCross a b c * y 0 = mass4 y * realCross a b c 0
    have H : massCross a b c * y 0 - mass4 y * realCross a b c 0 =
        -((b 1)*((c 2)*1 - (c 3)*1) - (b 2)*((c 1)*1 - (c 3)*1) + (b 3)*((c 1)*1 - (c 2)*1)) * dot4 a y + ((a 1)*((c 2)*1 - (c 3)*1) - (a 2)*((c 1)*1 - (c 3)*1) + (a 3)*((c 1)*1 - (c 2)*1)) * dot4 b y + -((a 1)*((b 2)*1 - (b 3)*1) - (a 2)*((b 1)*1 - (b 3)*1) + (a 3)*((b 1)*1 - (b 2)*1)) * dot4 c y := by
      simp [massCross, mass4, realCross, dot4] <;> ring
    rw [ha,hb,hc] at H
    linarith
  · change massCross a b c * y 1 = mass4 y * realCross a b c 1
    have H : massCross a b c * y 1 - mass4 y * realCross a b c 1 =
        ((b 0)*((c 2)*1 - (c 3)*1) - (b 2)*((c 0)*1 - (c 3)*1) + (b 3)*((c 0)*1 - (c 2)*1)) * dot4 a y + -((a 0)*((c 2)*1 - (c 3)*1) - (a 2)*((c 0)*1 - (c 3)*1) + (a 3)*((c 0)*1 - (c 2)*1)) * dot4 b y + ((a 0)*((b 2)*1 - (b 3)*1) - (a 2)*((b 0)*1 - (b 3)*1) + (a 3)*((b 0)*1 - (b 2)*1)) * dot4 c y := by
      simp [massCross, mass4, realCross, dot4] <;> ring
    rw [ha,hb,hc] at H
    linarith
  · change massCross a b c * y 2 = mass4 y * realCross a b c 2
    have H : massCross a b c * y 2 - mass4 y * realCross a b c 2 =
        -((b 0)*((c 1)*1 - (c 3)*1) - (b 1)*((c 0)*1 - (c 3)*1) + (b 3)*((c 0)*1 - (c 1)*1)) * dot4 a y + ((a 0)*((c 1)*1 - (c 3)*1) - (a 1)*((c 0)*1 - (c 3)*1) + (a 3)*((c 0)*1 - (c 1)*1)) * dot4 b y + -((a 0)*((b 1)*1 - (b 3)*1) - (a 1)*((b 0)*1 - (b 3)*1) + (a 3)*((b 0)*1 - (b 1)*1)) * dot4 c y := by
      simp [massCross, mass4, realCross, dot4] <;> ring
    rw [ha,hb,hc] at H
    linarith
  · change massCross a b c * y 3 = mass4 y * realCross a b c 3
    have H : massCross a b c * y 3 - mass4 y * realCross a b c 3 =
        ((b 0)*((c 1)*1 - (c 2)*1) - (b 1)*((c 0)*1 - (c 2)*1) + (b 2)*((c 0)*1 - (c 1)*1)) * dot4 a y + -((a 0)*((c 1)*1 - (c 2)*1) - (a 1)*((c 0)*1 - (c 2)*1) + (a 2)*((c 0)*1 - (c 1)*1)) * dot4 b y + ((a 0)*((b 1)*1 - (b 2)*1) - (a 1)*((b 0)*1 - (b 2)*1) + (a 2)*((b 0)*1 - (b 1)*1)) * dot4 c y := by
      simp [massCross, mass4, realCross, dot4] <;> ring
    rw [ha,hb,hc] at H
    linarith

theorem massCross_swap₁ (a b c : R4) :
    massCross b a c = -massCross a b c := by
  simp [massCross,mass4,realCross] <;> ring

theorem massCross_swap₂ (a b c : R4) :
    massCross a c b = -massCross a b c := by
  simp [massCross,mass4,realCross] <;> ring

end RandomPascal
