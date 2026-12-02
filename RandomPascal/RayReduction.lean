import RandomPascal.IntegerBridge
import RandomPascal.SignLinearity

/-!
# Reduction of the local inequality to a finite ray check

This module states the outstanding coverage property explicitly. It does
not assume that the existing cross-product enumerator has been proved
complete. Subject to that property and the Boolean acceptance of the
array, the local real inequality follows.
-/

open Set
noncomputable section
namespace RandomPascal

def cone (ns : List R4) : Set R4 :=
  {x | ∀ u ∈ ns, 0 ≤ dot4 u x}

def signedNormal (x : R4) (v : V4) : R4 :=
  if 0 ≤ dot4 (realV4 v) x then realV4 v else -realV4 v

def signedNormals (c : Certificate) (x : R4) : List R4 :=
  (rawPlanes c).map (signedNormal x)

theorem dot4_neg_left (u x : R4) : dot4 (-u) x = -dot4 u x := by
  simp [dot4, Pi.neg_apply] <;> ring

theorem mem_signedCone (c : Certificate) (x : R4) :
    x ∈ cone (signedNormals c x) := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  unfold signedNormal
  split_ifs with h
  · exact h
  · rw [dot4_neg_left]
    linarith

theorem signedCone_stable (c : Certificate) (x : R4) :
    RawStable c (cone (signedNormals c x)) := by
  intro v hv
  have hm : signedNormal x v ∈ signedNormals c x := List.mem_map.mpr ⟨v,hv,rfl⟩
  by_cases h : 0 ≤ dot4 (realV4 v) x
  · left
    intro y hy
    have H := hy _ hm
    simpa [signedNormal, h] using H
  · right
    intro y hy
    have H := hy _ hm
    simp only [signedNormal, if_neg h, dot4_neg_left] at H
    linarith

theorem signCell_subset_cone (ns : List R4) :
    signCell ns ⊆ cone ns := fun _ hx => hx.2

theorem signedCone_nonneg (c : Certificate) (x : R4)
    (hx : ∀ i, 0 ≤ x i) (y : R4)
    (hy : y ∈ cone (signedNormals c x)) :
    ∀ i, 0 ≤ y i := by
  have aux (v : V4) (hv : v ∈ rawPlanes c) (h : 0 ≤ dot4 (realV4 v) x) :
      0 ≤ dot4 (realV4 v) y := by
    have H := hy (signedNormal x v) (List.mem_map.mpr ⟨v,hv,rfl⟩)
    simpa [signedNormal, h] using H
  intro i
  fin_cases i
  · have H := aux ⟨1,0,0,0⟩ (by simp [rawPlanes])
      (by simpa [realV4, dot4] using hx 0)
    simpa [realV4, dot4] using H
  · have H := aux ⟨0,1,0,0⟩ (by simp [rawPlanes])
      (by simpa [realV4, dot4] using hx 1)
    simpa [realV4, dot4] using H
  · have H := aux ⟨0,0,1,0⟩ (by simp [rawPlanes])
      (by simpa [realV4, dot4] using hx 2)
    simpa [realV4, dot4] using H
  · have H := aux ⟨0,0,0,1⟩ (by simp [rawPlanes])
      (by simpa [realV4, dot4] using hx 3)
    simpa [realV4, dot4] using H

theorem cone_smul (ns : List R4) (x : R4) (t : ℝ)
    (hx : x ∈ cone ns) (ht : 0 ≤ t) : t • x ∈ cone ns := by
  intro u hu
  rw [dot4_smul]
  exact mul_nonneg ht (hx u hu)

theorem cone_of_pos_smul (ns : List R4) (x : R4) (t : ℝ)
    (hx : t • x ∈ cone ns) (ht : 0 < t) : x ∈ cone ns := by
  intro u hu
  have H := hx u hu
  rw [dot4_smul] at H
  by_contra h
  have hn := mul_neg_of_pos_of_neg ht (lt_of_not_ge h)
  linarith

theorem mass_realV4 (r : V4) :
    mass4 (realV4 r) = (r.a : ℝ)+r.b+r.c+r.d := by
  simp [mass4, realV4]

/-- The sole remaining geometric coverage condition for a concrete array.
Every extreme point of each nonnegative normalized cell is a positive
multiple of some enumerated integer ray. -/
def ExtremeCovered (c : Certificate) (rs : Array V4) : Prop :=
  ∀ x : R4, (∀ i, 0 ≤ x i) →
    ∀ y ∈ (signCell (signedNormals c x)).extremePoints ℝ,
      ∃ r ∈ rs, ∃ t : ℝ, 0 < t ∧ y = t • realV4 r

theorem localCertificate_of_covered (c : Certificate) (rs : Array V4)
    (hd : 0 < c.den) (hinterval : lowP c < highP c)
    (hcheck : checkAll c rs = true)
    (hcover : ExtremeCovered c rs)
    (p : ℝ) (hlo : lowP c ≤ p) (hhi : p ≤ highP c) :
    LocalCertificate c p := by
  intro a b d e ha hb hd' he
  let x : R4 := ![a,b,d,e]
  have hx : ∀ i, 0 ≤ x i := by
    intro i
    fin_cases i
    · simpa [x] using ha
    · simpa [x] using hb
    · simpa [x] using hd'
    · simpa [x] using he
  let ns := signedNormals c x
  let G := fun y : R4 => gap (potential c) (correction c) p p p
    (y 0) (y 1) (y 2) (y 3)
  obtain ⟨u, hu⟩ := gap_linearOn c (cone ns) (signedCone_stable c x) p p p
  have hxc : x ∈ cone ns := mem_signedCone c x
  have hn : ∀ y ∈ signCell ns, ∀ i, 0 ≤ y i :=
    fun y hy => signedCone_nonneg c x hx y (signCell_subset_cone ns hy)
  have hbound : ∀ y ∈ signCell ns, 1/100000 ≤ dot4 u y := by
    apply signCell_bound_of_extremes ns u (1/100000) hn
    intro y hy
    obtain ⟨r,hr,t,ht,hy'⟩ := hcover x hx y hy
    have hyc := signCell_subset_cone ns (extremePoints_subset hy)
    have hrc : realV4 r ∈ cone ns := by
      rw [hy'] at hyc
      exact cone_of_pos_smul ns _ t hyc ht
    have H := checkAll_sound c rs r p hd hinterval hlo hhi hcheck hr
    have Hr : mass4 (realV4 r)/100000 ≤ dot4 u (realV4 r) := by
      rw [mass_realV4, ← hu _ hrc]
      simpa [realV4] using H
    have hm : mass4 y = 1 := (extremePoints_subset hy).1
    rw [hy', mass4_smul] at hm
    rw [hy', dot4_smul]
    have Hmul := mul_le_mul_of_nonneg_left Hr ht.le
    nlinarith
  have hm : 0 ≤ mass4 x := by
    unfold mass4
    exact add_nonneg (add_nonneg (add_nonneg (hx 0) (hx 1)) (hx 2)) (hx 3)
  have goal : mass4 x/100000 ≤ G x := by
    change mass4 x/100000 ≤ gap (potential c) (correction c) p p p
      (x 0) (x 1) (x 2) (x 3)
    have hu' : gap (potential c) (correction c) p p p
        (x 0) (x 1) (x 2) (x 3) = dot4 u x := hu x hxc
    rw [hu']
    by_cases hzero : mass4 x = 0
    · have hz : x = 0 := by
        ext i
        unfold mass4 at hzero
        fin_cases i
        · change x 0 = 0
          linarith [hx 0,hx 1,hx 2,hx 3]
        · change x 1 = 0
          linarith [hx 0,hx 1,hx 2,hx 3]
        · change x 2 = 0
          linarith [hx 0,hx 1,hx 2,hx 3]
        · change x 3 = 0
          linarith [hx 0,hx 1,hx 2,hx 3]
      simp [hz, mass4, dot4]
    · have hp : 0 < mass4 x := lt_of_le_of_ne hm (Ne.symm hzero)
      let y := (mass4 x)⁻¹ • x
      have hyc : y ∈ cone ns := cone_smul ns x _ hxc (inv_nonneg.mpr hm)
      have hy : y ∈ signCell ns := by
        refine ⟨?_,hyc⟩
        dsimp [y]
        rw [mass4_smul, inv_mul_cancel₀ hzero]
      have H := hbound y hy
      dsimp [y] at H
      rw [dot4_smul] at H
      have H' := mul_le_mul_of_nonneg_left H hm
      have eq : mass4 x * ((mass4 x)⁻¹ * dot4 u x) = dot4 u x := by
        rw [← mul_assoc, mul_inv_cancel₀ hzero, one_mul]
      rw [eq] at H'
      linarith
  simpa [G,x,mass4] using goal

end RandomPascal
