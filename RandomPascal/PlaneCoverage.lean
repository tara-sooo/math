import RandomPascal.Normalization
import RandomPascal.RayEnumeration
import RandomPascal.RayReduction

/-! Filtering away one-sign normals cannot remove an active direction:
at a nonnegative point, such a normal vanishes only on coordinate
faces. Those coordinate normals are explicitly retained. -/

open Set
noncomputable section
namespace RandomPascal

def unitNormal (i : Fin 4) : V4 :=
  if i = 0 then ⟨1,0,0,0⟩ else if i = 1 then ⟨0,1,0,0⟩
  else if i = 2 then ⟨0,0,1,0⟩ else ⟨0,0,0,1⟩

theorem unitNormal_dot (i : Fin 4) (y : R4) :
    dot4 (realV4 (unitNormal i)) y = y i := by
  fin_cases i <;> simp [unitNormal,realV4,dot4]

theorem normalized_mem_planes (c : Certificate) (v : V4)
    (hv : v ∈ rawPlanes c) (hr : relevantPlane (normalize v) = true) :
    normalize v ∈ planes c := by
  rw [planes_eq_raw]
  simp only [List.mem_toArray,List.mem_eraseDups,List.mem_filter,List.mem_map]
  exact ⟨⟨v,hv,rfl⟩,hr⟩

theorem unitNormal_mem (c : Certificate) (i : Fin 4) :
    unitNormal i ∈ planes c := by
  have hnorm : normalize (unitNormal i) = unitNormal i := by
    fin_cases i <;> decide
  rw [← hnorm]
  apply normalized_mem_planes
  · fin_cases i <;> simp [unitNormal,rawPlanes]
  · fin_cases i <;> decide

theorem irrelevant_uniform (v : V4) (h : relevantPlane v = false) :
    (∀ i, 0 ≤ realV4 v i) ∨ (∀ i, realV4 v i ≤ 0) := by
  have hm : ((coordinates v).any (fun a => decide (a < 0)) &&
      (coordinates v).any (fun a => decide (0 < a))) = false := by
    unfold relevantPlane at h
    cases e : ((coordinates v).any (fun a => decide (a < 0)) &&
      (coordinates v).any (fun a => decide (0 < a))) <;> simp_all
  have hs : (0 ≤ v.a ∧ 0 ≤ v.b ∧ 0 ≤ v.c ∧ 0 ≤ v.d) ∨
      (v.a ≤ 0 ∧ v.b ≤ 0 ∧ v.c ≤ 0 ∧ v.d ≤ 0) := by
    simp [coordinates] at hm
    omega
  rcases hs with h | h
  · left
    intro i
    fin_cases i
    · simpa [realV4] using h.1
    · simpa [realV4] using h.2.1
    · simpa [realV4] using h.2.2.1
    · simpa [realV4] using h.2.2.2
  · right
    intro i
    fin_cases i
    · simpa [realV4] using h.1
    · simpa [realV4] using h.2.1
    · simpa [realV4] using h.2.2.1
    · simpa [realV4] using h.2.2.2

theorem uniform_dot_zero (u y v : R4)
    (hy : ∀ i, 0 ≤ y i)
    (hu : (∀ i, 0 ≤ u i) ∨ (∀ i, u i ≤ 0))
    (huy : dot4 u y = 0)
    (hv : ∀ i, y i = 0 → v i = 0) :
    dot4 u v = 0 := by
  unfold dot4 at huy ⊢
  have hprod : u 0*y 0=0 ∧ u 1*y 1=0 ∧ u 2*y 2=0 ∧ u 3*y 3=0 := by
    rcases hu with h | h
    · have h0 := mul_nonneg (h 0) (hy 0)
      have h1 := mul_nonneg (h 1) (hy 1)
      have h2 := mul_nonneg (h 2) (hy 2)
      have h3 := mul_nonneg (h 3) (hy 3)
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    · have h0 := mul_nonpos_of_nonpos_of_nonneg (h 0) (hy 0)
      have h1 := mul_nonpos_of_nonpos_of_nonneg (h 1) (hy 1)
      have h2 := mul_nonpos_of_nonpos_of_nonneg (h 2) (hy 2)
      have h3 := mul_nonpos_of_nonpos_of_nonneg (h 3) (hy 3)
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have H (i : Fin 4) (h : u i*y i=0) : u i*v i=0 := by
    rcases mul_eq_zero.mp h with hz | hz
    · rw [hz,zero_mul]
    · rw [hv i hz,mul_zero]
  rw [H 0 hprod.1,H 1 hprod.2.1,H 2 hprod.2.2.1,H 3 hprod.2.2.2]
  norm_num

theorem dot4_scale_left (u v : R4) (t : ℝ) :
    dot4 (t • u) v = t*dot4 u v := by
  simp [dot4,Pi.smul_apply,smul_eq_mul] <;> ring

/-- Annihilating all active retained normals implies annihilating
every raw active normal. -/
theorem raw_active_annihilated (c : Certificate) (y v : R4)
    (hy : ∀ i, 0 ≤ y i)
    (h : ∀ w ∈ planes c, dot4 (realV4 w) y = 0 → dot4 (realV4 w) v = 0)
    (w : V4) (hw : w ∈ rawPlanes c) (hz : dot4 (realV4 w) y = 0) :
    dot4 (realV4 w) v = 0 := by
  obtain ⟨s,hs,he⟩ := normalize_line w
  rw [he,dot4_scale_left] at hz ⊢
  have hnorm : dot4 (realV4 (normalize w)) y = 0 :=
    (mul_eq_zero.mp hz).resolve_left hs
  suffices hzero : dot4 (realV4 (normalize w)) v = 0 by rw [hzero,mul_zero]
  by_cases hr : relevantPlane (normalize w) = true
  · exact h _ (normalized_mem_planes c w hw hr) hnorm
  · apply uniform_dot_zero _ y v hy (irrelevant_uniform _ (Bool.eq_false_of_not_eq_true hr)) hnorm
    intro i hi
    have H := h (unitNormal i) (unitNormal_mem c i) (by rw [unitNormal_dot,hi])
    rwa [unitNormal_dot] at H

def retainedActive (c : Certificate) (y : R4) : Set R4 :=
  {u | ∃ w ∈ planes c, u = realV4 w ∧ dot4 u y = 0}

/-- The retained active normals plus the mass normal span R^4. -/
theorem retained_span_top (c : Certificate) (x y : R4)
    (hx : ∀ i, 0 ≤ x i)
    (hy : y ∈ (signCell (signedNormals c x)).extremePoints ℝ) :
    Submodule.span ℝ (insert (1 : R4) (retainedActive c y)) = ⊤ := by
  have hyn := signedCone_nonneg c x hx y (signCell_subset_cone _ (extremePoints_subset hy))
  apply span_top_of_trivial_annihilator
  intro v hv
  have hm : mass4 v = 0 := by
    rw [← dot4_one]
    exact hv 1 (by simp)
  apply extreme_active_tangent_zero _ y v hy hm
  intro u hu hu0
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
  have hr (z : V4) (hz : z ∈ planes c) (hzy : dot4 (realV4 z) y = 0) :
      dot4 (realV4 z) v = 0 :=
    hv _ (Set.mem_insert_of_mem _ ⟨z,hz,rfl,hzy⟩)
  unfold signedNormal at hu0 ⊢
  split_ifs at hu0 ⊢ with h
  · exact raw_active_annihilated c y v hyn hr w hw hu0
  · rw [dot4_neg_left] at hu0 ⊢
    rw [raw_active_annihilated c y v hyn hr w hw (by linarith),neg_zero]

theorem retained_triple (c : Certificate) (x y : R4)
    (hx : ∀ i, 0 ≤ x i)
    (hy : y ∈ (signCell (signedNormals c x)).extremePoints ℝ) :
    ∃ a ∈ retainedActive c y, ∃ b ∈ retainedActive c y,
      ∃ d ∈ retainedActive c y, massCross a b d ≠ 0 := by
  obtain ⟨a,ha,b,hb,d,hd,hn⟩ := exists_massCross_of_span_top _ (retained_span_top c x y hx hy)
  have ho := cross_orthogonal a b d
  have ha' : a ∈ retainedActive c y := by
    rcases Set.mem_insert_iff.mp ha with h | h
    · subst a
      exact False.elim (hn (by simpa [massCross,dot4_one] using ho.1))
    · exact h
  have hb' : b ∈ retainedActive c y := by
    rcases Set.mem_insert_iff.mp hb with h | h
    · subst b
      exact False.elim (hn (by simpa [massCross,dot4_one] using ho.2.1))
    · exact h
  have hd' : d ∈ retainedActive c y := by
    rcases Set.mem_insert_iff.mp hd with h | h
    · subst d
      exact False.elim (hn (by simpa [massCross,dot4_one] using ho.2.2))
    · exact h
  exact ⟨a,ha',b,hb',d,hd',hn⟩

/-- Sorting the three different indices does not change whether the
cross product has nonzero mass. -/
theorem sort_active_triple (ps : Array V4) (y : R4) (i j k : Nat)
    (hi : i < ps.size) (hj : j < ps.size) (hk : k < ps.size)
    (h₁ : dot4 (realV4 ps[i]!) y = 0)
    (h₂ : dot4 (realV4 ps[j]!) y = 0)
    (h₃ : dot4 (realV4 ps[k]!) y = 0)
    (hn : massCross (realV4 ps[i]!) (realV4 ps[j]!) (realV4 ps[k]!) ≠ 0) :
    ∃ a b d : Nat, a < b ∧ b < d ∧ d < ps.size ∧
      dot4 (realV4 ps[a]!) y = 0 ∧ dot4 (realV4 ps[b]!) y = 0 ∧
      dot4 (realV4 ps[d]!) y = 0 ∧
      massCross (realV4 ps[a]!) (realV4 ps[b]!) (realV4 ps[d]!) ≠ 0 := by
  have hij : i ≠ j := by
    intro h; subst j; exact hn (massCross_repeat₁ _ _)
  have hik : i ≠ k := by
    intro h; subst k; exact hn (massCross_repeat₂ _ _)
  have hjk : j ≠ k := by
    intro h; subst k; exact hn (massCross_repeat₃ _ _)
  let a := realV4 ps[i]!
  let b := realV4 ps[j]!
  let d := realV4 ps[k]!
  have hnd : massCross a b d ≠ 0 := hn
  have hswap1 : massCross b a d ≠ 0 := by rw [massCross_swap₁]; exact neg_ne_zero.mpr hnd
  have hswap2 : massCross a d b ≠ 0 := by rw [massCross_swap₂]; exact neg_ne_zero.mpr hnd
  have hswap3 : massCross b d a ≠ 0 := by rw [massCross_swap₂]; exact neg_ne_zero.mpr hswap1
  have hswap4 : massCross d a b ≠ 0 := by rw [massCross_swap₁]; exact neg_ne_zero.mpr hswap2
  have hswap5 : massCross d b a ≠ 0 := by rw [massCross_swap₁]; exact neg_ne_zero.mpr hswap3
  by_cases H : i < j
  · by_cases H' : j < k
    · exact ⟨i,j,k,H,H',hk,h₁,h₂,h₃,hn⟩
    · by_cases H'' : i < k
      · exact ⟨i,k,j,H'',by omega,hj,h₁,h₃,h₂,hswap2⟩
      · exact ⟨k,i,j,by omega,H,hj,h₃,h₁,h₂,hswap4⟩
  · by_cases H' : i < k
    · exact ⟨j,i,k,by omega,H',hk,h₂,h₁,h₃,hswap1⟩
    · by_cases H'' : j < k
      · exact ⟨j,k,i,H'',by omega,hi,h₂,h₃,h₁,hswap3⟩
      · exact ⟨k,j,i,by omega,by omega,hi,h₃,h₂,h₁,hswap5⟩

/-- The new hash-set enumerator covers every normalized sign-cell extreme
point. This is the unconditional geometric coverage goal. -/
theorem extremeCovered_certified (c : Certificate) :
    ExtremeCovered c (raysCertified (planes c)) := by
  intro x hx y hy
  have hym : mass4 y = 1 := (extremePoints_subset hy).1
  have hyn := signedCone_nonneg c x hx y (signCell_subset_cone _ (extremePoints_subset hy))
  obtain ⟨a,ha,b,hb,d,hd,hn⟩ := retained_triple c x y hx hy
  obtain ⟨wa,hwa,rfl,ha0⟩ := ha
  obtain ⟨wb,hwb,rfl,hb0⟩ := hb
  obtain ⟨wd,hwd,rfl,hd0⟩ := hd
  obtain ⟨i,hi,ei⟩ := Array.mem_iff_getElem.mp hwa
  obtain ⟨j,hj,ej⟩ := Array.mem_iff_getElem.mp hwb
  obtain ⟨k,hk,ek⟩ := Array.mem_iff_getElem.mp hwd
  have ei' : (planes c)[i]! = wa := by simpa [getElem!_pos (planes c) i hi] using ei
  have ej' : (planes c)[j]! = wb := by simpa [getElem!_pos (planes c) j hj] using ej
  have ek' : (planes c)[k]! = wd := by simpa [getElem!_pos (planes c) k hk] using ek
  obtain ⟨i,j,k,hij,hjk,hk,ha0,hb0,hd0,hn⟩ :=
    sort_active_triple (planes c) y i j k hi hj hk
      (by rw [ei']; exact ha0) (by rw [ej']; exact hb0)
      (by rw [ek']; exact hd0) (by rw [ei',ej',ek']; exact hn)
  let a := (planes c)[i]!
  let b := (planes c)[j]!
  let d := (planes c)[k]!
  let v := cross a b d
  let s := massCross (realV4 a) (realV4 b) (realV4 d)
  have hs : s ≠ 0 := hn
  have hv : realV4 v = s • y := by
    have H := cross_mass_identity (realV4 a) (realV4 b) (realV4 d) y ha0 hb0 hd0
    rw [hym,one_smul,← realV4_cross] at H
    exact H.symm
  have hr := isRay_of_collinear v y s hyn hym hs hv
  have hmem := raysCertified_contains (planes c) i j k hij hjk hk hr
  obtain ⟨t,ht,he⟩ := normalize_collinear v y s hyn hym hs hv
  exact ⟨normalize v,hmem,t,ht,he⟩

end RandomPascal
