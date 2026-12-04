import CurvedDudeney.Eta.HalfWeight

set_option autoImplicit false
noncomputable section

namespace CurvedDudeney.Eta

open Set MeasureTheory
open scoped ENNReal BigOperators

/-- Exact rectangle in the audited Euclidean coordinates. -/
def rectangle (a b : ℝ) : Set Plane :=
  (hi 1 0 0 ∩ lo 1 0 a) ∩ (hi 0 1 0 ∩ lo 0 1 b)

theorem rectangle_mem (a b : ℝ) (p : Plane) :
    p ∈ rectangle a b ↔ 0 ≤ p 0 ∧ p 0 ≤ a ∧ 0 ≤ p 1 ∧ p 1 ≤ b := by
  simp [rectangle, hi, lo, lin, and_assoc]

theorem rectangle_closed (a b : ℝ) : IsClosed (rectangle a b) :=
  ((hi_closed _ _ _).inter (lo_closed _ _ _)).inter
    ((hi_closed _ _ _).inter (lo_closed _ _ _))

theorem rectangle_convex (a b : ℝ) : Convex ℝ (rectangle a b) :=
  ((hi_convex _ _ _).inter (lo_convex _ _ _)).inter
    ((hi_convex _ _ _).inter (lo_convex _ _ _))

theorem square_rectangle (s : ℝ) : square s = rectangle s s := by
  ext p
  exact (rectangle_mem s s p).symm

theorem rectangle_volume (a b : ℝ) (ha : 0 ≤ a) :
    volume (rectangle a b) = ENNReal.ofReal (a*b) := by
  let f : Plane → (Fin 2 → ℝ) := fun p => p.ofLp
  have hm : MeasurePreserving f (volume : Measure Plane) volume :=
    PiLp.volume_preserving_ofLp (Fin 2)
  let B : Set (Fin 2 → ℝ) := Icc 0 ![a,b]
  have hB : MeasurableSet B := isClosed_Icc.measurableSet
  have he : f ⁻¹' B = rectangle a b := by
    ext p
    rw [rectangle_mem]
    change ((∀ i : Fin 2, 0 ≤ p i) ∧ (∀ i : Fin 2, p i ≤ ![a,b] i)) ↔ _
    constructor
    · rintro ⟨hl,hu⟩
      exact ⟨hl 0,hu 0,hl 1,hu 1⟩
    · rintro ⟨h0,h1,h2,h3⟩
      exact ⟨fun i => by fin_cases i; exacts [h0,h2],
        fun i => by fin_cases i; exacts [h1,h3]⟩
  rw [← he, ← Measure.map_apply hm.measurable hB, hm.map_eq]
  unfold B
  rw [Real.volume_Icc_pi, Fin.prod_univ_two]
  simp only [Pi.zero_apply, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (ENNReal.ofReal_mul ha).symm

theorem triangle_halfspaces :
    triangle = hi 0 1 0 ∩ (lo (-h) 1 0 ∩ lo h 1 (2*h)) := by
  ext p
  change (0 ≤ p 1 ∧ p 1 ≤ h*p 0 ∧ p 1 ≤ h*(2-p 0)) ↔
    (0 ≤ lin 0 1 p ∧ lin (-h) 1 p ≤ 0 ∧ lin h 1 p ≤ 2*h)
  simp only [lin, zero_mul, one_mul, zero_add]
  constructor <;> rintro ⟨ha,hb,hc⟩ <;> exact ⟨ha,by linarith,by linarith⟩

theorem audited_triangle_closed : IsClosed triangle := by
  rw [triangle_halfspaces]
  exact (hi_closed _ _ _).inter ((lo_closed _ _ _).inter (lo_closed _ _ _))

theorem audited_triangle_convex : Convex ℝ triangle := by
  rw [triangle_halfspaces]
  exact (hi_convex _ _ _).inter ((lo_convex _ _ _).inter (lo_convex _ _ _))

theorem audited_square_closed (s : ℝ) : IsClosed (square s) :=
  square_rectangle s ▸ rectangle_closed s s

theorem audited_square_convex (s : ℝ) : Convex ℝ (square s) :=
  square_rectangle s ▸ rectangle_convex s s

theorem audited_triangle_frontier_null : volume (frontier triangle) = 0 :=
  audited_triangle_convex.addHaar_frontier volume

theorem audited_square_frontier_null (s : ℝ) : volume (frontier (square s)) = 0 :=
  (audited_square_convex s).addHaar_frontier volume

/-- A line has zero area, by convex frontier nullity and the disjoint
interiors of its opposite halfspaces. This is used only for straight lines. -/
theorem line_volume_zero (a b c : ℝ) (hn : a ≠ 0 ∨ b ≠ 0) :
    volume (lo a b c ∩ hi a b c) = 0 := by
  let L := lo a b c ∩ hi a b c
  have hc : IsClosed L := (lo_closed _ _ _).inter (hi_closed _ _ _)
  have hv : Convex ℝ L := (lo_convex _ _ _).inter (hi_convex _ _ _)
  have hiL : interior L = ∅ := by
    unfold L
    rw [interior_inter]
    exact Set.disjoint_iff_inter_eq_empty.mp (opposite_interiors a b c hn)
  have he : frontier L = L := by rw [frontier,hc.closure_eq,hiL,sdiff_empty]
  change volume L = 0
  rw [← he]
  exact hv.addHaar_frontier volume

/-- Left triangle in its unit-width bounding rectangle. -/
def leftHalf : Set Plane := rectangle 1 h ∩ lo (-h) 1 0
def upperHalf : Set Plane := rectangle 1 h ∩ hi (-h) 1 0

theorem leftHalf_closed : IsClosed leftHalf :=
  (rectangle_closed _ _).inter (lo_closed _ _ _)

theorem upperHalf_closed : IsClosed upperHalf :=
  (rectangle_closed _ _).inter (hi_closed _ _ _)

theorem leftHalf_mem (p : Plane) :
    p ∈ leftHalf ↔ (0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ h) ∧
      p 1 ≤ h*p 0 := by
  change p ∈ rectangle 1 h ∩ lo (-h) 1 0 ↔ _
  rw [mem_inter_iff, rectangle_mem]
  change (_ ∧ -h*p 0+1*p 1 ≤ 0) ↔ _
  constructor <;> rintro ⟨ha,hb⟩ <;> exact ⟨ha,by linarith⟩

theorem upperHalf_mem (p : Plane) :
    p ∈ upperHalf ↔ (0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ h) ∧
      h*p 0 ≤ p 1 := by
  change p ∈ rectangle 1 h ∩ hi (-h) 1 0 ↔ _
  rw [mem_inter_iff, rectangle_mem]
  change (_ ∧ 0 ≤ -h*p 0+1*p 1) ↔ _
  constructor <;> rintro ⟨ha,hb⟩ <;> exact ⟨ha,by linarith⟩

theorem rectangle_split : leftHalf ∪ upperHalf = rectangle 1 h := by
  ext p
  constructor
  · rintro (hp | hp)
    · exact hp.1
    · exact hp.1
  · intro hp
    rcases le_total (lin (-h) 1 p) 0 with hl | hl
    · exact Or.inl ⟨hp,hl⟩
    · exact Or.inr ⟨hp,hl⟩

theorem rectangle_split_null : volume (leftHalf ∩ upperHalf) = 0 := by
  apply measure_mono_null (t := lo (-h) 1 0 ∩ hi (-h) 1 0)
  · intro p hp
    exact ⟨hp.1.2,hp.2.2⟩
  · exact line_volume_zero _ _ _ (Or.inr one_ne_zero)

theorem rectangle_half_image : halfTurn (point 1 h) '' leftHalf = upperHalf := by
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨⟨hx,hx',hy,hy'⟩,hd⟩ := (leftHalf_mem z).mp hz
    rw [upperHalf_mem]
    simp only [halfTurn_apply, PiLp.sub_apply, point_zero, point_one]
    exact ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,by linarith⟩
  · intro hp
    obtain ⟨⟨hx,hx',hy,hy'⟩,hd⟩ := (upperHalf_mem p).mp hp
    refine ⟨(halfTurn (point 1 h)).symm p, ?_,
      (halfTurn (point 1 h)).apply_symm_apply p⟩
    rw [leftHalf_mem]
    simp only [halfTurn_symm_apply, PiLp.sub_apply, point_zero, point_one]
    exact ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,by linarith⟩

theorem leftHalf_twice_volume :
    volume leftHalf + volume leftHalf = ENNReal.ofReal h := by
  have hm := motion_volume (halfTurn (point 1 h)) leftHalf_closed.measurableSet
  rw [rectangle_half_image] at hm
  have he := measure_union_add_inter (μ := (volume : Measure Plane))
    leftHalf upperHalf_closed.measurableSet
  rw [rectangle_split, rectangle_split_null, add_zero, hm,
    rectangle_volume 1 h zero_le_one, one_mul] at he
  exact he.symm

theorem leftHalf_triangle (p : Plane) :
    p ∈ leftHalf ↔ p ∈ triangle ∧ p 0 ≤ 1 := by
  rw [leftHalf_mem]
  change (_ ∧ p 1 ≤ h*p 0) ↔
    (0 ≤ p 1 ∧ p 1 ≤ h*p 0 ∧ p 1 ≤ h*(2-p 0)) ∧ p 0 ≤ 1
  constructor
  · rintro ⟨⟨_,hx,hy,_⟩,hd⟩
    have hle := mul_le_mul_of_nonneg_left (show p 0 ≤ 2-p 0 by linarith) h_pos.le
    exact ⟨⟨hy,hd,hd.trans hle⟩,hx⟩
  · rintro ⟨⟨hy,hd,_⟩,hx⟩
    have hx0 : 0 ≤ p 0 := by
      by_contra! hn
      exact (not_lt_of_ge (hy.trans hd)) (mul_neg_of_pos_of_neg h_pos hn)
    have hle := mul_le_mul_of_nonneg_left hx h_pos.le
    exact ⟨⟨hx0,hx,hy,by linarith⟩,hd⟩

/-- Reflection in the vertical line x=1. -/
def reflectMid : Plane ≃ᵢ Plane where
  toEquiv :=
    { toFun := fun p => point (2-p 0) (p 1)
      invFun := fun p => point (2-p 0) (p 1)
      left_inv := by intro p; apply plane_ext <;> simp
      right_inv := by intro p; apply plane_ext <;> simp }
  isometry_toFun := Isometry.of_dist_eq (by
    intro p z
    apply nonneg_eq_sq _ _ dist_nonneg dist_nonneg
    rw [dist_sq_coords,dist_sq_coords]
    simp only [point_zero,point_one]
    ring)

@[simp] theorem reflectMid_apply (p : Plane) : reflectMid p = point (2-p 0) (p 1) := rfl
@[simp] theorem reflectMid_symm_apply (p : Plane) : reflectMid.symm p = point (2-p 0) (p 1) := rfl

theorem reflectMid_triangle (p : Plane) :
    reflectMid p ∈ triangle ↔ p ∈ triangle := by
  change (0 ≤ (point (2-p 0) (p 1)) 1 ∧
    (point (2-p 0) (p 1)) 1 ≤ h*(point (2-p 0) (p 1)) 0 ∧
    (point (2-p 0) (p 1)) 1 ≤ h*(2-(point (2-p 0) (p 1)) 0)) ↔
    (0 ≤ p 1 ∧ p 1 ≤ h*p 0 ∧ p 1 ≤ h*(2-p 0))
  simp only [point_zero,point_one]
  constructor <;> rintro ⟨ha,hb,hc⟩ <;> exact ⟨ha,by linarith,by linarith⟩

theorem reflectMid_left_image (p : Plane) :
    p ∈ reflectMid '' leftHalf ↔ p ∈ triangle ∧ 1 ≤ p 0 := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨hzT,hzx⟩ := (leftHalf_triangle z).mp hz
    exact ⟨(reflectMid_triangle z).mpr hzT,by simp; linarith⟩
  · rintro ⟨hpT,hpx⟩
    refine ⟨reflectMid.symm p, (leftHalf_triangle _).mpr ⟨?_,?_⟩,
      reflectMid.apply_symm_apply p⟩
    · exact (reflectMid_triangle p).mpr hpT
    · simp
      linarith

theorem triangle_split : leftHalf ∪ (reflectMid '' leftHalf) = triangle := by
  ext p
  rw [mem_union, leftHalf_triangle, reflectMid_left_image]
  constructor
  · rintro (hp | hp) <;> exact hp.1
  · intro hp
    rcases le_total (p 0) 1 with hl | hr
    · exact Or.inl ⟨hp,hl⟩
    · exact Or.inr ⟨hp,hr⟩

theorem triangle_split_null : volume (leftHalf ∩ (reflectMid '' leftHalf)) = 0 := by
  apply measure_mono_null (t := lo 1 0 1 ∩ hi 1 0 1)
  · intro p hp
    have hl := ((leftHalf_triangle p).mp hp.1).2
    have hr := ((reflectMid_left_image p).mp hp.2).2
    change lin 1 0 p ≤ 1 ∧ 1 ≤ lin 1 0 p
    simp [lin,hl,hr]
  · exact line_volume_zero _ _ _ (Or.inl one_ne_zero)

theorem audited_triangle_volume : volume triangle = ENNReal.ofReal (Real.sqrt 3) := by
  have hmeas : MeasurableSet (reflectMid '' leftHalf) :=
    reflectMid.toHomeomorph.measurableEmbedding.measurableSet_image.mpr leftHalf_closed.measurableSet
  have he := measure_union_add_inter (μ := (volume : Measure Plane)) leftHalf hmeas
  rw [triangle_split,triangle_split_null,add_zero,
    motion_volume reflectMid leftHalf_closed.measurableSet,leftHalf_twice_volume] at he
  exact he

theorem audited_square_volume (s : ℝ) (hs : 0 ≤ s) :
    volume (square s) = ENNReal.ofReal (s^2) := by
  rw [square_rectangle,rectangle_volume s s hs,pow_two]

/-- Area rigidity for arbitrary finite numbers of Jordan pieces. -/
theorem squareSideRigidity : SquareSideRigidity := by
  intro s k hs hd
  have he := jordan_dissection_volume audited_triangle_closed (audited_square_closed s)
    audited_triangle_frontier_null (audited_square_frontier_null s) hd
  rw [audited_triangle_volume,audited_square_volume s hs.le] at he
  have hreal := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_ofReal (sq_nonneg s)] at hreal
  have hs' : 0 < equalAreaSide := s_pos
  have heq : equalAreaSide^2 = Real.sqrt 3 := s_sq
  exact nonneg_eq_sq s equalAreaSide hs.le hs'.le (by linarith)

/-- The round-two requested statement, with no provider assumptions. -/
theorem smallScaleRigidity : SmallScaleRigidity := by
  intro s k hs _ hd
  exact squareSideRigidity s k hs hd

#print axioms squareSideRigidity
#print axioms smallScaleRigidity

end CurvedDudeney.Eta
