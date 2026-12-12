import CurvedDudeney.Direct.SideGaps

/-!
Open side coordinates for the audited polygons. The only boundary
lemmas used as inputs say that an active edge belongs to the frontier.
The converse follows from openness of the strict inequalities.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set

def xy (x y : ℝ) : Plane := !₂[x, y]

@[simp] theorem xy_zero (x y : ℝ) : xy x y 0 = x := rfl
@[simp] theorem xy_one (x y : ℝ) : xy x y 1 = y := rfl

theorem plane_eq {x y : Plane} (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

private theorem coord (i : Fin 2) : Continuous (fun p : Plane => p i) :=
  PiLp.continuous_apply _ _ _

private theorem line (x y u v t : ℝ) :
    AffineMap.lineMap (xy x y) (xy u v) t =
      xy ((1-t)*x + t*u) ((1-t)*y + t*v) := by
  rw [AffineMap.lineMap_apply_module]
  exact plane_eq rfl rfl

def triEdge (i : Fin 3) : ℝ →ᵃ[ℝ] Plane :=
  if i.val = 0 then AffineMap.lineMap (xy 0 0) (xy 2 0)
  else if i.val = 1 then AffineMap.lineMap (xy 0 0) (xy 1 (Real.sqrt 3))
  else AffineMap.lineMap (xy 2 0) (xy 1 (Real.sqrt 3))

@[simp] theorem tri0 (t : ℝ) : triEdge 0 t = xy (2*t) 0 := by
  simp [triEdge, line, mul_comm]
@[simp] theorem tri1 (t : ℝ) : triEdge 1 t = xy t (Real.sqrt 3*t) := by
  norm_num [triEdge, line, mul_comm]
@[simp] theorem tri2 (t : ℝ) : triEdge 2 t = xy (2-t) (Real.sqrt 3*t) := by
  norm_num [triEdge, line, mul_comm]
  congr 1
  ring

private theorem triFirst (t : ℝ) : triEdge ⟨0, by decide⟩ t = xy (2*t) 0 := tri0 t
private theorem triSecond (t : ℝ) : triEdge ⟨1, by decide⟩ t = xy t (Real.sqrt 3*t) := tri1 t
@[simp] private theorem triLast (t : ℝ) :
    triEdge ⟨2, by decide⟩ t = xy (2-t) (Real.sqrt 3*t) := tri2 t

private theorem triCover (z : Plane) (hz : z ∈ frontier triangle)
    (nc : ¬ OuterCorner .source z) :
    ∃ i t, t ∈ Ioo 0 1 ∧ triEdge i t = z := by
  let h := Real.sqrt 3
  have hp : 0 < h := Real.sqrt_pos.mpr (by norm_num)
  have f : Continuous (fun p : Plane => h * p 0) := continuous_const.mul (coord _)
  have g : Continuous (fun p : Plane => h * (2 - p 0)) :=
    continuous_const.mul (continuous_const.sub (coord _))
  have closed : IsClosed triangle :=
    (isClosed_le continuous_const (coord 1)).inter
      ((isClosed_le (coord 1) f).inter (isClosed_le (coord 1) g))
  obtain ⟨a, b, c⟩ := closed.closure_eq.le (frontier_subset_closure hz)
  change z 1 ≤ h * z 0 at b
  change z 1 ≤ h * (2 - z 0) at c
  have x0 := nonneg_of_mul_nonneg_right (a.trans b) hp
  have x2 := nonneg_of_mul_nonneg_right (a.trans c) hp
  rcases a.eq_or_lt with e | y
  · have lo : 0 < z 0 := x0.lt_of_ne (fun q => nc (.inl ⟨q.symm, e.symm⟩))
    have hi : z 0 < 2 := lt_of_le_of_ne (by linarith) (fun q => nc (.inr (.inl ⟨q, e.symm⟩)))
    refine ⟨0, z 0 / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [tri0]
    exact plane_eq (by simp; ring) e
  rcases b.eq_or_lt with e | l
  · have lo := pos_of_mul_pos_right (y.trans_eq e) hp.le
    have hi := le_of_mul_le_mul_left (e.symm.trans_le c) hp
    have ne : z 0 ≠ 1 := fun q => nc (.inr (.inr ⟨q, by simpa [q] using e⟩))
    refine ⟨1, z 0, ⟨lo, by rcases lt_or_gt_of_ne ne with _ | _ <;> linarith⟩, ?_⟩
    rw [tri1]
    exact plane_eq rfl e.symm
  rcases c.eq_or_lt with e | r
  · have lo := pos_of_mul_pos_right (y.trans_eq e) hp.le
    have hi := lt_of_mul_lt_mul_left (e.symm.trans_lt l) hp.le
    refine ⟨2, 2 - z 0, ⟨lo, by linarith⟩, ?_⟩
    rw [tri2]
    exact plane_eq (by simp) e.symm
  have op : IsOpen {p : Plane | 0 < p 1 ∧ p 1 < h*p 0 ∧ p 1 < h*(2-p 0)} :=
    (isOpen_lt continuous_const (coord 1)).inter
    ((isOpen_lt (coord 1) f).inter (isOpen_lt (coord 1) g))
  have sub : {p : Plane | 0 < p 1 ∧ p 1 < h*p 0 ∧ p 1 < h*(2-p 0)} ⊆ triangle :=
    fun _ q => ⟨q.1.le, q.2.1.le, q.2.2.le⟩
  exact False.elim (hz.2 (op.subset_interior_iff.mpr sub ⟨y, l, r⟩))

def triangleSides (edge : ∀ {p : Plane}, p ∈ triangle →
    (p 1 = 0 ∨ p 1 = Real.sqrt 3 * p 0 ∨ p 1 = Real.sqrt 3 * (2 - p 0)) →
      p ∈ frontier triangle) : Sides .source 3 where
  edge := triEdge
  width := 1
  pos := zero_lt_one
  inj i := by
    intro t u e
    have a := congrArg (fun p : Plane => p 0) e
    fin_cases i <;> norm_num at a <;> linarith
  disjoint := by
    intro i j t u ht hu eq
    have a := congrArg (fun p : Plane => p 0) eq
    have b := congrArg (fun p : Plane => p 1) eq
    have pt := mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) ht.1
    have pu := mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) hu.1
    fin_cases i <;> fin_cases j <;> first | rfl | (norm_num at a b; linarith [ht.1, ht.2, hu.1, hu.2])
  inside i t ht := by
    have hp := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)
    have h₁ := mul_pos hp ht.1
    have h₂ := mul_lt_of_lt_one_right hp ht.2
    constructor
    · apply edge
      · fin_cases i <;> simp only [triangle, mem_setOf_eq, triFirst, triSecond, triLast, xy_zero, xy_one]
        all_goals exact ⟨by linarith, by linarith, by linarith⟩
      · fin_cases i <;> simp
    · intro tip
      fin_cases i <;> simp only [OuterCorner, triFirst, triSecond, triLast, xy_zero, xy_one] at tip <;>
        rcases tip with ⟨l, r⟩ | ⟨l, r⟩ | ⟨l, r⟩ <;> linarith [ht.1, ht.2]
  covers := triCover
  tips i := by fin_cases i <;> norm_num [OuterCorner]

def sqEdge (i : Fin 4) : ℝ →ᵃ[ℝ] Plane :=
  let s := equalAreaSide
  if i.val = 0 then AffineMap.lineMap (xy 0 0) (xy 1 0)
  else if i.val = 1 then AffineMap.lineMap (xy 0 s) (xy 1 s)
  else if i.val = 2 then AffineMap.lineMap (xy 0 0) (xy 0 1)
  else AffineMap.lineMap (xy s 0) (xy s 1)

@[simp] theorem sq0 (t : ℝ) : sqEdge 0 t = xy t 0 := by simp [sqEdge, line]
@[simp] theorem sq1 (t : ℝ) : sqEdge 1 t = xy t equalAreaSide := by
  norm_num [sqEdge, line]
  congr 1
  ring
@[simp] theorem sq2 (t : ℝ) : sqEdge 2 t = xy 0 t := by norm_num [sqEdge, line]
@[simp] theorem sq3 (t : ℝ) : sqEdge 3 t = xy equalAreaSide t := by
  norm_num [sqEdge, line]
  congr 1
  ring

@[simp] private theorem sqLeft (t : ℝ) : sqEdge ⟨2, by decide⟩ t = xy 0 t := sq2 t
@[simp] private theorem sqRight (t : ℝ) :
    sqEdge ⟨3, by decide⟩ t = xy equalAreaSide t := sq3 t

theorem side_pos : 0 < equalAreaSide := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by norm_num))

private theorem sqCover (z : Plane) (hz : z ∈ frontier (square equalAreaSide))
    (nc : ¬ OuterCorner .target z) :
    ∃ i t, t ∈ Ioo 0 equalAreaSide ∧ sqEdge i t = z := by
  let s := equalAreaSide
  have closed : IsClosed (square s) :=
    (isClosed_le continuous_const (coord 0)).inter ((isClosed_le (coord 0) continuous_const).inter
      ((isClosed_le continuous_const (coord 1)).inter (isClosed_le (coord 1) continuous_const)))
  obtain ⟨a, b, c, d⟩ := closed.closure_eq.le (frontier_subset_closure hz)
  have vertical (hx : z 0 = 0 ∨ z 0 = s) : z 1 ∈ Ioo 0 s :=
    ⟨c.lt_of_ne (fun e => nc ⟨hx, .inl e.symm⟩), d.lt_of_ne (fun e => nc ⟨hx, .inr e⟩)⟩
  rcases a.eq_or_lt with l | a
  · exact ⟨2, z 1, vertical (.inl l.symm), by rw [sq2]; exact plane_eq l rfl⟩
  rcases b.eq_or_lt with r | b
  · exact ⟨3, z 1, vertical (.inr r), by rw [sq3]; exact plane_eq r.symm rfl⟩
  rcases c.eq_or_lt with u | c
  · exact ⟨0, z 0, ⟨a, b⟩, by rw [sq0]; exact plane_eq rfl u⟩
  rcases d.eq_or_lt with v | d
  · exact ⟨1, z 0, ⟨a, b⟩, by rw [sq1]; exact plane_eq rfl v.symm⟩
  have op : IsOpen {p : Plane | 0 < p 0 ∧ p 0 < s ∧ 0 < p 1 ∧ p 1 < s} :=
    (isOpen_lt continuous_const (coord 0)).inter ((isOpen_lt (coord 0) continuous_const).inter
      ((isOpen_lt continuous_const (coord 1)).inter (isOpen_lt (coord 1) continuous_const)))
  have sub : {p : Plane | 0 < p 0 ∧ p 0 < s ∧ 0 < p 1 ∧ p 1 < s} ⊆ square s :=
    fun _ q => ⟨q.1.le, q.2.1.le, q.2.2.1.le, q.2.2.2.le⟩
  exact False.elim (hz.2 (op.subset_interior_iff.mpr sub ⟨a, b, c, d⟩))

def squareSides (edge : ∀ {p : Plane}, p ∈ square equalAreaSide →
    (p 0 = 0 ∨ p 0 = equalAreaSide ∨ p 1 = 0 ∨ p 1 = equalAreaSide) →
      p ∈ frontier (square equalAreaSide)) : Sides .target 4 where
  edge := sqEdge
  width := equalAreaSide
  pos := side_pos
  inj i := by
    intro t u e
    have a := congrArg (fun p : Plane => p 0) e
    have b := congrArg (fun p : Plane => p 1) e
    fin_cases i <;> norm_num at a b <;> assumption
  disjoint := by
    intro i j t u ht hu eq
    have a := congrArg (fun p : Plane => p 0) eq
    have b := congrArg (fun p : Plane => p 1) eq
    fin_cases i <;> fin_cases j <;> first | rfl |
      (norm_num at a b; linarith [ht.1, ht.2, hu.1, hu.2])
  inside i t ht := by
    constructor
    · apply edge
      · fin_cases i <;> norm_num [square, ht.1.le, ht.2.le, side_pos.le]
      · fin_cases i <;> simp
    · fin_cases i <;> simp [OuterCorner, ht.1.ne', ht.2.ne]
  covers := sqCover
  tips i := by fin_cases i <;> norm_num [OuterCorner]

end CurvedDudeney.Direct.Carrier
