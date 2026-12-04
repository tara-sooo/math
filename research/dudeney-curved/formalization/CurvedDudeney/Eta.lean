import CurvedDudeney.Contracts

set_option autoImplicit false
noncomputable section

namespace CurvedDudeney.Eta

open Set

def Deliverable : Prop := UpperBound

/-! Exact E5.2 coordinates, before the common similarity. The halfspace
description makes the two closed covers a matter of order, not area. -/

def h : ℝ := Real.sqrt 3
def r : ℝ := Real.sqrt (4 * h - 3)
def q : ℝ := (3 - r) / 4
def d : ℝ := (3 - 4 * q) / 2
def e : ℝ := h - d

theorem h_pos : 0 < h := by
  unfold h
  positivity

theorem h_sq : h ^ 2 = 3 := by
  unfold h
  exact Real.sq_sqrt (by norm_num)

theorem h_bounds : (1732 / 1000 : ℝ) < h ∧ h < 1733 / 1000 := by
  constructor
  · by_contra! H
    have hp := mul_nonneg (sub_nonneg.mpr H) (show 0 ≤ h + 1732 / 1000 by linarith [h_pos])
    nlinarith [h_sq]
  · by_contra! H
    have hp := mul_nonneg (sub_nonneg.mpr H) (show 0 ≤ h + 1733 / 1000 by linarith [h_pos])
    nlinarith [h_sq]

theorem r_sq : r ^ 2 = 4 * h - 3 := by
  unfold r
  exact Real.sq_sqrt (by linarith [h_bounds.1])

theorem r_nonneg : 0 ≤ r := Real.sqrt_nonneg _

theorem r_bounds : (1980 / 1000 : ℝ) < r ∧ r < 1984 / 1000 := by
  constructor
  · by_contra! H
    have hp := mul_nonneg (sub_nonneg.mpr H) (show 0 ≤ r + 1980 / 1000 by linarith [r_nonneg])
    nlinarith [r_sq, h_bounds.1]
  · by_contra! H
    have hp := mul_nonneg (sub_nonneg.mpr H) (show 0 ≤ r + 1984 / 1000 by linarith [r_nonneg])
    nlinarith [r_sq, h_bounds.2]

theorem q_bounds : (254 / 1000 : ℝ) < q ∧ q < 255 / 1000 := by
  unfold q
  constructor <;> linarith [r_bounds.1, r_bounds.2]

theorem q_relation : 4 * q ^ 2 - 6 * q + 3 = h := by
  unfold q
  nlinarith [r_sq]

theorem d_bounds : (99 / 100 : ℝ) < d ∧ d < 1 := by
  unfold d
  constructor <;> linarith [q_bounds.1, q_bounds.2]

theorem e_bounds : (73 / 100 : ℝ) < e ∧ e < 75 / 100 := by
  unfold e
  constructor <;> linarith [h_bounds.1, h_bounds.2, d_bounds.1, d_bounds.2]

theorem d_add_e : d + e = h := by unfold e; ring

def point (x y : ℝ) : Plane :=
  PiLp.single 2 0 x + PiLp.single 2 1 y

@[simp] theorem point_zero (x y : ℝ) : point x y 0 = x := by
  simp [point]

@[simp] theorem point_one (x y : ℝ) : point x y 1 = y := by
  simp [point]

def vL : Plane := point (-q) (h * (1 - q))
def vM : Plane := point 0 0
def vP : Plane := point d 0
def vX : Plane := point d (h / 2)
def vT : Plane := 2 • vX - vL
def vF : Plane := point h 0
def vY : Plane := vF - vX
def vQ : Plane := point e 0
def vR : Plane := -vL
def vJ : Plane := point (-e) 0
def vH : Plane := point (-e) (h / 2)
def vO : Plane := point (-e) h
def vN : Plane := point d h
def vK : Plane := point (d - e) h

def sourceVertices (i : Fin 4) : List Plane :=
  if i.val = 0 then [vL, vM, vP, vX]
  else if i.val = 1 then [vX, vP, vF, vT]
  else if i.val = 2 then [vQ, vY, vF]
  else [vM, vR, vY, vQ]

def targetVertices (i : Fin 4) : List Plane :=
  if i.val = 0 then [vL, vM, vP, vX]
  else if i.val = 1 then [vX, vN, vK, vL]
  else if i.val = 2 then [vO, vH, vK]
  else [vM, vL, vH, vJ]

def lin (a b : ℝ) (p : Plane) : ℝ := a * p 0 + b * p 1

theorem lin_linear (a b : ℝ) : IsLinearMap ℝ (lin a b) := by
  constructor
  · intro x y
    simp only [lin, PiLp.add_apply]
    ring
  · intro t x
    simp only [lin, PiLp.smul_apply, smul_eq_mul]
    ring

theorem lin_continuous (a b : ℝ) : Continuous (lin a b) := by
  exact (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).add
    (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1))

def lo (a b c : ℝ) : Set Plane := {p | lin a b p ≤ c}
def hi (a b c : ℝ) : Set Plane := {p | c ≤ lin a b p}

theorem lo_convex (a b c : ℝ) : Convex ℝ (lo a b c) :=
  convex_halfSpace_le (lin_linear a b) c

theorem hi_convex (a b c : ℝ) : Convex ℝ (hi a b c) :=
  convex_halfSpace_ge (lin_linear a b) c

theorem lo_closed (a b c : ℝ) : IsClosed (lo a b c) :=
  isClosed_le (lin_continuous a b) continuous_const

theorem hi_closed (a b c : ℝ) : IsClosed (hi a b c) :=
  isClosed_le continuous_const (lin_continuous a b)

def A : Plane → ℝ := lin (h * (1 - q)) q
def B : Plane → ℝ := lin (-h) (2 * d)
def C : Plane → ℝ := lin (h * (1 - 2 * q)) (2 * (d + q))

theorem C_eq (p : Plane) : C p = B p + 2 * A p := by
  unfold A B C lin
  ring

theorem A_L : A vL = 0 := by simp [A, vL, lin]; ring

theorem B_L : B vL = 3 := by
  have he : h * (4 * q ^ 2 - 6 * q + 3) = h * h :=
    congrArg (fun x : ℝ => h * x) q_relation
  simp only [B, vL, lin, point_zero, point_one, d]
  nlinarith only [he, h_sq]

theorem C_L : C vL = 3 := by rw [C_eq, A_L, B_L]; ring

def rawTriangle : Set Plane :=
  (hi (h * (1 - q)) q 0 ∩ hi (-h) (2 * d) (-3)) ∩
    lo (h * (1 - 2 * q)) (2 * (d + q)) 3

def rawSquare : Set Plane :=
  (hi 1 0 (-e) ∩ lo 1 0 d) ∩ (hi 0 1 0 ∩ lo 0 1 h)

def sourcePiece (i : Fin 4) : Set Plane :=
  if i.val = 0 then rawTriangle ∩ (hi 0 1 0 ∩ lo 1 0 d)
  else if i.val = 1 then rawTriangle ∩ (hi 0 1 0 ∩ hi 1 0 d)
  else if i.val = 2 then rawTriangle ∩ (lo 0 1 0 ∩ hi 1 0 e)
  else rawTriangle ∩ (lo 0 1 0 ∩ lo 1 0 e)

def targetPiece (i : Fin 4) : Set Plane :=
  if i.val = 0 then rawSquare ∩ (lo (-h) (2 * d) 3 ∩
    (lo (h * (1 - 2 * q)) (2 * (d + q)) 3 ∩ hi (h * (1 - q)) q 0))
  else if i.val = 1 then rawSquare ∩ (lo (-h) (2 * d) 3 ∩
    hi (h * (1 - 2 * q)) (2 * (d + q)) 3)
  else if i.val = 2 then rawSquare ∩ hi (-h) (2 * d) 3
  else rawSquare ∩ (lo (-h) (2 * d) 3 ∩
    (lo (h * (1 - 2 * q)) (2 * (d + q)) 3 ∩ lo (h * (1 - q)) q 0))

theorem rawTriangle_convex : Convex ℝ rawTriangle :=
  ((hi_convex _ _ _).inter (hi_convex _ _ _)).inter (lo_convex _ _ _)

theorem rawSquare_convex : Convex ℝ rawSquare :=
  ((hi_convex _ _ _).inter (lo_convex _ _ _)).inter
    ((hi_convex _ _ _).inter (lo_convex _ _ _))

theorem rawTriangle_closed : IsClosed rawTriangle :=
  ((hi_closed _ _ _).inter (hi_closed _ _ _)).inter (lo_closed _ _ _)

theorem rawSquare_closed : IsClosed rawSquare :=
  ((hi_closed _ _ _).inter (lo_closed _ _ _)).inter
    ((hi_closed _ _ _).inter (lo_closed _ _ _))

theorem source_convex (i : Fin 4) : Convex ℝ (sourcePiece i) := by
  fin_cases i
  · exact rawTriangle_convex.inter ((hi_convex _ _ _).inter (lo_convex _ _ _))
  · exact rawTriangle_convex.inter ((hi_convex _ _ _).inter (hi_convex _ _ _))
  · exact rawTriangle_convex.inter ((lo_convex _ _ _).inter (hi_convex _ _ _))
  · exact rawTriangle_convex.inter ((lo_convex _ _ _).inter (lo_convex _ _ _))

theorem source_closed (i : Fin 4) : IsClosed (sourcePiece i) := by
  fin_cases i
  · exact rawTriangle_closed.inter ((hi_closed _ _ _).inter (lo_closed _ _ _))
  · exact rawTriangle_closed.inter ((hi_closed _ _ _).inter (hi_closed _ _ _))
  · exact rawTriangle_closed.inter ((lo_closed _ _ _).inter (hi_closed _ _ _))
  · exact rawTriangle_closed.inter ((lo_closed _ _ _).inter (lo_closed _ _ _))

theorem target_convex (i : Fin 4) : Convex ℝ (targetPiece i) := by
  fin_cases i
  · exact rawSquare_convex.inter ((lo_convex _ _ _).inter ((lo_convex _ _ _).inter (hi_convex _ _ _)))
  · exact rawSquare_convex.inter ((lo_convex _ _ _).inter (hi_convex _ _ _))
  · exact rawSquare_convex.inter (hi_convex _ _ _)
  · exact rawSquare_convex.inter ((lo_convex _ _ _).inter ((lo_convex _ _ _).inter (lo_convex _ _ _)))

theorem target_closed (i : Fin 4) : IsClosed (targetPiece i) := by
  fin_cases i
  · exact rawSquare_closed.inter ((lo_closed _ _ _).inter ((lo_closed _ _ _).inter (hi_closed _ _ _)))
  · exact rawSquare_closed.inter ((lo_closed _ _ _).inter (hi_closed _ _ _))
  · exact rawSquare_closed.inter (hi_closed _ _ _)
  · exact rawSquare_closed.inter ((lo_closed _ _ _).inter ((lo_closed _ _ _).inter (lo_closed _ _ _)))

theorem source_cover : (⋃ i, sourcePiece i) = rawTriangle := by
  ext p
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, hp⟩
    fin_cases i <;> (change p ∈ rawTriangle ∩ _ at hp; exact hp.1)
  · intro hp
    rcases le_total 0 (lin 0 1 p) with hy | hy
    · rcases le_total (lin 1 0 p) d with hx | hx
      · exact ⟨0, by simpa [sourcePiece, hi, lo] using And.intro hp (And.intro hy hx)⟩
      · exact ⟨1, by simpa [sourcePiece, hi, lo] using And.intro hp (And.intro hy hx)⟩
    · rcases le_total e (lin 1 0 p) with hx | hx
      · exact ⟨2, by simpa [sourcePiece, hi, lo] using And.intro hp (And.intro hy hx)⟩
      · exact ⟨3, by simpa [sourcePiece, hi, lo] using And.intro hp (And.intro hy hx)⟩

theorem target_cover : (⋃ i, targetPiece i) = rawSquare := by
  ext p
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, hp⟩
    fin_cases i <;> (change p ∈ rawSquare ∩ _ at hp; exact hp.1)
  · intro hp
    rcases le_total (B p) 3 with hb | hb
    · rcases le_total (C p) 3 with hc | hc
      · rcases le_total 0 (A p) with ha | ha
        · exact ⟨0, by simpa [targetPiece, hi, lo, A, B, C] using And.intro hp (And.intro hb (And.intro hc ha))⟩
        · exact ⟨3, by simpa [targetPiece, hi, lo, A, B, C] using And.intro hp (And.intro hb (And.intro hc ha))⟩
      · exact ⟨1, by simpa [targetPiece, hi, lo, B, C] using And.intro hp (And.intro hb hc)⟩
    · exact ⟨2, by simpa [targetPiece, hi, B] using And.intro hp hb⟩

/-- Separating affine halfspaces have disjoint ambient interiors whenever
the normal is nonzero. No boundary-measure assumption is used. -/
theorem opposite_interiors (a b c : ℝ) (hn : a ≠ 0 ∨ b ≠ 0) :
    Disjoint (interior (lo a b c)) (interior (hi a b c)) := by
  rw [Set.disjoint_left]
  intro p hp hq
  have hl : p ∈ lo a b c := interior_subset hp
  have hr : p ∈ hi a b c := interior_subset hq
  change lin a b p ≤ c at hl
  change c ≤ lin a b p at hr
  have he := le_antisymm hl hr
  let v := point a b
  have hv : 0 < lin a b v := by
    change 0 < lin a b (point a b)
    simp only [lin, point_zero, point_one]
    rcases hn with hn | hn
    · nlinarith [sq_pos_of_ne_zero hn, sq_nonneg b]
    · nlinarith [sq_nonneg a, sq_pos_of_ne_zero hn]
  let f : ℝ → Plane := fun t => p + t • v
  have hf : Continuous f := by unfold f; fun_prop
  have ho : IsOpen (f ⁻¹' interior (lo a b c)) := isOpen_interior.preimage hf
  have hz : (0 : ℝ) ∈ f ⁻¹' interior (lo a b c) := by simpa [f] using hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho 0 hz
  have ht : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  have hh : p + (ε / 2) • v ∈ lo a b c := interior_subset (hball ht)
  change lin a b (p + (ε / 2) • v) ≤ c at hh
  have hcalc : lin a b (p + (ε / 2) • v) =
      lin a b p + (ε / 2) * lin a b v := by
    simp only [lin, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hcalc, he] at hh
  have hpos : 0 < (ε / 2) * lin a b v := mul_pos (by positivity) hv
  linarith

theorem separated {S T : Set Plane} {a b c : ℝ} (hn : a ≠ 0 ∨ b ≠ 0)
    (hs : S ⊆ lo a b c) (ht : T ⊆ hi a b c) :
    Disjoint (interior S) (interior T) :=
  (opposite_interiors a b c hn).mono (interior_mono hs) (interior_mono ht)

theorem source_disjoint : Pairwise (fun i j : Fin 4 =>
    Disjoint (interior (sourcePiece i)) (interior (sourcePiece j))) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try (exfalso; exact hij rfl)
  · exact separated (a := 1) (b := 0) (c := d)
      (Or.inl one_ne_zero) (by intro p hp; exact hp.2.2) (by intro p hp; exact hp.2.2)
  · apply Disjoint.symm
    exact separated (a := 0) (b := 1) (c := 0)
      (Or.inr one_ne_zero) (by intro p hp; exact hp.2.1) (by intro p hp; exact hp.2.1)
  · apply Disjoint.symm
    exact separated (a := 0) (b := 1) (c := 0)
      (Or.inr one_ne_zero) (by intro p hp; exact hp.2.1) (by intro p hp; exact hp.2.1)
  · apply Disjoint.symm
    exact separated (a := 1) (b := 0) (c := d)
      (Or.inl one_ne_zero) (by intro p hp; exact hp.2.2) (by intro p hp; exact hp.2.2)
  · apply Disjoint.symm
    exact separated (a := 0) (b := 1) (c := 0)
      (Or.inr one_ne_zero) (by intro p hp; exact hp.2.1) (by intro p hp; exact hp.2.1)
  · apply Disjoint.symm
    exact separated (a := 0) (b := 1) (c := 0)
      (Or.inr one_ne_zero) (by intro p hp; exact hp.2.1) (by intro p hp; exact hp.2.1)
  · exact separated (a := 0) (b := 1) (c := 0)
      (Or.inr one_ne_zero) (by intro p hp; exact hp.2.1) (by intro p hp; exact hp.2.1)
  · exact separated (a := 0) (b := 1) (c := 0)
      (Or.inr one_ne_zero) (by intro p hp; exact hp.2.1) (by intro p hp; exact hp.2.1)
  · apply Disjoint.symm
    exact separated (a := 1) (b := 0) (c := e)
      (Or.inl one_ne_zero) (by intro p hp; exact hp.2.2) (by intro p hp; exact hp.2.2)
  · exact separated (a := 0) (b := 1) (c := 0)
      (Or.inr one_ne_zero) (by intro p hp; exact hp.2.1) (by intro p hp; exact hp.2.1)
  · exact separated (a := 0) (b := 1) (c := 0)
      (Or.inr one_ne_zero) (by intro p hp; exact hp.2.1) (by intro p hp; exact hp.2.1)
  · exact separated (a := 1) (b := 0) (c := e)
      (Or.inl one_ne_zero) (by intro p hp; exact hp.2.2) (by intro p hp; exact hp.2.2)

theorem target_disjoint : Pairwise (fun i j : Fin 4 =>
    Disjoint (interior (targetPiece i)) (interior (targetPiece j))) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try (exfalso; exact hij rfl)
  · exact separated (a := (h * (1 - 2 * q))) (b := (2 * (d + q))) (c := 3)
      (Or.inr (by linarith [d_bounds.1, q_bounds.1])) (by intro p hp; exact hp.2.2.1) (by intro p hp; exact hp.2.2)
  · exact separated (a := (-h)) (b := (2 * d)) (c := 3)
      (Or.inl (neg_ne_zero.mpr (ne_of_gt h_pos))) (by intro p hp; exact hp.2.1) (by intro p hp; exact hp.2)
  · apply Disjoint.symm
    exact separated (a := (h * (1 - q))) (b := q) (c := 0)
      (Or.inr (by linarith [q_bounds.1])) (by intro p hp; exact hp.2.2.2) (by intro p hp; exact hp.2.2.2)
  · apply Disjoint.symm
    exact separated (a := (h * (1 - 2 * q))) (b := (2 * (d + q))) (c := 3)
      (Or.inr (by linarith [d_bounds.1, q_bounds.1])) (by intro p hp; exact hp.2.2.1) (by intro p hp; exact hp.2.2)
  · exact separated (a := (-h)) (b := (2 * d)) (c := 3)
      (Or.inl (neg_ne_zero.mpr (ne_of_gt h_pos))) (by intro p hp; exact hp.2.1) (by intro p hp; exact hp.2)
  · apply Disjoint.symm
    exact separated (a := (h * (1 - 2 * q))) (b := (2 * (d + q))) (c := 3)
      (Or.inr (by linarith [d_bounds.1, q_bounds.1])) (by intro p hp; exact hp.2.2.1) (by intro p hp; exact hp.2.2)
  · apply Disjoint.symm
    exact separated (a := (-h)) (b := (2 * d)) (c := 3)
      (Or.inl (neg_ne_zero.mpr (ne_of_gt h_pos))) (by intro p hp; exact hp.2.1) (by intro p hp; exact hp.2)
  · apply Disjoint.symm
    exact separated (a := (-h)) (b := (2 * d)) (c := 3)
      (Or.inl (neg_ne_zero.mpr (ne_of_gt h_pos))) (by intro p hp; exact hp.2.1) (by intro p hp; exact hp.2)
  · apply Disjoint.symm
    exact separated (a := (-h)) (b := (2 * d)) (c := 3)
      (Or.inl (neg_ne_zero.mpr (ne_of_gt h_pos))) (by intro p hp; exact hp.2.1) (by intro p hp; exact hp.2)
  · exact separated (a := (h * (1 - q))) (b := q) (c := 0)
      (Or.inr (by linarith [q_bounds.1])) (by intro p hp; exact hp.2.2.2) (by intro p hp; exact hp.2.2.2)
  · exact separated (a := (h * (1 - 2 * q))) (b := (2 * (d + q))) (c := 3)
      (Or.inr (by linarith [d_bounds.1, q_bounds.1])) (by intro p hp; exact hp.2.2.1) (by intro p hp; exact hp.2.2)
  · exact separated (a := (-h)) (b := (2 * d)) (c := 3)
      (Or.inl (neg_ne_zero.mpr (ne_of_gt h_pos))) (by intro p hp; exact hp.2.1) (by intro p hp; exact hp.2)

/-! Polynomial identities and rational interval bounds used for the placement
proofs. All inequalities are over real numbers. -/

def aCoeff : ℝ := h * (1 - q)
def cCoeff : ℝ := h * (1 - 2 * q)

theorem a_pos : 0 < aCoeff := by
  unfold aCoeff
  exact mul_pos h_pos (by linarith [q_bounds.2])

theorem c_pos : 0 < cCoeff := by
  unfold cCoeff
  exact mul_pos h_pos (by linarith [q_bounds.2])

theorem q_pos : 0 < q := by linarith [q_bounds.1]
theorem d_pos : 0 < d := by linarith [d_bounds.1]
theorem e_pos : 0 < e := by linarith [e_bounds.1]

theorem coeff_bounds :
    (128 / 100 : ℝ) < aCoeff ∧ aCoeff < 130 / 100 ∧
    (84 / 100 : ℝ) < cCoeff ∧ cCoeff < 86 / 100 := by
  have h1 := mul_pos (sub_pos.mpr h_bounds.1) (show 0 < 1 - q by linarith [q_bounds.2])
  have h2 := mul_pos (sub_pos.mpr h_bounds.2) (show 0 < 1 - q by linarith [q_bounds.2])
  have h3 := mul_pos (sub_pos.mpr h_bounds.1) (show 0 < 1 - 2*q by linarith [q_bounds.2])
  have h4 := mul_pos (sub_pos.mpr h_bounds.2) (show 0 < 1 - 2*q by linarith [q_bounds.2])
  unfold aCoeff cCoeff
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith only [h1, q_bounds.2]
  · nlinarith only [h2, q_bounds.1]
  · nlinarith only [h3, q_bounds.2]
  · nlinarith only [h4, q_bounds.1]

theorem a_lt_h : aCoeff < h := by
  unfold aCoeff
  nlinarith only [mul_pos h_pos q_pos]

theorem det_coeff : h * (2 * d * (1 - q) + q) = 3 := by
  have he := congrArg (fun x : ℝ => h * x) q_relation
  unfold d
  nlinarith only [he, h_sq]

theorem coord_x (p : Plane) : 3 * p 0 = 2 * d * A p - q * B p := by
  calc
    3 * p 0 = (h * (2 * d * (1 - q) + q)) * p 0 := by rw [det_coeff]
    _ = _ := by unfold A B lin; ring

theorem coord_y (p : Plane) : 3 * p 1 = h * A p + aCoeff * B p := by
  calc
    3 * p 1 = (h * (2 * d * (1 - q) + q)) * p 1 := by rw [det_coeff]
    _ = _ := by unfold A B lin aCoeff; ring

theorem coord_y' (p : Plane) : 3 * p 1 = aCoeff * C p - cCoeff * A p := by
  rw [C_eq, coord_y]
  unfold aCoeff cCoeff
  ring

theorem rawTriangle_mem (p : Plane) :
    p ∈ rawTriangle ↔ 0 ≤ A p ∧ -3 ≤ B p ∧ C p ≤ 3 := by
  change ((0 ≤ A p ∧ -3 ≤ B p) ∧ C p ≤ 3) ↔ _
  tauto

theorem rawSquare_mem (p : Plane) :
    p ∈ rawSquare ↔ -e ≤ p 0 ∧ p 0 ≤ d ∧ 0 ≤ p 1 ∧ p 1 ≤ h := by
  simp [rawSquare, hi, lo, lin, and_assoc]

theorem tri_limits (p : Plane) (ha : 0 ≤ A p) (hb : -3 ≤ B p) (hc : C p ≤ 3) :
    B p ≤ 3 ∧ A p ≤ 3 ∧ -q ≤ p 0 ∧ p 0 ≤ 2*d+q ∧
    -aCoeff ≤ p 1 ∧ p 1 ≤ aCoeff := by
  have hb' : B p ≤ 3 := by linarith [C_eq p]
  have ha' : A p ≤ 3 := by linarith [C_eq p]
  refine ⟨hb', ha', ?_, ?_, ?_, ?_⟩
  · nlinarith only [coord_x p, mul_nonneg d_pos.le ha,
      mul_nonneg q_pos.le (sub_nonneg.mpr hb')]
  · nlinarith only [coord_x p, mul_nonneg d_pos.le (sub_nonneg.mpr ha'),
      mul_nonneg q_pos.le (show 0 ≤ B p + 3 by linarith)]
  · nlinarith only [coord_y p, mul_nonneg h_pos.le ha,
      mul_nonneg a_pos.le (show 0 ≤ B p + 3 by linarith)]
  · nlinarith only [coord_y' p, mul_nonneg a_pos.le (sub_nonneg.mpr hc),
      mul_nonneg c_pos.le ha]

theorem hd_lt_three : h * d < 3 := by
  have he : d < h := by linarith [d_bounds.2, h_bounds.1]
  nlinarith only [mul_pos h_pos (sub_pos.mpr he), h_sq]

theorem e_lt_h : e < h := by linarith [d_add_e, d_pos]

theorem a_d_q_h_lt_three : aCoeff*d + q*h < 3 := by
  have h1 := mul_pos a_pos (show 0 < 1-d by linarith [d_bounds.2])
  have h2 := mul_pos q_pos (show 0 < 2-h by linarith [h_bounds.2])
  nlinarith only [h1, h2, coeff_bounds.2.1, q_bounds.2]

theorem c_e_lt_three : cCoeff*e < 3 := by
  have hp := mul_pos c_pos (show 0 < 1-e by linarith [e_bounds.2])
  nlinarith only [hp, coeff_bounds.2.2.2]

theorem a_e_gt_q_half : 0 < aCoeff*e - q*h/2 := by
  have h1 := mul_pos a_pos (show 0 < e-73/100 by linarith [e_bounds.1])
  have h2 := mul_pos q_pos (show 0 < 2-h by linarith [h_bounds.2])
  nlinarith only [h1, h2, coeff_bounds.1, q_bounds.2]

theorem source0_mem (p : Plane) :
    p ∈ sourcePiece 0 ↔ (0 ≤ A p ∧ -3 ≤ B p ∧ C p ≤ 3) ∧
      0 ≤ p 1 ∧ p 0 ≤ d := by
  change p ∈ rawTriangle ∩ (hi 0 1 0 ∩ lo 1 0 d) ↔ _
  simp [rawTriangle_mem, hi, lo, lin]

theorem source1_mem (p : Plane) :
    p ∈ sourcePiece 1 ↔ (0 ≤ A p ∧ -3 ≤ B p ∧ C p ≤ 3) ∧
      0 ≤ p 1 ∧ d ≤ p 0 := by
  change p ∈ rawTriangle ∩ (hi 0 1 0 ∩ hi 1 0 d) ↔ _
  simp [rawTriangle_mem, hi, lin]

theorem source2_mem (p : Plane) :
    p ∈ sourcePiece 2 ↔ (0 ≤ A p ∧ -3 ≤ B p ∧ C p ≤ 3) ∧
      p 1 ≤ 0 ∧ e ≤ p 0 := by
  change p ∈ rawTriangle ∩ (lo 0 1 0 ∩ hi 1 0 e) ↔ _
  simp [rawTriangle_mem, lo, hi, lin]

theorem source3_mem (p : Plane) :
    p ∈ sourcePiece 3 ↔ (0 ≤ A p ∧ -3 ≤ B p ∧ C p ≤ 3) ∧
      p 1 ≤ 0 ∧ p 0 ≤ e := by
  change p ∈ rawTriangle ∩ (lo 0 1 0 ∩ lo 1 0 e) ↔ _
  simp [rawTriangle_mem, lo, lin]

theorem target0_mem (p : Plane) :
    p ∈ targetPiece 0 ↔ (-e ≤ p 0 ∧ p 0 ≤ d ∧ 0 ≤ p 1 ∧ p 1 ≤ h) ∧
      B p ≤ 3 ∧ C p ≤ 3 ∧ 0 ≤ A p := by
  change p ∈ rawSquare ∩ (lo (-h) (2*d) 3 ∩
    (lo (h*(1-2*q)) (2*(d+q)) 3 ∩ hi (h*(1-q)) q 0)) ↔ _
  rw [mem_inter_iff, rawSquare_mem]
  rfl

theorem target1_mem (p : Plane) :
    p ∈ targetPiece 1 ↔ (-e ≤ p 0 ∧ p 0 ≤ d ∧ 0 ≤ p 1 ∧ p 1 ≤ h) ∧
      B p ≤ 3 ∧ 3 ≤ C p := by
  change p ∈ rawSquare ∩ (lo (-h) (2*d) 3 ∩
    hi (h*(1-2*q)) (2*(d+q)) 3) ↔ _
  rw [mem_inter_iff, rawSquare_mem]
  rfl

theorem target2_mem (p : Plane) :
    p ∈ targetPiece 2 ↔ (-e ≤ p 0 ∧ p 0 ≤ d ∧ 0 ≤ p 1 ∧ p 1 ≤ h) ∧
      3 ≤ B p := by
  change p ∈ rawSquare ∩ hi (-h) (2*d) 3 ↔ _
  rw [mem_inter_iff, rawSquare_mem]
  rfl

theorem target3_mem (p : Plane) :
    p ∈ targetPiece 3 ↔ (-e ≤ p 0 ∧ p 0 ≤ d ∧ 0 ≤ p 1 ∧ p 1 ≤ h) ∧
      B p ≤ 3 ∧ C p ≤ 3 ∧ A p ≤ 0 := by
  change p ∈ rawSquare ∩ (lo (-h) (2*d) 3 ∩
    (lo (h*(1-2*q)) (2*(d+q)) 3 ∩ lo (h*(1-q)) q 0)) ↔ _
  rw [mem_inter_iff, rawSquare_mem]
  rfl

theorem piece0_match (p : Plane) : p ∈ targetPiece 0 ↔ p ∈ sourcePiece 0 := by
  rw [target0_mem, source0_mem]
  constructor
  · rintro ⟨⟨_, hx, hy, _⟩, _, hc, ha⟩
    have hb : -3 ≤ B p := by
      unfold B lin
      nlinarith only [hd_lt_three, mul_nonneg h_pos.le (sub_nonneg.mpr hx),
        mul_nonneg d_pos.le hy]
    exact ⟨⟨ha, hb, hc⟩, hy, hx⟩
  · rintro ⟨⟨ha, hb, hc⟩, hy, hx⟩
    obtain ⟨hb', _, hx', _, _, hy'⟩ := tri_limits p ha hb hc
    exact ⟨⟨by linarith [e_bounds.1, q_bounds.2], hx, hy,
      hy'.trans a_lt_h.le⟩, hb', hc, ha⟩

def translate (t : Plane) : Plane ≃ᵢ Plane where
  toEquiv :=
    { toFun := fun p => p + t
      invFun := fun p => p - t
      left_inv := by intro p; abel
      right_inv := by intro p; abel }
  isometry_toFun := Isometry.of_dist_eq (by
    intro p z
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    abel)

def halfTurn (t : Plane) : Plane ≃ᵢ Plane where
  toEquiv :=
    { toFun := fun p => t - p
      invFun := fun p => t - p
      left_inv := by intro p; abel
      right_inv := by intro p; abel }
  isometry_toFun := Isometry.of_dist_eq (by
    intro p z
    rw [dist_eq_norm, dist_eq_norm]
    have he : t - p - (t - z) = -(p - z) := by abel
    rw [he, norm_neg])

@[simp] theorem translate_apply (t p : Plane) : translate t p = p+t := rfl
@[simp] theorem translate_symm_apply (t p : Plane) : (translate t).symm p = p-t := rfl
@[simp] theorem halfTurn_apply (t p : Plane) : halfTurn t p = t-p := rfl
@[simp] theorem halfTurn_symm_apply (t p : Plane) : (halfTurn t).symm p = t-p := rfl

def rawMotion (i : Fin 4) : Plane ≃ᵢ Plane :=
  if i.val = 0 then IsometryEquiv.refl Plane
  else if i.val = 1 then halfTurn (point (2*d) h)
  else if i.val = 2 then translate (point (-2*e) h)
  else halfTurn 0

theorem flip1_forms (p : Plane) :
    A (point (2*d) h - p) = 3 - A p ∧
    B (point (2*d) h - p) = -B p ∧
    C (point (2*d) h - p) = 6 - C p := by
  have ha : A (point (2*d) h - p) = 3 - A p := by
    simp only [A, lin, PiLp.sub_apply, point_zero, point_one]
    nlinarith only [det_coeff]
  have hb : B (point (2*d) h - p) = -B p := by
    simp only [B, lin, PiLp.sub_apply, point_zero, point_one]
    ring
  exact ⟨ha, hb, by rw [C_eq, ha, hb, C_eq p]; ring⟩

theorem piece1_match (p : Plane) :
    p ∈ targetPiece 1 ↔ point (2*d) h - p ∈ sourcePiece 1 := by
  let z := point (2*d) h - p
  have hx : z 0 = 2*d - p 0 := by simp [z]
  have hy : z 1 = h - p 1 := by simp [z]
  obtain ⟨ha', hb', hc'⟩ := flip1_forms p
  change p ∈ targetPiece 1 ↔ z ∈ sourcePiece 1
  rw [target1_mem, source1_mem]
  change A z = 3 - A p at ha'
  change B z = -B p at hb'
  change C z = 6 - C p at hc'
  constructor
  · rintro ⟨⟨_, hxhi, _, hyhi⟩, hb, hc⟩
    have ha : A p ≤ 3 := by
      unfold A lin
      change aCoeff*p 0 + q*p 1 ≤ 3
      nlinarith only [a_d_q_h_lt_three, mul_nonneg a_pos.le (sub_nonneg.mpr hxhi),
        mul_nonneg q_pos.le (sub_nonneg.mpr hyhi)]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨ha, hb, hc⟩, hyz, hxz⟩
    obtain ⟨hbz, _, _, _, _, hyz'⟩ := tri_limits z ha hb hc
    have hb₁ : B p ≤ 3 := by linarith
    have hc₁ : 3 ≤ C p := by linarith
    have ha₁ : 0 ≤ A p := by linarith [C_eq p]
    have hxlo : -q ≤ p 0 := by
      nlinarith only [coord_x p, mul_nonneg d_pos.le ha₁,
        mul_nonneg q_pos.le (sub_nonneg.mpr hb₁)]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, hb₁, hc₁⟩
    · linarith [q_bounds.2, e_bounds.1]
    · linarith
    · linarith [a_lt_h]
    · linarith

theorem shift2_form (p : Plane) :
    B (p - point (-2*e) h) = B p - 6 := by
  have he := congrArg (fun x : ℝ => 2*h*x) d_add_e
  simp only [B, lin, PiLp.sub_apply, point_zero, point_one]
  nlinarith only [he, h_sq]

theorem piece2_match (p : Plane) :
    p ∈ targetPiece 2 ↔ p - point (-2*e) h ∈ sourcePiece 2 := by
  let z := p - point (-2*e) h
  have hx : z 0 = p 0 + 2*e := by simp [z]; ring
  have hy : z 1 = p 1 - h := by simp [z]
  have hb' : B z = B p - 6 := shift2_form p
  change p ∈ targetPiece 2 ↔ z ∈ sourcePiece 2
  rw [target2_mem, source2_mem]
  have upperLeft (hb : 3 ≤ B p) (hxlo : -e ≤ p 0) (hyhi : p 1 ≤ h) :
      p 0 ≤ d-e ∧ h/2 ≤ p 1 := by
    have hb0 : 3 ≤ -h * p 0 + 2*d*p 1 := hb
    have he := congrArg (fun x : ℝ => h*x) d_add_e
    constructor
    · have hn : 0 ≤ h * (d-e-p 0) := by
        nlinarith only [hb0, he, h_sq, mul_nonneg d_pos.le (sub_nonneg.mpr hyhi)]
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn h_pos)
    · have hn : 0 ≤ d * (2*p 1-h) := by
        nlinarith only [hb0, he, h_sq, mul_nonneg h_pos.le (show 0 ≤ p 0+e by linarith)]
      have := nonneg_of_mul_nonneg_right hn d_pos
      linarith
  constructor
  · rintro ⟨⟨hxlo, _, _, hyhi⟩, hb⟩
    obtain ⟨hxhi, hylo⟩ := upperLeft hb hxlo hyhi
    have hz_xlo : e ≤ z 0 := by linarith
    have hz_xhi : z 0 ≤ h := by linarith [d_add_e]
    have hz_ylo : -h/2 ≤ z 1 := by linarith
    have hz_yhi : z 1 ≤ 0 := by linarith
    have ha : 0 ≤ A z := by
      change 0 ≤ aCoeff*z 0 + q*z 1
      nlinarith only [a_e_gt_q_half, mul_nonneg a_pos.le (sub_nonneg.mpr hz_xlo),
        mul_nonneg q_pos.le (show 0 ≤ z 1+h/2 by linarith)]
    have hc : C z ≤ 3 := by
      have hch : cCoeff*h ≤ 3 := by
        unfold cCoeff
        have hh := congrArg (fun x : ℝ => q*x) h_sq
        nlinarith only [h_sq, hh, q_pos]
      change cCoeff*z 0 + 2*(d+q)*z 1 ≤ 3
      nlinarith only [hch, mul_nonneg c_pos.le (sub_nonneg.mpr hz_xhi),
        mul_nonneg (show 0 ≤ d+q by linarith [d_pos, q_pos]) (neg_nonneg.mpr hz_yhi)]
    exact ⟨⟨ha, by linarith, hc⟩, hz_yhi, hz_xlo⟩
  · rintro ⟨⟨_, hb, _⟩, hyhi, hxlo⟩
    have hb₁ : 3 ≤ B p := by linarith
    have hxlo' : -e ≤ p 0 := by linarith
    have hyhi' : p 1 ≤ h := by linarith
    obtain ⟨hxhi, hylo⟩ := upperLeft hb₁ hxlo' hyhi'
    exact ⟨⟨hxlo', by linarith [e_pos], by linarith [h_pos], hyhi'⟩, hb₁⟩

theorem piece3_match (p : Plane) : p ∈ targetPiece 3 ↔ 0 - p ∈ sourcePiece 3 := by
  let z := (0 : Plane) - p
  have hx : z 0 = -p 0 := by simp [z]
  have hy : z 1 = -p 1 := by simp [z]
  have ha' : A z = -A p := by simp [z, A, lin]; ring
  have hb' : B z = -B p := by simp [z, B, lin]; ring
  have hc' : C z = -C p := by simp [z, C, lin]; ring
  change p ∈ targetPiece 3 ↔ z ∈ sourcePiece 3
  rw [target3_mem, source3_mem]
  constructor
  · rintro ⟨⟨hxlo, _, hylo, _⟩, hb, _, ha⟩
    have hc : -3 ≤ C p := by
      change -3 ≤ cCoeff*p 0 + 2*(d+q)*p 1
      nlinarith only [c_e_lt_three, mul_nonneg c_pos.le (show 0 ≤ p 0+e by linarith),
        mul_nonneg (show 0 ≤ d+q by linarith [d_pos, q_pos]) hylo]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨ha, hb, _⟩, hylo, hxlo⟩
    have ha₁ : A p ≤ 0 := by linarith
    have hb₁ : B p ≤ 3 := by linarith
    have hc₁ : C p ≤ 3 := by linarith [C_eq p]
    have hy₁ : 0 ≤ p 1 := by linarith
    have hx₁ : p 0 ≤ 0 := by
      have ha₂ : aCoeff*p 0 + q*p 1 ≤ 0 := ha₁
      have hh : aCoeff*p 0 ≤ 0 := by nlinarith only [ha₂, mul_nonneg q_pos.le hy₁]
      exact nonpos_of_mul_nonpos_right hh a_pos
    have hyhi : p 1 ≤ h := by
      have hb₂ : -h*p 0 + 2*d*p 1 ≤ 3 := hb₁
      have hd : h < 2*d := by linarith [h_bounds.2, d_bounds.1]
      have hh : 0 ≤ d*(h-p 1) := by
        nlinarith only [hb₂, mul_nonneg h_pos.le (neg_nonneg.mpr hx₁),
          mul_nonneg h_pos.le (sub_nonneg.mpr hd.le), h_sq]
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh d_pos)
    exact ⟨⟨by linarith, by linarith [d_pos], hy₁, hyhi⟩, hb₁, hc₁, ha₁⟩

theorem raw_motion_mem (i : Fin 4) (p : Plane) :
    p ∈ targetPiece i ↔ (rawMotion i).symm p ∈ sourcePiece i := by
  fin_cases i
  · exact piece0_match p
  · exact piece1_match p
  · exact piece2_match p
  · exact piece3_match p

theorem raw_motion_image (i : Fin 4) :
    rawMotion i '' sourcePiece i = targetPiece i := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    apply (raw_motion_mem i _).2
    simpa using hz
  · intro hp
    exact ⟨(rawMotion i).symm p, (raw_motion_mem i p).1 hp,
      (rawMotion i).apply_symm_apply p⟩

end CurvedDudeney.Eta
