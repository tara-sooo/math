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
      left_inv := by intro p; simp
      right_inv := by intro p; simp }
  isometry_toFun := Isometry.of_dist_eq (by
    intro p z
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    abel)

def halfTurn (t : Plane) : Plane ≃ᵢ Plane where
  toEquiv :=
    { toFun := fun p => t - p
      invFun := fun p => t - p
      left_inv := by intro p; simp
      right_inv := by intro p; simp }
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
  have hx : z 0 = p 0 + 2*e := by simp [z]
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

/-! Nondegeneracy: strict rational interior witnesses, with no numerical
tolerance. Compactness follows from the exact coordinate bounds. -/

theorem lo_interior (a b c : ℝ) (p : Plane) (hp : lin a b p < c) :
    p ∈ interior (lo a b c) := by
  have hs : {x : Plane | lin a b x < c} ⊆ lo a b c := by
    intro x hx
    change lin a b x ≤ c
    exact le_of_lt hx
  exact interior_maximal hs (isOpen_lt (lin_continuous a b) continuous_const) hp

theorem hi_interior (a b c : ℝ) (p : Plane) (hp : c < lin a b p) :
    p ∈ interior (hi a b c) := by
  have hs : {x : Plane | c < lin a b x} ⊆ hi a b c := by
    intro x hx
    change c ≤ lin a b x
    exact le_of_lt hx
  exact interior_maximal hs (isOpen_lt continuous_const (lin_continuous a b)) hp

theorem tri_interior (p : Plane) (ha : 0 < A p) (hb : -3 < B p) (hc : C p < 3) :
    p ∈ interior rawTriangle := by
  rw [rawTriangle, interior_inter, interior_inter]
  exact ⟨⟨hi_interior _ _ _ p ha, hi_interior _ _ _ p hb⟩, lo_interior _ _ _ p hc⟩

theorem source_nondegenerate (i : Fin 4) : (interior (sourcePiece i)).Nonempty := by
  have ha₁ : (128/100 : ℝ) < h*(1-q) := coeff_bounds.1
  have ha₂ : h*(1-q) < 130/100 := coeff_bounds.2.1
  have hc₁ : (84/100 : ℝ) < h*(1-2*q) := coeff_bounds.2.2.1
  have hc₂ : h*(1-2*q) < 86/100 := coeff_bounds.2.2.2
  fin_cases i
  · refine ⟨point (3/10) (3/10), ?_⟩
    change point (3/10) (3/10) ∈ interior (rawTriangle ∩ (hi 0 1 0 ∩ lo 1 0 d))
    rw [interior_inter, interior_inter]
    refine ⟨tri_interior _ ?_ ?_ ?_, hi_interior _ _ _ _ ?_, lo_interior _ _ _ _ ?_⟩
    all_goals
      try unfold A
      try unfold B
      try unfold C
      simp only [lin, point_zero, point_one]
      nlinarith only [ha₁, ha₂, hc₁, hc₂, h_bounds.1, h_bounds.2,
        q_bounds.1, q_bounds.2, d_bounds.1, d_bounds.2, e_bounds.1, e_bounds.2]
  · refine ⟨point (6/5) (1/5), ?_⟩
    change point (6/5) (1/5) ∈ interior (rawTriangle ∩ (hi 0 1 0 ∩ hi 1 0 d))
    rw [interior_inter, interior_inter]
    refine ⟨tri_interior _ ?_ ?_ ?_, hi_interior _ _ _ _ ?_, hi_interior _ _ _ _ ?_⟩
    all_goals
      try unfold A
      try unfold B
      try unfold C
      simp only [lin, point_zero, point_one]
      nlinarith only [ha₁, ha₂, hc₁, hc₂, h_bounds.1, h_bounds.2,
        q_bounds.1, q_bounds.2, d_bounds.1, d_bounds.2, e_bounds.1, e_bounds.2]
  · refine ⟨point 1 (-3/10), ?_⟩
    change point 1 (-3/10) ∈ interior (rawTriangle ∩ (lo 0 1 0 ∩ hi 1 0 e))
    rw [interior_inter, interior_inter]
    refine ⟨tri_interior _ ?_ ?_ ?_, lo_interior _ _ _ _ ?_, hi_interior _ _ _ _ ?_⟩
    all_goals
      try unfold A
      try unfold B
      try unfold C
      simp only [lin, point_zero, point_one]
      nlinarith only [ha₁, ha₂, hc₁, hc₂, h_bounds.1, h_bounds.2,
        q_bounds.1, q_bounds.2, d_bounds.1, d_bounds.2, e_bounds.1, e_bounds.2]
  · refine ⟨point (2/5) (-2/5), ?_⟩
    change point (2/5) (-2/5) ∈ interior (rawTriangle ∩ (lo 0 1 0 ∩ lo 1 0 e))
    rw [interior_inter, interior_inter]
    refine ⟨tri_interior _ ?_ ?_ ?_, lo_interior _ _ _ _ ?_, lo_interior _ _ _ _ ?_⟩
    all_goals
      try unfold A
      try unfold B
      try unfold C
      simp only [lin, point_zero, point_one]
      nlinarith only [ha₁, ha₂, hc₁, hc₂, h_bounds.1, h_bounds.2,
        q_bounds.1, q_bounds.2, d_bounds.1, d_bounds.2, e_bounds.1, e_bounds.2]

theorem dist_sq_coords (p z : Plane) :
    dist p z ^ 2 = (p 0-z 0)^2 + (p 1-z 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

theorem rawTriangle_compact : IsCompact rawTriangle := by
  apply (isCompact_closedBall (0 : Plane) 4).of_isClosed_subset rawTriangle_closed
  intro p hp
  obtain ⟨ha, hb, hc⟩ := (rawTriangle_mem p).1 hp
  obtain ⟨_, _, hxlo, hxhi, hylo, hyhi⟩ := tri_limits p ha hb hc
  have hx₁ : -3 ≤ p 0 := by linarith [q_bounds.2]
  have hx₂ : p 0 ≤ 3 := by linarith [d_bounds.2, q_bounds.2]
  have hy₁ : -2 ≤ p 1 := by linarith [coeff_bounds.2.1]
  have hy₂ : p 1 ≤ 2 := by linarith [coeff_bounds.2.1]
  have hx : (p 0)^2 ≤ 9 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx₂) (show 0 ≤ p 0+3 by linarith)]
  have hy : (p 1)^2 ≤ 4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy₂) (show 0 ≤ p 1+2 by linarith)]
  have he := dist_sq_coords p 0
  simp at he
  change dist p 0 ≤ 4
  rw [dist_zero_right]
  by_contra! H
  have hh := mul_nonneg (sub_nonneg.mpr H.le)
    (show 0 ≤ ‖p‖+4 by positivity)
  nlinarith only [he, hx, hy, hh]

theorem source_compact (i : Fin 4) : IsCompact (sourcePiece i) :=
  rawTriangle_compact.of_isClosed_subset (source_closed i) (by
    intro p hp
    have hp' : p ∈ ⋃ j, sourcePiece j := mem_iUnion.mpr ⟨i, hp⟩
    rwa [source_cover] at hp')

/-! Common scale: the source frame rotates the standard triangle and
multiplies lengths by the same positive factor as the target frame. -/

theorem plane_ext {p z : Plane} (hx : p 0 = z 0) (hy : p 1 = z 1) : p = z := by
  ext i
  fin_cases i
  · exact hx
  · exact hy

theorem point_continuous {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => point (f x) (g x)) := by
  have he : (fun x => point (f x) (g x)) =
      fun x => f x • point 1 0 + g x • point 0 1 := by
    funext x
    apply plane_ext <;> simp
  rw [he]
  exact (hf.smul continuous_const).add (hg.smul continuous_const)

theorem norm_coeff : q^2 + aCoeff^2 = h := by
  have he := congrArg (fun x : ℝ => x*(1-q)^2) h_sq
  unfold aCoeff
  nlinarith only [he, q_relation]

theorem s_pos : 0 < equalAreaSide := by
  unfold equalAreaSide
  positivity

theorem s_sq : equalAreaSide^2 = h := by
  unfold equalAreaSide h
  exact Real.sq_sqrt (Real.sqrt_nonneg _)

def srcF (p : Plane) : Plane :=
  point (-q + q*p 0 + aCoeff*p 1) (aCoeff - aCoeff*p 0 + q*p 1)

def srcI (z : Plane) : Plane :=
  point ((q*(z 0+q)-aCoeff*(z 1-aCoeff))/h)
    ((aCoeff*(z 0+q)+q*(z 1-aCoeff))/h)

def tgtF (p : Plane) : Plane :=
  point (-e + equalAreaSide*p 0) (equalAreaSide*p 1)

def tgtI (z : Plane) : Plane :=
  point ((z 0+e)/equalAreaSide) (z 1/equalAreaSide)

theorem src_left_inv (p : Plane) : srcI (srcF p) = p := by
  apply plane_ext <;> simp only [srcF, srcI, point_zero, point_one]
  · apply (div_eq_iff (ne_of_gt h_pos)).2
    linear_combination (p 0)*norm_coeff
  · apply (div_eq_iff (ne_of_gt h_pos)).2
    linear_combination (p 1)*norm_coeff

theorem src_right_inv (z : Plane) : srcF (srcI z) = z := by
  apply plane_ext <;> simp only [srcF, srcI, point_zero, point_one]
  · field_simp [ne_of_gt h_pos]
    linear_combination (z 0+q)*norm_coeff
  · field_simp [ne_of_gt h_pos]
    linear_combination (z 1-aCoeff)*norm_coeff

theorem tgt_left_inv (p : Plane) : tgtI (tgtF p) = p := by
  apply plane_ext <;> simp only [tgtF, tgtI, point_zero, point_one]
  all_goals field_simp [ne_of_gt s_pos] <;> ring

theorem tgt_right_inv (z : Plane) : tgtF (tgtI z) = z := by
  apply plane_ext <;> simp only [tgtF, tgtI, point_zero, point_one]
  all_goals field_simp [ne_of_gt s_pos] <;> ring

def sourceFrame : Plane ≃ₜ Plane where
  toEquiv :=
    { toFun := srcF
      invFun := srcI
      left_inv := src_left_inv
      right_inv := src_right_inv }
  continuous_toFun := by unfold srcF; apply point_continuous <;> fun_prop
  continuous_invFun := by unfold srcI; apply point_continuous <;> fun_prop

def targetFrame : Plane ≃ₜ Plane where
  toEquiv :=
    { toFun := tgtF
      invFun := tgtI
      left_inv := tgt_left_inv
      right_inv := tgt_right_inv }
  continuous_toFun := by unfold tgtF; apply point_continuous <;> fun_prop
  continuous_invFun := by unfold tgtI; apply point_continuous <;> fun_prop

theorem nonneg_eq_sq (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (he : x^2 = y^2) : x = y := by
  have hp : (x-y)*(x+y)=0 := by nlinarith only [he]
  rcases mul_eq_zero.mp hp with hp | hp <;> linarith

theorem sourceFrame_dist (p z : Plane) :
    dist (sourceFrame p) (sourceFrame z) = equalAreaSide * dist p z := by
  apply nonneg_eq_sq _ _ dist_nonneg (mul_nonneg s_pos.le dist_nonneg)
  change dist (srcF p) (srcF z)^2 = (equalAreaSide * dist p z)^2
  rw [mul_pow, s_sq, dist_sq_coords, dist_sq_coords]
  simp only [srcF, point_zero, point_one]
  linear_combination ((p 0-z 0)^2+(p 1-z 1)^2)*norm_coeff

theorem targetFrame_dist (p z : Plane) :
    dist (targetFrame p) (targetFrame z) = equalAreaSide * dist p z := by
  apply nonneg_eq_sq _ _ dist_nonneg (mul_nonneg s_pos.le dist_nonneg)
  change dist (tgtF p) (tgtF z)^2 = (equalAreaSide * dist p z)^2
  rw [mul_pow, dist_sq_coords, dist_sq_coords]
  simp only [tgtF, point_zero, point_one]
  ring

theorem src_A (p : Plane) : A (srcF p) = h*p 1 := by
  change aCoeff*srcF p 0+q*srcF p 1 = _
  simp only [srcF, point_zero, point_one]
  linear_combination (p 1)*norm_coeff

theorem src_B (p : Plane) : B (srcF p) = 3-3*p 0-h*p 1 := by
  have hL : h*q+2*d*aCoeff = 3 := by
    unfold aCoeff
    nlinarith only [det_coeff]
  have hV : -h*aCoeff+2*d*q = -h := by
    have he := congrArg (fun x : ℝ => x*(1-q)) h_sq
    unfold aCoeff d
    nlinarith only [he, q_relation]
  simp only [B, lin, srcF, point_zero, point_one]
  linear_combination (1-p 0)*hL+(p 1)*hV

theorem src_C (p : Plane) : C (srcF p) = 3-3*p 0+h*p 1 := by
  rw [C_eq, src_A, src_B]
  ring

theorem sourceFrame_triangle : sourceFrame ⁻¹' rawTriangle = triangle := by
  ext p
  change srcF p ∈ rawTriangle ↔ _
  rw [rawTriangle_mem, src_A, src_B, src_C]
  change (0 ≤ h*p 1 ∧ -3 ≤ 3-3*p 0-h*p 1 ∧ 3-3*p 0+h*p 1 ≤ 3) ↔
    (0 ≤ p 1 ∧ p 1 ≤ h*p 0 ∧ p 1 ≤ h*(2-p 0))
  have hhh : h*h=3 := by nlinarith only [h_sq]
  have h0 : h*(h*p 0)=3*p 0 := by rw [← mul_assoc, hhh]
  have h2 : h*(h*(2-p 0))=3*(2-p 0) := by rw [← mul_assoc, hhh]
  constructor
  · rintro ⟨ha,hb,hc⟩
    refine ⟨nonneg_of_mul_nonneg_right ha h_pos, ?_, ?_⟩
    · have hh : 0 ≤ h*(h*p 0-p 1) := by nlinarith only [hc,h0]
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh h_pos)
    · have hh : 0 ≤ h*(h*(2-p 0)-p 1) := by nlinarith only [hb,h2]
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh h_pos)
  · rintro ⟨ha,hb,hc⟩
    have hb' := mul_le_mul_of_nonneg_left hb h_pos.le
    have hc' := mul_le_mul_of_nonneg_left hc h_pos.le
    rw [h0] at hb'
    rw [h2] at hc'
    exact ⟨mul_nonneg h_pos.le ha, by linarith, by linarith⟩

theorem targetFrame_square : targetFrame ⁻¹' rawSquare = square equalAreaSide := by
  ext p
  change tgtF p ∈ rawSquare ↔ _
  rw [rawSquare_mem]
  simp only [tgtF, point_zero, point_one]
  change (-e ≤ -e+equalAreaSide*p 0 ∧ -e+equalAreaSide*p 0 ≤ d ∧
    0 ≤ equalAreaSide*p 1 ∧ equalAreaSide*p 1 ≤ h) ↔
    (0 ≤ p 0 ∧ p 0 ≤ equalAreaSide ∧ 0 ≤ p 1 ∧ p 1 ≤ equalAreaSide)
  have hh : equalAreaSide*equalAreaSide=h := by nlinarith only [s_sq]
  constructor
  · rintro ⟨ha,hb,hc,hd⟩
    have ha' : 0 ≤ equalAreaSide*p 0 := by linarith
    refine ⟨nonneg_of_mul_nonneg_right ha' s_pos, ?_, nonneg_of_mul_nonneg_right hc s_pos, ?_⟩
    · have hz : 0 ≤ equalAreaSide*(equalAreaSide-p 0) := by
        nlinarith only [hb, hh, d_add_e]
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hz s_pos)
    · have hz : 0 ≤ equalAreaSide*(equalAreaSide-p 1) := by nlinarith only [hd,hh]
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hz s_pos)
  · rintro ⟨ha,hb,hc,hd⟩
    have hb' := mul_le_mul_of_nonneg_left hb s_pos.le
    have hd' := mul_le_mul_of_nonneg_left hd s_pos.le
    rw [hh] at hb' hd'
    have ha' := mul_nonneg s_pos.le ha
    exact ⟨by linarith, by linarith [d_add_e], mul_nonneg s_pos.le hc, hd'⟩

def normalizedPiece (i : Fin 4) : Set Plane := sourceFrame ⁻¹' sourcePiece i
def normalizedTarget (i : Fin 4) : Set Plane := targetFrame ⁻¹' targetPiece i

def normalizedMotionEquiv (i : Fin 4) : Plane ≃ Plane :=
  sourceFrame.toEquiv.trans ((rawMotion i).toEquiv.trans targetFrame.symm.toEquiv)

def normalizedMotion (i : Fin 4) : Plane ≃ᵢ Plane where
  toEquiv := normalizedMotionEquiv i
  isometry_toFun := Isometry.of_dist_eq (by
    intro p z
    have he : dist (targetFrame (normalizedMotionEquiv i p))
        (targetFrame (normalizedMotionEquiv i z)) =
        dist (sourceFrame p) (sourceFrame z) := by
      change dist (targetFrame (targetFrame.symm (rawMotion i (sourceFrame p))))
        (targetFrame (targetFrame.symm (rawMotion i (sourceFrame z)))) = _
      rw [targetFrame.apply_symm_apply, targetFrame.apply_symm_apply]
      exact (rawMotion i).isometry_toFun.dist_eq _ _
    rw [targetFrame_dist, sourceFrame_dist] at he
    exact mul_left_cancel₀ (ne_of_gt s_pos) he)

theorem normalizedMotion_apply (i : Fin 4) (p : Plane) :
    normalizedMotion i p = targetFrame.symm (rawMotion i (sourceFrame p)) := rfl

theorem normalized_image (i : Fin 4) :
    normalizedMotion i '' normalizedPiece i = normalizedTarget i := by
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    change targetFrame (normalizedMotion i z) ∈ targetPiece i
    rw [normalizedMotion_apply, targetFrame.apply_symm_apply, ← raw_motion_image i]
    exact ⟨sourceFrame z,hz,rfl⟩
  · intro hp
    have hp' : targetFrame p ∈ targetPiece i := hp
    rw [← raw_motion_image i] at hp'
    obtain ⟨z,hz,hg⟩ := hp'
    refine ⟨sourceFrame.symm z, ?_, ?_⟩
    · change sourceFrame (sourceFrame.symm z) ∈ sourcePiece i
      simpa using hz
    · rw [normalizedMotion_apply, sourceFrame.apply_symm_apply, hg, targetFrame.symm_apply_apply]

theorem normalized_source_cover : (⋃ i, normalizedPiece i) = triangle := by
  ext p
  simp only [mem_iUnion, normalizedPiece, mem_preimage]
  rw [← mem_iUnion, source_cover]
  change p ∈ sourceFrame ⁻¹' rawTriangle ↔ _
  rw [sourceFrame_triangle]

theorem normalized_target_cover : (⋃ i, normalizedMotion i '' normalizedPiece i) =
    square equalAreaSide := by
  simp_rw [normalized_image]
  ext p
  simp only [mem_iUnion, normalizedTarget, mem_preimage]
  rw [← mem_iUnion, target_cover]
  change p ∈ targetFrame ⁻¹' rawSquare ↔ _
  rw [targetFrame_square]

theorem normalized_source_disjoint : Pairwise (fun i j : Fin 4 =>
    Disjoint (interior (normalizedPiece i)) (interior (normalizedPiece j))) := by
  intro i j hij
  rw [normalizedPiece, normalizedPiece, ← sourceFrame.preimage_interior, ← sourceFrame.preimage_interior]
  rw [Set.disjoint_left]
  intro p hp hq
  exact Set.disjoint_left.mp (source_disjoint hij) hp hq

theorem normalized_target_disjoint : Pairwise (fun i j : Fin 4 =>
    Disjoint (interior (normalizedMotion i '' normalizedPiece i))
      (interior (normalizedMotion j '' normalizedPiece j))) := by
  intro i j hij
  rw [normalized_image, normalized_image, normalizedTarget, normalizedTarget,
    ← targetFrame.preimage_interior, ← targetFrame.preimage_interior]
  rw [Set.disjoint_left]
  intro p hp hq
  exact Set.disjoint_left.mp (target_disjoint hij) hp hq

theorem normalized_compact (i : Fin 4) : IsCompact (normalizedPiece i) :=
  sourceFrame.isCompact_preimage.2 (source_compact i)

theorem normalized_nondegenerate (i : Fin 4) : (interior (normalizedPiece i)).Nonempty := by
  obtain ⟨z,hz⟩ := source_nondegenerate i
  refine ⟨sourceFrame.symm z, ?_⟩
  rw [normalizedPiece, ← sourceFrame.preimage_interior]
  change sourceFrame (sourceFrame.symm z) ∈ interior (sourcePiece i)
  simpa using hz

theorem src_affine (p z : Plane) (u v : ℝ) (huv : u+v=1) :
    srcF (u • p + v • z) = u • srcF p + v • srcF z := by
  apply plane_ext <;> simp only [srcF, point_zero, point_one, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  · linear_combination q*huv
  · linear_combination -aCoeff*huv

theorem normalized_convex (i : Fin 4) : Convex ℝ (normalizedPiece i) := by
  rw [convex_iff_add_mem]
  intro p hp z hz u v hu hv huv
  change srcF (u • p + v • z) ∈ sourcePiece i
  rw [src_affine _ _ _ _ huv]
  exact (convex_iff_add_mem.mp (source_convex i)) hp hz hu hv huv

/-- Topology interface for a compact convex plane region with nonempty ambient
interior; the proof below discharges it independently of Alpha. -/
def ConvexJordanBridge : Prop :=
  ∀ S : Set Plane, Convex ℝ S → IsCompact S → (interior S).Nonempty → IsJordanPiece S

theorem upper_of_convexJordan (bridge : ConvexJordanBridge) : UpperBound := by
  refine ⟨normalizedPiece, normalizedMotion, ?_, normalized_source_cover,
    normalized_target_cover, normalized_source_disjoint, normalized_target_disjoint⟩
  intro i
  exact bridge _ (normalized_convex i) (normalized_compact i) (normalized_nondegenerate i)

#print axioms upper_of_convexJordan


/-- The frontier of a compact convex region with interior is an embedded circle.
The ambient homeomorphism is supplied by Mathlib's convex gauge rescaling. -/
theorem convex_frontier_jordan {S : Set Plane} (hc : Convex ℝ S)
    (hk : IsCompact S) (hne : (interior S).Nonempty) :
    IsJordanCurve (frontier S) := by
  obtain ⟨F, _, _, hfront⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne hk.isBounded
  refine ⟨fun x => F.symm (x : Plane), F.symm.continuous.comp continuous_subtype_val,
    F.symm.injective.comp Subtype.val_injective, ?_⟩
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    have hx : (x : Plane) ∈ F '' frontier S := by
      rw [hfront]
      exact x.property
    obtain ⟨z,hz,hF⟩ := hx
    have he : F.symm (x : Plane) = z := by rw [← hF, F.symm_apply_apply]
    change F.symm (x : Plane) ∈ frontier S
    rwa [he]
  · intro hp
    have hFp : F p ∈ Metric.sphere (0 : Plane) (1 : ℝ) := by
      rw [← hfront]
      exact ⟨p,hp,rfl⟩
    exact ⟨⟨F p,hFp⟩, F.symm_apply_apply p⟩

/-- A ray extending from an interior reference point through an exterior point
stays exterior by convexity. Its unboundedness rules out every exterior point
from the bounded-component definition of Jordan interior. -/
theorem exterior_component_unbounded {S : Set Plane} (hc : Convex ℝ S)
    (hclosed : IsClosed S) {a x : Plane} (ha : a ∈ S) (hx : x ∉ S) :
    ¬ Bornology.IsBounded (connectedComponentIn (frontier S)ᶜ x) := by
  have hfr : frontier S ⊆ S := by
    rw [frontier, hclosed.closure_eq]
    exact sdiff_subset
  let ray : Set Plane := (fun t : ℝ => a+t • (x-a)) '' Set.Ici 1
  have hray : ray ⊆ Sᶜ := by
    rintro y ⟨t,ht,rfl⟩
    change 1 ≤ t at ht
    intro hy
    have ht0 : 0 < t := by linarith
    have hi : (1 : ℝ)/t ≤ 1 := (div_le_iff₀ ht0).2 (by simpa using ht)
    have hj : 0 ≤ (1 : ℝ)/t := div_nonneg (by norm_num) ht0.le
    have hx' := (convex_iff_add_mem.mp hc) ha hy
      (sub_nonneg.mpr hi) hj (show (1-1/t)+1/t=1 by ring)
    have he : (1-1/t) • a+(1/t) • (a+t • (x-a)) = x := by
      apply plane_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] <;>
        field_simp [ne_of_gt ht0] <;> ring
    rw [he] at hx'
    exact hx hx'
  have hpre : IsPreconnected ray := by
    have hh : Convex ℝ (Ici (1 : ℝ)) := convex_Ici _
    exact hh.isPreconnected.image _ (by fun_prop)
  have hxray : x ∈ ray := ⟨1, (show (1 : ℝ) ∈ Ici 1 by change (1 : ℝ) ≤ 1; norm_num), by apply plane_ext <;> simp <;> ring⟩
  have hsub : ray ⊆ (frontier S)ᶜ := fun _ hy hf => hray hy (hfr hf)
  have hrc := hpre.subset_connectedComponentIn hxray hsub
  intro hbounded
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall a).1 hbounded
  have hxne : x ≠ a := by
    intro H
    apply hx
    rwa [H]
  have hn : 0 < ‖x-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxne)
  let t : ℝ := 1+|R|/‖x-a‖
  have ht : 1 ≤ t := by
    dsimp [t]
    linarith [div_nonneg (abs_nonneg R) hn.le]
  have hmem : a+t • (x-a) ∈ ray := ⟨t,ht,rfl⟩
  have hball := hR (hrc hmem)
  change dist (a+t • (x-a)) a ≤ R at hball
  have he : a+t • (x-a)-a = t • (x-a) := by
    apply plane_ext <;> simp <;> ring
  rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ t)] at hball
  have htcalc : t*‖x-a‖ = ‖x-a‖+|R| := by
    dsimp [t]
    field_simp [ne_of_gt hn] <;> ring
  rw [htcalc] at hball
  linarith [le_abs_self R]

theorem convex_jordanInside_eq {S : Set Plane} (hc : Convex ℝ S)
    (hk : IsCompact S) (hne : (interior S).Nonempty) :
    jordanInside (frontier S) = interior S := by
  have hclosed := hk.isClosed
  have hfront : frontier S = S \ interior S := by rw [frontier,hclosed.closure_eq]
  have hcomp : (frontier S)ᶜ = interior S ∪ Sᶜ := by
    rw [hfront]
    ext p
    simp
    tauto
  have hdis : Disjoint (interior S) Sᶜ := by
    rw [Set.disjoint_left]
    intro p hp hn
    exact hn (interior_subset hp)
  obtain ⟨a,ha⟩ := hne
  ext x
  change (x ∉ frontier S ∧ Bornology.IsBounded (connectedComponentIn (frontier S)ᶜ x)) ↔
    x ∈ interior S
  constructor
  · rintro ⟨hx,hb⟩
    have hx' : x ∈ interior S ∪ Sᶜ := by
      rw [← hcomp]
      exact hx
    rcases hx' with hx' | hx'
    · exact hx'
    · exact (exterior_component_unbounded hc hclosed (interior_subset ha) hx' hb).elim
  · intro hx
    have hx' : x ∈ (frontier S)ᶜ := by
      rw [hcomp]
      exact Or.inl hx
    refine ⟨hx', ?_⟩
    have hs : connectedComponentIn (frontier S)ᶜ x ⊆ interior S ∪ Sᶜ := by
      rw [← hcomp]
      exact connectedComponentIn_subset _ _
    have hcsub := IsPreconnected.subset_left_of_subset_union isOpen_interior
      hclosed.isOpen_compl hdis hs ⟨x,mem_connectedComponentIn hx',hx⟩
      isPreconnected_connectedComponentIn
    exact hk.isBounded.subset (hcsub.trans interior_subset)

theorem convexJordan : ConvexJordanBridge := by
  intro S hc hk hne
  refine ⟨frontier S, convex_frontier_jordan hc hk hne, ?_⟩
  rw [convex_jordanInside_eq hc hk hne, frontier, hk.isClosed.closure_eq]
  exact (Set.sdiff_union_of_subset interior_subset).symm

/-- The audited upper bound, without any external proof parameters. -/
theorem upper : UpperBound := upper_of_convexJordan convexJordan

#print axioms upper

end CurvedDudeney.Eta
