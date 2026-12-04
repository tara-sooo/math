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

end CurvedDudeney.Eta
