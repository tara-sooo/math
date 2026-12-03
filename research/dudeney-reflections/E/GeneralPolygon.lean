import Mathlib

/-! Independent sixth-round lemmas. No use of the external dissection proof.
The orbit lemma is an algebraic interface; extracting actual local angular
charges from polygonal pieces is a separate geometric proof. -/
namespace DudeneyReflections.E.Round6

open Set
open scoped BigOperators

/-- A finite list of transported local charges preserves the sum in every
class, even for non-free actions, repeated locations, and split corners. -/
theorem orbit_charge_transport {I X Q G : Type*} [Fintype I] [DecidableEq Q] [AddCommMonoid G]
    (q : X → Q) (src dst : I → X) (w : I → G)
    (h : ∀ i, q (src i) = q (dst i)) (c : Q) :
    (∑ i, if q (src i) = c then w i else 0) =
      ∑ i, if q (dst i) = c then w i else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro i _
  rw [h i]

/-- Arithmetic of an orbit containing t regular n-gon corners and s
square corners. All other local angular charges are multiples of pi. -/
theorem charge_dvd (n t s : ℕ) (h : 2*n ∣ 4*t+n*s) : n ∣ 4*t := by
  have h' : n ∣ 4*t+n*s := dvd_trans (by exact dvd_mul_left n 2) h
  exact (Nat.dvd_add_iff_left (dvd_mul_right n s)).mpr h'

theorem charge_coprime (n t s : ℕ) (hn : Nat.Coprime n 4)
    (h : 2*n ∣ 4*t+n*s) : n ∣ t :=
  hn.dvd_of_dvd_mul_left (charge_dvd n t s h)

theorem charge_all_corners (n t s : ℕ) (hn : Nat.Coprime n 4)
    (ht : 0 < t) (hb : t ≤ n) (h : 2*n ∣ 4*t+n*s) : t = n :=
  le_antisymm hb (Nat.le_of_dvd ht (charge_coprime n t s hn h))

theorem charge_square_even (n t s : ℕ) (hn : 0 < n) (ht : t = 0 ∨ t = n)
    (h : 2*n ∣ 4*t+n*s) : 2 ∣ s := by
  obtain ⟨z,hz⟩ := h
  rcases ht with ht | ht
  · subst t
    have he : n*s = n*(2*z) := by simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hz
    have hs : s = 2*z := Nat.eq_of_mul_eq_mul_left hn he
    exact ⟨z,hs⟩
  · subst t
    have he : n*(4+s) = n*(2*z) := by
      calc
        n*(4+s) = 4*n+n*s := by ring
        _ = (2*n)*z := hz
        _ = n*(2*z) := by ring
    have hs : 4+s = 2*z := Nat.eq_of_mul_eq_mul_left hn he
    omega

/-- Finite small orbit test for the exceptional regular polygon orders.
A positive orbit with at most four T corners implies n divides one of
4,8,12,16. In particular a pentagon cannot have such an orbit. -/
theorem small_orbit_order (n t s : ℕ) (hn : 5 ≤ n)
    (ht : 0 < t) (hb : t ≤ 4) (h : 2*n ∣ 4*t+n*s) :
    n = 6 ∨ n = 8 ∨ n = 12 ∨ n = 16 := by
  have hd := charge_dvd n t s h
  have hn' : n ≤ 16 := (Nat.le_of_dvd (by omega : 0 < 4*t) hd).trans (by omega)
  interval_cases n <;> omega

/-- Strict area bound for circumradius R regular n-gon from its
standard fan area formula. n is real here, so the inequality is reusable. -/
theorem regular_fan_area_gt (n R : ℝ) (hn : 4 < n) (hR : 0 < R) :
    2*R^2 < n*R^2*Real.sin (2*Real.pi/n)/2 := by
  have hn0 : 0 < n := by linarith
  have h0 : 0 < 4/n := div_pos (by norm_num) hn0
  have h1 : 4/n < 1 := (div_lt_one hn0).2 hn
  have hs := Real.lt_sin_mul h0 h1
  have he : Real.pi/2*(4/n) = 2*Real.pi/n := by ring
  rw [he] at hs
  have hp := mul_lt_mul_of_pos_left hs hn0
  rw [mul_div_cancel₀ _ hn0.ne'] at hp
  have hp' := mul_lt_mul_of_pos_right hp (sq_pos_of_pos hR)
  nlinarith

/-- A pair of points of squared separation >4R² cannot both lie
in a disk of radius R. -/
theorem disk_separation {X : Type*} [MetricSpace X] (o x y : X) (R : ℝ)
    (hR : 0 ≤ R) (hx : dist x o ≤ R) (hy : dist y o ≤ R)
    (hd : 4*R^2 < dist x y ^ 2) : False := by
  have hxy : dist x y ≤ 2*R := by
    have ht := dist_triangle x o y
    rw [dist_comm o y] at ht
    linarith
  have hp := mul_nonneg (sub_nonneg.mpr hxy)
    (show 0 ≤ 2*R+dist x y by positivity)
  nlinarith

/-- Generic dissection packing bound, directly on two actual covers and
arbitrary metric isometry equivalences. Works in either direction. -/
theorem dissection_packing {I J X : Type*} [Fintype I] [Fintype J] [MetricSpace X]
    (P : J → Set X) (g : J → X ≃ᵢ X) (A B : Set X)
    (hA : (⋃ j, P j) = A) (hB : (⋃ j, g j '' P j) = B)
    (v : I → X) (D : ℝ) (hv : ∀ i, v i ∈ A)
    (hsep : ∀ i l, i ≠ l → D < dist (v i) (v l))
    (hdiam : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ D) :
    Fintype.card I ≤ Fintype.card J := by
  classical
  have hc : ∀ i, ∃ j, v i ∈ P j := by
    intro i
    have hi := hv i
    rw [← hA] at hi
    exact mem_iUnion.mp hi
  choose f hf using hc
  apply Fintype.card_le_of_injective f
  intro i l he
  by_contra hn
  have hi : g (f i) (v i) ∈ B := by
    rw [← hB]
    exact mem_iUnion.mpr ⟨f i, ⟨v i,hf i,rfl⟩⟩
  have hl : g (f i) (v l) ∈ B := by
    rw [← hB,he]
    exact mem_iUnion.mpr ⟨f l, ⟨v l,hf l,rfl⟩⟩
  have hd := hdiam _ hi _ hl
  rw [(g (f i)).dist_eq] at hd
  exact (not_lt_of_ge hd) (hsep i l hn)

/-- If every motion fixes the disk center, the rearranged pieces
cannot leave the disk. This is independent of cut topology. -/
theorem common_center_cover {J X : Type*} [MetricSpace X]
    (P : J → Set X) (g : J → X ≃ᵢ X) (A B : Set X)
    (hA : (⋃ j, P j) = A) (hB : (⋃ j, g j '' P j) = B)
    (o : X) (R : ℝ) (hfix : ∀ j, g j o = o)
    (hsource : ∀ x ∈ A, dist x o ≤ R) :
    ∀ y ∈ B, dist y o ≤ R := by
  intro y hy
  rw [← hB] at hy
  obtain ⟨j,x,hx,rfl⟩ := mem_iUnion.mp hy
  have ha : x ∈ A := by
    rw [← hA]
    exact mem_iUnion.mpr ⟨j,hx⟩
  rw [← hfix j,(g j).dist_eq]
  exact hsource x ha

/-- The exceptional order 6, 12 or 16 restricts the positive corner count. -/
theorem six_or_twelve_small_charge (n t s : ℕ) (hn : n = 6 ∨ n = 12)
    (ht : 0 < t) (hb : t ≤ 4) (h : 2*n ∣ 4*t+n*s) : t = 3 := by
  have hd := charge_dvd n t s h
  rcases hn with rfl | rfl <;> omega

theorem sixteen_small_charge (t s : ℕ) (ht : 0 < t) (hb : t ≤ 4)
    (h : 32 ∣ 4*t+16*s) : t = 4 ∧ ¬ 2 ∣ s := by
  have hd : 16 ∣ 4*t := charge_dvd 16 t s (by simpa using h)
  omega

theorem eight_small_charge (t s : ℕ) (ht : 0 < t) (hb : t ≤ 4)
    (h : 16 ∣ 4*t+8*s) :
    (t = 2 ∧ ¬ 2 ∣ s) ∨ (t = 4 ∧ 2 ∣ s) := by
  have hd : 8 ∣ 4*t := charge_dvd 8 t s (by simpa using h)
  omega

/-- If corner averages and uniform-area second moments agree, these
scalar formulas contradict area > 2R² when the fan cosine is nonnegative.
m=1 for an invariant squared distance to a line; m=2 for a point.
The moment identities themselves are supplied by geometry. -/
theorem moment_pair_obstruction (R A c m p q : ℝ)
    (hA : 2*R^2 < A) (hc : 0 ≤ c) (hm : 0 < m)
    (hv : p+m*R^2/2 = q+m*A/4)
    (hi : p+m*(2+c)*R^2/12 = q+m*A/12) : False := by
  have he : m*(2*A-(4-c)*R^2)=0 := by
    linear_combination 12*hi - 12*hv
  have he' : 2*A-(4-c)*R^2=0 :=
    (mul_eq_zero.mp he).resolve_left hm.ne'
  nlinarith [mul_nonneg hc (sq_nonneg R)]

/-- A centered circumradius-one equilateral triangle cannot have the same
radial support and second moment as an equal-area square. a = square
circumradius, c = displacement of square center, h = sqrt 3. -/
theorem triangle_radial_gap (h a c : ℝ) (hh : h^2=3) (hupper : h<7/4)
    (_ha : 0≤a) (_hc : 0≤c) (ha2 : a^2=3*h/8) (hc2 : c^2=(2-h)/8) :
    a+c<1 := by
  by_contra! hbad
  have hs : 0≤(a+c-1)*(a+c+1) :=
    mul_nonneg (by linarith) (by linarith)
  have hp : 3-h ≤ 8*a*c := by nlinarith
  have hpos : 0≤8*a*c+(3-h) := by nlinarith [mul_nonneg _ha _hc]
  have hp' := mul_nonneg (sub_nonneg.mpr hp) hpos
  have hhprod : 64*a^2*c^2=6*h-9 := by
    rw [ha2,hc2]
    nlinarith
  nlinarith


#print axioms orbit_charge_transport
#print axioms charge_dvd
#print axioms charge_coprime
#print axioms charge_all_corners
#print axioms charge_square_even
#print axioms small_orbit_order
#print axioms regular_fan_area_gt
#print axioms disk_separation
#print axioms dissection_packing
#print axioms common_center_cover
#print axioms six_or_twelve_small_charge
#print axioms sixteen_small_charge
#print axioms eight_small_charge
#print axioms moment_pair_obstruction
#print axioms triangle_radial_gap
end DudeneyReflections.E.Round6
