import Mathlib

/-!
Finite cut parity and scalar radical elimination for the direct exterior route.
The cut lemma is independent of any surface or metric assumptions. The leaf
property is a property of a chosen side-graph forest, not a geometric supply.
-/
set_option autoImplicit false

namespace CurvedDudeney.Direct.Integration

def crossing (a b : Bool) : Nat := if a = b then 0 else 1

def lastVertex (a : Bool) : List Bool → Bool
  | [] => a
  | b :: bs => lastVertex b bs

def crossingCount (a : Bool) : List Bool → Nat
  | [] => 0
  | b :: bs => crossing a b + crossingCount b bs

/-- The mod-two boundary of a walk depends only on its endpoints. -/
theorem crossing_parity (a : Bool) (xs : List Bool) :
    crossingCount a xs % 2 = crossing a (lastVertex a xs) := by
  induction xs generalizing a with
  | nil => simp [crossingCount, lastVertex, crossing]
  | cons b bs ih =>
    simp only [crossingCount, lastVertex]
    rw [Nat.add_mod, ih b]
    cases h : lastVertex b bs <;> cases a <;> cases b <;> decide

theorem closed_walk_even (a : Bool) (xs : List Bool)
    (h : lastVertex a xs = a) : crossingCount a xs % 2 = 0 := by
  rw [crossing_parity, h]
  simp [crossing]

/-- No cut can be supported on a side forest, if every side walk is closed
after identifying its tips. The even-count hypothesis counts occurrences;
for selected non-loop edges it is the same as counting distinct edges.
The forest leaf and occurrence-identification obligations are separate. -/
theorem no_cut_supported_on_forest {E S : Type} [DecidableEq E]
    (selected cut : Finset E) (incident : S → E → Prop)
    [∀ s, DecidablePred (incident s)]
    (sub : cut ⊆ selected)
    (leaf : ∀ f : Finset E, f ⊆ selected → f.Nonempty →
      ∃ s : S, (f.filter (incident s)).card = 1)
    (even : ∀ s : S, (cut.filter (incident s)).card % 2 = 0) :
    cut = ∅ := by
  by_contra ne
  obtain ⟨s, hs⟩ := leaf cut sub (Finset.nonempty_iff_ne_empty.mpr ne)
  have h := even s
  omega

/-- R3: the scalar equation from the (u,v,k) Hermitian minor forces both
rational coefficients to vanish. The input is irrationality, not any
assumption about geometric realizability. -/
theorem radical_scalar (h : ℝ) (irr : ∀ r : ℚ, h ≠ (r : ℝ))
    (p q : ℚ) (eq : (p : ℝ)^2 = h * (q : ℝ)^2) : p = 0 ∧ q = 0 := by
  by_cases hq : q = 0
  · subst q
    have hz : (p : ℝ)^2 = 0 := by simpa using eq
    have hp : (p : ℝ) = 0 := by
      by_contra hn
      exact (pow_ne_zero 2 hn) hz
    exact ⟨by exact_mod_cast hp, rfl⟩
  · exfalso
    apply irr (p^2 / q^2)
    push_cast
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    apply (eq_div_iff (pow_ne_zero 2 hq')).2
    exact eq.symm

/-- The remaining (u,k,k') minor. -/
theorem radical_kernel_pair (h x : ℝ) (hp : 0 < h)
    (eq : -h * x^2 / 2 = 0) : x = 0 := by
  have hz : h * x^2 = 0 := by linarith
  have hx : x^2 = 0 := (mul_eq_zero.mp hz).resolve_left (ne_of_gt hp)
  by_contra hn
  exact (pow_ne_zero 2 hn) hx

/-- R4 parallel gap consequence after expansion of the ordered skew form.
Positive base and nonnegative intervening lengths rule out equal signs.
The signs are encoded by the order of the two occurrences. -/
theorem parallel_gap (a x y : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (s t : Bool)
    (eq : (if s then a + 2*x else -(a + 2*x)) +
          (if t then a + 2*y else -(a + 2*y)) = 0) :
    s ≠ t ∧ x = y := by
  cases s <;> cases t <;> simp at eq ⊢ <;> linarith

end CurvedDudeney.Direct.Integration
