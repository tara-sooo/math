import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Per-component Euler ledger computed from finite physical dart incidence.
The input consists of *named endpoints* and two boundary bijections.
Former vertices are allowed to have resource zero, including auxiliary
subdivisions of an intact circle. An internal cut vertex occurs twice among
rectangle ends and an external one occurs once. Rectangle edges need not
have distinct owner labels. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.PhysicalEuler
open Finset

/-- Loops contribute two to the degree, one for each endpoint map. -/
def degree {V E : Type*} [Fintype E] [DecidableEq V] (s t : E → V) (v : V) : ℤ :=
  ∑ e : E, ((if s e=v then 1 else 0)+(if t e=v then 1 else 0))

theorem degree_sum {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (s t : E → V) : (∑ v : V, degree s t v) = 2*(Fintype.card E:ℤ) := by
  unfold degree
  rw [sum_comm]
  simp [sum_add_distrib, two_mul, mul_two]

abbrev Vertex (Old Inner Outer : Type*) := Old ⊕ (Inner ⊕ Outer)

/-- The horizontal graph is recorded independently of its cycle count. -/
def chiH (V E : Type*) [Fintype V] [Fintype E] : ℤ :=
  (Fintype.card V:ℤ) - Fintype.card E

/-- Each component is counted separately. The two equivalences must
come from actual endpoint identifications, not just the global number
of available cut vertices. -/
theorem level
    {O I B E R G : Type*} [Fintype O] [Fintype I] [Fintype B] [Fintype E] [Fintype R] [Fintype G]
    [DecidableEq O] [DecidableEq I] [DecidableEq B]
    (s t : E → Vertex O I B) (res : O → ℕ)
    (old : ∀ o, degree s t (.inl o) = 2+(res o:ℤ))
    (inner : ∀ i, degree s t (.inr (.inl i)) = 1)
    (outer : ∀ b, degree s t (.inr (.inr b)) = 1)
    (rectEnds : R × Bool ≃ ((I × Bool) ⊕ B)) (gapEnds : B ≃ G × Bool) :
    2*chiH (Vertex O I B) E - Fintype.card R =
      (Fintype.card G:ℤ) - ∑ o : O, (res o : ℤ) := by
  have hd := degree_sum s t
  simp only [Fintype.sum_sum_type,old,inner,outer,sum_add_distrib,sum_const,
    card_univ,nsmul_eq_mul,mul_one] at hd
  have hrectN := Fintype.card_congr rectEnds
  have hgapN := Fintype.card_congr gapEnds
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_bool] at hrectN hgapN
  have hrect : (Fintype.card R:ℤ)*2=(Fintype.card I:ℤ)*2+Fintype.card B := by exact_mod_cast hrectN
  have hgap : (Fintype.card B:ℤ)=(Fintype.card G:ℤ)*2 := by exact_mod_cast hgapN
  simp only [chiH,Vertex,Fintype.card_sum,Nat.cast_add]
  linarith only [hd,hrect,hgap]

/-- Glue the same named rectangles along their two level arcs. Closed
uncut cylinders enter the horizontal graphs but add no Euler correction.
Unlike a sheet-index Euler expression, this does not synchronize the old
curved piece marks between placements. -/
theorem residual {s t rect g h p q : ℤ}
    (hs : 2*s-rect=g-p) (ht : 2*t-rect=h-q) :
    2*(s+t-rect)=g+h-p-q := by omega

/-- Isolate the graph rank bound needed on the nonnegative Euler branch. -/
theorem incidence_rank {rect whole cs ct ls lt hS hT : ℤ}
    (hhs : hS=cs-ls) (hht : hT=ct-lt)
    (us : 0≤ls) (ut : 0≤lt) (u0 : 0≤whole) (u1 : whole≤1)
    (ring : whole=1 → 1≤ls ∧ 1≤lt) :
    rect+whole-cs-ct+1 ≤ 1-(hS+hT-rect) := by
  by_cases h : whole=1
  · obtain ⟨_,_⟩ := ring h
    omega
  · omega

#print axioms level
#print axioms incidence_rank
end RegularJordan.PhysicalEuler
