import Mathlib

/-! F9 handoff draft: the finite dual-potential support argument.
No geometric extraction assumed here. This file has NOT been run in Lean
in F's environment; it is an implementation candidate for E, not a
kernel-checked milestone. The paper proof is in F-round9.md. -/
namespace DudeneyReflections.F.Round9

/-- Dual walks which only cross an edge whose two faces have the
same membership in the chosen owner. Exterior is just a face ID. -/
inductive SameOwnerWalk {V E : Type*} (l r : E → V) (own : V → Bool) :
    V → V → Prop where
  | nil (x : V) : SameOwnerWalk l r own x x
  | forward {x : V} (e : E) (p : SameOwnerWalk l r own x (l e))
      (h : own (l e) = own (r e)) : SameOwnerWalk l r own x (r e)
  | backward {x : V} (e : E) (p : SameOwnerWalk l r own x (r e))
      (h : own (l e) = own (r e)) : SameOwnerWalk l r own x (l e)

/-- A potential whose jump mask is supported in the owner boundary
is constant along each same-owner dual walk. -/
theorem potential_const {V E : Type*} (l r : E → V) (own bit : V → Bool)
    (hlocal : ∀ e, own (l e) = own (r e) → bit (l e) = bit (r e))
    {x y : V} (p : SameOwnerWalk l r own x y) : bit x = bit y := by
  induction p with
  | nil => rfl
  | forward e _ h ih => exact ih.trans (hlocal e h)
  | backward e _ h ih => exact ih.trans (hlocal e h).symm

/-- Once a supported even mask has been lifted to a dual potential,
both connectivity conditions force it to be zero or the owner bit.
No finite rank or graph embedding library is needed for this step. -/
theorem support_potential {V E : Type*} (l r : E → V) (own bit : V → Bool)
    (seed ext : V) (hzero : bit ext = false)
    (hin : ∀ x, own x = true → SameOwnerWalk l r own seed x)
    (hout : ∀ x, own x = false → SameOwnerWalk l r own ext x)
    (hlocal : ∀ e, own (l e) = own (r e) → bit (l e) = bit (r e)) :
    (∀ x, bit x = false) ∨ bit = own := by
  have hi : ∀ x, own x = true → bit seed = bit x :=
    fun x hx => potential_const l r own bit hlocal (hin x hx)
  have ho : ∀ x, own x = false → bit ext = bit x :=
    fun x hx => potential_const l r own bit hlocal (hout x hx)
  cases hs : bit seed with
  | false =>
    left
    intro x
    cases hx : own x with
    | false => exact (ho x hx).symm.trans hzero
    | true => exact (hi x hx).symm.trans hs
  | true =>
    right
    funext x
    cases hx : own x with
    | false => exact (ho x hx).symm.trans (hzero.trans hx.symm)
    | true => exact (hi x hx).symm.trans (hs.trans hx.symm)

def jumpMask {V E : Type*} (l r : E → V) (bit : V → Bool) : Set E :=
  {e | bit (l e) ≠ bit (r e)}

/-- Set inclusion form of the support statement. The lifting from
even primal masks to potentials must be proved by mesh induction. -/
theorem jump_support {V E : Type*} (l r : E → V) (own bit : V → Bool)
    (seed ext : V) (hzero : bit ext = false)
    (hin : ∀ x, own x = true → SameOwnerWalk l r own seed x)
    (hout : ∀ x, own x = false → SameOwnerWalk l r own ext x)
    (hsub : jumpMask l r bit ⊆ jumpMask l r own) :
    jumpMask l r bit = ∅ ∨ jumpMask l r bit = jumpMask l r own := by
  have hlocal : ∀ e, own (l e) = own (r e) → bit (l e) = bit (r e) := by
    intro e he
    by_contra hb
    have hmem : e ∈ jumpMask l r bit := hb
    have hneq : own (l e) ≠ own (r e) := hsub hmem
    exact hneq he
  rcases support_potential l r own bit seed ext hzero hin hout hlocal with h | h
  · left
    ext e
    simp [jumpMask, h]
  · right
    rw [h]

#print axioms potential_const
#print axioms support_potential
#print axioms jump_support
end DudeneyReflections.F.Round9
