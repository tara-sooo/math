import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Basic

/-! The two sides of one named residual rectangle cannot borrow each
other's endpoint from a different rectangle. Their keys are actual owner
and intrinsic coordinate, separated between the rectangles along each
owner circle. Total parity is tested at each physical key. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.Wings
open Set Finset

theorem both_sides_meet {D K : Type*} [Fintype D] [DecidableEq K]
    (key : D → Bool → K)
    (separated : ∀ d e a b, key d a=key e b → d=e)
    (even : ∀ z : K, Even (∑ d, ((if key d false=z then 1 else 0 : ℤ)+
      (if key d true=z then 1 else 0)))) (d : D) : key d false=key d true := by
  classical
  by_contra hn
  have h := even (key d false)
  have hz (j : D) (hj : j≠d) (b : Bool) : key j b≠key d false :=
    fun e => hj (separated j d b false e)
  rw [sum_eq_single d (fun j _ hj => by simp [hz j hj]) (by simp)] at h
  simp [Ne.symm hn] at h

/-- The absolute role of the rim bands is only to synchronize a cutpoint.
Two wings that end at that same mark cover the entire closed parameter
interval, even when the old arc has no local tangent or arclength. -/
theorem wings_cover {D K Y : Type*} [Fintype D] [DecidableEq K]
    (key : D → Bool → K)
    (separated : ∀ d e a b, key d a=key e b → d=e)
    (even : ∀ z : K, Even (∑ d, ((if key d false=z then 1 else 0 : ℤ)+
      (if key d true=z then 1 else 0))))
    (lo hi u v : D → ℝ) (chart : D → ℝ → Y) (F : Set Y)
    (same_point : ∀ d, key d false=key d true → u d=v d)
    (left : ∀ d, chart d '' Icc (lo d) (u d) ⊆ F)
    (right : ∀ d, chart d '' Icc (v d) (hi d) ⊆ F) :
    ∀ d, chart d '' Icc (lo d) (hi d) ⊆ F := by
  rintro d _ ⟨x,hx,rfl⟩
  have eq := same_point d (both_sides_meet key separated even d)
  rcases le_total x (u d) with h|h
  · exact left d ⟨x,⟨hx.1,h⟩,rfl⟩
  · exact right d ⟨x,⟨eq ▸ h,hx.2⟩,rfl⟩

#print axioms wings_cover
end RegularJordan.Wings
