import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.Group.Semiconj.Basic

/-! Orienting a finite local link only, without a global surface orientation.
Two fixed-point-free involutions switch the two flags on an arm or on a face.
Their product has precisely one oriented orbit over each incidence fiber of
a connected link. Opposite flags cannot lie in that oriented orbit: the
parity of a putative turning power would fix one of the two involutions.
-/
namespace CurvedJ3.StarOrient
open Equiv
variable {I : Type*}

private lemma inv_same (a : Perm I) (ha : Function.Involutive a) : a⁻¹=a := by
  ext x
  apply a.injective
  change a (a.symm x) = a (a x)
  rw [a.apply_symm_apply,ha]

private lemma sq (a : Perm I) (ha : Function.Involutive a) : a*a=1 := by
  ext x; exact ha x

/-- The two flags across an arm always represent opposite orientations of
its connected incidence component. This remains true before any finiteness
argument: a putative power, even or odd, fixes a flag on one side. -/
theorem opposite (a b : Perm I) (ia : Function.Involutive a) (ib : Function.Involutive b)
    (fa : ∀ x, a x≠x) (fb : ∀ x, b x≠x) (x : I) : ¬(a*b).SameCycle x (a x) := by
  let t := a*b
  have semi : SemiconjBy a t t⁻¹ := by
    change a*(a*b)=(a*b)⁻¹*a
    rw [mul_inv_rev,inv_same a ia,inv_same b ib,←mul_assoc a a b,sq a ia,one_mul,
      mul_assoc b a a,sq a ia,mul_one]
  have flip (k : ℤ) : a ((t^k) x) = (t^(-k)) (a x) := by
    have e := (semi.zpow_right k).eq
    rw [inv_zpow,←zpow_neg] at e
    exact congrArg (fun e : Perm I => e x) e
  have powers (k j : ℤ) : (t^k) ((t^j) x) = (t^(k+j)) x := by rw [zpow_add,Perm.mul_apply]
  rintro ⟨n,hn⟩
  change (t^n) x=a x at hn
  let k := n/2
  by_cases parity : n%2=0
  · apply fa ((t^k) x)
    rw [flip,←hn,powers,show -k+n=k by dsimp [k]; omega]
  · apply fb ((t^k) x)
    have e : ∀ y, b y = a (t y) := fun y => (ia (b y)).symm
    rw [e]
    have turn : t ((t^k) x)=(t^(k+1)) x := by rw [show k+1=1+k by omega, zpow_add,zpow_one]; rfl
    rw [turn,flip,←hn,powers,show -(k+1)+n=k by dsimp [k]; omega]

/-- The unordered pair of orientations is preserved by both elementary
switches. Along a connected link these are the only two possibilities. -/
theorem orient_from_path (a b : Perm I) (ia : Function.Involutive a) (ib : Function.Involutive b)
    (x y : I) (reach : Relation.EqvGen (fun i j => j=a i ∨ j=b i) x y) :
    (a*b).SameCycle x y ∨ (a*b).SameCycle x (a y) := by
  let t := a*b
  let Q (z : I) := t.SameCycle x z ∨ t.SameCycle x (a z)
  have atA (z : I) : Q (a z) ↔ Q z := by change _ ∨ t.SameCycle x (a (a z)) ↔ _; rw [ia z,or_comm]
  have atB (z : I) : Q (b z) ↔ Q z := by
    have h₁ : t.SameCycle x (b z) ↔ t.SameCycle x (a z) := by
      rw [←Perm.sameCycle_apply_right (f:=t) (x:=x) (y:=b z)]
      change t.SameCycle x (a (b (b z))) ↔ t.SameCycle x (a z)
      rw [ib z]
    have h₂ : t.SameCycle x (a (b z)) ↔ t.SameCycle x z := Perm.sameCycle_apply_right
    change _ ∨ _ ↔ _ ∨ _
    rw [h₁,h₂,or_comm]
  have all {p q : I} (h : Relation.EqvGen (fun i j => j=a i ∨ j=b i) p q) : Q p ↔ Q q := by
    induction h with
    | rel i j h => rcases h with rfl|rfl; exact (atA i).symm; exact (atB i).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  exact (all reach).mp (Or.inl (Perm.SameCycle.refl t x))

/-- Connected-link version, kept for existing callers. -/
theorem orientable (a b : Perm I) (ia : Function.Involutive a) (ib : Function.Involutive b)
    (conn : ∀ x y : I, Relation.EqvGen (fun i j => j=a i ∨ j=b i) x y) (x y : I) :
    (a*b).SameCycle x y ∨ (a*b).SameCycle x (a y) :=
  orient_from_path a b ia ib x y (conn x y)

end CurvedJ3.StarOrient
