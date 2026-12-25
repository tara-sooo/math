import RegularJordan.ActionEdges
import RegularJordan.PeriodicHolonomy
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity

/-! An identity of **actual endpoint-edge counts**, not merely of words
in the abstract two-level graph. All queried edge counts can be tested
one at a time using ActionEdges.evaluate and the same physical chart.
The finite-order alternative is a finite-orbit argument, not a parity
claim about all of its actual boundary lifts. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.RankOne
open Function Finset ActionEdges
open RegularJordan.Holonomy

theorem periodic_of_zpow {g : Trace ℂ} {a : ℤ} {x : ℂ}
    (ha : a ≠ 0) (hg : (g^a).motion x = x) :
    ∃ n : ℕ, 0 < n ∧ IsPeriodicPt (g.motion : ℂ → ℂ) n x := by
  have hm : (g^a).motion = g.motion^a := (Trace.forget.map_zpow g a)
  rw [hm] at hg
  cases a with
  | ofNat n =>
    have hn : 0<n := Nat.pos_of_ne_zero (by intro hz; subst n; exact ha rfl)
    refine ⟨n,hn,?_⟩
    change (g.motion^[n]) x = x
    rw [← pow_act]
    change (g.motion^(n:ℤ)) x=x at hg
    rwa [zpow_natCast] at hg
  | negSucc n =>
    rw [zpow_negSucc] at hg
    have h := congrArg (fun y : ℂ => (g.motion^(n+1)) y) hg
    simp only [IsometryEquiv.apply_inv_self] at h
    refine ⟨n+1,Nat.succ_pos _,?_⟩
    change (g.motion^[n+1]) x=x
    rw [← pow_act]
    exact h.symm

/-- Wᵢ closes at its own *actual* location xᵢ. Tᵢ is its own comparison
from the common base slot; the compared point is Tᵢ⁻¹ xᵢ and is never
identified with Tⱼ⁻¹ xⱼ merely from equality of abstract words.
A single scalar K works for each queried edge across all boundary circuits.
It need not be zero on the generator word. -/
theorem proportional {ι : Type*} (g : Trace ℂ)
    (inf : ∀ N : ℕ, 0<N → ∃ x : ℂ, (g.motion : ℂ → ℂ)^[N] x ≠x)
    (w t : ι → Trace ℂ) (x : ι → ℂ) (a : ι → ℤ)
    (closed : ∀ i,(w i).motion (x i)=x i)
    (gauged : ∀ i,(t i)⁻¹*w i*t i=g^(a i)) :
    ∃ K : ℤ, ∀ i, (w i).count (x i)=a i*K := by
  let y := fun i => (t i).motion⁻¹ (x i)
  have h (i : ι) : (g^(a i)).motion (y i) = y i ∧
      (g^(a i)).count (y i) = (w i).count (x i) := by
    rw [← gauged i]
    exact Trace.conjugate (t i) (w i) (x i) (closed i)
  have zero (i : ι) (hi : a i=0) : (w i).count (x i)=0 := by
    simpa only [hi,zpow_zero,Trace.one_count] using (h i).2.symm
  by_cases hn : ∃ j, a j ≠ 0
  · obtain ⟨j,hj⟩ := hn
    obtain ⟨n,hn,hs⟩ := periodic_of_zpow hj (h j).1
    have fixed := infiniteOrder_periodic_fixed g.motion inf hn hs
    refine ⟨g.count (y j), fun i => ?_⟩
    by_cases hi : a i=0
    · simp [hi,zero i hi]
    · have eq : y i=y j := infiniteOrder_periodic_subsingleton g.motion inf
        (periodic_of_zpow hi (h i).1) ⟨n,hn,hs⟩
      rw [← (h i).2,eq,Trace.zpow_count_fixed g (y j) fixed]
  · push Not at hn
    exact ⟨0,fun i => by rw [zero i (hn i),mul_zero]⟩

/-- The local boundary incidence says each numbered rectangle has two
boundary sides and each intact cylinder zero. It suffices for the sum
of signed exponent counts to be even, without orientability. -/
theorem zero_mod_two {ι : Type*} [Fintype ι] (g : Trace ℂ)
    (inf : ∀ N : ℕ, 0<N → ∃ x : ℂ, (g.motion : ℂ → ℂ)^[N] x≠x)
    (w t : ι → Trace ℂ) (x : ι → ℂ) (a : ι → ℤ)
    (closed : ∀ i,(w i).motion (x i)=x i)
    (gauged : ∀ i,(t i)⁻¹*w i*t i=g^(a i)) (even : Even (∑ i,a i)) :
    Even (∑ i,(w i).count (x i)) := by
  obtain ⟨k,h⟩ := proportional g inf w t x a closed gauged
  simpa only [h,← Finset.sum_mul] using even.mul_right k

#print axioms zero_mod_two
end RegularJordan.RankOne
