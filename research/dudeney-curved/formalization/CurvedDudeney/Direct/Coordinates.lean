import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
Straight occurrences are parametrized by distance along a line. Their
coordinate changes have slope +1 or -1. Working on the whole line lets us
evaluate a limiting coordinate even if a switch fails at an endpoint.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct
open Set Filter Topology

abbrev Window (r : ℝ) := ↥(Ioo (-r) r)

def origin {r : ℝ} (hr : 0 < r) : Window r := ⟨0, neg_lt_zero.mpr hr, hr⟩

structure Motion where
  center : ℝ
  flip : Bool

namespace Motion

def eval (u : Motion) (t : ℝ) := if u.flip then u.center - t else u.center + t

def comp (v u : Motion) : Motion := ⟨v.eval u.center, v.flip != u.flip⟩

theorem comp_eval (v u : Motion) (t : ℝ) :
    (v.comp u).eval t = v.eval (u.eval t) := by
  rcases v with ⟨v, _ | _⟩ <;> rcases u with ⟨u, _ | _⟩ <;>
    simp only [comp, eval] <;> simp <;> linarith

theorem continuous (u : Motion) : Continuous u.eval := by
  unfold eval
  split
  · exact continuous_const.sub continuous_id
  · exact continuous_const.add continuous_id

@[simp] theorem zero (u : Motion) : u.eval 0 = u.center := by simp [eval]

theorem onto {r : ℝ} (u : Motion) {z : ℝ}
    (hz : z ∈ Ioo (u.center - r) (u.center + r)) : ∃ t : Window r, u.eval t = z := by
  obtain ⟨l, h⟩ := hz
  unfold eval
  by_cases e : u.flip = true
  · refine ⟨⟨u.center - z, by constructor <;> linarith⟩, ?_⟩
    simp [e]
  · refine ⟨⟨z - u.center, by constructor <;> linarith⟩, ?_⟩
    simp [e]

theorem inside {r : ℝ} (u : Motion) (t : Window r) :
    u.eval t ∈ Ioo (u.center - r) (u.center + r) := by
  have ht := t.property
  rw [mem_Ioo] at ht
  unfold eval
  split <;> constructor <;> linarith

theorem endpoints (u : Motion) (r : ℝ) :
    (u.eval (-r) = u.center - r ∧ u.eval r = u.center + r) ∨
    (u.eval (-r) = u.center + r ∧ u.eval r = u.center - r) := by
  cases h : u.flip <;> simp [eval, h, sub_eq_add_neg]

end Motion

/-- In a bounded sequence with finitely many carrier labels, two centers
on one carrier are closer than any prescribed positive radius. -/
theorem closeCenters {A : Type} [Finite A] (a : ℕ → A) (z : ℕ → ℝ) {lo hi r : ℝ}
    (bounds : ∀ n, z n ∈ Icc lo hi) (hr : 0 < r) :
    ∃ m n, m < n ∧ a m = a n ∧ z m ∈ Ioo (z n - r) (z n + r) := by
  obtain ⟨b, _, φ, inc, lim⟩ := isCompact_Icc.tendsto_subseq bounds
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (lim.eventually (Ioo_mem_nhds (show b - r / 2 < b by linarith)
      (show b < b + r / 2 by linarith)))
  obtain ⟨i, j, ne, same⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => a (φ (N + k)))
  have near (k : ℕ) : b - r / 2 < z (φ (N + k)) ∧ z (φ (N + k)) < b + r / 2 :=
    hN (N + k) (Nat.le_add_right _ _)
  have h₁ := near i
  have h₂ := near j
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ⟨_, _, inc (Nat.add_lt_add_left lt _), same, by constructor <;> linarith⟩
  · exact ⟨_, _, inc (Nat.add_lt_add_left gt _), same.symm, by constructor <;> linarith⟩

end CurvedDudeney.Direct
