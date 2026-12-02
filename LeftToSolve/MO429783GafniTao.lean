import GafniTao.Theorem11
import LeftToSolve.MO429783AlmostAll

/-!
# MO429783 via the existing Gafni--Tao formalization

External dependency (pinned separately from the repository's normal
Lean 4.33.1 environment):
https://github.com/smccolm/Lean/tree/bed45b21cb18f26f4d234422ebaa8b17e6624f05/Riemann%20Zeta/9.%20Zero%20Density%2C%20Large%20Values%20and%20Prime%20Transfer/74%20Gafni-Tao%2C%202026

The dependency's theorem is applied at theta = 1/6. Its exceptional-set
definition and its Mangoldt sum agree definitionally with the transfer
lemma. The final statement below is the exact registered MO429783 goal.
-/

open Filter Topology MeasureTheory
open scoped BigOperators ArithmeticFunction

namespace MO429783

theorem almostAll_input_gafniTao : AlmostAll.Input := by
  obtain ⟨E, hEm, hDensity, hShort⟩ :=
    GafniTao.gafniTaoTheorem11_almostAll_guthMaynard_singleSet_native
      (theta := (1/6 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨E, hEm, hDensity, ?_⟩
  have h := hShort (1/2 : ℝ) (by norm_num)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with y hy hy1
  intro hyE
  have hd := hy hyE
  change |GafniTao.mangoldtShortSum y (1/6 : ℝ) - y ^ (1/6 : ℝ)| <
      (1/2 : ℝ) * y ^ (1/6 : ℝ) at hd
  have hp : 0 < y ^ (1/6 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hsum : 0 < GafniTao.mangoldtShortSum y (1/6 : ℝ) := by
    have hleft := (abs_lt.mp hd).1
    linarith only [hleft, hp]
  simpa only [GafniTao.mangoldtShortSum, GafniTao.mangoldtIntervalSum] using hsum

theorem main : Tendsto (fun n : ℕ => (tau n : ℝ) / n) atTop (𝓝 0) :=
  AlmostAll.main_of_almostAll almostAll_input_gafniTao

end MO429783

namespace OMA.S_mo_429783

def S (x : ℕ) : ℕ :=
  ∑ p ∈ (Finset.range (x + 1)).filter (fun p => p.Prime ∧ p ^ 2 ≤ x), p

def tau (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun x => S x = Nat.primeCounting x).card

theorem main : Tendsto (fun n : ℕ => (tau n : ℝ) / n) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => (MO429783.tau n : ℝ) / n) atTop (𝓝 0)
  exact MO429783.main

end OMA.S_mo_429783

#print axioms GafniTao.gafniTaoTheorem11_almostAll_guthMaynard_singleSet_native
#print axioms MO429783.almostAll_input_gafniTao
#print axioms MO429783.main
#print axioms OMA.S_mo_429783.main
