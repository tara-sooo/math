import OMAReductions.R_oeis_a110312_R1
import DudeneyAreaBridge

/-! Research-only bridge, not a finished LtS step proof.
The external lower bound is due to the triangle-square-dissection project
(research initiation and coordination: Kaito Ariga, k.a.256;
AI-generated mathematics and Lean development).
https://github.com/kanicoro0/triangle-square-dissection/releases/tag/v1.0.0
The 4.19.0 proof itself is not imported here.
Area lemmas come from tara-sooo/math, research/dudeney-reflections/E/AreaBridge.lean.
-/

namespace A110312Triangle
open Set MeasureTheory OMA.S_oeis_a110312
open DudeneyReflections.E.Round5

/-- Basic piece conditions of the external theorem. The finite segment
description of the frontier still has to be established separately. -/
theorem piece_basic {K : Set P} (hK : IsPolygonalPiece K) :
    IsCompact K ∧ IsConnected K ∧ (interior K).Nonempty ∧
      IsConnected (interior K) := by
  rcases hK with ⟨⟨T,hT⟩,hreg,hint,hcompl⟩
  refine ⟨?_, ?_, hint.nonempty, hint⟩
  · rw [hT]
    exact T.finite_toSet.isCompact_biUnion
      (fun t _ => (Set.finite_range t).isCompact_convexHull ℝ)
  · rw [← hreg]
    exact hint.closure

/-- The actual LtS dissection definition forces equality of Euclidean
Lebesgue volumes, even when reflections are present. -/
theorem dissects_volume {A B : Set P} {k : ℕ}
    (h : DissectsInto A B k) : volume A = volume B := by
  obtain ⟨p,g,hp,hA,hdA,hB,hdB⟩ := h
  exact polygonal_dissection_volume A B p g (fun i => (hp i).1)
    hA hB hdA hdB

/-- Exact last step of H1: the classical four-piece witness and
the unrestricted at-most-three exclusion are the remaining obligations.
This theorem does not assert either premise. -/
theorem triangle_of_bounds
    (h4 : ∃ s : ℝ, 0 < s ∧ DissectsInto (regularPolygon 3) (square s) 4)
    (hsmall : ∀ k : ℕ, k ≤ 3 → ∀ s : ℝ, 0 < s →
        ¬ DissectsInto (regularPolygon 3) (square s) k) :
    OMA.R_oeis_a110312_R1.H1 := by
  change a 3 = 4
  unfold a
  apply nat_minimum_of_witness
  · exact h4
  · intro k hk
    by_contra! hn
    obtain ⟨s,hs,hd⟩ := hk
    exact hsmall k (by omega) s hs hd

end A110312Triangle
