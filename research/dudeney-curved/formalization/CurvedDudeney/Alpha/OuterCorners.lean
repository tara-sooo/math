import CurvedDudeney.Alpha.Incidence

set_option autoImplicit false

noncomputable section
namespace CurvedDudeney.Alpha
open Set

theorem outerCorner_frontier (D : Three) {c : Placement} {x : Plane}
    (h : OuterCorner c x) : x ∈ frontier (outerRegion c) := by
  cases c
  · change (x 0 = 0 ∧ x 1 = 0) ∨ (x 0 = 2 ∧ x 1 = 0) ∨
      (x 0 = 1 ∧ x 1 = Real.sqrt 3) at h
    change x ∈ frontier triangle
    have atVertex (i : Fin 3) (h0 : x 0 = triangleCorner i 0)
        (h1 : x 1 = triangleCorner i 1) : x ∈ frontier triangle := by
      have he : x = triangleCorner i := by
        ext j
        fin_cases j
        · simpa using h0
        · simpa using h1
      rw [he]
      exact triangleCorner_frontier_general i
    rcases h with h | h | h
    · exact atVertex 0 (by simpa [triangleCorner] using h.1) (by simpa [triangleCorner] using h.2)
    · exact atVertex 1 (by simpa [triangleCorner] using h.1) (by simpa [triangleCorner] using h.2)
    · exact atVertex 2 (by simpa [triangleCorner] using h.1) (by simpa [triangleCorner] using h.2)
  · change (x 0 = 0 ∨ x 0 = equalAreaSide) ∧
      (x 1 = 0 ∨ x 1 = equalAreaSide) at h
    rw [(outerClosed D .target).frontier_eq]
    have hs : 0 ≤ equalAreaSide := Real.sqrt_nonneg _
    refine ⟨?_, ?_⟩
    · change 0 ≤ x 0 ∧ x 0 ≤ equalAreaSide ∧ 0 ≤ x 1 ∧ x 1 ≤ equalAreaSide
      rcases h with ⟨h0 | h0,h1 | h1⟩ <;> simp [h0, h1, hs]
    · intro hi
      let f (t : ℝ) : Plane := x + t • Schoenflies.Plane.mk 1 0
      have hf : Continuous f := by unfold f; fun_prop
      have ho : IsOpen (f ⁻¹' interior (outerRegion .target)) :=
        isOpen_interior.preimage hf
      have h0 : (0 : ℝ) ∈ f ⁻¹' interior (outerRegion .target) := by
        simpa [f] using hi
      obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp ho 0 h0
      have near (t : ℝ) (ht : |t| < ε) : f t ∈ square equalAreaSide :=
        interior_subset (hball (by simpa [Metric.mem_ball, Real.dist_eq] using ht))
      rcases h.1 with hleft | hright
      · have hm := (near (-ε / 2) (by rw [abs_of_neg (by linarith)]; linarith)).1
        simp [f, PiLp.add_apply, PiLp.smul_apply, hleft] at hm
        linarith
      · have hm := (near (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith)).2.1
        simp [f, PiLp.add_apply, PiLp.smul_apply, hright] at hm
        linarith

end CurvedDudeney.Alpha
