import CurvedDudeney.Contracts
import CurvedDudeney.RawFinite

set_option autoImplicit false
namespace CurvedDudeney.Epsilon
open scoped BigOperators
noncomputable section

def CheckerSound (models : List Model) (check : Bool) : Prop :=
  check = true → FiniteClaim models Admissible

/-- Row membership follows from the shared model contract. -/
def rowIndex (M : Model) (wf : M.WellFormed) (i : Fin M.leaves.length) :
    Fin M.rows := ⟨(leafAt M i).row, by
  obtain ⟨_, _, _, h⟩ := wf
  exact (h (leafAt M i) (List.get_mem M.leaves i)).2.2.2.1⟩

/-- A column is counted only for the smaller mate index in the metric sum. -/
def column (M : Model) (P : Pairing M) (i : Fin M.leaves.length)
    (r : Fin M.rows) : ℝ :=
  (if (leafAt M i).row = r.val then ((leafAt M i).sign : ℝ) else 0) +
  (if (leafAt M (P.mate i)).row = r.val then ((leafAt M (P.mate i)).sign : ℝ) else 0)

def coefficient (M : Model) (P : Pairing M) (wf : M.WellFormed)
    (y : Fin M.rows → ℤ) (i : Fin M.leaves.length) : ℝ :=
  ((leafAt M i).sign : ℝ) * (y (rowIndex M wf i) : ℝ) +
  ((leafAt M (P.mate i)).sign : ℝ) * (y (rowIndex M wf (P.mate i)) : ℝ)

theorem coefficient_mate (M : Model) (P : Pairing M) (wf : M.WellFormed)
    (y : Fin M.rows → ℤ) (i : Fin M.leaves.length) :
    coefficient M P wf y (P.mate i) = coefficient M P wf y i := by
  simp [coefficient, P.involution, add_comm]

theorem weighted_column (M : Model) (P : Pairing M) (wf : M.WellFormed)
    (y : Fin M.rows → ℤ) (i : Fin M.leaves.length) :
    (∑ r : Fin M.rows, (y r : ℝ) * column M P i r) =
      coefficient M P wf y i := by
  classical
  have hr (j : Fin M.leaves.length) (r : Fin M.rows) :
      (leafAt M j).row = r.val ↔ rowIndex M wf j = r := by
    change (rowIndex M wf j).val = r.val ↔ rowIndex M wf j = r
    exact ⟨Fin.ext, fun h => congrArg Fin.val h⟩
  simp [column, coefficient, hr, mul_add, mul_ite, Finset.sum_add_distrib,
    mul_comm]

theorem dual_demand_identity (M : Model) (P : Pairing M) (wf : M.WellFormed)
    (y : Fin M.rows → ℤ) (L : Fin M.leaves.length → ℝ)
    (hm : PositiveMetricWith P L) :
    DualDemand y = ∑ i : Fin M.leaves.length,
      if i.val < (P.mate i).val then L i * coefficient M P wf y i else 0 := by
  classical
  unfold DualDemand
  calc
    _ = ∑ r : Fin M.rows, (y r : ℝ) *
        (∑ i : Fin M.leaves.length,
          if i.val < (P.mate i).val then L i * column M P i r else 0) := by
      apply Finset.sum_congr rfl
      intro r _
      have h := hm.2.2 r.val r.isLt
      change (∑ i : Fin M.leaves.length,
        if i.val < (P.mate i).val then L i * column M P i r else 0) =
          demand r.val at h
      rw [h]
    _ = ∑ i : Fin M.leaves.length, ∑ r : Fin M.rows,
        if i.val < (P.mate i).val then L i * ((y r : ℝ) * column M P i r)
        else 0 := by
      simp only [Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro r _
      split <;> ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i.val < (P.mate i).val
      · simp only [h, if_true, ← Finset.mul_sum, weighted_column M P wf y i]
      · simp [h]

/-- Real soundness of the integer dual, including the strict zero-demand case. -/
theorem dualSound : DualSound := by
  intro M P y wf hc hm
  obtain ⟨L, hL⟩ := hm
  have hn (i : Fin M.leaves.length) : 0 ≤ coefficient M P wf y i := by
    have h := hc.1.2 i (rowIndex M wf i) (rowIndex M wf (P.mate i)) rfl rfl
    unfold coefficient
    exact_mod_cast h
  let term (i : Fin M.leaves.length) : ℝ :=
    if i.val < (P.mate i).val then L i * coefficient M P wf y i else 0
  have ht (i : Fin M.leaves.length) : 0 ≤ term i := by
    unfold term
    split
    · exact mul_nonneg (hL.1 i).le (hn i)
    · exact le_rfl
  have he : DualDemand y = ∑ i : Fin M.leaves.length, term i :=
    dual_demand_identity M P wf y L hL
  rcases hc.2 with hneg | ⟨hz, i, a, b, ha, hb, hpos⟩
  · have hs : 0 ≤ ∑ i : Fin M.leaves.length, term i :=
      Finset.sum_nonneg (fun i _ => ht i)
    linarith
  · have ha' : rowIndex M wf i = a := Fin.ext ha
    have hb' : rowIndex M wf (P.mate i) = b := Fin.ext hb
    have hp : 0 < coefficient M P wf y i := by
      unfold coefficient
      rw [ha', hb']
      exact_mod_cast hpos
    have hne : i.val ≠ (P.mate i).val := by
      intro h
      exact P.noFixed i (Fin.ext h.symm)
    have hj : ∃ j : Fin M.leaves.length, 0 < term j := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨i, by simpa [term, h] using mul_pos (hL.1 i) hp⟩
      · have hh : (P.mate i).val < (P.mate (P.mate i)).val := by
          simpa only [P.involution] using h
        have hp' : 0 < coefficient M P wf y (P.mate i) := by
          rw [coefficient_mate]
          exact hp
        exact ⟨P.mate i, by simpa [term, hh] using mul_pos (hL.1 (P.mate i)) hp'⟩
    obtain ⟨j, hj⟩ := hj
    have hs : term j ≤ ∑ i : Fin M.leaves.length, term i :=
      Finset.single_le_sum (fun i _ => ht i) (Finset.mem_univ j)
    linarith

/-- Integration step: each admissible candidate either has the three events
or carries a checked dual. No assumption of metric feasibility is used in
the certificate enumeration. -/
theorem finiteClaim_of_certificates (models : List Model)
    (certificates : ∀ M ∈ models, ∀ (C : Cover M) (P : Pairing M),
      Admissible M C P → Events P ∨ ∃ y : Fin M.rows → ℤ, DualCertificate P y) :
    FiniteClaim models Admissible := by
  intro M hM C P ha hm
  rcases certificates M hM C P ha with he | ⟨y, hy⟩
  · exact he
  · exact False.elim (dualSound M P y ha.1 hy hm)

end
end CurvedDudeney.Epsilon
