import CurvedDudeney.Direct.Reversal

/-!
A first trajectory from the exterior to an interior stop cannot use a
fiber of a regular exterior return in either direction. Thus a property
preserved along the retained fibers propagates to the stop. This argument
does not need a bound on return times.
-/

set_option autoImplicit false
namespace CurvedDudeney.Direct.Matching
open ExteriorGap
variable {X : Type} (M : Matching X)

/-- States of an exterior-to-exterior first return, including both ends. -/
def onReturn (x : X) : Prop :=
  ∃ a n j, M.exterior a ∧ First M.step M.terminal a n ∧
    M.exterior (run M.step n a) ∧ j ≤ n ∧ run M.step j a = x

theorem onReturn_switch {x : X} (h : M.onReturn x) : M.onReturn (M.I x) := by
  obtain ⟨a, n, j, ha, first, endpt, le, rfl⟩ := h
  obtain ⟨back, eq⟩ := M.reverseFirst (M.stop a ha) first
  refine ⟨_, n, n-j, endpt, back, eq.symm ▸ ha, Nat.sub_le _ _, ?_⟩
  have rev := M.reverse a (n := n) (Nat.sub_le n j)
  rw [show M.I (run M.step n a) = run M.step n a from first.2.1,
    show n-(n-j) = j by omega] at rev
  exact rev

theorem onReturn_step {x : X} (h : M.onReturn x) : M.onReturn (M.step x) := by
  obtain ⟨a, n, j, ha, first, endpt, le, rfl⟩ := h
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · obtain ⟨back, eq⟩ := M.reverseFirst (M.stop a ha) first
    exact ⟨_, _, 1, endpt, back, eq.symm ▸ ha, first.1, rfl⟩
  · exact ⟨a, n, j+1, ha, first, endpt, lt, rfl⟩

theorem onReturn_congruence {x : X} (h : M.onReturn x) : M.onReturn (M.C x) := by
  simpa only [step, M.switch] using M.onReturn_switch (M.onReturn_step h)

theorem through_off_return {x : X} (h : M.through x) : ¬ M.onReturn x := by
  rintro ⟨a, n, j, ha, first, endpt, le, rfl⟩
  rcases Nat.eq_zero_or_pos j with rfl | pos
  · exact h.2 ha
  · rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact h.2 endpt
    · exact first.2.2 j pos lt h.1

/-- The retained cylinder contains both orientations of each fiber used
along any prefix of a path to an interior stop. -/
theorem retained {x : X} {n : Nat} (h : M.through (run M.step n x)) {j : Nat} (le : j ≤ n) :
    ¬ M.onReturn (run M.step j x) ∧ ¬ M.onReturn (M.C (run M.step j x)) := by
  have out : ¬ M.onReturn (run M.step j x) := by
    intro used
    have all (k : Nat) : M.onReturn (run M.step k (run M.step j x)) := by
      induction k with
      | zero => exact used
      | succ k ih => exact M.onReturn_step ih
    have bad := all (n-j)
    rw [← runAdd, Nat.sub_add_cancel le] at bad
    exact M.through_off_return h bad
  exact ⟨out, fun e => out (by simpa only [M.congruence] using M.onReturn_congruence e)⟩

theorem propagate {x : X} {n : Nat} (h : M.through (run M.step n x)) (P : X → Prop)
    (start : P x) (keep : ∀ y, ¬ M.onReturn y → P y → P (M.step y)) :
    P (run M.step n x) := by
  suffices all : ∀ j ≤ n, P (run M.step j x) from all n (Nat.le_refl n)
  intro j hj
  induction j with
  | zero => exact start
  | succ j ih =>
    have le := Nat.le_of_succ_le hj
    exact keep _ (M.retained h le).1 (ih le)

end CurvedDudeney.Direct.Matching
