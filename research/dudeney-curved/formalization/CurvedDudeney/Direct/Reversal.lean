import CurvedDudeney.Direct.ExteriorGap

/-!
The alternating walk on open straight occurrences. At a stop, the ordinary
switch fixes the state. A step includes a congruence followed by a switch.
The reverse walk starts with the congruence again. Only the forward first
hit is used, so the state space may be infinite.
-/

set_option autoImplicit false
namespace CurvedDudeney.Direct
open ExteriorGap

structure Matching (X : Type) where
  C : X → X
  I : X → X
  exterior : X → Prop
  congruence : ∀ x, C (C x) = x
  free : ∀ x, C x ≠ x
  switch : ∀ x, I (I x) = x
  stop : ∀ x, exterior x → I x = x

namespace Matching
variable {X : Type} (M : Matching X)

def step (x : X) := M.I (M.C x)
def terminal (x : X) := M.I x = x
def through (x : X) := M.terminal x ∧ ¬ M.exterior x
def singular (x : X) := ∃ n, First M.step M.terminal x n ∧ M.through (run M.step n x)
def regular (x : X) := M.exterior x ∧ ¬ M.singular x
def Returns (x y : X) := ∃ n, First M.step M.terminal x n ∧ run M.step n x = y

theorem injective (x y : X) (h : M.step x = M.step y) : x = y := by
  simpa only [step, M.switch, M.congruence] using congrArg (fun z => M.C (M.I z)) h

/-- Reversing a prefix interchanges the two copies of each ordinary contact. -/
theorem reverse (x : X) {n j : Nat} (h : j ≤ n) :
    run M.step j (M.I (run M.step n x)) = M.I (run M.step (n-j) x) := by
  induction j with
  | zero => simp [run]
  | succ j ih =>
    rw [run, ih (by omega), show n-j = (n-(j+1))+1 by omega, run]
    simp only [step, M.switch, M.congruence]

theorem reverseFirst {x : X} {n : Nat} (hx : M.terminal x)
    (h : First M.step M.terminal x n) :
    First M.step M.terminal (run M.step n x) n ∧
      run M.step n (run M.step n x) = x := by
  have endpt := h.2.1
  unfold terminal at hx endpt
  have back (j : Nat) (hj : j ≤ n) :
      run M.step j (run M.step n x) = M.I (run M.step (n-j) x) := by
    simpa only [endpt] using M.reverse x hj
  have ret : run M.step n (run M.step n x) = x := by
    rw [back n (by omega), Nat.sub_self, run, hx]
  refine ⟨⟨h.1, ret.symm ▸ (show M.terminal x from hx), ?_⟩, ret⟩
  intro j hj hj' hit
  unfold terminal at hit
  rw [back j (by omega), M.switch] at hit
  exact h.2.2 (n-j) (by omega) (by omega) hit.symm

/-- The middle of a loop would be a premature stop (even time) or a
fixed point of the congruence (odd time). -/
theorem noLoop {x : X} {n : Nat} (h : First M.step M.terminal x n) :
    run M.step n x ≠ x := by
  intro loop
  have pos := h.1
  let k := n / 2
  have mid := M.reverse x (show k ≤ n by omega)
  rw [show M.I (run M.step n x) = run M.step n x from h.2.1, loop] at mid
  rcases show n-k = k ∨ n-k = k+1 by omega with even | odd
  · rw [even] at mid
    exact h.2.2 k (by omega) (by omega) mid.symm
  · rw [odd, run, step, M.switch] at mid
    exact M.free _ mid.symm

theorem uniqueTime {x : X} {n m : Nat}
    (a : First M.step M.terminal x n) (b : First M.step M.terminal x m) : n = m := by
  have h₁ : ¬ n < m := fun e => b.2.2 n a.1 e a.2.1
  have h₂ : ¬ m < n := fun e => a.2.2 m b.1 e b.2.1
  omega

theorem unique {x y z : X} (a : M.Returns x y) (b : M.Returns x z) : y = z := by
  obtain ⟨n, hn, rfl⟩ := a
  obtain ⟨m, hm, rfl⟩ := b
  rw [M.uniqueTime hn hm]

theorem paired {x y : X} (hx : M.exterior x) (hy : M.exterior y) (h : M.Returns x y) :
    M.regular y ∧ M.Returns y x ∧ y ≠ x := by
  obtain ⟨n, h, rfl⟩ := h
  have rev := M.reverseFirst (M.stop x hx) h
  refine ⟨⟨hy, ?_⟩, ⟨n, rev⟩, M.noLoop h⟩
  rintro ⟨m, hm, hit⟩
  exact hit.2 ((M.unique (x := run M.step n x) ⟨n, rev⟩ ⟨m, hm, rfl⟩) ▸ hx)

end Matching
end CurvedDudeney.Direct
