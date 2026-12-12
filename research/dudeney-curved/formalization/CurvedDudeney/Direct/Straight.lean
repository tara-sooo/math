import CurvedDudeney.Direct.Coordinates
import CurvedDudeney.Direct.Reversal

/-!
Coordinates on a finite family of bounded open straight occurrences. The
local rule records just the next carrier, the coordinate change and whether
the next state is exterior. It is allowed to fail at a step into a through
state. There is no uniform time bound, recurrence, or subdivision hypothesis.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct
open Set Filter Topology ExteriorGap

structure Straight {X : Type} (M : Matching X) (A : Type) where
  carrier : X → A
  pos : X → ℝ
  unique : ∀ x y, carrier x = carrier y → pos x = pos y → x = y
  bounded : ∃ lo hi, ∀ x, pos x ∈ Icc lo hi
  move : X → Motion
  step_pos : ∀ x, pos (M.step x) = (move x).eval (pos x)
  localRule : ∀ x, ¬ M.through (M.step x) →
    ∀ᶠ t in 𝓝 (pos x), ∀ y, carrier y = carrier x → pos y = t →
      (carrier (M.step y), move y, M.exterior (M.step y)) =
      (carrier (M.step x), move x, M.exterior (M.step x))

namespace Straight
variable {X A : Type} {M : Matching X} (S : Straight M A) {r : ℝ}

def Track (f : Window r → X) (a : A) (u : Motion) :=
  ∀ j, S.carrier (f j) = a ∧ S.pos (f j) = u.eval j

def Wide (f : Window r → X) := ∃ a u, S.Track f a u

/-- Two equal-radius images on finitely many bounded carriers must meet
somewhere in an infinite sequence. Use their centers, including the case
where one of the two coordinates is reversed. -/
theorem pack [Finite A] (hr : 0 < r) (f : ℕ → Window r → X)
    (wide : ∀ n, S.Wide (f n)) :
    ∃ m n, m < n ∧ ∃ i j, f m i = f n j := by
  choose a u h using wide
  obtain ⟨lo, hi, bounds⟩ := S.bounded
  have center (n : ℕ) : S.pos (f n (origin hr)) = (u n).center := by
    rw [(h n _).2]
    exact (u n).zero
  obtain ⟨m, n, lt, same, close⟩ := closeCenters a (fun n => (u n).center)
    (lo := lo) (hi := hi) (fun n => (center n) ▸ bounds (f n (origin hr))) hr
  obtain ⟨j, hj⟩ := (u n).onto close
  refine ⟨m, n, lt, origin hr, j, S.unique _ _ ?_ ?_⟩
  · rw [(h m _).1, (h n _).1, same]
  · rw [center, (h n j).2, hj]

/-- Connectedness makes the local branch constant across one open window. -/
theorem advance (hr : 0 < r) {f : Window r → X} (wide : S.Wide f)
    (safe : ∀ j, ¬ M.through (M.step (f j))) :
    S.Wide (M.step ∘ f) ∧
    ((∀ j, M.exterior (M.step (f j))) ∨ (∀ j, ¬ M.terminal (M.step (f j)))) := by
  obtain ⟨a, u, h⟩ := wide
  let branch (j : Window r) := (S.carrier (M.step (f j)), S.move (f j),
    M.exterior (M.step (f j)))
  have cont : Continuous (fun j => S.pos (f j)) := by
    rw [show (fun j => S.pos (f j)) = u.eval ∘ Subtype.val from funext fun j => (h j).2]
    exact u.continuous.comp continuous_subtype_val
  have loc : IsLocallyConstant branch := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro i
    exact ((cont.tendsto i).eventually (S.localRule (f i) (safe i))).mono
      fun j hj => hj (f j) ((h j).1.trans (h i).1.symm) rfl
  letI : PreconnectedSpace (Window r) := Subtype.preconnectedSpace isPreconnected_Ioo
  let i := origin hr
  have eq (j : Window r) := loc.apply_eq_of_preconnectedSpace j i
  constructor
  · refine ⟨S.carrier (M.step (f i)), (S.move (f i)).comp u, fun j => ?_⟩
    refine ⟨congrArg Prod.fst (eq j), ?_⟩
    have moves : S.move (f j) = S.move (f i) := congrArg (fun p => p.2.1) (eq j)
    rw [Function.comp_apply, S.step_pos, moves, (h j).2, Motion.comp_eval]
  · have status (j : Window r) : M.exterior (M.step (f j)) = M.exterior (M.step (f i)) :=
      congrArg (fun p => p.2.2) (eq j)
    by_cases ext : M.exterior (M.step (f i))
    · exact .inl fun j => (status j).symm ▸ ext
    · exact .inr fun j hit => safe j ⟨hit, fun e => ext ((status j) ▸ e)⟩

/-- A regular exterior window has one first-return time and one isometric
coordinate change on the entire window, including at the return step. -/
theorem uniform [Finite A] (hr : 0 < r) {f : Window r → X} (wide : S.Wide f)
    (good : ∀ j, M.regular (f j)) :
    ∃ n, S.Wide (imageAt M.step f n) ∧
      ∀ j, First M.step M.terminal (f j) n ∧ M.exterior (run M.step n (f j)) := by
  apply gapReturns M.step M.exterior M.terminal f S.Wide M.injective M.stop
    (fun j => (good j).1) wide _ (S.pack hr)
  intro n clear shape
  apply S.advance hr shape
  intro j bad
  apply (good j).2
  refine ⟨n+1, ⟨Nat.zero_lt_succ _, bad.1, ?_⟩, bad⟩
  intro k hk hk'
  exact clear k hk (by omega) j

end Straight
end CurvedDudeney.Direct
