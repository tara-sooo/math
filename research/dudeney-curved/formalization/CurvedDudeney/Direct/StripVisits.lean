import CurvedDudeney.Direct.Exterior
import CurvedDudeney.Direct.Retained

/-!
A point of an owner cylinder is visited at most once when each exterior
pair is traversed in just one direction. The step index stops immediately
before the final state, so it counts crossings, not level vertices.
-/
set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct
open Set ExteriorGap
variable {X A : Type} {M : Matching X}

namespace Matching
variable (M : Matching X) {x y : X} {n m i j : ℕ}

/-- Cancel the shorter prefix. A remaining nonempty prefix would reach
a terminal state before the first stop. -/
theorem prefix_unique (tx : M.terminal x) (ty : M.terminal y)
    (fx : First M.step M.terminal x n) (fy : First M.step M.terminal y m)
    (hi : i < n) (hj : j < m) (eq : run M.step i x = run M.step j y) :
    i = j ∧ x = y := by
  have le : i ≤ j := by
    by_contra! lt
    have hit : run M.step (i-j) x = y := by
      apply cancel M.injective j
      rw [← runAdd, Nat.add_sub_of_le lt.le, eq]
    exact fx.2.2 (i-j) (by omega) (by omega) (hit.symm ▸ ty)
  have ge : j ≤ i := by
    by_contra! lt
    have hit : run M.step (j-i) y = x := by
      apply cancel M.injective i
      rw [← runAdd, Nat.add_sub_of_le lt.le, eq]
    exact fy.2.2 (j-i) (by omega) (by omega) (hit.symm ▸ tx)
  obtain rfl := le_antisymm le ge
  exact ⟨rfl, cancel M.injective _ _ _ eq⟩

/-- The reverse itinerary crosses the same cylinder in the other direction. -/
theorem reverse_crossing (h : First M.step M.terminal x n) (hi : i < n) :
    M.C (run M.step i x) = run M.step (n-(i+1)) (run M.step n x) := by
  have eq := M.reverse x (show n-(i+1) ≤ n by omega)
  rw [show M.I (run M.step n x) = run M.step n x from h.2.1,
    show n-(n-(i+1)) = i+1 by omega, run, step, M.switch] at eq
  exact eq.symm

end Matching

namespace Straight
variable {S : Straight M A} {g h : Band A} {G : Finset (Band A)}

namespace Leg
variable (L : S.Leg g h)

def entry (t : Window g.rad) : X := (L.path t).choose

def visit (k : ℕ) (t : Window g.rad) : X := run M.step k (L.entry t)

theorem itinerary (t : Window g.rad) :
    S.carrier (L.entry t) = g.label ∧ S.pos (L.entry t) = g.mid + t ∧
    M.regular (L.entry t) ∧ First M.step M.terminal (L.entry t) L.time ∧
    M.regular (L.visit L.time t) ∧
    h.Has (S.carrier (L.visit L.time t)) (S.pos (L.visit L.time t)) := by
  obtain ⟨y, a, z, reg, first, ret, b, w, good⟩ := (L.path t).choose_spec
  have eq : L.visit L.time t = y := ret
  rw [eq]
  have hit := L.motion.inside t
  rw [mem_Ioo] at hit
  refine ⟨a, z, reg, first, good, b.symm, ?_, ?_⟩ <;> linarith [L.lower, L.upper]

theorem initial (t : Window g.rad) : g.Has (S.carrier (L.entry t)) (S.pos (L.entry t)) := by
  obtain ⟨a, z, _⟩ := L.itinerary t
  refine ⟨a.symm, ?_, ?_⟩ <;> linarith [g.lo_eq, g.hi_eq, t.property.1, t.property.2]

theorem used (t : Window g.rad) (k : ℕ) : M.onReturn (L.visit k t) := by
  obtain ⟨_, _, reg, first, good, _⟩ := L.itinerary t
  induction k with
  | zero => exact ⟨L.entry t, _, 0, reg.1, first, good.1, Nat.zero_le _, rfl⟩
  | succ _ ih => exact M.onReturn_step ih

theorem wide (hr : 0 < g.rad) (k : ℕ) : S.Wide (L.visit k) := by
  induction k with
  | zero =>
    exact ⟨g.label, ⟨g.mid, false⟩, fun t => ⟨(L.itinerary t).1, (L.itinerary t).2.1⟩⟩
  | succ k ih =>
    exact (S.advance hr ih (fun t bad => M.through_off_return bad (L.used t (k+1)))).1

end Leg

namespace Pairing
variable (P : S.Pairing G)

/-- The whole open window is disjoint from every other representative
and step, even if two visits are compared with opposite orientations. -/
theorem visit_unique (cover : Band.Cover (S.points M.regular) G)
    {a b : ↥G} (ha : P.first a) (hb : P.first b)
    {i j : ℕ} (hi : i < (P.legs a).time) (hj : j < (P.legs b).time)
    (s : Window a.val.rad) (t : Window b.val.rad)
    (meet : (P.legs a).visit i s = (P.legs b).visit j t ∨
      M.C ((P.legs a).visit i s) = (P.legs b).visit j t) :
    a = b ∧ i = j ∧ s.val = t.val := by
  obtain ⟨_, z, reg, first, _, mate⟩ := (P.legs a).itinerary s
  obtain ⟨_, w, reg', first', _⟩ := (P.legs b).itinerary t
  have init := (P.legs b).initial t
  rcases meet with eq | rev
  · obtain ⟨time, same⟩ := M.prefix_unique (M.stop _ reg.1) (M.stop _ reg'.1)
      first first' hi hj eq
    rw [← same] at init w
    have ab : a = b := Subtype.ext ((cover.gaps _ a.property).unique
      (cover.gaps _ b.property) ((P.legs a).initial s) init)
    refine ⟨ab, time, ?_⟩
    have mid : a.val.mid = b.val.mid := congrArg (fun g : ↥G => g.val.mid) ab
    rw [mid] at z
    exact add_left_cancel (z.symm.trans w)
  · unfold Leg.visit at rev
    rw [M.reverse_crossing first hi] at rev
    obtain ⟨_, same⟩ := M.prefix_unique (i := (P.legs a).time - (i+1)) first.2.1 (M.stop _ reg'.1)
      (M.reverseFirst (M.stop _ reg.1) first).1 first' (by omega) hj rev
    change (P.legs a).visit (P.legs a).time s = (P.legs b).entry t at same
    rw [← same] at init
    have ab : P.mate a = b := Subtype.ext ((cover.gaps _ (P.mate a).property).unique
      (cover.gaps _ b.property) mate init)
    exact ((P.opposite a).mp ha (ab.symm ▸ hb)).elim

end Pairing
end Straight
end CurvedDudeney.Direct
