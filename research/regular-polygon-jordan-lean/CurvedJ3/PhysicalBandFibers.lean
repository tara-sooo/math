import CurvedJ3.PhysicalMiddles

/-! # All physical occurrences of a band coordinate

Fix one interior coordinate of a complete return. Its occurrences in
the original states are closed under both moves, including the two
caps. This gives the same trim on both owners of an ordinary seam.
-/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Dynamics
open Set Function CurvedDudeney Reversal
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

namespace Band

def crosses (b : Band d) (t : ℝ) (u : State d) : Prop :=
  ∃ j : Fin b.route.time,
    intrinsic d u = (Visit.owner (d := d) ⟨b,j⟩, Visit.coord (d := d) ⟨b,j⟩ t)

theorem crosses_congr (b : Band d) (t : ℝ) (u : State d) :
    b.crosses t (congruence d u) ↔ b.crosses t u := by
  unfold crosses
  rw [intrinsic_congruence]

theorem at_step (b : Band d) {t : ℝ} (ht : t ∈ b.1.1) {x : State d} (ex : encode d x = t)
    {i : ℕ} (hi : i < b.route.time) :
    b.crosses t ((F d)^[i] x) := by
  let j : Fin b.route.time := ⟨i,hi⟩
  let v : Visit d := ⟨b,j⟩
  obtain ⟨p,_,_,ep,_,h⟩ := v.actual ht
  have hp : p = x := encode_injective d (ep.trans ex.symm)
  subst p
  exact ⟨j,h⟩

theorem at_seam (b : Band d) {t : ℝ} (ht : t ∈ b.1.1) (u : State d)
    (hu : b.crosses t u) : b.crosses t (seam d u) ∧ u ∉ singular d := by
  obtain ⟨j,hj⟩ := hu
  let v : Visit d := ⟨b,j⟩
  obtain ⟨x,y,hx,ex,_,hv⟩ := v.actual ht
  change First (F d) (exterior d) (singular d) b.route.time x y at hx
  have regular (i : ℕ) (hi : i ≤ b.route.time) : (F d)^[i] x ∉ singular d := by
    by_cases h0 : i = 0
    · subst i
      exact disjoint_left.mp (terminal_disjoint d) hx.1
    rcases hi.eq_or_lt with h|h
    · rw [h,hx.2.2.2.1]
      exact disjoint_left.mp (terminal_disjoint d) hx.2.1
    · exact fun bad => hx.2.2.2.2 i (Nat.pos_of_ne_zero h0) h (Or.inr bad)
  rcases (fiber_iff d _ _).mp (hv.trans hj.symm) with h|h
  · change (F d)^[j.val] x = u at h
    subst u
    refine ⟨?_,regular _ j.isLt.le⟩
    cases hjv : j.val with
    | zero =>
      rw [iterate_zero_apply,(fixed_iff_terminal d x).mpr (Or.inl hx.1)]
      exact b.at_step ht ex (i := 0) hx.2.2.1
    | succ k =>
      rw [iterate_succ_apply']
      change b.crosses t (seam d (seam d (congruence d ((F d)^[k] x))))
      rw [seam_involutive,crosses_congr]
      exact b.at_step ht ex (by omega)
  · change congruence d ((F d)^[j.val] x) = u at h
    have next : seam d u = (F d)^[j.val + 1] x := by
      rw [iterate_succ_apply',← h]
      rfl
    have hle : j.val + 1 ≤ b.route.time := j.isLt
    refine ⟨?_,?_⟩
    · rw [next]
      rcases hle.eq_or_lt with last|before
      · rw [last,hx.2.2.2.1]
        have he : seam d u = y := next.trans (by rw [last,hx.2.2.2.1])
        have hy : y = u := (seam_involutive d).injective
          (((fixed_iff_terminal d y).mpr (Or.inl hx.2.1)).trans he.symm)
        rw [hy]
        exact ⟨j,hj⟩
      · exact b.at_step ht ex before
    · intro bad
      have he := (fixed_iff_terminal d u).mpr (Or.inr bad)
      apply regular _ hle
      rw [← next,he]
      exact bad

theorem crosses_seam (b : Band d) {t : ℝ} (ht : t ∈ b.1.1) (u : State d) :
    b.crosses t (seam d u) ↔ b.crosses t u := by
  refine ⟨fun h => ?_,fun h => (b.at_seam ht u h).1⟩
  have h' := (b.at_seam ht _ h).1
  rwa [seam_involutive] at h'

/-- There is at most one band and one real coordinate through a
material point. The step is also unique, even for repeated owners. -/
theorem unique_coordinate (b c : Band d) {s t : ℝ} (hs : s ∈ b.1.1) (ht : t ∈ c.1.1)
    {u : State d} (hb : b.crosses s u) (hc : c.crosses t u) : b = c ∧ s = t := by
  obtain ⟨j,hj⟩ := hb
  obtain ⟨k,hk⟩ := hc
  obtain ⟨he,eq⟩ := Visit.identify (d := d) ⟨b,j⟩ ⟨c,k⟩ hs ht (hj.symm.trans hk)
  exact ⟨congrArg (fun v : Visit d => v.1) he,eq⟩

#print axioms at_seam
#print axioms unique_coordinate
end Band
end RegularPolygonJordan.Dynamics
