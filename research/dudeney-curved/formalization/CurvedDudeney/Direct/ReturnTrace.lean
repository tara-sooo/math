import CurvedDudeney.Direct.FlagTransport

/-!
At each time the open points of a whole returning band sit on a single
carrier, at their original distances from its limiting flag. The limit
shares the component of the flag and the full closed image lies on the
boundary of one owner.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set Beta ExteriorGap
variable {D : Three} {I : Incidence D} {F : Skeleton I}

structure Trace (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    (a : Occ F) (s : ℝ) (n : ℕ) (b : Occ F) (γ : ℝ → Plane) : Prop where
  metric : Isometry γ
  boundary : ∀ t ∈ Icc 0 (len a.2), γ t ∈ frontier (D.placed (phase b) (owner b))
  follows : ∀ t ∈ Ioo 0 (len a.2), ∃ x : Pt F, x.label = a ∧ |x.pos - s| = t ∧
    (run (system J S).matching.step n x).label = b ∧
    loc (run (system J S).matching.step n x) = γ t

private theorem motion_iso (v : Motion) : Isometry v.eval := by
  apply Isometry.of_dist_eq
  intro s t
  rw [Real.dist_eq, Real.dist_eq]
  unfold Motion.eval
  split
  · rw [show v.center - s - (v.center - t) = -(s-t) by ring, abs_neg]
  · rw [show v.center + s - (v.center + t) = s-t by ring]

private theorem from_end {a : Occ F} {s : ℝ} (hs : s = 0 ∨ s = len a.2) :
    ∃ w : Motion, w.eval 0 = s ∧ ∀ t ∈ Ioo 0 (len a.2), w.eval t ∈ Ioo 0 (len a.2) := by
  rcases hs with rfl | rfl
  · refine ⟨⟨0, false⟩, by simp, fun t ht => ?_⟩
    simpa [Motion.eval] using ht
  · refine ⟨⟨len a.2, true⟩, by simp, fun t ht => ?_⟩
    change len a.2 - t ∈ Ioo 0 (len a.2)
    exact ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩

namespace Assignment
variable {A : Type} (L : Assignment A) {J : IncidenceGeometry I} {S : SkeletonCertificate F}
  {a : Occ F} {s : ℝ} {h : Band (Occ F)}

theorem leg_trace (H : L.Geometry J S) (ends : L.KeepsEnds F)
    (leg : (system J S).straight.Leg ((layout F).lines.whole a) h)
    (gap : Band.Gap ((system J S).straight.points (system J S).matching.regular)
      ((layout F).lines.whole a))
    (hs : s = 0 ∨ s = len a.2) (n : ℕ) :
    ∃ b γ, Trace J S a s n b γ ∧ L.locate (b.1, γ 0) = L.locate (siteAt a s) := by
  let g := (layout F).lines.whole a
  obtain ⟨b, v, track, _, eq⟩ := L.leg_limit H ends leg gap hs n
  obtain ⟨w, zero, into⟩ := from_end (a := a) hs
  let γ (t : ℝ) := chart b (v.eval (w.eval t - g.mid))
  have iso : Isometry γ := by
    apply Isometry.of_dist_eq
    intro t u
    dsimp only [γ]
    rw [chart_dist, ← Real.dist_eq, (motion_iso v).dist_eq, Real.dist_eq,
      sub_sub_sub_cancel_right, ← Real.dist_eq, (motion_iso w).dist_eq]
  have follows (t : ℝ) (ht : t ∈ Ioo 0 (len a.2)) :
      ∃ x : Pt F, x.label = a ∧ |x.pos - s| = t ∧
        (run (system J S).matching.step n x).label = b ∧
        loc (run (system J S).matching.step n x) = γ t := by
    let x : Pt F := ⟨a, w.eval t, into t ht⟩
    have hit : g.lo < w.eval t ∧ w.eval t < g.hi := into t ht
    let j : Window g.rad := ⟨w.eval t - g.mid, by
      constructor <;> linarith [hit.1, hit.2, g.lo_eq, g.hi_eq]⟩
    obtain ⟨lab, val⟩ := track j x rfl (by
      change w.eval t = g.mid + (w.eval t - g.mid)
      ring)
    refine ⟨x, rfl, ?_, lab, ?_⟩
    · change |w.eval t - s| = t
      rw [← zero, ← Real.dist_eq, (motion_iso w).dist_eq, Real.dist_eq,
        sub_zero, abs_of_pos ht.1]
    · change chart (run (system J S).matching.step n x).label
        (run (system J S).matching.step n x).pos = chart b (v.eval j)
      rw [lab, val]
  refine ⟨b, γ, ⟨iso, ?_, follows⟩, ?_⟩
  · have sub : Ioo 0 (len a.2) ⊆ γ ⁻¹' frontier (D.placed (phase b) (owner b)) := by
      intro t ht
      obtain ⟨x, _, _, lab, e⟩ := follows t ht
      have mem := loc_mem (run (system J S).matching.step n x)
      rw [lab, e] at mem
      exact band_boundary _ mem
    have cl := closure_minimal sub (isClosed_frontier.preimage iso.continuous)
    rw [closure_Ioo (pos _).ne] at cl
    exact fun _ ht => cl ht
  · dsimp only [γ]
    rw [zero]
    exact eq.symm

end Assignment
end CurvedDudeney.Direct.Carrier
