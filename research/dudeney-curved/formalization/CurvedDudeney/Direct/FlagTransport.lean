import CurvedDudeney.Direct.ClosedReturns

/-!
Follow the limiting endpoints of a return strip. The component assignment
already preserves unused open fibers. For a closed cylinder one also needs
the vertical fibers over the two ends of each selected segment.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier.Assignment
open Set Beta ExteriorGap
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {A : Type} (L : Assignment A)

def KeepsEnds (F : Skeleton I) :=
  ∀ (a : Occ F) (t : ℝ), t = 0 ∨ t = len a.2 →
    L.locate (siteAt a t) = L.locate (siteAt (other a) t)

variable {J : IncidenceGeometry I} {S : SkeletonCertificate F}

theorem same_fiber (H : L.Geometry J S) (ends : L.KeepsEnds F)
    {a : Occ F} {t : ℝ} (h : kept J S a t) :
    L.locate (siteAt a t) = L.locate (siteAt (other a) t) := by
  rcases h.1.1.eq_or_lt with e | lt
  · exact ends _ _ (.inl e.symm)
  rcases h.1.2.eq_or_lt with e | gt
  · exact ends _ _ (.inr e)
  let x : Pt F := ⟨a, t, lt, gt⟩
  exact (H.retained (L.locate (siteAt a t)) x (h.2 x rfl rfl) rfl).symm

/-- Including all intermediate legs is important: the end transported
through each congruence still avoids every open regular-return orbit. -/
theorem track_limit (H : L.Geometry J S) (ends : L.KeepsEnds F)
    {r z : ℝ} {f : Window r → Pt F} {a : Occ F} {u : Motion}
    (hr : 0 < r) (hz : z ∈ closure (Ioo (-r) r))
    (start : (system J S).straight.Track f a u)
    (free : kept J S a (u.eval z))
    (ret : ∀ j, (system J S).matching.onReturn (f j)) (n : ℕ) :
    ∃ b v, (system J S).straight.Track (imageAt (system J S).matching.step f n) b v ∧
      kept J S b (v.eval z) ∧ L.locate (siteAt a (u.eval z)) = L.locate (siteAt b (v.eval z)) := by
  have used (k : ℕ) (t : Window r) :
      (system J S).matching.onReturn (run (system J S).matching.step k (f t)) := by
    induction k with
    | zero => exact ret t
    | succ _ ih => exact (system J S).matching.onReturn_step ih
  induction n with
  | zero => exact ⟨a, u, start, free, rfl⟩
  | succ n ih =>
    obtain ⟨b, v, track, good, eq⟩ := ih
    let p := imageAt (system J S).matching.step f n
    have sw : (system J S).straight.Track (Lines.swap ∘ p) (other b) v := by
      intro j
      have e : (p j).label = b := (track j).1
      exact ⟨by change (Lines.swap (p j)).label = other b; simp only [Lines.swap, other, e],
        (track j).2⟩
    obtain ⟨⟨c, w, next⟩, _⟩ := (system J S).straight.advance (f := p) hr ⟨b, v, track⟩
      (fun t bad => (system J S).matching.through_off_return bad (used (n+1) t))
    obtain ⟨sites, off⟩ := kept_switch J S sw next hz (kept_other J S good)
    exact ⟨c, w, next, off, eq.trans ((L.same_fiber H ends good).trans (congrArg L.locate sites))⟩

variable {g h : Band (Occ F)}

theorem gap_kept
    (gap : Band.Gap ((system J S).straight.points (system J S).matching.regular) g)
    {s : ℝ} (hs : s = g.lo ∨ s = g.hi) : kept J S g.label s := by
  have sub : Ioo g.lo g.hi ⊆ Ioo 0 (len g.label.2) := by
    intro t ht
    obtain ⟨x, lab, eq, _⟩ := gap.filled t ht.1 ht.2
    change x.label = g.label at lab
    change x.pos = t at eq
    rw [← lab, ← eq]
    exact x.interior
  have bd := closure_mono sub
  rw [closure_Ioo gap.positive.ne, closure_Ioo (pos g.label.2).ne] at bd
  have mem : s ∈ Icc g.lo g.hi := by
    rcases hs with rfl | rfl
    · exact ⟨le_rfl, gap.positive.le⟩
    · exact ⟨gap.positive.le, le_rfl⟩
  refine ⟨bd mem, ?_⟩
  intro x lab eq used
  obtain ⟨y, hy, _, out, _⟩ := gap.filled _ gap.center.2.1 gap.center.2.2
  have ext : x.label ∈ (layout F).outer := by
    change y.label = g.label at hy
    rw [lab, ← hy]
    exact out
  have reg : (system J S).matching.regular x := by
    refine ⟨ext, ?_⟩
    rintro ⟨n, _, bad⟩
    exact ((system J S).matching.retained bad (Nat.zero_le n)).1 used
  have mid : (system J S).straight.points (system J S).matching.regular g.label s :=
    ⟨x, lab, eq, reg⟩
  exact hs.elim (fun e => gap.left (e ▸ mid)) (fun e => gap.right (e ▸ mid))

/-- The affine coordinate on every intermediate carrier has the same
limiting component as the starting flag. The state itself need only
exist at the interior coordinates. -/
theorem leg_limit (H : L.Geometry J S) (ends : L.KeepsEnds F)
    (leg : (system J S).straight.Leg g h)
    (gap : Band.Gap ((system J S).straight.points (system J S).matching.regular) g)
    {s : ℝ} (hs : s = g.lo ∨ s = g.hi) (n : ℕ) :
    ∃ (b : Occ F) (v : Motion), (∀ (t : Window g.rad) (x : Pt F), x.label = g.label → x.pos = g.mid + t →
      let y := run (system J S).matching.step n x
      y.label = b ∧ y.pos = v.eval t) ∧
      kept J S b (v.eval (s - g.mid)) ∧
      L.locate (siteAt g.label s) = L.locate (siteAt b (v.eval (s - g.mid))) := by
  choose f y path using leg.path
  let u : Motion := ⟨g.mid, false⟩
  let z := s - g.mid
  have val : u.eval z = s := by change g.mid + (s - g.mid) = s; ring
  have hz : z ∈ closure (Ioo (-g.rad) g.rad) := by
    rw [closure_Ioo (neg_lt_self gap.radius).ne]
    dsimp [z]
    rcases hs with rfl | rfl <;> constructor <;> linarith [g.lo_eq, g.hi_eq, gap.radius]
  have start : (system J S).straight.Track f g.label u :=
    fun t => ⟨(path t).1, (path t).2.1⟩
  have ret (t) : (system J S).matching.onReturn (f t) := by
    obtain ⟨_, _, hx, first, ret, _, _, hy⟩ := path t
    exact ⟨f t, _, 0, hx.1, first, ret.symm ▸ hy.1, Nat.zero_le _, rfl⟩
  obtain ⟨b, v, track, off, eq⟩ := L.track_limit H ends gap.radius hz start
    (by rw [val]; exact gap_kept gap hs) ret n
  rw [val] at eq
  refine ⟨b, v, ?_, off, eq⟩
  intro t x lab pos
  have same : x = f t := (system J S).straight.unique _ _
    (lab.trans (path t).1.symm) (pos.trans (path t).2.1.symm)
  subst x
  exact track t

/-- Both flags are carried to their own component. No return at the
endpoint as an open state is asserted. -/
theorem leg_end (H : L.Geometry J S) (ends : L.KeepsEnds F)
    (leg : (system J S).straight.Leg g h)
    (gap : Band.Gap ((system J S).straight.points (system J S).matching.regular) g)
    {s : ℝ} (hs : s = g.lo ∨ s = g.hi) :
    L.locate (siteAt g.label s) = L.locate (siteAt h.label (leg.extend s)) := by
  obtain ⟨b, v, track, _, eq⟩ := L.leg_limit H ends leg gap hs leg.time
  have hz : s - g.mid ∈ closure (Ioo (-g.rad) g.rad) := by
    rw [closure_Ioo (neg_lt_self gap.radius).ne]
    rcases hs with rfl | rfl <;> constructor <;> linarith [g.lo_eq, g.hi_eq, gap.radius]
  have last (t : Window g.rad) : b = h.label ∧ v.eval t = leg.motion.eval t := by
    obtain ⟨x, y, lab, pos, _, _, e, label, w, _⟩ := leg.path t
    have step : (run (system J S).matching.step leg.time x).label = b ∧
        (run (system J S).matching.step leg.time x).pos = v.eval t := track t x lab pos
    rw [e] at step
    exact ⟨step.1.symm.trans label, step.2.symm.trans w⟩
  have same : EqOn v.eval leg.motion.eval (Ioo (-g.rad) g.rad) :=
    fun t ht => (last ⟨t, ht⟩).2
  rw [(last (origin gap.radius)).1, same.closure v.continuous leg.motion.continuous hz] at eq
  exact eq

end CurvedDudeney.Direct.Carrier.Assignment
