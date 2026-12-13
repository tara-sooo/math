import CurvedDudeney.Direct.NormalTrace

/-!
The same point on the initial open side can be used to compare successive
traces. The change of placement then determines the entire next line,
including the extension past the endpoint.
-/
set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set Beta ExteriorGap

variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {J : IncidenceGeometry I} {S : SkeletonCertificate F}
  {u a b : Occ F} {s : ℝ} {k : ℕ} {f g : ℝ → Plane}

/-- Move with the owner, before switching to the adjacent piece. -/
def transfer (a : Occ F) : Plane ≃ᵢ Plane :=
  (motion a).symm.trans (motion (other a))

theorem transfer_loc (x : Pt F) : transfer x.label (loc x) = loc (Lines.swap x) := by
  change motion (other x.label) ((motion x.label).symm (motion x.label (raw x.label.2 x.pos))) =
    motion (other x.label) (raw x.label.2 x.pos)
  rw [IsometryEquiv.symm_apply_apply]

theorem transfer_image (a : Occ F) :
    transfer a '' D.placed (phase a) (owner a) = D.placed (phase (other a)) (owner a) := by
  have eq (b : Occ F) : D.placed (phase b) (owner b) = motion b '' D.pieces (owner b) := by
    unfold motion placementMotion
    cases phase b
    · exact (Set.image_id _).symm
    · rfl
  change _ = D.placed (phase (other a)) (owner (other a))
  rw [eq a, eq (other a), image_image]
  have same (p : Plane) : transfer a (motion a p) = motion (other a) p := by
    change motion (other a) ((motion a).symm (motion a p)) = _
    rw [IsometryEquiv.symm_apply_apply]
  exact congrArg (fun h : Plane → Plane => h '' D.pieces (owner a)) (funext same)

namespace Trace

theorem run_at (tr : Trace J S u s k a f) (hs : s = 0 ∨ s = len u.2)
    (x : Pt F) (hx : x.label = u) :
    (run (system J S).matching.step k x).label = a ∧
    loc (run (system J S).matching.step k x) = f |x.pos - s| := by
  have bounds (y : Pt F) (hy : y.label = u) : y.pos ∈ Ioo 0 (len u.2) :=
    hy ▸ (show y.pos ∈ Ioo 0 (len y.label.2) from y.interior)
  have px := bounds x hx
  have inside : |x.pos - s| ∈ Ioo 0 (len u.2) := by
    rcases hs with rfl | rfl
    · rwa [sub_zero, abs_of_pos px.1]
    · rw [abs_of_neg (sub_neg.mpr px.2)]
      constructor <;> linarith [px.1, px.2]
  obtain ⟨y, hy, eq, lab, val⟩ := tr.follows _ inside
  have py := bounds y hy
  have same : y = x := by
    apply (system J S).straight.unique _ _ (hy.trans hx.symm)
    change y.pos = x.pos
    rcases hs with rfl | rfl
    · rwa [sub_zero, sub_zero, abs_of_pos py.1, abs_of_pos px.1] at eq
    · rw [abs_of_neg (sub_neg.mpr py.2), abs_of_neg (sub_neg.mpr px.2)] at eq
      linarith
  subst y
  exact ⟨lab, val⟩

theorem start (tr : Trace J S u s 0 a f) : a = u ∧ f 0 = chart u s := by
  obtain ⟨x, hx, _, ha, _⟩ := tr.follows _ ⟨half_pos (pos u.2), half_lt_self (pos u.2)⟩
  refine ⟨Eq.trans (show x.label = a from ha).symm hx, ?_⟩
  have eq : EqOn (fun t => dist (f t) (chart u s)) id (Ioo 0 (len u.2)) := by
    intro t ht
    obtain ⟨y, hy, hpos, _, e⟩ := tr.follows t ht
    change chart y.label y.pos = f t at e
    change dist (f t) (chart u s) = t
    rw [← e, hy, chart_dist, hpos]
  have hz : (0 : ℝ) ∈ closure (Ioo 0 (len u.2)) := by
    rw [closure_Ioo (pos _).ne]
    exact ⟨le_rfl, (pos _).le⟩
  exact dist_eq_zero.mp (eq.closure (tr.metric.continuous.dist continuous_const) continuous_id hz)

theorem advance (tr : Trace J S u s k a f) (next : Trace J S u s (k+1) b g)
    (hs : s = 0 ∨ s = len u.2) : b.1 = (!a.1) ∧ g = transfer a ∘ f := by
  have follows (r : ℝ) (hr : r ∈ Ioo 0 (len u.2)) :
      b.1 = (!a.1) ∧ g r = transfer a (f r) := by
    obtain ⟨x, hx, eq, lab, val⟩ := tr.follows r hr
    obtain ⟨lb, vb⟩ := next.run_at hs x hx
    let y := run (system J S).matching.step k x
    have e : (b.1, g r) = ((!a.1), transfer a (f r)) := by
      rw [eq] at vb
      rw [← lb, ← vb, ← lab, ← val, transfer_loc]
      exact switch_site (Lines.swap y)
    exact Prod.mk.inj e
  have eq : EqOn g (transfer a ∘ f) (Ioo 0 (len u.2)) := fun r hr => (follows r hr).2
  have hz : (0 : ℝ) ∈ closure (Ioo 0 (len u.2)) := by
    rw [closure_Ioo (pos _).ne]
    exact ⟨le_rfl, (pos _).le⟩
  have ht := half_pos (pos u.2)
  obtain ⟨bit, hit⟩ := follows _ ⟨ht, half_lt_self (pos u.2)⟩
  have iso := (transfer a).isometry.comp tr.metric
  exact ⟨bit, same_ray next.metric iso ht (eq.closure next.metric.continuous iso.continuous hz) hit⟩

theorem switch_owner (tr : Trace J S u s k a f) (next : Trace J S u s (k+1) b g)
    (hs : s = 0 ∨ s = len u.2) (x : Pt F) (hx : x.label = u)
    (live : ¬ (system J S).matching.terminal (run (system J S).matching.step (k+1) x)) :
    owner a ≠ owner b ∧ ∀ r ∈ Ioo 0 (len u.2), g r ∈ interior (outerRegion (phase b)) := by
  let y := Lines.swap (run (system J S).matching.step k x)
  have moved : Lines.switch y ≠ y := by
    intro h
    apply live
    change Lines.switch (Lines.switch y) = Lines.switch y
    exact congrArg Lines.switch h
  have la : owner y.label = owner a := by
    change owner (run (system J S).matching.step k x).label = owner a
    rw [(tr.run_at hs x hx).1]
  have lb : (Lines.switch y).label = b := (next.run_at hs x hx).1
  have ne := contact_distinct S (((layout F).overlap_iff _ _).mp (Lines.switch_overlap moved))
  rw [la, lb] at ne
  have nonext : b ∉ (layout F).outer := by
    intro ext
    apply live
    apply (system J S).matching.stop
    change (Lines.switch y).label ∈ (layout F).outer
    rwa [lb]
  refine ⟨ne, fun r hr => ?_⟩
  obtain ⟨z, _, _, lab, e⟩ := next.follows r hr
  rw [← lab, ← e]
  exact interior_of_not_outer _ (lab.symm ▸ nonext)

end Trace
end CurvedDudeney.Direct.Carrier
