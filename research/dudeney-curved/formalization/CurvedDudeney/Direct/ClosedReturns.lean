import CurvedDudeney.Direct.PhysicalRows

/-!
An open window of ordinary returns extends along its itinerary. A limiting
coordinate may be an endpoint of a selected carrier. If it is interior
and belongs to a regular return, the inverse switch is locally constant
in its label, so the preceding coordinate belongs to a regular return too.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set Beta Filter Topology ExteriorGap
variable {D : Three} {I : Incidence D} {F : Skeleton I}

def siteAt (a : Occ F) (s : ℝ) : Bool × Plane := (a.1, chart a s)
def other (a : Occ F) : Occ F := (!a.1, a.2)

variable (J : IncidenceGeometry I) (S : SkeletonCertificate F)

/-- The point is on the closed carrier but is not an open state used by a
regular return. This includes actual carrier endpoints and singular cuts. -/
def kept (a : Occ F) (s : ℝ) :=
  s ∈ Icc 0 (len a.2) ∧
  ∀ x : Pt F, x.label = a → x.pos = s → ¬ (system J S).matching.onReturn x

theorem kept_other {a : Occ F} {s : ℝ} (h : kept J S a s) : kept J S (other a) s := by
  refine ⟨h.1, fun x hx hs ret => h.2 (Lines.swap x) ?_ hs
    ((system J S).matching.onReturn_congruence ret)⟩
  simp [Lines.swap, hx, other]

private theorem inverse_near {x : Pt F} (h : (system J S).matching.onReturn x) :
    ∀ᶠ t in 𝓝 x.pos, ∀ y : Pt F, y.label = x.label → y.pos = t →
      (Lines.switch y).label = (Lines.switch x).label := by
  by_cases fx : Lines.switch x = x
  · have out : x.label ∈ (layout F).outer := by
      by_contra bad
      exact (system J S).matching.through_off_return ⟨fx, bad⟩ h
    exact Eventually.of_forall fun _ y eq _ => by
      rw [(system J S).fixed_outer y (eq.symm ▸ out), fx, eq]
  · exact (system J S).nearby x fx

variable {r z : ℝ} {f : Window r → Pt F} {a b : Occ F} {u v : Motion}

private theorem in_closed_track (tr : (system J S).straight.Track f a u)
    (hz : z ∈ closure (Ioo (-r) r)) : u.eval z ∈ Icc 0 (len a.2) := by
  refine closure_minimal (s := Ioo (-r) r) (t := u.eval ⁻¹' Icc 0 (len a.2)) ?_
    (isClosed_Icc.preimage u.continuous) hz
  intro t ht
  let j : Window r := ⟨t, ht⟩
  have bounds : (f j).pos ∈ Ioo 0 (len (f j).label.2) := (f j).interior
  obtain ⟨eq, val⟩ : (f j).label = a ∧ (f j).pos = u.eval j := tr j
  rw [eq, val] at bounds
  exact Ioo_subset_Icc_self bounds

/-- At a limit the two charts give the same physical site. In particular
the limit cannot enter the open part of a different return by a switch. -/
theorem kept_switch (tr : (system J S).straight.Track f a u)
    (next : (system J S).straight.Track (Lines.switch ∘ f) b v)
    (hz : z ∈ closure (Ioo (-r) r)) (h : kept J S a (u.eval z)) :
    siteAt a (u.eval z) = siteAt b (v.eval z) ∧ kept J S b (v.eval z) := by
  have sites : EqOn (siteAt a ∘ u.eval) (siteAt b ∘ v.eval) (Ioo (-r) r) := by
    intro t ht
    let j : Window r := ⟨t, ht⟩
    have e : siteAt (f j).label (f j).pos =
        siteAt (Lines.switch (f j)).label (Lines.switch (f j)).pos :=
      (switch_site (f j)).symm
    obtain ⟨aa, uu⟩ : (f j).label = a ∧ (f j).pos = u.eval j := tr j
    obtain ⟨bb, vv⟩ : (Lines.switch (f j)).label = b ∧
        (Lines.switch (f j)).pos = v.eval j := next j
    rw [aa, uu, bb, vv] at e
    exact e
  have cont (p : Occ F) (m : Motion) : Continuous (siteAt p ∘ m.eval) :=
    continuous_const.prodMk ((chart_cont p).comp m.continuous)
  have eq : siteAt a (u.eval z) = siteAt b (v.eval z) :=
    sites.closure (cont a u) (cont b v) hz
  refine ⟨eq, in_closed_track J S next hz, ?_⟩
  intro x xb xv ret
  have near := inverse_near J S ret
  rw [xv] at near
  obtain ⟨j, hj⟩ := mem_closure_iff_nhds'.mp hz _ ((v.continuous.tendsto z).eventually near)
  obtain ⟨bb, vv⟩ : (Lines.switch (f j)).label = b ∧
      (Lines.switch (f j)).pos = v.eval j := next j
  have lab := hj (Lines.switch (f j)) (bb.trans xb.symm) vv
  rw [(system J S).twice] at lab
  have xa : (Lines.switch x).label = a := lab.symm.trans (tr j).1
  refine h.2 (Lines.switch x) xa ?_ ((system J S).matching.onReturn_switch ret)
  have e : siteAt (Lines.switch x).label (Lines.switch x).pos = siteAt x.label x.pos :=
    switch_site x
  rw [xa, xb, xv, ← eq] at e
  exact chart_inj a (congrArg Prod.snd e)

end CurvedDudeney.Direct.Carrier
