import CurvedDudeney.Direct.CarrierAngles

/-!
The direct exterior reduction for the existing geometric certificates.
A stop is determined by its placement and physical point, even when
several selected arcs have that point on their closed carriers.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set Beta Filter Topology
open scoped Classical
variable {D : Three} {I : Incidence D} {F : Skeleton I}

theorem stop_injective (J : IncidenceGeometry I) (S : SkeletonCertificate F) :
    InjOn (layout F).site (layout F).lines.stops := by
  intro x hx y _ site
  have side : x.label.1 = y.label.1 := congrArg (fun z : Bool × Plane => z.1) site
  have phaseEq : phase x.label = phase y.label := congrArg phaseOfBit side
  have eq : loc x = loc y := congrArg Prod.snd site
  have own := triple_owner J x y phaseEq eq (stop_triple J S hx)
  have front := straight_boundary J x
  rw [phaseEq, own, eq] at front
  have near : ∀ᶠ t in 𝓝 y.pos, chart y.label t ∈ range (chart x.label) := by
    have mid : y.pos ∈ Ioo 0 (len y.label.2) := y.interior
    exact (((chart_cont y.label).tendsto y.pos |>.eventually front).and
      (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds mid))).mono fun t H =>
        H.1 (band_boundary _ ⟨t, Ioo_subset_Icc_self H.2, rfl⟩)
  obtain ⟨l, r, hit, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  obtain ⟨t, lt, tr⟩ := exists_between hit.2
  have ne : loc y ≠ chart y.label t := fun h => lt.ne (chart_inj _ h)
  have line := common_line (chart x.label) (chart y.label) ne ⟨x.pos, eq⟩
    (sub ⟨hit.1.trans lt, tr⟩) ⟨_, rfl⟩ ⟨_, rfl⟩
  have same := label_eq S (a := x.label) (b := y.label) side own line
    ⟨loc y, eq ▸ loc_mem x, loc_mem y⟩
  unfold loc at eq
  rw [same] at eq
  have coord := chart_inj _ eq
  cases x
  cases y
  simp only [Lines.Point.mk.injEq]
  exact ⟨same, coord⟩

theorem stops_le_triples (J : IncidenceGeometry I) (S : SkeletonCertificate F) :
    (Physical.finite_stops (incidence J S)).toFinset.card ≤
      I.interiorTriples .source + I.interiorTriples .target := by
  rw [← tripleSites_card J]
  apply Finset.card_le_card_of_injOn (layout F).site
  · intro x hx
    exact Physical.stop_marked (incidence J S) (by simpa using hx)
  · simpa only [Set.Finite.coe_toFinset] using stop_injective J S

/-- An exterior cut consumes a distinct interior triple. -/
theorem cuts_le_triples (J : IncidenceGeometry I) (S : SkeletonCertificate F) :
    (cuts J S).card ≤ I.interiorTriples .source + I.interiorTriples .target := by
  obtain ⟨_, _, _, _, le⟩ := exterior_returns J S
  exact le.trans (stops_le_triples J S)

theorem cuts_le_three (J : IncidenceGeometry I) (S : SkeletonCertificate F) :
    (cuts J S).card ≤ 3 :=
  (cuts_le_triples J S).trans (Nat.add_le_add I.sourceTriples I.targetTriples)

/-- The only localization needed for a component is that the first stop
of each of its cuts lies in the specified list of sites. -/
theorem local_cuts (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    (starts : Finset (Pt F)) (sites : Finset (Bool × Plane))
    (sub : starts ⊆ cuts J S)
    (hit : ∀ x ∈ starts, (layout F).site ((system J S).matching.hit x) ∈ sites) :
    starts.card ≤ sites.card := by
  have stop (x : Pt F) (h : (system J S).matching.through x) :
      x ∈ (layout F).lines.stops := ⟨(Lines.switch_fixed x).mp h.1, h.2⟩
  apply (system J S).matching.cuts_le_branches starts sites (layout F).site _ hit
    (fun x y hx hy => stop_injective J S (stop x hx) (stop y hy))
  intro x hx
  simpa only [cuts, Set.Finite.mem_toFinset] using sub hx

end CurvedDudeney.Direct.Carrier
