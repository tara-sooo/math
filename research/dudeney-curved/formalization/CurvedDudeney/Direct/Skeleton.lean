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

/-- An open point on a carrier cannot occur even at an endpoint of a
different closed carrier of the same owner and placement. -/
theorem closed_unique (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    (x : Pt F) (a : Occ F) {s : ℝ} (hs : s ∈ Icc 0 (len a.2))
    (side : x.label.1 = a.1) (own : owner x.label = owner a) (eq : loc x = chart a s) :
    x.label = a ∧ x.pos = s := by
  have front := straight_boundary J x
  rw [show phase x.label = phase a from congrArg phaseOfBit side, own, eq] at front
  have near := (chart_cont a).tendsto s |>.eventually front
  obtain ⟨l, r, hit, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  have second : ∃ t ∈ Ioo l r, t ∈ Icc 0 (len a.2) ∧ s ≠ t := by
    rcases hs.1.eq_or_lt with zero | pos'
    · obtain ⟨t, st, other⟩ := exists_between (lt_min hit.2 (zero.symm.trans_lt (pos a.2)))
      obtain ⟨tr, bound⟩ := lt_min_iff.mp other
      exact ⟨t, ⟨hit.1.trans st, tr⟩, ⟨hs.1.trans st.le, bound.le⟩, st.ne⟩
    · obtain ⟨t, other, ts⟩ := exists_between (max_lt hit.1 pos')
      obtain ⟨lt, bound⟩ := max_lt_iff.mp other
      exact ⟨t, ⟨lt, ts.trans hit.2⟩, ⟨bound.le, ts.le.trans hs.2⟩, ts.ne'⟩
  obtain ⟨t, ht, mem, ne⟩ := second
  have line := common_line (chart x.label) (chart a) ((chart_inj a).ne ne)
    ⟨x.pos, eq⟩ (sub ht (band_boundary a ⟨t, mem, rfl⟩)) ⟨s, rfl⟩ ⟨t, rfl⟩
  have same := label_eq S side own line ⟨chart a s, eq ▸ loc_mem x, s, hs, rfl⟩
  unfold loc at eq
  rw [same] at eq
  exact ⟨same, chart_inj _ eq⟩

theorem stop_injective (J : IncidenceGeometry I) (S : SkeletonCertificate F) :
    InjOn (layout F).site (layout F).lines.stops := by
  intro x hx y _ site
  have side : x.label.1 = y.label.1 := congrArg (fun z : Bool × Plane => z.1) site
  have phaseEq : phase x.label = phase y.label := congrArg phaseOfBit side
  have eq : loc x = loc y := congrArg Prod.snd site
  have own := triple_owner J x y phaseEq eq (stop_triple J S hx)
  obtain ⟨same, coord⟩ := closed_unique J S x y.label
    (Ioo_subset_Icc_self (show y.pos ∈ Ioo 0 (len y.label.2) from y.interior)) side own eq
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
