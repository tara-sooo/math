import CurvedDudeney.Direct.CarrierReturns

/-!
A selected interval runs along both local boundary germs of its owner.
We use the topology of the embedded arcs, without choosing an orientation
of the boundary or assuming the existence of tangents.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set Beta Filter Topology
variable {D : Three} {I : Incidence D} {F : Skeleton I}

/-- A nontrivial connected subset of an arc containing its start covers
a neighborhood of the start in the arc. -/
private theorem arc_near (a : Arc) {x : Plane} (ha : a.start = x) {U : Set Plane}
    (conn : IsPreconnected U) (hx : x ∈ U) (non : ∃ z ∈ U, z ≠ x) (sub : U ⊆ a.carrier) :
    ∀ᶠ z in 𝓝 x, z ∈ a.carrier → z ∈ U := by
  obtain ⟨z, hz, ne⟩ := non
  obtain ⟨s, es⟩ := sub hz
  have gt : 0 < s := unitInterval.pos_iff_ne_zero.mpr (fun h =>
    ne (es.symm.trans ((congrArg a.point h).trans ha)))
  have pre := conn.preimage_of_isClosedMap a.injective a.continuous.isClosedMap sub
  have h0 : (0 : ↥unitInterval) ∈ a.point ⁻¹' U := by change a.start ∈ U; rwa [ha]
  have hs : s ∈ a.point ⁻¹' U := by change a.point s ∈ U; rwa [es]
  have avoid : x ∉ a.point '' Icc s 1 := by
    rintro ⟨t, ht, e⟩
    have eq : t = 0 := a.injective (e.trans ha.symm)
    exact gt.not_ge (ht.1.trans_eq eq)
  apply (eventually_mem_set.mpr ((isCompact_Icc.image a.continuous).isClosed.isOpen_compl.mem_nhds
    avoid)).mono
  rintro _ outside ⟨t, rfl⟩
  exact pre.Icc_subset h0 hs ⟨unitInterval.nonneg', le_of_not_gt
    (fun h => outside ⟨t, ⟨h.le, unitInterval.le_one'⟩, rfl⟩)⟩

private theorem choose_germ {c : Placement} {x : Plane} {i : Fin 3}
    (G : BoundaryGerms D c x i) {U : Set Plane}
    (conn : IsPreconnected U) (avoid : x ∉ U)
    (sub : U ⊆ G.incoming.carrier ∪ G.outgoing.carrier) :
    U ⊆ G.incoming.carrier ∨ U ⊆ G.outgoing.carrier := by
  by_contra! h
  obtain ⟨p, hp, np⟩ := not_subset.mp h.1
  obtain ⟨q, hq, nq⟩ := not_subset.mp h.2
  obtain ⟨z, hz, a, b⟩ := isPreconnected_closed_iff.mp conn _ _
    (isCompact_range G.incoming.continuous).isClosed
    (isCompact_range G.outgoing.continuous).isClosed sub
    ⟨q, hq, (sub hq).resolve_right nq⟩ ⟨p, hp, (sub hp).resolve_left np⟩
  exact avoid ((show z = x from G.meet.le ⟨a, b⟩) ▸ hz)

theorem straight_boundary (J : IncidenceGeometry I) (x : Pt F) :
    ∀ᶠ z in 𝓝 (loc x), z ∈ frontier (D.placed (phase x.label) (owner x.label)) →
      z ∈ range (chart x.label) := by
  obtain ⟨δ, pos, get⟩ := J.sectors _ _ ⟨_, loc_owner x⟩
  obtain ⟨R⟩ := get (δ / 2) (half_pos pos) (half_lt_self pos)
  let G := (R.sector ⟨_, loc_owner x⟩).germs
  obtain ⟨ρ, hr, ex⟩ := G.exhausts
  let f := chart x.label
  have mem : x.pos ∈ Ioo 0 (len x.label.2) := x.interior
  have near : ∀ᶠ t in 𝓝 x.pos, f t ∈ Metric.ball (loc x) ρ :=
    (chart_cont _).tendsto _ |>.eventually (Metric.ball_mem_nhds _ hr)
  obtain ⟨l, r, hit, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (isOpen_Ioo.mem_nhds mem) near)
  have cov : f '' Ioo l r ⊆ G.incoming.carrier ∪ G.outgoing.carrier := by
    rintro _ ⟨t, ht, rfl⟩
    exact (ex.le ⟨band_boundary _ ⟨t, Ioo_subset_Icc_self (sub ht).1, rfl⟩, (sub ht).2⟩).1
  have inj : Function.Injective f := chart_inj _
  have L := choose_germ G (U := f '' Ioo l x.pos)
    (isPreconnected_Ioo.image _ (chart_cont _).continuousOn)
    (by rintro ⟨t, ht, eq⟩; exact ht.2.ne (inj eq))
    ((image_mono (Ioo_subset_Ioo_right hit.2.le)).trans cov)
  have T := choose_germ G (U := f '' Ioo x.pos r)
    (isPreconnected_Ioo.image _ (chart_cont _).continuousOn)
    (by rintro ⟨t, ht, eq⟩; exact ht.1.ne (inj eq).symm)
    ((image_mono (Ioo_subset_Ioo_left hit.1.le)).trans cov)
  have left (a : Arc) (ha : a.start = loc x) (h : f '' Ioo l x.pos ⊆ a.carrier) :
      ∀ᶠ z in 𝓝 (loc x), z ∈ a.carrier → z ∈ range f := by
    obtain ⟨s, h₁, h₂⟩ := exists_between hit.1
    have suba : f '' Ioc l x.pos ⊆ a.carrier := by
      rintro _ ⟨t, ht, rfl⟩
      rcases ht.2.eq_or_lt with e | lt
      · exact ⟨0, ha.trans (congrArg f e.symm)⟩
      · exact h ⟨t, ⟨ht.1, lt⟩, rfl⟩
    exact (arc_near a ha (isPreconnected_Ioc.image _ (chart_cont _).continuousOn)
      ⟨_, ⟨hit.1, le_rfl⟩, rfl⟩ ⟨_, ⟨s, ⟨h₁, h₂.le⟩, rfl⟩, fun e => h₂.ne (inj e)⟩ suba).mono
      fun _ H m => image_subset_range _ _ (H m)
  have right (a : Arc) (ha : a.start = loc x) (h : f '' Ioo x.pos r ⊆ a.carrier) :
      (∀ᶠ z in 𝓝 (loc x), z ∈ a.carrier → z ∈ range f) ∧ ¬ f '' Ioo l x.pos ⊆ a.carrier := by
    obtain ⟨s, h₁, h₂⟩ := exists_between hit.2
    have suba : f '' Ico x.pos r ⊆ a.carrier := by
      rintro _ ⟨t, ht, rfl⟩
      rcases ht.1.eq_or_lt with e | lt
      · exact ⟨0, ha.trans (congrArg f e)⟩
      · exact h ⟨t, ⟨lt, ht.2⟩, rfl⟩
    have next := arc_near a ha (isPreconnected_Ico.image _ (chart_cont _).continuousOn)
      ⟨_, ⟨le_rfl, hit.2⟩, rfl⟩ ⟨_, ⟨s, ⟨h₁.le, h₂⟩, rfl⟩, fun e => h₁.ne (inj e).symm⟩ suba
    refine ⟨next.mono fun _ H m => image_subset_range _ _ (H m), ?_⟩
    intro both
    have small : ∀ᶠ t in 𝓝 x.pos, f t ∈ a.carrier → f t ∈ f '' Ico x.pos r :=
      (chart_cont _).tendsto _ |>.eventually next
    obtain ⟨p, q, mid, incl⟩ := mem_nhds_iff_exists_Ioo_subset.mp small
    obtain ⟨t, ht, ht'⟩ := exists_between (max_lt hit.1 mid.1)
    obtain ⟨u, hu, eq⟩ := incl (show t ∈ Ioo p q from ⟨(max_lt_iff.mp ht).2, ht'.trans mid.2⟩)
      (both ⟨t, ⟨(max_lt_iff.mp ht).1, ht'⟩, rfl⟩)
    exact ht'.not_ge (hu.1.trans_eq (inj eq))
  have pair : ∀ᶠ z in 𝓝 (loc x), (z ∈ G.incoming.carrier → z ∈ range f) ∧
      (z ∈ G.outgoing.carrier → z ∈ range f) := by
    rcases T with h | h
    · have H := right _ G.incomingStart h
      exact H.1.and (left _ G.outgoingStart (L.resolve_left H.2))
    · have H := right _ G.outgoingStart h
      exact (left _ G.incomingStart (L.resolve_right H.2)).and H.1
  exact (pair.and (eventually_mem_set.mpr (Metric.ball_mem_nhds _ hr))).mono
    fun _ h hz => (ex.le ⟨hz, h.2⟩).1.elim h.1.1 h.1.2

end CurvedDudeney.Direct.Carrier
