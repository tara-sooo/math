import CurvedDudeney.Direct.CarrierMaximal

/-!
The uniqueness and exterior clauses of Physical.Incidence. They hold
even at marks: an additional collinear open contact there would persist
in a whole neighborhood, including at unmarked points.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set Beta Filter Topology

variable {D : Three} {I : Incidence D} {F : Skeleton I}

theorem in_closure (a : Occ F) : closedBand a ⊆ closure (outerRegion (phase a)) := by
  have sub : D.placed (phase a) (owner a) ⊆ outerRegion (phase a) := by
    have cov : (⋃ i, D.placed (phase a) i) = outerRegion (phase a) := by
      cases phase a
      · exact D.sourceCover
      · exact D.targetCover
    rw [← cov]
    exact subset_iUnion _ _
  exact (band_boundary a).trans (frontier_subset_closure.trans (closure_mono sub))

private theorem polygon_convex (c : Placement) : Convex ℝ (outerRegion c) := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  cases c
  · simp only [outerRegion, triangle, mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at hx hy ⊢
    refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), ?_, ?_⟩
    · linarith only [mul_le_mul_of_nonneg_left hx.2.1 ha, mul_le_mul_of_nonneg_left hy.2.1 hb]
    · linarith only [mul_le_mul_of_nonneg_left hx.2.2 ha, mul_le_mul_of_nonneg_left hy.2.2 hb,
        congrArg (fun t : ℝ => 2 * Real.sqrt 3 * t) hab]
  · simp only [outerRegion, square, mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at hx hy ⊢
    refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), ?_,
      add_nonneg (mul_nonneg ha hx.2.2.1) (mul_nonneg hb hy.2.2.1), ?_⟩
    · linarith only [mul_le_mul_of_nonneg_left hx.2.1 ha, mul_le_mul_of_nonneg_left hy.2.1 hb,
        congrArg (fun t : ℝ => equalAreaSide * t) hab]
    · linarith only [mul_le_mul_of_nonneg_left hx.2.2.2 ha, mul_le_mul_of_nonneg_left hy.2.2.2 hb,
        congrArg (fun t : ℝ => equalAreaSide * t) hab]

/-- Convexity distinguishes exterior and interior on the entire open
occurrence, even when one of the endpoints touches the outer polygon. -/
theorem interior_of_not_outer (x : Pt F) (he : x.label ∉ (layout F).outer) :
    loc x ∈ interior (outerRegion (phase x.label)) := by
  let a := x.label
  have someInside : ∃ s ∈ Icc 0 (len a.2), chart a s ∈ interior (outerRegion (phase a)) := by
    by_contra! miss
    apply he
    rw [outer_iff]
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨in_closure a ⟨s, hs, rfl⟩, miss s hs⟩
  obtain ⟨s, _, inside⟩ := someInside
  have ht : 0 < x.pos ∧ x.pos < len a.2 := x.interior
  have conv := polygon_convex (phase a)
  rcases lt_trichotomy x.pos s with l | e | r
  · have hz := in_closure a ⟨0, ⟨le_rfl, (pos _).le⟩, rfl⟩
    apply conv.openSegment_closure_interior_subset_interior hz inside
    rw [← image_openSegment, openSegment_eq_Ioo (ht.1.trans l)]
    exact ⟨x.pos, ⟨ht.1, l⟩, rfl⟩
  · subst s
    exact inside
  · have hz := in_closure a ⟨len a.2, ⟨(pos _).le, le_rfl⟩, rfl⟩
    apply conv.openSegment_interior_closure_subset_interior inside hz
    rw [← image_openSegment, openSegment_eq_Ioo (r.trans ht.2)]
    exact ⟨x.pos, ⟨r, ht.2⟩, rfl⟩

theorem owner_at (a : Occ F) {z : Plane} (hz : z ∈ closedBand a) :
    owner a ∈ actualOwners D (phase a) z :=
  (mem_actualOwners _ _ _ _).mpr (band_boundary _ hz)

theorem two_owners {s : Finset (Fin 3)} {i j : Fin 3} (hi : i ∈ s) (hj : j ∈ s)
    (ne : i ≠ j) : 2 ≤ s.card := by
  have sub : ({i,j} : Finset (Fin 3)) ⊆ s := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  simpa [ne] using Finset.card_le_card sub

theorem other_unique {s : Finset (Fin 3)} {i j k : Fin 3}
    (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (ij : i ≠ j) (ik : i ≠ k)
    (small : s.card ≠ 3) : j = k := by
  by_contra ne
  have sub : ({i,j,k} : Finset (Fin 3)) ⊆ s := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have lb : 3 ≤ s.card := by simpa [ij, ik, ne] using Finset.card_le_card sub
  exact small (le_antisymm (by simpa using Finset.card_le_univ s) lb)

theorem nearby_contact {x y : Pt F} (h : (layout F).contact x y) :
    ∀ᶠ t in 𝓝 x.pos, chart x.label t ∈ closedBand y.label := by
  let u := (layout F).change x.label y.label
  have spec (t : ℝ) : chart y.label (u.eval t) = chart x.label t :=
    (layout F).change_spec h.2.2 t
  have posEq : u.eval x.pos = y.pos := chart_inj y.label
    ((spec x.pos).trans (congrArg Prod.snd h.1))
  have hy : u.eval x.pos ∈ Ioo 0 (len y.label.2) := posEq.symm ▸ y.interior
  exact ((u.continuous.tendsto x.pos).eventually (isOpen_Ioo.mem_nhds hy)).mono
    fun t ht => ⟨u.eval t, Ioo_subset_Icc_self ht, spec t⟩

theorem contact_distinct (S : SkeletonCertificate F) {x y : Pt F}
    (h : (layout F).contact x y) : owner x.label ≠ owner y.label := by
  intro same
  have eq : loc x = loc y := congrArg Prod.snd h.1
  exact h.2.1 (label_eq S (congrArg (fun p : Bool × Plane => p.1) h.1) same h.2.2
    ⟨loc x, loc_mem x, eq.symm ▸ loc_mem y⟩)

theorem contact_phase {x y : Pt F} (h : (layout F).contact x y) :
    phase x.label = phase y.label :=
  congrArg (fun p : Bool × Plane => phaseOfBit p.1) h.1

theorem unmarked_near (J : IncidenceGeometry I) (x : Pt F)
    {P : ℝ → Prop} (near : ∀ᶠ t in 𝓝 x.pos, P t) :
    ∃ t, P t ∧ t ∈ Ioo 0 (len x.label.2) ∧
      chart x.label t ∉ J.junctions (phase x.label) ∧ chart x.label t ∉ J.triples (phase x.label) := by
  let c := phase x.label
  let A := (↑(J.junctions c) : Set Plane) ∪ ↑(J.triples c)
  have fin : A.Finite := (J.junctions c).finite_toSet.union (J.triples c).finite_toSet
  have ht : x.pos ∈ Ioo 0 (len x.label.2) := x.interior
  obtain ⟨l, r, h, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem near (isOpen_Ioo.mem_nhds ht))
  obtain ⟨t, htr, out⟩ := ((Ioo_infinite (h.1.trans h.2)).sdiff
    (fin.preimage (chart_inj x.label).injOn)).nonempty
  exact ⟨t, (sub htr).1, (sub htr).2, fun j => out (.inl j), fun k => out (.inr k)⟩

theorem exterior_free (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    (x y : Pt F) (hx : x.label ∈ (layout F).outer) : ¬ (layout F).contact x y := by
  intro h
  obtain ⟨t, hy, ht, out, _⟩ := unmarked_near J x (nearby_contact h)
  have mem : chart x.label t ∈ closedBand x.label := ⟨t, Ioo_subset_Icc_self ht, rfl⟩
  have other := owner_at y.label hy
  rw [← contact_phase h] at other
  exact out ((J.junctionExact _ _).mpr
    ⟨(outer_iff _).mp hx mem, two_owners (owner_at _ mem) other (contact_distinct S h)⟩)

theorem unique_contact (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    (x y z : Pt F) (h : (layout F).contact x y) (k : (layout F).contact x z) : y = z := by
  obtain ⟨t, ⟨hy, hz⟩, ht, nj, nt⟩ :=
    unmarked_near J x ((nearby_contact h).and (nearby_contact k))
  have mem : chart x.label t ∈ closedBand x.label := ⟨t, Ioo_subset_Icc_self ht, rfl⟩
  have oy := owner_at y.label hy
  have oz := owner_at z.label hz
  rw [← contact_phase h] at oy
  rw [← contact_phase k] at oz
  have eq : owner y.label = owner z.label := by
    apply other_unique (owner_at _ mem) oy oz (contact_distinct S h) (contact_distinct S k)
    intro card
    by_cases inside : chart x.label t ∈ interior (outerRegion (phase x.label))
    · exact nt ((J.tripleExact _ _).mpr ⟨inside, card⟩)
    · exact nj ((J.junctionExact _ _).mpr ⟨⟨in_closure _ mem, inside⟩, by omega⟩)
  have site : (layout F).site y = (layout F).site z := h.1.symm.trans k.1
  have same := label_eq S (a := y.label) (b := z.label) (congrArg (fun p : Bool × Plane => p.1) site) eq
    (h.2.2.symm.trans k.2.2) ⟨_, hy, hz⟩
  have coord : chart y.label y.pos = chart z.label z.pos := congrArg Prod.snd site
  rw [same] at coord
  have posEq := chart_inj _ coord
  cases y
  cases z
  simp only [Lines.Point.mk.injEq]
  exact ⟨same, posEq⟩

end CurvedDudeney.Direct.Carrier
