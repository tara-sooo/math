import CurvedDudeney.Direct.CarrierContact

/-!
At an interior point away from the triples, the other owner persists on
an open interval. Only the existence of a second owner uses the sector
sum. All subsequent arguments require just the boundary incidences.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set Beta Filter Topology
variable {D : Three} {I : Incidence D} {F : Skeleton I}

/-- This is the same conclusion as Alpha.interior_boundary_other_owner.
The version here needs only the existing incidence certificate. -/
theorem interior_other (J : IncidenceGeometry I)
    {c : Placement} {z : Plane} {i : Fin 3} (hi : i ∈ actualOwners D c z)
    (inside : z ∈ interior (outerRegion c)) :
    ∃ j, j ≠ i ∧ j ∈ actualOwners D c z := by
  obtain ⟨ρ, pos, get⟩ := J.sectors c z ⟨i, hi⟩
  obtain ⟨R⟩ := get (ρ / 2) (by linarith) (by linarith)
  by_contra! alone
  let u : {j // j ∈ actualOwners D c z} := ⟨i, hi⟩
  have sum := R.sumAngles
  unfold outerSectorAngle at sum
  rw [Finset.sum_eq_single u, if_pos inside] at sum
  · exact (R.sector u).lessFull.ne sum
  · intro v _ ne
    exact False.elim (alone v.val (fun e => ne (Subtype.ext e)) v.property)
  · exact fun h => False.elim (h (Finset.mem_attach _ _))

/-- Restrict to points near the given parameter. Owners absent at the
center cannot appear sufficiently close to it, by frontier closedness. -/
theorem nearby_owners (a : Occ F) (s : ℝ) :
    ∀ᶠ t in 𝓝 s, actualOwners D (phase a) (chart a t) ⊆ actualOwners D (phase a) (chart a s) := by
  change ∀ᶠ t in 𝓝 s, ∀ ⦃i : Fin 3⦄, i ∈ actualOwners D (phase a) (chart a t) →
    i ∈ actualOwners D (phase a) (chart a s)
  rw [eventually_all]
  intro i
  simp only [mem_actualOwners]
  by_cases h : chart a s ∈ frontier (D.placed (phase a) i)
  · exact Eventually.of_forall fun _ _ => h
  · exact ((chart_cont a).tendsto s |>.eventually
      (isClosed_frontier.isOpen_compl.mem_nhds h)).mono fun _ hn hx => False.elim (hn hx)

/-- In a neighborhood of a nontriple internal point the second owner
covers the entire straight boundary interval. -/
theorem shared_interval (J : IncidenceGeometry I) (x : Pt F)
    (he : x.label ∉ (layout F).outer) (ht : loc x ∉ J.triples (phase x.label)) :
    ∃ (j : Fin 3) (l r : ℝ), owner x.label ≠ j ∧ x.pos ∈ Ioo l r ∧
      Ioo l r ⊆ Ioo 0 (len x.label.2) ∧
      ∀ t ∈ Ioo l r, j ∈ actualOwners D (phase x.label) (chart x.label t) := by
  have inside := interior_of_not_outer x he
  have small : (actualOwners D (phase x.label) (loc x)).card ≠ 3 :=
    fun eq => ht ((J.tripleExact _ _).mpr ⟨inside, eq⟩)
  obtain ⟨j, diff, hj⟩ := interior_other J (loc_owner x) inside
  have mem : x.pos ∈ Ioo 0 (len x.label.2) := x.interior
  have within : ∀ᶠ t in 𝓝 x.pos, chart x.label t ∈ interior (outerRegion (phase x.label)) :=
    (chart_cont x.label).tendsto x.pos |>.eventually (isOpen_interior.mem_nhds inside)
  obtain ⟨l, r, hit, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (isOpen_Ioo.mem_nhds mem) (within.and (nearby_owners x.label x.pos)))
  refine ⟨j, l, r, diff.symm, hit, fun _ h => (sub h).1, ?_⟩
  intro t h
  obtain ⟨hpos, hi, owners⟩ := sub h
  have own := owner_at x.label (show chart x.label t ∈ closedBand x.label from
    ⟨t, Ioo_subset_Icc_self hpos, rfl⟩)
  obtain ⟨k, kd, hk⟩ := interior_other J own hi
  have eq := other_unique (loc_owner x) hj (owners hk) diff.symm kd.symm small
  exact eq.symm ▸ hk

/-- Transport selection across a single unmarked point, retaining the
actual owner and placement. -/
theorem selected_other (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    (a : Occ F) {j : Fin 3} (diff : owner a ≠ j) {t : ℝ} (ht : t ∈ Ioo 0 (len a.2))
    (hj : j ∈ actualOwners D (phase a) (chart a t))
    (free : raw a.2 t ∉ I.marks (phase a) (owner a)) :
    ∃ b : Occ F, b.1 = a.1 ∧ owner b = j ∧ chart a t ∈ closedBand b := by
  have mem : raw a.2 t ∈ (rep a.2).arc.carrier := by
    rw [← raw_image]
    exact mem_image_of_mem _ (Ioo_subset_Icc_self ht)
  let p : IntrinsicPoint D := ⟨owner a, raw a.2 t, (rep a.2).boundary mem⟩
  have hp : physical (phase a) p = chart a t := physical_eq_motion _ _
  obtain ⟨q, qo, hq⟩ := J.allPlacedBoundary _ _ _ hj
  have un : q.point ∉ I.marks (phase a) q.owner := by
    rw [J.markExact, hq, ← hp, ← J.markExact]
    exact free
  have ord : Ordinary I (phase a) p q := ⟨by rw [qo]; exact diff, hp.trans hq.symm, free, un⟩
  have sel : Selected F p := ⟨_, rep_mem a.2, rfl, mem⟩
  obtain ⟨u, hu, uo, uq⟩ := (S.ordinaryClosed _ _ _ ord).mp sel
  obtain ⟨k, same, car⟩ := selected_key hu
  let b : Occ F := (a.1, k)
  have eq : owner b = q.owner := same.trans uo
  refine ⟨b, rfl, eq.trans qo, ?_⟩
  rw [band_eq]
  refine ⟨q.point, car.symm ▸ uq, ?_⟩
  unfold motion
  rw [eq]
  exact (physical_eq_motion _ q).symm.trans hq

/-- Two unmarked samples on one selected partner suffice to determine
the whole supporting line. No regularity at the central point is used. -/
theorem find_partner (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    (a : Occ F) {j : Fin 3} {l r : ℝ} (diff : owner a ≠ j) (lt : l < r)
    (sub : Ioo l r ⊆ Ioo 0 (len a.2))
    (covers : ∀ t ∈ Ioo l r, j ∈ actualOwners D (phase a) (chart a t)) :
    ∃ b : Occ F, b.1 = a.1 ∧ owner b = j ∧ range (chart a) = range (chart b) ∧
      (chart a '' Ioo l r) ⊆ closedBand b := by
  have inj : Function.Injective (raw a.2) := by
    intro s t h
    exact chart_inj a (by rw [chart_apply, chart_apply, h])
  let marks := raw a.2 ⁻¹' (↑(I.marks (phase a) (owner a)) : Set Plane)
  have inf := (Ioo_infinite lt).sdiff ((I.marks (phase a) (owner a)).finite_toSet.preimage inj.injOn)
  have pick (t : ↥(Ioo l r \ marks)) := selected_other J S a diff (sub t.property.1)
    (covers _ t.property.1) t.property.2
  choose b hb using pick
  haveI : Infinite ↥(Ioo l r \ marks) := infinite_coe_iff.mpr inf
  obtain ⟨s, t, ne, same⟩ := Finite.exists_ne_map_eq_of_infinite b
  obtain ⟨side, own, hs⟩ := hb s
  have ht : chart a t ∈ closedBand (b s) := same.symm ▸ (hb t).2.2
  have line := common_line (chart a) (chart (b s))
    (fun h => ne (Subtype.ext (chart_inj a h))) (mem_range_self s.val) (mem_range_self t.val)
    (image_subset_range _ _ hs) (image_subset_range _ _ ht)
  refine ⟨b s, side, own, line, absorb S _ ((convex_Ioo _ _).affine_image _) ?_ ?_ ?_⟩
  · rw [← line]
    exact image_subset_range _ _
  · have phaseEq : phase (b s) = phase a := congrArg phaseOfBit side
    rw [phaseEq, own]
    rintro _ ⟨u, hu, rfl⟩
    exact (mem_actualOwners _ _ _ _).mp (covers _ hu)
  · exact ⟨_, ⟨s, s.property.1, rfl⟩, hs⟩

end CurvedDudeney.Direct.Carrier
