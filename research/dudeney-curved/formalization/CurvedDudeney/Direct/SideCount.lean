import CurvedDudeney.Direct.SideCarriers

/-!
Counting the original exterior intervals. A side gap gives one physical
carrier. The midpoint of any exterior carrier recovers its unique gap.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set Beta Filter Topology
open scoped Classical
variable {D : Three} {I : Incidence D} {F : Skeleton I}

namespace Sides
variable {b : Bool} {n : ℕ} (B : Sides (phaseOfBit b) n)
  {J : IncidenceGeometry I} {g : Band (Fin n)}

private theorem gap_inj {k : Band (Fin n)}
    (hg : Band.Gap (B.regular J) g) (hk : Band.Gap (B.regular J) k)
    (same : B.arc g = B.arc k) : g = k := by
  have gm := hg.center.2
  obtain ⟨mid, free⟩ := hg.filled _ gm.1 gm.2
  have nc := (B.inside g.label g.mid mid).2
  have mem : B.edge g.label g.mid ∈ B.arc k := same ▸
    (show B.edge g.label g.mid ∈ B.arc g from ⟨_, Ioo_subset_Icc_self gm, rfl⟩)
  obtain ⟨t, ht, e⟩ := mem
  have ne (h : t = k.lo ∨ t = k.hi) : False := by
    have endpt := B.ends hk t h
    rw [e] at endpt
    exact endpt.elim nc free
  have lt := lt_of_le_of_ne ht.1 (fun h => ne (.inl h.symm))
  have gt := lt_of_le_of_ne ht.2 (fun h => ne (.inr h))
  have label := B.disjoint (hk.filled _ lt gt).1 mid e
  rw [label] at e
  have eq := B.inj _ e
  exact hg.unique hk hg.center ⟨label, eq ▸ lt, eq ▸ gt⟩

/-- An outer carrier with midpoint in the gap has the same label as its
realization. Two nearby points suffice for equality of supporting lines. -/
private theorem identify (S : SkeletonCertificate F) (hg : Band.Gap (B.regular J) g)
    (x : Pt F) (side : x.label.1 = b) {a : Occ F} (bit : a.1 = b)
    (eq : B.arc g = closedBand a)
    {t : ℝ} (hit : g.Has g.label t) (atPoint : B.edge g.label t = loc x) : a = x.label := by
  let f := B.edge g.label
  have mem (u : ℝ) (hu : u ∈ Ioo g.lo g.hi) : f u ∈ closedBand a :=
    eq.le ⟨u, Ioo_subset_Icc_self hu, rfl⟩
  have ax : loc x ∈ closedBand a := atPoint ▸ mem t hit.2
  have pa : phase a = phase x.label := congrArg phaseOfBit (bit.trans side.symm)
  have own : owner a = owner x.label := by
    have oa := owner_at a ax
    rw [pa] at oa
    by_contra diff
    have junction : ExteriorJunction D (phase x.label) (loc x) := by
      refine ⟨?_, two_owners oa (loc_owner x) diff⟩
      rw [phase, side, ← atPoint]
      exact (B.inside _ _ (hg.filled t hit.2.1 hit.2.2).1).1
    rw [phase, side, ← atPoint] at junction
    exact (hg.filled t hit.2.1 hit.2.2).2 ((J.junctionExact _ _).mpr junction)
  have near := straight_boundary J x
  rw [← pa, ← own, ← atPoint] at near
  have along : ∀ᶠ v in 𝓝 t, f v ∈ range (chart x.label) := by
    exact (((f.continuous_of_finiteDimensional.tendsto t).eventually near).and
      (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds (show t ∈ Ioo g.lo g.hi from hit.2)))).mono
      fun v h => h.1 (band_boundary a (mem v h.2))
  obtain ⟨l, r, mid, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp along
  obtain ⟨u, lt, hi⟩ := exists_between (lt_min mid.2 hit.2.2)
  have small := lt_min_iff.mp hi
  have ne : loc x ≠ f u := fun e => lt.ne (B.inj _ (atPoint.trans e))
  exact label_eq S (bit.trans side.symm) own
    (common_line _ _ ne (image_subset_range _ _ ax)
      (image_subset_range _ _ (mem u ⟨hit.2.1.trans lt, small.2⟩))
      ⟨_, rfl⟩ (sub ⟨mid.1.trans lt, small.1⟩)) ⟨_, ax, loc_mem x⟩

/-- The midpoint singles out the unique realization of the gap it hits. -/
private theorem locate_gap (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    {G : Finset (Band (Fin n))} (cov : Band.Cover (B.regular J) G)
    {p : Occ F} (out : p ∈ (layout F).outer) (bit : p.1 = b) :
    ∃ g ∈ G, ∀ a : Occ F, a.1 = b → B.arc g = closedBand a → a = p := by
  let x : Pt F := ⟨p, len p.2 / 2, half_pos (Carrier.pos p.2), half_lt_self (Carrier.pos p.2)⟩
  have ext : loc x ∈ frontier (outerRegion (phase x.label)) :=
    (outer_iff _).mp out (loc_mem x)
  obtain ⟨nc, free⟩ := exterior_regular J x ext
  have phaseEq : phase x.label = phaseOfBit b := congrArg phaseOfBit bit
  rw [phaseEq] at ext nc free
  obtain ⟨i, t, ht, eq⟩ := B.covers _ ext nc
  obtain ⟨g, hg, hit⟩ := cov.covers i t ⟨ht, eq.symm ▸ free⟩
  have atPoint : B.edge g.label t = loc x := by rw [hit.1, eq]
  exact ⟨g, hg, fun _ ha eq => B.identify S (cov.gaps _ hg) x bit ha eq
    ⟨rfl, hit.2⟩ atPoint⟩

theorem outer_gap (U : ExteriorFacts D) (J : IncidenceGeometry I)
    (S : SkeletonCertificate F) {p : Occ F} (out : p ∈ (layout F).outer) (bit : p.1 = b) :
    ∃ g, Band.Gap (B.regular J) g ∧ B.arc g = closedBand p := by
  obtain ⟨_, cov, _⟩ := B.gaps J
  obtain ⟨g, hg, identify⟩ := B.locate_gap J S cov out bit
  obtain ⟨a, ha, eq⟩ := B.realize U S (cov.gaps _ hg)
  exact ⟨g, cov.gaps _ hg, (identify a ha eq) ▸ eq⟩

include B in
theorem original_count (U : ExteriorFacts D) (J : IncidenceGeometry I)
    (S : SkeletonCertificate F) :
    ((layout F).outer.filter fun a => a.1 = b).card + (splitTips J (phaseOfBit b)).card =
      n + (J.junctions (phaseOfBit b)).card := by
  obtain ⟨G, cov, count⟩ := B.gaps J
  choose a ha using fun g hg => B.realize U S (cov.gaps g hg)
  suffices card : G.card = ((layout F).outer.filter fun a => a.1 = b).card by
    rwa [← card]
  apply Finset.card_bij a
  · intro g hg
    obtain ⟨bit, eq⟩ := ha g hg
    refine Finset.mem_filter.mpr ⟨(outer_iff _).mpr ?_, bit⟩
    rw [phase, bit, ← eq]
    exact B.arc_frontier (cov.gaps _ hg)
  · intro g hg k hk same
    apply B.gap_inj (cov.gaps g hg) (cov.gaps k hk)
    rw [(ha g hg).2, (ha k hk).2, same]
  · intro p hp
    obtain ⟨out, bit⟩ := Finset.mem_filter.mp hp
    obtain ⟨g, hg, eq⟩ := B.locate_gap J S cov out bit
    exact ⟨g, hg, eq _ (ha g hg).1 (ha g hg).2⟩

end Sides
end CurvedDudeney.Direct.Carrier
