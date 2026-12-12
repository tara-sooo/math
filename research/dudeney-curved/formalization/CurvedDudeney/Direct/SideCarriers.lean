import CurvedDudeney.Direct.SideGaps

/-!
An open selected interval on the exterior contains neither a polygon
corner nor a junction. Conversely a regular gap between consecutive
marks determines a selected maximal interval, including both endpoints.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set Beta
open scoped Classical
variable {D : Three} {I : Incidence D} {F : Skeleton I}

/-- The two exterior facts used from the original boundary construction. -/
structure ExteriorFacts (D : Three) : Prop where
  owner : ∀ {c : Placement} {U : Set Plane}, IsConnected U → U ⊆ frontier (outerRegion c) →
    (∀ z ∈ U, ¬ ExteriorJunction D c z) → ∃ i, U ⊆ frontier (D.placed c i)
  straight : ∀ c (p : IntrinsicPoint D), physical c p ∈ frontier (outerRegion c) →
    ¬ ExteriorJunction D c (physical c p) → ExteriorStraight c p

theorem exterior_regular (J : IncidenceGeometry I) (x : Pt F)
    (he : loc x ∈ frontier (outerRegion (phase x.label))) :
    ¬ OuterCorner (phase x.label) (loc x) ∧ loc x ∉ J.junctions (phase x.label) := by
  obtain ⟨ρ, hρ, get⟩ := J.sectors _ _ ⟨_, loc_owner x⟩
  obtain ⟨δ, hδ, flat⟩ := straight_angle J x
  have small := half_lt_self (lt_min hρ hδ)
  obtain ⟨R⟩ := get _ (half_pos (lt_min hρ hδ)) (lt_min_iff.mp small).1
  let A := (actualOwners D (phase x.label) (loc x)).attach
  let i : {i // i ∈ actualOwners D (phase x.label) (loc x)} := ⟨_, loc_owner x⟩
  have hi : i ∈ A := Finset.mem_attach _ _
  have sum := R.sumAngles
  unfold outerSectorAngle at sum
  rw [if_neg he.2, ← Finset.sum_erase_add _ _ hi, flat _ (lt_min_iff.mp small).2] at sum
  have nc : ¬ OuterCorner (phase x.label) (loc x) := by
    intro hc
    rw [if_pos hc] at sum
    have nonneg := Finset.sum_nonneg (s := A.erase i) (fun j _ => (R.sector j).positive.le)
    split at sum <;> linarith [Real.pi_pos]
  refine ⟨nc, fun hj => ?_⟩
  rw [if_neg nc] at sum
  have rest : (A.erase i).Nonempty := by
    have count := ((J.junctionExact _ _).mp hj).2
    rw [← Finset.card_pos, Finset.card_erase_of_mem hi, Finset.card_attach]
    omega
  have positive := Finset.sum_pos (fun j _ => (R.sector j).positive) rest
  linarith

private theorem selected_at (U : ExteriorFacts D) (J : IncidenceGeometry I)
    (S : SkeletonCertificate F) (b : Bool) {z : Plane} {i : Fin 3}
    (outer : z ∈ frontier (outerRegion (phaseOfBit b)))
    (free : ¬ ExteriorJunction D (phaseOfBit b) z)
    (placed : z ∈ frontier (D.placed (phaseOfBit b) i)) :
    ∃ a : Occ F, a.1 = b ∧ owner a = i ∧ z ∈ closedBand a := by
  obtain ⟨p, po, eq⟩ := J.allPlacedBoundary _ z i ((mem_actualOwners _ _ _ _).mpr placed)
  have ep := U.straight (phaseOfBit b) p (by rwa [eq]) (by rwa [eq])
  obtain ⟨u, hu, ho, mem⟩ := S.outerCovered _ _ ep
  obtain ⟨k, same, car⟩ := selected_key hu
  let a : Occ F := (b, k)
  have own : owner a = p.owner := same.trans ho
  refine ⟨a, rfl, own.trans po, ?_⟩
  rw [band_eq]
  refine ⟨p.point, car.symm ▸ mem, ?_⟩
  unfold motion
  rw [own]
  exact (physical_eq_motion _ p).symm.trans eq

namespace Sides
variable {b : Bool} {n : ℕ} (B : Sides (phaseOfBit b) n)
  {J : IncidenceGeometry I} {g : Band (Fin n)}

/-- Each open gap lies on one selected interval. The pair of samples
may be taken anywhere in the gap. -/
private theorem on_one (U : ExteriorFacts D) (S : SkeletonCertificate F)
    (h : Band.Gap (B.regular J) g) :
    ∃ a : Occ F, a.1 = b ∧ B.arc g ⊆ closedBand a := by
  let f := B.edge g.label
  have cont : Continuous f := f.continuous_of_finiteDimensional
  let W := f '' Ioo g.lo g.hi
  have hc : IsConnected W := (isConnected_Ioo h.positive).image _ cont.continuousOn
  have ext : W ⊆ frontier (outerRegion (phaseOfBit b)) := by
    rintro _ ⟨t, ht, rfl⟩
    exact (B.inside _ _ (h.filled _ ht.1 ht.2).1).1
  have free : ∀ z ∈ W, ¬ ExteriorJunction D (phaseOfBit b) z := by
    rintro _ ⟨t, ht, rfl⟩ hj
    exact (h.filled _ ht.1 ht.2).2 ((J.junctionExact _ _).mpr hj)
  obtain ⟨i, sub⟩ := U.owner hc ext free
  have mem (t : ↥(Ioo g.lo g.hi)) : f t ∈ W := ⟨t, t.property, rfl⟩
  choose a ha using fun t => selected_at U J S b (ext (mem t)) (free _ (mem t)) (sub (mem t))
  haveI : Infinite ↥(Ioo g.lo g.hi) := infinite_coe_iff.mpr (Ioo_infinite h.positive)
  obtain ⟨s, t, ne, same⟩ := Finite.exists_ne_map_eq_of_infinite a
  obtain ⟨bit, own, hs⟩ := ha s
  have ht : f t ∈ closedBand (a s) := same.symm ▸ (ha t).2.2
  have line := common_line f (chart (a s)) (x := f s) (y := f t)
    (fun e => ne (Subtype.ext (B.inj _ e))) (mem_range_self _) (mem_range_self _)
    (image_subset_range _ _ hs) (image_subset_range _ _ ht)
  have inc : W ⊆ closedBand (a s) := by
    apply absorb S _ ((convex_Ioo _ _).affine_image f) _ _ ⟨_, mem s, hs⟩
    · rw [← line]; exact image_subset_range _ _
    · unfold phase
      rw [bit, own]
      exact sub
  refine ⟨a s, bit, ?_⟩
  have closed : IsClosed (closedBand (a s)) := (isCompact_Icc.image (chart_cont _)).isClosed
  have pre : Ioo g.lo g.hi ⊆ f ⁻¹' closedBand (a s) :=
    fun t ht => inc ⟨t, ht, rfl⟩
  have cl := closure_minimal pre (closed.preimage cont)
  rw [closure_Ioo h.positive.ne] at cl
  exact image_subset_iff.mpr cl

theorem arc_frontier (h : Band.Gap (B.regular J) g) :
    B.arc g ⊆ frontier (outerRegion (phaseOfBit b)) := by
  have bd : Ioo g.lo g.hi ⊆ (B.edge g.label) ⁻¹' frontier (outerRegion (phaseOfBit b)) :=
    fun t ht => (B.inside _ _ (h.filled t ht.1 ht.2).1).1
  have cl := closure_minimal bd
    (isClosed_frontier.preimage (B.edge g.label).continuous_of_finiteDimensional)
  rw [closure_Ioo h.positive.ne] at cl
  exact image_subset_iff.mpr cl

/-- A gap endpoint is marked, so it cannot be in the open part of an
exterior carrier that contains the gap. -/
private theorem endpoint (h : Band.Gap (B.regular J) g) {a : Occ F}
    (bit : a.1 = b) (sub : B.arc g ⊆ closedBand a)
    {t : ℝ} (ht : t = g.lo ∨ t = g.hi) :
    B.edge g.label t = chart a 0 ∨ B.edge g.label t = chart a (len a.2) := by
  have ht' : t ∈ Icc g.lo g.hi := by
    rcases ht with rfl | rfl
    · exact ⟨le_rfl, h.positive.le⟩
    · exact ⟨h.positive.le, le_rfl⟩
  obtain ⟨v, hv, eq⟩ := sub ⟨t, ht', rfl⟩
  rcases hv.1.eq_or_lt with e | l
  · exact .inl (eq.symm.trans (congrArg (chart a) e.symm))
  rcases hv.2.eq_or_lt with e | r
  · exact .inr (eq.symm.trans (congrArg (chart a) e))
  let x : Pt F := ⟨a, v, l, r⟩
  have out : loc x ∈ frontier (outerRegion (phase x.label)) := by
    change chart a v ∈ frontier (outerRegion (phase a))
    rw [eq, phase, bit]
    exact B.arc_frontier h ⟨t, ht', rfl⟩
  have free := exterior_regular J x out
  change ¬ OuterCorner (phase a) (chart a v) ∧ chart a v ∉ J.junctions (phase a) at free
  rw [eq, phase, bit] at free
  exact False.elim ((B.ends h t ht).elim free.1 free.2)

theorem realize (U : ExteriorFacts D) (S : SkeletonCertificate F)
    (h : Band.Gap (B.regular J) g) :
    ∃ a : Occ F, a.1 = b ∧ B.arc g = closedBand a := by
  obtain ⟨a, bit, sub⟩ := B.on_one U S h
  refine ⟨a, bit, ?_⟩
  have ne := (B.inj g.label).ne h.positive.ne
  unfold arc closedBand
  rw [interval_image _ h.positive.le, interval_image _ (Carrier.pos _).le]
  rcases B.endpoint h bit sub (Or.inl (rfl : g.lo = g.lo)) with l | l <;>
    rcases B.endpoint h bit sub (Or.inr (rfl : g.hi = g.hi)) with r | r
  · exact (ne (l.trans r.symm)).elim
  · rw [l, r]
  · rw [l, r, segment_symm]
  · exact (ne (l.trans r.symm)).elim

end Sides
end CurvedDudeney.Direct.Carrier
