import CurvedDudeney.Direct.TraceStep

/-!
Transport a right angle without a choice of oriented tangent or sector.
At distance r we need one boundary point on the perpendicular arm and a
test of which side of the boundary contains the backward extension.
-/
set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set Beta Filter Topology
open scoped Classical

structure CornerSample (K : Set Plane) (b : Bool) (f : ℝ → Plane) (r : ℝ) : Prop where
  arm : ∃ q ∈ frontier K, dist q (f 0) = r ∧ dist (f r) q ^ 2 = 2 * r ^ 2
  outside : b = true → f (-r) ∉ K
  inside : b = false → f (-r) ∈ interior K

def RightCorner (K : Set Plane) (b : Bool) (f : ℝ → Plane) :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), CornerSample K b f r

theorem CornerSample.move {K : Set Plane} {b : Bool} {f : ℝ → Plane} {r : ℝ}
    (h : CornerSample K b f r) (e : Plane ≃ᵢ Plane) :
    CornerSample (e '' K) b (e ∘ f) r := by
  have bd : e '' frontier K = frontier (e '' K) := e.toHomeomorph.image_frontier _
  have int : e '' interior K = interior (e '' K) := e.toHomeomorph.image_interior _
  obtain ⟨q, hq, d, a⟩ := h.arm
  refine ⟨⟨e q, bd.le (mem_image_of_mem _ hq), ?_, ?_⟩, fun bit hx => ?_, fun bit => ?_⟩
  · exact (e.dist_eq _ _).trans d
  · rw [Function.comp_apply, e.dist_eq, a]
  · exact h.outside bit (e.injective.mem_set_image.mp hx)
  · exact int.le (mem_image_of_mem _ (h.inside bit))

variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {J : IncidenceGeometry I} {S : SkeletonCertificate F}
  {u a b : Occ F} {s : ℝ} {k : ℕ} {f g : ℝ → Plane}

theorem Trace.move_corner (tr : Trace J S u s k a f) (next : Trace J S u s (k+1) b g)
    (hs : s = 0 ∨ s = len u.2) (h : RightCorner (D.placed (phase a) (owner a)) a.1 f) :
    RightCorner (D.placed (phase b) (owner a)) a.1 g := by
  obtain ⟨bit, eq⟩ := tr.advance next hs
  have ph : phase b = phase (other a) := congrArg phaseOfBit bit
  rw [eq, ph, ← transfer_image]
  exact h.mono fun _ h => h.move _

theorem Trace.move_boundary (tr : Trace J S u s k a f) (next : Trace J S u s (k+1) b g)
    (hs : s = 0 ∨ s = len u.2) :
    ∀ r ∈ Icc 0 (len u.2), g r ∈ frontier (D.placed (phase b) (owner a)) := by
  obtain ⟨bit, eq⟩ := tr.advance next hs
  have ph : phase b = phase (other a) := congrArg phaseOfBit bit
  have bd (K : Set Plane) : transfer a '' frontier K = frontier (transfer a '' K) :=
    (transfer a).toHomeomorph.image_frontier _
  rw [eq, ph, ← transfer_image, ← bd]
  exact fun r hr => mem_image_of_mem _ (tr.boundary r hr)

structure ContactPair (D : Three) (c : Placement) (p : Plane) (i j : Fin 3) : Prop where
  ne : i ≠ j
  left : i ∈ actualOwners D c p
  right : j ∈ actualOwners D c p
  small : (actualOwners D c p).card ≠ 3

variable {c : Placement} {p : Plane} {i j : Fin 3}

theorem contactPair_of_free {b : Bool}
    (free : (b, p) ∉ branchSites J) (ne : i ≠ j)
    (hi : p ∈ frontier (D.placed (phaseOfBit b) i))
    (hj : p ∈ frontier (D.placed (phaseOfBit b) j)) :
    ContactPair D (phaseOfBit b) p i j := by
  have left := (mem_actualOwners _ _ _ _).mpr hi
  have right := (mem_actualOwners _ _ _ _).mpr hj
  refine ⟨ne, left, right, fun card => free ?_⟩
  by_cases h : p ∈ interior (outerRegion (phaseOfBit b))
  · exact triple_subset J ((mem_tripleSites _ _ _).mpr ((J.tripleExact _ _).mpr ⟨h, card⟩))
  have out : p ∈ frontier (outerRegion (phaseOfBit b)) :=
    ⟨closure_mono (Alpha.placedSubset D _ i) hi.1, h⟩
  have mem : p ∈ branches J (phaseOfBit b) := Finset.mem_union_right _
    (Finset.mem_filter.mpr ⟨(J.junctionExact _ _).mpr ⟨out, two_owners left right ne⟩, card⟩)
  cases b <;> simpa [branchSites, phaseOfBit] using mem

namespace ContactPair

/-- The third closed piece is absent in a neighborhood of the contact.
This also applies when the contact itself is on the outer boundary. -/
theorem near (h : ContactPair D c p i j) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ Metric.ball p ρ, z ∈ interior (outerRegion c) →
      (z ∉ D.placed c i → z ∈ interior (D.placed c j)) ∧
      (z ∈ frontier (D.placed c i) → z ∈ frontier (D.placed c j)) := by
  let U := ⋂ k : {k : Fin 3 // k ≠ i ∧ k ≠ j}, (D.placed c k.val)ᶜ
  have op : IsOpen U := isOpen_iInter_of_finite fun k => (Alpha.placedClosed D c k.val).isOpen_compl
  have mem : p ∈ U := by
    refine mem_iInter.mpr fun k hk => ?_
    have hi := Alpha.frontierPlacedSubset D c i ((mem_actualOwners _ _ _ _).mp h.left)
    have hm := (mem_actualOwners _ _ _ _).mpr (Alpha.common_point_frontier k.property.1 hk hi)
    exact k.property.2 (other_unique h.left h.right hm h.ne k.property.1.symm h.small).symm
  obtain ⟨ρ, pos, sub⟩ := Metric.isOpen_iff.mp op p mem
  refine ⟨ρ, pos, fun z hz inz => ?_⟩
  have off (k : Fin 3) (ki : k ≠ i) (kj : k ≠ j) : z ∉ D.placed c k :=
    mem_iInter.mp (sub hz) ⟨k, ki, kj⟩
  constructor
  · intro out
    have sole (k : Fin 3) (kj : k ≠ j) : z ∉ D.placed c k := by
      by_cases ki : k = i
      · rwa [ki]
      exact off k ki kj
    obtain ⟨l, hl⟩ := mem_iUnion.mp ((Alpha.placedCover D c).ge (interior_subset inz))
    have eq : l = j := Classical.byContradiction fun ne => sole l ne hl
    exact Alpha.unique_owner_interior inz (eq ▸ hl) sole
  · intro fr
    obtain ⟨k, ki, hk⟩ := Alpha.interior_boundary_other_owner
      ((mem_actualOwners _ _ _ _).mpr fr) inz
    have fk := (mem_actualOwners _ _ _ _).mp hk
    have eq : k = j := Classical.byContradiction fun ne => off k ki ne (Alpha.frontierPlacedSubset D c k fk)
    rwa [← eq]

theorem switch_corner {bit : Bool} (h : ContactPair D c (f 0) i j)
    (inside : f 0 ∈ interior (outerRegion c)) (iso : Isometry f)
    (corner : RightCorner (D.placed c i) bit f) : RightCorner (D.placed c j) (!bit) f := by
  obtain ⟨ρ, hr, near⟩ := h.near
  obtain ⟨δ, hd, sub⟩ := Metric.isOpen_iff.mp isOpen_interior _ inside
  filter_upwards [corner, Ioo_mem_nhdsGT (lt_min hr hd)] with r sample hr'
  have ball (z : Plane) (d : dist z (f 0) = r) :
      z ∈ Metric.ball (f 0) ρ ∧ z ∈ interior (outerRegion c) :=
    ⟨d.trans_lt (lt_min_iff.mp hr'.2).1, sub (d.trans_lt (lt_min_iff.mp hr'.2).2)⟩
  obtain ⟨q, hq, d, a⟩ := sample.arm
  obtain ⟨bq, iq⟩ := ball q d
  obtain ⟨br, ir⟩ := ball (f (-r)) (by rw [iso.dist_eq, Real.dist_eq, sub_zero, abs_neg,
    abs_of_pos hr'.1])
  refine ⟨⟨q, (near q bq iq).2 hq, d, a⟩, fun bit' hj => ?_, fun bit' => ?_⟩
  · have fi := sample.inside (by simpa using bit')
    exact (Alpha.common_point_frontier h.ne (interior_subset fi) hj).2 fi
  · exact (near _ br ir).1 (sample.outside (by simpa using bit'))

end ContactPair
end CurvedDudeney.Direct.Carrier
