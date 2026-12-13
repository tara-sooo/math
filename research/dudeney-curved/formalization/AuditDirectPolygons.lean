import CurvedDudeney.Direct.DiskClassification
import Lean.Util.CollectAxioms

/-! Check both the side-count argument and the use of the existing
geometric results. In particular, returns_of_incidence must no longer
take PolygonCounts or a skeleton as an argument. -/

open Lean Elab Command CurvedDudeney.Direct in
run_cmd do
  let roots := #[``Carrier.Sides.gaps, ``Carrier.exterior_regular, ``Carrier.Sides.realize,
    ``Carrier.Sides.original_count, ``Carrier.initial_count, ``Carrier.split_limit,
    ``Carrier.counts_of_sides, ``Carrier.mem_corners, ``Carrier.Assignment.split_le,
    ``Carrier.Assignment.total_split, ``Carrier.Assignment.square_disk,
    ``Carrier.exteriorFacts, ``Carrier.actual_counts,
    ``Carrier.returns_of_incidence, ``Carrier.Assignment.counts,
    ``Carrier.cover_eq_initial, ``Carrier.WholeSide.length, ``Carrier.opposite_bands,
    ``Carrier.different_sides, ``Carrier.no_two_normals, ``Carrier.exceptional_geometry,
    ``Carrier.triangle_tip_of_three, ``Carrier.Assignment.exceptional_pair,
    ``Carrier.Assignment.no_branch_at_tip, ``Carrier.Assignment.exceptional_endpoint,
    ``Carrier.same_ray, ``Carrier.Trace.full_normal, ``Carrier.Assignment.exceptional_trace,
    ``Carrier.Trace.start, ``Carrier.Trace.advance, ``Carrier.Trace.switch_owner, ``Carrier.transfer_image,
    ``Carrier.Trace.move_corner, ``Carrier.contactPair_of_free, ``Carrier.ContactPair.switch_corner,
    ``Carrier.Trace.start_corner, ``Carrier.Trace.interior_end, ``Carrier.corner_arrival,
    ``Carrier.Trace.exterior_arm, ``Carrier.inward_normal, ``Carrier.Trace.normal_at_arrival,
    ``Carrier.Assignment.no_exception, ``Carrier.Assignment.disk_count,
    ``Carrier.Assignment.triangle_disk, ``Carrier.Assignment.classification]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in roots do
    let deps ← collectAxioms name
    for dep in deps do
      unless allowed.contains dep do throwError "Unexpected dependency of {name} on {dep}"
    logInfo m!"{name} depends on {deps}"

open CurvedDudeney CurvedDudeney.Direct CurvedDudeney.Direct.Carrier in
example {D : Three} {I : Incidence D} (J : IncidenceGeometry I) :
    ∃ (F : Skeleton I) (S : Beta.SkeletonCertificate F), (cuts J S).card ≤ 2 := by
  obtain ⟨F, S, _, _, _, _, le, _⟩ := returns_of_incidence J
  exact ⟨F, S, le⟩

open CurvedDudeney CurvedDudeney.Direct CurvedDudeney.Direct.Carrier in
example {D : Three} {I : Incidence D} {F : Skeleton I}
    {J : IncidenceGeometry I} {S : Beta.SkeletonCertificate F}
    {A : Type} [Fintype A] (L : Assignment A) (H : L.Geometry J S) (ends : L.KeepsEnds F) :
    let disks := (Finset.univ.filter fun i => L.rank i = 0).card
    (disks = 2 ∨ disks = 3) ∧
      ∃ i, L.rank i = 0 ∧ ∀ p, OuterCorner .source p → L.locate (false, p) = i := by
  obtain ⟨_, _, _, cases, count, _, tips⟩ := L.classification H ends
  exact ⟨by rcases cases with six | seven <;> omega, tips⟩
