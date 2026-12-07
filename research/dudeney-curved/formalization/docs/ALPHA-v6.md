# Alpha v6: actual local sides, flag links and orientation

## Checkpoints

- Fixed common base: `3ddf1c523f5dfb93fac3f038b72909775ff32b9e` (base CI [47786159983](https://github.com/tara-sooo/math/actions/runs/47786159983), success).
- Previous alpha v5: `3282d4fd15dddb7291a34d745aec61ff16330467`, CI [47756165879](https://github.com/tara-sooo/math/actions/runs/47756165879), 1810 first-party declarations audited. Its EnumerationFree module is included byte-identically in v6.
- Paper: `6fb9fd39fa5b4b1c6ee1a0bc3e0b80bfd7c8121f`, enumeration-free-independent/COMPRESSED-PROOF.md, §§1–1.1.
- Branch: `research/dudeney-curved-formalization-v6-alpha`. Source checkpoint: `e66d653d7073d341a2c2e5514d7ca4b291e242d5`. Comparison against base shows eight added files, no changes to existing files. Fixed toolchain and role snapshots retained.

## New implementation (LocalSides built; full CI pending)

All paths below relative to CurvedDudeney/Alpha. These are proof scripts and data structures, not yet a verified new provider. Imports form a one-way chain from the verified EnumerationFree module.

| File | Main content |
| --- | --- |
| LocalSides.lean | straighten_arc_endpoints; relative_arc_chart; chart_labels; local_frontier_sides. Relative Schoenflies carries the specified endpoints to the model bottom side. Split a small model ball into two convex halves and pull back; identify the actual side using regular closedness. |
| ActualSide.lean | crosscut_actual_side, crosscut_other_exit, ball_circle_geometry, firstExit_actual_side. The actual interior near the vertex agrees with a cut cell, and a distinct branch off the selected interior exits on the other boundary arc. |
| ActualAngle.lean | firstExit_actual_side_no_other, ActualSideAt, actualSideAt_motion, actual_cut_pair_motion, motionFirstExit_prefix, ray_angle_radius_invariant, straightSegment_firstExit_vector, nonflat_exit_angle. Transport actual side and first exits; ordered normalized straight rays give radius-independent angle. |
| OuterLink.lean | JordanBoundaryPair, outerGerm_owner, faceGerm_partner, local_face_germ_at_most_two. Include exterior as a genuine face with two germs; every flag has a partner on another face, and three faces cannot share a germ. |
| FlagCycle.lean | ActualFlagLink, flag_partner_existsUnique, actualFlagLink_exists, actual_link_contact_flags, actualFlagLink_connected. Distinguish flags by incident face and Bool; use two fixed-point-free involutions (within-face flip and across-branch partner). The generated relation is connected; parallel seams remain distinct. This is the unoriented combinatorial link, not yet a positive geometric cyclic order. |
| PositiveSector.lean | actualSideAt_unique, ExitCCWBetween, exitCCWArc, PositiveExitSector, motionPositive, motionNegative. Require actual interior agreement in addition to the dot/determinant equations; transport the witness under an isometry, swapping endpoints when the determinant is negative. |
| AuditV6.lean | Named audits and transitive audit of all first-party declarations in the import closure. |

No tangent, finite total circle-intersection, polygonal approximation of arbitrary Jordan boundaries, or enumerated incidence case table is used. The first-exit restriction is essential. A distinct branch is confined to the complementary crosscut cell by connectedness of its open prefix and the local actual-side agreement.

## Provider status

- Inherited and verified: the v5 first-exit and local-star lemmas; `certifiedCutExtraction_of_sectors` (conditional).
- New unconditional `Alpha.localSectors : LocalSectorConstruction`: **not supplied**.
- New unconditional `Alpha.certifiedCutExtraction : CertifiedCutExtraction`: **not supplied**.
- Eta's `StraightCornerAngleSupply`: **not supplied**; the ray invariance and isometry transport proofs are ingredients, not the complete supply.

## Additive API proposal and remaining mathematical obligations

The proposed side witness is implemented in the alpha-only PositiveSector module:

```lean
def ActualSideAt (K A P : Set Plane) (x : Plane) : Prop :=
  ∃ e : ℝ, 0 < e ∧ interior K ∩ Metric.ball x e =
    Schoenflies.inside (A ∪ P) ∩ Metric.ball x e
```

`PositiveExitSector (K P : Set Plane) (x p q : Plane) (r : ℝ)` records positive radius, two distinct on-circle exits, angle in (0, 2π), dot/determinant equations, and `actual : ActualSideAt K (exitCCWArc x r p q) P x`. Here P must be supplied by the actual first-exit crosscut. The arc is defined by cyclic signs of three determinants. This explicit side condition is necessary because angle sums and trig data alone do not identify the actual interior rather than the complementary region. No shared API has been altered.

To finish:

1. Prove the two determinant-defined closed CCW arcs are the two actual cut-pair arcs of a circle (including antipodal endpoints), and identify their lengths with the oriented angles. Prove existence of a PositiveExitSector for actual first-exit prefixes, by choosing the order that matches the actual side.
2. Extend the synchronized first-exit star to the exterior-inclusive flag data, and use the chosen arcs/no-other-exit lemma to identify the geometric cycle. Establish the exterior side of the polygon via its local wedge, including ordinary edge points and corners. Show consecutive angle addition telescopes around one positive cycle. The exterior face takes the complementary angle; subtract it to obtain exactly outerSectorAngle.
3. Establish oriented opposite-flag matching in that cycle and consistency under changing the sufficiently small radius. Convert the witnesses into existing LocalSector/SectorFamily and prove LocalSectorConstruction. Apply the existing certifiedCutExtraction_of_sectors.
4. For Eta/Gamma, instantiate the straight ray invariance at the two maximal straight germs of every StraightCorner; prove the two germs cannot be collinear (otherwise maximality merges the intervals), and use the actual-side orientation and isometry transport to choose one intrinsic angle function simultaneously at all retained corners. The exact proposed contract is in docs/ETA.md (StraightCornerAngleSupply); do not replace it by a claim about arbitrary, possibly complementary SectorFamily choices.

## CI / audit

Dedicated workflow .github/workflows/dudeney-curved-v6-alpha.yml uses the original pinned toolchain/dependencies, original v5 pin checker, v6 role snapshot checker, policy checker, build of PositiveSector and transitive AuditV6.

- [47798809073](https://github.com/tara-sooo/math/actions/runs/47798809073): fixed inputs/policy passed, LocalSides.relative_arc_chart hit 200000 heartbeat limit; dependent declaration failed.
- [47799992508](https://github.com/tara-sooo/math/actions/runs/47799992508), job 146563271686: pins/snapshots/policy passed, inherited EnumerationFree built; increased limit still timed out at 4000000 heartbeats. Also exposed misplaced set_option after a documentation comment. Audit skipped.
- Source checkpoint 140734b7f799c5de323f5c36d020b424172584a6 removes the misplaced option and decomposes the chart proof into model endpoint bounds, convex model halves, and pullback lemma. The latest source also includes the flag link and positive witness modules.
- [47801666983](https://github.com/tara-sooo/math/actions/runs/47801666983), job 146569008110: pinned inputs/policy passed; `relative_arc_chart` still reached 200000 heartbeats at `whnf`; downstream build failed and audit was skipped.
- Source `110d8aae4bfd6b380d5f20dc31dc79c67d3ed7d4` further separates the explicitly typed open-neighborhood construction (`chart_model_ball`) from the explicit pullback witnesses (`chart_pullback_neighborhood`), keeping the chart theorem statement unchanged. [47804942414](https://github.com/tara-sooo/math/actions/runs/47804942414) passed pins/snapshots/policy; compilation was still in progress when superseded by the next repair; no successful audit was observed.
- Source `8fc979f585d649a3fb508a6028d700e72d474864` corrects the constant-continuity proof using explicitly typed functions (the pinned Mathlib theorem does not have a named `c` argument), and makes the preimage membership proof explicit. Dedicated CI now restores/saves only compiled pinned Schoenflies dependencies; first-party build and audit steps remain mandatory. [47806226666](https://github.com/tara-sooo/math/actions/runs/47806226666) was triggered for this source; completed with failure in ActualSide (job 146584876345). `LocalSides` built successfully (4.0s, job 8813/8818); the relative chart and local frontier-side lemmas now pass kernel compilation. Audit skipped. The pinned Schoenflies cache was saved successfully (36,318,121 bytes).
- ActualSide errors: wrong namespace for `isCompact_closedBall`, `frontier_closedBall` and `interior_closedBall`; dependent reverse rewrites at lines 147, 150, 154, 157. Repair `c30c08b2c76a8d11cd33dac4eceea2449cadc24c` uses the unqualified pinned Mathlib lemmas, rewrites the exit-distance facts forward, and proves noncoincidence by equality composition. Follow-up `e66d653d7073d341a2c2e5514d7ca4b291e242d5` repairs the same dependent sphere-membership rewrites in ActualAngle. Both files read back exactly. [47808337393](https://github.com/tara-sooo/math/actions/runs/47808337393) is the new exact-source CI; final result pending. Existing base and v5 verification remain valid.
- No local Lean toolchain was available in this execution environment; GitHub Actions is the actual build mechanism.
