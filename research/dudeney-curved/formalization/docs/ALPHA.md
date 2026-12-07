# Alpha v5 handoff — 2026-12-07

Base: `1c62850814f7c3e4ee95d5e7e7353588159b62f1`; branch `research/dudeney-curved-formalization-v5-alpha`. Paper: `6fb9fd39fa5b4b1c6ee1a0bc3e0b80bfd7c8121f`, COMPRESSED-PROOF.md, AUDIT.md, LEAN-PLAN.md; v5 docs/ROLES.md. Base dedicated CI [47735329058](https://github.com/tara-sooo/math/actions/runs/47735329058) completed successfully. No change to Statement, shared API, dependency pins, other role code, or previous research branches.

## Implementation status

| Provider | Status |
|---|---|
| `Alpha.exteriorIntervals : ExteriorIntervalSupply` | Kernel-verified; dedicated CI and transitive axiom audit passed |
| `Alpha.localSectors : LocalSectorConstruction` | Partial mathematical lemmas; coherent positively oriented sector family remains open |
| `Alpha.certifiedCutExtraction : CertifiedCutExtraction` | Existing conditional `certifiedCutExtraction_of_sectors` is reused; unconditional provider remains open |

New module [Alpha/EnumerationFree.lean](../CurvedDudeney/Alpha/EnumerationFree.lean), source commit `21fd680d171844edcd823b27fab6c65ac32bcd5f`, remote blob `2e8d805ed1f886df5de1eaa5dfc4e1d8cdea35a6`. Readback confirmed exact authored content.

### Exterior intervals

- `finite_closed_cover_local_owner`: any finite closed cover in a pseudometric space is carried locally by the only owner present at a point.
- `exterior_sole_owner_near`: actual outer nonjunction, hence a unique owner, carries both the nearby outer region and its actual frontier.
- `supporting_line_not_interior`, `supporting_face_segment`, `frontier_active_halfspace`, `frontier_segment_of_faces`: reusable supporting-face results for finite intersections of planar halfspaces; nondegenerate faces supply actual nondegenerate boundary segments. Only the outer polygon is convex, not the pieces.
- `triangle_frontier_segment`, `square_frontier_segment`, `small_frontier_segment`: construct a boundary segment and shrink it into the sole owner's neighborhood.
- `straightSegmentArc`, `straightSegmentArc_carrier`, `straightSegmentArc_straight`, `exteriorStraight_of_physical_segment`: explicit injective compact segment parametrization and pullback by the actual placement isometry (including reflection).
- `exteriorStraight_of_nonjunction`, `unmarkedExteriorStraight`, `ownerExteriorStraight`, `exteriorIntervals`: assemble both fields of the existing provider. The unmarked field uses IncidenceGeometry.markExact; the owner field uses the distinct triangle-corner owners and proves an exterior segment in each owner. No sector-family existence assumption is added. This does not assert exterior intervals for a middle owner at a marked exterior triple.

### Local star

- `sameGermAt_trans`, `sameGermAt_symm`, `locallyStraightGerm_congr`: equality and one-sided straightness independent of the germ parametrization and witness radius.
- `germ_nonstart_in_ball`, `boundaryGerms_distinct`, `sameGerm_unique_flag`: each positive neighborhood contains a non-start point, the incoming/outgoing flags are different embedded germs, and any partner germ can match at most one of a given owner's flags.
- `local_germ_at_most_two_owners`, `outer_germ_unique_owner`: by isolation of true marks, no branch has three distinct owners, and an exterior branch has no two distinct owners. These are local carrier statements and do not assume differentiability, tangent existence, or convexity of a piece.

## Continuation: actual first-exit star and connected face link

The previously verified exterior interval provider is unchanged (source `21fd680d171844edcd823b27fab6c65ac32bcd5f`, successful CI 47750966954, audit 1771 declarations). New proofs are in the same alpha-only module `Alpha/EnumerationFree.lean`:

- `firstExit_prefix_dist_le`, `firstExit_prefix_sphere_unique`, `firstExit_prefix_eq`: a first-exit prefix reaches its small circle only at its endpoint, and coincident germs have identical whole prefix carriers. These are statements about truncations, not about all intersections of the original Jordan curve with the circle.
- `GermDisjointAt`, `germs_on_one_boundary`, `actualGerms_equal_or_disjoint`, `firstExit_prefix_meet`: the fixed neighbor of an actual germ and isolation of true marks rule out accumulation of independent crossings; the other owner's two boundary flags are locally equal or locally separated.
- `finite_actual_prefix_star`: one common radius for any finite collection of actual owner germs. Equality of germs is equivalent to equality of exit points; equal germs have equal prefix carriers, and unequal ones intersect exactly at the center. This works without enumerating contact patterns.
- `firstExit_prefix_arc`, `firstExit_pair_crosscut`, `firstExit_pair_boundary_germ`: a prefix is an upstream simple arc; the two prefixes for one owner concatenate to a simple crosscut with all non-endpoints in the open disk; their union agrees with the actual owner boundary on a (possibly smaller) neighborhood. Compact-tail exclusion is explicitly distinguished from an assertion that the entire original curve has finitely many intersections with the exit circle.
- `connected_boundary_side`, `local_two_sides`: a preconnected set avoiding a closed region's actual frontier is entirely in its interior or exterior. Given a local two-side chart of a regular closed region, the two preconnected sides have opposite labels. This proves the side-label test given the chart, not the existence of the chart for the chosen crosscut.
- `exitAngle_unique`, `exitAngle_motion_positive`, `exitAngle_motion_negative`: uniqueness in a full turn and preservation by determinant +1, or determinant -1 with the two exits swapped. This is the numerical part of the orientation law, not yet the global positive Jordan-boundary orientation.
- `LocalContactAt`, `finite_closed_cover_link_connected`, `actual_face_link_connected`: the extra vertex of the face graph denotes the closed exterior of the outer region. For any partition of the actual incident faces with faces on both sides, choose two actual arcs (including a straight outer-boundary arc for the exterior) and apply connectedness of sufficiently small circles to the two finite unions of closed regions. This produces a punctured contact across the partition. Finiteness is only of the face family, not of circle intersections. The graph of actual punctured contacts is connected in the cut characterization.
- `actual_arc_contact_sameGerm`, `actual_face_contact_matches_germ`: every contact edge between distinct actual pieces is represented by a pair of their actual one-sided boundary germs. This graph does not count parallel edges, so the theorem is not by itself the final cyclic multigraph theorem.

Source checkpoints: `9ae8718325ae4bbcb8dbfa83e54a43903ed73902`, `841991b0b6c93437d263bcbade6e55e6fa3f84ec`, `0705ecafc8babb1dce90855b97a91170cfcd37c7` (blob `89a47e95a6fad60968902197bd6bbee31dcf848a`). Remote content readback matched each checkpoint. Earlier CI 47753633726 and 47754103634 were superseded by newer source commits; exact-source CI [47754379487](https://github.com/tara-sooo/math/actions/runs/47754379487) passed fixed inputs and policy but failed compilation at four locations (job 146414390934): line 646, symmetry of a negated equality from `by_cases`; lines 714 and 720, implicit element binders in subset proofs passed directly to `Or.elim`; line 1177, deprecated `Set.mem_diff`. Repair commit `3282d4fd15dddb7291a34d745aec61ff16330467` (blob `b92bca58e20b60de4c86b9745784415bcfced779`) uses explicit equality reversal, pointwise lambdas, and `mem_sdiff`. All four repairs preserve the theorem statements and previous proofs; remote readback matches. Dedicated recheck [47756165879](https://github.com/tara-sooo/math/actions/runs/47756165879), job 146419910905, completed successfully on that exact commit. All steps passed, including `lake build +CurvedDudeney.Alpha.EnumerationFree` (8812 jobs) and the transitive audit (`ALPHA_V5_TRANSITIVE_AXIOM_AUDIT_OK: 1810 declarations`, up from 1771). The audit allows only `propext`, `Classical.choice`, `Quot.sound`; all new local-link lemmas above are kernel-verified and included in the audit. The two remaining unconditional providers and their mathematical obligations are unchanged.

### Additive API proposal and remaining proof chain

Use an alpha-local witness for an **actual sector side**: the crosscut made by the two truncated boundary germs, two labelled circular arcs and their Jordan crosscut cells, and existence of an ambient neighborhood of the vertex on which the actual owner's interior equals the selected crosscut cell's interior. The complementary cell must have the exterior label there. An additional compatibility statement identifies the selected circular arc as the positive CCW arc from outgoing to incoming. Its endpoints are the already certified actual first exits. No requirement that the circular arc itself be wholly in the original piece is imposed: later returns of the Jordan boundary can cross the circle, so that stronger condition would be false.

The next topology step is to straighten the prefix crosscut locally (the existing relative Schoenflies proof `straighten_arc` can be strengthened in the alpha namespace to record the endpoints) and restrict a chart to a small neighborhood where the actual boundary agrees with the prefix crosscut. Apply `local_two_sides` to the owner and each crosscut cell on this neighborhood. Since the cells have opposite sides, exactly one matches the actual owner. A different branch avoids the prefix crosscut and starts on the exterior-labelled side (interiors are disjoint from all other closed owners); connectedness of its punctured prefix then puts its exit on the complementary circular arc. This would establish consecutive circular arcs for the owner faces. For the outer face, construct both actual exterior flags, use the isolated-junction property to associate each to a unique owner, and keep parallel flags distinct even when the two adjacent faces are the same. With two distinct flags per face and two faces per branch, connectedness above implies a single cycle of the resulting multigraph. The still-required circular-order/angle lemma must sum the actual consecutive arcs to one turn, subtracting the exterior complementary arc at a polygon boundary, with exact triangle/square corner angles. The algebraic determinant transport above supplies only the metric part; the induced positive boundary orientation and its consistency along every shared seam still need a topological proof.

For integration, retain `LocalSector` and `SectorFamily` unchanged, define an additive stronger certificate `ActualSectorFamily` in alpha, and forget the new witnesses to the existing family. Prove the stronger provider unconditionally, then obtain `Alpha.localSectors` and apply `certifiedCutExtraction_of_sectors`. The witness is not an extra assumption on `Three` or on other providers. If other roles need the interior-side semantics (not only the dot/det equations), a shared additive field or stronger companion theorem would have to be agreed with beta/gamma/delta/etc.; no shared API changes have been made.

## Remaining mathematical obligations and API observation

1. Obtain the single cyclic local link (including the outer face), not just the degree/unique partner constraints, by the actual two-cut subdivision. Truncate germs at their first exits; show the local sectors correspond to consecutive arcs of the small circle and identify the side containing the Jordan interior. Prove the positively selected angular sum (full turn at interior sites; exact outer angle at exterior sites) and the opposite incoming/outgoing match. This would prove the existing LocalSectorConstruction.
2. Provide coherent positive boundary traversal globally, including reversal under reflected placement, beyond the already proved determinant transformation.
3. Apply the existing `certifiedCutExtraction_of_sectors` to the proved local construction, with no additional hypothesis. Other roles need not be completed to do these steps.
4. Shared API observation (proposal only, not a modification): LocalSector's trigonometric equations and SectorFamily's angle sum/flag pairing alone do not distinguish the actual interior angle from the complementary angle at a two-owner interior contact. Swapping both owners' flags complements both angles and preserves the sum. Consider an additive interior-side predicate certified by the truncated-germ crosscut and a positive boundary-traversal compatibility statement. Prove the stronger property internally even if the existing exported provider signature remains unchanged. This is needed for the mathematical meaning of the angles; it is not a justification for weakening the original theorem.

## Dependencies and verification

Imports only frozen `Alpha.Incidence`, `Alpha.GermMatch`, `Eta.RoundTwoImpl` and their transitive dependencies, with Lean 4.32.2, Mathlib `905b95818eb32af7874a58b427f50c1711a5e96c`, Schoenflies `05a43d29cde026618777db3d4e4316204ccca237`, and the existing manifest. No finite pattern enumeration or new proof assumptions. No prohibited proof commands introduced in the new module. The proof uses finite closed-cover topology, affine halfspace geometry, actual arcs and the previously established mark isolation.

Dedicated workflow [.github/workflows/dudeney-curved-v5-alpha.yml](https://github.com/tara-sooo/math/blob/research/dudeney-curved-formalization-v5-alpha/.github/workflows/dudeney-curved-v5-alpha.yml), with pinned-input/source policy, targeted compilation, and [Alpha/AuditEnumerationFree.lean](../CurvedDudeney/Alpha/AuditEnumerationFree.lean) checking every imported first-party declaration's transitive axioms (allowlist: propext, Classical.choice, Quot.sound).

- [47744591915](https://github.com/tara-sooo/math/actions/runs/47744591915) and [47745157134](https://github.com/tara-sooo/math/actions/runs/47745157134): fixed dependencies, pin checks, and source policy passed; compilation failed and transitive audit was skipped. Updated source run job [146385160753](https://github.com/tara-sooo/math/actions/runs/47745157134/job/146385160753) reports reserved `σ` and `I` binders (lines 55 and 417), unresolved actual triangle vertex coordinate goals (227 and 230), nondegeneracy witness inference (365), root-level `image_segment` incorrectly invoked as an AffineMap field (382), and a cascading undefined declaration (440).
- Repairs [07f3147c](https://github.com/tara-sooo/math/commit/07f3147ca55358dd891cbdc32c48154c73ea1fff) and [37f33a55](https://github.com/tara-sooo/math/commit/37f33a5561b911c7396d7d85e2166598d1321bda): rename binders, reduce triangle coordinates explicitly and prove the equalities by ring, use root `image_segment` as declared in the pinned Mathlib source, provide both source and target nondegeneracy proofs explicitly. No proposition or hypothesis changed. Readback of the repaired source confirmed exact content.
- Repair CI [47749617379](https://github.com/tara-sooo/math/actions/runs/47749617379) superseded and cancelled. [47749657527](https://github.com/tara-sooo/math/actions/runs/47749657527) passed pins and policy but failed compilation with only two remaining errors (job 146399439925): `√3 * 2 = 2 * √3` at line 234 and missing explicit scalar type argument to `image_segment` at line 386. Both repaired in [21fd680d](https://github.com/tara-sooo/math/commit/21fd680d171844edcd823b27fab6c65ac32bcd5f) using explicit coordinate reduction and `ring`, and `image_segment ℝ` (the pinned source declares `variable (𝕜)` in OrderedRing). Exact source readback confirmed. CI [47750966954](https://github.com/tara-sooo/math/actions/runs/47750966954) succeeded on exact source commit `21fd680d171844edcd823b27fab6c65ac32bcd5f`. Job [146403451228](https://github.com/tara-sooo/math/actions/runs/47750966954/job/146403451228) passed all steps: pins/policy, build (8812 jobs), and transitive audit. The audit log reports `ALPHA_V5_TRANSITIVE_AXIOM_AUDIT_OK: 1771 declarations` and all nine named theorems, including `Alpha.exteriorIntervals`, depend only on `propext`, `Classical.choice`, `Quot.sound`.
- The inherited common workflow [47745157258](https://github.com/tara-sooo/math/actions/runs/47745157258) passed v5 pins, audited Statement, RoundFive compilation and enumeration-free dependency closure, then was cancelled during the legacy role compilation step.
- Local execution unavailable (no Lean/lake/elan and direct repository DNS failed); GitHub Actions is the available verifier. The new declarations in the compiled EnumerationFree module are now kernel-verified; the remaining local-sector and orientation obligations above are not proved. No unconditional lower-bound closure is claimed.

Reproduction from formalization/: `lake build +CurvedDudeney.Alpha.EnumerationFree`; `lake env lean CurvedDudeney/Alpha/AuditEnumerationFree.lean`. The new module is intentionally not added to the shared aggregate until role integration.

---

# Alpha round-two handoff

Base: `952f0374fccf760e4f55b4827eb86d8782cd85cc`; branch `research/dudeney-curved-formalization-r2-alpha`. Statement, common definitions and dependency pins are unchanged. Area rigidity belongs to eta.

## Verified results (continuation)

- [CI 47350025373](https://github.com/tara-sooo/math/actions/runs/47350025373), commit `36acba49d585ebc47eeec9e4bf64033b74de4a45`: complete policy and transitive audit (2,981 first-party declarations), including arbitrary-crosscut results.
- [CI 47357010129](https://github.com/tara-sooo/math/actions/runs/47357010129): Disk, Local, RoundTwoImpl, Extraction compiled; `diskEquivalence`, `ball_subset_range_of_boundary_fixed`, `firstSplit_of_partition`, `twoCuts_of_partition` have exactly propext, Classical.choice, Quot.sound.
- [CI 47363661997](https://github.com/tara-sooo/math/actions/runs/47363661997): Contacts and Marks compiled after explicit finite endpoint set fix. Named standard-axiom checks subsequently passed in 47366862348.
- [CI 47366862348](https://github.com/tara-sooo/math/actions/runs/47366862348): Angles compiled; `exitAngle_exists`, `localSector_of_exits`, `motionDet_sign`, `motion_exitDet`, `motion_reversed_exitDet`, `firstExit_sameGerm` all have exactly the standard three axioms.
- [CI 47366993456](https://github.com/tara-sooo/math/actions/runs/47366993456): Germs and GermMatch compiled. Named checks for `boundaryGerms_exists`, `boundaryGerms_firstExits`, `sameGerm_of_local_subset`, `sameGerm_of_local_boundary`, `interior_boundary_other_owner`, `actualMarks_isolated`, `actualGerm_neighbor`, `actualGerm_partner`, `allOwners_localSectors`, `outer_owner_count`, `interiorTriple_iff_secondEndpoint` have exactly the standard three axioms. The run failed in Budget, not in these modules.
- [CI 47369053960](https://github.com/tara-sooo/math/actions/runs/47369053960), checkpoint `4cbe7546f8fcdeab26a2ee04cce6e8eeb5a742a5`: Budget compiled, with `actualIncidence_budget`, `outer_owner_count` and `interiorTriple_iff_secondEndpoint` depending only on the standard three axioms. All ten added modules other than Incidence compiled. Incidence failed implicit dissection/placement inference at fixed polygon types. Fixed the reported calls by explicit `(D := D) (c := .source/.target)` arguments and made finite corner selection classical in `d6213152721202459eb88883a0568c6ef395feb8`. [CI 47370919542](https://github.com/tara-sooo/math/actions/runs/47370919542) is in progress. Full Incidence compilation and transitive audit have not yet passed.

## Module contents

- `Alpha/RoundTwoImpl.lean`: arbitrary crosscut straightening, upstream polygonal theorem and inverse transport; actual Split construction.
- `Alpha/Disk.lean`: both directions of JordanDiskEquivalence, relative Schönflies and circle covering-space argument.
- `Alpha/Extraction.lean`: first and second crosscuts from actual three-piece partition.
- `Alpha/Local.lean`: actual boundary transport, local uniqueness, first-exit existence, uniqueness and equivariance.
- `Alpha/Contacts.lean` and `Alpha/Marks.lean`: exact intersections, finite physical junction/triple sets, actual intrinsic marks and both placements' TwoCuts.
- `Alpha/Germs.lean`: compact actual germ pair exhausting the local boundary; distinct first exits.
- `Alpha/Angles.lean`: strictly positive angle less than a turn via complex argument, actual cosine/sine, orthogonal determinant and reversal law, equality of first exits for equal germs.
- `Alpha/GermMatch.lean`: local inclusion implies equal embedded germ, actual outer/other-owner classification, finite mark isolation, local matching to either germ of an actual other owner, uniform radius for all owners' individual sectors.
- `Alpha/Budget.lean`: exact endpoint-occurrence budget, exterior and interior junctions. Independently imports Marks.
- `Alpha/Incidence.lean`: triangle corner owners and source triple bound, actualIncidence, legacy actualIncidence_cutExtraction, actualIncidenceGeometry_of_sectors (explicit remaining sector input).

The dedicated CI builds Incidence and GermMatch, and Audit.lean imports both. All named checks and the module-index based transitive audit remain mandatory. No proof-hole commands, independent axiom declarations or native decision proofs introduced. Failed elaboration can emit sorryAx in a rejected declaration; that is not a verified theorem.

## Remaining local planar-star theorem

The exact missing proposition is the sectors field of IncidenceGeometry:

```lean
theorem localSectorFamily (D : Three) (c : Placement) (x : Plane)
    (h : (actualOwners D c x).Nonempty) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r < ρ →
      Nonempty (SectorFamily D c x r)
```

This is a target signature, not a declaration in Lean. The verified component lemmas do not yet choose coherent positive traversal. In particular allOwners_localSectors supplies a function of LocalSector records, not a SectorFamily. Need to prove that the germ links form one cycle (outer face included) by the two-cut subdivision argument, and match the local interior sides to the consecutive first-exit arcs. One method: truncate both germs at their first exits and concatenate as a disk crosscut; exclude later portions in a smaller neighborhood; use a local Jordan chart to label the sides; apply arbitrary_crosscut_regions to identify the selected circle arc. Other germ exits cannot lie inside that selected arc. Sum the positively selected angular intervals, with the exterior sector omitted at polygon boundary, and choose matching opposite traversals. See paper proof-compression/round-02-two-crosscuts.md §1.3, §2.3, §7.1.

After localSectorFamily, instantiate actualIncidenceGeometry_of_sectors using actualTwoCuts for both placements to construct the unconditional `Alpha.certifiedCutExtraction : CertifiedCutExtraction`. No unconditional certifiedCutExtraction has been supplied. The global positive boundary traversal argument in §2.3 also remains distinct from the already verified determinant law.
