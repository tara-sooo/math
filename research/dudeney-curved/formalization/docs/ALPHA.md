# Alpha v5 handoff — 2026-12-07

Base: `1c62850814f7c3e4ee95d5e7e7353588159b62f1`; branch `research/dudeney-curved-formalization-v5-alpha`. Paper: `6fb9fd39fa5b4b1c6ee1a0bc3e0b80bfd7c8121f`, COMPRESSED-PROOF.md, AUDIT.md, LEAN-PLAN.md; v5 docs/ROLES.md. Base dedicated CI [47735329058](https://github.com/tara-sooo/math/actions/runs/47735329058) completed successfully. No change to Statement, shared API, dependency pins, other role code, or previous research branches.

## Implementation status

| Provider | Status |
|---|---|
| `Alpha.exteriorIntervals : ExteriorIntervalSupply` | Complete proof script written; compilation and kernel audit pending |
| `Alpha.localSectors : LocalSectorConstruction` | Partial mathematical lemmas; coherent positively oriented sector family remains open |
| `Alpha.certifiedCutExtraction : CertifiedCutExtraction` | Existing conditional `certifiedCutExtraction_of_sectors` is reused; unconditional provider remains open |

New module [Alpha/EnumerationFree.lean](../CurvedDudeney/Alpha/EnumerationFree.lean), source commit `57d2b38322c9cc832c5a8f85a748c5f073db1f28`, remote blob `904ca866511e229d7214164b1cc91a48740009ee`. Readback confirmed exact authored content.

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

## Remaining mathematical obligations and API observation

1. Obtain the single cyclic local link (including the outer face), not just the degree/unique partner constraints, by the actual two-cut subdivision. Truncate germs at their first exits; show the local sectors correspond to consecutive arcs of the small circle and identify the side containing the Jordan interior. Prove the positively selected angular sum (full turn at interior sites; exact outer angle at exterior sites) and the opposite incoming/outgoing match. This would prove the existing LocalSectorConstruction.
2. Provide coherent positive boundary traversal globally, including reversal under reflected placement, beyond the already proved determinant transformation.
3. Apply the existing `certifiedCutExtraction_of_sectors` to the proved local construction, with no additional hypothesis. Other roles need not be completed to do these steps.
4. Shared API observation (proposal only, not a modification): LocalSector's trigonometric equations and SectorFamily's angle sum/flag pairing alone do not distinguish the actual interior angle from the complementary angle at a two-owner interior contact. Swapping both owners' flags complements both angles and preserves the sum. Consider an additive interior-side predicate certified by the truncated-germ crosscut and a positive boundary-traversal compatibility statement. Prove the stronger property internally even if the existing exported provider signature remains unchanged. This is needed for the mathematical meaning of the angles; it is not a justification for weakening the original theorem.

## Dependencies and verification

Imports only frozen `Alpha.Incidence`, `Alpha.GermMatch`, `Eta.RoundTwoImpl` and their transitive dependencies, with Lean 4.32.2, Mathlib `905b95818eb32af7874a58b427f50c1711a5e96c`, Schoenflies `05a43d29cde026618777db3d4e4316204ccca237`, and the existing manifest. No finite pattern enumeration or new proof assumptions. No prohibited proof commands introduced in the new module. The proof uses finite closed-cover topology, affine halfspace geometry, actual arcs and the previously established mark isolation.

Dedicated workflow [.github/workflows/dudeney-curved-v5-alpha.yml](https://github.com/tara-sooo/math/blob/research/dudeney-curved-formalization-v5-alpha/.github/workflows/dudeney-curved-v5-alpha.yml), with pinned-input/source policy, targeted compilation, and [Alpha/AuditEnumerationFree.lean](../CurvedDudeney/Alpha/AuditEnumerationFree.lean) checking every imported first-party declaration's transitive axioms (allowlist: propext, Classical.choice, Quot.sound).

- [47744591915](https://github.com/tara-sooo/math/actions/runs/47744591915): earlier code checkpoint; checkout and Lean installation succeeded; dependency/cache fetch in progress at observation.
- [47745157134](https://github.com/tara-sooo/math/actions/runs/47745157134): current source commit 57d2b383; queued at observation. No compilation success or audit marker yet obtained. The inherited common workflow is [47745157258](https://github.com/tara-sooo/math/actions/runs/47745157258).
- Local execution unavailable (no Lean/lake/elan and direct repository DNS failed); GitHub Actions is the available verifier. The new declarations are unverified source implementations, not yet accepted kernel theorems. No unconditional lower-bound closure is claimed.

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
