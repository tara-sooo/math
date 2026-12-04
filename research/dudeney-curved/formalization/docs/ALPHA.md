# Alpha round-two handoff

Base: `952f0374fccf760e4f55b4827eb86d8782cd85cc`; branch `research/dudeney-curved-formalization-r2-alpha`. Statement, common definitions and dependency pins are unchanged. Area rigidity belongs to eta in this round.

## Verification levels

- Commit `36acba49d585ebc47eeec9e4bf64033b74de4a45`: [CI 47350025373](https://github.com/tara-sooo/math/actions/runs/47350025373) succeeded, including full build, policy checks and transitive axiom audit (2,981 first-party declarations). The new arbitrary crosscut declarations have only propext, Classical.choice and Quot.sound dependencies.
- Commit `cf3659a75be61982eb7ab76ddbdc37008a24fb27`: [CI 47352910699](https://github.com/tara-sooo/math/actions/runs/47352910699), job 145109765127, successfully built Alpha.Disk and Alpha.RoundTwoImpl, then failed in Extraction. Thus diskEquivalence is kernel-compiled; full audit of this revision did not run. CI 47353246491 independently built Disk and RoundTwoImpl, then failed in Extraction/Local. Corrections to the reported elaboration errors were committed in later revisions; these corrections have not yet been accepted by CI.
- The latest implementation revision before this documentation update is `7b21ffd602c7da9a1879fa3b76a3d34a51042f55`. Its full build/audit result is not yet established. All new modules are required by the dedicated workflow through Alpha.Incidence, and Audit.lean imports that module. Named audit targets and policy checks were extended; a queued or failed run is not a successful audit.

## Implemented and verified

- `Alpha/RoundTwoImpl.lean`: homeomorphism transport; arbitrary_crosscut_regions (straighten the actual arc, use the upstream polygonal crosscut theorem, pull back components and closures); split_of_crosscut constructs the actual Split; piece_frontier_inside. Fully built and audited at the first revision above.
- `Alpha/Disk.lean`: diskEquivalence : JordanDiskEquivalence, both directions. Uses the relative Schönflies extension, then a fixed-boundary disk-map argument via lifted homotopies of the circle exponential covering. Injectivity and connectedness identify the image exactly. Successfully compiled in the later runs above; a full axiom audit of the new declaration remains to be observed.

## Implemented scripts awaiting successful CI

- `Alpha/Extraction.lean`: choose an actual boundary arc, extract a first crosscut via compact last/first hits; allocate connected original interiors to split regions; reconstruct their covers; split the two-piece child; twoCuts_of_partition.
- `Alpha/Local.lean`: actual owner/physical-point transport and local uniqueness with exact marks; existence and uniqueness of first exit parameters; invariance of first exits under motions.
- `Alpha/Contacts.lean`: actual common frontier, ordinary boundary agreement, cut intersections, exterior junctions contained in the endpoint set, interior triples contained in the second endpoint set.
- `Alpha/Marks.lean`: actualTwoCuts in both placements (outer convex Jordan fact from existing Eta.convexJordan), finite physical junction/triple sets, finite intrinsic mark inverse images and exact membership.
- `Alpha/Germs.lean`: two actual compact boundary germs exhausting a local boundary, distinct first exits for sufficiently small radii. Does not establish positive traversal.
- `Alpha/Budget.lean`: actual exterior owner count, exact interior triples, actual port count by endpoint occurrences including coincident endpoints, total budget of four.
- `Alpha/Incidence.lean`: triangle corner ownership and source triple bound, actualIncidence, actualIncidence_cutExtraction (legacy contract), actualIncidenceGeometry_of_sectors (explicit remaining sector theorem input).

These are proof scripts, not claims of successful kernel verification. In particular the conditional certificate is not the requested unconditional CertifiedCutExtraction.

## Remaining proof obligations

1. Compile and audit all the modules above after the latest repairs, fixing any further elaboration errors. The two-cut/finite-contact arguments are not yet certified.
2. Establish the local planar star theorem from actual boundary germs: uniform radius for all owners, consistent cyclic ordering/positive orientation, actual matched opposite germs and equality of their first-exit points, first-exit angle cosine/sine and total angle equal to the outer sector angle. Prove the reflection sign rule. First-exit existence by itself does not prove these assertions.
3. Discharge the sector argument of actualIncidenceGeometry_of_sectors, then construct and audit the unconditional `Alpha.certifiedCutExtraction : CertifiedCutExtraction`. It is not supplied by this revision.

No proof-hole commands, independent axiom declarations or native decision proofs were introduced. No common contract weakening was made. The round-one handoff is preserved in the base commit.
