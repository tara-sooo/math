# Alpha implementation handoff

Base: `eeaed35f54fcd36611679311caf10c5d21db2c18`. No common declarations or pins have been edited.

## Implemented proof scripts (kernel acceptance must be checked against Actions)

- `Alpha/Small.lean`: actual triangle vertices, pairwise squared distance 4, squared square-diameter bound, corner-owner injection and `smallExclusion : SmallExclusion`. No area or curve regularity premise.
- `Alpha/Topology.lean`: radial model-boundary / Euclidean sphere homeomorphism; audited sphere-embedding / upstream loop equivalence; Jordan separation and relative Schönflies extension; interior, frontier, closure and compactness properties; regular-closed interior disjointness.
- `Alpha/Transport.lean`: actual common Arc to upstream IsArcBetween, endpoint inequality, homeomorphism transport of boundedness/inside/pieces, prescribed arc straightening using two concatenated loops. This file is a candidate, not yet imported by Alpha.lean or accepted by CI.
- `Alpha.lean`: conditional assembly `deliverables_of_remaining` with three explicit outstanding Alpha obligations; no unconditional Deliverables claim.

## Remaining work

1. JordanDiskEquivalence, in particular the disk embedding to Jordan piece direction.
2. Complete and check the transport module, then use the upstream polygonal crosscut theorem on the straightened arc and pull back components and their labelled frontiers. Construct the actual Split record.
3. Extract two cuts by inserting boundary arcs and bounding the count using connected piece interiors. Derive finite contacts, labels, marks, incidence budgets.
4. Local orientation and first-exit angles for arbitrary arcs, using first crossings of circles (not differentiability).
5. SmallScaleRigidity: weighted area with weight 1 on interiors, 1/2 on frontier; finite triple contacts and null outer polygon boundaries give equal integrated weights. Jordan curves need not be area-null.

## Proposed shared-interface strengthening (not applied)

Incidence should carry a finite actual geometric junction set in each placement, an owner relation computed from actual placed frontiers, and equalities tying the existing marks and port/triple counts to those points and their inverse images. This prevents arbitrary Finset/cardinality witnesses from satisfying the current fields without expressing finite-contact geometry. Keep TwoCuts and the existing statement unchanged; add a certified relation or additional fields only by integration agreement.

## Verification

Dedicated workflow: Curved Dudeney formalization. First revisions failed compilation (tactic lint, dependent rewriting, scoped unit-interval notation); fixes are committed. See the commit-specific CI results; a failed or pending run is not kernel acceptance. The unimported transport candidate is not covered by the import-closure axiom audit. Source contains no proof-hole command or custom axiom declarations.
