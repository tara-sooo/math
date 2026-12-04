# β — R2 §§2–4: progress and remaining obligations

Base: `eeaed35f54fcd36611679311caf10c5d21db2c18`.
Owned Lean file: `CurvedDudeney/Beta.lean`.
The common definitions and pinned dependencies are unchanged. This is a
partial formalization, not a proof of `Beta.Deliverables`.

## Implemented reductions

* `SkeletonCertificate` specifies maximal straight carriers, selection
  exactly by marked overlap reachability, the seed set, exact residual
  contact reachability, ordinary closure, absence of straight germs, and
  coverage of the outer boundary. It is not yet constructed.
* `finite_reachable_by_size`, `finite_exceptional_values`,
  `finite_gap_family`: combinatorial finiteness reductions with explicit
  finiteness, size preservation and (for gaps) eventual exception hypotheses.
* `finite_initialStates`, `localCover_eq`, `orbitSaturation_of_local`,
  `infiniteRay_of_local`, `certifiedInfiniteRay_of_local`: construct
  finite initial states and the exact residual orbit cover from a
  certified skeleton and local contact uniqueness. The stopped walk is
  injective when its range is infinite. `ray_noStraight` transfers the
  certificate's nonlinear germ property to each visit.
* `ordinaryTransport` is the composition of the actual placements, not
  an abstract fitted map. `ordinaryTransport_point` and
  `ordinaryTransport_unique` identify its action and uniqueness.
* `phaseVisits`, `phaseTail`, `phaseCore` distinguish all six
  owner/next-colour charts. Tail closures are decreasing, supported on
  the actual piece frontier, and their intersection is closed and
  compact given compact frontier. Some chart has arbitrarily late
  visits; `some_phaseCore_nonempty` follows given compact frontiers.
  `phaseCore_forward`, `phaseCore_backward` give transport of limit
  points at a local branch with fixed destination owner.
* `attachment_physical`, `attachment_ordinary` certify actual edge
  transports of the common MaterialGraph.
* `EndpointCircuits` keeps flag-level gap/match involutions and
  actual endpoint transport, rather than only an abstract graph.
  `signed_rotation_step`, `signed_rotation_reverse`,
  `signed_endpoint_cancel`, `circuit_angle_cancel`,
  `circuit_angle_nonzero_impossible` prove the additive signed angle
  identities. The interpretation as actual rigid holonomy is still open.
* `rank_count` derives internal gap count 2, even marked count and
  e=v+1 from the degree/port identities, positive gap count, injection,
  marked bound and exclusion of 4. These geometric premises are open.
* `MaterialCertificate` records the exact projected phase support,
  two colour partitions, disjoint interiors, interval witnesses, actual
  endpoint maps, unmarked interiors, nonlinearity, dense visits,
  eventual support and actual ray steps on attachment interiors.
  `CertifiedCore` keeps these fields, the endpoint circuits, gap-count
  certificate and agreement of its gap count with the circuits. Its
  projection to the existing `RecurrentCore` preserves the same graph
  and ray. No existence theorem for this strengthened core is claimed.

## Explicit dependencies and unproved tasks

1. Alpha inputs: unmarked contacts have a unique other owner and intrinsic
   point in the used colour (`LocalContactUnique`); compact piece
   frontiers; local ordinary branch existence (including coincident
   one-sided germs and continuity at regular endpoints); orientation
   sign of paired boundary orders and incidence/sector bounds.
2. Construct the maximal-straight carrier family modulo parametrization:
   existence/maximal extension, finite marked and neighbouring intervals,
   finite positive-length fibres and equal lengths across ordinary whole
   overlaps. Apply the combinatorial reduction, show ordinary closure and
   outer boundary coverage, construct exactly the residual saturation and
   prove no straight germ remains. This constructs
   `CertifiedBuildSkeleton`.
3. Prove finite exceptional gaps, diameter preservation and positive
   diameter finiteness. Eliminate repeated-gap orbits via actual
   stabilizer/holonomy and recurrence. Prove eventual support membership,
   finiteness of non-linear material arcs and their minimality; construct
   the two actual colour partitions and all fields of MaterialCertificate,
   including connectedness and dense visits. Minimum degree >= 2 still
   needs an explicit graph lemma from nondegenerate arcs and two colours.
4. Construct the endpoint flags from the ordered interval partitions.
   Identify their circuit holonomy with actual isometries and prove the
   signed rotation contribution formula for those maps. Exclude all-switch
   circuits; derive one-gap nonidentity, port pairing/charge injection,
   active triple parity and the marked bound; exclude I=4 by the actual
   triple circuit argument. Supply the GapCount fields on those very
   circuits. The numerical rank calculation does not prove these premises.
5. Prove `CertifiedRankReduction` with this actual core; Gamma still needs
   orientation/holonomy and the constructed core, not just a graph of rank 2.

## Proposed integration change (not applied)

The current common Skeleton allows an arbitrary residual set and arbitrary
selected list; InfiniteRay and RankReduction quantify over all such
Skeletons. The geometric argument is about a skeleton constructed from the
given incidence. Carry SkeletonCertificate in the common skeleton, or
change the two consumers to require it explicitly. The finite branch also
needs the certificate. Use CertifiedBuildSkeleton, CertifiedInfiniteRay,
CertifiedRankReduction and the Gamma consumer of CertifiedCore.
`exclude_three_certified` demonstrates the resulting composition. It is
conditional and does not replace the original audited target.

For Gamma, promote the proof fields of MaterialCertificate and
EndpointCircuits to the shared interface after agreement. Include the
actual boundary-order/determinant signs and minimality/degree proof once
constructed. Do not discard owner, colour, physical transport, phase or
the ray-to-attachment correspondence when passing to a rank-two graph.

## Verification

The dedicated workflow is used without modification. The earlier
checkpoint `5935788f4b3bff009a42b6741bfbf88cb59ab5d5` passed complete
build (8802 jobs) and the transitive axiom audit (987 first-party
declarations): https://github.com/tara-sooo/math/actions/runs/47282604126 .
Later commits extend the actual residual decomposition and phase-tail
support; the updated code checkpoint is
`affab289c2b6739fd02481bbfb0dd7713023700d`.
Its full verification status is recorded by
https://github.com/tara-sooo/math/actions/runs/47284093564 .
No local Lean installation was available. The dedicated CI is the actual
Lean/kernel verification, not a substitute mathematical assumption.
