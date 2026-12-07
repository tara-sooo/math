
# v5 β — enumeration-free whole residual saturation (2026-12-07 JST)

Base commit: 1c62850814f7c3e4ee95d5e7e7353588159b62f1.
Working branch: research/dudeney-curved-formalization-v5-beta.
Paper: enumeration-free-independent at 6fb9fd39fa5b4b1c6ee1a0bc3e0b80bfd7c8121f, COMPRESSED-PROOF.md §§2–3, AUDIT.md, LEAN-PLAN.md, and v5 docs/ROLES.md.

## Implementation checkpoint

Source: CurvedDudeney/Beta/EnumerationFree.lean; implementation commit
ca5854e619d44a3e3794c44fb2ce73f8e1af41be. Imported from Beta.lean so
the existing dedicated build and all-first-party transitive axiom audit
include the new declarations. Shared types, pinned dependencies and
older role files/branches are unchanged. The new proofs do not invoke
the old ray/phase-core/rank-two/checker route.

* Whole residual saturation: residual_ordinary_forward/iff,
  residualClosure_subset_frontier/compact, ordinary_chart_at,
  residualClosure_forward/ordinary_iff, residualSupport_forward/ordinary_iff,
  twoSidedSupport_forward/ordinary_iff. Actual local isometry and used-color
  markedness are obtained from J; no opposite-color exclusion.
* Periodicity and straightness: residual_misses_ordinary_pocket,
  residual_misses_alternating_cycle, residualClosure_misses_straight_neighborhood.
  The last lemma requires the actual open neighborhood of straight germs;
  it does not wrongly exclude every endpoint of a straight segment.
  The periodic exclusion requires ordinary partners in both placements,
  with all points unmarked. It does not assert existence of an actual
  periodic gap word.
* Packing bridge: finite_gap_family_of_no_repeat reuses
  finite_gap_family and finite_or_hits_exception: finite size fibres,
  preservation and exclusion of repeated nonexceptional states imply
  finiteness. finiteResidual_of_finite_closures uses the owner/point
  injection into the finite disjoint union of owner closures.
* Actual cut/port inventory: residualCuts, residualCutPorts,
  residualMarkedPorts, residualAddedPorts, their exactness lemmas,
  residualCutPorts_card, residualAddedTarget and its actual specification,
  ordinary_port_target_injective, residualAddedTarget_injective,
  marked_other_of_not_used, residualAdded_le_marked.
  portInventory_of_counts constructs the shared PortInventory when the
  remaining three counting statements hold for these exact sets:
  total-port pairing identity, added parity, positive added count if R is
  infinite. two_active_sites_of_odd_contributions gives the final
  abstract parity step with positive odd weights 1 or 3, at most three
  sites, and positive even total. The actual incidence-to-weight proof
  is still required; this does not supply TwoBadTriples.
* Reuse: RoundTwoImpl provides marked_finite, exact residual and skeleton
  construction from finite keys; RoundTwoLocal provides ordinary local
  transport and skeleton_of_finite_keys_outer; RoundTwoStraight provides
  maximal straight extension and same-carrier overlap; RoundTwoFinite
  provides packing and actual interval gaps. Gamma.arc_self_isometry_square
  is available for holonomy on closed arcs, but its current module imports
  RoundTwo (which imports Beta), so importing it into Beta would create a
  cycle. Proposed shared API improvement: move just this general arc
  stabilizer lemma and necessary generic proof dependencies into an earlier
  geometry module, or pass the theorem explicitly. No shared API changed.

## Provider status (all five still open)

| Provider | Remaining proof obligation |
|---|---|
| Beta.certifiedSkeleton | Global Jordan charts for maximal carrier packing, finite marked carriers/neighbors, length preservation for nonmarked overlaps, actual exterior interval reachability (using Alpha exterior supply). Existing finite-key skeleton constructor reusable. |
| Beta.finiteClosureGaps | Open straight interiors excluded via actual relative charts, proper K for each owner, actual nonexceptional whole gap matching, finite positive diameter fibres, repeated-gap word extension at endpoints to periodic ordinary pocket. Empty/singleton cases included. |
| Beta.closureDecomposition | Finite gap components imply finite actual compact support arcs and isolated points; disjointness and cut-at-marks, no straight interiors. |
| Beta.certifiedWholeArcPartition | Retain selected maximal straight carriers as single IDs, cut only complementary intervals at finite R, actual unique whole matches both placements, coherent cyclic ordering and exterior supply. Existing Delta.finite_intrinsic_boundary_all and Delta.ordinary_match_off_saturation supply subdivision and pointwise matching, not the required whole W matching. |
| Beta.certifiedTwoBadFromInfinite | Construct both independent support partitions, count the fixed-point-free port pairing, parity from whole arc counts, exclude zero added ports via periodic pocket, identify actual active-site weights and bad triples. |

No provider is claimed completed. All additional premises are explicit;
none are asserted as new axioms. The original statement is not restricted
to rectifiable, differentiable or circular curves.

## Validation

Remote source readback confirms 33 theorem/definition declarations with
proof bodies or explicit constructions, and no banned placeholder
tokens in the new source. This is source inspection, not Lean acceptance.
The environment has no local Lean toolchain; dedicated GitHub Actions
is the functional validation route. At this checkpoint the earlier
dedicated run 47744428674 (88fc2b6912cac9d881183f546a723fc1062ac20b)
passed checkout, toolchain/cache, pin check and statement check and was
compiling enumeration-free contracts. Runs 47744713792 and 47744928296
were queued. These are not final-head audit successes.
- Curved Dudeney formalization: run 47745345056, queued; https://github.com/tara-sooo/math/actions/runs/47745345056
- Lean build: run 47745345069, queued; https://github.com/tara-sooo/math/actions/runs/47745345069

The exact-head compile and transitive axiom audit must finish successfully
before calling these new declarations verified. Follow the dedicated
run logs, repair diagnostics on this branch only, and record final run ID
and conclusion. The old R2 record below is retained as history; v5 no
longer needs repair of the old rank-two gapChargeActual contract.

### First CI diagnostics and repair

Dedicated run [47744428674](https://github.com/tara-sooo/math/actions/runs/47744428674),
job [146382864829](https://github.com/tara-sooo/math/actions/runs/47744428674/job/146382864829),
failed on the first version of EnumerationFree.lean at the compile step:
line 94, rewrite direction (r.point = z); line 180, Prod.snd elaboration
selected the wrong pair type. The first was corrected in 918aabc4b9300576060ac41dd396e22e506470c7,
the second in 2182d50fc2fa2cfca4c049de3b42d07ffbe45555 by specifying the
actual target pair type for both projections. The pinned Mathlib
not_finite API was also corrected in 3d940fd3e6dff4648c9f0ae0e466332f4a94b032.
No theorem statement or premise was weakened. Source head:
2182d50fc2fa2cfca4c049de3b42d07ffbe45555. The new source has not yet
passed the complete compile or transitive audit.
- Curved Dudeney formalization: run 47745527320, queued; https://github.com/tara-sooo/math/actions/runs/47745527320
- Lean build: run 47745527336, queued; https://github.com/tara-sooo/math/actions/runs/47745527336

### Second CI diagnostics and repair (2026-12-07 JST)

Run [47745527320/job 146396680091](https://github.com/tara-sooo/math/actions/runs/47745527320/job/146396680091)
failed at EnumerationFree.lean lines 186 and 241. The previous closure
rewrite no longer fails. The typed congrArg still elaborated against
the source pair, so use constructor injectivity (Prod.mk.inj) to obtain
both equalities from the actual target pair. The card_product rewrite
expects the sprod notation, so explicitly rewrite with
Finset.product_eq_sprod from the pinned Mathlib before card_product.
Both changes are in source commit
[ca5854e619d44a3e3794c44fb2ce73f8e1af41be](https://github.com/tara-sooo/math/commit/ca5854e619d44a3e3794c44fb2ce73f8e1af41be),
blob 31bd1e8839bc841fda96a14cdaf6cfe51a59368c, read back from that commit.
The statements, premises, dependencies and proof route are unchanged.
The repository-wide Lean build [47745589046](https://github.com/tara-sooo/math/actions/runs/47745589046)
failed independently in RandomPascal/ConeChecker.lean:122; no change
to that unrelated project was made. The intervening branch commit
introduced a separate beta CI, which is used as provided.
The new dedicated [Curved Dudeney v5 beta run 47750337115](https://github.com/tara-sooo/math/actions/runs/47750337115)
builds Beta and EnumerationFree and audits all imported first-party
declarations transitively. The run completed successfully on 2026-12-07 at 13:43 JST. All 8801
build jobs succeeded, including Beta.EnumerationFree and Beta. The
transitive audit logged FIRST_PARTY_AXIOM_AUDIT_OK: 1458 declarations
at 04:43:11 UTC. Fixed pins and policy checks also passed. Only
propext, Classical.choice and Quot.sound were permitted by the audit.
The five provider obligations are unchanged.

## Second implementation pass — topology and global packing

Source checkpoint [6cd303d164d80e54d566c43c899fbc0b45acf782](https://github.com/tara-sooo/math/commit/6cd303d164d80e54d566c43c899fbc0b45acf782).
The previous verified checkpoint ca5854e619d44a3e3794c44fb2ce73f8e1af41be
remains the baseline. Run 47754209334 reported eight elaboration errors.
The next run 47755093036 reported only two monotonicity type errors in
the independent compact-arc self-isometry proof, fixed by explicit
inequalities in 6cd303d. [Dedicated run 47755885445](https://github.com/tara-sooo/math/actions/runs/47755885445)
completed successfully on 2026-12-07 14:31 JST (job 146419017178).
The fixed-input and policy checks passed; all 8806 build jobs completed,
including Beta.EnumerationFree and Beta. The transitive audit logged
FIRST_PARTY_AXIOM_AUDIT_OK: 1584 declarations at 05:31:03 UTC.
EnumerationFree.lean contains 65 theorem/definition declarations, 32 new
in this pass, with no prohibited placeholder tokens. Verified source blob
is a42ced439efdaf43433eec5c1f4cdffafe990ca6. This is verification of the
new lemmas, not completion of the five providers.

* `arc_eq_of_contained_endpoints`, `closure_arcOpen`,
  `preconnected_avoids_two_cuts`, `arcOpen_relative_jordan`:
  use the pinned two-arcs theorem to show a compact subarc is precisely
  one of the two arcs cut at its endpoints; its open part is relatively open.
* `straightGerm_of_straight_carrier`,
  `residualClosure_noStraightInterior`,
  `residualClosure_proper_of_exterior`: specialize relative openness to
  any straight arc, including unselected ones. Properness uses the
  independent OwnerExteriorStraight input, not a polygonal restriction
  on the pieces.
* `increasing_arc_isometry_fixed_independent`,
  `arc_self_isometry_square_independent`: compact metric packing
  rules out strict isometric self-inclusion of a compact prefix/suffix.
  The ordered square of an arbitrary self-isometry fixes the arc.
  No Gamma import. The stronger plane-wide fourth power (needed for
  the neighborhood across a gap endpoint) and finite itinerary extension
  still require proof.
* `arcOpen_eq_of_carrier_eq`, `arc_interval_open_of_containment`,
  `disjoint_arc_intervals`, `finite_large_arcs_in_chart`,
  `finite_arcs_at_point_in_chart`, `finite_arc_family_of_chart_finite`,
  `finite_large_arcs_in_jordan`, `finite_arcs_at_point_in_jordan`:
  general compact disjoint-arc packing. The globalization uses two
  compact charts and at most one interior-disjoint arc crossing each
  chart cut. Marked-point packing includes endpoints. No length
  functional or boundary measure is used.
* `arcOpen_is_component`, `gap_arc_in_chart`,
  `jordan_gap_actual_arc`: the actual components of a Jordan circle
  minus a closed set with two distinct points are open arcs, with their
  closed endpoints in the set. Singleton closure requires separate
  treatment.
* `isometryArc`, `isometryArc_carrier`, `isometryArc_open`,
  `ordinary_whole_arc`: the actual prescribed rigid transport and
  local constancy of the destination branch on a compact connected arc
  unmarked in the used color. One ordinary match extends over the
  entire arc. Existence of that match for every nonexceptional gap
  still needs the exterior/ordinary endpoint argument.
* `finite_diam_arcs_in_jordan`, `residualGap_actual_arc`,
  `residualGaps_disjoint`, `residualGap_diam_pos`, `residualGap_large_finite`,
  `residualGap_at_point_finite`, `residualGap_exceptional_finite`:
  actual owner-specific residual gap closures are compact arcs for nontrivial K;
  positive diameter strata are finite, and finitely many meet any finite mark
  set. The same proof does not assume rectifiability.
* `residualGap_whole_match`: given one ordinary match on a closed gap
  unmarked in the used placement, actual rigid transport maps both the
  open component and its compact closure to the corresponding actual gap,
  preserving diameter. Uses local invariance of the full residual closure,
  not a recurrence hypothesis or a fitted isometry.

### Dependency compression and reuse

The current paper at 6fb9fd39fa5b4b1c6ee1a0bc3e0b80bfd7c8121f,
COMPRESSED-PROOF.md §2.1 (the live independent-proof branch has the
same blob 0394b0a60bf098ab1709a3d208b00f347398b340 as this pinned revision), separates topological packing, metric
holonomy, residual saturation, and incidence parity. These can be
shared between the skeleton and gap parts, and also with the general
curved-to-polygonal dissection equivalence project. In particular:

1. A general Jordan-curve arc-packing theorem should not know Three,
   the two placements, residual marks, or straightness. The new global
   lemmas have just this separation (using Plane and Arc).
2. The same complement-component construction can be applied to
   closed K, or to the union of selected carriers and finite residual
   points. Only the subsequent whole-match argument distinguishes
   these applications. The singleton case and finite decomposition
   into closed arcs/isolated points remain explicit.
3. For straight skeleton selection, investigate the stronger statement
   that positive overlap with a maximal carrier unmarked in the used
   color forces its whole image to be maximal on the other owner
   (endpoint local extension would contradict maximality).
   If proved, every overlap with at least one globally unmarked
   carrier preserves diameter; then every selected diameter is a
   marked diameter, avoiding a separate finite-neighbor input to the
   reachability lemma. This is a proposed compression, not a proved
   replacement for the paper's neighbor argument.

   Detailed proposed proof: take a positive overlap point in the two
   placed carriers. If a maximal carrier a has no mark of the used color,
   this point is ordinary on both owners. The new ordinary_whole_arc
   transports all of a onto a straight subarc of the other owner's
   boundary. Extend the image to a maximal segment and use the two-common-
   points uniqueness theorem to identify that maximal segment with b.
   If the inclusion is strict, at least one endpoint of the image lies
   in a longer straight part of b. The reverse ordinary local chart at
   that endpoint gives an actual extension of a along the same line,
   contradicting maximality of a. This last extension is not yet a Lean
   lemma. Thus in the intended strengthened proof an edge with an
   unmarked end preserves diameter even when the other end is marked.
   Induct over the selected reachability chain: on entering a marked
   carrier its size is a marked size, and on entering an unmarked
   carrier the size is unchanged. Finite marked carriers plus the
   positive-size strata alone then suffice for the selected key family.
   The original finite-neighbor statement also follows, since marked
   neighbors belong to the finite marked set, while unmarked neighbors
   have the fixed positive size of the starting carrier.
4. The compact-arc square result is now independently implemented in
   Beta, with a proposed future extraction of generic compact-metric
   self-inclusion/arc holonomy, arc packing and relative gap components
   to a shared earlier geometry module. The compact-metric packing and
   ordered arc arguments are independent of Euclidean dimension; only
   the Jordan two-chart reduction presently uses the upstream planar
   Jordan theorem. An abstract compact metric space with an embedded
   circle should admit the same two-chart reduction by transporting the
   standard circle decomposition under its homeomorphism onto the
   image. In contrast, the plane-wide fourth-power assertion is genuinely
   an ambient plane-isometry fact and cannot be inferred from the
   square-on-arc statement in a general ambient metric space. A general
   finiteization interface should isolate that local finite-order
   holonomy input rather than silently assume it. No shared module, pin
   or old role theorem is edited in this pass.
5. The endpoint-port involution can be constructed from two-sided
   support transport and ordinary contact existence before constructing
   the two independent support partitions. Partition parity and
   positivity then remain the separate geometric assertions.

### Exact remaining provider obligations

* `certifiedSkeleton`: specialize global packing to actual maximal
  owner/carrier keys, prove marked-key and adjacent-key finiteness or the
  stronger size-preservation compression above, and establish exterior
  reachability. `skeleton_of_finite_keys_outer` already builds the exact
  certified residual once these inputs are proved.
* `finiteClosureGaps`: singleton closure, existence of an ordinary match
  on nonexceptional gaps (exterior exclusion), actual six-phase gap map,
  plane-wide finite-order holonomy and finite ordinary itinerary extension
  through a gap endpoint in K. Then the existing `finite_gap_family_of_no_repeat`
  supplies finiteness using the new actual diameter fibres and exceptional sets.
* `closureDecomposition`: finite complementary interval components give
  compact arcs and isolated points, then cut at the actual finite marks.
  The properness and open-straight exclusion fields now have separate proofs
  given the explicit owner exterior input.
* `certifiedWholeArcPartition`: use the same complement construction for
  the closed union of selected carriers and finite residual points, retain
  selected maximal carrier identifiers, and prove actual whole matches of
  the resulting intervals (including endpoint marks). No arbitrary fitted
  matching may replace the geometric equality.
* `certifiedTwoBadFromInfinite`: ordinary cut-port pairing, parity of added
  cuts in the independent support partitions, positivity by the same periodic
  itinerary exclusion, and site-by-site local sector contributions. The
  existing exact cut sets, injection, and odd-contribution arithmetic are
  available; no new provider is asserted as a premise or conclusion.

---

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


# Round two — implementation checkpoint (2026-12-04)

Base: `952f0374fccf760e4f55b4827eb86d8782cd85cc`. Branch:
`research/dudeney-curved-formalization-r2-beta`. Shared mathematical
contracts, audited Statement and dependency pins are unchanged.

## New modules and actual dependency boundaries

* **RoundTwoImpl.lean**: finite marked intrinsic occurrences; exact list
  seed and residual reachability in both placements, including point-only
  contacts; owner/carrier keys; finite representative selection;
  `skeleton_of_finite_straightKeys` with explicit geometric premises.
  `actual_phaseCore_nonempty` supplies compact actual frontiers from the
  verified Alpha topology theorem.
* **RoundTwoOrder.lean**: compact arc chart, actual parameter recovery,
  monotonicity of continuous injective interval maps, ordered attachments
  and actual matching comparisons from MaterialCertificate.
  `gapAdjacent_actual` uses the endpoint involution and injective arc
  endpoints. The match sign has not been identified with the determinant
  and coherent positive boundary orders.
* **RoundTwoStraight.lean**: canonical straight arc, straight germ iff
  nondegenerate segment in the actual boundary, compact preimage of a
  nonconstant affine line, connected component interval, maximal segment
  extension, marked straight germ belongs to a reachable maximal carrier.
* **RoundTwoLocal.lean**: local equality of ordinary frontiers using
  IncidenceGeometry and regular closedness; actual isometry transport of
  short segments; ordinary straight-germ and reachable-selection
  invariance. `skeleton_of_finite_keys_outer` still takes finiteness of
  selected owner/carrier keys and exterior coverage as explicit inputs.
* **RoundTwoFinite.lean**: separated points in compact spaces, large
  disjoint parameter intervals, finite exceptional intervals at a finite
  mark set, eventual avoidance of finite states/points by an injective ray.
  The actual gap family and actual circle charts still must be constructed.
* **RoundTwoCircuits.lean**: actual endpoint match involution from
  MaterialCertificate.endpointMatch; forward/reverse transport of flags;
  closed alternating flag walks and endpoint-fixing affine holonomy;
  conditional active-triple parity arithmetic and rank conclusion;
  conditional conflict of existing charge fields with the intended
  mark-cut material arcs.

All these modules are implementation candidates until their dedicated CI
compiles and audits them. The final two requested construction theorems
`Beta.certifiedSkeleton : CertifiedSkeletonConstruction` and
`Beta.certifiedCore : CertifiedCoreConstruction` are **not supplied**.

## Contract review (proposed changes only)

1. **CoreGeometry.gapChargeActual**. R2 §4 charges an internal gap to the
   two-sided cut at its ordinary partner: the original mark belongs to
   the OTHER colour. It does not charge the gap's own interior point in
   its own used colour. Current field requires precisely the latter, and
   gapChargeMarked requires that occurrence to be marked. The intended
   material arcs are cut at all original marks, and internal gaps are
   interior to material arcs. In those circumstances the current fields
   contradict one another (`localCharge_conflict`,
   `coreGeometry_conflict_at_mark_cuts`, the latter using positive gap
   count). This is a conditional obstruction for the intended
   construction, not a proof of inconsistency of CoreGeometry alone.
   Proposed review: the charge colour is
   `(G.color f.1).other`; the charged owner and point are those of
   `flagIntrinsic G (C.matchMate f)`. Require agreement with the
   occurrence reached by matching the other gap flag, actual ordinary
   transport in the used colour, the two-sided cut property, and markedness
   in the other colour. Retain injectivity on internal representatives.
2. **SkeletonCertificate.outerCovered**. The statement requires EVERY
   intrinsic occurrence on the exterior frontier to lie in a selected
   straight interval. R2 §2 proves coverage of exterior EDGES, not
   necessarily a point-only occurrence of the middle owner at an exterior
   triple. The current condition implies a straight germ at each such
   occurrence (`outerCovered_requiresStraightGerm`). A middle owner may
   meet the exterior solely at the junction without a straight germ.
   Prove that these occurrences are excluded for this particular
   dissection, or revise the condition by common review to coverage of
   actual exterior edge germs (and leave unselected marked point-only
   occurrences in the residual seed). No unconditional counterexample to
   Three is claimed.
3. **matchingSignActual**. Actual order comparison by itself determines a
   sign but does not prove the simultaneous coherent positive boundary
   orders and negative determinant law. The local sector family must be
   related to global intrinsic orders; this Alpha/R2 §2.3 bridge remains
   necessary. No circularity of material arcs is used.

## Remaining geometric construction

* For the skeleton: actual circle charts and disjointness of maximal
  straight-interval interiors; marked carriers and their neighbours are
  finite; full ordinary overlap preserves length for unmarked carriers.
  Apply the R1 finite-size-fiber reduction to the actual carrier keys,
  and settle exterior coverage as above.
* For the core: actual ordinary forward/backward invariance with fixed
  branch, nonexceptional gaps transport as whole gaps, diameter
  preservation and exclusion of cycles by the actual local stabilizer;
  finite gap family, eventual support membership, proper nondegenerate
  nonlinear components; actual minimal material arcs and partitions,
  connectedness, dense visits, and ray steps. No MaterialCertificate is
  obtained from an arbitrary ray yet.
* Construct gap adjacency and finite circuit labels/departure from those
  actual ordered partitions; establish coherent boundary orientation and
  determinant signs; charge injection, degree and port equations,
  active/full triple incidence counts, exclusion of all-switch circuits
  and of the four-gap case using actual signed rotation holonomy. The
  numerical rank implications do not establish these premises.

## CI

The new modules are imported by the default CurvedDudeney library
through RoundTwoCircuits. The dedicated workflow explicitly builds that
module. Audit.lean and check-policy.py also require named audit outputs,
in addition to the existing all-first-party transitive kernel scan.
Initial run 47350594690 failed at a dependent induction in
residual_noStraight_of_local; the source was revised to clear the residual
membership hypothesis before induction. Final run status must be checked
at the exact branch head; no successful final build is asserted here.


# Continuation — compilation repair and actual interval constructions (2026-12-05 JST)

The shared Statement, CoreCertificates, IncidenceGeometry and
RecurrentContracts remain fixed. The three contract issues from the
previous checkpoint are deferred to integration as directed.

## Build diagnostics and scope of new results

Run 47354037392/job 145113686642 reproduced the projection rewrite failure
in gapAdjacent_actual. The first attempt at explicit equality types
failed because congrArg inferred the whole flag as its product domain.
The repair at 719aa1501cb01caea8e65c3252f365a2efa764cf explicitly types
both projections as functions on Fin G.edgeCount × Bool and changes the
resulting equalities before rewriting.

Run 47365643848/job 145154567732 **built RoundTwoImpl and RoundTwoOrder**,
including the new parameter_range_interval, attachment_interval_from_graph
and endpointMatch_from_graph. It then failed in RoundTwoStraight on
explicit scalar arguments to AffineMap.lineMap_injective /
lineMap_mem_segment, missing nondegeneracy proof arguments, and the
unnecessary sequence-focus lint. The repairs at 47d90e4bc49fe4eb3803baa1ae98dcedba64513a
and a76e60c0845ab53e1b503dd4aeab367e2dd55684 address these diagnostics
and the same signatures in Local. Later exact-head build status must
be obtained from Actions; passing individual modules is not a final
transitive axiom audit.

Additional source implementations:
* `maximal_segment_contains_extensions` and `maximalStraight_same_of_overlap`:
  maximal carriers containing two common distinct points are equal on
  the same actual owner. `finite_long_maximal_in_chart` then derives
  finiteness of positive-length carrier families contained in a single
  actual compact arc chart, proving interval separation from maximality.
  The global circle-chart reduction and equal-length transport across
  ordinary whole overlaps remain.
* `ordinary_branch_owner`, `phaseCore_forward_ordinary`,
  `phaseCore_backward_ordinary`, `phaseCore_ordinary_iff`: use actual
  local seam equality and IncidenceGeometry.localUnique to discharge the
  fixed-destination hypotheses of the previously proved tail lemmas.
* `intervalSubarc`, `intrinsicInterval`: increasing affine parameter
  restriction, exact closed/open carrier, same actual owner.
  `IntervalGap`, `intervalGap_exists`, `intervalGap_unique`: genuine
  bounded gaps of a compact real support. Finitely many meet a finite
  exceptional set; each positive endpoint-distance fibre is finite
  (ordinary isometries preserve that distance).
  `intervalGap_finite_of_transport` still requires the actual gap advance
  and eventual hit of exceptional gaps. A global six-phase/circle chart
  construction and local recurrence/stabilizer argument are not proved.
* `MaterialIntervalInput.toMaterialGraph` constructs material graph and
  actual isometries from the prescribed intrinsic intervals, distinct
  owners and exact image equalities. Coordinate cover and order give
  the exact physical twoPartitions and partitionDisjoint.
  The data must still be constructed from the ray support, not assumed
  to exist. The attachment interval and endpointMatch fields themselves
  now follow from any MaterialGraph.
* `endpointCircuitsOfUniqueGaps`: from the unique neighbour in the
  actual colour-sensitive gap relation, constructs gap and match
  involutions, representatives, finite alternating circuit labels and
  departure bits. `departure_of_involutions` uses the two-step walk
  parity and the common-future quotient, not an orientability premise.
  The uniqueness of adjacent flags from the actual ordered partitions
  remains to be proved.

Except for the two modules explicitly observed to build, the above
are implementation candidates until a corresponding CI run succeeds.
All new declarations remain in the mandatory build and all-first-party
kernel audit; the named checks also require the new construction results.
A branch-scoped actions/cache restore/save pair caches only the pinned
Schoenflies dependency build (hashes of lean-toolchain and manifest,
official action v4.3.0 pinned to 0057852bfaa89a56745cba8c7296529d2fc39830).
No first-party object is restored, and none of the existing checks is
removed or made optional.

## Exact minimal integration interfaces (proposed, not applied)

1. For skeleton outer coverage, replace the current unconditional
   exterior-occurrence requirement with the following germ-qualified
   requirement (the exterior point antecedent follows from the carrier
   membership):
   ```lean
   outerCovered : ∀ c (p : IntrinsicPoint D),
     (∃ a : IntrinsicArc D, a.owner = p.owner ∧ a.arc.IsStraight ∧
       p.point ∈ a.arc.carrier ∧
       Beta.arcPhysical c a ⊆ frontier (outerRegion c)) →
     Beta.Selected F p
   ```
   For the present construction the independent remaining inputs are
   `(straightKeys I).Finite` and reachability of every such exterior
   germ in that finite family. Point-only marked contacts must still
   enter the residual seed when unselected.

2. For an internal gap representative f, write m for matchMate and
   g for gapMate. The corrected charge must equal the opposite colour
   and the intrinsic occurrence of m f (equivalently m (g f)).
   In the shared layer introduce flagOccurrence from attachmentPoint
   and the trivial endpoint-carrier membership proof; no shared import
   of Beta/RoundTwoOrder is needed. A proposed replacement field is:
   ```lean
   gapChargeActual : ∀ f ∈ C.circuits.gapRepresentative,
     C.graph.color f.1 = C.graph.color (C.circuits.gapMate f).1 →
     let u := C.circuits.matchMate f
     let v := C.circuits.matchMate (C.circuits.gapMate f)
     (gapCharge f).1 = (C.graph.color f.1).other ∧
     (gapCharge f).2 = flagOccurrence C.graph u ∧
     flagOccurrence C.graph u = flagOccurrence C.graph v ∧
     Beta.flagVertex C.graph u ≠ Beta.flagVertex C.graph v ∧
     Ordinary I (C.graph.color f.1)
       (flagOccurrence C.graph f) (gapCharge f).2
   ```
   The markedness and injectivity fields retain their current form with
   this new charge. The separate actual geometric duties are that the
   two matched flags belong to adjacent material vertices of the same
   component, that their common occurrence is marked in the other colour
   by minimality, and that distinct internal representatives cannot
   charge one marked two-sided occurrence.

3. Given the actual order maps `O` and matching signs `sgn` constructed
   by material_order_fields, the remaining orientation input can be
   stated exactly as
   ```lean
   ∃ positiveOrder : Fin G.vertexCount → Bool,
     ∀ e, (if sgn e then (1 : ℝ) else -1) =
       -(motionDet (G.transport e)) *
       (if positiveOrder (G.endpoint e false) then 1 else -1) *
       (if positiveOrder (G.endpoint e true) then 1 else -1)
   ```
   It needs a coherent positive Jordan boundary traversal from the
   actual local sectors; it is not supplied by monotonicity alone.
   The existing matchingSignActual equality can remain when that bridge
   is supplied. This premise concerns the very same G, O and sgn.

Neither certifiedSkeleton nor certifiedCore is supplied at this stage.
In particular the actual all-switch/one-gap local stabilizer argument,
global finite gap reduction and rank-two exclusion of four internal
gaps remain open.
