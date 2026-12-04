# Delta — partial implementation, R3 §§2–5, 7
Base: eeaed35f54fcd36611679311caf10c5d21db2c18.
Reference: 86e9ef98c57c541a31e3ab1f96f4de5295a3340d, round-03/README.md and gen.py.

Status: source submitted for CI, not yet kernel-verified. Coverage remains the
original proposition, not an asserted theorem. No common source modified.

## Implemented source
* Transport: occurrence lengths preserved by congruence and overlap, induction
  along the actual alternating path, length equality of paired leaves.
* Bijection from the model leaf indices to the actual fixed occurrences of the
  very same overlap map; actual mate and path are transported through it.
  Half, Anchor and Connected equivalences refer to these occurrences and their
  model labels. ActualPath_slots tracks the very same path and encoded endpoint
  bits. This is only the reindexing portion of the event readout, not a proof
  that the labels agree with actual boundary rows/direction groups.
* Alternating: finite injective iteration returns to the starting point;
  first fixed overlap after a congruence is selected using the least stopping
  time. Reversal gives the involution on actual leaves and excludes a self
  return. The shared EdgePath is constructed with the same two-bit path.
  Pairing lifts the same walk to the slot involutions, proves complementary bits,
  inverse transport and symmetric endpoint bits, and constructs the shared
  Pairing with the exact pathFinish/pathSlots equations for any given leaf
  bijection and orientation encoding. Geometry must still supply that bijection.
* Trace: local kernel argument using the three-corner and double-contact
  conditions; the cardinality bound from an injective Boolean encoding.
  These lemmas do not yet construct the actual global trace encoding.
* Visibility: propagation of zero-rank from actual source leaves around each
  intrinsic cycle and to target slots. The theorem takes an explicit general
  Zeta projection proof and an explicit all-tree direction derivation; the
  latter and the graph/geometry zero-rank equivalences remain Delta obligations.
* Generator: finite list recursion for words, port profiles, owner assignments,
  pass counts, separate/joined runs, reusable/fresh endpoints, pass patterns,
  distinct chords and flag filters. Shared Model/Leaf and SideWord are used.
  No optional dihedral reduction or deduplication is applied. This may be slower
  than the canonical 294-model reference; no count or checker equivalence claimed.
  Local membership lemmas for word alphabets, accepted owner labelings,
  existing/fresh endpoints, individual run patterns and run recursion are supplied.
  GenerationProof also proves full finite-plan membership via independent
  EndpointChoice, RunPattern, RunChoice, RunDerivation and RunLayout predicates.
  GeneratorDiagnostics evaluates counts for comparison, not as a theorem.
  The generator is not yet the integrated epsilon checker input.

## Required strengthening proposals (do not replace the shared types unilaterally)
1. Alpha/Beta: actual finite marked Jordan boundary partition with each selected
   maximal straight interval, residual compact arcs and their actual whole
   matching both colors. Skeleton.residual.Finite alone does not express closure
   or completeness. Need marks/ports/owners and first-exit sectors tied to I,
   and two-cut raw incidence connectedness. Input these as explicit proofs.
2. Delta: refine endpoint-swapping stabilizers of nonlinear whole-matched arcs;
   choose a common radius and transport first exits. Existence of z off three
   lines, and four-edge formal path transport, with separate artificial tags.
   Record every raw actual interval, actual/virtual tag distinction, retained
   corner and flags; one intrinsic cyclic order per owner, boundary membership
   of actual edges, two-sided matching and local sector equations. G.next alone
   permits disconnected cycles; RetainedDiagram alone does not link to I or F.
3. Record genuine passes as selected-straight-through triples with owner,
   placement, actual carrier and omitted flag. Retained pi angles distinct from
   genuine passes. Prove pseudo-flat sign assignment via alternating paths and
   even cycles; score cancellation and fT+fS<=2, plus two-pass filter.
4. Prove exact run inventory and boundary owner/port words; flag parity,
   capacity, distinct unordered tagged chords; index fresh ordinary sites
   consistently, reusing physical endpoints within a placement. Prove that
   actual profile is in profiles and all actual run extensions occur, including
   label changes, orientation signs and metric invariance. Existing membership
   lemmas only cover local recursion, not these geometric facts.
5. Build the vertex graph whose edges are intrinsic retained corners, not
   retained edges. Prove charge sum zero and excess = 2*rank-2; pair leaves by
   finite alternating components, transport both bits along one path, prove
   tree no-return. Add actual site-to-name injection for named sites (including
   artificial tags), and cover iff same vertex component, not just namedSite
   consistency on leaves. For trace bound: construct the F2 edge subset from
   slot colors, use fixed-slot cancellation and double-contact property to
   prove kernel constants; restrict to spanning-tree complement, prove injection
   of 2^(c-1) assignments into 2^rank choices. Then palette <= rank+1.
6. Zeta input: general projection obstruction for the SAME raw and retained
   diagram with rational/K motion matrices and pass carriers, no Events input.
   Delta must derive all-tree integer shifted angles, propagate rational ray
   directions through connected raw incidence, and propagate tree property
   around each owner cycle. Only then obtain positive rank on a touched site.
   Do not pass positive rank itself as a Zeta assumption or assume Events.
7. Event readout: prove labels encode exterior placement/side or actual run,
   and encodeFlip is the actual orientation normalization; use actualPath_slots
   to recover positive-boundary slot transport (same exterior group for Half
   and Anchor), and reindex Connected by the same actual direction groups.
   The new equivalences provide an index transport but not this missing geometry.
8. Establish Admissible and PositiveMetricWith from all above facts, including
   normalized exact row length sums (one representative per pair). Construct
   ONE FiniteWitness D generatedModels with model membership, cover, pairing,
   diagram and paths all from the same actual finite saturation. Never replace
   this obligation by assuming a FiniteWitness or an Admissible proof for it.

Build: the fixed-base workflow triggers for the Delta branch and runs the
repository check script (full library build and transitive declaration audit).
Local Lean toolchain and direct GitHub network unavailable in this session.

## Round 2 checkpoint
Fixed base 952f0374fccf760e4f55b4827eb86d8782cd85cc; new implementation imported by CurvedDudeney.lean and named audit. New source is pending CI. No shared mathematical definitions or pins changed. The two required provider theorems remain open.
- RoundTwoGeometry: saturation closure and exclusion of marks, genuine-pass subset/card bound <=3, angle-score pair cancellation and final numerical <=2 implication (actual global score estimates remain), actual-cycle rank propagation using the shared event-independent projection theorem.
- RoundTwoCover: component relation on actual tags, congruent endpoint component membership and overlap tag equality under matching artificial status, representative cover by least named index.
- RoundTwoMetric: actual lengths positive and paired sums from single-leaf row identities; construct common FiniteWitness using same diagram, induced pairing, generator plan, cover, names and lengths. Actual row sums and admissibility remain geometric obligations.
- RoundTwoProjection: context closure of tagged rewrites; finite raw twin-pair cancellation and local flat-chain split/merge; compose them with inventories, without Events or checker assumptions. Still need actual RawProjectionData, twin enumeration and flat-chain inventory, outer-side and erasure equalities. The precise ROLES signature for projectionProvenance is not proved.
- Need construct finite boundary partition, stabilizer and first exits, tagged formal diagram, pseudo-flat assignment, global score and charge, actual graph rank/tree/trace injection, actual ProfileInput/GeneratorPlan and all CertifiedFiniteWitness fields. No claim of full coverage.

- RoundTwoArcs: first exit by minimum distance-level parameter and IVT, unique parameter and point, isometric transport, reverse arc, unique fixed parameter of decreasing endpoint exchange, noncollinear four-edge path for each arc. Pending CI; still need common radius and synchronized path choice for all matched arcs, actual stabilizer classification and finite partition.

- RoundTwoRaw: raw path-index reversal from actual pairedPath, induced involution and TwinAllowed, cancellation of all internal raw subedges by finite list induction. Pending CI. RawProjectionData and actual split/outer-side merges still need construction.

- RoundTwoCharge: partial inverse of a tagged named-site injection (namedInjective, namesInRange, allNames, coverActual), incidence-weight formula from a local sector sum, exact cancellation of real shifted angle weights throughout each actual component. Remaining: derive the integer charge and local sector sum including virtual bends and genuine passes; identify degrees and charges with the generated model.

- Common finite radius and finite residual/selected endpoint cutpoint set; actual interval ordering/partition still open. Projection contract review: FiniteBoundary allows extra ordinary internal straight subdivisions, but FlatAllowed requires a genuine pass or exterior row and TaggedRewrite.twin cancels only singleton tags. For a multi-tag bundle with a locked tag the theorem locked_bundle_survives proves it cannot disappear. Need enforce minimal raw refinement (remove ordinary twin subdivisions before tagging) or allow whole paired bundles with certified reverse raw tags; no unilateral contract change. This is a proof-interface obstruction, not a counterexample dissection.

- RoundTwoPartition: exact finite cuts of a parametrized arc via consecutive parameter intervals (closed cover, disjoint interiors, no marks inside), affine subarc construction, synchronization of first exits under actual monotone reparametrized isometry. The actual Jordan frontier decomposition and proof that each selected maximal carrier is an entire partition member, full matching and stabilizer closure are still open. Pending CI.

- RoundTwoTags: finite quotient construction of actual/virtual corner-slot tags. Real points are identified by actual coordinate equality; virtual slots only by actual slotLink path, with coordinate and artificial-status readouts and surjectivity. This does not build the complete diagram or determine the geometric status of each slot. Pending CI.

### Round-two integration proposal: certified twin bundles

Keep the existing raw subdivision per placement, including ordinary matched cuts. Minimal refinement alone cannot be an implicit premise of the exact provider signature: the universally quantified B and P admit arbitrary extra subdivisions. Instead extend the common rewrite with a whole-bundle cancellation (or explicitly strengthen the contract to require minimal refinement and prove that it exists). Recommended bundle rule:

```lean
-- In the future shared TaggedProjection API; not a definition change here.
-- A : RawProjectionData P c
BundleAllowed (a b : List (RawToken B c)) (v w : Zeta.Point) : Prop :=
  a ≠ [] ∧ a.Nodup ∧ b.Nodup ∧ List.Disjoint a b ∧
  A.IsTaggedPath a v w ∧ A.IsTaggedPath b w v ∧
  b = a.reverse.map (rawTokenMate A) ∧
  (∀ t ∈ a, t.2 < (A.path t.1).length ∧ B.twin c t.1 ≠ t.1)
-- Replace the two edges ⟨a,(v,w)⟩, ⟨b,(w,v)⟩ by [] in context.
```

For a complete raw chain the reverse-index involution proves the token-level opposite orientation. After erasing tags, the new rule is exactly Zeta.EdgeRewrite.twin, so its determinant cancellation is unconditional in K; it does not require any ordinary straight direction to lie in K. Distinct raw tags and complete reverse matching, not equality of endpoint coordinates alone, authorize cancellation. For a pass, split the retained carrier only at the genuine owner-change triple (KDirection from h); keep any ordinary internal subdivision as a bundle. For the exterior, merge the ordered complete side chain using the outer-side K directions. A remaining obligation is to prove that selected-carrier endpoints where the opposite owner changes are actual genuine passes, and that all internal runs partition into these reverse bundles. The bundle rule neither establishes these facts nor allows splitting at arbitrary non-K directions. No common mathematical type has been edited on this branch. The proposed rule is independent of Events, FiniteClaim and CertifiedCoverage.

- RoundTwoBoundary: finite partition of an actual Jordan frontier at existing finite cutpoints, using upstream two_arcs, with an explicit distinct pair of anchors from the cutpoint set. Actual regular closed placements and pointwise existence/uniqueness of ordinary matching off saturation, including preservation of the nonselected/nonresidual status. Need derive anchors for each owner, selected-carrier exactness, connectedness argument for whole residual matches, raw straight refinement. Pending CI.

- RoundTwoMatching: one actual triangle corner per owner by the audited diameter bound and exact cover; both endpoints of an actual selected carrier give the required distinct anchors; no extra anchor assumptions in finite_intrinsic_boundary_all. Derive monotone order isomorphism from actual rigid whole matching using pinned upstream ArcMatch, and synchronize first exits for both endpoint orders. Still need derive whole residual matching and split the endpoint-exchanging stabilizer classes, and transport middle vertices coherently. Pending CI.

### Round-two repair checkpoint

CI run [47366636102](https://github.com/tara-sooo/math/actions/runs/47366636102) compiled RoundTwoMetric, RoundTwoCover, RoundTwoProjection, RoundTwoCharge, RoundTwoArcs, RoundTwoPartition and RoundTwoTags. Its full build failed on Geometry's three tactic-sequencing lints and Raw's recursive termination elaboration; it did not run the full audit. Commit ecc53243231aebc0c61bcc6a3c096a20c17ab5b7 removes those lints and replaces the cancellation recursion with bounded natural-number induction. Full compilation and audit remain to be confirmed. RoundTwoBoundary and RoundTwoMatching are additional unverified source. The shared contract proposal above remains for integration, not a change to the common interface.
