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
