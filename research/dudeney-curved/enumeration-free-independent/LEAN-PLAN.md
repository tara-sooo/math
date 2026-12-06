# Lean formalization plan — Round 03 strip-word proof

2026-12-07 JST. Design only; no Lean source or other branch is modified, and no new declaration is claimed compiled. The Round 02 plan remains in git history at e1fe3fa0672dd827cb7f2713096e89fef6ade46f. Use COMPRESSED-PROOF.md as the mathematical source and AUDIT.md for the exact dependency boundary.

## 1. Existing target and reuse

Reference base: [8509c389cb7720d36a5f81702d9fdb00ebf4b394](https://github.com/tara-sooo/math/tree/8509c389cb7720d36a5f81702d9fdb00ebf4b394/research/dudeney-curved/formalization). Preserve the audited Statement.lean, Eta.upper, Eta.jordan_dissection_volume, Eta.squareSideRigidity, Eta.smallScaleRigidity, Alpha.smallExclusion, and the statement-level bridges. Do not weaken the arbitrary Jordan-piece predicate, the exact covers, the disjoint interiors, or the isometries permitting reflections.

At the pinned base, CurvedDudeney/RoundFour.lean's exclude_three_v5 accepts seven explicit providers: CertifiedCutExtraction, CertifiedSkeletonConstruction, CertifiedTwoBadFromInfinite, CertifiedStraightTerminal, CertifiedCoverageArcs, FiniteClaim sharedModels Admissible, and CertifiedEventContradictionArcs. The first four supply geometry and finite residual; the last three rely on a listed-model architecture. Keep the geometric results where available, but replace the listed model, universal finite claim and event-algebra contradiction with the theorem for the actual synchronized diagram. No provider asserting the ultimate contradiction may be introduced as an axiom.

The reference assembly is conditional on its providers; their names are not proof that all providers are implemented. This plan makes no assertion about the current heads of active formalization branches.

## 2. New dependency layers

Names below are proposed design names, not claims of existing Lean identifiers.

### A. Actual geometric supply

Reuse the existing low-level intrinsic owner, actual physical site, retained arc and endpoint data. Keep multigraph edge identifiers: distinct corner occurrences joining the same sites are distinct edges. Use actual Jordan arc equality for shared twins, never chord equality.

Prove or reuse, in this order:
1. Finite seam/crosscut extraction for <=3 pieces, local cyclic and exterior chain links, the junction degree excess, the weighted boundary area normalization, tip exclusivity and no opposite square tips in one owner.
2. Selected maximal straight carriers with finite diameter packing and ordinary matches.
3. Residual gap lemma: proper closed saturation, exceptional gaps, finite positive diameter classes, period-four arc-stabilizer lemma, finite material arc partitions and the even marked-port argument.
4. Two bad triples contradict the finite straight corner graph and two inward normal segments. Reuse the corresponding existing R4 providers if implemented. Derive actual finite retained arcs with whole W matches.
5. Common-radius first-exit angles and induced boundary order. Formalization may reuse the older R2 single-family orientation adapter if a direct boundary-orientation theorem is unavailable; the mathematical proof does not require simultaneous redrawings.

Keep arbitrary-curve finiteness isolated from finite exterior and strip-word algebra. Only the genuine local arc incidence is assumed in the abstract downstream modules; prove its supply from the original geometry.

### B. Finite synchronization without full Connected

Use the actual finite C/I carrier state system. The selected straight state intervals have ordinary finite Lebesgue length; curved residual arcs do not enter that measure. Formalize:
- genuine-pass score, f<=2 and tight f=2 junction profile;
- degree-one alternating point paths, disjoint iterates for infinite exterior starts, and interval domains of finite itineraries;
- first failure at a through state, k<=f and free interval pairing with positive lengths;
- count all selected occurrences in both placements; after splitting the f through points physically every internal atom has a twin, so k=f mod2;
- the two possible infinite B paths: if an exterior whole path ends at an unmatched leaf, the first-return limit or backtrack contradicts infinitude; otherwise the two carrier colors and the pre-sync one-branch corner graph force the normal-crossing obstruction.

After cutting all finite through paths, obtain actual whole internal twins and prove each added exterior cut is connected to a branch. Derive positive cross transfer by the independent tip-arrival capacity argument. No run rows, run-bank inventory, full Connected event, finite model coverage or search should appear in the new synchronization interface.

### C. Finite graph charge and endpoint combinatorics

A synchronized diagram should expose:
- finite physical exterior vertices tagged by placement, each with two flags, its side order, tip/flat label and original/added status;
- fixed-point-free matching of intervals and actual endpoint bijection/rotation bit;
- positive lengths and seven side-sum equations;
- corner multigraph, actual sector weights, owner and placement incidence;
- cut-to-branch connectivity.

Prove degree rank identity with parallel edges, component charge identity, and the repeated two-normal argument excluding high rank. Derive beta_Y=0, every beta<=1 and m−4 tree components. The universal charge equation is central:

    F_T−F_S+2(b_T−K_T) = t/3+3s/2−2+2beta.

For a reusable polygon interface use degree excess, general tip angles, and +2 sigma_T on the left for split source tips. The Dudeney proof has sigma_T=0. Keep endpoint classes and corner components distinct; invisible unicyclic components are allowed.

For preserving pairs use the actual two-cycle successor sigma and involution pi; cycles of sigma*pi are the endpoint classes. Establish join/split under transposition and the exactly-one-join localization/barrier lemma. The proof can be done with finite permutation orbit theory; it does not require proving that the pairing is planar or importing a sphere-separation theorem.

### D. Finite strip-word interface

Do not build a general theory of closed surfaces or invoke a closed-surface classification theorem. The paper constructs a very restricted finite rectangle gluing. A viable Lean representation is a ribbon graph with flags, their side/endpoint bit involutions, and formal path words. The proof obligations are:
- from actual synchronized whole-arc incidence, construct vertex disks and strips combinatorially and prove their circuit correspondence;
- contract spanning trees in corner blocks, identifying a tree's single boundary and a rank-one block's two-sided/twisted boundary circuits;
- identify closed occurrence cycles and their endpoint-bit return, construct the complementary block adjacency graph of maximum degree two;
- prove connectedness implies every complement chain meets N, and tree disks already touch exterior, so the only complement types are disk, annulus, Möbius strip;
- derive c=m−4+2A+B by counting free boundary circuits;
- define words by owner edges of the theta graph and level switches; show the image generates F2 using connected physical level graphs;
- prove generation by N words and bridge/core words, with disk triviality, Möbius square relation, annular bridge conjugacy and sign. This can be direct formal word/path reduction on the finite strip cell data. A general van Kampen library is an alternative, not required by the abstract word target;
- show determinant equals orientation transport, the closed internal slot circuit fixes a nonzero chord ray and is two-sided, and the endpoint angle formula follows from the flag switches.

Do not treat any of these as unproved fields of a new CertifiedSurface theorem. A record may collect the derived facts, but the corresponding geometric and combinatorial supply must be verified. In particular the topology has been compressed, not assumed away.

### E. Finite linear algebra and free-group obstructions

Develop independently of wild geometry on the abstract diagram.

1. Finite-system separation over a subfield K: use row reduction or finite-dimensional range/left kernel duality, not a basis of the whole real vector space. Prove Mx=b0+a b1 solvable over R implies both separated RHS solvable over K for a outside K. For the first obstruction use the normalized finite coordinate and translation variables and actual rational-angle motion matrices. Show cosines/sines of rational angles generate a totally real number field using the recurrence P_n(z+z^-1)=z^n+z^-n, root reality and field embeddings. Eisenstein X^4−3 excludes the scale. If existing cyclotomic lemmas are easier to reuse, they may supply this single exclusion; the new proof does not need an arbitrary projection. Reuse the existing determinant telescoping and affine-motion API where appropriate. Prove side total preservation/collapse, NOT subinterval preservation or positivity of the separated coordinates.

2. Mixed infinite order: two-generator dihedral linear image, unique reflection R in rational-angle exterior transports, rotation parity character. Apply the strip word count and cancel 2 in Z² for the one-Möbius case. Then the three forced endpoint inventories and fixed-side length proof from §6.1.

3. Preserving regime: permutation c<=m and parity, strip c>=m−4; disk generation excludes c=m−4, transposition localization and unified charge exclude c=m. No surface genus lemma is needed.

4. Second obstruction: finite real vector spaces of endpoint potentials, paired vectors and face sums. Construct frames from trivial endpoint holonomy; d0 is injective, d1 onto by the nontrivial T-T rotation and a cross edge. Rank-nullity at c=m−2 yields range d0=ker d1. Apply finite-system separation over Q to the integer side-pair matrix, retaining T totals and killing S totals; oriented determinant cancellation in potentials gives contradiction. No torus, fundamental group of torus, universal cover, local-coefficient cohomology, or direction field is needed for this step.

5. Exactly two exceptional classes follow from the annular corner property and the strip count. Boundary-word sum and bridge sign determine their free abelianizations. For uniform infinite rotations, use a nonzero integral character and an explicit integral Heisenberg homomorphism on F2, with determinant commutator lemma. For mixed signs use the commutator subgroup of rotations in U12 extended by one reflection, contained in U6; order4 impossible. Do not prove an exact order12 classification or affine multiplier formulas.

### F. Terminal proof

Formalize general local endpoint-class rules first: matching preserves unordered class pairs; deleting entire pairs preserves even multiplicities of every class-pair type; singleton iff reversed adjacent match; 3-vertex endpoint-link graph is a triangle. Full-side length and bipartite irrational-balance lemmas are independent of case size.

Use §8's exhaustive m=6 side-degree alternatives and §9's m=7 full-S-side alternatives. The universal charge eliminates split-tip subprofiles. Preserve the exact hypotheses at each case: e.g. p=3 implies all T flats original; p=4 added T flat is on the sole degree-three side; all S tips unsplit only for m=7 or tight junction profiles. The unique no-full-side last case uses the unmatched UU type. Do not use a stored list of all pairings or native_decide over an enumerated candidate family. Finite graph/perm identities and decidable arithmetic for particular derived scalar facts are appropriate.

## 3. Assembly contract and checkpoints

Suggested theorem chain (schematic, not an existing signature):

    actual_three_piece_geometry
      -> finite_retained_incidence
      -> synchronized_incidence
      -> rank_one_corner_and_charge
      -> strip_words_and_endpoint_rules
      -> preserving_return_or_contradiction
      -> two_half_turn_endpoint_classes_or_contradiction
      -> terminal_exterior_impossible.

The final theorem should consume only the actual original hypotheses, with separately proved geometric supply and word interface; no FiniteClaim sharedModels Admissible, CertifiedCoverageArcs using listed witness, CertifiedEventContradictionArcs, or replacement unproved contradiction axiom.

Checkpoints:
- abstract finite charge, permutation localization, exactness, free-group and terminal modules can be developed/tested independently on records;
- the geometry supply is a separate proof obligation, including the genuine arbitrary-Jordan crosscut and common radius statements;
- verify the strip interface is a theorem of the actual synchronized record before assembling;
- audit transitive imports and theorem axioms; ensure no finite checker premises or external polygonal lower-bound theorem entered;
- verify the original public statements, upper bound and scale rigidity are unchanged;
- run Lean on the eventual new research/formalization branch only, after explicit permission to modify it. No build is performed in this round.

## 4. Remaining formalization risks

The largest tasks are still actual arbitrary-curve finite residual/synchronization supply and orientation, not the final numerical inequalities. The finite strip-word presentation needs careful multigraph/flag incidence and basepoint handling. The old proof's field projection should not be reused blindly for identity holonomy; the second obstruction now only needs rational side equations and real rank-nullity. The first obstruction still needs an algebraic scale exclusion. None of these are marked completed merely by specifying an interface.

The new manuscript is a paper proof, not a kernel certificate. The plan deliberately separates mathematical compression from the actual cost of Lean implementation.
