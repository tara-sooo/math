# η v6 — straight-terminal research checkpoint

## Fixed input and verification

Branch: `research/dudeney-curved-formalization-v6-eta`, created from exactly
`3ddf1c523f5dfb93fac3f038b72909775ff32b9e`.
The fixed base [CI 47786159983](https://github.com/tara-sooo/math/actions/runs/47786159983) succeeded.
Specifications: [ROLES.md](https://github.com/tara-sooo/math/blob/3ddf1c523f5dfb93fac3f038b72909775ff32b9e/research/dudeney-curved/formalization/docs/ROLES.md).
Paper: [enumeration-free-independent, §2.2](https://github.com/tara-sooo/math/tree/6fb9fd39fa5b4b1c6ee1a0bc3e0b80bfd7c8121f/research/dudeney-curved/enumeration-free-independent).
Previous η results and repair history: docs/ETA.md at the fixed base.
No prior role file, fixed package, contract, shared definition, or existing branch is modified.
RoundSix is not imported by the new files.

## Provider status

| Provider | Status |
|---|---|
| Eta.asymmetricNormalCrossing | Verified at fixed base |
| Eta.noOppositeSquareCorners | Verified at fixed base |
| Eta.squareTwoJunctionsOpposite | Verified at fixed base |
| Eta.certifiedStraightTerminal | Not yet supplied |

The precise fourth target remains
```lean
def CertifiedStraightTerminal : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∀ (F : Skeleton I), Beta.SkeletonCertificate F → TwoBadTriples D → False
```

The v6 base contains the actual selected-corner graph, triple budgets and
arbitrary-side inward-normal obstruction established in the v5 continuation.
In particular, the last geometric implication is already available as
`Eta.actual_equal_normals_boundary_impossible`; no global symmetry
normalization or classification of a full normal among individual cuts is required.

## New proof scripts

### StraightCorners.lean

- `rooted_segments_nested`: rooted straight segments sharing a non-root
  point are nested. `segment_subset_rooted_union`: a segment splits at a
  point between its endpoints.
- `straightCorner_intrinsic_selected_rays`: distinct selected maximal
  carriers ending at a common intrinsic point give actual rays with
  disjoint non-root parts and no straight continuation through the root.
  The proof uses maximality, including the case of oppositely directed rays
  whose union would form one longer straight segment.
- `straightCorner_placed_rays`: preserves that geometry under the actual
  placement isometry. `straightCorner_twoStraightGerms` uses
  Alpha.sameGerm_of_local_boundary and Alpha.locallyStraightGerm_congr
  to identify both actual boundary flags. No orientation convention is needed.
- `ordinary_twoStraightGerms`: uses Alpha.ordinary_boundary_agreement
  to transfer both straight flags across an ordinary contact.
- `flat_exit_forces_root_between`, `straightCorner_nonflat_firstExits`,
  `straightCorner_nonflat_sector`: exclude a flat angle at small radii
  for any fixed actual pair of boundary germs. This is nonflatness,
  not yet invariance of the true interior angle.
- `badTriple_no_straightCorner`, `straightAt_badTriple_empty`: a bad triple
  has no selected nonflat corner.
- `degree_three_is_triple`, `twoBad_unique_branch_site`,
  `twoBad_branch_forces_three_triples`, `twoBad_branch_forces_junction_counts`:
  degree three at an actual site is a true triple, is not bad, and is
  unique under TwoBadTriples. Existence of such a degree-three site
  saturates the triple budget and forces j_T=3, j_S=2. Existence of that
  site is still a separate obligation.

### MaximalSegments.lean

- `compact_segment_maximal_extension`: any nondegenerate segment in a
  compact planar set extends to a maximal segment. The feasible pairs
  of endpoints and two parameters form a compact set, so maximize
  endpoint distance. Equal-length containment forces equality.
- `maximalStraight_extension`, `marked_segment_has_selected_extension`:
  instantiate this construction on actual compact owner frontiers and use
  the selectedExact field of the real skeleton certificate at marked points.
- `nonflat_rays_forbid_through`: the two actual boundary flags admit at
  most two distinct ray directions; nonflat rays exclude a segment through
  the root. Uses Alpha.sameGerm_of_local_boundary and SameRay.
- `straightCorner_of_selected_rays`, `straightCorner_of_marked_nonflat_rays`:
  selected extensions of a nonflat pair must end at the root and cannot
  have identical carriers. Marked nonflat intrinsic rays thus give a
  StraightCorner.
- `selected_segment_ordinary_extension`, `ordinary_straightCorner_iff`:
  local ordinary chart transfers a nonzero portion of each selected ray to
  the actual other owner. Its maximal extension has a positive-length
  physical overlap with the original selected arc and is selected by
  selectedExact and the saturation relation. Shrinkage and the actual
  isometry preserve nonflatness, giving the exact selected corner on
  the other side, in both directions.

These scripts are new proof implementations, not claims of successful
kernel verification before CI completes. They never assume finite residual,
a finite whole-arc partition, or an enumeration of model graphs.

## Remaining exact obligations and dependency boundary

1. Realize the true interior angle for a pair of straight germs, consistently
   in both placements and under reflection. Alpha's existing local-germ
   and isometry results identify the flags and first-exit vectors, but an
   orientation/inside argument is necessary to remove the reflex-angle
   ambiguity. The previous StraightCornerAngleSupply proposal in docs/ETA.md
   remains a candidate cross-role interface. No new shared axiom or field
   is introduced. In particular, mere nonflatness of a LocalSector angle
   does not imply its true interior-angle invariance.
2. Instantiate the actual graph's connected components, prove its local
   degree and angle sums modulo pi, count each of the three triangle
   tips as a leaf, and show the one potential exceptional vertex lies in
   at most one component. Apply the inherited three-tip concentration
   and Euler identities to force a degree-three site.
3. Combine the tight junction counts and Eta.squareTwoJunctionsOpposite
   directly (without importing RoundSix); obtain the two square-tip paths.
   Use the nonflat-ray obstruction above at the remaining triple,
   absence of straight corners at bad triples plus their defining
   condition, and convexity at exterior sites to eliminate genuine passes.
4. Prove whole matching of selected maximal carriers in both placements
   and trace their endpoint paths without a finite residual premise.
   Extract two distinct-side inward normals of length equalAreaSide
   and apply the verified actual_equal_normals_boundary_impossible.

The exact provider is not yet completed. No replacement weaker provider
is registered. The main simplifications are compact maximal-extension
and direct nonflat-ray transfer; the existing v5 normal-crossing
compression remains in use.

## CI and checkpoints

- New dedicated workflow .github/workflows/dudeney-curved-eta-v6.yml:
  branch-specific compile of MaximalSegments (and its dependencies),
  fixed pin and v6 role snapshot checks, policy scan, AuditV6.lean with
  Lean.collectAxioms over the imported Eta.EnumerationFree modules,
  allowing only propext, Classical.choice and Quot.sound.
- Previous continuation jobs were cancelled by subsequent commits, not
  completed successful builds. Run 47800814997 passed pinned inputs,
  integrated snapshots and policy; cancelled while compiling dependencies.
- Latest code checkpoint: `2acdbe1743df3f20feb03192a995793114a805f9`.
  StraightCorners blob `f44b778107740e8f34b3b33fc1a66783f920a666`;
  MaximalSegments blob `991d32cea471e96304cb59e5db5aa1806125255d`.
  Both have been read back from GitHub. [Dedicated run 47801339764](https://github.com/tara-sooo/math/actions/runs/47801339764)
  is in progress at this checkpoint. New declarations remain pending
  compile and transitive axiom audit. Fixed-base success does not count
  as validation of this continuation.


### First v6 CI repair (2026-12-07 JST)

- [Run 47801339764 / job 146568047722](https://github.com/tara-sooo/math/actions/runs/47801339764/job/146568047722) at 2acdbe1743df3f20feb03192a995793114a805f9 completed failure. Fixed Lean, dependency cache, fixed inputs, role snapshot and policy checks all passed. Inherited Terminal compiled with standard axioms, including actual_equal_normals_boundary_impossible. StraightCorners.lean had 17 source diagnostics: unreduced segment_eq_image' lambda applications (20,25,38,55,60,62,73,78,314,320), coordinate normalization (332,335), dependent first-exit distance rewrites (394,395,402,403), and an unreduced sector projection obstructing subst (431). ordinary_twoStraightGerms printed precisely [propext, Classical.choice, Quot.sound]; other affected declarations printed recovery sorryAx after preceding errors, not explicit source placeholders. MaximalSegments and the full audit were not reached.
- Repair commit `b169e76243abece107d2df738a48cd8672f315e7` explicitly changes the segment expressions to their beta-reduced form, uses concrete Fin 2 coordinates in the final field_simp calculation, transports the exit distance via congrArg and equality composition rather than dependent rewriting, and reduces the LocalSector.germs projection before subst. StraightCorners blob `68527d20de7c22550591b04cb80721336efc0d48`.
- Repair commit `e118b3d4db36a2b9137bc9a931e792965b46ccaa` also normalizes the same segment-parameter expressions in MaximalSegments and uses exact carrier inclusion via equality. MaximalSegments blob `da8da55e70dfee8758b2adcb902bc74237c8ea1c`. Both remote source readbacks match exactly. No theorem statements, dependencies, audit conditions or shared files changed.
- [Repair run 47805204433 / job 146581368113](https://github.com/tara-sooo/math/actions/runs/47805204433/job/146581368113) started on e118b3d4. Full compile and transitive audit not yet confirmed. CertifiedStraightTerminal remains open.


### Second v6 CI repair (2026-12-07 JST)

- [Run 47805204433 / job 146581368113](https://github.com/tara-sooo/math/actions/runs/47805204433/job/146581368113) completed failure at MaximalSegments.lean. All 17 previous StraightCorners diagnostics are resolved: the module built and all eight printed axiom checks (including nonflat sector, bad-triple empty, unique branch site and branch-implied junction counts) reported exactly [propext, Classical.choice, Quot.sound]. MaximalSegments.nonflat_rays_forbid_through (in the Eta namespace) also printed only these three axioms.
- MaximalSegments reported the unspaced absolute-value/product notation at line 29, the resulting unsolved goals, a deterministic whnf heartbeat timeout in compact_segment_maximal_extension (line 56), the consequent unknown constant in maximalStraight_extension, and the unresolved identity-image equality in arcPhysical_eq_image (line 362). The full transitive audit was skipped.
- Repair `0b273b6898185279aa594918fa1655a276ec1400` inserts whitespace at the absolute-value product, sets a local finite heartbeat budget of 2,000,000 for the compactness proof (rather than the default 200,000), and replaces the identity-image simplification with an explicit Set.image_id proof. MaximalSegments blob `62cadfd422fdc968f67dad3262d2a27283404c85`, exact remote readback verified. No theorem statements, imported modules, fixed dependencies, lint settings or audit conditions changed.
- [Repair CI 47807841356](https://github.com/tara-sooo/math/actions/runs/47807841356) in progress. The new MaximalSegments build and comprehensive audit have not yet been verified. The exact CertifiedStraightTerminal provider remains open.
