# Lean formalization connection plan — enumeration-free proof

2026-12-06 JST. Design only; no Lean code is modified or claimed compiled. Use the pinned common formalization base [8509c389cb7720d36a5f81702d9fdb00ebf4b394](https://github.com/tara-sooo/math/tree/8509c389cb7720d36a5f81702d9fdb00ebf4b394/research/dudeney-curved/formalization), not an unpinned moving worker branch. The existing branches, providers and verified artifacts remain untouched.

## 1. Target and existing assembly

Keep the audited Statement.lean unchanged, including arbitrary Jordan disks, exact covers, disjoint interiors, unrestricted isometries, and the arbitrary-scale and rigidity conclusions. Preserve Eta.upper, Eta.jordan_dissection_volume, Eta.squareSideRigidity, Eta.smallScaleRigidity, Alpha.smallExclusion and the statement-level bridges.

At the pinned base CurvedDudeney/RoundFour.lean defines exclude_three_v5 taking seven explicit providers:
- CertifiedCutExtraction;
- CertifiedSkeletonConstruction;
- CertifiedTwoBadFromInfinite;
- CertifiedStraightTerminal;
- CertifiedCoverageArcs;
- FiniteClaim sharedModels Admissible;
- CertifiedEventContradictionArcs.

The first four produce geometric data and finiteResidual_v4. The last three currently use a listed finite witness, universal model exclusion and event algebra. The new route does not require the listed model or the universal finite claim. Its replacement must be a theorem derived from the actual synchronized retained-arc diagram, not a new axiom that asserts the desired contradiction.

The existing assembly is conditional on its providers. The pin is a reference for interfaces; this plan does not assert that all geometric providers were implemented at that pin. In particular, the new proof is not a kernel-checked replacement for the old conditional assembly.

## 2. Interface decomposition

Proposed module names below are design names, not existing declarations. Keep the low-level records for actual intrinsic owners, physical site identity, directed endpoints, local angle, raw atoms and shared twins. Do not use endpoint-coordinate equality as a substitute for whole-arc identity. Use the actual owner cycle to prove order and cancellation.

### Layer A — geometric providers (reuse and extend)

Reuse cut extraction, skeleton construction, two-bad-from-infinite and straight-terminal providers. Reuse finiteResidual_v4, the R5 retained arcs, true first-exit angles, orientation signs and raw-atom endpoint cancellation. Split CertifiedCoverageArcs into:
1. actual arc/angle provenance not containing GeneratorPlan, listed model, cover or pairing enumeration;
2. finite exterior first return with actual relative isometry words and at least one positive cross pair;
3. all-pass synchronization, including through occurrences, added cuts, genuine-pass trace and whole internal twins.

Prove the analytic Connected theorem and synchronization with explicit dependency direction: finite residual -> true retained arcs -> full Connected -> finite all-pass synchronization. Exterior Connected/first return already has its separate residual-free supply. Do not use synchronized rank or the exterior contradiction to construct synchronization.

The main certificate should include finite physical exterior occurrences, their side and polygon, successor, positive lengths, matching involution and actual endpoint transport, plus the synchronized corner multigraph (edge IDs retained, not collapsed simple adjacency), its charge and degree identities. It is a certificate of the geometry, not a candidate model.

### Layer B — surface and group interface

Separate geometry from algebra:
- actual capped boundary-annulus surface, orientation character and map to the theta graph;
- exterior regular neighborhood, Euler/boundary formula, and complement genus deficit;
- explicit surface-presentation interface, only the cases used in INTEGRATED-PROOF B/C (disks, one Möbius band plus disks, complementary annulus, and the filled torus);
- relative linear holonomy representation through a free group on two generators and surjectivity.

A useful formalization strategy is to certify a finite ribbon/band decomposition and prove the small required presentation statements by cellular path reduction or van Kampen. This may avoid requiring a general classification API for all topological surfaces, but the link from actual Jordan seam strips to the ribbon surface and each presentation still requires proof. Merely adding a record field with a presentation axiom is not completion.

The algebraic proofs can be developed independently over explicit group words: abelianization into Z x Z, determinant commutator formula in the integral Heisenberg group, and the finite dihedral rotation parity. They do not require a general twisted-cohomology, duality or local-coefficient library. The mixed-infinite exclusion still needs the short endpoint argument of the pinned follow-up.

### Layer C — two projection obstructions

Reuse Zeta affine-of-motion and determinant telescoping from the existing ArcPhase/Projection API where appropriate. The first obstruction uses a totally real cyclotomic field with a linear projection fixing 1 and killing a=3^(1/4). After synchronization there is no geometric parent-chord issue across a pass: use raw atoms, whole twins, and each side's finite sum. The second obstruction is on the glued two-face torus with trivial endpoint holonomy, using an explicit affine potential and the commuting-action fixed-point lemma. Formalize the projected vector transport and the potential, not an assumed cohomological vanishing statement.

The mixed-area Q-ref, reversing multiplier refinements, algebraic norm bound and exact order 12 are unnecessary. Some real cyclotomic algebra remains: do not remove the field/projection lemmas simply because Q-ref is gone.

### Layer D — endgame, without a finite search

Introduce a general finite exterior-occurrence interface, not Fin 12 or Fin 14 candidate tables. A side may have a positive number of intervals; bounds follow from actual geometry. Use separate vertex types for physical boundary vertices, their flags, endpoint equivalence classes, and corner-graph components. The involution on interval occurrences is fixed-point-free; its induced endpoint links form a degree-two multigraph. Prove membership transfer, singleton rule and the three-vertex class rule.

Formalize elementary side-length lemmas once:
- full S side cannot pair to a proper S subinterval; two length-a intervals cannot lie on one length-2 side;
- if all S tips are unsplit, two full S sides cannot be adjacent (sole owner at common tip and opposite-tip exclusion);
- length of two incident intervals at a flat is <= its side length, strict if they are not the whole side;
- opposite full S sides internally paired identify tips of each other side;
- a tip-only tree class of two S tips is impossible by leaf capacity and charge;
- single-cross balance in the free abelian group of endpoint classes;
- cyclic reversed pairing parity: c ≡ r+1 mod 2, from the signs of the cyclic successor and the matching involution.

Prove a corner graph counting API with actual multigraph degrees. Derive trees/unicyclic rank bound and exterior-class saturation, then singleton existence and no two added singleton classes from the pinned analytic proofs. No polygonality or non-grid-angle-cycle proof is necessary.

For six pairs: derive the three possible degree profiles from the baseline and L_S>=5; use the path/cycle bipartite balance lemma and the two branching cases of ROUND-01 §§5,10,12 with ROUND-02 §8 replacing the mixed-area step. Avoid the obsolete wedge/cycle invariant and any numeric LP. For seven pairs: derive all four S tips unsplit, k=D-1 and flat counts (3,1,1,1,1); derive the z=b_T-K_T charge equations. The final theorem follows from ROUND-02 §§3–6 by the number of full S sides, then their forced incidences. Use ordinary logical cases, omega/linarith/nlinarith for count or scalar inequalities as appropriate, and prove the combinatorial lemmas for arbitrary supplied actual diagram. Do not generate all possible permutations, enumerate all covers, or rely on decide/native_decide over pairing models.

## 3. Replacement assembly sketch

The existing theorem statement and public results remain the end targets. A possible interface shape (pseudocode, not typechecked) is:

    cut -> skeleton -> finiteResidual_v4
      -> actualArcProvenance -> exteriorFirstReturn -> synchronize
      -> boundarySurfaceData -> mixedInfiniteExcluded
      -> exteriorPreserving -> genusOne -> twoHalfTurns
      -> endpointRigidity -> excludeSixOrSeven -> False

A future exclude_three_enumeration_free should take only still-unproved geometric/topological providers, with the actual endgame proved in Lean. Preserve the small-k and arbitrary-scale lifting structure of assemble_v5_with_rigidity. Do not describe the new assembly as unconditional while provider arguments remain. Reuse the current implementation when its interface matches; keep legacy finite-check infrastructure available without importing it into the new final proof's dependency chain.

## 4. Implementation order and audit gates

1. Independently formalize the abstract endpoint/length and corner charge endgame. This is the most separable new module and should be checked first under explicit hypotheses; it does not depend on the surface proofs.
2. Formalize the free-group/presentation algebra and parity lemmas; verify the group presentation signs and generating maps.
3. Establish the surface construction, complement/presentation facts and torus potential on actual return data.
4. Connect the existing R2/R4/R5 geometric providers to the synchronized certificate and analytic Connected, keeping all actual incidence provenance.
5. Construct the complete provider chain and assemble the original public theorem. Use the pinned Lean/mathlib/Schoenflies manifest of the existing base; no dependency update without explicit separate decision.

A future verification run should use the existing scripts/check.sh and source forbidden-word scan, inspect transitive Lean.collectAxioms for every imported CurvedDudeney declaration and the final theorem, and check that no computational finite-claim declaration is in the new proof dependency closure. Distinguish ordinary finite counting/permutation sign reasoning from enumerating candidate dissection diagrams. Report the exact pin, actual commands, results and any remaining provider obligations. No build, new Lean source, or CI execution was performed for this plan.

## 5. Sources and status

- [INTEGRATED-PROOF.md](INTEGRATED-PROOF.md): exact non-enumerative dependency route, including presentation compressions.
- [ROUND-02.md](ROUND-02.md): full new paper terminal exclusion.
- [ROUND-01.md](ROUND-01.md): inherited endpoint inventory and six-pair proof with replacement specified in Round 02.
- Pinned [formalization README](https://github.com/tara-sooo/math/blob/8509c389cb7720d36a5f81702d9fdb00ebf4b394/research/dudeney-curved/formalization/README.md) and [RoundFour.lean](https://github.com/tara-sooo/math/blob/8509c389cb7720d36a5f81702d9fdb00ebf4b394/research/dudeney-curved/formalization/CurvedDudeney/RoundFour.lean) were read.
- Pinned [R5 Lean handoff](https://github.com/tara-sooo/math/blob/7c6333b9a859903d23d6d8aa7310a9a4ff391139/research/dudeney-curved/proof-compression/round-05/LEAN-HANDOFF.md) was read.

The integrated paper route uses earlier proven lemmas, not a fresh independent line-by-line reproof of them. Substantial geometric and surface formalization remains. No preexisting Lean branch, source file or theorem statement is changed by this research.
