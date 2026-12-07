# ε v6 — actual finite algebra and area obstructions

Base 3ddf1c523f5dfb93fac3f038b72909775ff32b9e; common CI 47786159983 successful including the five v5 epsilon modules (115 axiom-audited declarations; 529 first-party proof dependencies). Paper 6fb9fd39fa5b4b1c6ee1a0bc3e0b80bfd7c8121f §§6.2, 7.4. Branch research/dudeney-curved-formalization-v6-epsilon.

## New implementation (awaiting Lean verification)

- SidePaths: actual successor chains, endpoint telescoping, collapsed sides.
- CycleFrames: multiplicity-one cyclic indexing, ordered transport products and frame construction from identity holonomy.
- ActualTangents: actual aligned return endpoints, directed tangents, nonidentity T-T rotation, fixed-space exclusion and exactness.
- FirstDecode: physical-site tags, positive orientation, overlap-twin cancellation, owner cycle closure, affine transport, separated-coordinate witness and exact encoding.
- SecondDecode / SecondWitness: separated signed lengths, closed vectors, potential normalization by face translations, actual pair and side partitions, determinant cancellation and exact second encoding.
- ActualChart: derive aligned directions and tip coefficients from the actual cross pair, fixed polygon geometry and orthogonality (one axis column determines the other).
- Providers: conditional constructions of the two precise RoundFive provider types, and application of the existing two area contradiction theorems.

## Remaining obligations and API proposal

Neither unconditional Epsilon.certifiedFirstArea nor Epsilon.certifiedIdentityArea is established. The conditional provider hypotheses are substantive remaining proof obligations, not additional axioms. No shared definition, dependency pin or other role branch is modified.

- Gamma: `ExteriorSidePaths E` requires the complete successor chain of each actual sideOrder including its end at the next tip (T order 0,1,2; S negative order 3,6,5,4); `RawExteriorGeometry paths` requires each actual displacement to equal length times the fixed directed unit tangent, plus the seven actual tip coordinates in the original polygons.
- Gamma / physical boundary construction: `FirstBoundaryInventory H` requires exact intrinsic owner walks and nonfixed internal overlap representatives, with permutations of physical-site tag edges in both placements. This is a combinatorial multiplicity assertion, not a separated-coordinate area equality. Derive it from actual owner successor cycles and overlap involution.
- Delta: `EndpointCircuitSupply H` requires `OnceAround Q.classOf (endpointSuccessor E)` with mutually inverse index and vertex on each class, together with ordered transport product equal to a conjugate of H.linear (B.boundaryWord q), and inverse mate returns. The current circuitExact only specifies vertex coverage, not one traversal; the return-word product must also be tied to the actual aligned transport gauge. A concrete API should express those equations, preferably deriving the indexing from the actual successor permutation. Do not substitute coverage or an arbitrary chart for these obligations.

Both obstructions have a common pattern: finite field-linear feasibility, separated right-hand side, then quadratic determinant cancellation. The first cancellation uses affine translations telescoping per owner and reflection-aware orientation; the second uses linear frames and exactness, followed by independent face translation telescoping. A shared generic determinant cancellation lemma could reduce duplication, but the hypotheses and the two exact encodings are not interchangeable.

## CI

Dedicated workflow builds all new proof modules and both transitive audits. The initial run 47799266466 reached successful pin/policy checks and was superseded. New code compilation and audit success are pending; the successful common baseline is not a verification of these additions.

Full implementation checkpoint: `45c7283541bcdfc8e805c06d827dec5881230ed4`. All ten new Lean source/audit files were read back from that commit; source token scan found no forbidden placeholders. Full dedicated CI: https://github.com/tara-sooo/math/actions/runs/47802216018 (verification pending at checkpoint).

## CI repair 1

Run 47802216018/job 146571063693 completed failure: pins/policy, all five v5 modules, early pair audit, and new SidePaths passed. CycleFrames failed three goals because simplification unfolded occurrence indices before rewriting mate_firstOccurrence. FirstDecode failed two unused simp arguments and four orientation goals because simp_all unfolded the orientedForward equation into a Boolean conditional. Keep the equation intact and rewrite before case simplification. Providers had a wrong RoundFive import path. Fixed those diagnostics without changing theorem statements or shared APIs. Later modules were blocked; new compilation and full audits pending.

Repair source commit: `6f7df4e4c016872447459312588021d8d0fd0098` (all three Lean files remotely read back). Repair CI: https://github.com/tara-sooo/math/actions/runs/47808843535 (job 146593705384), in progress at checkpoint; full audits not yet validated.
