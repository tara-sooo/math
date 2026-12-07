# δ v5 — finite strips, boundary words, free group and holonomy

Date: 2026-12-07 JST. Fixed common base: `1c62850814f7c3e4ee95d5e7e7353588159b62f1`. Working branch: `research/dudeney-curved-formalization-v5-delta`. Paper: `6fb9fd39fa5b4b1c6ee1a0bc3e0b80bfd7c8121f`, enumeration-free-independent, especially §§5, 6, 7.5; see COMPRESSED-PROOF.md, AUDIT.md, LEAN-PLAN.md and common docs/ROLES.md. Earlier δ branches (including r2-delta), Delta.Alternating, RoundTwoTags, the common EnumerationFree API, and Gamma's motion lemmas were consulted. No existing research branch, shared definition, package pin or other role file is modified.

## Implementation checkpoint

Code commit: `71976d28a13541cf1b142b97cb1659cdce655176`. Four modules under CurvedDudeney/Delta/EnumerationFree, dependency order:

| Module | Implemented proof terms / constructions | Boundary of the result |
|---|---|---|
| StripCore | FiniteRelationClasses, finiteRelationClasses, symmetric_path; actualEndpointQuotient, actualEndpoint_partner; wordAb_conjugate, same_direction_boundary_zero, heis_conjugate_inverse_obstruction, uniform_bridge_zero, wordAb_abelian_image, wordAb_zero_abelian_image, heis_commute_of_integer_line, uniform_bridge_identity; middle_annulus_count, unique_annular_block, annular_boundary_pair, middle_exceptional_pair | The last results explicitly assume supplied HolonomyData, notably nonidentityAnnulus; they do not themselves prove its existence or rotation order. |
| Ribbon | finite permutation periodicity/path equivalence, actual flags, internal/exterior switch and involution, cross and circuit permutations, certifiedRibbonIncidence | Directed circuit classes; the reversal quotient and identification of the unoriented boundary circles with endpoint classes are still needed. |
| CornerTransport | Actual flag sites, congruence/overlap component transport along the whole alternating paths, endpoint_partner_component, endpointPath_component, endpointClassCorner_exact, endpointClasses_of_treeBoundary | The remaining treeBoundary input is an actual tree-component boundary uniqueness/existence theorem, not proved here. |
| MotionWords | matrix linear part of an actual isometry, motionUnit and composition, inverse, orthogonality, determinant; relativeLinear via FreeGroup.lift, owner equality, placement gauge for every path prefix, determinant homomorphism/sign, returnWord_gauge and aligned_owner_word | Actual cross alignment selection, aligned return words, endpointRotation, angleBracket and nonidentityAnnulus still need assembly. |

StripCore is kernel-compiled in run 47745135128; the other modules remain source-level implementations pending the repair CI. Finite quotients are over actual finite incidence data, not an enumeration of candidate dissections. The free-group and Heisenberg results do not use numerical searches. No forbidden proof escape was authored.

## Provider status (common ROLES.md)

* CertifiedStripWords: incomplete. Ribbon construction, exact endpoint quotient and its corner map, and linear-image/gauge algebra implemented. Need treeBoundary, actual strip/complement construction and counting, word relations/generation, and endpoint angle/annulus results.
* CertifiedRegimeSplit: incomplete. Need rotation/reflection classification and rational direction restrictions tied to actual aligned return motions; then construct the three cases of the common RegimeSplit.
* CertifiedHalfTurns: incomplete. Given HolonomyData and the middle count, the exceptional pair and unique annulus/no Möbius conclusions are implemented. Need actual oriented boundary cancellation, bridge sign, mixed-sign commutator restriction and exclusion of other rotation orders; connect to angle congruence and HalfTurnData.

Inputs from other roles are ordinary explicit parameters (D, I, F, W, S, E, C, and where necessary Q, B, H), not new axioms. Do not mark a conditional lemma as a discharged provider.

## Mathematical interface proposal (not a shared API edit)

The paper's uniform-sign argument in §7.5 needs vanishing of the coherent oriented boundary sum in **the abelianization of N itself**, not merely its pushforward to the ambient F2. In the current interface, StripWords.evenAbelian and PreservingData.orientedAbelian are ambient wordAb equations. The Heisenberg central coordinate is not determined by ambient wordAb; for example the commutator of the two ambient generators has zero ambient abelianization but nonzero central coordinate. A sufficient local refinement is a lift of coherent boundary words to FreeGroup (Fin (E.m-1)), evaluation via FreeGroup.lift B.Nloop, and vanishing of the sum of their exponent vectors at every generator. Derive these from the actual two-sided traversals of the N bands, rather than add them as assumptions to the final theorem. This allows evaluation in the commuting Heisenberg images of the N loops when their ambient abelianization vectors lie on one integer line.

Likewise StripWords.annulusWord gives an unspecified exponent ±1. For coherently oriented N boundaries the paper needs exponent -1 for an orientation-preserving bridge and +1 for a reversing bridge. Establish that relation with the actual band transport; a Möbius core also needs reversing determinant. The N loops and boundary words must be based using actual paths, and the cross alignment needs to be consistent with their image. These are proof obligations that may be established in a δ-local strengthened record or proposed as shared fields only after the constructive proof is available. No shared API has been changed.

## Remaining order of attack

1. Finish kernel repair of the modules above and run the transitive axiom audit.
2. Prove the tree boundary lemma by leaf removal on actual corner graphs; establish the reversal pairing of directed flag circuits, and account for internal closed paths without discarding invisible rank-one corners.
3. Construct complement chains and prove disk/annulus/Möbius classification, exact count, and boundary class assignment. Extract based N generators, bridges and cores, the disk triviality, annular conjugacy and Möbius square, and generation of F2. Prove coherent cancellation on N's own generators and actual bridge sign.
4. Assemble the linear representation, aligned return matrices and endpoint angle bracket from the actual path words, and establish nonidentityAnnulus (do not assume it in the final construction).
5. Prove the three-case regime split and the full half-turn conclusion, including the integer-character/Heisenberg obstruction and mixed-sign U6 restriction, then integrate the three providers.

## Verification

The unchanged common v5 base passed its dedicated CI (run [47735329058](https://github.com/tara-sooo/math/actions/runs/47735329058), 6677 first-party declarations audited).

New dedicated workflow: .github/workflows/dudeney-curved-v5-delta.yml. It builds MotionWords (transitively all four modules) with the pinned project and runs an independent transitive Lean.collectAxioms audit allowing only propext, Classical.choice and Quot.sound. It checks that new declarations are present. Run [47744080275](https://github.com/tara-sooo/math/actions/runs/47744080275) (job 146381757794): common compilation and pinned-input verification passed; new StripCore failed at deprecated Symmetric API (lines 18, 25, 50) and the natural-number positivity proof (line 122). These errors were addressed by explicit symmetry predicates and the Fin bound a.isLt in commits 74adfe19b9587c1ba5ddc57bc3598d2159722ad3 and 533d22278b76c9a35a2f2b358aca4a7cb6717337. The audit did not run to completion on that attempt. Run [47745135128](https://github.com/tara-sooo/math/actions/runs/47745135128) (latest-attempt job [146396112940](https://github.com/tara-sooo/math/actions/runs/47745135128/job/146396112940)) finished at 13:30 JST on 2026-12-07. Actual log: V5_PINNED_INPUTS_OK; StripCore built (8837/8840), including the new FreeGroup and Heisenberg lemmas. Ribbon failed at line 116 (unnecessary tactic sequencing) and lines 142–143 (no Fintype RibbonFlag instance). Commit f4aea25fadc13f82f05cf5a94d7810b3d83fa96e repairs both: destructure the product directly and supply Fintype Placement locally by equivalence with Bool; no mathematical statement or shared definition changed. Ribbon blob e8bb21c067f15c3b9ff3cc02a8832d5ef79d58e7 was read back byte-for-byte. [Repair CI 47750651529](https://github.com/tara-sooo/math/actions/runs/47750651529), job 146402453718, finished with V5_PINNED_INPUTS_OK and successful StripCore and Ribbon builds (8837/8840 and 8838/8840). CornerTransport failed only at line 106: rewrite could not see occurrencePath through syncPath and SyncLeaf. Commit 27a52d5f6b4f9ebd5c90053b9fd12a2f57e02f0d explicitly changes the goal to occurrencePath and composes occurrencePath_finish with congrArg Subtype.val (E.mateExact i).symm; verified blob 0ca45ea0da6054aa07a004393430aec44c447a8e. Commit 5743ac6541d6a706ebd99644648670f78969f3fa applies the same direct equality in MotionWords in place of the corresponding rewrite; verified blob 540f65238b2bfba8815d4b0a330f49c7432de7c3. Both changes preserve the original statement and premises. [Latest code CI 47751864793](https://github.com/tara-sooo/math/actions/runs/47751864793) has been triggered; CornerTransport, MotionWords and the full transitive audit remain unverified. Earlier docs-commit dedicated run 47745481910 was cancelled; separate root run 47745481915 failed at the pre-existing RandomPascal/ConeChecker.lean:122:2 type mismatch, unrelated to δ. No audit success is claimed for the complete new code. The GitHub source blobs were fetched back after writing.

To reproduce from the project root:
```sh
lake build +CurvedDudeney.Delta.EnumerationFree.MotionWords
```
See the dedicated workflow for the complete input and axiom checks. The local chat environment has no installed Lean toolchain; GitHub Actions is the execution route.
