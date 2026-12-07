# δ v6 — actual finite ribbon, boundary words and holonomy

## Provenance and scope

- Fixed v6 start: `3ddf1c523f5dfb93fac3f038b72909775ff32b9e` (common CI 47786159983, job 146516779375).
- Dedicated branch: `research/dudeney-curved-formalization-v6-delta`.
- Paper: `6fb9fd39fa5b4b1c6ee1a0bc3e0b80bfd7c8121f/research/dudeney-curved/enumeration-free-independent`, especially §§5–7.5, AUDIT.md and LEAN-PLAN.md.
- Reuse v5's StripCore, Ribbon, CornerTransport and MotionWords; v5 verified run 47753278672. The v6 start already contains these modules, which are not edited.
- Shared API and other role files remain unchanged. New modules accept the real shared synchronized incidence/exterior/corner data, not a listed candidate diagram.
- No `sorry`, `admit`, extra axioms, `native_decide`, or model enumeration introduced.

## New Lean work

Status: source implemented and read back from GitHub; BoundaryOrbits, NBoundary and ReturnTransport have successfully built in the dedicated CI (47803310763, 47803724828). CoherentCircuits had remaining elaboration errors, repaired in dfb4b2eabfc9d669b7a31ea36807d5dc22f3555c and 7d12b9d9dca76c63ea13a14366b2c4b816740e13. Final build and transitive audit are not yet confirmed.

| Module | Principal results |
|---|---|
| BoundaryOrbits | `boundary_reverse_step`, `boundary_reverse_distinct`, `boundary_two_orbits`, `boundary_orbits_disjoint`: two fixed-point-free involutions, paired opposite directed orbits; `ribbonCircuit_reverse_distinct` on all actual flags, including the invisible closed occurrence components; `exteriorFlagPath_exact` on compressed exterior flag components and actual endpoint classes. |
| NBoundary | `NGenerator`, `NWord`, `nBandLetter_mate`, `cross_band_exists`, `coherentPerm_exact`, `nBoundaryAb_product`: reference-contracted two-cap graph's own free group, signed band letters, exact coherent endpoint cycles, product identity in its own Abelianization. |
| ReturnTransport | `returnWord_mate`, `alignedReturnWord_exact`, `nEvaluation_letter`, `nCircuit_motion`: reversal of actual path words, common cross-band gauge and aligned linear map, evaluation from N's free group to the ambient two-generator group, ordered actual motion products. |
| CoherentCircuits | `boundaryPeriod`, `boundaryList_exact`, `boundaryIndex_next`, `coherentCircuit_exact`, `coherentNWord_product_ab`, `freeGroup_ab_one_image`: least positive actual return period, exact one-lap list, ordered words with intrinsic abelianization cancellation, commuting-image factorization. |
| HolonomyReduction | `commuting_boundary_pair`, `freeGroup_integer_line`, `coherentHeis_pair`, `coherent_uniform_bridge_zero`: intrinsic abelianization identity implies cancellation of the two exceptional Heisenberg images when the other boundary words are trivial and the generator images lie on an integer line. The inverse annular conjugacy and off-line character are explicit inputs, not supplied by this result. |

The generator index is the subtype of physical band IDs other than the band of the chosen cross reference. nGenerator_card and nGeneratorIndex give the cardinality m-1 and reindexing by shared Fin(m-1), verified by run 47802887559. Each pair has a Boolean orientation in E.pairCount; the mate uses the inverse letter. Contracted reference band letters equal 1. When reverseEnds is true for all i, the actual coherent boundary permutation is next ∘ mate. The set of its start flags is partitioned by actualEndpointQuotient. Thus every generator appears once with each sign in all coherent boundary words; multiplying their abelianizations gives 1 in Abelianization (NWord E a), independently of the ambient F2. The ordered list uses the least positive return period; no search over dissections is involved.

For actual return motions use capWord 1 at the source and returnWord of the reference cross at the target. The closed return word is (capWord destination)^(-1) * returnWord i * capWord source. The aligned isometry uses the inverse reference cross at the target. The placement gauges in MotionWords cancel exactly, yielding the actual aligned motion as the linear image of this word. Reversing the mate reverses the word. The ordered boundary product uses reversed list multiplication (rightmost map first).

In the uniform-sign argument, a nonzero integer character annihilating the N generators makes their Heisenberg images commute. The range subgroup is commutative, so the N abelianization identity descends to its Heisenberg image without replacing it by ambient wordAb. Disk boundary words equal to 1 reduce this product to the two exceptional words. If the inverse annular conjugacy and off-line bridge character are proved, StripCore.uniform_bridge_zero applies. This still requires the geometric strip generation and character hypotheses.

## Provider status

| Exact provider | Complete? | Remaining core obligations |
|---|---|---|
| Delta.certifiedStripWords : CertifiedStripWords | No | treeBoundary, actual complement chains, block counts and word relations, exact identification of coherent/possibly twisted N circuits with full boundary data, boundary generation, angular holonomy/nonidentity support |
| Delta.certifiedRegimeSplit : CertifiedRegimeSplit | No | actual determinant/flag law and alignment convention, classification of 2-generator O(2) subgroup, rational coefficients and finite-angle constraints |
| Delta.certifiedHalfTurns : CertifiedHalfTurns | No | nonidentity annulus construction (v5 uses it as input), orientation-sensitive annulus conjugacy, generation/off-line character, mixed-sign and order constraints, angle bracket |

No provider is declared from a stronger unproved local certificate. The existing v5 middle_exceptional_pair and middle_annulus_count are conditional on HolonomyData, especially nonidentityAnnulus.

## Exact remaining finite geometry and interface proposals

1. Local vertex disk: on RibbonFlag S.diagram define intrinsicTurn sending (e,true) to (next e,false) in the same placement, and (e,false) to (next.symm e,true). Show it stays at flagSite. Prove the actual local connectivity statement
   ```lean
   ∀ f g : RibbonFlag S.diagram, flagSite S f = flagSite S g →
     Relation.ReflTransGen
       (fun f g => intrinsicTurn S f = g ∨ ribbonSwitch E f = g) f g
   ```
   from S.sector, S.actualAngle, S.allOwners, wholeTwin and actual local germ adjacency. Distinguish every corner edge ID (including parallel edges). Local link connectivity is stronger than angle sum alone. Once established, contract a leaf corner band and splice the two vertex boundary permutations; a tree has a single unoriented boundary. For rank-one retain the last cycle and its twist. Need show all local disks have the required connected boundary, not merely the flags projecting to the same site.

2. Complement chains: connect the corner-neighborhood boundaries across every internal middle band, including closed occurrence paths. Prove these blocks have degree at most 2 and each chain touches N, by the actual incidence/connectedness. A rank-zero visible corner tree contributes one disk; paths/cycles with their two possible endpoint identifications contribute annulus or Möbius. The number of trees is already C.treeCount: diskCount+4=m. Once each actual boundary is assigned to a block of the stated kind and every disk, annulus and Möbius has respectively 1,2,1 boundary classes, shared strip_relation gives c+4=m+2A+B. None of these classification/counting fields is assumed as a new axiom. The complete construction remains open.

3. Bridge/core and generation: glue finite band-and-disk presentations by choosing a spanning forest, contract the tree paths, and read the actual loop edge words. Disk boundary equals 1, annulus identifies oriented boundaries by bridge conjugation with exponent determined by the twist, and Möbius identifies boundary with the square of a reversing core. Establish generation in ambient F2 through the actual owner-edge projection. Provide an explicit evaluation from NWord and lift of every actual shared boundary word to it. The present N evaluation construction gives the local band letter identity; the shared StripWords.boundaryInN/generation/diskWord/annulusWord/mobiusWord fields still require the complement attachment proof.

4. Orientation convention to check during integration: E.globalStartBit fixes source positive and target negative in original placements, whereas HolonomyData.returnExact uses inverse cross alignment of target. If the aligning cross is reversing, the target cap's physical orientation is reversed. The relation between aligned determinant +1 and raw E.reverseEnds=true must therefore account for cap reversal. A candidate local API:
   ```lean
   capFlip : Placement → Bool
   ∀ i, (E.reverseEnds i != capFlip (E.leaf i).val.1
     != capFlip (E.leaf (E.mate i)).val.1) = true
   ```
   under aligned orientation preservation, with coherent successor defined using next or next.symm and the corresponding flag bit/vertex reindexing. Derive the law from S.motionForward and S.overlapForward. This is an integration proposal, not a proved assertion about the current API. Do not silently take the aligning cross to have determinant +1. The existing coherentPerm_exact explicitly requires the original E.reverseEnds=true; generalization or a normalized ExteriorData construction is still needed if the implication fails.

5. Epsilon transport: alignedReturnWord_exact and nCircuit_motion give the per-band and ordered product inputs. CoherentCircuits.alignedMotion_vertex identifies the full aligned isometry on actual paired endpoint coordinates, and coherentFrame_step supplies cyclic prefix frame compatibility (including wraparound) from the identity of the actual coherent word. A final shared VectorFrames construction still requires coherent-orientation normalization and reindexing, identification with StripWords.boundaryWord, and compatibility for both endpoint directions. Zeta: coherentNWord_product_ab and coherentHeis_pair provide the intrinsic cancellation and uniform-sign algebra; no complete regime/half-turn provider yet.

## Dedicated CI

Workflow .github/workflows/dudeney-curved-v6-delta.yml runs fixed-pin and v6 snapshot verification, builds the final new module HolonomyReduction (imports the other four), and checks transitive axioms of all imported first-party declarations using Lean.collectAxioms. Expected only propext, Classical.choice, Quot.sound. It checks that the principal new declarations actually occur in the environment. The cache is keyed by the exact unchanged v6 base and populated before any new module is built; it does not cache the new proofs.

- Run 47798665027, job 146558784146: fixed input/snapshot checks succeeded; v5 StripCore, Ribbon, CornerTransport, MotionWords all built in v6. BoundaryOrbits failed (missing included section hypotheses hr/hs, Boolean contradiction, induction over nonvariable endpoint).
- Commit 603654be919ea04b8172720865473e232c088898 repairs these logged errors. Further commits add coherent circuits, intrinsic Heisenberg reduction, and the two-orbit correspondence.
- Run 47800393461: parser rejected scoped include after a doc comment; commit 9676c1bd58fc16647de6c5a2465f888034c47773 uses explicit hypothesis binders.
- Run 47800538226: unchanged v6 base built (8850 jobs), saved cache with exact base key; the old parser error persisted in that earlier snapshot.
- Run 47802070152: restored base cache and built unchanged v6 target; BoundaryOrbits failed at two remaining relation/involution inference steps. Repair 83bc880ceeb4ed2a0695022ff939d90f068c91b9.
- Run 47802465479/job 146571788628: BoundaryOrbits built; NBoundary failed at three mate/dependent induction steps and prod_bool namespace. Repairs 5ab23e2d9aef1ed9ad116b5b477ffa9a10c79c5a and 73805f5b9b0a1bbb569e997e6a86cd18ca30dd05. Run 47802887559/job 146573240002 built BoundaryOrbits and NBoundary, then failed only at the source identity inverse in ReturnTransport. Commit 090c296a340a5267c5edfaeeb177ea7b62bd4cb3 adds motionUnit_symm to the simplification. Run 47803310763/job 146574677170 built all three modules; CoherentCircuits failed at reverse-list rewrite and commutator membership coercion. Repair dfb4b2eabfc9d669b7a31ea36807d5dc22f3555c. Run 47803724828/job 146576095999 confirmed those three builds and narrowed CoherentCircuits errors to Function.comp normalization and bracket instance; repair 7d12b9d9dca76c63ea13a14366b2c4b816740e13 uses Function.comp_apply and the explicit commutator product. Run 47804239919/job 146577888439 confirmed the commutator proof and left a definitional composition equality. Repair a04791050b016087fc5a12ae265eaedd15b85ccf adds rfl after the list simplification. Latest run 47804631818 triggered. Final code snapshot and audit still require a green CI.
