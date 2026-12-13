# Direct integration: rank-free exterior obstruction and finite ribbon route

Date: 2026-12-13 JST. Base: a937b5d5ec33118301af39b09884337a0bdada81.
Branch: research/dudeney-curved-direct-integration.
This is a partial result, NOT an unconditional proof of Three -> False.

## 1. Scope and source audit

All the following branch heads were obtained via the remote GitHub API. Comparisons and selected proof bodies/types were inspected; this is not an exhaustive transitive-axiom audit of every declaration in all branches. The last column records push CI at the indicated head, not a claim that all the branch's mathematics was tested. Paper-only branches' generic Lean build failure does not falsify their paper proofs.

| Branch | Head | Push CI |
|---|---|---|
| research/dudeney-curved-direct-lean | a937b5d5ec33118301af39b09884337a0bdada81 | 49048536481 success; build and axiom logs inspected |
| research/dudeney-curved-direct-shortening | 9b6065aff58854e13cf928b84afca556cf1d1ceb | 48749558120,48746267085 failure |
| research/dudeney-curved-enumeration-free-independent | 6fb9fd39fa5b4b1c6ee1a0bc3e0b80bfd7c8121f | 48715401294,47702865055 failure |
| research/dudeney-curved-formalization-completion | e4f8315fff009b5274ce22999d3daae6f882e683 | 48711294223 failure |
| research/dudeney-curved-formalization-v6-alpha | 3caabf827e1e04f15e6baa4f81aad5f916d80e97 | no head push run found; earlier 47806226666 partial build |
| research/dudeney-curved-formalization-v6-beta | e796c9661c520ead6dbe6f5d4e4eb8eddba6f5b9 | 47803518359 failure |
| research/dudeney-curved-formalization-v6-gamma | 5a8d30898e1bb98d97ec8518d45130ad7d31ed80 | no head push run found |
| research/dudeney-curved-formalization-v6-delta | 30bac90c0c3a06ef2ed9f1d7e5a87b1945e57ca8 | 47805084384 success |
| research/dudeney-curved-formalization-v6-epsilon | 650545a3f9c693ba49ef78b76ca871fbb509d1ff | no head push run found |
| research/dudeney-curved-formalization-v6-zeta | 82c5c14c77f892183486a17e8ce9af5515fa7774 | no head push run found |
| research/dudeney-curved-formalization-v6-eta | 3cda531dc0a0c2776974e707054a53e3171ad85f | no head push run found |
| audit/dudeney-curved-independent-2026-12-05 | ee2d73d24411b318b507774f99209a5437d0f015 | 47630048055,47608665853 failure |
| research/dudeney-curved-generalization | f7e66a300a38ffb1a2acf980a3a45d7296ab4325 | 47287349070 failure |
| research/curved-polygonal-dissection-equivalence | 1255db9df8f8c5f0f6aede086ed75a6dce41b1ea | 49065223716 failure |
| research/curved-polygonal-dissection-counterexample | 71b4d5525b0e4482a265cac1f7baecab753cfa2e | 48986505741 failure |

### Declaration-level findings

- Statement.lean: unchanged. The Jordan curve, arbitrary isometries (including reflections), exact covers and disjoint interiors remain the input. No zero-area, finite-length, tangent or polygonal boundary hypothesis is added.
- Alpha.certifiedCutExtraction_of_sectors still takes LocalSectorConstruction (actual sector families for every owner at every sufficiently small radius). The v6 Alpha actual flag link connectivity is unoriented; does not itself supply the positive cyclic order and coherent angles. ActualAngle/FlagCycle are useful upstream, but not a completed unconditional extraction.
- Direct.Carrier.returns_of_incidence takes J : IncidenceGeometry I; constructs skeleton and exterior returns. The pairing is 6 or 7, cuts <=2, triangle intervals 6..8, square intervals >=5. The proof does not require complement Euler data or residual whole-arc synchronization.
- Direct.Carrier.StripArcs.Class/locate/keeps_ends/retained and CylinderSpace.component_iff construct finite classes and characterize connected components. They do not construct a rank or ribbon boundary. StripArcs.classification is conditional on supplied rank, Cells and rank-zero angle.
- Direct.DiskCount.Cells.level_balance and Cells.euler are already finite incidence arithmetic. Cells.rank asserts V_T+V_S+rank=1+E_T+E_S+rectangles. PhysicalRows.Geometry additionally demands retained and rank-zero angle. DiskCount.alternatives needs angle only when rank=0; the exceptional case is discharged conditionally by DiskClassification.no_exception.
- v6 Beta finite residual work is deliberately not on the proposed critical path. v6 Gamma certifiedSevenRigidity uses ActualFiniteInstance, not raw Three. v6 Delta coherent_uniform_bridge_zero uses synchronized E and hypotheses of horizontal/line/bridge relations. v6 Epsilon certifiedFirstArea_of_geometry and certifiedIdentityArea_of_geometry require RawExteriorGeometry / EndpointCircuitSupply; ActualTangents.exactness_of_actual_circuit is similarly conditional. v6 Zeta identity_angle_residue assumes identity holonomy in its actual object; mixed_exact_actual is not an unconditional source of mixed classification. v6 Eta StraightCorners and twoBad lemmas concern the older residual path. These are reuse candidates, not imported as axioms or automatically merged.
- Independent audit FOLLOWUP-08 actual polygonality: depends on previously synchronized structure and genus-one, two-half-turn saturation. It is a possible terminal reduction only after those prerequisites, not a shortcut from arbitrary Three. Generalization/equivalence/counterexample manuscripts were compared; the counterexample branch gives a paper construction of a three-curved/four-polygonal gap for general simple polygons. No universal same-piece polygonal replacement is available as a premise. This is not a counterexample to Dudeney.
- RoundFour.assemble_v5 still assumes the older seven inputs. The direct replacement needs only the three-piece contradiction. Eta.upper, Alpha.smallExclusion, assemble_arbitrary and Eta.smallScaleRigidity can be reused as in the new conditional assembly.

## 2. New paper lemma: endpoint incidence, without matrix rank

Let E be a finite set of paired interval labels, m=|E|. Each label has two occurrences on the n polygon sides. Let G_s be the side multigraph: vertices are sides, edges are labels, including loops and parallel edges. Let d be its number of components including isolated vertices.

Let Gamma be the connected endpoint multigraph with edge set E and c vertices (endpoint classes). The intervals in each individual side give a walk in Gamma. Identify all tip classes of each cap together, taking transitive closure when classes overlap. Suppose b vertices are lost in these identifications; then Gamma' has c-b vertices, is still connected and all side walks are closed.

Choose a spanning forest F of G_s, so |F|=n-d. Its nonempty edge subsets have a vertex of degree 1, and its labels are not loops. Claim: Gamma' minus F is connected.

If not, take a nontrivial vertex cut U of Gamma' minus F. All edges crossing U in Gamma' lie in F. Their set L is nonempty since Gamma' was connected. Since L is a nonempty forest, a side s is incident to exactly one label in L. That label has exactly one occurrence on side s, since it is not a loop of G_s. Hence the closed side walk s crosses U exactly once. But every closed walk crosses a cut an even number of times: each crossing toggles membership in U and the final membership equals the initial membership. Contradiction.

A connected graph on c-b vertices has at least c-b-1 edges (grow a reached set, adding a fresh vertex and a fresh edge at each step). The remaining graph has m-n+d edges. Therefore

    n - d <= m - c + 1 + b.

This recovers R04's endpoint incidence inequality without ranks of signed incidence matrices, rational linear algebra, or mod-2 vector spaces. It even applies to either endpoint matching orientation, provided the actual endpoint multigraph and closed side walks exist. The edge-label formulation retains parallel edges and loops. This does NOT show that the mixed-holonomy case satisfies the preserving-case endpoint class bound.

For the R04 regime n=7, c=m-2, triangle tips all in Y and square tips in at most two classes, so b<=1. Thus 7-d<=4 and d>=3. The remaining positive-support terminal contradiction of R04 must still be connected to the actual exterior data. This result is not a classification of the 6/7 regimes and does not presume their hypotheses from Three.

Lean source: Direct/Integration.lean. crossing_parity and closed_walk_even prove the Boolean walk parity; no_cut_supported_on_forest and forest_deletion_connected prove cut deletion; connected_card_bound proves the graph cardinality bound; endpoint_incidence_bound combines them. The actual forest choice, endpoint quotient, and equality of walk occurrences and incident cut labels are still required. The leaf/parity hypotheses are graph facts, not proofs of geometric supply.

## 3. Proposed replacement for complement surfaces

Use the existing finite physical two-cut graphs at the two levels, and subdivide each only at the ends of deleted exterior-return strips and any needed already finite marked points. Use one vertical connector for each remaining owner rectangle, joining an interior point of its two horizontal arcs (subdivision adds one vertex and one edge together). Cap gaps can be attached along their existing arcs without altering components or Euler counts.

On paper the corresponding finite graph H is a spine model, with V=V_T+V_S, E=E_T+E_S+r after accounting for harmless subdivisions, where r is the number of residual rectangles. Its connected components should correspond to StripArcs.Class by the following finite incidence argument: each remaining rectangle connects its two horizontal arcs, each physical graph edge is a connected horizontal arc, and intersection at a level joins precisely the represented sites. Both directions require proof that the selected physical arcs and connectors cover the existing relation. No claim of an actual deformation retraction of an arbitrary cylinder space is needed for graph rank. Define rank for each nonempty connected component by E+1-V; its nonnegativity and exact Cells.rank follow from the connected graph cardinality lemma. The existing local degree identities then give

    b_row + split + 2 = t+s+k+2*rank.

This is sufficient for the Euler arithmetic, without topological Euler characteristic machinery. The actual finite physical graph, degree and arc identification still need implementation and proof. Do not replace these obligations by an assumed Cells object and call the task finished.

The remaining information is the finite *signed ribbon structure*: vertex cyclic orders, incidence of the two sides of each physical arc, and the orientation signs of connectors. These must be derived from the actual local Jordan configuration and the isometries. Its boundary cycles should correspond exactly to exterior endpoint cycles, by following the two sides of each residual rectangle and each cap gap. This correspondence is indispensable: an abstract graph or a mere connected-component quotient does not fix its boundary cycles.

Abstract combinatorial reduction: choose a spanning tree in a connected signed ribbon graph. Choose the local orientation at each vertex along the tree so all its tree bands are untwisted. Contract a tree edge by deleting its two half-edges and splicing the two vertex cyclic orders; this preserves boundary circuits by deleting the traversals of the sides of that band. Edge word labels may be conjugated by transport along the tree (a change of basepoint); tree edges then have identity labels. Inductively contract all tree edges.
- Rank 0: one cyclic vertex, no remaining edge, one boundary circuit, trivial word.
- Rank 1: one vertex and one band. Untwisted: two boundary circuits carrying the core word and its inverse (with chosen coherent orientation, up to basepoint conjugation). Twisted: one circuit carrying the square of the reversing core word.
This is the usual signed ribbon contraction, stated here as a finite flag algorithm. It avoids a classification theorem for arbitrary topological surfaces. Formalization of the actual ribbon supply, the cycle tracing and word preservation is not done.

For rank 0, get the disk angle congruence directly from the trivial boundary word plus the exterior-angle transport formula (triangle pi/3, square pi/2, flat pi). In units pi/6 it is

    2t - 3s + 6(ft-fs) = 0 (mod 12).

Thus the existing DiskCount interface does not require the full real-turn theorem for every component. The angle formula for actual boundary flags must still be proven, including orientation. Do not infer it solely from rank.

After the existing rank<=1 classification and exceptional-case exclusion, count boundary components using the rank-zero/one ribbon analysis. Word generation must be established from the finite connected physical levels: a loop traversing one owner up and another down generates the owner graph F2; one must express these loops as paths in the exterior strips and complement graphs, with the correct boundary identifications. This is a separate actual connectivity/word rewriting obligation, not a consequence of an arbitrary chosen ribbon graph.

## 4. Algebraic reduction and implementation status

R02 replaces the affine bundle/area over surfaces by finite lifts of motions
g(p)=Ap+t, delta=det A:
g_hat(p,z)=(g(p), delta*z+[t,Ap]+c).
The word and boundary cancellation identities are finite. Use the disk/annulus/twisted-band word relations rather than a global area form. Still need actual word supply, orientation and the telescoping identities in Lean.

R03: the Hermitian quotient has dimension 2 in the relevant regime. Its minors yield P^2=h Q^2 with P,Q rational and h irrational, and another minor -h X^2/2=0 with h>0. The new radical_scalar and radical_kernel_pair prove the scalar eliminations. They do not construct the quotient or prove the minors vanish. The remaining R03 argument supplies the integer invariant D and |D|>=8. Direct.SmallNorm.lowerBound already proves the purely arithmetic bound given its integer equation, not the equation's geometric origin.

R04 ordered-skew parallel gap: if a>0 and x,y>=0 and the signed quantities a+2x and a+2y sum to 0, the signs differ and x=y. New parallel_gap implements this numerical implication; the derivation from the actual skew form remains. Direct.ShortEndpoint contains useful local endpoint constraints, but not the full common positive-support terminal theorem.

The abstract rank-free incidence proof is independent of the Hermitian calculation. No general surface Euler theorem or finite synchronization is required in it.

## 5. Dependency ledger and completion boundary

Removed from the proposed critical path: global residual finite-set construction, synchronization of all boundary arcs, exhaustive internal orbit finiteness, general surface classification/Euler machinery, affine area bundles, and the R04 signed-matrix rank proof. These are proof-route removals, not assertions that all replacement bridges have been formalized. In particular the new graph approach does NOT remove the need for actual local topology, orientation, boundary words, or the small-genus exterior argument used in R03 where applicable.

Remaining substantive mathematical obligations, in dependency order:
1. Actual local sector construction or a proven weaker incidence/turning interface from arbitrary Jordan pieces.
2. Actual finite graph model for StripArcs, degree counts, signed cyclic orders, boundary cycle correspondence, rank-zero angle. This should jointly supply Cells and angle rather than assume them.
3. Word generation and disk/annulus/twisted-band identities in the actual system; finite affine-area algebra, Hermitian quotient, integer equation and norm link.
4. Actual side walks/forest specialization of the new inequality and R04's remaining common positive-support endpoint contradiction. No bulk merging of unrelated synchronized providers.
5. Compose Three -> False. Then new minimum_of_three and arbitrary_minimum_of_three use the existing lower bound for k<3, 4-piece construction and scale rigidity. These are conditional on Three -> False; not unconditional final theorems.

## 6. Verification and provenance

The base's fixed fast CI run 49048536481 / job 150871745138 passed build and transitive axiom audit, including CylinderSpace.component_iff and the conditional StripArcs.classification. Allowed standard axioms: propext, Classical.choice, Quot.sound. This is evidence about the base, not about new declarations.

No local Lean/lake executable available in the session. New proof scripts committed, not claimed compiled. Integration.lean has no intentional sorry/admit/custom axiom/native_decide. The new branch is included in existing .github/workflows/dudeney-fast-ci.yml and the existing audit step. Fixed environment and problem statement unmodified. Initial CI runs 49091126394,49091407669 were canceled by superseding pushes; latest observed source commit a68b5cdd8128a690069b049758193c23b24d3335, run 49091427412 was in progress at report writing. Until a successful build and axiom audit are observed, the status of all new Lean declarations is unverified. Do not conflate source, mathematical argument, compilation and audit.

Source and report saved only to the new integration branch. No context repository update. No unconditional Three -> False, MinimumFour or ArbitraryScaleMinimumFour has been proved in this session.
