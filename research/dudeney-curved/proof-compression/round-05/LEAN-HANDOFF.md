# Round 5 Lean handoff — preserve the checked finite kernel, remove geometric virtual paths

2026-12-05 JST. This is a paper-design handoff, not a compiled Lean patch. The actual shared base was resolved read-only to 5ebbe551a587160317933234378e2ccd1091feb8, epsilon worker to 3e90326cfb7d16c49490e8de6f574481084d7e52. No changes to these branches or any other formalization/generalization branch. The common base's docs/ROLES.md still describes the round-two assembly. Its proof providers are explicit obligations, not proof of the final theorem. Use R4 handoff for the separate infinite-side reduction; this file changes only the finite-side supply/projection contracts.

## 1. Actual files inspected

All paths below relative to research/dudeney-curved/formalization at the pinned common base unless noted.

| File | Blob | Implication for R5 |
|---|---|---|
| README.md | 0471fa7b711162bf42f8160ab6bbfde3e905bbbe | old conditional assembly and pinned toolchain |
| docs/ROLES.md | 3ca7510117f7cdb9337c281f31362ec4dc553768 | exact seven-role ownership |
| docs/EPSILON.md | 27b71b361b7c8587715d164d9ea88c256062a31e | fast checker/hints accepted in reported CI, full closed model evaluation pending at documented checkpoint |
| CurvedDudeney/Finite.lean | 34828228532aaa1030f90efff8e4a23be7bdb627 | RetainedDiagram, Overlap, EdgePath, FiniteWitness, Events and FiniteClaim |
| CurvedDudeney/FiniteGeometry.lean | acdc8c21f3bcb762a8a3ed6befd93cd068611bf1 | FiniteBoundary, RetainedProvenance, GeneratorPlan, CertifiedFiniteWitness, CertifiedCoverage |
| CurvedDudeney/TaggedProjection.lean | 9e54dd35f04e0865a69e12fe317587572e93a9c5 | virtual-step RawToken, RawProjectionData, BundledRewrite, ProjectionProvenance |
| CurvedDudeney/ProjectionAPI.lean | 7b2300c6803bda464a9288bead9afc7696b6f312 | DirectionControl, affine transport, retainedCycle_closed, projection contradiction |
| CurvedDudeney/Delta/Visibility.lean | 6eacb8a728fbd9dd1d331aaed14787066a3b4da9 | rank_visible_of_projection conditional propagation |
| CurvedDudeney/Delta/Pairing.lean | a7b82dd272df0978d26edb5f974b9c615f79ec54 | two slot involutions, complement/reverse bits, actual pairingFromDiagram |
| CurvedDudeney/SharedChecker.lean | 41b303740a09886f3f3f9e81fc2bbf3508435124 | existing finite-check interface |

Epsilon's actual compressed hints and code inspected at its pinned worker SHA, see HINT-ANALYSIS.md. The common-base EPSILON.md records Lean acceptance of general fast checker soundness and the 297 hint validations, not completed universal kernel evaluation. This round does not infer the status of individual later CI jobs or claim a new closed theorem.

## 2. Reuse the existing low-level diagram types

RetainedDiagram in Finite.lean already has edgeCount, owner, endpoint, next permutation, closedCycle, nonzero endpoints, site and placedVertex fields. It does not require that each retained edge is a genuine geometric segment or that its endpoint coordinates prescribe a corner angle. Instantiate it with one edge per FiniteBoundary.arc. Do not change Finite.lean's public Model/Pairing/Admissible/Events/PositiveMetric/FiniteClaim. Retain actual intrinsic boundary identity: each vertex is an owner-tagged actual endpoint, and site equality within a placement is equality of actual physical endpoints. No need for injectivity of the *unordered endpoint pair* on arcs (curves with same endpoints possible). RetainedDiagram.nonzero follows from proper nondegenerate Jordan subarcs.

FiniteBoundary already records actual selected and W arcs, raw subdivisions, parent map, twin involution and wholeResidual. Reuse it with a deliberately minimal raw partition: only selected segments split at genuine passes (any required exterior corner/root is already an endpoint). If extra ordinary refinement is used, require paired subdivision elimination or direct balanced cancellation before asking K-direction of a parent. Do not assume every raw parent with several atoms is K-directed unless this is supplied by the actual construction.

Overlap.twin and flip are determined by whole actual carrier matches and endpoint map, not chord equality. C stays the definitional intrinsic congruence; overlap endpoint permutation can be either bit, depending on the chosen intrinsic orders and reflection. No global matching-class transport consistency certificate. Retain otherOwner, involutive, coords and bitSymmetric. A W ID has nonfixed whole twin on both placements and these twins are W, not selected. Chord lengths of W may be used to justify same length along C/I path, but never used as row lengths for curved leaves (there are no curved leaves).

## 3. Minimal new provenance (proposed signatures; not typechecked)

Rather than reproduce RetainedProvenance.parentPath, pathStart/pathFinish, nonlinearPath, artificial, virtualSiteEq, virtualNonflat and actualAngle's proportional chord-exit fields, introduce an arc-specific certificate. A useful exact-shape *sketch* of the essential geometry:

```lean
structure ArcDiagramProvenance {D : Three} {I : Incidence D}
    {F : Skeleton I} (B : FiniteBoundary F)
    (G : RetainedDiagram D) (O : Overlap G) where
  arcID : Fin G.edgeCount ≃ Fin B.count
  ownerExact : ∀ e, G.owner e = (B.arc (arcID e)).owner
  endpointExact : ∀ e b,
    G.vertex (G.endpoint e b) = Beta.arcEnd (B.arc (arcID e)).arc b
  oneOwnerCycle : ∀ e f, G.owner e = G.owner f →
    Relation.ReflTransGen (fun a b => G.next a = b) e f
  actualSiteEq : ∀ c e f b d,
    G.site c e b = G.site c f d ↔
      G.placedVertex c e b = G.placedVertex c f d
  wholeTwin : ∀ c e, O.twin (c,e) ≠ (c,e) →
    Beta.arcPhysical c (B.arc (arcID e)) =
      Beta.arcPhysical c (B.arc (arcID (O.twin (c,e)).2))
  leafSelected : ∀ c e, O.twin (c,e) = (c,e) →
    B.selected (arcID e) = true
  residualTwin : ∀ c e, B.selected (arcID e) = false →
    O.twin (c,e) ≠ (c,e) ∧
      B.selected (arcID (O.twin (c,e)).2) = false
  -- Additional actual local and order certificates as described below.
```

The actual constructors must also prove **all** of the following, not merely the sketch's fields:
- actual boundary successor order on each circle; orientation sign forward c owner and its transformation under the actual motion determinant; all site names attained; actual germ and owner identity, local double-contact, genuinePassExact/passCarrierExact as in the current provenance;
- choose one common radius. At every retained corner identify the two *actual* germs of adjacent arc carriers (via SameGermAt and local endpoints), and its actual LocalSector angle on both placements. No equation between first-exit ray and vector to the remote arc endpoint. Include all real owners at marked sites except a genuine straight-through pass; show at ordinary sites both included or both omitted. Keep theta=pi on W endpoints and other retained-flat corners. The positive-pass score requires the alternating signs on retained-flat paths/even cycles; this proof remains needed.
- wholeTwin is derived from raw partner with identical parent carrier, and vice versa for full matches. Do not manufacture a twin from endpoint coincidence. On selected nonwhole overlaps prove the leaf inventory via the actual run geometry.
- raw atom endpoint order is physically correct (reverse across shared twin); raw fibers over each parent form an ordered list partition, residual fiber singleton, multiple selected atoms imply actual pass. For the outer raw atoms, actual side partition in positive order with complete cover.

These can be organized as two separate small records (slot/angle supply and endpoint-sum supply), sharing B,G,O and arcID. The angle certificate should be consumed only by corner graph/metric supply. Algebra consumes only endpoint sums and direction control. No artificial vertex predicates or virtual path fields.

The exact new source names can be chosen by the common-base maintainer. Do not present the above sketch as a fully specified and typechecked Lean record; for example the dependent arcID coercions and the positive order predicates must be checked against the actual Arc API.

## 4. Event-independent visibility provider

The existing Delta.rank_visible_of_projection lemma is a useful abstraction, but its allTreeDirections input is not automatic for chord diagrams. Supply its hypotheses as follows.

1. Actual D has an edge per intrinsic retained corner. Use a multigraph edge type (the corner ID); parallel edges must not be collapsed to simple cornerLink adjacency for degree and cycle counts. Each C slot step crosses its corner edge; each nonfixed I step switches to another edge (different owner). Prove a finite nonbacktracking walk in a tree cannot return to its initial vertex. Include closed slot orbits where endpoint bit flips once and returns after two periods. Prove same-site leaf endpoints excluded on a tree.
2. On every C/I occurrence orbit, either it has leaves and both slots reach leaves, or both slots are periodic. Under the all-leaf-tree assumption both endpoints of a leaf-reaching arc lie in trees and both endpoints of a periodic arc lie in nontrees. This is zeroAlongEdge. zeroAcross is the corner edge itself. Propagate from sourceReach on each owner cycle (its exterior T leaf) as existing theorem does.
3. With every corner component a tree, every W arc would have a closed slot orbit by residualTwin, contradiction. Thus all arc IDs are selected straight. This proof replaces any need to make virtual edge directions agree with first-exit sectors.
4. Tree cut charge sum gives angle integer grid. Straight raw atoms (and actual true germ link at their sites) propagate rational directions; genuine passes angle pi. Prove DirectionControl with K=realCyclotomic (indeed grid angles lie in Q(sqrt 3)). Use the event-independent projection in §5 below. No dependency on GeneratorPlan, PositiveMetric, Events or CertifiedCoverage.

Trace bound uses the same actual graph and slot orbits, with the double-contact statement obtained from the true three-owner link rather than virtual tag separation. The mod-two argument of README §4.2 gives the required cardinal bound. No new algebraic topology API required.

## 5. Projection: two sum regroupings instead of bundled rewrites

Keep Zeta.DirectionControl, Zeta.KDirection, Zeta.affineOfMotion_actual, Zeta.retainedCycle_closed and the existing field obstruction. The cyclic endpoint-list sum is valid for chords. We propose proving an elementary endpoint telescoping lemma once, then a raw balance theorem with one raw atom ID per actual carrier; there is no (raw ID, virtual step index).

Schematic math interface (use actual Zeta.Point, normalizedPoint and determinant functions in implementation):

```text
chordSum(ell, G, c, forward) =
  sum over all retained arc IDs of det(P(physical start), P(physical end))

rawSum(ell, B, c, order) =
  sum over all actual raw atom IDs of det(P(raw start), P(raw end))

raw_to_retained : DirectionControl K G -> rawSum = chordSum
raw_to_exterior : sqrt(3) in K -> rawSum = outerCycleSum
projection_contradiction_arcs :
  actual arc/atom/order certificate -> DirectionControl K G ->
  FieldObstruction K -> False
```

Each equality is a finite sum over actual index types. For raw_to_retained, group by B.parent; singleton fibers trivial, multi-atom selected genuine-pass carrier collinear in K-projected plane. For raw_to_exterior, group by twin involution, cancel reversed endpoints, group fixed atoms by actual target side, telescope on that side. Prove determinant telescoping using P(p_j)=U+t_j V, no nonzero projected vector requirement. Positive piece order under reflection compensates determinant -1 in affine transport, and cyclic translation contributions telescope. No arbitrary coordinate matching or geometric containment of chords.

This removes the need to construct RawProjectionData.path, tags, tagBounds/tagParent, virtual step reversal, IsTaggedPath, BundleAllowed, tokenMate, TaggedRewrite/BundledRewrite derivations and ProjectionProvenance.sourceRewrite/targetRewrite in the new main path. The old general rewrite API and verified code may remain for compatibility; if maintainers prefer, one can derive old singleton rewrite lemmas from actual atoms, but do not retain complicated multi-token bundles as mandatory proof obligations. Preserve actual raw IDs for twin cancellation and parent lists. Removing *all* raw incidence data would be incorrect when a genuine pass gives partial overlap.

The final event bridge can use existing FiniteWitness (with same G,O, actual paths, length metrics) plus ArcDiagramProvenance and the new direct projection theorem. It should not need the old CertifiedProjectionData returning ProjectionProvenance of a virtual path. A new CertifiedFiniteWitnessArcs may wrap FiniteWitness with FiniteBoundary, ArcDiagramProvenance and GeneratorPlan and the unchanged named site/run/row identities. Its construction proof must establish all original actual model provenance fields, including rank visibility, not just membership. Phase readout transports actual endpoint chord vectors along the same path; at leaves these are actual directed straight intervals. No chord-sector relation ever enters phase equations.

## 6. Seven-role delta

| Role | Delete / no longer required in R5 main path | Retain / next action |
|---|---|---|
| α | no artificial sector/point supply; no tangent/limit proof for finite diagram | actual cut extraction, actual first-exit sector family at finite endpoints, ordinary paired germs, positive orientation signs (still needed by affine/phase proof), small-scale rigidity; actual double-contact from local link |
| β | no W stabilizer splitting or propagated cuts; no need to extend residual saturation through selected segments for chords | R4 closure/port argument and actual finite selected skeleton; finite whole W partition at R endpoints with ordinary invariance; share actual finite boundary cyclic order |
| γ | no new obligation from main finite path | R4 straight terminal remains; optional direct f=0 high-rank cover exclusion uses same normal crossing and no-opposite-corners; no new geometric case classification |
| δ | virtual path construction, endpoint exchange split, artificial tagging, virtual nonflat proof, proportional first-exit-to-chord directions, raw virtual bundle provenance | construct actual arc diagram, slot bit and corner graph, positive-rank visibility including W-absence step, trace/charge/flat-sign, run/profile coverage, actual atomic parent/twin proof; reuse FiniteBoundary/RetainedDiagram/Overlap/EdgePath |
| ε | none yet from full main claim; no need to regenerate model data merely because virtual edges removed | sharedModels/Admissible/FiniteClaim EXACTLY unchanged, reuse checked hints and soundness; continue full closed evaluation. Optional signed closure dual reformulation is a research alternative, not a new required evaluator |
| ζ | no virtual-step raw-token rewrite/bundle proof as required interface; no sector-chord consistency field | actual endpoint chord affine phase transport, same events and direction field, finite sum regrouping/telescoping projection. General signed-cycle/odd-order algebra and selected direction invariant optional, not required for current proof |
| η | no additional upper-bound work | preserve existing upper proof; small-scale weighted boundary rigidity as assigned; optional elementary geometric lemmas only on actual points |

No role branch is instructed to stop or delete checked code. This is a proposed integration update from the exact common-base snapshot; individual role HEADs other than epsilon were not independently inventoried this round. Keep R4's reduced infinite interface separate. A possible final assembly has the same R4 providers except finite coverage/phase-projection witness changed to arc-based equivalents. The computational FiniteClaim is still an explicit required proof. No new independent axioms, sorry, admit or native_decide introduced (no Lean source edited at all).

## 7. Optional analytic reductions and research priorities

README §7 proves no-pass actual high-rank components excluded (cyclic T component or rank>=2 anywhere). This can reduce the cover families if integrated with a *proved* actual rank premise, but does not eliminate generator coverage. The no-pass branch still has remaining true tree/unicyclic arrangements. Do not require a second complete checker merely to use a new necessary condition unless this demonstrably reduces implementation cost.

README §8 signed directional length only uses the selected skeleton: every hypothetical dissection has a relative half-turn or reflection fixing a T side. It gives an independent algebraic impossibility criterion without finite residual or angles; the remaining half-turn regime survives it. §9 signed-cycle phase criterion shows global connectedness/one anchor are sufficient not necessary; no theorem that all actual pairs satisfy the weaker condition is proved. §10 cut/threshold lemma explains all ternary duals but does not establish universal existence of a dual for missing-event actual covers. The 35 coefficient patterns are not 35 geometry cases. Retain the successful epsilon work until an analytic universal proof replaces it; no measured Lean LOC or runtime reduction is claimed.

Main new theorem remains a complete paper splice conditional on the unchanged, previously executed R3 finite computational claim. New geometry and interfaces still need independent review and Lean kernel proof. No build or prior checker rerun performed this session.
