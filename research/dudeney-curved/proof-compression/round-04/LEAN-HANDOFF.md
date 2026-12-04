# Lean handoff for round 4 — minimal contracts and seven-role delta

2026-12-05 JST. This is a research-branch handoff only. No source file in the formalization project, any of the seven role branches, or the generalization branch is modified. The role allocation below is a proposal based on the exact common-base snapshot requested by the user, not a report that every current role HEAD has been inspected or changed. All signatures in the proposed section must be implemented and audited in the actual shared toolchain.

Paper proof: [README.md](README.md), in particular (R4-A) and (R4-B). It retains the round-3 finite branch, so the existing generator/checker and projection work is not invalidated.

## 1. Exact shared-base contracts inspected

Base 952f0374fccf760e4f55b4827eb86d8782cd85cc, directory research/dudeney-curved/formalization. Use the audited Statement.lean, EuclideanSpace ℝ (Fin 2), and IsometryEquiv throughout. The actual README says the base's assemble_v2 has eight proof providers, not an unconditional MinimumFour proof. The role contract is docs/ROLES.md.

| File | Blob inspected | Relevant definitions or theorem signatures |
|---|---|---|
| docs/ROLES.md | 3ca7510117f7cdb9337c281f31362ec4dc553768 | α,β,γ,δ,ε,ζ,η allocation; existing and outstanding theorem providers |
| CurvedDudeney/IncidenceGeometry.lean | 756c0abb42fc2a134f67f357067399f6c4272014 | actualOwners, ActualMark, BoundaryGerms, SameGermAt, FirstExit, LocalSector, SectorFamily, IncidenceGeometry, CertifiedCutExtraction |
| CurvedDudeney/Dynamics.lean | 472c27033f9d67bf46b22ce83dd081085d480721 | IntrinsicPoint, physical, Ordinary, IntrinsicArc, Skeleton, FiniteResidual, SimpleRay, MaterialGraph, RecurrentCore, Exchange |
| CurvedDudeney/CoreCertificates.lean | b2547ba866c012cadd8d6ebf4ab4169988f5a41a | Beta.MaximalStraight, StraightOverlap, Marked, Selected, ResidualContact, SkeletonCertificate, ordinaryTransport; finite_reachable_by_size, finite_gap_family, OrbitSaturation, phaseCore, EndpointCircuits, GapCount, CertifiedCore |
| CurvedDudeney/RecurrentContracts.lean | 8cfa3b9725fc7f3c409aaa00d636d857190cefa6 | CertifiedSkeletonConstruction, OrderedAttachment, motionDet, CoreGeometry, CertifiedCoreConstruction |
| CurvedDudeney/RoundTwo.lean | 87ebb02e3aebc19167002fd7b5be672045f748c8 | CertifiedCircularity, CertifiedTerminal, certifiedRay_from_incidence, exclude_three_v2, assemble_v2, CertifiedEventContradiction |
| CurvedDudeney/Gamma.lean | 4ace541e3d62d2932fa5434b344d93c55a49dc52 | existing compact arc/rank/rotation helpers; corner_component_congruence, leaf_count, triangle_component_tree_counts, triangle_cone_diameter_equality, perpendicular_parameters, perpendicular_coordinate_meeting |
| CurvedDudeney/Beta.lean | 4e1ef79731f3bc9c708a484d0f344b0acedcde65 | CertifiedInfiniteRay, CertifiedRankReduction and compatibility assembly |
| CurvedDudeney/Contracts.lean | 6018bbcb58710a2fc81f27bd720e9391598a57bd | existing compatibility layer |

Actual `SkeletonCertificate` fields include maximal, selectedExact, seedsExact, residualExact, ordinaryClosed, noStraight, outerCovered. In particular the new closure proof uses residualExact, not an arbitrary infinite subset of the boundary. Existing `Beta.finite_reachable_by_size` and `Beta.finite_gap_family` separate size-fiber finiteness, actual reach-to-exception and abstract counting. The new gap proof is a direct consumer of those ideas; its finite ordinary pocket lemma is simpler than proving phaseCore and denseVisits. Existing `IncidenceGeometry.sectors` gives common-radius local sector families at actual sites; `BoundaryGerms.exhausts` and SameGermAt express genuine local equality. The local pairing/outer-status/three-owner link facts from the two-cut proof still need to be obtained from actual incidence; they are not consequences of an arbitrary chosen owner count alone.

The actual old interfaces are:

```lean
def CertifiedCoreConstruction : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∀ (F : Skeleton I), Beta.SkeletonCertificate F →
      ∀ R : SimpleRay F, ∃ C : Beta.CertifiedCore R, Nonempty (CoreGeometry C)

def CertifiedCircularity : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∀ (F : Skeleton I), Beta.SkeletonCertificate F →
      ∀ (R : SimpleRay F) (C : Beta.CertifiedCore R),
        CoreGeometry C → C.graph.Circular

def CertifiedTerminal : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∀ (F : Skeleton I), Beta.SkeletonCertificate F →
      ∀ (R : SimpleRay F) (C : Beta.CertifiedCore R),
        CoreGeometry C → C.graph.Circular → False
```

All three can be removed as *required providers of the final assembly*, rather than constructing a weaker CertifiedCore and accidentally keeping its rank/circuit fields. The old structures and already checked lemmas may remain as compatibility assets and history. The new route does not require SimpleRay existence either.

## 2. Proposed minimal interface (not compiled Lean)

Names below are new proposals; they are not claims of existing declarations. In particular distinguish the one-sided germ definition from Beta.StraightGerm (which only asserts existence of some straight germ at a point).

```lean
-- Import the actual IncidenceGeometry, CoreCertificates and finite contracts.
-- Use the existing Arc.IsStraight and SameGermAt.
def LocallyStraightGerm (a : Arc) : Prop :=
  ∃ b : Arc, b.IsStraight ∧ b.start = a.start ∧ SameGermAt a.start a b

def TwoStraightGerms (D : Three) (c : Placement) (x : Plane) (i : Fin 3) : Prop :=
  ∃ G : BoundaryGerms D c x i,
    LocallyStraightGerm G.incoming ∧ LocallyStraightGerm G.outgoing

def TripleSite (D : Three) (c : Placement) (x : Plane) : Prop :=
  InteriorTriple D c x ∨
    (ExteriorJunction D c x ∧ (actualOwners D c x).card = 3)

def BadTriple (D : Three) (c : Placement) (x : Plane) : Prop :=
  TripleSite D c x ∧
    ∀ i ∈ actualOwners D c x, ¬ TwoStraightGerms D c x i

def TwoBadTriples (D : Three) : Prop :=
  ∃ (c d : Placement) (x y : Plane),
    (c, x) ≠ (d, y) ∧ BadTriple D c x ∧ BadTriple D d y

def CertifiedTwoBadFromInfinite : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∀ (F : Skeleton I), Beta.SkeletonCertificate F →
      ¬ FiniteResidual F → TwoBadTriples D

def CertifiedStraightTerminal : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∀ (F : Skeleton I), Beta.SkeletonCertificate F →
      TwoBadTriples D → False
```

The point of the last two signatures is that there are no angle limits, smoothness assumptions, material arcs, orbit words or graph witnesses in the cross-role interface. The bad-site property is a statement about *actual piece boundaries*, not an arbitrary set of labelled locations. Prove germ-invariance under different choices of BoundaryGerms from the local equality and Jordan interval order (the two germs agree as an unordered pair locally). No need to identify the positive order for this predicate. At a triple, two supported nonlinear internal seam germs imply BadTriple via the actual three-owner local link.

### 2.1 Beta internal implementation boundary

Use per-owner sets of Plane to avoid needing a new topological instance on IntrinsicPoint:

```lean
def residualClosure {D : Three} {I : Incidence D}
    (F : Skeleton I) (i : Fin 3) : Set Plane :=
  closure {x | ∃ p ∈ F.residual, p.owner = i ∧ p.point = x}
```

Define its nonisolated part in the closed Jordan circle (ambient accumulation point or relative circle equivalent for subsets). The proof establishes finite union of closed compact subarcs plus isolated points, then the nonisolated part is a finite closed union of proper nondegenerate arcs. Do not first construct a ray or store arbitrary limits of rays.

Internal lemma sequence:
1. Ordinary local maps on mark-free internal intervals preserve R membership (residualExact + ordinaryClosed), and hence relative closure and isolated/nonisolated membership. No local straight point is in the closure. Each circle has an open straight interval, so the closure is proper.
2. A finite periodic alternating itinerary of unmarked outside-F points cannot meet R: its full point component is closed under both links and misses seeds. Prove this by Relation.ReflTransGen induction from residualExact; it avoids using any SimpleRay theorem.
3. For complementary gaps of nonempty closure, a nonexceptional gap (closure avoids both-color marks) is mapped to an entire gap in each color. Every fixed positive diameter has a finite fiber; use the same compact interval uniform continuity bound already needed by the selected skeleton. A repeated gap state gives an actual isometry preserving its compact arc, fourth power identity. Shrink finitely many local branch neighborhoods; their periodic pocket contains a point of R by closure, contradiction to 2. This provides the reach-to-exception hypothesis of Beta.finite_gap_family. Empty closure circles and singleton gaps handled explicitly.
4. Nonisolated support finite, cut at original marks only. Per color split at ordinary images of material endpoints in an open material arc. Count added interior cuts I_add. Actual whole pair involution of refined attachments ⇒ even I_add (total 2v+I_add). I_add=0 implies a finite whole-arc phase state system: take a point of R in an open material arc and follow its returning compact arc isometry. Its fourth power identity contradicts 2. No endpoint circuits.
5. U = marked two-sided cuts; each has 2 ports. Count n marked, N paired ordinary pairs, I_add unpaired ordinary ports mapping into arc interiors. Use 2|U|=n+2N+I_add and I_add≤n (inject via the other-color marked port). Thus n positive even. Count each actual triple's contribution 0/1/3 by local link, with 1 at exterior active triple. Global triple budget <=3 gives exactly two active sites, hence TwoBadTriples.
6. Return only the proposition in CertifiedTwoBadFromInfinite. Internal records for arcs/cuts/ports can be finite lists and carrier equality; do not require MaterialGraph.Connected, RankTwo, CoreGeometry.ordered, signed rotation or phase-density fields.

A weak alternative is to reuse existing SimpleRay and finite-support derivations if already implemented, then do steps 4–5 on its projected finite support. This is logically compatible, but the closure-of-whole-saturation proof above removes the ray/tail obligations entirely. Do not require the older stronger record simply because some of its lemmas are already present.

### 2.2 Gamma internal implementation boundary

Let an intrinsic StraightCorner p mean there exist two selected segments a,b in F.selected with owner p.owner, distinct carrier sets, and p.point an endpoint of each. The finite edge set is precisely this subset of the selected endpoint set. Do not use a supplied arbitrary graph with the desired tree property. Derive it from actual owners/segments, with weight the actual angle of two straight germs. All graph vertices are tagged (placement, physical point), and there is an edge for each intrinsic occurrence (parallel edges preserved). This can reuse the retained incidence/graph representation already developed for Delta if it supports the required edge subset without importing its finite-saturation premise. No artificial vertices.

The only angle-interface facts needed are:
- two actual straight germs give an angle independent of sufficiently small first-exit radius; reflection preserves the chosen inside sector;
- ordinary two-owner internal points with one selected straight corner have the other one, with sum 2pi;
- at a two-owner exterior junction either both retained (straight internal seam; sum wedge) or neither retained;
- at a bad triple there is no retained owner; at any other triple either all germs straight (omitted straight-through angle pi only) or at most one retained owner;
- all three T-tip vertices have degree one with angle pi/3.

Derive from this the component congruence for balanced components only. Allow a single unbalanced degree-one vertex at the remaining triple before proving the unique degree-three vertex. Do not assume from the start that every square tip is present, or that all local angle sums are balanced. After the degree-three conclusion all vertices are balanced. The existing Gamma.corner_component_congruence, leaf_count and triangle_component_tree_counts are directly relevant numeric facts; fetch/adjust their precise statements as needed. Use a finite connected multigraph with actual degree and nonnegative cycle rank; no new surface or planar Euler result.

Then the new terminal proof derives:
- D_T is a tree with exactly the three T-tip leaves; third triple P_* is a full straight three-corner site in D_T.
- Exact exterior junction counts (3 T, 2 S), all S tips unsplit, two complete S side segments. Reuse the existing cone diameter lemma and direct tip wedge estimate.
- No genuine straight-through owner at any actual junction (including the two BadTriple sites). Thus each selected segment is a whole exterior interval or has an entire opposite selected maximal segment.
- Finite full-segment involutions with endpoint slots; if possible share the combinatorial C/I path machinery with Delta. All lengths preserved; this does NOT require finite residual saturation. Each endpoint trace remains an actual selected straight corner, and in its original S component. This is the crucial stronger invariant that makes circle-through/omitted nonlinear angles irrelevant.
- Full S side ends at other full S side; its two endpoint traces have different S components; first nonordinary arrivals in T give two actual length-a inward normals at different sides.
- Use Gamma.perpendicular_coordinate_meeting and the asymmetric normal lemma of README §4.4. At the crossing there are four distinct internal germs, impossible by Alpha's actual local link.

No angle-limit compactness, finite graph of all marked points, nonlinear owner angle control, rank2 of material arcs, return exchange or bend classification is part of this terminal provider. The word "rank" in the remaining finite straight graph only means the elementary finite multigraph leaf identity.

### 2.3 New final assembly shape

The old finite providers have exactly the same signatures and consume the SAME actual I,F,S. New theorem skeleton, with the preceding two declarations proved by the relevant roles:

```lean
theorem exclude_three_v4 (cut : CertifiedCutExtraction)
    (skeleton : CertifiedSkeletonConstruction)
    (bad : CertifiedTwoBadFromInfinite)
    (terminal : CertifiedStraightTerminal)
    (coverage : CertifiedCoverage)
    (claim : FiniteClaim sharedModels Admissible)
    (algebra : CertifiedEventContradiction) : Three → False := by
  intro D
  obtain ⟨I, ⟨J⟩⟩ := cut D
  obtain ⟨F, S⟩ := skeleton D I J
  have hF : FiniteResidual F := by
    by_contra h
    exact terminal D I J F S (bad D I J F S h)
  obtain ⟨W⟩ := coverage D I J F S hF
  exact algebra D I J F S hF W
    (claim W.witness.model W.witness.listed W.witness.cover W.witness.pairing
      W.witness.admissible W.witness.metric)
```

This is proposed code, patterned exactly on the existing exclude_three_v2 body; no typechecking is claimed. The hF proof is not an assumption that every saturation is finite for all Jordan dissections of arbitrary targets: it uses the special equal-area triangle/square straight-corner contradiction. The generalization branch is not changed. For MinimumFour, reuse the existing assemble_v2 outer proof with the call to exclude_three_v4. For ArbitraryScaleMinimumFour pass SmallScaleRigidity as before. Seven remaining explicit providers (cut, skeleton, bad, terminal, coverage, claim, algebra), rather than eight; the substantive saving is that two of the providers are dramatically weaker, not the count of arguments. The main theorem must eventually have no proof parameters.

## 3. Seven-role implementation impact

| Role | No longer required for the main proof path | Retain / new implementation obligation |
|---|---|---|
| α: Jordan topology and incidence | For infinite side no limiting angles, no nonlinear smooth-charge transport. Do not delete orientation proof globally: finite side still needs it. | CertifiedCutExtraction, actual local link and paired germs, mark exactness, compact regular-closed pieces, ordinary local branch equality; actual straight-corner wedge sum and transfer (reuse sectors). SmallExclusion, disk equivalence and small-scale rigidity as before. May expose compact interval subarc/finite-gap and no-local-straight facts to β. |
| β: residual saturation | No SimpleRay construction as a required provider; no phaseCore/tail inclusion/denseVisits, individual ray components, W complement on infinite side, endpoint circuits, GapCount rankTwo, signed rotation cancellation, CoreGeometry or CertifiedCoreConstruction. | CertifiedSkeletonConstruction unchanged. Construct finite complement of closure of whole R, nonisolated support, actual two-color finite partitions and port parity; provide CertifiedTwoBadFromInfinite. Reuse finite_reachable_by_size, finite_gap_family, actual ordinaryTransport, SkeletonCertificate. Already proved orbit/endpoint/rotation lemmas can remain unused; no need to delete checked code. |
| γ: terminal geometry | Remove CertifiedCircularity and old CertifiedTerminal prerequisites. No OrderedRootReturn/ActualWord recurrence, degree-2 suppression, bouquet/theta/dumbbell, two-interval exchange, reversal induction, commutation, shared center, circularity, smooth charge, full triple bend classification, or limiting-angle graph. | CertifiedStraightTerminal via selected actual corners, defect-aware component count, actual square corner geometry and whole-segment endpoint paths, asymmetric normal crossing. Reuse existing Gamma numeric lemmas and compact two-endpoint isometry fact if useful to β. Coordinate with δ for generic finite C/I slot path lemma; do not import δ's finite residual hypothesis. |
| δ: finite geometry / generator coverage | No new deletion proved for the full finite branch. No need to build a second 52-profile checker. | CertifiedCoverage, projectionProvenance, actual finite W matches and formal path supply, pseudo-flat sign, genuine pass bound, trace and positive rank visibility, sharedModels membership. Generic finite two-involution path machinery can serve γ without importing the full diagram or FiniteResidual. |
| ε: finite checker | No new deletion proved. | Existing sharedModels, Admissible and FiniteClaim stay EXACTLY the same; continue certificate coverage/kernel evaluation. R4 changes no enumeration/data/old tests. |
| ζ: phase and projected determinant | No new deletion proved. | CertifiedPhaseData, CertifiedProjectionData, rational-direction/cyclotomic and event-free projection API as before; no dependence on γ circles or recurrence. |
| η: upper bound / auxiliary | None to undo. | Eta.upper stays unchanged; small-scale weighted-boundary rigidity if assigned. Optional independent finite-point geometry (three-point area / width / asymmetric crossing) or support to α/δ. No need to implement the Oka 52-type classification. |

This role map is relative to docs/ROLES.md at the pinned common base. It does not authorize stopping a worker or changing its branch automatically. A common-base update should introduce the new signatures only after review, preserve old definitions for compatibility and update the final import/axiom audit to reflect the new assembled theorem. Existing proof implementations should not be removed just to reduce lines of code.

## 4. Verification and engineering

Read actual shared definitions and role file at 952f0374..., not only the previous paper or Context summary. No new Lean compile, no current individual-role HEAD inspection, no measured Lean LOC/runtime, no replay of old R3 checker. The algebraic checks recorded in verify.py use exact symbolic expressions and small integer residues; they do not certify the new finite closure or incidence proofs. In particular the hard obligations still are the actual compact boundary subdivision from the two-cut extraction, the finite closure/port supply and straight-corner graph construction, and the already pending finite diagram/checker/phase bridges. The proposed interface is deliberately a proposition about the actual dissection; replacing it by assumed abstract data would not be completion.

No extra high-level theorem, version migration, or new assumption is introduced. This research result does not modify generalization to other target shapes, since the final tree/normal contradiction specifically uses triangle/square angles and junction budgets.

Sources: the pinned shared-base tree linked in README §9, especially docs/ROLES.md and CurvedDudeney/RoundTwo.lean. All statements about existing formalization status in this handoff are attributed to that base's own README/role contract and source, not an independently repeated kernel build.
