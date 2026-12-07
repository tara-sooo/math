# η — E5.2 four-piece upper bound

Base: `eeaed35f54fcd36611679311caf10c5d21db2c18`.
Implementation: `CurvedDudeney/Eta.lean`. No shared file or dependency pin is changed.
References: R2 §8 E5.2; audited [verify-witness.py](https://github.com/tara-sooo/math/blob/a9e560aeba72893dd021eaf1afd3978f69ba3ec5/research/dudeney-curved/statement-audit/verify-witness.py) and INDEPENDENT-AUDIT.md at the same commit. Python is not part of the trusted proof.

## Exact construction

Use h = sqrt(3), q = (3 - sqrt(4h-3))/4, d = (3-4q)/2, e = h-d. In Lean, h² = 3, 4q²-6q+3 = h, d+e=h and the needed strict rational bounds are proved over ℝ. Define A(x,y) = h(1-q)x+qy, B(x,y) = -hx+2dy, C(x,y)=B(x,y)+2A(x,y). The triangle is A≥0, B≥-3, C≤3; the square is [-e,d]×[0,h]. The E5.2 vertex coordinates and four vertex lists are recorded as definitions. The actual sets used in the proof are their halfspace descriptions, not finite lists, and the equality of each list's convex hull with the halfspace set is not separately formalized.

| i | Source cuts in the triangle | Target cuts in the square | Raw isometry |
|---|---|---|---|
| 0 | y≥0, x≤d | B≤3, C≤3, A≥0 | identity |
| 1 | y≥0, x≥d | B≤3, C≥3 | z ↦ (2d,h)-z |
| 2 | y≤0, x≥e | B≥3 | z ↦ z+(-2e,h) |
| 3 | y≤0, x≤e | B≤3, C≤3, A≤0 | z ↦ -z |

Closed covers follow from order trichotomy/totality, with all equalities on cut lines included. Distinct pieces have opposite halfspace constraints for a nonzero linear functional; its two closed halfspaces have disjoint interiors. Thus no area comparison or boundary measure argument is used. Convexity and closedness are proved by halfspace intersections. Source interior witnesses are rational points (3/10,3/10), (6/5,1/5), (1,-3/10), (2/5,-2/5). Strict inequalities imply interior membership by continuity, and a common closed ball contains the raw triangle. All four exact image equalities are proved pointwise using polynomial identities and inequalities; the maps are bijective isometries.

## Normalization

Let s = equalAreaSide = sqrt(h) and a=h(1-q). The two ambient homeomorphisms from audited coordinates into raw coordinates are
`srcF(x,y)=(-q+qx+ay, a-ax+qy)` and
`tgtF(x,y)=(-e+sx,sy)`.
The inverses are explicit. The equality q²+a²=h gives the common distance factor s. The exact preimage identities are with the audited triangle and square, and conjugation by the two similarities cancels s to produce genuine isometry equivalences on Plane. The normalized sets inherit convexity, compactness, interior nonemptiness and both cover/disjointness assertions.

## Jordan bridge

`ConvexJordanBridge` is the interface for compact convex sets with nonempty ambient interior. `convex_frontier_jordan` uses the pinned Mathlib convex gauge rescaling theorem to identify the frontier with the unit sphere via a homeomorphism. The frontier complement splits into the open interior and the open exterior. For any exterior point, convexity implies the ray from a point of the set through the exterior point stays exterior; its connectedness and unboundedness rule out membership in the bounded-component Jordan interior. Interior components are bounded because they remain in the set. Therefore `convex_jordanInside_eq` identifies the audited Jordan interior with the ambient interior, and `convexJordan` proves the bridge without an Alpha parameter.

## Public entry points

- `source_convex`, `target_convex`, `source_closed`, `target_closed`, `source_cover`, `target_cover`, `source_disjoint`, `target_disjoint`.
- `source_nondegenerate`, `source_compact`, `raw_motion_image`.
- `sourceFrame_triangle`, `targetFrame_square`, `normalized_image`, `normalized_source_cover`, `normalized_target_cover`, `normalized_source_disjoint`, `normalized_target_disjoint`, `normalized_convex`, `normalized_compact`, `normalized_nondegenerate`.
- `upper_of_convexJordan : ConvexJordanBridge → UpperBound`.
- `convexJordan : ConvexJordanBridge`, `upper : UpperBound` (unconditional entry point).

## Verification

The source contains explicit proof scripts, not external calculation certificates. Reproduce using the pinned toolchain and `bash scripts/check.sh` from the formalization directory. The existing dedicated workflow builds Eta and audits all first-party declarations; Eta additionally prints the axiom dependencies of both upper theorems. No change to the shared audit is required.

Verification history (2026-12-04 JST):

- At `748318ac6ff1d00593ef07f6af31b799ca7d1808`, [run 47284035847](https://github.com/tara-sooo/math/actions/runs/47284035847/job/144876269024) completed the first-party build (8667 jobs), integrated build (8802 jobs), and audit of 1009 first-party declarations; policy checks passed. The conditional theorem `upper_of_convexJordan` depends only on propext, Classical.choice, Quot.sound.
- At `e8c60e431e975331d7efc980505ebcc1470f2f65`, [run 47284972126](https://github.com/tara-sooo/math/actions/runs/47284972126/job/144879332597) printed `CurvedDudeney.Eta.upper` with exactly [propext, Classical.choice, Quot.sound]. Compilation failed only on three unreachable-tactic lint diagnostics, not on an unsolved mathematical goal.
- Code checkpoint `bac7a3cf1f9a0ff64703e8114a7708abd751d85a`, blob `a4adfb791ec7ed064eda397ff7fc20219a0f50ef`: the three unreachable tactics were removed, and the remote source was read back exactly. [Dedicated run 47285294950](https://github.com/tara-sooo/math/actions/runs/47285294950) checks this exact code. Consult the run for its final status. No proof parameter is left in the unconditional theorem; the vertex-list convex-hull identification is an auxiliary provenance lemma not needed by UpperBound.



# η — v5 independent geometry and straight terminal (2026-12-07 JST)

Fixed common starting commit: `1c62850814f7c3e4ee95d5e7e7353588159b62f1`.
Role branch: `research/dudeney-curved-formalization-v5-eta`.
Paper: [enumeration-free-independent at 6fb9fd39](https://github.com/tara-sooo/math/tree/6fb9fd39fa5b4b1c6ee1a0bc3e0b80bfd7c8121f/research/dudeney-curved/enumeration-free-independent), COMPRESSED-PROOF.md, AUDIT.md, LEAN-PLAN.md; common docs/ROLES.md.
Code checkpoint: `835b0268728c82f592a1af2828cb12ed75237593`.

## Provider status at this checkpoint

| Required theorem | Source | Verification |
| --- | --- | --- |
| Eta.asymmetricNormalCrossing : AsymmetricNormalCrossing | Eta/EnumerationFree/Geometry.lean | Verified in full successful run 47752441988; standard axioms only |
| Eta.noOppositeSquareCorners : NoOppositeSquareCorners | Eta/EnumerationFree/Vertex.lean | Verified in full successful run 47752441988; standard axioms only |
| Eta.squareTwoJunctionsOpposite : SquareTwoJunctionsOpposite | Eta/EnumerationFree/Square.lean | Verified in full successful run 47752441988; standard axioms only |
| Eta.certifiedStraightTerminal : CertifiedStraightTerminal | Eta/EnumerationFree/Terminal.lean and Geometry.lean | Not supplied. Component arithmetic and actual-cut contradiction implemented; physical corner graph and transport bridge remain open |

The exact checkpoint 835b0268728c82f592a1af2828cb12ed75237593 passed the full dedicated build and transitive axiom audit (67 declarations).

## Mathematical implementation

Geometry.lean proves the asymmetric normal-intersection inequalities by multiplication with positive height, then obtains the intersection of actual normalized normals from the two linear equations. The actual-cut theorem `actual_asymmetric_cut_normals_impossible` handles both same-cut and both different-cut assignments. The same-cut obstruction is factored as `crossing_segments_not_in_arc`: two injective continuous parametrizations with a unique common interior point give three disjoint arms of a Jordan arc, using the existing Gamma.TerminalR2 lemmas. Different-cut cases use `Gamma.actual_two_cut_interiors_disjoint` and the interior-point theorem. Explicit hypotheses specify the normalized normals and their containment in each actual cut; the physical transport bridge is not assumed proved.

Vertex.lean uses three barycentric charts on the equilateral triangle. Their common squared metric is 4(u²+uv+v²). For two rays the coordinate bounds give the sixty-degree cone inequality. A positive square cannot have three mutually diametral points. For a coincident triangle apex, the actual uniquely owning piece contains a relative ball by finite closedness and exact coverage; two short side rays belong to it. Applying the square diagonal projection inequality to these rays forces a ≤ 2u+v and a ≤ u+2v. Together with u,v ≥ 0, u+v ≤ 1 and squared distance 4(u²+uv+v²)=2a², these contradict the exact height bounds (a=equalAreaSide). The three-case argument uses Alpha.triangleCorners_unique and actual motion distance invariance. No angle-branch/trig inverse or extra regularity assumption.

Square.lean uses the four open half-perimeters between antipodal corners, each connected by an explicit continuous two-edge parametrization. Each must contain a genuine exterior junction, otherwise Alpha.outer_arc_one_owner and closedness give one owner containing both opposite corners. Opposite open half-perimeters are disjoint; two points meeting all four must lie on opposite open sides. This supplies the exact provider rather than a weakened location statement. Four half-perimeters are geometric arcs, not an enumeration of dissection models.

Terminal.lean proves that three triangle tips concentrate in a single component even if one component lacks the angle congruence; the degree-excess identity and at most one trivalent vertex then force a three-leaf tree of rank zero. `other_component_branchless` gives the consequence for the remaining components. This uses abstract finite component sums, not a finite residual or a catalogue of models. The arguments for actual components must still be derived from the physical geometry, not postulated as a provider.

## Dependencies and unresolved proof obligations

Existing base results (unchanged): Eta.upper, prior Eta area/rigidity development, Alpha.triangleCorners_unique, Alpha.outer_arc_one_owner, Alpha.placedClosed, Gamma.TerminalR2 arc/normal lemmas, Alpha.jordanPieceTopology, common StraightClosure contracts. The new proofs do not rely on a completed new role theorem. No change to shared APIs requested at this checkpoint.

Remaining certifiedStraightTerminal bridge:
1. Construct finite actual bipartite nonflat straight-corner graph from selected maximal intervals and the true source/target incidences; prove local degree and angle balance, with at most one exceptional component under TwoBadTriples.
2. Derive the component counts, all balance equations, and one degree-three vertex, then j_T=3 and j_S=2 and the two square-tip paths. Prove the selected-segment endpoint constraints and exclusion of through vertices.
3. Construct whole-interval matches and alternating endpoint traces using actual rigid motions and geometric overlap; derive the two distinct triangle-side inward normals of length equalAreaSide from a whole square side. No assumption of FiniteResidual.
4. Normalize the actual pair by an equilateral-triangle symmetry, justify full cut assignments, then apply the existing/new actual-cut contradiction. The component arithmetic and normal endgame are not by themselves a proof of the provider.

## Dedicated CI and audit

Workflow: .github/workflows/dudeney-curved-eta-v5.yml (branch-specific; common workflow unchanged). Uses fixed Lean and package manifest, pin/policy checks and explicit build of Eta.EnumerationFree.Terminal, then Audit.lean. The audit collects transitive axioms of all declarations defined in the new Eta.EnumerationFree modules, including generated declarations; allowed list is propext, Classical.choice, Quot.sound. Exact provider types checked. The code contains no intentionally introduced proof placeholders or extra axioms.

- Base common dedicated run [47735329058](https://github.com/tara-sooo/math/actions/runs/47735329058) succeeded.
- First role run [47744470907](https://github.com/tara-sooo/math/actions/runs/47744470907/job/146382999575) at 99d7249: pinned installation, cache, input/policy checks passed; dependencies built, Geometry.lean failed at lines 219 and 233 because unspaced comparison notation was parsed ambiguously. Individual axiom outputs for asymmetricNormalCrossing, actual_asymmetric_cut_normals_impossible and coincident_apex_barycentric_impossible were exactly [propext, Classical.choice, Quot.sound]; cone theorem depended on the failed earlier declaration (sorryAx from elaboration recovery). The full audit was skipped; this is NOT a passing build.
- Repaired comparison notation in all three geometry modules and provided explicit coordinate inequalities at 703db647, accf8bd6, c5f0cb65. Added square and terminal targets to build/audit.
- [Run 47745785649 / job 146398026214](https://github.com/tara-sooo/math/actions/runs/47745785649/job/146398026214) completed with failure on Vertex.lean. Geometry.lean built (8834/8838 jobs); asymmetricNormalCrossing, actual_asymmetric_cut_normals_impossible, square_diameter_cone_impossible and coincident_apex_barycentric_impossible all reported exactly propext, Classical.choice, Quot.sound. Vertex failed on unused binder, incomplete conjunction tactic, three unnecessary sequence-focus lints and two projection arithmetic proofs (inferred sqrt expression differed syntactically from equalAreaSide). Full audit skipped.
- Commit `b0d96892ae41f026a6b72b17aad1c8ba2e419cf9`: repaired all seven logged Vertex errors without changing the theorem statements. [Run 47751013517](https://github.com/tara-sooo/math/actions/runs/47751013517) passed pins and policy; cancelled during build after the next source repair.
- Commit `21e7a669bbfdcbf9944b320c771f1e0378204525`: inspected pinned Mathlib DenselyOrdered.lean, corrected closure_Ioo to use a ≠ b, made square frontier conjunction splitting and negation handling explicit. Both changed source blobs read back exactly.
- [Run 47751331812 / job 146404695901](https://github.com/tara-sooo/math/actions/runs/47751331812/job/146404695901) passed pins and policy and built Geometry (8833/8838) and Vertex (8836/8838). Both Vertex results, noOppositeSquareCorners and coincident_tip_diagonal_impossible, reported exactly propext, Classical.choice, Quot.sound. Square failed at halfPath_end_dist (norm_num normalizes 0-s to -s before rewriting max) and four unreachable fallback tactics in halfPath_open_region. The full audit was skipped.
- Commit `835b0268728c82f592a1af2828cb12ed75237593`: normalized the endpoint max hypothesis to max (-s) 0 and removed the four unused fallback tactics, retaining the successful tactic branches. Exact source readback verified. [Run 47752441988](https://github.com/tara-sooo/math/actions/runs/47752441988/job/146408157174) succeeded: 8838 build jobs, 67 audited declarations, only propext, Classical.choice and Quot.sound; pins and policy passed.

No existing role branches, common definitions, or dependency pins were changed. Existing upper-bound development is retained above.


## Straight-terminal continuation (2026-12-07 JST)

The verified baseline remains `835b0268728c82f592a1af2828cb12ed75237593` (run 47752441988). The continuation is confined to Eta/EnumerationFree/Terminal.lean. The first continuation checkpoint `3bc7acadcb116a3d1e0b6b8f655f03636894fd9a` failed compilation in [run 47755606761](https://github.com/tara-sooo/math/actions/runs/47755606761). The graph definition, degree upper bound, internal-boundary cut-union membership, and cut-intersection endpoint lemma individually reported only the three standard axioms. Other declarations depended on failed proofs and the full audit did not run. Subsequent repairs and the tight junction count lemma are at `5bfe52905e6cd42a15c89b4a66973a9315ae20e7`. [Run 47756891374](https://github.com/tara-sooo/math/actions/runs/47756891374) is in progress. The new continuation is not yet a fully verified addition to the baseline.

### Construction and proof compression

- `selectedEnds`, `straightCorners`, `straightSites`, `actualStraightGraph`: finite intrinsic endpoint-derived corner edges and actual physical source/target sites. Deduplicate by intrinsic point (owner plus boundary point), not by the two physical endpoint sites; thus parallel edges of distinct owners are retained. `straightAt_card_le_owners` bounds the actual vertex incidence by its physical owner count.
- `open_boundary_path_has_junction` is independent of the selected graph and applies to any continuous exterior path with endpoints that cannot share an owner. The triangle side specializations and the already proved square half-perimeter obstruction yield lower bounds of three source and two target junctions.
- `junction_triple_budget`, `total_triple_budget`, `twoBad_unique_remaining_triple` use the actual port identity, including exterior double junctions; the total number of triple sites is at most three. The possible remaining nonbad triple is unique. The additional `three_triples_force_junction_counts` derives j_T=3 and j_S=2 directly from existence of three triple sites and the port budget. These statements do not yet prove that a third triple exists, or that every exceptional graph component contains it.
- `four_parametric_arms_not_in_two_cuts`, `crossing_not_in_cut_union`: for two sequential simple cuts meeting only at endpoints of the second, four disjoint arms at a common point cannot lie in the union. Restrict each arm to an initial subarc avoiding the finite other meeting points; connectedness forces its assignment to one of the two arcs locally. Each arc can contain at most two arms, and the second arc at an endpoint cannot contain two. Therefore global assignment of each complete normal to a single cut is unnecessary.
- `heightBary`, `sideNormal`, `sideNormals_cross`: signed distances to the three side lines sum to h=sqrt(3). Inward displacement of length r changes its own coordinate by r and both other coordinates by -r/2. The two normal intersection parameters solve a two-by-two linear system; endpoint containment and the asymmetric length inequalities ensure strictly interior parameters for any distinct side indices. This removes the need to construct a triangle symmetry and conjugate the whole dissection.
- `sideNormal_boundary_mem_cut_union` uses actual owner boundaries, the fact that an interior boundary point cannot have a unique owner, and closedness of the cut union. `actual_equal_normals_boundary_impossible` combines this with the crossing theorem and 3a>2h. It takes two actual whole inward normals of length a on different triangle sides, each contained in an actual piece frontier. It does not assume a finite residual or a global cut assignment.

### Remaining proof obligations and dependency interface

`Eta.certifiedStraightTerminal : CertifiedStraightTerminal` is still not supplied. The exact target has no additional hypotheses beyond IncidenceGeometry, SkeletonCertificate, and TwoBadTriples. Required bridges:

1. Prove that distinct selected maximal straight intervals meeting at an endpoint really give two nonflat germs in either placement; establish the converse at marks, and ordinary transfer of both germs. The finite graph above does not yet prove this local characterization.
2. Derive local degree and angle balances from the geometric sector family, including genuine sector-angle invariance under reflections, the two possible straight germs at an ordinary or single-junction site, the absence of corners at bad triples and the unique possible exceptional site. Transfer the abstract leaf/excess identity to actual connected components. Then derive the tight junction counts and two square-tip paths.
3. Prove absence of true straight-through passes, construct the whole-selected-interval pairing, and track the two distinct endpoint paths from a full square side. The decisive conclusion is two length-a inward normals on distinct triangle sides, contained in actual piece boundaries. It would discharge the final geometry bridge above without any global symmetry or global cut-assignment proof.
4. Integrate the exact provider, compile, and audit all declarations.

No API change is made. In particular neither WholeArcPartition (which requires FiniteResidual) nor any finite dissection-model enumeration is invoked. A potential cross-role lemma would express intrinsic equality of actual oriented sector angles for two nonflat straight germs under an actual placement isometry, allowing interchange of incoming/outgoing when orientation reverses. The present SectorFamily fields give trig equations and total angle sums, but proving the orientation/inside-side correspondence for the same piece remains necessary; it is not an added provider hypothesis.


### Exact candidate local-angle bridge (proposal, not a new axiom)

A useful intermediate theorem would be the following predicate, proved from the existing geometry rather than appended as a field to the target:

```lean
def StraightCornerAngleSupply : Prop :=
  ∀ (D : Three) (I : Incidence D) (J : IncidenceGeometry I)
    (F : Skeleton I), Beta.SkeletonCertificate F →
    ∃ θ : IntrinsicPoint D → ℝ,
      (∀ p, StraightCorner F p →
        0 < θ p ∧ θ p < 2 * Real.pi ∧ θ p ≠ Real.pi) ∧
      ∀ (c : Placement) (x : Plane), (actualOwners D c x).Nonempty →
        ∃ r : ℝ, 0 < r ∧ ∃ S : SectorFamily D c x r,
          ∀ (p : IntrinsicPoint D) (hp : physical c p = x),
            StraightCorner F p →
            (S.sector ⟨p.owner, hp ▸ J.actualBoundary c p⟩).angle = θ p
```

This is a proposed lemma interface only. It permits coherent choices of sector families rather than asserting equality for arbitrary orientation choices. In addition to this lemma, the missing local straightness and flat-pass characterization must still be proved. The exact common CertifiedStraightTerminal predicate and its existing provider contract have not changed.

### CI repair history

- Run 47755606761: fixed dependencies/policy passed; Terminal failed on one unreachable tactic, normalization of the apex coordinates and positive-side disjointness, an unqualified difference-subset identifier, multiplication-by-zero simplification in the perpendicular identity, concrete Fin-index normalization in side root bounds/two-coordinate uniqueness, unreduced true branches of the normal equations, explicit PiLp continuity parameters, and explicit placement inference. This was a failed module build, not a successful audit.
- `f1e56c425d95d679d0c6c391e182601b00d87634`: opened Set, made graph membership and classical instances explicit, refined the side-frontier tactic, and added `three_triples_force_junction_counts`.
- `5bfe52905e6cd42a15c89b4a66973a9315ae20e7`: repaired the remaining logged errors; remote Terminal.lean readback matches exactly (blob e1d1c646bdc7d67f72a0fdbfdd32f4c88536b2b3). Dedicated run 47756891374 is in progress. No final successful continuation audit is claimed.


- [Run 47756891374 / job 146422266807](https://github.com/tara-sooo/math/actions/runs/47756891374/job/146422266807) passed pinned installation, dependency cache and policy checks. Terminal.lean had exactly one remaining diagnostic, at 252:14: unreachable `all_goals rfl` after the first triangleSidePoint_endpoints case had already closed. All 16 printed axiom checks in Terminal.lean, including the triple budget, tight junction counts, four-arm obstruction, arbitrary-side normal crossing and actual_equal_normals_boundary_impossible, reported exactly [propext, Classical.choice, Quot.sound]. The module build failed on that linter diagnostic, and the full audit was skipped.
- Code repair `2d55771152e76ca30bfac52d64fe22dd2aab720f` removes precisely that one redundant tactic line (Terminal blob 6bf2349399a26942bfa50d63f6b353d6651858d7); exact remote readback verified. All theorem statements, remaining proofs, pins and audit settings are unchanged. Dedicated [run 47761123410](https://github.com/tara-sooo/math/actions/runs/47761123410) is in progress at recording. Full audit success for the continuation is not yet confirmed. The exact CertifiedStraightTerminal provider remains open as described above.


- [Run 47761123410 / job 146435567790](https://github.com/tara-sooo/math/actions/runs/47761123410/job/146435567790) passed pinned installation, cache and policy checks. Its only three source diagnostics were unnecessary sequence-focus tactics at Terminal.lean lines 251, 253, 256 (triangleSidePoint_endpoints). All 16 printed Terminal axiom checks again reported exactly [propext, Classical.choice, Quot.sound]. Full module build failed on lint and the comprehensive audit was skipped. Code repair `773f2e92b1318832617431f3dd4c913473605937` replaces precisely the three `ext l <;> fin_cases l` sequences with semicolon sequencing as directed by the linter (Terminal blob 3b96b2218eb6ce5234d0d3628dff68ac7439193d). Remote source readback verified. No theorem statements, proof obligations, pins, lint rules or audit settings changed. [Run 47764497930](https://github.com/tara-sooo/math/actions/runs/47764497930) in progress at recording; full build/audit pending.
