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

