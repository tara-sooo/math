# Curved Dudeney — independent statement audit

2026-12-04 JST. This branch is based on the fixed final paper-proof report
[`047bbac73e6f40421a617ca027ab0bd9cf4a62c8`](https://github.com/tara-sooo/math/blob/047bbac73e6f40421a617ca027ab0bd9cf4a62c8/research/dudeney-curved/strategy-audit/round-13-angle-trace-closure.md).
It changes neither the four role branches nor the strategy-audit or proof-compression branches.

## Deliverable

[`Statement.lean`](Statement.lean) proposes the exact target definitions in the namespace
`CurvedDudeney`. It imports Mathlib only and is deliberately independent of the proof architecture.
`MinimumFour`, `LowerBound`, `UpperBound`, `ArbitraryScaleLowerBound`, and
`SquareSideRigidity` are propositions, NOT theorem declarations already proved.

Intended mathematics: T is the closed equilateral triangle of side 2; S is the closed square
of side the positive fourth root of 3. Each piece is the closed bounded region of an arbitrary
Jordan curve, with its boundary included. Exactly k such pieces cover T, and their individually
congruent images cover S. Their ambient interiors are pairwise disjoint in each placement.
Boundary intersections (including positive planar measure) are allowed. Isometries may be
preserving or reversing, with arbitrary translations and glide reflections. No smoothness,
rectifiability, null boundary, finite perimeter, finite intersection count, tangent, or finite
seam graph assumption is part of the problem. Such facts, if used, must be derived.

Fixed coordinates of T and S are intentional: an independent global placement change of each
outer polygon can be absorbed into the unrestricted piece isometries. Verify that equivalence.
The disk-image definition is chosen to be concise and compatible with homeomorphic-disk APIs.
Do not silently restrict the original curve-plus-bounded-interior model to a smaller class.
An embedding of the compact closed disk is homeomorphic onto its image; the equivalence in
both directions with the intended Jordan-region definition must be justified. Explicitly
check nonempty ambient interior, closure of interior, and the boundary identification.

The fixed-side minimum is the primary target. The variable-positive-side lower bound is a
separate target; the area-rigidity proposition is a proposed auxiliary lemma. Do not use
ordinary additivity of area of closed pieces merely from disjoint interiors: a Jordan curve
can have positive area. The earlier half-boundary-weight argument I1 is relevant.

## Request to independent statement auditor

1. Compile the proposed Lean definitions in an explicitly pinned Lean/Mathlib workspace.
   The present authoring environment has no lean/lake executable; no compilation is claimed.
   From a suitable Mathlib workspace, run
   `lake env lean /absolute/path/to/research/dudeney-curved/statement-audit/Statement.lean`.
   Record the exact toolchain and mathlib revision, compiler output, and repairs. No new
   root build configuration or large dependency installation is needed just to publish this draft.
2. Audit the exact semantics independently of whether the paper proof is correct. Verify the
   metric on Plane, the two coordinate polygons, the closed unit disk, continuity and
   injectivity on the subtype, set equality, ambient interior disjointness, the cardinality
   of the pieces, and all Euclidean isometries (including reflections/glides).
   Test pathological cases and whether empty, zero-dimensional or overlapping pieces sneak in.
   Check k = 0, 1, 2, 3, 4 and the distinction between exactly k and at most k.
3. Compare the closed-disk embedding formulation to a direct arbitrary-Jordan-curve
   formulation with its bounded complementary component. Prefer actual existing Lean results
   for the equivalence; record their signatures, hypotheses and dependency versions.
   If equivalence is difficult to formalize, consider a different but mathematically equivalent
   definition. Do not add stronger hypotheses just to make the existing proof easier.
4. Compare the exact statement and polygonal subclass with the pinned Left to Solve statement
   and external reflection-inclusive polygonal theorem. The existing polygonal result is
   not itself a proof of the curved proposition. Audit the transfer of the explicit
   four-piece witness as well as the hypotheses needed when applying polygonal impossibility.
5. Recommend and implement the audited statement on an independent audit branch, with a
   focused note explaining any semantic changes. Separate definition elaboration/build from
   proofs of the actual lower/upper bounds. Report genuinely unproved equivalence/transfer
   lemmas as such. Do not insert axioms or hide missing proofs with `sorry`.
   Preserve the original draft, proof branches, and independent compression work.
   Commit the actual usable files and verify remote readback.

## Sources for the audit

- [Original curved-model specification](https://github.com/tara-sooo/math/blob/64ad78594d49b3e69d501db60c38a13a83f3ead5/research/dudeney-curved/README.md), §1.
- [I1/I2/I8 area, corner ownership, four-piece witness](https://github.com/tara-sooo/math/blob/71c8871b63d0d4be0e28702c150613c46951bc5c/research/dudeney-curved/round-02-synthesis.md).
- [Final paper-level lower-bound report](https://github.com/tara-sooo/math/blob/047bbac73e6f40421a617ca027ab0bd9cf4a62c8/research/dudeney-curved/strategy-audit/round-13-angle-trace-closure.md), including inherited proof inputs and audit limitations.
- [Pinned LtS polygonal A110312 statement](https://github.com/lefttosolve2/open-math-agents/blob/fad632af83f3720a53eeb3140142299ef4c8a61d/statements/oeis-a110312.lean).
- [Reflection-inclusive polygonal proof release](https://github.com/kanicoro0/triangle-square-dissection/releases/tag/v1.0.0).
- [schoenflies-lean](https://github.com/alonamaloh/schoenflies-lean):
  `Schoenflies/Curve.lean`, `Schoenflies/JordanClosed.lean`,
  `Schoenflies/JordanSchoenflies.lean`. Candidate for Jordan–Schönflies
  equivalence and topology. The repository was previously inspected at a Lean/Mathlib
  v4.32.2 configuration; pin the actual revision before reuse.
- [rkirov/jordan_pick](https://github.com/rkirov/jordan_pick), alternative Jordan-curve APIs.
- [Research lane](https://github.com/tara-sooo/ChatGPT-Context/blob/main/context/active/ai-math-lean--dudeney-curved.md).

No new lower-bound proof, equivalence proof, or Lean verification is claimed in this draft.
The purpose is to settle the intended theorem before expensive proof implementation.
