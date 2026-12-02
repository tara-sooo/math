# Randomized Pascal triangle — Lean 4 formalization in progress

Target: for independent addition/difference coins with addition probability p,
prove divergence of the expected average of the first N rows for p ≥ 1/5.
The optional p ≥ 0.19964 extension is a separate certificate interval experiment.

This repository currently contains **uncompiled Lean source drafts**, not a
kernel-verified proof of the threshold theorem.

## Build

Lean and Mathlib are pinned to v4.33.1.

```sh
lake update
lake exe cache get
lake build
lake exe verify-pascal
# optional: lake exe verify-pascal --extended
```

The full ray checker is intentionally not run as part of a normal library
build. It uses exact integers and checks all rays, rather than skipping
reflections. Runtime and memory have not been benchmarked. A PASS from the
executable is not a Lean proof.

## Files and remaining obligations

- `RandomPascal/Framework.lean`: explicit three-coin expectation, cubic
  Bernstein positivity/polarization, telescoping of the local inequality and
  conditional geometric growth. Proof scripts have not been elaborated.
- `RandomPascal/Certificate.lean`: all three coefficient sets, generated
  from the pinned C++ file; exact integer ray checker and enumeration draft.
- `RandomPascal/Geometry.lean`: cross-product orthogonality and linear cone lifting conditional on a nonnegative generator decomposition.
- `VerifyPascal.lean`: executable checking the expected plane/ray counts
  and all integer inequalities.

To obtain a complete Lean proof:

1. Compile and repair the source; check the axioms of each theorem.
2. Prove exact integer/real evaluation and Bernstein coefficient correspondence.
3. Prove the hyperplane arrangement is sufficient, and every relevant cone's
   extreme rays are enumerated by the cross products.
4. Prove acceptance of the finite certificates in Lean (e.g. a proof-producing
   or verified reflected checker), and establish interval coverage.
5. Define the finite-row independent probability distribution, identify
   expectedWindowSum with the next row's expected potential, prove a uniform
   mass bound, and discharge the asymptotic mean-divergence theorem.

Source: [pinned C++ certificate](https://github.com/tara-sooo/ChatGPT-Context/blob/c251ac6c8d0d030bca599451648e8892922f65c4/artifacts/pleccative-math/verify_pascal.cpp).
Method builds on Vamshi Jandhyala, [A randomized Pascal triangle](https://github.com/jvvk/mathematics/tree/main/randomized-pascal-triangle).
No literature-priority claim. GitHub Actions is configured for a library build; no successful build has yet been observed. The full checker is not run by CI.

## Reuse of existing formalizations

Mathlib v4.33.1 already provides `closure_convexHull_extremePoints` in
`Mathlib.Analysis.Convex.KreinMilman` and `bernstein_nonneg`,
`bernstein.probability` in `Mathlib.Analysis.SpecialFunctions.Bernstein`.
The new draft lemmas `compact_cell_subset_of_extreme` and
`bernstein_weighted_ge` use these existing results. For ray completeness,
normalize a nonzero input by its mass, intersect each sign cone with the
unit-mass simplex, prove compactness and convexity, and show that its
extreme points are normalized enumerated cross products. This replaces
an independent general polyhedral generation proof.

The prior 0.232 result has a public MIT-licensed Lean formalization:
https://github.com/jvvk/mathematics/tree/main/randomized-pascal-triangle/lean
(upstream README reports Lean/Mathlib v4.34.0 and a successful isolated
build). Its `LeanProofs/RandPascal/Basic.lean`, `Sums.lean`, and
`Mean.lean` contain reusable finite-row probability definitions, three-coin
marginals, window sums, and the final asymptotic argument. The original
`TheoremB.lean` is specialized to a different potential. Upstream sources
have been inspected but not imported; any port must preserve MIT attribution
and be checked under this repository's user-selected v4.33.1.
The upstream certificate uses generated proofs for 688 sign regions;
the larger certificate here motivates a reusable geometry/reflection proof.
