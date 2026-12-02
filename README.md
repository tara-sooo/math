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
lake env lean CheckClaims.lean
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
- `RandomPascal/Upstream/`: five MIT-licensed upstream source modules, with imports adapted and original notices preserved. `Mean.lean` also adds a positive-prefactor variant.
- `RandomPascal/ProbabilityBridge.lean`: connects the new local inequality to the upstream row transition and expected-mean divergence.
- `RandomPascal/Conditional.lean`: finite potential bounds, initial values, and the conditional target statements `mean_diverges_one_fifth` and `mean_diverges_extended`.
- `CheckClaims.lean`: prints those statements and their axioms after a successful build.
- `VerifyPascal.lean`: executable checking the expected plane/ray counts
  and all integer inequalities.

To obtain a complete Lean proof:

1. Compile and repair the source; check the axioms of each theorem.
2. Prove exact integer/real evaluation and Bernstein coefficient correspondence.
3. Prove the hyperplane arrangement is sufficient, and every relevant cone's
   extreme rays are enumerated by the cross products.
4. Prove acceptance of the finite certificates in Lean (e.g. a proof-producing
   or verified reflected checker), and establish interval coverage.
5. Compile and check the newly ported probability model, bridge, potential
   bounds, and conditional divergence statements. Discharge the three local
   certificate hypotheses using steps 2–4 to obtain the unconditional theorem.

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
`TheoremB.lean` is specialized to a different potential. The five upstream modules have now been ported to `RandomPascal/Upstream/`
with full MIT attribution and original Git blob IDs in their headers.
They must still be checked under this repository's user-selected v4.33.1.
The upstream certificate uses generated proofs for 688 sign regions;
the larger certificate here motivates a reusable geometry/reflection proof.

## Current conditional theorem

`RandomPascal.mean_diverges_one_fifth` has three explicit hypotheses: the
local inequalities on [0.200,0.203], [0.203,0.206], [0.206,1]. Its conclusion
is divergence of the expected mean in the upstream probability model, for
1/5 ≤ p ≤ 1. The analogous extended statement starts at 0.19964. The
initial row potentials computed directly from the certificate coefficients
are 6829294/200000, 7546158/200000, 2039196/200000; corresponding Lean
proof scripts are present but not yet compiled. The new bridge does not
use an assumed positive potential at every row: it uses the positive initial
value, the positive local drift, and a linear upper bound on row mass.
All new and adapted Lean source remains uncompiled in this environment.

## Local certificate formalization in progress

The conditional proof passed Lean/mathlib v4.33.1 in [CI run #32](https://github.com/tara-sooo/math/actions/runs/46788254873) at commit e98724d. Both conditional target theorems use only propext, Classical.choice, Quot.sound. The older uncompiled-status notes refer to earlier snapshots.

New proof drafts: `IntegerBridge.lean` (integer scaling, Bernstein and checked-array soundness), `Polyhedral.lean` (finite sign cells, active tangent perturbation and extreme-point lifting), `SignLinearity.lean` (raw arrangement makes the gap linear on each cell), and `FastChecker.lean` (cached evaluator and equivalence to original checker). New modules require CI validation. The executable now checks both original and extended intervals with `--all`. CI runs it after building the proof library. Native execution success alone is not kernel-verified finite acceptance.

Outstanding: validate new modules; connect raw planes to normalized filtered planes; extract three independent active normals and prove completeness of cross-product enumeration and deduplication; certify finite acceptance in Lean; discharge the conditional hypotheses. No unconditional threshold theorem yet.

## Extreme-ray completeness and finite proof attempts

The full local reduction and original executable passed [run #56](https://github.com/tara-sooo/math/actions/runs/46802242224), snapshot db9b13f. New draft modules `ActiveRank`, `Normalization`, `RayEnumerationCore`, `RayEnumeration`, and `PlaneCoverage` aim to prove `extremeCovered_certified` for a proof-friendly equivalent enumeration strategy. The new enumeration preserves every eligible ordered triple using HashSet insertion and membership lemmas; its actual output acceptance is tested separately, without assuming equality to the previous executable's array. `NativeAcceptance` uses `decide +native` to try to establish all four acceptance facts (not kernel-only). `Complete` combines these with coverage to state `mean_diverges_ge_19964` and `mean_diverges_ge_one_fifth` without local hypotheses. `CheckComplete.lean` audits dependencies. `KernelProbe.lean` separately attempts `decide +kernel` for cert3, the smallest full certificate. The default library builds geometry first; CI independently attempts native acceptance and then the final claims, followed by the bounded kernel experiment. New proof drafts and new enumerator acceptance remain unverified until CI results. A successful native decision proof would still have a native-evaluation trust dependency; do not claim the standard-axiom-only unconditional theorem from it.

## Standard-axiom-only target (supersedes native proof attempt)

The native-decision proof path is abandoned: Lean 4.33.1 introduces a generated axiom for the computed result, so it does not satisfy the standard-axiom-only goal. Run #72 was cancelled after the native step ran for about 32 minutes without a result. The cause of the runtime increase is not established. Ordinary proof builds are now independent of large computations. Complete.lean and CheckComplete.lean expose and audit the remaining concrete Boolean acceptance hypotheses, without importing NativeAcceptance.lean. Historical native experiments are not part of the proof build. The next finite-verification approach is bounded kernel reduction of small closed arithmetic blocks, with an ordinary proof combining the blocks into complete coverage and acceptance; feasibility and performance have not yet been demonstrated.
