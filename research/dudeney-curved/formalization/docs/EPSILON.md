# Epsilon — finite checker checkpoint (2026-12-04 JST)

Status: **partial**. The general checker soundness and one actual generated-model finite claim have passed Lean and transitive axiom audit. The full closed computation is not established.

- Fixed common base: `eeaed35f54fcd36611679311caf10c5d21db2c18`. No shared definitions changed.
- Audited implementation: `28d3706a0ede513982caaa8c27d7d42df0ab25c9`, [CI 47285167816](https://github.com/tara-sooo/math/actions/runs/47285167816/job/144879982117). The Epsilon.lean blob at the current checkpoint is identical (7cc825e2dc897e3e153b0d3b19bce578c301cbfa).
- Lean 4.32.2, module build 11 s, sample273_checked elaboration 303 ms, FIRST_PARTY_AXIOM_AUDIT_OK: 1043 declarations. checkerSound, sample273_checked and sample273_finiteClaim depend only on propext, Classical.choice, Quot.sound. The dedicated build and policy checks passed.
- The 19-site stress run [47286138799](https://github.com/tara-sooo/math/actions/runs/47286138799/job/144883149631) had not completed at the checkpoint. Its theorem was separated from the audited default entrypoint; FullCheck includes model35.

## Logical checker

`CurvedDudeney.Epsilon.checkerSound` establishes CheckerSound for any list of Model × CertificateTable using the unchanged Admissible. Model partition traversal is exhaustive by fibers; the tests for charge, excess, even within-block and cross-block edge counts and positive touched rank follow from Admissible. Pair recursion follows the actual involution and both endpoint bits; all allowed actual pairings are covered. Prefix event tests are sound. The terminal palette rejection verifies that labels are preserved on all actual site links, then bounds their distinct values by the assumed palette. The terminal dual rejection checks the actual signed row columns even when the certificate lookup key collides or a supplied table is incomplete. Demand sign arithmetic and strict zero-demand obstruction are proved for positive metrics, counting each pair once. No optional early palette lower-bound pruning is used in Lean.

## Data and closed computation

`CurvedDudeney/Epsilon/generate.mjs` reproduces the reference R3 canonical models and external certificates (untrusted input). External counts: f=0 (40 models, 1136 positive covers, 4248 missing-event pairings, 2560 palette-ok, 0 survivors); f=1 (126,13193,86740,57208,0); f=2 (128,129892,2356828,1569180,0). Shared row-7/8/9 tables have 162/1015/3069 distinct supports. All 294 model literals and certificate chunks were remotely read back and matched their generated content.

From the formalization directory, regenerate data with:
```sh
node CurvedDudeney/Epsilon/generate.mjs --split CurvedDudeney/Epsilon
```

The independent sample theorem in Epsilon.lean is verified. The separate `CurvedDudeney/Epsilon/FullCheck.lean` is a full evaluation **attempt**, containing 294 individually named `by decide` declarations and an aggregate finiteClaim_generated. It has not been fully built or audited. It does not enter the default import graph. To attempt this target explicitly:
```sh
lake build CurvedDudeney.Epsilon.FullCheck
```
No successful full evaluation time is available. If the literal List/Finset search proves too costly, specialize the enumerator using precomputed admissible blocks, bitmasks, a least-options pivot or verified early palette bounds, maintaining the proved completeness invariant. Split evaluation into separate modules for parallel builds.

## Integration obligations

Delta's current unreduced model generator uses 1750 models; the data here use 294 canonical models. A Lean-verified relation carrying admissible cover, pairing, metric and Events across the reduction, or direct kernel evaluation of the exact unreduced list, remains necessary. The number of external survivors is not a proof. Do not use finiteClaim_generated as an established theorem until all closed evaluations and axiom audit succeed. No assertion of Delta.Coverage or the overall lower bound is made.
