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


## Round two — unreduced shared-model checker (checkpoint)

Fixed base: `952f0374fccf760e4f55b4827eb86d8782cd85cc`. Implementation checkpoint: `d2769de33f105f9a532d71443226ca6d363f8cfc`.
Branch: `research/dudeney-curved-formalization-r2-epsilon`.

**Status: implementation candidate, kernel acceptance pending.** The target type is unchanged:
`CurvedDudeney.Epsilon.roundTwoFiniteClaim : FiniteClaim sharedModels Admissible`.
The original direct-table route was replaced by a compressed checker, with
`roundTwoChecked : fastSharedCheck = true` and a proposed soundness bridge
`fastSharedCheckerSound`. No 294-model symmetry reduction or model-count assumption
is used. No change to shared model, admissibility, or Delta generator definitions.

### External computation (not a Lean theorem)

| f | Models | Positive covers | Missing-event pairings | Palette-ok | Survivors |
|---|---:|---:|---:|---:|---:|
| 0 | 496 | 9120 | 28136 | 16848 | 0 |
| 1 | 942 | 74064 | 512028 | 341712 | 0 |
| 2 | 312 | 325944 | 5841368 | 3884664 | 0 |
| Total | 1750 | 409128 | 6381532 | 4243224 | 0 |

The external generator emits 139596 per-model support entries, with 10048
distinct supports grouped by 7/8/9 rows (570/3340/6138). Greedy coverage uses
297 dual hints (50/117/130 respectively). These are untrusted numerical hints.
The generated hint source was regenerated and compared exactly with the
remote committed source. Reproduction:

```sh
node CurvedDudeney/Epsilon/build-r2-hints.mjs
```

### Implementation and proof obligations

- `FastCover.lean`: charge-pruned subset enumeration; cached block masks/ranks;
  streaming cover traversal; proof candidates for exhaustive fiber coverage.
- `CertifiedHints.lean`: independently check every signed row-column type
  against each hint's bitmasks and demand sign; prove the mask test implies
  actual support rejection using the existing dual soundness theorem.
  Closed hint checks split into chunks of at most 12 hints.
- `FastCheck.lean`: cached compatible pairing alternatives, sorted pivot order,
  existing pairing and palette soundness lemmas, and proposed fast checker
  soundness for the original Admissible.
- `FastUniverse.lean` and `RoundTwoProfileData.lean`: budgeted profile enumeration,
  proposed inclusion of the unchanged Delta profiles, and kernel equality
  checks of the literal profile lists. Seven triangle and 142 square profiles.
- `RoundTwoT* .lean` (without the space): the 994 profile pairs use
  `Delta.modelsFor` itself, with groups split into at most five models for
  expensive closed evaluations. `RoundTwoImpl.lean` combines the proposed
  proofs into the target on sharedModels.
- `FastBench.lean`: separately timed closed model checks.

The default import graph and named axiom audit now require
`roundTwoFiniteClaim`; dedicated CI explicitly builds the full checker and
records `/usr/bin/time -v` for the full implementation target. No forbidden
proof shortcuts were intentionally introduced.

### Observed CI results

The initial round-two run [47351195581](https://github.com/tara-sooo/math/actions/runs/47351195581)
failed with Lean heartbeat exhaustion (200000) while elaborating
`RoundTwoHints.lean` at 103:159 and 226:134. The large literals were then
split into at most 12-entry definitions (commit `c620cd2ea4bd8a6b8f1095f9504aa77dd1d5e0e6`),
rather than relying solely on increased heartbeat limits.

At the checkpoint, runs 47353283005, 47353331670 and 47353475044 were still
running and their completed logs were not available. The current implementation's
[mandatory CI run 47356233575](https://github.com/tara-sooo/math/actions/runs/47356233575)
was queued. No new round-two closed model check, complete build, elapsed
successful full evaluation time, or final theorem axiom dependency has been
confirmed. The previous round's audited sample is not counted as a round-two
result. The final theorem is a proof candidate, not yet an established result.

Remaining work: obtain actual kernel build diagnostics, repair any failed
proofs, complete every shard evaluation, then verify the mandatory audit and
record observed full-evaluation time and axiom dependencies. Do not merge as
a completed finite claim before those checks pass.


## Round two — continuation, 2026-12-05 JST

**Status: general fast checker accepted by Lean; full closed theorem not yet accepted.**

The following are reproducible successful builds, not external numerical
claims:

- Commit `6b06cbf70401762f1adab29ffd9ff1f961c45da2`,
  [epsilon-core job 145160598352](https://github.com/tara-sooo/math/actions/runs/47367334931/job/145160598352):
  8674 jobs, wall time 79.85 s for `lake build +CurvedDudeney.Epsilon.RoundTwoCheckBase`,
  max RSS 8,554,244 kB. FastCover 3.9 s; CertifiedHints 32 s; CoverDual 2.7 s;
  FastCheck 2.8 s; RoundTwoCheckBase 2.6 s.
- All 297 compressed hints pass the closed `hints7_checked`,
  `hints8_checked`, `hints9_checked` theorems. The successful named axiom
  outputs for `coverScan_sound`, `certifiedReject_sound`,
  `coverDualReject_sound`, `fastCheckModel_sound`, and
  `fastSharedCheckerSound` contain only propext, Classical.choice, Quot.sound.
  In particular the soundness bridge applies to the actual sharedModels.
- Commit `5a58fddb35d851a809edf07f68e4a214beecccab`,
  [epsilon-core job 145168951761](https://github.com/tara-sooo/math/actions/runs/47369700491/job/145168951761):
  the structural pivot insertion/sort permutation proof and updated checker
  also build successfully. FastCheck 4.0 s, RoundTwoCheckBase 3.8 s,
  total wall time 108.34 s, max RSS 8,567,948 kB. The same named checker
  soundness outputs use only the three standard axioms.

The new CoverDual test uses a superset of all compatible signed columns
and only negative-demand hints before pairing. Terminal testing tries the
certified dual before palette. In the external independent enumeration,
201,848 covers with candidate mates yielded 125,708 such early rejections.
This is a performance diagnostic, not a Lean theorem about the counts.
Closed certificate, profile, and model-group proofs use the pinned Lean
4.32.2 `decide +kernel` mode (no native proof shortcut). There are 36
model shard modules and 1188 closed group proofs using Delta.modelsFor.
The CI now separates core, profile and model jobs, restores same-run
kernel-built artifacts and requires every stage for RoundTwoImpl and the
full audit, recording per-job wall time and RSS.

### Remaining failures and latest changes

- Original failing job [145123394867](https://github.com/tara-sooo/math/actions/runs/47356801861/job/145123394867):
  reported FastCover, CertifiedHints and profile proof/lint defects repaired.
- Run [47367334931](https://github.com/tara-sooo/math/actions/runs/47367334931):
  profile job 145160597816 and several shards received runner shutdown
  (exit 143). Bench job 145164632712 failed on both r2Bench938 and
  r2Bench0: the Decidable instance did not reduce to isTrue/isFalse.
  Thus successful core build and certificate validation do not establish
  any of these new closed model checks.
- Replace well-founded mergeSort in pivotOrder by structural insertion
  sort with a proved permutation invariant. The general checker with this
  change passed the second core build above. This addresses a possible
  source of blocked kernel reduction; closed evaluation must still test it.
- FastOwnerUniverse enumerates owner labels with local equality/inequality
  constraints during construction and proves ownerAny_eq and
  profilesStartingFast_eq against the unchanged original ownerTest.
  [Job 145168952245](https://github.com/tara-sooo/math/actions/runs/47369700491/job/145168952245)
  printed both named proofs with only standard axiom dependencies but failed
  on an unused simp argument (line 107). Removed that argument in
  `d091b5c2d739eb5218e83a07b28b310981cd4c4e`; the corrected module and
  profile equality computations require rechecking.
- Current code checkpoint `1070904755254c56bfbac9d616ca7c617e396dbd`, dedicated CI
  [47370407170](https://github.com/tara-sooo/math/actions/runs/47370407170).
  Prior structural-pivot benchmark job
  [145171417156](https://github.com/tara-sooo/math/actions/runs/47369700491/job/145171417156)
  is separate and was still running at the last check. Latest complete
  verification status is not yet success. Do not count the 1750 external
  models or 297 verified hints as 1750 accepted model proofs.

Remaining acceptance criteria: successful closed proofs for every actual
model shard; both profile equalities; RoundTwoImpl with
`roundTwoChecked` and `roundTwoFiniteClaim`; transitive final axiom audit;
dedicated CI success. No successful complete evaluation time is available.
No shared generator/contract or admissibility definitions were changed.
