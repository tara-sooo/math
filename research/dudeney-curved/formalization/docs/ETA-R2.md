# Eta — round two: half-boundary area rigidity

Fixed common base: `952f0374fccf760e4f55b4827eb86d8782cd85cc`.
Code checkpoint: `36b94634586d3c3fb9426dc0e0a9a98b66258cec`.

## Intended conclusions (proof scripts submitted, final build pending)

* `CurvedDudeney.Eta.smallScaleRigidity : SmallScaleRigidity`
* `CurvedDudeney.Eta.squareSideRigidity : SquareSideRigidity`
* `CurvedDudeney.Eta.jordan_dissection_volume` for finite Jordan dissections of closed outer sets with null frontiers.

The proof does not require an individual Jordan boundary to have zero area. It does not use an assumed cut extraction or any new provider premise. The arbitrary-compact-piece generalization is not used.

## Proof architecture

1. TripleContact.lean: extend the boundary homeomorphism from the unit circle by the existing Alpha/Schoenflies API; transport the closed disk via bounded complementary components. Distinct radial spokes from a disk center meet only at the center, and their nonendpoint points lie in the piece interior. Regular closedness excludes another piece's interior from touching the entire closed piece. Three distinct common points of three pieces would therefore construct an actual `Graph.IsArcK33`, contradicted by the pinned `Schoenflies.Graph.K33Land` theorem. The common intersection is contained in at most two points.
2. HalfWeight.lean: the multiplicity-at-least-three set is a finite union of those intersections (indexed by injective maps Fin 3 → Fin k). A point of the outer interior with a sole closed owner lies in that owner's interior by finite closedness and exact cover. Away from the outer frontier and triple set the sum of half-boundary weights is exactly the outer indicator: either one interior owner or two boundary owners. The weights are measurable, and both exceptional sets have measure zero. Integrate the a.e. equality, then use Mazur–Ulam, linear orthogonal volume preservation, translation invariance and homeomorphism invariance of interior to transport each weight integral. This works for either orientation and every finite k.
3. RoundTwoImpl.lean: use the existing exact coordinate halfspaces to prove convex outer frontiers null; compute rectangle area via the Euclidean/product-volume equivalence and the real box formula. A half-turn divides the 1 by sqrt(3) rectangle into congruent halves with overlap on a null line; reflection in x=1 gives the audited equilateral triangle. The exact triangle volume is sqrt(3), square volume s². Positivity gives s = equalAreaSide. The small-scale statement is a specialization of the proposed full finite-Jordan statement.

## Verification checkpoint

* Source files committed and read back byte-for-byte. No modification of Eta.lean (including Eta.upper), Statement.lean or pinned toolchain/dependency manifests. New implementation is imported from CurvedDudeney.lean, explicitly included in the dedicated mandatory build step, and the four principal results are required by Audit.lean and the policy script.
* Dedicated run [47350714255](https://github.com/tara-sooo/math/actions/runs/47350714255) and older-code run [47351378040](https://github.com/tara-sooo/math/actions/runs/47351378040), job 145104407549: pinned install/cache, audited Statement, and first-party contracts/raw kernel tests passed in the latter. Full build failed with four diagnostics in TripleContact.lean: equality transport direction, a negation field projection, unnecessary simpa (warnings as errors), and rewrite through a local set alias. The current code repairs all four. The erroneous elaboration printed sorryAx; this is NOT an accepted audit and no explicit sorry/admit/new axiom is present in the source.
* Latest code run [47353189724](https://github.com/tara-sooo/math/actions/runs/47353189724) was queued at checkpoint; intermediate corrected run [47352178298](https://github.com/tara-sooo/math/actions/runs/47352178298) was also queued. Local Lean is unavailable. No successful full build or clean final axiom audit has yet been established for the new theorems. Do not treat the new statements as verified, or merge as a completed provider, before those checks pass.
* Earlier accidental tree-only commit 38149236371a5ecca47fa20eb35bae5e35dd06ee on the newly created eta branch was immediately rolled back with a branch-specific lease to 4a537f5be1d1d85698bd274373239deab94f10c4; intended changes were reapplied via per-file commits. The common branch and other roles were not changed; compare against the fixed base confirmed only intended paths changed.

## Reproduction

From the formalization directory with pinned dependencies:

```sh
lake build CurvedDudeney.Eta.RoundTwoImpl
lake build
lake env lean Audit.lean
```

Use the dedicated Curved Dudeney formalization CI for the actual policy and transitive axiom audit. The separate repository-root Lean workflow has an unrelated pre-existing failure and is not the dedicated check.
