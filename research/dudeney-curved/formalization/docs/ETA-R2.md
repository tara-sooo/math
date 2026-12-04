# Eta — round two: half-boundary area rigidity

Fixed common base: `952f0374fccf760e4f55b4827eb86d8782cd85cc`.
Verified code checkpoint: `ef1f0ea56ab873fc23ef5dccf7a510e867f2fc72`.

## Verified conclusions

* `CurvedDudeney.Eta.smallScaleRigidity : SmallScaleRigidity`
* `CurvedDudeney.Eta.squareSideRigidity : SquareSideRigidity`
* `CurvedDudeney.Eta.jordan_dissection_volume` for finite Jordan dissections of closed outer sets with null frontiers.

The proof does not require an individual Jordan boundary to have zero area. It does not use an assumed cut extraction or any new provider premise. The arbitrary-compact-piece generalization is not used.

## Proof architecture

1. TripleContact.lean: extend the boundary homeomorphism from the unit circle by the existing Alpha/Schoenflies API; transport the closed disk via bounded complementary components. Distinct radial spokes from a disk center meet only at the center, and their nonendpoint points lie in the piece interior. Regular closedness excludes another piece's interior from touching the entire closed piece. Three distinct common points of three pieces would therefore construct an actual `Graph.IsArcK33`, contradicted by the pinned `Schoenflies.Graph.K33Land` theorem. The common intersection is contained in at most two points.
2. HalfWeight.lean: the multiplicity-at-least-three set is a finite union of those intersections (indexed by injective maps Fin 3 → Fin k). A point of the outer interior with a sole closed owner lies in that owner's interior by finite closedness and exact cover. Away from the outer frontier and triple set the sum of half-boundary weights is exactly the outer indicator: either one interior owner or two boundary owners. The weights are measurable, and both exceptional sets have measure zero. Integrate the a.e. equality, then use Mazur–Ulam, linear orthogonal volume preservation, translation invariance and homeomorphism invariance of interior to transport each weight integral. This works for either orientation and every finite k.
3. RoundTwoImpl.lean: use the existing exact coordinate halfspaces to prove convex outer frontiers null; compute rectangle area via the Euclidean/product-volume equivalence and the real box formula. A half-turn divides the 1 by sqrt(3) rectangle into congruent halves with overlap on a null line; reflection in x=1 gives the audited equilateral triangle. The exact triangle volume is sqrt(3), square volume s². Positivity gives s = equalAreaSide. The small-scale statement is a specialization of the proved full finite-Jordan statement.

## Verification

* Dedicated CI [47364327450 / job 145149904357](https://github.com/tara-sooo/math/actions/runs/47364327450/job/145149904357) passed every step at the exact verified code checkpoint. Lean 4.32.2, mandatory build 8824 jobs, integrated build 8830 jobs, FIRST_PARTY_AXIOM_AUDIT_OK: 3041 declarations, policy checks passed. Completed 2026-12-05 00:31:57 JST.
* The named audit of `Eta.upper`, `Eta.triple_contact_finite`, `Eta.jordan_dissection_volume`, `Eta.squareSideRigidity`, and `Eta.smallScaleRigidity` reports exactly `[propext, Classical.choice, Quot.sound]` for each. All three requested conclusions are established, without additional proof parameters beyond their stated hypotheses.
* Previous code revision `2a5e084b4172f6bdd21ef41daffdd61ce16c290b` independently passed [47364097386 / job 145149096832](https://github.com/tara-sooo/math/actions/runs/47364097386/job/145149096832) with the same counts and audit results. The later code revision only changes the proof of a nonnegative triangle coordinate.
* Earlier [47353855979 / job 145113039223](https://github.com/tara-sooo/math/actions/runs/47353855979/job/145113039223) verified TripleContact and identified the remaining HalfWeight elaboration errors. Those were repaired using explicit exceptional-set normalization and the finite set's a.e. nonmembership theorem, and by transporting the weight through the three interior/boundary/exterior cases. TripleContact was not modified during this repair.
* Final source blobs: TripleContact.lean `0cf79f047c871d27473e2b37bf7fde934affb402`, HalfWeight.lean `50a4edd6831d2d90d31f97ac75787e499d137013`, RoundTwoImpl.lean `0ff32420701762aaf85617aff0ca66a94e3f087a`. No modification of Eta.lean (including Eta.upper), Statement.lean, shared contracts, or pinned toolchain/dependency manifests. New implementation is imported from CurvedDudeney.lean, explicitly included in the mandatory CI build, and its principal results are required by Audit.lean and the policy script.
* The earlier accidental tree-only commit 38149236371a5ecca47fa20eb35bae5e35dd06ee on the new eta branch was rolled back immediately with a branch-specific lease; intended changes were reapplied via per-file commits. The common branch and other roles were not changed. The final comparison against the fixed base contains only the intended eight paths.

## Reproduction

From the formalization directory with pinned dependencies:

```sh
lake build CurvedDudeney.Eta.RoundTwoImpl
lake build
lake env lean Audit.lean
```

Use the dedicated Curved Dudeney formalization CI for the actual policy and transitive axiom audit. The separate repository-root Lean workflow has an unrelated pre-existing failure and is not the dedicated check.
