# Epsilon v5 — finite linear systems and area obstructions

Base: `1c62850814f7c3e4ee95d5e7e7353588159b62f1` (dedicated CI 47735329058 success).
Paper: `6fb9fd39fa5b4b1c6ee1a0bc3e0b80bfd7c8121f`, COMPRESSED-PROOF §§6.2, 7.4; AUDIT §5; LEAN-PLAN §E; ROLES ε.
Branch: `research/dudeney-curved-formalization-v5-epsilon`.

Status: implementation candidate, dedicated CI not yet observed successful.
The previous epsilon and r2-epsilon branches used finite model checkers; these are compatibility assets only and are not imported by the new proof modules.

## Implemented
- PairLengths.lean: finite pair sum reindexing, actual side-pair real solution, separation over an arbitrary real subfield excluding the side scale, and decoding the separated row as a signed occurrence sum.
- Frames.lean: unit matrix action, fixed vector exclusion for a nonidentity rotation, surjectivity of the identity-minus-rotation endomorphism, explicit evaluation of d0 and d1, paired endpoint potential relation, face telescoping, zero composite, existence of an actual cross pair and d0 injectivity from a source-source pair with trivial fixed space.
- LengthBudget.lean: generic fiber reindexing and weighted side sum, actual perimeters, existence of a source-source pair from the strict perimeter inequality. No pairing enumeration.
- CoordinateRows.lean: general indicator row evaluation for a ring homomorphism; field chart from rational motion coefficients and actual side heads; actual coordinate vector; real affine rows from retained endpoints; all actual rows with explicit chart displacement and tip equalities; separated affine, exterior and tip equations. No assumed positivity/injectivity of separated coordinates.
- Surjectivity.lean: constructive surjectivity of d1 using a cross pair for the target sum and a source-source pair with trivial fixed space for the source sum; conditional exactness using the common dimension theorem.
- AuditDependencies.lean: inspect declaration types, proof bodies and inductive constructors transitively, rejecting dependencies on legacy enumeration/projection declarations and modules. Independent pair-length audit permits checking a smaller milestone even if later files fail.
- Audit.lean: transitive kernel axiom audit of all declarations in epsilon v5 modules. Allowed: propext, Classical.choice, Quot.sound.
- Separate branch-specific CI; no shared files or dependency pins modified.

## Provider status
- certifiedFirstArea: open. Aligned target coefficient/direction and tip equalities, and reconstruction of signed chains and owner/twin permutations from the actual synchronized diagram remain. Row encoding and decoding now have proof code.
- certifiedIdentityArea: open. Side-pair length system implemented; frame construction, source-source nonidentity rotation from physical lengths/tangents, and determinant decoding remain. Conditional d1 surjectivity and exactness have proof code. The zero composite and d0 injectivity (with explicit frame and fixed-space hypotheses) now have proof code.
- Shared finite separation, vector exactness and both area contradictions already supplied in the fixed base.

## CI checkpoints
- Initial run [47744225963](https://github.com/tara-sooo/math/actions/runs/47744225963/job/146382224449) passed fixed inputs and policy, then failed PairLengths lines 70 and 109 (subfield numeral cast; simplification of occurrence indices before case hypotheses). Both repaired; fresh CI required. Frames has not been elaborated yet.

## Proposed interface clarification (not applied)
- For identity holonomy, provide an oriented endpoint-link cycle in each class, with a certified traversal of every actual link (including inverse transports), and an equality relating the product of aligned return transports to the conjugate of the certified boundary word. Current circuitExact records vertex coverage; wordExact and returnExact do not themselves state this transport-cycle equality. A derivation from existing fields may be possible, but is not implemented. No new assumptions have been made into global axioms.
- For coordinate decoding, the last occurrence of each side must lead to the first occurrence of the next actual side, including the target's clockwise global order (3,6,5,4); owner cycles for the first obstruction require positive orientation, with reversal under reflected alignment. These are remaining geometric obligations, not reasons to assume positive separated lengths.

## Checkpoint and readback (2026-12-07 JST)
- Proof-source checkpoint: [e689fdd9056738cde59a62f2beb833280307fca2](https://github.com/tara-sooo/math/commit/e689fdd9056738cde59a62f2beb833280307fca2), five commits ahead and zero behind the prescribed common base. All ten changed files are additions: five proof modules (849 added lines, 64 named theorem/def declarations), three audit files, this document, and one dedicated workflow. No shared file or dependency lock modified.
- Exact remote readback of all eight Lean files at that commit; blob identifiers: PairLengths `92e3ee5e67c3f09c00ac04b5dc6efa4049475bc2`; Frames `18a8bededfab8717520d613e9316f876ef175c36`; LengthBudget `01bb174c38d7c522a5a488c7df05a2b833b8a99d`; CoordinateRows `99362f945223814d1e9acba09ba98b88abe34c30`; Surjectivity `4edebd17ba0b9595a00ab3cbfb3b8fe5aad5038b`. Static scan of the new Lean sources found no prohibited placeholder/proof escape tokens; functional verification is separate.
- Current dedicated run [47745879956/job146387449274](https://github.com/tara-sooo/math/actions/runs/47745879956/job/146387449274): queued, conclusion not yet available at this checkpoint. Prior runs 47745242409 and 47745504456 were superseded/cancelled. Initial compile failed as recorded above; fixes are not yet certified. No local Lean installation/network access for an independent compile. No claim that new modules have passed the transitive audits.
- Next exact work: inspect current CI diagnostics; repair elaboration without weakening statements; then prove aligned side directions and tip equalities, actual positive owner-cycle and twin partitions, and reconstruct collapsed side chains for the first provider. For the second, construct frames from certified path-product identity, obtain the nonidentity source-source return from actual directed tangents, group separated signed vectors by side to prove closure, and cancel paired determinants using frame compatibility. Neither provider has been exported as proved.

## CI repair — 2026-12-07 13:39 JST
- Latest non-cancelled run [47745879956, latest job 146397748537](https://github.com/tara-sooo/math/actions/runs/47745879956/job/146397748537) failed at PairLengths lines 70 and 108 after passing pinned dependencies and policy. Both remaining goals were explicit coercions of the subfield numeral 2 (including the double incidence case). Introduced subfield_coe_two using the pinned Mathlib map_ofNat theorem and applied it in both locations. No change to mathematical statements. Independent coordinate and frame compilation steps now report diagnostics even if the pair step fails; audits still require successful compilation. Preserved the concurrent CI configuration commit b58355640ad065a17a0028ec40842f8f638bd470; its run 47746988166 was cancelled. Repair CI pending.

- Repair code checkpoint [41371871b9b46717f55278b5d7f815d300a26a9e](https://github.com/tara-sooo/math/commit/41371871b9b46717f55278b5d7f815d300a26a9e); source read back and both uses of subfield_coe_two confirmed. [Repair CI 47751037407/job146403672215](https://github.com/tara-sooo/math/actions/runs/47751037407/job/146403672215) in progress at checkpoint, fetching fixed dependencies. The two repaired coercion goals and the independent modules remain pending kernel validation. Doc-only checkpoint does not request a new run.

## CI repair — linter and coordinate row
- [Run 47751037407/job 146403672215](https://github.com/tara-sooo/math/actions/runs/47751037407/job/146403672215) completed failure. Both prior subfield numeral goals are now discharged; PairLengths reports only unnecessarySeqFocus at 71/113. Independent CoordinateRows reports unnecessarySeqFocus at 99 and separated_tip_row real/subfield conditional type mismatch at 247. Replaced the three redundant tactic combinators with sequencing; separated_tip_row now splits the side condition before transporting the field inclusion. No statement or shared definition changed. Frame/length compilation was blocked by PairLengths, full audits skipped. New CI required.

- Repair commit [338de5c4987fdc880227b76325cc3ec4b66758cf](https://github.com/tara-sooo/math/commit/338de5c4987fdc880227b76325cc3ec4b66758cf); both proof files remotely verified. [CI 47752458005/job146408207314](https://github.com/tara-sooo/math/actions/runs/47752458005/job/146408207314) in progress at checkpoint; full compilation/audits pending.

## CI repair — residual goals only
- [Run 47752458005/job146408207314](https://github.com/tara-sooo/math/actions/runs/47752458005/job/146408207314) failed. The prior separated_tip_row coercion is resolved. The three sequencing replacements caused no-goals errors on already discharged branches (PairLengths 71/113, CoordinateRows 100). Keep the initial case split and simplification, then run all_goals on only the remaining goals. No linter suppression, new assumptions or shared changes. Frame/length compilation again blocked by PairLengths; audits pending.

- Repair [af469708356a5d4e49c8f3b27e9513b2a65bab1a](https://github.com/tara-sooo/math/commit/af469708356a5d4e49c8f3b27e9513b2a65bab1a) read back both proof files. [CI 47753643338/job146411980641](https://github.com/tara-sooo/math/actions/runs/47753643338/job/146411980641) in progress at checkpoint; full compilation/audits pending.

## CI milestone and frame repair
- [Run 47753643338/job146411980641](https://github.com/tara-sooo/math/actions/runs/47753643338/job/146411980641): PairLengths compilation and transitive axiom audit SUCCESS (EPSILON_V5_PAIR_AXIOM_AUDIT_OK: 18 declarations); CoordinateRows compilation SUCCESS. Frame compilation failed: unit multiplication coercions (79/85), wrong permutation sum lemma (137), heartbeat limit (vector_zeroComposite), and induction hypothesis requiring face equality (202). Apply Units.val_mul, Equiv.sum_comp, local heartbeat increase, and pass the predecessor face equality derived from faceOf_next. No shared definitions, pins or mathematical hypotheses changed. Further frame/length compilation and full audits pending.

- Frame repair [b42f960bb2017a0ccc44bc1c7eef7c46b33e01d3](https://github.com/tara-sooo/math/commit/b42f960bb2017a0ccc44bc1c7eef7c46b33e01d3) source readback verified. [CI 47755416229/job146417529379](https://github.com/tara-sooo/math/actions/runs/47755416229/job/146417529379) in progress at checkpoint. PairLengths and CoordinateRows milestones verified by the preceding run; frame repair and full audits pending.

## Frame CI follow-up
- [Run 47755416229/job146417529379](https://github.com/tara-sooo/math/actions/runs/47755416229/job/146417529379) again passed PairLengths (18-declaration axiom audit) and CoordinateRows. Frame failures reduced to three: local option after doc comment, implicit sum function inference, and wrong names for induction binders. Move local option before doc comment, explicitly instantiate the sum function, and prove potential equality along any successor path independently of face equality, then apply to the supplied same-face path. Earlier unit coercion and permutation sum fixes verified. All statements and pins unchanged; new CI pending.

- Frame follow-up [8282342d8baf4e7139e06a3b6bb70ea5df6819cd](https://github.com/tara-sooo/math/commit/8282342d8baf4e7139e06a3b6bb70ea5df6819cd) source readback verified. [CI 47756967706/job146422422383](https://github.com/tara-sooo/math/actions/runs/47756967706/job/146422422383) in progress at checkpoint; full compile/audits pending.

## Length-budget CI milestone and repair
- [Run 47756967706/job146422422383](https://github.com/tara-sooo/math/actions/runs/47756967706/job/146422422383) passed PairLengths, its 18-declaration axiom audit, CoordinateRows, and Frames compilation. LengthBudget failed on unnecessarySeqFocus at 88 and the reindexing rewrite at 117 (firstOccurrence/secondOccurrence not unfolded). Apply ring only to residual goals and explicitly unfold the occurrence definitions in the inequality before reindexing. No statement, pin or shared definition changes. Surjectivity compilation and full audits pending.

- LengthBudget repair [3838992384464fc0125d4b67a4f5dbc4d633086a](https://github.com/tara-sooo/math/commit/3838992384464fc0125d4b67a4f5dbc4d633086a) source readback verified. [CI 47761098939/job146435489853](https://github.com/tara-sooo/math/actions/runs/47761098939/job/146435489853) running at checkpoint. LengthBudget, Surjectivity and full audits pending.

## Surjectivity CI milestone and repair
- [Run 47761098939/job146435489853](https://github.com/tara-sooo/math/actions/runs/47761098939/job/146435489853) passed PairLengths, its 18-declaration axiom audit, CoordinateRows, Frames and LengthBudget compilation. Surjectivity failed only at 13 and 69: rewriting did not match an unreduced lambda application in the goal and in hvT respectively. Use explicit change to expose the definitionally equal applications before rewriting. No mathematical hypotheses, shared definitions, or pins changed. Surjectivity and full audits still pending.

- Surjectivity repair [001aed0256462676b40d2346d1d52c5cb2de7041](https://github.com/tara-sooo/math/commit/001aed0256462676b40d2346d1d52c5cb2de7041) source readback verified. [CI 47764519984/job146446488275](https://github.com/tara-sooo/math/actions/runs/47764519984/job/146446488275) running at checkpoint. Surjectivity and full audits pending.
