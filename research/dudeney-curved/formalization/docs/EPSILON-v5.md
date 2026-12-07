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
- Audit.lean: transitive kernel axiom audit of all declarations in epsilon v5 modules. Allowed: propext, Classical.choice, Quot.sound.
- Separate branch-specific CI; no shared files or dependency pins modified.

## Provider status
- certifiedFirstArea: open. Aligned target coefficient/direction and tip equalities, and reconstruction of signed chains and owner/twin permutations from the actual synchronized diagram remain. Row encoding and decoding now have proof code.
- certifiedIdentityArea: open. Side-pair length system implemented; frame construction, source-source nonidentity rotation from physical lengths/tangents, d1 surjectivity and determinant decoding remain. The zero composite and d0 injectivity (with explicit frame and fixed-space hypotheses) now have proof code.
- Shared finite separation, vector exactness and both area contradictions already supplied in the fixed base.

## CI checkpoints
- Initial run [47744225963](https://github.com/tara-sooo/math/actions/runs/47744225963/job/146382224449) passed fixed inputs and policy, then failed PairLengths lines 70 and 109 (subfield numeral cast; simplification of occurrence indices before case hypotheses). Both repaired; fresh CI required. Frames has not been elaborated yet.