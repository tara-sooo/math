# Four pieces are necessary for regular polygons with Jordan pieces

[The Lean theorem](RegularJordan/CoreJordanFour.lean) proves the
[original statement](RegularJordan/JordanReduction.lean).

```lean
import RegularJordan.CoreJordanFour

example : RegularJordan.CORE_J3 := RegularJordan.core_jordan_four
#print axioms RegularJordan.core_jordan_four
```

Let two closed regular polygons have equal positive area and different
numbers of sides, both at least three. Any dissection of the first into
closed Jordan pieces that gives the second by separate plane isometries
uses at least four pieces. Each placement covers its host exactly and
has pairwise disjoint interiors. Reflections are allowed independently.

A [Jordan piece](https://github.com/tara-sooo/math/blob/1861add9da902819bf2627365038e113ca14a251/research/dudeney-curved/formalization/CurvedDudeney/Statement.lean)
consists of a simple closed curve together with its bounded interior.
The statement imposes no smoothness, rectifiability or zero-area
condition on the curve. Only the areas of the two hosts enter the
hypotheses. This result is a lower bound. It does not assert a construction
with four pieces or extend to arbitrary compact pieces.

## Replay

The [checked revision](https://github.com/tara-sooo/math/commit/d421f168518111df6f6c8a682bb48e49b2d569f1) uses the committed
`lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. In this directory
with Elan installed, run

```sh
lake exe cache get
lake build RegularJordanCheckpoint
lake env lean -DwarningAsError=true -E hasSorry CoreCheck.lean
```

For just the theorem, the Lake target is `+RegularJordan.CoreJordanFour`.
[CoreCheck.lean](CoreCheck.lean) re-imports it, also applying it with the
two covers, isometries and disjointness hypotheses written explicitly.
The axiom report for the theorem is

```text
'RegularJordan.core_jordan_four' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The [verification job](https://github.com/tara-sooo/math/actions/runs/51965607142/job/160668540319) also checks [ReturnCheck.lean](ReturnCheck.lean)
and [RegularJordanCheckpoint.lean](RegularJordanCheckpoint.lean).
The [axiom reports](audit/CORE-J3-axioms.txt) are preserved alongside the source.
The source scan and Lean build read the committed modules directly.
No draft under `wip/` is used.

## Proof guide

* [Proof and replay record](PROGRESS-06.md)
* [Original audited proof](https://github.com/tara-sooo/math/blob/7c81e7f8259201c8be2b99eb5747b91df483d434/research/regular-polygon-dissection-core/ROUND-02-AUDITED-PROOF.md)
* [Port of the polygonal theorem and source attribution](vendor/regular-polygon-dissection/PORT.md)
* [Dependency licences](audit/DEPENDENCY-LICENSES.md)
