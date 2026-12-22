# Round 37: triangle–square, and the two signs of the general obstruction

Active branch: `research/regular-polygon-dissection-wild-native-round-37`. Parent: `1e353e975ed663bbdc90268e503db0359080e9ed` (the identical Round 34 and Round 35 tips after the authorized fast-forward). This round does not alter either earlier branch. Read [Round 36](ROUND-36.md) and its [strategy audit](round-36/strategy_audit.md) first.

The mathematical goal and the model are unchanged: distinct equal-area regular polygonal hosts, arbitrary compact pieces with disjoint interiors, rotations, translations and reflections allowed; bound the *total number of interior components*, not the number of motions or of closures. There is no regularity or measure assumption on boundaries.

## What is proved at the parent

* Equilateral triangle versus regular (m)-gon, (m\ge5), excluded even for three prescribed-isometry fractional allocations; the separate ranges and certificate dependencies are listed in Round 36. The square is not included.
* In the general problem, finite physical bad components and a nonzero doubled signed rim defect give genuine restrictions. The universal topological/existence implications have not been proved. Finite checks with growing resolution must preserve the quantifiers in the dyadic criterion.

## Live work

1. Triangle–square: classify which true square vertices and ordinary rim points can belong to the three actual triangle masks, preserving the opposite-side cut. Source side (2/3^{1/4}), altitude (3^{1/4}<\sqrt2) in the unit square scale.
2. Triangle–square: build honest pose exclusions for continuous families, especially unrestricted interior images of source tips. Distinguish fractional transport obstructions from conclusions using connected interiors.
3. Triangle–square: use planar separation and actual connected material to recover rim/switch structure not implied by the comparison diameters. In particular the opposite tip's material cannot be assumed physically absent on a source side.
4. Both counts at least four: separate the nonzero and zero (resonant) signed-defect paths. Work on actual physical bad-only orbits and realizable contact, not unfiltered group orbits.

[Resume and checks](round-37/RESUME.md). New claims get dedicated proof files and independent review; an index entry is not a verification. The whole theorem and its Lean formalization are still open.