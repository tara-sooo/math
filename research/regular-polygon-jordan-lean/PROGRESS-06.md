# Curved Jordan lower bound for regular polygons, 26–27 December 2026

**Complete.** [RegularJordan.core_jordan_four](RegularJordan/CoreJordanFour.lean)
proves `CORE_J3` in the [checked revision](https://github.com/tara-sooo/math/commit/d421f168518111df6f6c8a682bb48e49b2d569f1).
[Final Lean check](https://github.com/tara-sooo/math/actions/runs/51965607142/job/160668540319) completed on 27 December 2026 at 00:09 JST.

Resumed from [8a9f4f1](https://github.com/tara-sooo/math/commit/8a9f4f14b60f44b4eef206d8b9556550ae708ee5).
The statement remains [CORE_J3](RegularJordan/JordanReduction.lean). Both covers
are exact, pieces have pairwise disjoint interiors, and each piece has its own
isometry, possibly a reflection. No smoothness or area assumption is imposed
on the Jordan boundaries. The reference is the
[audited proof](https://github.com/tara-sooo/math/blob/7c81e7f8259201c8be2b99eb5747b91df483d434/research/regular-polygon-dissection-core/ROUND-02-AUDITED-PROOF.md).
Earlier checkpoints are recorded in [PROGRESS-05.md](PROGRESS-05.md).

## How this proof uses Round 02

[The reduction to exactly three](RegularJordan/JordanReduction.lean)
lets the proof work directly with the contact budget for three pieces.
The nonnegative case uses the finite returns and simultaneous replacement
of §§4–5. The negative case uses the weak angle relation, the finite
classification and the two scale comparisons. The Lean proof of CORE-J3
does not need the general CORE-LOW implication for arbitrary piece counts
or the separate CORE-FILL theorem.

## Polygonal exit E

The [successful import and coordinate check](https://github.com/tara-sooo/math/actions/runs/51932195430)
includes the last 24 original source files. The entire upstream dependency
set is now accepted, **374/374 inputs**, on Lean 4.32.2 and the project's
pinned Mathlib. The [manifest](vendor/regular-polygon-dissection/accepted-manifest.json)
and [axiom log](vendor/regular-polygon-dissection/accepted-axioms.txt)
record all 126 named probes. The source transformation is reproducible from
the pinned Kaito Ariga repository, including the two bundle overlays. See
[PORT.md](vendor/regular-polygon-dissection/PORT.md) for attribution and commands.

All 15 compiled project modules of this port have explicit modification
headers and match the accepted source hashes. The five upstream files
`ATTRIBUTION.md`, `CITATION.md`, `LICENSE.md`, `LICENSES/Apache-2.0.txt`
and `LICENSES/CC-BY-4.0.txt` have identical Git blobs in the
[pinned original](https://github.com/kanicoro0/regular-polygon-dissection/tree/757b4a18eea87584707afe09edc34cd3d36325cd)
and [the vendored notices](vendor/regular-polygon-dissection/).
The ported code is Apache-2.0. The manuscript and figures have separate CC BY
4.0 terms.

[no_three_on_coords](JordanDissection/PolygonalTerminal.lean) uses
`RegularHull.no_three_of_preconnected`. One need only cover each frontier by
finitely many segments and keep the interior preconnected. This matches the
result of the simultaneous redraw even if the replacement polygonal owners
are not simple polygons. The coordinate change concerns the two original
regular hosts.

## Finite metric terminals and area

[The joint finite replay](https://github.com/tara-sooo/math/actions/runs/51933770503)
compiled `audit.PhysicalMetric` and `RegularJordan.HostScale` with the pinned
dependencies. The re-import printed only the three standard axioms for
`CurvedJ3.AuditRim.measured_triangle`,
`RegularJordan.UnitFrames.from_actual_34` and
`RegularJordan.UnitFrames.from_actual_36`. Here the source side has length
L and the target side length M. The strict comparisons for 3×4 and 3×6
are M < L < 2M and 2M < L respectively. These comparisons use the areas
of the original regular hosts. The 4×6 rejection uses the port count.

## From the original dissection to the finite cases

The [56-declaration replay](https://github.com/tara-sooo/math/actions/runs/51934408521)
checked the following steps together.

1. [Choose one marked system](RegularJordan/ActualCapRegular.lean) for the two
   placements of the given three pieces. Retain the regular vertices and
   construct the two pointed boundary tours.
2. If every residual component has nonnegative Euler characteristic, use
   [the finite return and redraw](RegularJordan/ActualNonnegative.lean)
   with the original isometries. The polygonal result E rules this out.
   Hence [a negative component exists](RegularJordan/ActualObstruction.lean).
   This step uses no equality of areas.
3. [Count the actual rows](RegularJordan/ActualRows.lean), one per component,
   using both sets of genuine tips, both junction counts and the total
   number of flat sites. [The weak-angle reduction](RegularJordan/ActualWeakCase.lean)
   leaves at most 22 signatures, with 9 for 3×4, 7 for 3×6 and 6 for 4×6.
   See [the finite classifier](CurvedJ3/WeakClassification.lean).

In the negative case, the angle count and both named rim tours must refer
to this same system. A permutation of rows with identical counts does not
justify relabelling one rim independently of the other.

## Closing the negative case

[The local angle proof](RegularJordan/ActualLocalAngle.lean) reads directions
from straight collars and transports them through the original motions,
including orientation reversal. Summing opposite internal readings leaves
the weak congruence. This avoids a global turning-number hypothesis on
arbitrary Jordan boundaries. [OrderedReduction](RegularJordan/OrderedReduction.lean)
therefore rules out every pair outside the three listed above even without
an equal-area hypothesis, with the smaller side count listed first.

For each nonnegative row in a surviving table, its Euler characteristic
is one. [The boundary argument](RegularJordan/ActualHorizontalOneBoundary.lean)
uses the vertical tree and both horizontal forests. Give each rim gap a
colour modulo two, constant across actual paired band sides. Tree balance gives both tips of each rectangle
the same colour. Forest balance then forces the flux along each seam
to vanish. Contact propagation makes the colour constant on the entire component. Applying this to the indicator of a
single equivalence class yields the boundary path that the finite check
needs. This avoids constructing and classifying an auxiliary surface.

[The final assembly](audit/PhysicalFinalBundle.lean) uses these paths and
the same named components to obtain the port test, the measured rows
and the two physical words. The port test eliminates 4×6. The metric
comparison above eliminates the two triangular cases. The final theorem
uses `core_iff_ordered_three`, including reversal of the original maps
and refinement of a piece if necessary, to cover both orders and all
piece counts.

## Verification

The package scan found 451 local Lean modules, with 421 reachable
from `RegularJordan.CoreJordanFour` and 424 from the default checkpoint.
The [final build and audit](https://github.com/tara-sooo/math/actions/runs/51965607142/job/160668540319) re-imported
[71 distinct declarations](audit/CORE-J3-axioms.txt).
The allowed set is `propext`, `Classical.choice` and `Quot.sound`. The
principal declaration depends on exactly these three. Source scanning
also rejects `sorry`, `admit`, `native_decide` and additional axiom
declarations in the live package. The module defining `CORE_J3` is
unchanged from the resumption commit.

The job used the pinned dependencies and Lake's incremental build with
cached artifacts. The [replay commands](README.md) use the actual source
imports. No diagnostic concatenation, generated certificate supplied by
the caller, or file from the recovery tree forms part of the proof.
