# Polygonal kernel dependency (port of E)

* Upstream: [Kaito Ariga, `kanicoro0/regular-polygon-dissection`, commit `757b4a18eea87584707afe09edc34cd3d36325cd`](https://github.com/kanicoro0/regular-polygon-dissection/tree/757b4a18eea87584707afe09edc34cd3d36325cd), publication version 1.1.0. The archived v1.0.0 proof sources are unchanged at this commit, according to its VERIFICATION.md.
* Original toolchain: Lean **4.19.0** / Mathlib **v4.19.0**. Port target: Lean **4.32.2** / Mathlib `905b95818eb32af7874a58b427f50c1711a5e96c`. Never load a 4.19 `.olean` in the 4.32 project.
* Exact polygonal terminal: `PolygonDissection.Research.RowGraph.RegularHull.no_three` (`PolygonDissection/Research/RegularDissection.lean`, lines 63–67). Its hypotheses are two arbitrary complex centres, nonzero radius vectors, two natural side counts at least three, and inequality of those counts. It excludes a common dissection by at most three `ProblemStatement.SimplePolygon` pieces. It is **not a theorem about curved pieces**. The related `regular_polygon_four` accepts intrinsic regular-host statements directly.
* The source-import closure rooted at `PolygonDissection.Research.RegularDissection` has 355 modules and 49,926 lines. No need to import `Research.MeasureDissection`, `Research.TriangleSquare` or the root `PolygonDissection` to call this theorem. These figures count the syntactic source imports, not the smaller proof-term dependency closure.
* `ProblemStatement.Plane` is `ℝ × ℝ`, with topology of the product, but `RigidMotion.preserves` refers to the explicitly squared Euclidean distance, not `Prod.dist`. An `IsometryEquiv` for the Euclidean plane `EuclideanSpace ℝ (Fin 2)` transfers by conjugation with the coordinate homeomorphism and exact distance identity. Both disjoint-interior and exact cover statements must be transferred in both placements.
* `PolygonDissection/ProblemStatement.lean` keeps every upstream declaration unchanged. Only its import header was changed from `import Mathlib` to four narrower imports and marked as modified. Its Mathlib source-import closure falls from 8,265 to 1,368 modules (1,728.4 to 303.3 MiB total compiled `.olean` bytes in the supplied cache, not peak RAM). This interface does **not** contain the terminal theorem. New `JordanDissection/PolygonalCoordinates.lean` is authored for the port and is not an upstream modification.
* The upstream code is licensed Apache-2.0; preserve `LICENSE`, `ATTRIBUTION.md`, `CITATION.md`, additional upstream attribution in source files, and mark modified source files. No file named `NOTICE` occurs anywhere in the pinned tree. Upstream credits the Apache-licensed triangle–square formalization; see the attribution and URL above. The upstream manuscript and figures are CC-BY-4.0 and are not redistributed here. Third-party dependencies remain separately licensed.
* Verification must include an actual build using the pinned **target** toolchain and `#print axioms`. The upstream 4.19 verification record is a separate, attributed report, not a successful 4.32 port. Passing the coordinate interface also does not demonstrate a completed terminal or polygonalization proof.

## Checked coordinate interface

On the exact target, `JordanDissection.PolygonalCoordinates.commonDissection` compiled with warnings as errors and `#print axioms` reported only `propext`, `Classical.choice`, and `Quot.sound` (see `coordinate-axioms.txt`). It transports exact closed covers and pairwise disjoint interiors on both tagged hosts for an arbitrary piece predicate; it makes no geometric assumption beyond the supplied piece predicate. `coords_convexHull` also checks. The successful source build of the three port compatibility fixes and the interface is not an import of the finished `regular_polygon_four` theorem.

### Reproduction

From a fresh checkout with the pinned Jordan project active, run `lake env python3 vendor/regular-polygon-dissection/replay.py /absolute/path/to/pinned-upstream /absolute/path/to/fresh-output`. Use a new empty output for each run. The optional `--prepare-only` checks the git snapshot, applies the selected patches and checks both source hashes; it verifies **no proof**. `--root PolygonDissection.Research.RegularDissection` requests the full terminal and may fail until the port is complete. On the first checkpoint the retained coordinate file and its input module compiled, the current patches applied against a fresh `git archive`, and the patch-source hashes matched. The default full 10-module clean replay script itself is supplied for independent repetition; do not infer it was run as one uninterrupted job.

`JordanDissection/PolygonalVolume.lean` was additionally checked by Lean 4.32.2 with warnings as errors. The exact coordinate identification preserves area for **arbitrary sets**, and `weak_piece_transfer` preserves the existence of a finite segment cover of the frontier and preconnectedness of the ambient interior. Both printed axiom lists are exactly `propext`, `Classical.choice`, `Quot.sound`; see `volume-axioms.txt`. The theorem's segment-cover statement is definitionally the target `Filling.SegmentCover` ABI. This proves the coordinate transport, not that polygonal replacement pieces exist and not the finished port of theorem E.

## Accepted same-kernel bundle 0 (33 source bodies; terminal not reached)

The explicitly validated prefix contains the canonical `PolygonDissection.ProblemStatement`, separately imported `PolygonDissection.Research.RowGraph.OrbitSign`, and `PortedPolygonal.Chunk000` (31 further source bodies). The latter built on 4.32.2 from `Chunk000.lean` with 0 errors (91.34 s, peak RSS 2,906,520 KiB). `OrbitSign` compiled separately in 4.91 s; retaining the source module's import boundary avoids an elaboration interference from wholly unrelated source bodies. No `.olean` from a different version is used or delivered. `accepted-axioms.txt` records independent actual import and `#print axioms` for six nontrivial declarations; all had precisely the standard three axioms. `accepted-sources.json` records upstream and ported hashes and source-to-bundle line ranges. The local research package may promote style/deprecation warnings to errors for newly authored work; the original upstream text contains linter warnings. These do not supply proof terms; the vendor replay itself rejects errors, `sorryAx`, and any nonstandard printed axiom.

To independently replay these exact source files, from the checked repository project run `lake env python3 vendor/regular-polygon-dissection/accepted-replay.py "$PWD" /absolute/path/to/fresh-output`, using the pinned Mathlib revision. The script checks source hashes, starts with an empty project-module output, compiles the listed modules in order, and checks the declarations again. The measured local compilation and the follow-up independent imports already passed. A *separate* full fresh execution of the portable script is not claimed unless explicitly reported. Include the upstream Apache license/attribution with redistributed bundle sources. Both the original-split replay and the accepted bundle replay currently expose checkpoints, not a proof of E on 4.32 and not a proof for curved pieces.

## Accepted bundle 1 (68 source bodies; terminal not reached)

`PortedPolygonal.Chunk001` adds 35 upstream source bodies in a real Lean 4.32.2 kernel pass with `-E hasSorry` (185.81s excluding machine-slot waits, peak RSS 2,691,324KiB). A subsequent independent import verified six additional declarations: measured areas of the triangle and square, the rigid-placement area identity, uniqueness of rank-zero tree walks, the coordinate box/ball identity, and simplicity of the unit square. Thus four target-version modules now account for 68 original source bodies, with 12 separately checked roots in `accepted-axioms.txt`. The direct strong and weak all-pair E terminals still require more modules.

`JordanDissection/PolygonalHostArea.lean` subsequently compiled with all warnings as errors, and `host-area-axioms.txt` records the standard axiom lists for `area_coords` and `placed_triangle_square_area`. This latter statement uses the actual Euclidean-space volumes of any placements rigidly congruent (under the coordinate homeomorphism) to the usual triangle of side `a` and square of side `s`, with no piece-boundary measure assumptions. The equivalence is `volume T = volume S ↔ sqrt 3 * a^2 = 4*s^2`; canonical host placement remains to be supplied. Independent full checksums can be verified without running a proof via `accepted-replay.py --verify-sources-only PROJECT`. For real fresh proof replay omit that option and supply a fresh output directory; legacy lint warnings are tolerated **only** for vendor sources, with `-E hasSorry` rejecting declarations that use a placeholder.

## Accepted bundle 2 (97 source bodies; terminal not reached)

`PortedPolygonal.Chunk002` added 29 source bodies in one successful Lean 4.32.2 build with `-E hasSorry` (94.525 s compiler time; peak 3,138,848 KiB). The 40 original declaration-site `#print axioms` results all used only subsets of `propext`, `Classical.choice`, and `Quot.sound`; some use only two of these. They include `SimplePolygonLocal.simple_polygon_regular_closed`, `SimplePolygonLocal.simple_polygon_no_intrusion`, `Noncrossing.simple_polygon_boundary_non_crossing` and `DissectionEdgeOwners.raw_edge_cells_two_owners`. The accepted evidence now comprises 12 prior independent re-import checks plus these 40 source-site checks, 52 in all. The portable accepted replay additionally requests all 52 again after building the prefix. The actual full-prefix portable rerun is not claimed merely because actual bundle builds and source checks succeeded.

The separate `resume/` directory contains an **in-progress** source snapshot, not additional accepted theorems. `python3 resume/restore.py PINNED_UPSTREAM_CHECKOUT FRESH_RESTORED` regenerates all 13 prospective bundles from the 374 original inputs, verifies original/ported source hashes and the full line map, and does not invoke Lean. The supplied snapshot includes 65 modified original source files. Its output was rechecked from a fresh directory. To continue the actual source port, run in the pinned project environment: `lake env python3 resume/continue-port.py PROJECT RESTORED WORK --through N` with `0 ≤ N ≤ 12`. The binary/version, Mathlib pin, source hashes, prerequisite output fingerprints, compiler exit, `hasSorry`, and the final two axiom sets are checked at their respective stages. Running with `--sources-only` was tested; it checks no proofs. Results beyond the accepted prefix may still fail. A success at N=12 would certify the *polygonal* strong and weak theorems only, not the separate curved-piece reduction.

### 2026-12-26 checked continuation (after the 97-input note)

The intervening work on the dedicated branch added accepted Chunk003 and a
standard-axiom check of `CornerOrientation.raw_face_side`. The 118-input prefix
was replayed on the shared cloud. Chunk004 (23 further original sources) was
then kernel-compiled on Lean 4.32.2 with `-E hasSorry`, with standard-only
axiom checks of `real_eq_exterior` and `correction_at_flat`. Total authenticated
prefix: **141/374 original inputs, 5/13 chunks**. See `accepted-manifest.json`,
`accepted-sources.json` and `accepted-axioms.txt` for exact identities. The
terminal polygonal lower bound and the unrestricted Jordan lower bound have not
been built. This source port preserves the upstream licenses and notices.

### Completion on 26 December 2026

The [Lean 4.32.2 replay](https://github.com/tara-sooo/math/actions/runs/51932195430)
at `720f25333c36550e43ae0f1c7241f50a8100d7b8` passed for all **374/374**
inputs (two standalone modules and thirteen bundles). The reconstruction
from the upstream Git revision matched each source byte for byte after the
documented transformations. In Chunk012 the additional overlay adapts
permutation inverses, imports convex betweenness, and makes the side
numbering and three-element cardinality calculations explicit. The line
ranges in `accepted-sources.json` are unchanged by this overlay. The
per-input port hashes refer to the inputs before the final bundle overlay.
The final accepted file hashes are in `accepted-manifest.json`.

The import audit ran 126 distinct queries, including
`RegularHull.no_three`, `RegularHull.no_three_interior`,
`RegularHull.no_three_of_preconnected` and
`regular_polygon_four_of_preconnected`. The full report in
`accepted-axioms.txt` contains only standard Lean axioms. The additional
strict bridge `JordanDissection.PolygonalCoordinates.no_three_on_coords`
was checked separately in that job. It agrees with the preconnected
interior and finite frontier segment cover from the curved redraw.

From the project directory run the following commands to repeat the checks
using the pinned Lake project and its normal trace validation.

```sh
lake build +PortedPolygonal.Chunk0{00..12}
lake env python3 tools/audit_port.py
lake build +JordanDissection.PolygonalTerminal
lake env lean -DwarningAsError=true -E hasSorry JordanDissection/PolygonalTerminal.lean
```

For a separate replay into fresh outputs use `accepted-replay.py` as
described above. The imported code retains the original licensing and
attribution. The geometric Jordan reduction is a separate local argument.
