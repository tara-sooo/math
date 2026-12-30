# 30-to-60 candidate, first verification checkpoint

**Status of this fixed checkpoint: CANDIDATE, not yet a certified dissection of the two exact regular polygons.** Reference constructions are [Theobald's square/even catalog](https://www.gavin-theobald.uk/HTML/SquareEven.html#30-gon), including the 13-piece 30-gon and the 23-piece 60-gon orientation-preserving layouts. The latter is deliberately used instead of the also-known turned-over 22-piece layout: fewer intermediate pieces need not give fewer intersections. The [published doubling construction](https://www.gavin-theobald.uk/HTML/LockedHexagon.html) gives 61 pieces for 30-to-60, not a known lower bound. Kranakis–Krizanc–Urrutia's asymptotic O-term does not give 45 or any specific count below 61 here. No claim of worldwide priority.

![Two numerical parent placements](candidate-parent-placements.svg)

[The common-square subdivision](candidate-overlay.svg), [nominal rational coordinates and labels](nominal-overlay.json). The drawing is illustrative: no rounded input vertex is being asserted to be an exact vertex of a regular 30-gon or 60-gon.

## Certified facts about the overlay
* The two nominal square subdivisions have 13 and 23 faces. There are 22 transverse interior crossings. Stable distinct intersection faces: 13+23−1+22=57. Three parent-label pairs have disconnected intersections and contribute two cells each; merely counting nonempty parent-label pairs would incorrectly claim 54. In the nominal arrangement every cell has a simple boundary; all cells of each of the 36 parents separately add to its exact rational area. Mesh extracted from the published diagrams [30](https://www.gavin-theobald.uk/HTML/Images/4-30.svg) and [60](https://www.gavin-theobald.uk/HTML/Images/4-60.svg).
* Every square vertex may vary by at most 16 units per coordinate, independently, with coordinates on the square boundary fixed to the corresponding side; width is 21,260 units. The set of crossing pairs between the two graphs is unchanged (10,142 separated by boxes, 66 by oriented areas, 22 transverse; 0 ambiguous). This is a statement about **cross-graph events**, not preservation of each parent layout within such a large box. A separate [independent replay](../audit/audit_30_60_overlay.py) detects the same 22 using differently split edges.
* For each individual 30-gon parent chart, the mesh admits an abstract disk triangulation whose oriented triangles remain strictly positive for all ±1.5-unit perturbations per coordinate. For the 60-gon layouts ±16 units works. The number of subdivision triangles is 113/116 on the square/30-gon sides, and 272/272 on the square/60-gon sides. Conditional on the prescribed boundary mapping being an orientation-preserving homeomorphism onto the exact parent boundary, these orientation checks suffice: a positive piecewise-linear map of the disk with boundary degree 1 covers the parent exactly once. Local winding multiplicities are positive, so no folded triangle, overlap of interiors or pinched cell is allowed. Establishing the regular boundary and exact congruences is a separate step.

## Computation
```sh
python3 candidate_cert.py 16
python3 overlay_faces.py
python3 parent_complex.py stroke-complexes.json 3   # ±1.5 units; all four meshes
python3 parent_complex.py stroke-complexes.json 32  # ±16; check the 60 rows only
```

The files above require only standard Python for the exact rational/interval checks. The optional original parent schematic can be regenerated using Shapely and `python3 draw_witness.py nominal-overlay.json schematic-maps.json candidate-parent-placements.svg`. The angles in `schematic-maps.json` are for illustration, not equality certificates.

## Next checks
1. Recover exact algebraic coordinates for both published 13- and 23-piece layouts, all rigid motions, outer regular polygons and error enclosures. Independent checking is mandatory before calling 57 a proven upper bound.
2. Separately, three pairs of cells appear able to join across the square's matched top/bottom edges. This is a **different** potential reduction to 54, not the count of parent-label pairs. It requires structurally equal motions and a positive connected shared seam in both parent polygons. A vertical phase change on the periodic strip may lower the count further; it is not included in the 57-cell certificate.
