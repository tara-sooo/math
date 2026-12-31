# Reassembling the ten PT cells on both sides

**Result.** Take the ten convex cells of any of the ten-cell overlays in the [short-period PT calculation](../README.md), at **any real phase attaining ten**. Assemble those ten materials freely into a regular pentagon and freely into a regular dodecagon. Both sides allow arbitrary isometries, including reflections. No two labeled cells can have the same relative placement in both assemblies. In particular no joining of two of the ten can produce a nine-piece solution, even if every cell changes position.

This question differs from the [three-to-two recut](../recut/README.md). Here the cells are intact and their placements are unknown. In the recut calculation two of the final pieces have unrestricted shapes and seven retain their placements. Neither calculation settles general nine-piece dissections.

## Reproduction

Use Python 3.10+ and a C++17 compiler supporting signed 128-bit integers, with assertions enabled.

```sh
sh verify.sh
```

The check reports 209625 search nodes, 1801 extra branches to allow new contacts, zero stuck states, zero matches, and 2827 checked field identities. Each of seven inputs gives 240 labeled pentagon leaves and 576 dodecagon leaves. These counts include symmetries. The proof uses the absence of compatible pairs among the leaves, so possible overcounting is harmless.

## The seven inputs

The [original enumeration](../count.py) leaves just rows 4, 6 and 7 of the short period, with negative tilt. `cover.py` takes all candidate tile pairs from its necessary outer intervals. It recomputes exact strict overlap conditions by projecting on edge normals, then checks the active inventory at and between every endpoint. With the [coordinate field and contact definitions](../recut/geometry.py), this gives the following phase sets.

| Row | Lower endpoint (approx.) | Upper endpoint (approx.) |
| --- | ---: | ---: |
| 4 | 0.152863973784 | 0.204470713024 |
| 6 | 0.570496116808 | 0.570496116808 |
| 7 | 0.723360090592 | 0.872015849055 |

Check each distinct endpoint separately. Each open interval has a constant list of ten active intersections. Within each active intersection no vertex of either input tile meets an edge of the other during the open interval, as checked by solving the linear incidence equation and testing segment containment. Therefore its edge directions in the pentagon assembly are fixed and its vertices are affine in phase. Clipping at one third and two thirds of the interval specifies the exact affine functions. Renormalize the open interval to $(0,1)$. For an endpoint use the same shape at both interpolation nodes.

`exact.py` represents directions by $6i$ degrees plus $j\beta$, where $\cos\beta=-u$ and $\sin\beta=t/\sqrt2$. A direction is encoded additively in a circle of 60000000 integer ticks, with 1000000 ticks per six degrees and a fixed integer image of $\beta$. Exact field tests verify distinctness and the sign of the sine for all 60 residues and all $|j|\le28$. In each input polygon the exponents of the sides differ by at most one, and both parents have exponent zero. Construction of an orientation along a known ray adds at most one exponent per new piece. Thus absolute exponents of placed rays are at most 10, and those of direction differences at most 20. Relative linear parts are compared by the additive codes, for which true equality implies equal codes throughout the needed range (the alignment offset itself has absolute exponent at most 10). The code also uses angle sums inside a gap shorter than a half-turn. In any true completion at depth $d$, a gap between existing rays has exponent bounded by $2d$, and the remaining angles add at most $10-d$ in absolute exponent. All partial sums for a genuine filling are between zero and a half-turn. The sine tests preserve the order in each half-circle and the sum tests cannot discard a genuine filling. Floating-point estimates used to select codes play no role after the checks.

## How the placement tree covers every tiling

The receiving polygon's exterior is occupied. At a vertex of the receiving polygon or of a placed cell, collect sectors known to be occupied. These include the sectors at coincident vertices and half-planes along edges passing through the vertex. Seek a counterclockwise gap of angle strictly between zero and $\pi$, bounded on both sides by occupied sectors. In a valid packing the interiors of the sectors are disjoint. The algorithm may use a subset of incidences, provided that every incidence used is valid. A failed search for a gap is reported as a stuck state and fails verification.

At a selected gap the following branches suffice.

1. A previously placed vertex may coincide with the pivot only at a special phase. For **every** additional previously placed vertex whose outgoing boundary ray starts inside the gap (including its initial ray), intersect its possible coincidence range with the current range, add the vertex incidence as a hypothesis and recurse. This also covers several extra contacts. No unaccounted edge interior or exterior corner can occupy part of the gap because its angular sector is at least a half-turn.
2. Otherwise the whole gap must be filled with vertices of unplaced cells. Test whether its angle can be expressed as a sum of at most one corner from each unused cell. Try each possible first cell and corner whose angle leaves a feasible sum. The new vertex is at the pivot and its first boundary ray is fixed. Both faces are tried, fixing the entire placement.

The order of the gap choices is immaterial. A more restrictive gap tends to leave fewer children. During the recursion all vertices remain affine in phase, since the orthogonal maps are fixed by the matched rays. Convex containment requires every new vertex to lie in the inward half-plane of every parent edge. Separation from a previous convex polygon requires a supporting edge from either polygon, with all vertices of the other on its outward side or on its supporting line. Use the interval hull of the union over possible separating edges. Taking hulls only enlarges the candidate set.

## Checking arithmetic

`interval.cpp` uses exact integer angle codes and encloses linear inequalities with integers. Scale lengths and coordinates by $U=10^{14}$. The field enclosures in `exact.py` check every encoded length and unit-vector coordinate to within one integer unit. The following are conservative error bounds in those scaled units.

* Each length is at most 3. Multiplying by a unit-vector coordinate and truncating costs at most 6 units including input errors. A path to a vertex has at most 100 steps, checked at runtime. Its coordinate errors are at most 600.
* A difference of vertices has coordinate errors at most 1200 and exact coordinate magnitudes at most 600 before scaling. Projection onto an encoded unit vector followed by truncation costs less than 3700 units of total error. A difference of two such projections costs less than 7400.
* The program allows 10000 units in each inequality at both interpolation endpoints. The same bound holds throughout by affine interpolation. Phase bounds use a denominator of $10^{11}$ and division rounded outwards. Products use signed 128-bit integers, even the largest projected numerator being below $10^{30}$. These bounds fit the respective integer types.

Near-equality alone does not certify an incidence. For every gap used to prune or branch, the program exports the necessary exact equalities along the construction paths, cancelling equal terms and using cosine symmetries. A coordinate or a projection of a difference of vertices is a sum of signed edge lengths times direction cosines. The independent Python pass checks both affine coefficients by evaluating the two endpoint values as exact elements of the [64-dimensional field](../recut/field.py). A segment-interior certificate also requires strict inequalities along the edge throughout the retained range. Additional vertex incidences imposed by branching are hypotheses on that branch.

## Comparing the two trees

For every leaf and pair of distinct labels $i,j$ form the relative motion $T_i^{-1}T_j$ in the two original tile frames. Record its orthogonal part and affine translation. If two tiles can travel as a single piece, this relative motion must agree in the two assemblies. Compare the orientation codes and the determinant, intersect the phase ranges and impose both coordinate equalities with the bounds above. Every intersection is empty. Even a requirement that the two members have to touch is unnecessary for this test.
