# Checkpoint 05: one whole gap removed, two different symmetry scaffolds, and general motion constraints

**No nine-piece dissection and no arbitrary-nine lower bound are proved.** The published standard to beat is [Gavin Theobald's ten-piece pentagon–dodecagon dissection](https://www.gavin-theobald.uk/HTML/Pentagon.html#Dodecagon). Both equal-area parents below have area 3 unless explicitly rescaled.

## A real gap eliminated in a nine-polygon packing

In the [fourth checkpoint](CHECKPOINT-04.md), the five-step 156° packing had four open gap components on each side. Allowing the translations of all nine isometries and the vertices of the nine pieces to move together removes **one specific positive-area pentagon-side triangular gap**. The other gaps and areas need not deform monotonically. The original triangle's area is about 0.00196217666055462. Its four tracked points (one extra on a side) now give only three distinct points on the same nontrivial straight line; all lie on the new piece boundaries.

The new nine whole pieces are strict simple Jordan polygons, congruent under the nine specified motions; they are interior-disjoint in each parent. Independently recovered residuals:

| Pentagonal parent | Dodecagonal parent | Exact residual area (decimal display, each parent) |
|---|---|---|
| 1 hexagon, 2 triangles | 1 hexagon, 2 quadrilaterals, 1 triangle | 0.07059104572028531 |

The nine pieces cover about **97.6470%** of each parent, not all of either. The earlier two-relay endpoint had area 0.07145461220303895 uncovered and four components on both sides; these are separate branches from the five-step packing. The evidence is the exact before/after, not a claim that every linear interpolation is a packing. [Picture](flex-one.svg) · [full coordinates and motions](flex-one-fast-exact.json) · [matched contour](flex-closed-contour.json).

## Do the motions admit the necessary global boundary/angle relations?

The [general gates](GENERAL-GATES.md) constrain an arbitrary finite dissection, including hypothetical arrangements unrelated to the ten-piece layout. The 156° motions before flexing pass the abstract corner and signed-line gates. A separate reversed J chosen by two corner pins, with the other eight maps held, even passes corner paths constrained to stay within the parents. Its positive packing has just **one** unfilled region in each parent (19 and 23 sides respectively), but each has area about 0.2710794241136322. Thus it is not an area improvement or a completion. [Exact nine-polygon file](corner_pin_J_exact.json).

[Radial moment and group obstruction](RADIAL_DICHOTOMY.md): in no complete dissection, irrespective of piece count, can all motions send one common source point to the same target point. In particular, if there are at least two distinct maps of *each* orientation sign, some pair has a relative motion which is a nonzero translation or a glide reflection with nonzero glide. For fixed such maps and the other seven pieces, the two remaining polygonal allocations are forced when they exist. Nor can all motions send one common **line** to the same target line: the second and fourth projected distance moments disagree for every offset choice. Consequently the relative group of every complete dissection of these two parents contains **two nonparallel translations**. This is about group words, not necessarily a pair of individual piece motions. Neither the global tests nor their passage proves nine.

## Independent construction, not based on the ten-piece diagram

[Four-piece lattice scaffold](lattice4/README.md) · [picture](lattice4/lattice-4.svg). Four strictly matched pieces leave two separate regions on the dodecagon and four on the pentagon, with total missing area 0.23597276402983286 per side. This particular frozen placement at phase U/10 **cannot be finished with five additional freely moving Jordan polygons**. Of four target components only one can be split between two pieces; the eleven-gon must be split since it is wider than either source component. The sixteen target area subset sums rule out supplying both portions from the same source. The two closed portions covering the connected eleven-gon must meet, so its diameter cannot exceed the sum of the two source diameters. In fact it exceeds 1.46 whereas the source diameters are below 0.435 and 1.022. The comparison and intersections are exact in [the independent audit](audit_synthesis4.py). This **does not preclude other lattice phases, moving the four pieces, or a different construction**.

[Five-piece exchanged-axis scaffold](axis-exchange/axis-exchange.svg) · [exact data](axis-exchange/axis-exchange-exact.json). Five fixed Jordan pieces of total area 1.9452504885037247 behave differently under the two parent mirror symmetries: the pentagon mirror interchanges the Y pair and fixes the X pair, whereas the dodecagon mirror interchanges the X pair and fixes the Y pair. Each right half has a single unfilled nonagon of area about 0.5273747557481376. The two-nonagon pair at these fixed parameters cannot be dissected into two matched pieces (the exact two-piece frame/axes test below). **This does not exclude four arbitrary new pieces across the full parents.** In fact the pentagon-side halves have positive-length contact on the axis, but the dodecagon-side halves do not. Varying scaffold geometry is also open.

## Five existing motions, preserving all eight residual corners

At the different phase 39/50, five single Jordan pieces assigned to B,C,F,I,J include five prescribed positive cores and four residual corner sectors in *each* parent. The angular owners are JFJJ on the source and BCBB on the target. Four other whole pieces are fixed. The new five polygons have 38,9,32,16,23 vertices. They occupy 90.89517599971842% of the old six-piece variable region (denominator 1.6607140598864993), leaving 0.15120509230059656 per parent, **not** 9.1% of either full parent. [Picture](partial_collar.svg) · [exact certificate](core_collar39.json).

## Reproduction

Run in this directory; no remote diagrams or numerical geometry packages are needed. The natively independent geometric checker reconstructs the leftover rings from the exact face boundaries; coverage with those rings included is checked separately from congruence of the placed material.

```sh
python3 audit_all9_transfers.py .. flex-one-fast-exact.json
python3 audit_flex_contour.py .. pin-growth-step5.json flex-one-fast-exact.json flex-closed-contour.json
python3 audit_all9_transfers.py .. corner_pin_J_exact.json
python3 audit_motion_gates.py .. seammax-2.json
python3 audit_motion_gates.py .. corner_pin_J_exact.json --gated-j
python3 no_common_center.py
python3 audit_synthesis4.py .. lattice4/verify.py
python3 axis-exchange/axis_replay.py ../recut axis-exchange/axis-exchange-exact.json
python3 audit_axis5.py .. axis-exchange/axis-exchange-exact.json
c++ -O2 -std=c++17 -DMOD=60601 ../recut/connected.cpp -o /tmp/pd9-axis-two
python3 axis-exchange/axis_twotest.py 60601 | /tmp/pd9-axis-two
python3 audit_skeleton39.py .. core_collar39.json
```

All reported nonzero gaps are actual unfilled polygonal material. Eliminating a component, passing abstract requirements or recording the best score from a finite scan is not a nine-piece result.
