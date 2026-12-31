# New rigid motions: three exact partial packings, still no nine-piece dissection
2026-12-31. Continuation of [checkpoint 2](CHECKPOINT-02.md). Both parents have area 3. Each construction in the table places **nine actual simple closed polygonal disks**, each congruent between the two parents. Their interiors are pairwise disjoint. Every row has a strictly positive uncovered area on both sides. The known [ten-piece construction](https://www.gavin-theobald.uk/HTML/Pentagon.html#Dodecagon) is not improved here.

| Starting point and change | Uncovered area in **each** parent (rounded) | Uncovered interior components, pentagon / dodecagon |
|---|---:|---:|
| 7101: a new 156° rotation; then a four-operation exchange | 0.0827845505300547 | 4 / 4 |
| 7201/E: recut C as a 15-gon and change its rigid motion | 0.08649008640060685 | 5 / 5 |
| 7201/E: recut C as an octagon, then grow A along an edge | 0.12296361508059289 | **1 / 1** |

These are different packings. Small area alone is not a measure of progress to an exact nine; the last row has the largest gap but preserves a single polygonal gap on each side. In particular, omitting the smallest original piece from another ten-piece seed already gives a small gap without solving the dissection.

## A rotation that is not one of the original motions

Match the common H/J corner in both 7101 charts. Rotate by 156° around this pin correspondence. More precisely, if the marked corners are X on the pentagon and Y on the dodecagon, the map is `x ↦ Y + R156(x−X)`. Its linear part is obtained from 156° = 180° − (60°−36°), with exact sine and cosine in the project field. Of the four source-H/J to target-H/J intersections, three have positive area: H→H, J→H, J→J. They join along segments into a single simple nine-vertex polygon of area 0.2958670423518922…. With the eight original pieces outside H/J, this first packing leaves 0.15671773858269344… in each parent. The [first exchange diagram](pin156.svg) and [exact nine-gon, pin and motion](pin156_exact.json) give its geometry.

A two-operation branch leaves 0.10707623201851525…. A **different** four-operation branch leaves 0.0827845505300547…. Opposite-chart patches may be vacated in one operation before gaining area later. In both branches every placed piece stays a whole Jordan disk. After four operations, the pentagon gap consists of three triangles and a hexagon; the dodecagon gap of four triangles. [Four-operation geometry](pin-growth-step4.json) contains the exact five changed rings and their motions, and the recipe for recomputation. Four unmodified shapes A,D,E,G come directly from 7101.

![The nine actual pieces after four exchanges; the orange gaps are NOT covered.](pin-growth-step4.svg)

## Two recuts with one new C motion

In [checkpoint 2](CHECKPOINT-02.md), the 7201/E partial configuration has all nine pieces connected with gap 0.11101053075530486…. After releasing C, its available source and target domains have nine and eight vertices. Use the Cayley rotation `((1−t²)/(1+t²), 2t/(1+t²))`. In the dodecagon-to-pentagon direction take `t=161/113` and translation `(473/247,−113/331)`. The two domain boundaries cross transversely ten times. Their common region is one **15-gon**. All nine areas and isometries are exact; the positive gaps that remain have 3,3,3,4,5 sides on the pentagon and 3,3,3,4,6 on the dodecagon. The original eight other pieces are untouched. The [full coefficient data](new_C_7201_coordinates.json) gives both charts, motions and gaps; the SVG is not the certificate.

![Eight unchanged pieces plus the new fifteen-sided C; hatching marks uncovered material.](new_C_7201.svg)

A different pose, `t=−85/141`, translation `(419/287,203/222)`, gives a new **eight-sided** C and one gap in each parent. In both charts the original A can absorb a triangle of area 0.00074619941169324… along a positive-length edge. A becomes a hexagon. The remaining holes are simply connected polygons, with ten and seventeen sides respectively, not two congruent polygons. The edge attachment thus matters for further changes without increasing the number of gaps.

![An octagonal C and the triangle added to A; each chart now has one gap.](new_CA_single_gap.svg)

## A finite-width corridor in a separate fixed-motion problem

At row 7, τ=39/50, selector 014, seven rational subintervals cover one entire edge of old H. A closed quadrilateral collar, of fraction 1/100000 of the distance to the vertex average, over each subinterval participates in a finite exchange and its half-turn mate. The 184 transported polygons in each chart have mutually disjoint interiors; the source and target transported H subsets correspond as sets under the original H motion. This is only one thin boundary collar with fragmented labels, not a five-disk completion or a statement that H can all be transported. The separate four-corner checker also does **not** impose connectivity of the final color classes.

## Reproduction

Run in this directory with stock Python and assertions enabled. JSON stores exact tower-field coefficients; displayed decimals and diagram coordinates are explanatory only. The checker for the pin pack and the separate general audit do not rely on the first author's clipping choices to certify interior disjointness or the remaining area.

```sh
python strict_pin156.py --admit --coverage
python audit_pin156.py ..
python strict_growth.py pin-growth-step2.json
python strict_growth.py pin-growth-step4.json
python audit_156_growth.py .. pin-growth-step4.json
python new_C_7201_proof.py .. --json regenerated-C.json --svg regenerated-C.svg
python new_CA_single_gap.py .. --svg regenerated-single-gap.svg
python h_corners39.py .. 1000
python h_edge39.py .. 0 ribbon_0.json
```
