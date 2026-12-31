# A four-piece exact partial transfer, independent of the ten-piece diagram

This is **not** a complete dissection into nine pieces. Four explicitly congruent closed Jordan polygons have been transferred from the regular dodecagon to the regular pentagon. What remains on the source is **two** positive-area polygonal components; what remains on the target is **four**. Five further pieces **cannot** finish this particular frozen four-piece placement: the target eleven-gon is too long for a connected union of one disk from each separated source component. See the complete component/diameter argument in [the checkpoint](../CHECKPOINT-05.md) and its [independent exact replay](../audit_synthesis4.py). Other phases, and other placements of the transferred material, are not excluded.

![Matched pieces and residual material](lattice-4.svg)

## Construction and exact coordinates

Set the circumradius of the dodecagon to one and its rotation to zero. Both parents have area 3. With $q=\tan36^\circ=\sqrt{5-2\sqrt5}$ and $s=\sqrt{12q/5}$, the pentagon's right half $Q=(a,b,c,d)$ has
$$a=(0,-s/(2q)),\quad b=(s/2,-s/(2q)),\quad
c=b+s(\cos72^\circ,\sin72^\circ),\quad
d=(0,s/(2\sin36^\circ)).$$
Let $U=c-a$, $V=d-b$, and $C=a+b$ as complex coordinates. Copies of $Q+iU+jV$ and $C-Q+iU+jV$ tile the plane by the familiar half-turn tiling of a quadrilateral. The dodecagon centre is the exact point $U/10$.

In the dodecagon $D$, remove its two overlaps with $D-U$ and $D+U-V$. The retained part meets four tiles: $Q$, $C-Q+V$, $C-Q+U$, $C-Q+U+V$. The first transfers to the right half unchanged. In each other tile $v-Q$ use $z\mapsto\bar z-\bar v$ to transfer the material to the *left* half. In both parents, pale warm colours in the figure indicate material still to dissect. This construction does not use the catalogued ten-piece coordinates.

The complete exact corner descriptions are the short integer line-pair lists in `incidence.json`. In the source, number directed edges consecutively around $D,D-U,D+U-V$ and the above four tiles. In the target, number edges of the pentagon (starting at its bottom-edge midpoint, then to the right) and the four transferred, counterclockwise polygons. Each pair in the file specifies the intersection of two nonparallel supporting lines, hence a unique point of the radical field. The counterclockwise ordering and exact transported faces in the program fix all numbering conventions.

## Reproduction

The proof uses only the Python standard library and the existing [tower-field module at the fixed research snapshot](https://github.com/tara-sooo/math/blob/f3eaa16f0abe40d3270562fd9781a792ddd7f739/research/regular-polygon-dissection-constructions/pentagon-dodecagon-nine/recut/field.py).
    
    python3 verify.py --field path/to/pentagon-dodecagon-nine/recut/field.py
    python3 verify.py --field path/to/pentagon-dodecagon-nine/recut/field.py --svg lattice-4.svg

The optional `--print-material` emits all coordinates as positive common denominators plus sparse integer basis coefficients. The geometric proof uses exact field equality and directed integer-enclosure signs, not coordinates read off an image. It verifies regularity, parent area, every face's simple boundary and containment, congruence by the given isometries, and equality of the oriented boundary chains in both full partitions. At each point away from the edges, the sum of the CCW face winding numbers equals the parent's winding number; this proves no interior overlap or missing open set. Taking closures gives the required closed covers. Floating-point conversion is used only when drawing the SVG.
