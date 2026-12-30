# A crossing bound independent of the number of dodecagon cuts

Use the direct strip conventions of the [parent calculation](README.md). P repeats by translation. T has two copies of each part per full period, paired by a half-turn about each successive pole on the midline. In TT2 use one cell per half-turn orbit in the overlap of area twice the parent area. Count connected polygonal pieces. All inputs to the strip stage are polygonal disks and reflections are allowed.

**Theorem.** Let the pentagon be cut by one straight segment ($a=2$), or triangulated by two full diagonals ($a=3$). Let the dodecagon have $b$ precursor parts with vertices in the field of totally real algebraic numbers, in the coordinates of a standard unit-circumradius dodecagon. The parts may be nonconvex. In every feasible direct overlay the number $N$ of final pieces satisfies
$$
\boxed{N\ge a+b+3.}
$$

This includes every dodecagon subdivision along its diagonals, with any number of interior junctions. The only finite pentagon input used in the proof is the list of strip period possibilities below. The argument does not require a list of dodecagon strips.

**Corollary.** If the dodecagon parts are convex and all internal edges are contained in original diagonals, the minimum over the two indicated pentagon families and all $b$ is **10**. Section 6 extends this conclusion to every convex three-part pentagon subdivision supported on its diagonals. For $b\le4$ the [diagonal calculation](diagonals/README.md) forces $b=4$ and the original inventory. That calculation applies to either pentagon cut by the period bounds below. For $a=2,b=4$ the [parent calculation](README.md) rules out nine and exhibits ten. For $a=3,b=4$ or for $b\ge5$ the displayed bound suffices.

The result concerns direct overlays. It does not preclude removing some seams after the overlay, changing motions, or using other precursor cuts.

## 1. Pentagon input

Write $s$ for the pentagon side, $\phi=(1+\sqrt5)/2$, $t=s\sin(2\pi/5)$ and $k=3/t=(2+\phi)s/2$. Both parents have area 3. A single straight cut must be a diagonal by the [corner argument](diagonals/README.md). Along two full diagonals there is only one triangulation up to symmetry. Its triangles have side lengths $s,s,\phi s$ twice and $s,\phi s,\phi s$ once.

Neither family has a P strip. Every possible T half-period $h$ belongs to
$$
\{s/2,\ \phi s/2,\ k\}.
$$
Run `python pentagon_strips.py` to check these assertions using the [paired enumeration](README.md#6-reversing-the-roles-tt1-and-tt2). Here are the details needed for the extra triangulation.

The triangle with two long sides has minimum width $t$ by its altitude to a longest side. The trapezoid in the two-part cut has the same minimum width. A P period is thus at most $k<2s$ and can only be $s$ or $\phi s$ by the exposed-edge sum. The three-part P search tries both periods with both faces. If there is no remaining sharp gap, the two shorter triangles already fill a lower band by the area check. One remaining triangle cannot expose an edge on each of two parallel rims by translation. The T search allows all sums of exposed edges up to $2k$. Its only unanchored partial bands for the triangulation occur at full periods $s$ and $\phi s$. These are retained as possibilities without any restriction on a slide. See the parent calculation for the two-part P check.

In particular $h\le k$. For dodecagon side $d=\sqrt{2-\sqrt3}$, a feasible dodecagon **full** period is at least $3/k>12d/5$, as required by the earlier enumeration.

## 2. Why no seams can coincide

Let $F$ be the field of totally real algebraic numbers. Finitely many of them generate a totally real field because each embedding sends every generator to a real number. If $x,y\in F$ are not both zero, $\sqrt{x^2+y^2}$ belongs to $F$, since all conjugates of the radicand are positive. In particular all lengths and unit edge vectors of the dodecagon parts belong to $F$. This applies to all diagonal intersections by the linear equations for intersecting lines. In units of $s$ the corresponding statements hold for the pentagon parts.

In each strip, express directions relative to its rim. A tile exposing an edge at the rim has unit edge directions in $F^2$. This propagates across every contact of positive length, using the relative angles inside each tile. A generic path between tile interiors avoids the finitely many vertices in its path and crosses such contacts, so this covers the whole strip. Slides between layers do not affect directions. Also the dodecagon period belongs to $F$, being a sum of lengths of exposed edges. For a nonconvex polygon, an edge with a segment on a supporting line of the strip lies entirely on that line.

The scale $s$ does **not** belong to $F$. Indeed,
$$
s^2=\frac{12}{5}\tan(\pi/5),\qquad
\tan(\pi/5)=\frac{\zeta-1}{i(\zeta+1)},\quad \zeta=e^{2\pi i/5}.
$$
In the field of twentieth roots of unity the automorphism raising roots of unity of order dividing 20 to their eleventh power fixes $\zeta$ and negates $i$. It sends $s^2$ to a negative number. Hence $s$ has a non-real conjugate.

Put $m=1$ for PT and TT1, $m=2$ for TT2. The intersection parallelogram has sides of lengths $mh$ in the pentagon direction and $L$ in the dodecagon direction. Here $L$ is the full P period in PT and $m$ times the dodecagon half-period in TT. In particular $L\in F$. With $\theta$ the angle between the strip axes,
$$
|\sin\theta|=\frac{3}{hL}\notin F
$$
because $h/s$ is a nonzero element of $F$. If any edge from one tiling were parallel to any edge from the other, the relative direction of the two axes would be a product of directions with components in $F$. This would put $\sin\theta$ in $F$. In particular neither a rim nor a seam can run along an edge of the other tiling.

## 3. Counting fragments

Cut each infinite strip by the two rims of the other strip and all their periodic repetitions. In one parallelogram let $R$ be the number of connected pieces of pentagon tiles and $B$ the corresponding number of dodecagon pieces, before intersecting the two subdivisions with each other.

A transverse rim segment meeting tile interiors in $n$ open intervals makes $n$ extra fragments. Each such interval is the interior of a chord of a polygonal disk with distinct endpoints on the boundary. Cutting along it separates the disk into two disks. This also counts a nonconvex tile entered several times. Endpoints shared by successive chords do not interfere with the successive separations. Counts may be made over a full translation period by summing the cuts of one representative of each tile orbit in the infinite plane.

* A P strip with $b$ parts has $B=b+n$ for a single transverse cut per full period.
* For T with $q$ parts and $m=1$, consecutive cuts through poles divide a full period into two congruent subdivisions exchanged by half-turn. The count in one parallelogram is $q+(n_0+n_1)/2$, where $n_0,n_1$ are the two cut counts.
* For T with $m=2$, a single cut per full period gives $2q+n$.

Every T cut count is even and at least two. Its midpoint is a pole, which cannot be in a tile interior because the partner would overlap. The two halves are exchanged by half-turn. The absence of parallel edges guarantees interior intervals.

Make a bipartite graph with these $R+B$ fragments as vertices, joining two whenever their interiors overlap. The graph is connected. A generic path inside the parallelogram between any two common cells avoids vertices and seam crossings. At each crossing it changes only one of the two fragment labels, since seams cannot coincide. Thus the number of positive-area common cells is at least $R+B-1$. In TT2 the central half-turn pairs cells without a fixed positive-area cell. In all three cases
$$
N\ \ge\ \left\lceil\frac{R+B-1}{m}\right\rceil .
$$

## 4. The short pentagon periods force extra cuts

If $h=s/2$, then $L\ge 3/h>2\phi s$. Every pentagon tile has diameter at most $\phi s$. Each transverse cut of the pentagon strip therefore has at least four intervals by evenness.

If $h=\phi s/2$, the strip width is $W=3/h=\sqrt5\,t$. On each rim there is exactly one edge per full period, of length $\phi s$, because two edges would have length at least $2s$. Every tile resting on such an edge has height at most $t<W/2$.

Suppose a cut through a pole had just two intervals. Each half, starting at the pole and ending on the rim, would lie in a single tile. That tile must meet the rim at a vertex, since a rim edge would give insufficient height. Take this vertex as origin, use coordinates in units of $s$, and measure vertical distance into the strip. The pole is on the boundary of the same tile at height $W/(2s)$. All tile vertices have coordinates in $F$. If the pole is a vertex or lies on a nonhorizontal edge, its coordinates also lie in $F$ by intersection with the known horizontal line. The direction from the origin to it would then have components in $F$, contradicting Section 2.

The remaining possibility is a horizontal tile edge at height $W/2$ above the rim. By convexity this would be the height of the tile normal to one of its edges. For the two kinds of triangle and the trapezoid the only such heights are $t/\phi,t,\phi t$. None equals $\sqrt5\,t/2$. Thus again each cut of the pentagon strip has at least four intervals. This reasoning allows arbitrary slides.

## 5. Combining the counts

When $h=k>2$, a transverse cut of the dodecagon strip has length $mk>2m$. Every dodecagon tile has diameter at most 2. This gives at least two intervals for PT and at least four for TT2. For TT1 the basic even count on both strips suffices at every period.

| Method | Period case | $R$ at least | $B$ at least | $N$ at least |
| --- | --- | ---: | ---: | ---: |
| PT | $h=k$ | $a+2$ | $b+2$ | $a+b+3$ |
| PT | short | $a+4$ | $b+1$ | $a+b+4$ |
| TT1 | any | $a+2$ | $b+2$ | $a+b+3$ |
| TT2 | $h=k$ | $2a+2$ | $2b+4$ | $a+b+3$ |
| TT2 | short | $2a+4$ | $2b+2$ | $a+b+3$ |

The argument leaves only a small range of precursor counts to test in this family. With a single straight cut on the pentagon, a nine-piece direct overlay would require at most four dodecagon parts. If the pentagon is triangulated by full diagonals, it would require at most three.

## 6. T-junctions on the pentagon side

**Extended corollary.** For a pentagon cut by one straight segment or split into three convex polygons along its diagonals, and any convex dodecagon subdivision along its diagonals, the minimum over all these direct overlays is 10.

The remaining pentagon cases each have a single T-junction. No three diagonals of a pentagon concur in the interior, so a three-way junction without a straight sector is impossible. Number the tips from 0 to 4 in cyclic order. Cut 0–2 and let $J$ be its intersection with 1–4. Add 1–$J$ to split the cap or 4–$J$ to split the trapezoid. These two cases and full triangulation exhaust the possibilities up to symmetry. The golden ratio gives $|0J|=|1J|=s/\phi$ and $|2J|=|4J|=s$.

For the cap split the original trapezoid still forces width at least $t$. For the base split the remaining rhombus has altitude $t$, giving the same bound. The shortest edge is $s/\phi$. The maximum tile diameter is at most $\phi s<3s/\phi$. The search uses translates from $-3$ to 3. Convexity implies overlap with the first self-translate whenever there is interior overlap with a farther one.

The P check in `pentagon_strips.py` tries every sum of exposed edges up to $k$. It finds no P strip. In an unresolved lower band either a single triangle remains, or the rhombus spans the lower band at period $s$. In the latter case the two remaining triangles would have to occupy opposite rims of a substrip of height $\phi t/2$. The original cap could only rest on a side of length $s$, requiring height $t$. This is impossible.

For the T check the only possible full periods are $s,\phi s,(2+\phi)s$ and, for the cap split, one extra value $\sqrt5 s$. Every unanchored prefix is at one of the two shortest periods. At $\phi s$ the height argument in Section 4 still works. The smaller triangles are copies of the two triangle types scaled down by $1/\phi$, so their additional heights are at most $t$. The rhombus has height $t$ on each edge. None introduces a horizontal support at $\sqrt5 t/2$.

The new half-period $h=\sqrt5 s/2$ is less than $k$, so the earlier dodecagon search still applies. The basic interval counts of Section 3 give $N\ge a+b+2$ for PT and TT2, and $N\ge a+b+3$ for TT1. With $a=3$ only $b=4$ in PT and TT2 needs a further check. The dodecagon inventory is forced by the diagonal calculation.

For this period the program finds six distinct centered pentagon tilings. For PT only the longer of the two possible dodecagon P periods permits a crossing. For each of the four dodecagon rows and both tilts the program sweeps the sufficient open intervals of the [parent calculation](README.md#4-real-phases-and-counting). The overlap coordinates have absolute value below 4, the horizontal pentagon tiles have initial coordinates between $-1$ and $6h$, and the normalized blue tiles start in one period. Periods exceed 2. The program checks these bounds and uses offsets $-6$ to 6. The 48 cases all have at least **12** cells.

For TT2, `tt.check` tests all 19 unstacked dodecagon rows, both tilts and both independent parity choices, giving 912 cases and at least **13** cells per parent. Stacked TT2 reduces to PT as in the parent note. These numerical entries are certified lower bounds, without any claim that they are attained. Thus this last pentagon case also excludes nine.
