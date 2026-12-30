# Pentagon to dodecagon in nine pieces — a restricted obstruction

2026-12-31 JST. Independent construction research following [Round 03](../ROUND-03.md).
The goal is a dissection into nine closed polygonal Jordan disks with disjoint interiors. Reflections are allowed.

**Result.** The minimum is **10** for the direct PT construction below, including all strip arrangements of the stipulated precursor parts and all real phases. No two cells even have the same induced motion, allowing either face of every precursor part. This leaves the unrestricted nine-piece problem open. The proof does not cover recutting cells or reassembling their unions with new motions.

Gavin Theobald [shows a ten-piece example and asks for nine](https://www.gavin-theobald.uk/HTML/Pentagon.html#Dodecagon). His [PT construction](https://www.gavin-theobald.uk/HTML/PT-Dissections.html) motivates this calculation. The diagrams below are generated from the coordinates here.

![Ten-piece diagrams at a rational phase and an isolated contact](pt.svg)

## Reproduction

Run in this directory with stock Python 3.10+ and assertions enabled.

```sh
python strips.py
python count.py
python motions.py
python draw.py
```

The first three checks use integer arithmetic, directed enclosures and rational comparisons. No geometry library or floating-point tolerance is used for the proof. The optional last command produces the SVG by floating-point clipping and checks both covers, overlaps and congruences numerically. It has no role in the exact bounds.

| Dodecagon translation period in side lengths | Rows modulo translation | Minima by row for positive tilt | Minima by row for negative tilt |
| --- | ---: | --- | --- |
| $1+\sqrt3$ | 8 | 11, 12, 11, 12, 12, 11, 12, 11 | 13, 12, 13, 12, 10, 11, 10, 10 |
| $3+\sqrt3$ | 4 | 11, 12, 11, 11 | 12, 12, 12, 11 |

Rows are numbered from 0 separately for each period. Of the 24 row/tilt cases, three attain 10. Row 6 at negative tilt for the shorter period reaches 10 at an isolated phase. Rounding its phase can create a spurious eleventh cell. The pairwise check compares 102,372 combinations of cell labels and induced poses with potentially overlapping phase ranges and leaves none unresolved.

## 1. Family and normalization

Both parents have area 3. The pentagon has side $s=\sqrt{12\tan(\pi/5)/5}$, and the dodecagon has circumradius 1 and side $d=\sqrt{2-\sqrt3}$. Put $\phi=(1+\sqrt5)/2$.

* Cut the pentagon along one diagonal into an isosceles trapezoid and a triangle. A T strip is a straight strip with one copy of each part and their half-turn partners per full translation period. The same half-turn, modulo the period, exchanges the two copies of each type.
* Write $D_j=(\cos\theta_j,\sin\theta_j)$ with $\theta_j=(2j-7)\pi/12$ and put $H=d(\sqrt3/2,1/2)$. Make the chords $D_5D_8,D_0D_5$ and the cut $D_4H$, where $H$ lies on $D_0D_5$. The four parts in order are $D_5D_6D_7D_8$, $D_4D_5H$, $D_0D_1D_2D_3D_4H$, and $D_5D_8D_9D_{10}D_{11}D_0$. A P strip is a straight strip tiled by all translates of one copy of each part per period. Each copy may be turned over.
* Cross the strips so the two boundaries of P pass through consecutive centers of the half-turns of T. Every positive-area intersection of a T tile and a P tile contributes one cell. Its motion is induced by the two whole-part placements. This definition concerns the direct overlay.

## 2. Exhausting the P strips

Let $k'$ be the T half-period. The minimum width of the trapezoid is $t=s\sin(2\pi/5)$, attained with the parallel sides horizontal. Its widths normal to the legs are $\phi t$. Thus $k'\le k=3/t=(2+\phi)s/2$. If P has period $p$, its width $3/p$ cannot exceed $k'$. Hence $p/d\ge 3/(dk)>12/5$. The strict comparison is checked in count.py.

Each convex P part touching the bottom rim along a segment contributes one entire edge per period. Endpoints can be shared. Thus $p/d$ is a sum of at most one edge length per part. The choices are formed directly from CUT in strips.py. Exactly 14 periods pass the lower cutoff. Coordinates in that program are doubled in units of $d$. All edge directions of any part placed along a prescribed ray differ from that ray by multiples of 30 degrees.

For each bottom edge, place its start at the origin and test both faces. At each partial packing choose an unoccupied sector of angle strictly less than $\pi$ at a placed vertex. The next tile along the first bounding ray must have a vertex there. The interior of a straight edge would require a sector of angle $\pi$. Consequently one of the tested cyclic starts and faces realizes that tile in any completion. The sector mask also includes edge interiors and the exterior of the strip. If no such sector were available before completion the program would abort. No branch encounters this exception.

Reject out-of-strip tiles and interior overlaps by exact signs in $\mathbb Z[\sqrt3]$. Each tile has diameter at most $2/d<2p/d$ in side units. After normalizing left endpoints into one period, relative translates from -2 to 2 suffice. The first self-translate suffices by the same bound. At completion the nonoverlapping tiles have exactly the cylinder area. A remaining relatively open hole would have positive area. Retaining the lowest-index bottom edge at the origin and comparing vertex sets removes translation duplicates. Reflections remain available. This gives precisely the 12 rows above.

## 3. Why the specified T shape is forced

Write $P=2k'/s$ for the full T period in pentagon side units and $b$ for its width. Then $Pb=(2+\phi)t$. The widest P period found above gives $k'\ge 3/((3+\sqrt3)d)>\phi s/2$, so $P>\phi$.

Suppose $b>t$. Each rim needs at least two edges, since the longest edge is $\phi s$. None of the four tiles can contribute an edge to both rims. Only the trapezoid has parallel sides and those are distance $t$ apart. Thus all four contribute exactly once. The half-turn pairs give one triangle and one trapezoid on each rim, so $P$ is $2,1+\phi$ or $2\phi$. For these periods $b$ equals neither $t$ nor $\phi t$. A triangle based on an edge has height $t$ or $t/\phi$. A trapezoid based on an edge has height $t$ or $\phi t$. Thus neither upper tile reaches the lower rim.

Just above the lower rim the triangle loses width at rate at least $s/t$. The trapezoid can gain width at rate at most $(\phi-1)s/t$ when resting on its short parallel edge. Resting on a leg gives zero initial rate, and resting on the long edge gives a negative rate. The lower pair therefore leaves an open gap, a contradiction.

It follows that $b=t$. The trapezoids span the strip, oppositely oriented, with mutually parallel legs. The gaps between them are parallelograms of total base $s$. One triangle cannot fill a nondegenerate parallelogram, so there is exactly one gap, split into the two triangles along its diagonal of length $\phi s$. This determines T up to translation and reflection.

## 4. Real phases and counting

Put $Y=t/2$, $a=s(\sqrt5-1)/8$, $U=s/2-a$, $V=s/2+a$. Take the trapezoid $B$ and cap $C$ in T in the following positions.

$$
B=((U,-Y),(k+a,-Y),(k-a,Y),(V,Y)),\qquad
C=((-V,-Y),(U,-Y),(V,Y)).
$$

Take their negatives and all translates by $(2jk,0)$. An anchor is at the origin. In the P coordinates use

$$
u=cx+\ell y,\qquad v=\ell x-cy,\qquad
w=3/p,\quad \ell=w/k,\quad c=\pm\sqrt{1-\ell^2}.
$$

Use the full P strip $0\le v\le w$ and translate its tiles in $u$ by $(m+\tau)p$, where $m$ is integral and $0\le\tau\le1$. Reversing the anchor choice amounts to a half-turn reversing the P strip and changing its phase. Both orientations of each strip are covered by the enumerated P rows and tilt choices.

The common region in T has horizontal extent $k$ on each line. Its half-turn about the origin is the complementary half modulo $2k$. In P it has extent $t/\ell=p$ along the strip. It therefore supplies one copy of each parent after returning the pieces to their original locations. Every positive-area cell is convex and is a closed Jordan disk. Cover equality follows also at boundary points by taking closures of the finite interior tilings.

Throughout this region $|x|,|u|\le k+p/2<9/2$. Untranslated T coordinates have $|x|<3$ and $k>2$, so $|j|\le1$ suffices. The normalized P tiles have $0\le u<3p$ before shifting and $p>1$, so $|m|\le8$ suffices.

Two convex tiles overlap in positive area exactly when their projections overlap **strictly** on every edge normal from both tiles. Each test is affine in $\tau$. The script encloses its two coefficients by integer intervals divided by $10^{32}$, with outward rounding including division and square roots. Since $\tau\ge0$, using both lower endpoints gives sufficient conditions and using both upper endpoints gives necessary conditions. The respective intersections are rational open intervals. count.py checks all endpoint values, including 0 and 1, and one rational midpoint in each gap. Thus the lower certificate covers the full continuum. The upper certificate at a given phase bounds the number of possible cells.

### Simultaneous contacts

For two rows the lower minimum requires resolving two simultaneous contacts. Both are for $p=(1+\sqrt3)d$, $c<0$. Coordinates below are in the P strip before phase translation.

* Row 6 has $Q=d(\sqrt3/2,(3+2\sqrt3)/2)$ in tile 0 and $Q+(p,0)$ in tile 2. Choose
  $$\tau_* = \frac{Y-\ell(Q_x-p)+cQ_y}{\ell p}
  = 0.57049611680806299975\ldots.$$
  At translate -1 for tile 0 this vertex has $y=Y$. At translate -3 for tile 2 the other vertex has $y=-Y$ because $\ell p=t$. All other vertices lie strictly outside the corresponding supporting lines of $B$. Both candidate intersections vanish at once. The contacts lie strictly inside the horizontal sides. The checker confirms ten other intersections throughout $[0.57049,0.57050]$ and at least one of the two contact pairs at each endpoint. Interpolating an interior witness there with the contact point preserves strict interior up to the contact. A second sweep gives at least eleven cells outside this neighborhood. This proves isolation.
* Row 1 uses the shared vertex $Q=d((1+2\sqrt3)/2,\sqrt3/2)$ of tiles 0 and 2, both at translate -1. Set $Vy-Yx=0$ there. This gives $\tau\simeq0.2311035675768835$. The two tiles lie on opposite sides of the cap diagonal, excluding a different pair of cells.

The function tangency verifies the exact shared vertices and strict supporting signs. It applies the outer interval bound to all other pairs throughout the enclosure of the contact phase. In particular, the row 6 minimum is ten even at the double contact.

## 5. Can two cells travel together?

For a cell let $A$ place its whole pentagon part in T, and let $B$ take its unshifted P part back to the dodecagon. With $M(x,y)=(u,v)$, its induced motion is

$$
z\longmapsto B\left(M A(z)-((m+\tau)p,0)\right).
$$

motions.py enumerates all cyclic vertex alignments and both faces for each whole part. Coordinate intervals can only retain extra alignments. The linear part of a motion is constant and both translation coordinates are affine in phase. For each pair with intersecting outer phase intervals we require equal linear parts and simultaneous equality of both translations. Even allowing independent whole-part symmetry choices for the two cells, no pair passes these necessary tests. Combining cells while preserving the induced pointwise motions cannot improve the count.

This does not exclude a different cut of either parent, a change of the internal boundary between pieces, or a new isometry of a union that need not preserve the original pointwise correspondence.
