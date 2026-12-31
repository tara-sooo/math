# Pentagon to dodecagon in nine pieces — a restricted obstruction

2026-12-31 JST. Independent construction research following [Round 03](../ROUND-03.md).
The goal is a dissection into nine closed polygonal Jordan disks with disjoint interiors. Reflections are allowed.

**Result.** The minimum is **10** across the direct PP, PT, TT1 and TT2 overlays of the stipulated precursor parts, including all strip arrangements and all real phases. In the PT construction no two cells even have the same induced motion, allowing either face of every precursor part. This leaves the unrestricted nine-piece problem open. The proof does not cover recutting cells or reassembling their unions with new motions.

**Extended result.** The [proof for all convex diagonal subdivisions](ALL_DIAGONALS.md) removes the limits on the numbers of precursor parts on **both** sides. Whenever every internal edge lies on an original diagonal, the minimum over the four direct strip methods is 10. Endpoints may be interior intersections. The [crossing argument](CROSSINGS.md) rules out coincident seams, then bounds the count by the number of cut tiles. The [finite search](diagonals/README.md) handles the remaining small inputs. The result also allows an arbitrary single straight cut of the pentagon.

[Five-part dodecagon precursors](diagonals/FIVE.md) with at most one junction admit a stronger PT bound. A [separate test](ROSETTE.md) treats nonconvex patches of squares and triangles.

## Recutting and reassembling the materials

The [six-to-five search](orbit/README.md) leaves [11 motion tuples](orbit/pending.json) unresolved out of 180320 in 28 specific layouts. All keep A, D, E, G fixed and remove the old motion of H. The [diagram](orbit/residual.svg) shows the region to recut. For five to four using retained motions, all 143472 tuples in those layouts are excluded.

The [three-to-two calculation](recut/README.md) allows arbitrary new motions, with seven cells fixed in both assemblies. All 3360 choices in the same 28 layouts are excluded. Separately, [free reassembly](puzzle/README.md) of all ten intact cells rules out a common rigid pair at every phase attaining ten in this short-period family. A [numerical search](puzzle/SCREEN.md) also tests higher cell counts and 410 additional splits.

## Source and examples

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

## 6. Reversing the roles, TT1 and TT2

The same two cuts also admit a check of the other direct strip constructions. The relevant descriptions are [TT1](https://www.gavin-theobald.uk/HTML/TT1-Dissections.html) and [TT2](https://www.gavin-theobald.uk/HTML/TT2-Dissections.html). For this section, the dodecagon may also have a T strip with one copy and its half-turn partner for each of the four parts. No other changes to the precursor cuts are allowed.

```sh
python turns.py
python tt.py
```

The numerical entries here are certified **lower bounds**. They need not be attained. In particular TT overlays with a dodecagon strip made by stacking two P strips must be handled separately.

| Direct overlay with these cuts | Placement cases checked | Cells required per parent |
| --- | ---: | ---: |
| TT1, except the stacked case | 384 | at least 11 |
| TT2, except the stacked case | 864 | at least 11 |
| TT2, stacked | reduces to §4 | at least 10 |
| TT1, stacked | cannot cross at the required angle | — |
| P strip on the pentagon side | no such strip | — |

### There is no pentagon P strip for this cut

Its period in side units could not exceed $(2+\phi)/2<2$, by the minimum width of the trapezoid. The exposed edge sum thus forces the period to be 1 or $\phi$. The width would be strictly greater than $t$, so the two rims would have to expose different tiles. In the first case the width is $(2+\phi)t/2>\phi t$, greater than the height of either tile based on a unit side. In the second case both exposed edges are of length $\phi s$, and both heights are at most $t$. In either case the trapezoid cannot reach the triangle's rim, where the triangle narrows immediately. This rules out both PP and the reverse PT.

### Paired enumeration

Write $2k_A,2k_B$ for the full periods, $3/k_A,3/k_B$ for the widths, and $m=1,2$ for the overlap area in units of one parent area. The necessary condition is $3/(m k_A k_B)\le 1$.

Each full period is a sum of rim edges drawn from two copies of the cut. The pentagon full period is at most $(2+\phi)s$. The dodecagon full period is at least $3/k>12d/5$, even with $m=2$. Its upper bound is $2(3+\sqrt3)d$. In fact the widths of part 3 normal to its six edges, in side units, are

$$
(3+2\sqrt3)/2,\quad (3+\sqrt3)/2,\quad (3+2\sqrt3)/2,\quad
2+\sqrt3,\quad 2+\sqrt3,\quad (3+\sqrt3)/2.
$$

A convex polygon attains minimum width normal to an edge. Dividing the area of two parents by that minimum gives the upper bound. The smallest pentagon period tested is $s$, with each tile having diameter at most $\phi s<2s$. Thus the finite translate range from §2 still works for both polygons.

The same sharp-gap recursion now uses the first repeated part type to determine the half-turn. At the first repetition the two copies must be interchanged, up to a full period. Pair the first vertex of one with every vertex of the other. For each matching center, check all vertices and the midline condition, insert the forced partners of every other placed part, and require future placements in pairs. The fivefold arithmetic uses $\mathbb Z[\sqrt5]$ in coordinates $4x/s,4y/t$. The ten allowed directions have components proportional to $(\cos(j\pi/5),\sin(j\pi/5)/\sin(2\pi/5))$ in these coordinates. This positive diagonal coordinate change preserves cyclic order and the distinction between gaps smaller and larger than a straight angle.

There are two checks in the event that no sharp gap remains at a partial packing. For the pentagon a branch of this kind could be discarded if both copies of one type had been used, one meeting the lower rim and neither meeting the upper rim. For the dodecagon the checker requires one of every type, all in the lower half. By area these fill the lower half exactly. The only possible extension is an inverted copy with an arbitrary horizontal slide in the upper half. If either test failed the enumeration would stop. The paired search does not discard an undetermined slide as if it were a discrete case.

For a stacked dodecagon strip each half is one of the P strips in §2. Its full width is at least $2\cdot 3/((3+\sqrt3)d)=\sqrt6>k$, excluding TT1. In TT2 the middle and outer lines meet consecutive pentagon anchors. Selecting one half gives a direct PT overlay with the slide already included in §4.

### Counting the other TT placements

Normalize a half-turn center of each row to the origin. There are 8 pentagon and 19 dodecagon centered rows after eliminating equal vertex sets modulo full periods. Counts need not be inequivalent modulo further symmetries. The enumerator uses every bottom edge, including both faces. For either polygon a reflection taking the upper rim to the lower rim is therefore included.

Use the map of §4 with $\ell=3/(m k_A k_B)$ and either sign of $c$. Center the overlapping parallelogram at the origin. Translate strip $J$ along itself by $(i_J-m/2)k_J$, where the indices $i_A,i_B$ are independently 0 or 1. These choices put the two boundary crossings of each midline at allowed half-turn centers, exhausting both parities. The common longitudinal span is $m k_A$ on the first strip and $m k_B$ on the other.

The checker verifies $1<2k_A,2k_B<5$. Both longitudinal coordinates in the parallelogram have absolute value at most $m(k_A+k_B)/2<5$. The normalized tile left endpoints lie within one full period before the parity shift and tile diameters are less than two full periods. Translates -9 through 9 therefore suffice. A pair is counted only if every strict projection overlap is certified by directed integer bounds. Tangencies and undecided signs are omitted, which can only decrease this count.

TT1 uses the common area once. In TT2 the central inversion exchanges the two copies in each strip. No positive-area cell is fixed, since each tile is sent to a different tile with disjoint interior. Selecting one cell per pair gives the ceiling of half the certified count as a lower bound. The minimum certified bound over the unstacked placements is 11 for each method. Together with the explicit PT construction this establishes **10 as the minimum for direct PP, PT, TT1 and TT2 overlays of the specified cuts taken together**. No arbitrary nine-piece dissection is ruled out by this result.

## 7. A transfer outside the fixed pointwise correspondence

The second row of the opening diagram admits a local change of cuts. It illustrates the extra freedom that remains after §5. This move keeps the count at ten.

![Transferring the thin triangle to the equilateral piece](exchange.svg)

Use the labels of the row 6 diagram. In the dodecagon, piece C is the equilateral triangle $HD_4D_5$. Piece E has vertices $D_0,D_1,X$, where $X$ lies along $D_0D_5$ and $0<|D_0X|<d$. Write $G$ for the motion of D and $J$ for the motion of E, from pentagon to dodecagon. These pieces come from the same unturned base tile and adjacent translates of blue tile 2. Thus $GJ^{-1}$ is the translation by $H-D_0=D_4-D_1$. Indeed the period has length $|H-D_0|=(1+\sqrt3)d$, and the two copies of the common edge have endpoints $D_0,D_1$ and $H,D_4$.

In the pentagon absorb E into D. Applying $G$ adds to the dodecagon D precisely the triangle $HD_4X'$ with $X'=X+H-D_0$ on $HD_5$. It lies in C. Choose a congruence $T_C$ of the original equilateral C onto its dodecagon copy, and cut the inverse image of $HD_4X'$ out of the pentagon C. The new small triangle fills the old E slot by $J G^{-1}T_C$. The rest of C still uses $T_C$. The two larger D copies each lose the old internal seam, and all the new parts are disks.

For the length check, in pentagon coordinates the horizontal base of E runs from the contact abscissa $x_*$ from §4 to $k+cY/\ell$. The other endpoint of the side opposite the contact lies on the line through $(k,0)$ directed by $(c,\ell)$. Equivalently, in the dodecagon E is cut by the image of the horizontal strip boundary through $D_1$. The angle between this line and $D_1D_0$ is
$\delta=\arcsin(\ell)-\pi/3$, with $0<\delta<\pi/6$. Hence $|D_0X|/d=\sin\delta/\sin(2\pi/3-\delta)$ by the sine rule. Numerically $|D_0X|\simeq0.026713614$ and the area transferred is approximately $0.005987693$ out of 3.

Run `python exchange.py` to regenerate the illustration and check both covers and all ten congruences numerically. The dashed segments show the seams removed from D. A nine-piece construction would still have to account for the new small triangle.
