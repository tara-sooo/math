# Extending the strip obstruction to all convex diagonal cuts with at most four parts

Consider the [direct strip constructions in the parent note](../README.md) with the same definitions of P, T, PT, TT1, TT2 and cell count. Allow reflections of individual pieces. Enlarge the admissible cuts as follows.

* The pentagon can be cut along **any one straight segment**.
* The dodecagon can be partitioned into **at most four convex polygons**. Every interior edge is contained in a diagonal of the original regular dodecagon. Edges can stop at intersections and several edges can meet in the interior.

**Result.** The minimum over the direct constructions in this class is 10. In fact the pentagon cut must be a diagonal, and only the two dodecagon subdivisions shown below can occur. The two lists of parts agree up to individual congruences. The unrestricted nine-piece question is open here. Recutting, changing the motions of unions, or using other precursor pieces can fall outside the class.

![The two dodecagon subdivisions, with the triangle and one hexagon reflected as a pair](cuts.svg)

Number the tips in increasing angular order from 15 degrees and take the dodecagon side as unit. Both cuts use chords 0–3 and 0–7. For A, join tip 11 to $(1,0)$ on 0–7. For B, join tip 8 to $(-1/2,-\sqrt3/2)$ on 0–7. Reflection in the perpendicular bisector of 0–7 interchanges the two subdivisions of the cap with tips 7, 8, 9, 10, 11, 0. The whole subdivisions are inequivalent modulo the parent dihedral group. A is a rotation of the original cut.

## Reproduction

Run in this directory with Python 3.10+ and GCC supporting C++17 and 128-bit integers. Leave assertions enabled. Temporary files are placed in a separate directory.

```sh
set -eu
work=$(mktemp -d)
python enumerate_cuts.py > "$work/p.in"
python enumerate_cuts.py --paired > "$work/t.in"
g++ -std=c++17 -O3 -fsanitize=signed-integer-overflow -fno-sanitize-recover=all pack.cpp -o "$work/p"
g++ -std=c++17 -O3 -fsanitize=signed-integer-overflow -fno-sanitize-recover=all -DPAIRED pack.cpp -o "$work/t"
"$work/p" < "$work/p.in" > "$work/p.out"
"$work/t" < "$work/t.in" > "$work/t.out"
python check.py "$work/p.out" "$work/t.out"
python other.py
cd ..
python count.py
python tt.py
```

| Number of dodecagon parts | Subdivisions up to symmetry | P angle test | T angle test | P possible | T possible |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 5 | 0 | 0 | 0 | 0 |
| 3 | 151 | 6 | 12 | 0 | 0 |
| 4 | 7,239 | 2,070 | 2,546 | 2 | 2 |

The P run uses 14,402 starts and visits 317,851 nodes. It stops at the first completed strip for each successful input. The T run uses 73,971 starts and visits 7,974,074 nodes. It returns 84 ordinary records and 72 stacked records for each of inputs 1975 and 1982. These are search records, including duplicates. Only the set of input subdivisions matters. The parent computation independently enumerates the rows for their common inventory, including the reflections and longitudinal slides.

## 1. Corner totals and the pentagon

Work on the cylinder of one translation period. For T, additionally quotient by the half-turn that exchanges partners. Use the corners of one copy of each part. All corner angles are strictly less than $\pi$ after suppressing straight vertices. At a rim joint or at an interior junction with one straight-through tile, their sum is $\pi$. Ordinary interior vertices with no straight-through tile give $2\pi$. A fixed point of the half-turn at which corners occur contributes $\pi$ in the quotient. Indeed, a straight-through tile there would be paired with its opposite, leaving no room for corners. The two rims are exchanged in T.

With $r$ parts, $N$ corners and $m,n$ totals of size $\pi,2\pi$ respectively,
$$
m+2n=N-2r,\qquad 2m+3n\le N,\qquad m\le 6r-N.
$$
We need $m\ge2$ for P and $m\ge1$ for T. Each exposed convex edge is exposed in full. The number of rim joints equals the number of such edges modulo the period, even for a single edge closing up. An uncut pentagon cannot group its $108^\circ$ angles, and an uncut dodecagon cannot group its $150^\circ$ angles.

A pentagon split by a proper chord has three possibilities.

* Both endpoints are vertices. This is the diagonal case.
* One endpoint is inside a side. Here $N=8$ and four unsplit angles are $108^\circ$. We have $(m,n)=(4,0)$ or $(2,1)$. A straight total contains at most one $108^\circ$ and a full total at most two. All these slots must be used, so there is no fifth such angle. At least one straight total pairs a $108^\circ$ with a single $72^\circ$ since only four other angles are available. At a side endpoint that would create an additional $108^\circ$. At the vertex it would force the cut to lie along a diagonal.
* Both endpoints are inside sides. Now $N=9$, five unsplit angles are $108^\circ$, and $(m,n)$ is $(3,1)$ or $(1,2)$. The same capacity count rules out any further $108^\circ$, hence also $72^\circ$ among the two supplementary pairs. The first case would need a single $72^\circ$ in a straight total. The second forces the other angles to be $36^\circ,36^\circ,144^\circ,144^\circ$. The two supporting sides differ in direction by $72^\circ$ modulo sign and reversal, so they are adjacent. The cut removes a similar corner triangle with legs $\lambda s$, $0<\lambda<1$, leaving a hexagon.

In the last case only T is possible by the count, with exactly one exposed edge per rim. The two hexagon angles at the ends of any of its edges already exceed a straight total. The rim must therefore be a triangle edge. Its length is at most $\phi s$, so the strip width is at least $(2+\phi)t/\phi>\phi s$ in the notation of the parent note. The opposite triangle does not reach this rim. If a leg is exposed the rim joint needs one further $36^\circ$, impossible. If the base is exposed, one hexagon corner of $108^\circ$ fills the joint between consecutive triangles. There are no straight totals left. Along either leg the adjacent hexagon edge can neither end early nor continue past the triangle apex, as either would create a straight total. Both edges of the hexagon at that corner must therefore have length $\lambda s$. At least one of them is an intact side of length $s$, a contradiction.

The parent note excludes P on the pentagon side for a diagonal. Consequently PT needs a dodecagon P strip, and both TT methods need a dodecagon T strip. The pentagon T half-period is bounded by $k=3/t$ from the minimum width of the trapezoid. In either case the **full** dodecagon translation period in side units satisfies $p\ge3/(dk)>12/5$ by the PT and TT crossing conditions. This bound is used for both searches.

## 2. Exhausting the dodecagon cuts

All 54 diagonals have endpoints among the original tips and have 301 distinct interior intersections. An internal junction of a convex partition must lie at one of those intersections, and a cut reaching the parent boundary ends at an original tip. The code computes these coordinates exactly, verifying that multiplication by 12 puts them in $\mathbb Z[\sqrt3]^2$. It compares partitions by the unordered sets of their faces' extreme vertices modulo all 24 dihedral symmetries.

Here is why the cases in `all_shapes` suffice. If a whole chord is present, split first there. With at most three faces on either side, use successive straight cuts or a three-ray fan inside one half. This argument uses the same small-face classification below for a chord-bounded subpolygon. Intersections on the chord are then allowed as new boundary points.

Suppose there is no whole chord. Suppress smooth degree-two points. Write $i$ for the number of interior junctions. Euler's formula gives $r-1+i$ internal edges. The subdivision graph is connected since all faces are disks. Each junction has degree at least three. Counting internal endpoints bounds the number of arms from junctions to the boundary by $2(r-1)-i$. At least three are necessary. With one boundary contact the same convex face would contain the entire boundary. With two arms at distinct points either that happens again or two convex faces share a seam at both contacts, hence the complete intervening chord by convexity. Thus $i\le 2r-5$.

* For three faces the only extra possibility is a strict three-ray fan.
* For four faces and one junction use a four-ray fan. An opposite pair of rays already gives a whole chord.
* With two junctions there is one link and four arms. Two T-junctions would extend the link into a whole chord, or have two opposite arms at one junction. A single T-junction is generated by a three-ray fan followed by one straight cut. Two strict junctions are generated by `double_y`.
* With three junctions there must be three arms and three internal links. These form a triangle with one arm at each vertex. The routine `wheels` permits flat sectors and suppresses straight vertices of individual faces.

The fan and link tests use cyclic order and the condition that no sector exceed a straight angle. The code checks positive turns and the area sum, then uses a multiset recursion to assign corner angles to totals of 12 or 24 units of $15^\circ$. It retains the largest feasible $m$.

## 3. Constructing the strips

For P, one rim has at most $\lfloor m/2\rfloor$ exposed edges, at most one for each part. Choose it as the lower rim. For T the lower rim has at most $m$ exposed edges, with at most two per part. If both copies occur, the part spans the strip by half-turn symmetry. The T rim search also requires any angle deficit between successive edges to be a sum of available angles, allowing arbitrary repetition. For either search we can reflect a whole strip in a vertical line to place the first chosen edge with the forward face. Only feasibility of the inventory is being tested.

For each rim sum $p$, the height is $A/p$ for P or $2A/p$ for T, where $A=6+3\sqrt3$. At a placed vertex with a vacant sector narrower than $\pi$, the next tile against the first bounding ray must have a corner there. Try every unused corner and both faces. Angles now lie in a $15^\circ$ grid. Reject interior overlaps by the separating axis test. Normalizing each leftmost coordinate to $[0,p)$ places every tile in $[0,3p)$ since $2/d<2p$. Translates from $-2$ to 2 suffice. Once every tile is placed, the area identity gives coverage.

In T, the first repeated label fixes a possible half-turn. Try all cyclic matches and require the center to be on the midline, then insert all outstanding partners and continue in pairs. Until then every used label occurs only once.

**Continuous slides.** If no narrow sector is available, the program verifies by exact area that the placed tiles fill the lower band up to their maximum height. In P we may independently translate the remaining strip and start it at a horizontal edge. In T no case of this kind occurs with the pole already fixed, as checked by assertion. With all labels present once, the remaining half is forced up to the horizontal slide handled by the parent PT bound. With fewer labels, the opposite band must fill the top. The remaining central paired band can translate freely by any distance $x$ if the upper band moves by $2x$ and the pole by $x$. Thus we may restart at a horizontal edge of an unused label. No completion after this last kind of restart occurs. The assertions would stop the check if this claim failed.

The checker uses coordinates scaled by 48 after rotation. The arithmetic is in $\mathbb Z[\sqrt3,\sqrt2]$ with a quick integer enclosure and an exact sign test by two comparisons of squares. Bounds for the enclosure constants are checked by squaring. Sign arguments have coefficient magnitude at most $10^8$, checked during the run. The last comparison fits signed 128-bit integers. The build commands trap signed overflow. No tolerance controls a branch.

## 4. Returning to the parents

`check.py` compares cyclic sequences of angles and squared side lengths in both directions against the parent inventory. The enumerator for the common four parts in the parent note therefore applies to every surviving subdivision. It gives minimum 10 in PT, at least 11 for unstacked TT1 and TT2, and at least 10 in the stacked case. A ten-piece witness is given there. `other.py` also repeats the PT motion comparison after reflecting the triangle and its neighboring hexagon together. For each of A and B all 102,372 tested pairs of poses fail to give coincident induced motions.

A separate [square and triangle calculation](../ROSETTE.md) allows nonconvex precursor pieces of a different kind.
