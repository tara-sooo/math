# Direct strips for the pentagon and dodecagon with any number of diagonal cuts

**Result.** Divide each parent into any finite number of convex polygonal parts. Require every internal edge to lie on an original diagonal of its own parent. Endpoints may be at intersections, including T-junctions. Reflections are allowed. The minimum number of pieces among **direct PP, PT in either order, TT1 and TT2 overlays** is **10**.

This is a restricted minimum. A new cut through a common cell, joining cells after the overlay, nonconvex precursors, other supporting lines, and constructions outside these four strip methods are not all covered. The unrestricted nine-piece question remains open here.

The conventions and an attaining example are in the [parent note](README.md). The [crossing argument](CROSSINGS.md) treats the two- and three-part pentagon cases and applies to a single straight pentagon cut even if its endpoints are initially unrestricted. This note proves the remaining cases. The old source of the ten-piece upper bound is linked in the parent note.

## 1. A bound on the two full periods

Let $a,b$ be the numbers of pentagon and dodecagon precursor parts. Use area 3 for each parent, with side lengths $s,d$ and $t=s\sin(2\pi/5)$, $k=3/t$, $\phi=(1+\sqrt5)/2$ as before. Write $h_A,h_B$ for a full P period or half a T period, so the corresponding widths are $3/h_A,3/h_B$. In TT2 set $m=2$. Otherwise set $m=1$. The parallelogram has sides $m h_A,m h_B$ and area $3m$. In particular
$$
|\sin\theta|=\frac{3}{m h_Ah_B}\le 1.
$$

The central cell in the arrangement of all pentagon diagonals is a regular pentagon with side $s/\phi^2$. Indeed the diagonals have length $\phi s$ and the two end segments each have length $s/\phi$ by the golden triangle proportions. The original pentagon has minimum width $\phi t$, attained normal to a side. Its central cell has minimum width $t/\phi$. No allowed cut enters the interior of this cell. The part containing it therefore forces $h_A\le k\phi$ regardless of the number of parts.

Write $p_B$ for the **full** dodecagon translation period. In every construction $p_B\ge m h_B$, and therefore
$$
\frac{p_B}{d}\ \ge\ \frac{3}{k\phi d}\ >\ \frac75.
$$
The exact value of the middle expression is slightly below $3/2$, so rounding it up to that threshold would be incorrect.

## 2. No dodecagon with fewer than four parts

The corner test and dodecagon enumeration are given in [the diagonal search](diagonals/README.md). Rerun the period search with the new, lower cutoff $7/5$ in dodecagon side units. All tile diameters are at most $2/d<3(7/5)$ in these units, so the checker now includes three translates in each direction. For a convex tile intersection of interiors with any nonzero self-translate would imply intersection with the first one.

* The P search on 2,076 angle survivors with up to four parts gives precisely the same two four-part inputs as before. In particular the maximum viable P period is $(3+\sqrt3)d$, using the already established list for their common inventory. The shorter cutoff cannot add an input, and any new shorter period would also be below this maximum.
* The T search on 12 angle survivors with up to three parts gives zero, including no unresolved layers. The angle test excludes both an uncut dodecagon and a two-part strip.

Thus $b\ge4$. The first bullet is needed again in the last PP case.

## 3. Reducing to one last case

For both parents the normalized vertices of every precursor are totally real. Each full period is a sum of exposed edge lengths. Thus $h_A/s$ and $h_B$ belong to the totally real field of [Section 2 of the crossing argument](CROSSINGS.md#2-why-no-seams-can-coincide), while $s$ does not. The same argument rules out parallel edges between the two tilings for arbitrary $a,b$. This is important because a shared seam could disconnect the incidence graph.

A P side of the construction contributes at least one extra fragment from a transverse cut. A T side contributes at least two because its cut goes through a half-turn center. The [fragment and graph counts](CROSSINGS.md#3-counting-fragments) give the following inequalities.

| Construction | Minimum fragments on the two sides (P first in PT) | Lower bound on final pieces |
| --- | --- | ---: |
| PP | $a+1,\ b+1$ | $a+b+1$ |
| PT | $q_P+1,\ q_T+2$ with $q_P+q_T=a+b$ | $a+b+2$ |
| TT1 | $a+2,\ b+2$ | $a+b+3$ |
| TT2 | $2a+2,\ 2b+2$ | $a+b+2$ |

The uncut pentagon fails the angle test. For $a=2,3$ use [Sections 4–6 of the crossing argument](CROSSINGS.md#4-the-short-pentagon-periods-force-extra-cuts). Once $a\ge4$ and $b\ge4$, only **PP with $a=b=4$** could attain nine.

## 4. The four-part pentagon cannot supply that P strip

For PP with four dodecagon parts, Section 2 implies
$$
\frac{9s}{10}<\frac{3}{(3+\sqrt3)d}\le h_A\le k\phi.
$$

The program `pent4.py` enumerates the pentagon in coordinates $4x/s,4y/t$ with the first diagonal horizontal. The five tips and five interior diagonal intersections are all possible vertices. A convex face is determined by its extreme vertices. Form the convex hull of each subset and keep exactly those having all their edges on original sides or diagonals. There are 57 candidate faces. The eleven faces that no diagonal cuts through are the atoms of the full arrangement. Every candidate is a union of these atoms. Its bit mask is computed by testing containment of all vertices of each atom. Selecting a candidate through the first uncovered atom at each step gives exactly **80** four-part subdivisions, retaining rotations and reflections.

Try every rim edge sum in the relaxed interval $[9s/10,k\phi]$. The scaled bounds in the code are $18/5$ and $5+3\sqrt5$. Every individual tile has diameter at most $\phi s<2(9s/10)$. The sharp-gap search therefore needs only two translates on either side. Whenever a partial packing offers no sharp gap, the program verifies that the tiles fill their entire lower band by exact area, then starts the next band at an independently chosen rim edge. A completion triggers an assertion. All 630 subdivision and period trials finish without a completion. This eliminates the last PP case.

## 5. Reproduction

First run the [up-to-four dodecagon test](diagonals/README.md#reproduction), the parent checks it references, and `python pentagon_strips.py` for the two- and three-part pentagons. For the new steps, run the following from the directory containing this file with Python 3.10+ and GCC. Leave all assertions enabled.

```sh
set -eu
python pent4.py
cd diagonals
work=$(mktemp -d)
flags="-std=c++17 -O3 -fsanitize=signed-integer-overflow -fno-sanitize-recover=all -DSHORT_PERIODS"
g++ $flags pack.cpp -o "$work/p"
g++ $flags -DPAIRED pack.cpp -o "$work/t"
python enumerate_cuts.py > "$work/p.in"
python enumerate_cuts.py --paired --three > "$work/t.in"
"$work/p" < "$work/p.in" > "$work/p.out"
"$work/t" < "$work/t.in" > "$work/t.out"
test ! -s "$work/t.out"
printf '1975 48 48 0 0\n1982 48 48 0 0\n' | cmp - "$work/p.out"
```

The short-period P run uses 22,153 starts and 398,787 nodes. The short-period T run uses 63 starts and 1,377 nodes. These are independent of the tighter cutoff used for the earlier two- and three-part pentagon enumeration.
