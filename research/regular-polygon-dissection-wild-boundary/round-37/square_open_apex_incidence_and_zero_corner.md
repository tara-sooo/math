# Triangle to square: the open-apex charts and the zero-corner exclusion

**Proved subcase.** Let three connected regularized cores carry an equilateral triangle onto an equal-area square by three Euclidean motions, independently allowing reflection. Let \(v_i\) be the source vertex of the \(i\)-th label and \(y_i=f_i v_i\). If all \(y_i\) are interior to the square, each of the three translated and rotated **infinite** \(60^\circ\) cones at \(y_i\) must contain at least one true square corner. In particular the complete \((2,2,0)\) family is excluded, without fixing or discretizing the three angles or six translations. More generally the same exclusion holds with boundary apexes if neither extremal ray of any slot has a positive backwards rim leg, as explained below. It does **not** follow that each actual material itself contains a square corner.

The remaining nonzero incidence charts are not claimed to be exhausted here. The proof includes one genuine three-core constraint; it does not establish the same theorem for bare fractional transport. No boundary regularity, orientation or measure-zero seam condition is imposed on the original dissection.

## Normalization and the opposite edge

Use the complex plane, the square \(Q\) with vertices \(z_k=i^k\), side length \(\lambda=\sqrt2\), inradius \(h=1/\sqrt2\), diameter 2, and the equilateral source with tips \(v_i=R E_i,\ E_i=\exp(2\pi i\,i/3)\) (the first \(i\) in the exponential denotes the imaginary unit). The source sidelength is \(L=\sqrt{8/\sqrt3}>2,\ R=L/\sqrt3\). Since a compact subset of the target has diameter at most 2, the three tips are necessarily in three different labels, each tip exclusive. A sufficiently small tip sector belongs to that one material and its full image sector lies in \(Q\).

The source altitude \(3R/2\) is **less** than 2: the third square can reach the opposite triangle side. Do not assume that the intersection of \(f_iS\) with the target is the whole infinite cone clipped by the square. Only the incidence and coverage bounds below use the cone as a relaxation. Every local transport test uses the true triangle and square. By [the six physical arms](triangle_square_physical_source_arms.md), on each source side the sum of the two geometric reaches from its ends in the respective image square is at least \(L\). This applies even if the third mask cuts this side. It uses connected material interiors and necessary pair contacts, not just the Hall equations.

For comparison, in side-one coordinates the part of the square from which the opposite source edge can be reached is very small. Any two points at distance at least the source altitude \(H=3^{1/4}\) have *each* coordinate difference at least \(\sqrt{H^2-1}=\sqrt{\sqrt3-1}\). The two points therefore occupy diagonally opposite corner squares of sidelength \(1-\sqrt{\sqrt3-1}<0.145\). Geometry alone does not exclude these contacts.

## Seven charts

For an interior apex, the two boundary rays hit the rim at their far exits and the forward arc between them is in positive rim order. Count all true square corners on this arc (including endpoints). All four corners are counted since the actual masks cover the square. One cone counts at most two, and if two, they are adjacent: the square lies in the closed disk with either diagonal as diameter, and the opposite endpoints subtend at least \(90^\circ\) everywhere else in the square. A zero-corner arc lies on a single square side; record which side. Its endpoints must not be treated as wings extending from adjacent counted vertices.

Write a chart code \(4n+k\), \(n\in\{0,1,2\},\,k=0,1,2,3\). For \(n>0\) its counted vertices are \(k,\ldots,k+n-1\) modulo four in positive rim order. For \(n=0\) the arc is on the facet \(k\to k+1\). Up to relabeling and square dihedral symmetry the complete list is

~~~
(0,8,10)  (0,9,11)  (4,5,10)  (4,8,10)
(4,9,10)  (8,8,10)  (8,9,10).
~~~

Indeed the two remaining nonzero slots in a zero chart must cover two opposite adjacent pairs. Its facet is either one of those two or one of the two gaps. In nonzero charts, the count patterns are (1,1,2), (1,2,2) or (2,2,2). In (1,2,2), the pairs are opposite or overlapping. In (2,2,2), either one pair is repeated or the pairs are three distinct sides. All assignments to source tips are covered since the triangle has all six permutations as symmetries and all eight determinant combinations are tested. A quick equivalent check lists sorted triples in 0 through 11 whose counted corners cover all four, and retains only lexicographically minimal triples under the eight square symmetries, mapping a zero slot by its *facet*.

For 1,2 counted corners use the [Round 36 parametrization](../round-36/pentagon.md): the reference unit \(e\) points to the counted corner or midpoint of the pair. Put \(\phi=0\) or \(\pi/4\), \(X=\exp(\mathrm i\phi),\ Y=\mathrm iX-X\). In coordinates divided by \(e\), the upper/lower far exits are \(X+pY,\overline{X+qY}\). Relative to \(e\) the cone axis is \(U=\exp(\mathrm it)\), \(|t|\le75^\circ-\phi\). Indeed an apex-to-corner direction is within \(45^\circ\) of the corner radial direction, and the cone axis within \(30^\circ\) of that direction.

For a zero slot use the outward facet normal for \(e\), \(X=h-\mathrm ih,\ Y=2\mathrm ih\). Both exits lie on the same facet with interval \([1-q,p]\) in its positive arclength coordinate, so \(p+q\ge1\). Both rays point to the same side, having nonnegative dot product with that outward normal. Therefore \(|t|\le60^\circ\). All six fraction parameters lie in \([0,1]\). Use \(v=\sqrt3\tan(t/2)\) for each tilt. The local apex \(UB\), reaches \(\ell_\pm\), and the two full rigid maps are the explicit Sample/Shape equations of Round 36 §2. They solve the two ray equations for the prescribed far exits; they require no opposite-edge assumption. Conversely every placement under consideration gives at least one chart point. Extra chart points are harmless.

On a facet not filled by a counted pair, let \(l\) be the maximum upper wing among the slots ending at the initial corner, and \(r\) the maximum lower wing among the slots starting at the final corner (empty maximum zero). Without a zero slot there, one needs \(l+r\ge1\). With a zero slot there, one needs either this same condition or both \(l+q_0\ge1,\ r+p_0\ge1\). These follow by writing out the union of initial intervals \([0,l]\), final intervals \([1-r,1]\) and the one middle interval \([1-q_0,p_0]\). The verifier uses only necessary consequences for interval boxes, e.g. lower-bounding a sole left donor by \(1-\max(r,q_0)\). A side already filled by a counted pair needs no check.

The same chart treatment works for apexes on the boundary **without positive backward supporting legs**. A vertex which is itself an apex is counted there only by other slots: two exclusive source tip sectors at one square corner would have overlapping interiors since \(2\cdot60^\circ>90^\circ\). A single such cone cannot cover both adjacent rim germs near the corner, so another closed mask contains that corner. An isolated apex cannot fill an open gap. A positive backward supporting leg would change a wing's arclength and is not included in this verifier.

There is also a simple useful geometry-only localization. In a side-one square some cone must count an adjacent pair \(a,b\). Let \(c\) be a point at inward distance \(1/(2\sqrt3)\) from the midpoint of that side. The \(60^\circ\) chord-angle circle shows \(|y-c|\ge 1/\sqrt3\) for its apex. In particular not all three apices can lie in the open concentric disk of radius \((\sqrt3-1)/2\). This last fact needs only geometric cover, and is weaker than the computed zero-corner exclusion.

## Arithmetic and finite proof

Use [the square verifier](check_square_open_apices.cpp), based on [Round 36's verifier](../round-36/check_five.cpp) and its explicit [Taylor, integer and local Hall soundness proof](../round-36/pentagon.md). Distinguish scale \(D=10^7\) from target diameter 2. The stored square normals are the four \((\pm7071068,\pm7071068)/D\), the enclosing source radius is represented to one unit by 12408065, and the lower source sidelength by 21491398. The inclination bounds in the pair/singleton/empty charts are 4641018,13290495,10000001 units: their true maxima are \(2\sqrt3-3\), \(\sqrt3(\sqrt6+\sqrt2)/(4+\sqrt6-\sqrt2)\), and 1, respectively. These one-sided choices can also be checked by squaring the positive radicals. Root bounds on \(v\) contain the full allowed angles.

Changes to the error proof are as follows. For each single endpoint the operator norms for the apex and either reach are at most \(2/\sqrt3\); the endpoints still have norm at most 1. The wing derivative and its mixed angular derivative are now bounded by \(2\lambda/\sqrt3<1.64\) instead of 1.36. The rotated apex's corresponding mixed bound is less than 3.28. Its angular first and second bounds remain \(4.62,9.24\), those of the unrotated expressions 2.31. Thus valid affine contraction allowances in tilt radii \(d\) and combined wing radii \(b\) are \(9d^2+5db\) for the apex, \(3d^2+3db\) for the reaches. With \(\delta\ge1.16d\), motion remainders are \(6\delta^2+4\delta b\) forward and \(2\delta^2+2\delta b\) inverse. Indeed the forward pure angular bound is \(9.24+L<12\), and the inverse is \(2.31+1<4\). The initial tilt magnitude is below 1.33 rather than 1.56; the host radii/maximum word-domain operand bounds in the cited integer proof do not increase. The square normals' coordinate errors are below one, wing increments' Euclidean errors below three units. With increment norm \(\sqrt2\), the six-unit tilt multiplier error contributes less than nine units to a derivative endpoint; adding the increment and multiplication errors keeps the 16-unit endpoint allowance. The Sample angular derivatives use unit-radius endpoints; the wing derivative samples have only one nonzero argument. The 55, 80, 200, 300, and 400-unit error budgets for samples, rotation and affine rows from Round 36 remain conservative. The 4500-unit contraction pad, 600-unit motion pad, 8500-unit local-test pad are used. Comparisons and bisections are outward. All products remain in signed 64-bit range (initial Taylor addition below 24 units in unscaled coordinates; the original bound 60 on an affine maximum is conservative).

The four passes alternate the four square support inequalities at every apex, the three physical reach sums, and the facet interval constraints. Every eliminated box violates a necessary geometric inequality or contains a strict local Hall obstruction for each pose. The probes use both the *actual* source triangle and actual square: a missed open set, two forced incompatible choices, or recursively competing forced choices. Only generic open neighborhoods are used by these local tests, so irregular or positive-area frontiers are allowed. Bisection includes the common face of both children and reports failure if a live box reaches its depth or width cutoff. For the claimed computation no such leaves occur. This is a paper/integer-computation result, not a Lean proof.

Replay (one process per sign; no interprocess partition is needed):

~~~sh
g++ -std=c++17 -O3 check_square_open_apices.cpp -o open4
for t in '0 8 10' '0 9 11'; do
  for s in 0 1 2 3 4 5 6 7; do ./open4 "$s" 0 1 20000000 $t; done
done
~~~

Output columns are sign, part, number of parts, tilt clamp (inactive here), three chart codes, partition-level visits and owned visits, total visits, geometric rejects, misses, other local rejects, unresolved leaves, maximum depth. The observed 16 rows from the archived verifier (the ordering of independent processes is immaterial) follow:

~~~
0 0 1 20000000 0 8 10 956 956 46265 15622 159 7352 0 46
1 0 1 20000000 0 8 10 956 956 27567 12146 142 1496 0 39
2 0 1 20000000 0 8 10 1170 1170 16657 8242 86 1 0 24
3 0 1 20000000 0 8 10 1170 1170 16655 8240 87 1 0 24
4 0 1 20000000 0 8 10 1162 1162 16317 8064 95 0 0 24
5 0 1 20000000 0 8 10 1168 1168 16323 8070 92 0 0 24
6 0 1 20000000 0 8 10 966 966 28389 12339 161 1695 0 41
7 0 1 20000000 0 8 10 962 962 44581 15282 231 6778 0 45
0 0 1 20000000 0 9 11 2890 2890 142679 42325 194 28821 0 45
1 0 1 20000000 0 9 11 2884 2884 283161 60269 193 81119 0 48
2 0 1 20000000 0 9 11 3868 3868 3048467 290742 7917 1225575 0 51
3 0 1 20000000 0 9 11 3858 3858 5792941 409059 11916 2475496 0 54
4 0 1 20000000 0 9 11 3948 3948 3470135 261834 23222 1450012 0 51
5 0 1 20000000 0 9 11 3952 3952 6079875 427024 15634 2597280 0 55
6 0 1 20000000 0 9 11 4190 4190 3598473 334189 3326 1461722 0 55
7 0 1 20000000 0 9 11 4180 4180 2717553 278890 88 1079799 0 49
~~~

There are 25,346,038 visits in total, 2,192,337 geometric rejections, 63,543 misses and 10,417,147 other local rejections. Each full binary tree has one fewer internal node than leaves, as verified also by these totals. All 16 unresolved counts are zero; maximum depth 55. The mode or signs cannot be dropped. This is not a proof of the five remaining nonzero corner-incidence charts, nor the all-polygons theorem.
