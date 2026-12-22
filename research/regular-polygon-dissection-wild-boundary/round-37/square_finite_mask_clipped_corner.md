# The triangle's finite base versus a counted square corner

**Status of this edition.** For an actual three-core equidissection of the equilateral triangle and equal-area square, whenever the three apices have **no positive-length backward supporting leg**, the *finite triangle mask* of each slot contains a true square corner other than its own apex. In particular this applies to arbitrarily placed interior apices (not an incidence-zero-dimensional stratum). Reflections and all three tilts are unrestricted. This is stronger than the [infinite-cone conclusion](square_all_apices_count_nonapex_corners.md), but is still about eligibility masks, not a proof that each actual named material contains a square corner. The general reduction below includes tangencies; this edition does not use uncompleted or partial tangent runs to claim a closed-boundary theorem.

## 1. The unique additional chart

Write \(H=3^{1/4}\) for the source altitude in square-side-one units. If \(q\) is inside the \(60^\circ\) cone of a slot but outside \(f_i S\), it must be strictly beyond the transported opposite-side support and hence \(|q-y_i|>H\). In a unit square any pair at such a distance has both coordinate differences larger than \(\sqrt{\sqrt3-1}\), so \(y_i\) is in the small corner square diagonally opposite \(q\), of sidelength less than \(0.145<1/2\). Those four corner squares are disjoint. A single slot can therefore lose **at most one** counted vertex by finite-side clipping.

Every square vertex must be reached by a *finite* mask of a slot for which the vertex is **not** that slot's own apex. Indeed, two apices at one true corner would place two compulsory \(60^\circ\) sectors inside its \(90^\circ\) opening, impossible. With just one apex there, the remaining part of the square corner needs another closed mask, even after accounting for the finite base. The [closed zero-cone exclusion](square_all_apices_count_nonapex_corners.md) shows that every slot counts at least one nonapex corner in its infinite cone. Consequently, if a finite mask has no nonapex corner, its infinite cone counts **exactly one** corner \(q\), which is cut off by the finite base. The two *other* slots together account for all four square vertices by actual finite nonapex incidences. As each counts at most two adjacent vertices, they must reach the endpoints of opposite sides, without overlap between these two counted pairs. This remains true if the slot being examined has its own apex equal to a square vertex: that self-apex is simply not a nonapex incidence.

By square and source symmetries there is just one additional chart: \((4,8,10)\), as defined in the [chart paper](square_open_apex_incidence_and_zero_corner.md). The singleton is vertex 0, cut off by slot 0's opposite base; slot 1's finite mask contains vertices \(0,1\), and slot 2's contains \(2,3\). Thus one must not conflate a zero-corner *finite* mask with the two \((0,2,2)\) configurations for *infinite* cones.

## 2. Affine enclosure for the clipping cap

Return to unit **circumradius**, so the true base height is \(h_S=3R/2\). In the stationary local square coordinates of a slot, let \(q\) be its counted corner (\(X\) or \(\overline X\)), and \(B,U\) the far-exit coordinates from the previous papers. The distance in the cone-axis direction is
\[
  b(q)=\mathrm{Re}(\overline Uq-B).
\]
For slot 0 impose \(b(q)\ge h_S\) (a safe relaxation of strict clipping); for each of the two counted corners of each other slot impose \(b(q)\le h_S\). The derivative in the angle variable \(t\) is \(\mathrm{Im}(\overline U q)-\mathrm{Re}(B_t)\); the two wing derivatives are \(-\mathrm{Re}(B_p),-\mathrm{Re}(B_q)\). Multiply the angular column by \(dt/dv\). The first and second pure angular derivatives have magnitude at most \(1+2.31=3.31\), the mixed derivatives at most \(2\sqrt2/\sqrt3<1.64\). The Taylor additions \(4r_v^2+3r_v(r_p+r_q)\), plus 5000 numerical units, safely enclose these extra rows. In particular the angular quadratic coefficient needed is less than \(3.31(4/3+\sqrt3/4)/2<3\). All four supporting inequalities of the *actual* triangle and square remain enforced in the local tests.

The [closed-apex verifier and proof](square_all_apices_count_nonapex_corners.md) are otherwise retained. The present code also tests the [inverse square-side material prefixes](true_corner_mass_and_bidirectional_square_arms.md) where single physical ownership is certified. In classifying a true vertex's possible owners, exclude slot 0 as a nonapex contributor but **allow any possible self-apex again**, including slot 0's. If a slot is the only remaining candidate, its full quadrant is physically owned there. If both ends belong exclusively to that label, the whole side is physically owned; if the ends differ and the third has a separate exclusive corner, the two endpoint labels cover the side by single-switch prefixes. Check four samples of the guaranteed portions by the same wrong-label/open-neighborhood criterion used in the closed-apex paper. A coarse upper wing (or the whole side when its form is uncertain) only shortens the guaranteed prefixes. No positive clearance uniform in the space of poses is assumed.

Each positive boundary leg requires a slot's upper or lower extreme tilt, respectively \(p=0\) or \(q=0\). One apex cannot have both legs on square supports: their angle is \(60^\circ\), not a possible angle between two square supporting directions. Thus an optional ternary code \(t=t_0+3t_1+9t_2\) encodes ordinary / upper tangent / lower tangent per slot. A tangent fixes the appropriate fraction at zero and restricts the corresponding tilt to the four-unit enclosing endpoint band. No positive supporting extension is allowed for an ordinary slot; the true non-tangent poses are still all included.

## 3. Verified ordinary material poses

The fixed verifier [check_square_clipped_corner.cpp](check_square_clipped_corner.cpp) is **2e7d17f2a0ab2b0f9f17a3256bf7be031572c6db**. Replay this edition by

~~~sh
g++ -std=c++17 -O3 -DCLIP0 check_square_clipped_corner.cpp -o clip4
for s in 0 1 2 3 4 5 6 7; do ./clip4 "$s" 0 1 20000000 4 8 10 0; done
~~~

The revised first output column is the ternary code; the remaining columns are as in the closed verifier. Each run uses one full closed box at each bisection without process partition. Observed 8/8 rows:

~~~
0 0 0 1 20000000 4 8 10 96 96 561263 112613 7 168012 0 52
0 1 0 1 20000000 4 8 10 96 96 498215 107586 208 141314 0 45
0 2 0 1 20000000 4 8 10 96 96 1329951 91370 4 573602 0 51
0 3 0 1 20000000 4 8 10 96 96 2969643 334055 1018 1149749 0 55
0 4 0 1 20000000 4 8 10 96 96 2600961 251062 11 1049408 0 53
0 5 0 1 20000000 4 8 10 96 96 3275633 190229 9 1447579 0 50
0 6 0 1 20000000 4 8 10 96 96 11993773 1468236 31 4528620 0 52
0 7 0 1 20000000 4 8 10 96 96 926003 146640 1 316361 0 53
~~~

This is 24,155,442 visits, 2,701,791 geometric rejects, 1,289 single misses, 9,374,645 other rejects, maximal depth 55 and no unresolved leaf. This excludes the last possible cornerless finite mask in the ordinary case. It does not by itself exclude the regular square or every pose having a positive backward square-support leg.
