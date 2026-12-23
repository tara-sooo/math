# Even complete convex hulls and any prescribed local Hall rank can miss a global loss

**Strategy control, not a dissection witness.** For any pair of distinct
equal-area regular polygons S,T whose smaller side count k satisfies
1 <= N <= k^2/480 (N an integer), the following can all hold at the
**same** three direct motions f_i. Host orientations are arbitrary and fixed.

1. The three full geometric convex masks M_i=S intersect f_i^{-1}T and
   their rigid images f_i M_i cover both entire hosts. They contain common
   interiors on both tags. Each pair of convex bodies on each tag has
   line-separated private differences, hence satisfies the entire
   all-direction convex-hull test of
   [the four interior seeds theorem](private_convex_differences_and_four_interior_seeds.md),
   not only a preselected finite list of normals.
2. On each true rim one can select three consecutive closed arcs covering
   the rim, one contained in each specified mask, with a strict
   geometrically exclusive open rim subarc for every label. This is a
   geometric selection, not ownership by actual disjoint materials.
3. Every point Hall test of up to N sites in either direction, and every
   union of up to N Borel packets each of diameter <=1/(120N), passes.
   In the same pose a union of at most 256 N^2 disjoint small open disks
   loses area strictly. There is not even a fractional allocation.
4. The relative translation subgroup is dense in the plane. One can
   also demand that the *actual* group contains the half-turn at every
   true edge midpoint on both hosts, so that the prior true pointed
   signed rim defects vanish in the sense of
   [the exact zero controls](dense_zero_pointed_rim_controls_and_rank_two_survivors.md)
   (6902364969a0841a1e12505398064c77bb70f9ee). No assertion that the two
   angles are algebraically independent **together** with this last
   midpoint requirement is being made.

The quantitative Hall and global disk bounds are those of
[R34's fixed local Hall theorem](../round-34/no_uniform_hall_rank_for_regular_pairs.md)
(3fe99bb1d5528440fa2680b35354b51a3d5c26ed). The additional condition here
is the complete common rigid convex **body** model with line-separated
private differences for all three pairs on both tags, together with the
geometric arcs and exclusive anchors. We explain why the existing
counterexample has them robustly, rather than extrapolating from point
Hall tests to connected open resources.

## 1. Translated copies cross only twice, and do so robustly

Normalize the common area to pi and put both centres at the origin.
In the notation of R34 put delta=1/(12N), epsilon=4/k^2 <= delta/10;
both hosts lie between the two concentric disks of radii 1-epsilon
and 1+epsilon. Start with the three translations f_i(x)=x+delta*w_i
whose unit directions are equally spaced by 120 degrees.
R34 §3 chooses their common phase outside a countable exceptional set.
Further avoid the following finite sets of phases for each of S,T and
each i<>j: the difference of translation vectors is parallel to a side,
or a vertex of the first translated polygon lies on a support line of
the second, in either order. Each condition is a fixed scalar projection
equality on a rotating vector of nonzero length.

For either host polygon P and one such translation difference u, work in
coordinates in which u=(d,0), d>0. The parallel section of P at height
y is [l(y),r(y)] and that of P+u is [l(y)+d,r(y)+d].
The width w(y)=r(y)-l(y) is concave and continuous on the projection
interval. It vanishes at both endpoints (the support is a vertex there)
and has maximum greater than d: the inner disk diameter exceeds d.
The two boundaries cross at *exactly* the two heights w(y)=d, once
on each side of the nonempty superlevel w>d. Concavity prevents a
flat interval at this level on either side. The crossings are proper
and in relative edge interiors by the finite phase exclusions.
All other pairs of closed edges are strictly apart. Small independent
isometries of the two copies preserve these two proper crossings and
do not introduce another: there are only finitely many edge pairs.
In particular this applies simultaneously to the pairs
(f_i S,f_j S) and (f_i^{-1}T,f_j^{-1}T) for all sufficiently
small independent perturbations of our three translations.

If two convex polygons cross properly exactly twice, their private
differences are weakly separated by the chord through the two
crossings. For example take a common interior point: on each of the
two open angular intervals cut out by the crossings, the signs of
the radial extents are constant, and the pair of corresponding
boundary arcs is on one side of their chord. This reasoning is
unaffected by collinearities on the subsequently imposed *host*
boundary. Indeed for a common clip H one has exactly
    (H intersect C) minus (H intersect D) = H intersect (C minus D).
Thus the same line still separates all private points of the clipped
masks; the two clipped polygons may have coincident rim subarcs.
Congruence of each M_i with f_i M_i across the tags is exact.
A fixed central open disk, for instance the disk of radius 1/2,
is contained in every full mask on each tag throughout this
sufficiently small pose neighbourhood.

## 2. The three physical rims are not being inferred from compactness

On S pick the closed sector of outward radial directions most opposed
to w_i, using both labels at a tie. It has aperture 120 degrees.
For each rim point x in that sector, w_i dot x <= -|x|/2.
The inequality of R34 §1 gives f_i x strictly within T's inner disk;
it is uniform on that closed arc and persists under sufficiently
small perturbations. On T use directions most opposed to -w_i.
The resulting three respective true-rim arcs, including their selected
switches, have the required closed geometric cover. For exclusivity,
take the rim point in direction -w_i on S. For j<>i its translates
in direction w_j have projection at least |x|+delta/2 on that radial
line, hence greater than 1+epsilon, with a margin at least
delta/2-2 epsilon>0. A positive rim interval about it therefore
misses both competing masks, also after sufficiently small changes.
The same calculation for the reverse maps on T gives all six
exclusive rim intervals. None of this asserts that a maximal mask's
*whole* trace equals the selected arc, or contains no other rim
components.

## 3. Simultaneous conclusions and scope

Choose the phase satisfying all generic requirements of §1 and R34.
R34 constructs a strict area deficiency for a finite lattice window in
one tag that remains deficient on an open pose neighbourhood, whereas
its small-packet injective transport works in both directions throughout
a neighbourhood. Intersect those neighbourhoods with §§1–2. Every
pose left has the complete rigid convex-hull cover and still no
fractional allocation. A dense-translation-group choice inside the open
set is elementary (R34 §4). The fixed-host exact midpoint construction
of 69023649 §5 gives the optional exact-zero pose inside this *same*
open set. The midpoint property is not itself claimed open.

This rules out closing the unrestricted theorem **for all side counts**
by complete pseudodisk-like convex hulls, geometric rim selections,
ordinary signed rim tests and bounded local Hall alone, even though the
convex condition can reject a hard small-host posture without any area
calculation. It gives no convex-hull survivor for the specific pair
triangle--square; k^2/480 >= 1 is essential to this construction. The
convex masks are not asserted to be the convex hulls of an actual
common triple of disjoint connected open materials. That realization,
and the global measure deficit already exhibited, are exactly what
this relaxation forgets.
