# Two primary supporting legs in the physical (2,2,0) square-rim allocation

**Verified subcase only.** Use the three cyclic closed physical rim arcs from [every material is exclusive on the square rim](square_all_labels_exclusive_rim.md). Assign each true corner to an incident arc, choosing one when the corner is a switch. Suppose the counts are \(2,2,0\); the four assigned corners are nonapex for their respective two owners. If both of those two owners' tip cones have a positive backward supporting leg, this allocation is impossible, without any restriction on the remaining tip's motion or position. This is not yet the result for an arbitrary two-opposite-bars arrangement with either primary unconstrained.

## 1. Actual opposite bars and one possible middle interval

A corner-receiving material's finite mask can contain at most two true square corners (including an own apex). A \(60^\circ\) cone viewed from any point in the square cannot cover two opposite nonapex corners. If the apex itself is at a true corner, put the square in unit-side coordinates. The cone axis has angle \(\theta\in[30^\circ,60^\circ]\) with one incident side; the projection of the opposite diagonal is \(\cos\theta+\sin\theta\ge (1+\sqrt3)/2>3^{1/4}\), the altitude of the equal-area equilateral triangle. Thus the finite mask misses the diagonal and, on the two incident sides, can count at most the one having a true supporting ray. In particular any two distinct *finite* corners of one slot are adjacent, with or without a self-apex.

The two primary assigned pairs in the present case are nonapex, so their full infinite-cone corner lists are those opposite pairs. As they are each assigned two corners in a single connected colored arc, and the other two vertices are assigned the other primary, each primary actually includes the short arc between its two corners, that is, the complete true square side; a colored arc taking the long way would pass both corners that have to be assigned to the nonempty other arc. The positive exclusive arc of the zero-count material belongs to one of the two remaining **connecting** sides. It cannot be on a primary full side or visit two consecutive sides without receiving the corner between; the cyclic subdivision has disjoint relative interiors. Approximation by points in arc interiors deals with any shared switch endpoint.

Normalize the primaries at \(z_0,z_1\) (label 1) and \(z_2,z_3\) (label 2), and the connecting side with the zero arc at \(e_1=z_1z_2\). The reverse of two sides or a common reflection is covered by the eight determinant words. Along \(e_1\) the assigned word is \(1^*0^*2^*\); along \(e_3=z_3z_0\) it is \(2^*1^*\). A sample may miss a positive block, so the test permits empty sampled runs.

The cone of slot 0 must reach an open subinterval of \(e_1\). A zero-corner forward arc must therefore be on facet 1. A singleton must count \(z_1\) or \(z_2\); a pair must start at 0, 1, or 2. These give the six codes **1,5,6,8,9,10**. This argument still permits an apex on the boundary: a positive backward extension is on a facet containing its counted nonapex far corner, so adds no new candidate facet. The two primary codes are 8,10.

## 2. Finite verification

[check_square_two_opposite_assigned_bars.cpp](check_square_two_opposite_assigned_bars.cpp) is fixed at **9a541136dcd300b40a7ca53c4770763a3684b072**. It retains all the geometric and actual-color tolerances of [the nine-variable square test](square_all_labels_exclusive_rim.md), but **does not** impose that the primary masks alone cover the square or all of \(e_1\). The only continuous two-primary connecting-wing inequality is on \(e_3\). Both full bars are physically imposed. Root probes in the host are tested under all three original moves as usual. In particular this proof does not assume suppression of the zero-vertex material; it has an exclusive open interval.

On the two other sides take ordered interior probes at sixteenths. For each point, a named candidate is possible unless it is ruled out by a strict rigid mask miss or a strict other-label demand at its reverse image. Greedily assign each point the earliest possible label no earlier than the preceding chosen block, in the two finite words above. If this fails, monotonicity of the three assigned arcs rules out the pose box (taking an earlier feasible block never reduces the allowed suffix). A further ten-point test on \(e_3\) requires physical membership of at least one primary. The true finite mask of slot 0 must meet \(e_1\) somewhere: pull the two endpoints back by its isometry and clip the segment parameter by the three scalar linear source inequalities, expanded by the same pose and arithmetic errors. Degenerate point intersections are kept. The usual six source-body arms are imposed independently.

Compile the fixed file by `g++ -std=c++17 -O3 check_square_two_opposite_assigned_bars.cpp -o tb`. For the result stated here run:

~~~sh
for t in 1 2; do for u in 1 2; do
  for c in 1 5 6 8 9 10; do for s in 0 1 2 3 4 5 6 7; do
    ./tb "$s" "$c" "$t" "$u" 0 1 || exit 1
  done; done
done; done
~~~

The [192 complete output rows](square_opposite_bars_two_primary_tangencies.txt), fixed at **2d0872673528eada6cba7153a49185e562647077**, produced **5,707,996 visits; 48,508 geometric rejects and 2,805,586 other rejects; zero unresolved; maximal depth 32**. Every index tuple occurs once and each row is a full binary tree. The first four columns are sign, third-slot chart, first and second primary leg flags; the remaining columns are as in the suppressed-rim verifier. A zero flag is supported as a distinct no-positive-leg computation, but those rows are not part of this theorem. No restriction is imposed on whether the zero-allocation tip itself has a supporting leg. Full unconstrained \(2,2,0\), the \(2,1,1\) branch and general side counts are not thereby excluded.