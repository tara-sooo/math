# A third-order Hall gap from a full, untruncated tip cone

In the equilateral-triangle / equal-area square posture problem let C_k be
the closed **infinite** 60-degree cone based at y_k=f_k v_k, obtained
by continuing both true triangle sides to positive rays. There is a
fixed eta>0, with side(S)=1, such that

    max_{i,k} dist(y_i,C_k) >= eta

whenever the three isometries pass the point Hall tests of order at
most three in both directions. Even interior test sites with
closed-host neighbours suffice. In particular some tip has a ball
of uniform positive radius missing one of the *entire angular cones*,
not just an opposite base-cut triangle. No material connectedness,
owner switches, true-rim landing pattern, target cone cover theorem,
positive triple diameter, or prescribed separation of the tip positions
is required.

This strengthens [the finite-mask form](three_site_hall_uniform_tip_omission.md)
(41d0606db2e934708a246d3221d8e79e1261a094), with exactly the same
integer witness tree, the same 40 roots, and no extra numerical
extrapolation. The relaxation concerns the hypothesis used to
parameterize the bad limiting poses. The actual test graph must of
course still use the actual finite hosts S,Q; it is not a Hall test
on the infinite cones themselves.

## 1. Exhaust the zero-omission angular templates

The pose space, with y_i in the closed square and R_i in O(2), is
compact. Passing the one-point tests implies the two solid covers
by continuity and, since the triangle side is greater than diam Q,
one inverse square per distinct source vertex; label by these
vertices. Write r=floor(.069*2^22)/2^22 < 1-diam(Q). The sector
at v_i of this radius is eligible only for i. Every such sector
image must fit Q, and the three open sector images must be pairwise
disjoint. As in the earlier theorem, violation of either property
has respectively an open one-site or two-to-one witness.

Assume the zero-omission condition, y_i in C_k for every i,k.
The following are the three templates in that earlier proof.

* If the three positions are distinct, their three interior angles
  are at most 60 degrees, hence all exactly 60. (Three collinear
  distinct positions are impossible at the middle vertex.) Their
  convex hull is a smaller labelled equilateral triangle: its
  side lambda is at most diam Q, strictly less than one. At each
  position the two rays to the others must be its two true angular
  sides. Thus, in this row, the complete finite-mask incidence in
  fact follows without any computation. The compulsory-sector
  clash excludes lambda<2r. These are the previous eight distinct
  rows.
* If there are just two positions, call the coincident one O and
  the other Z, distance d>0. Both cones at O contain the ray OZ.
  Their compulsory open tip sectors are disjoint, so their
  intersection is precisely this one common side ray, on opposite
  banks. At Z only the direction to O need be in C_2. Thus the
  third bisector points backwards along ZO with error beta between
  -30 and +30 degrees inclusive; both determinant signs are
  allowed. If d<2r, the third compulsory sector overlaps one of
  the first two on an open patch near the midpoint of OZ: the
  backwards direction is admitted, and the union of the two O
  sectors contains a neighbourhood of the midpoint except for
  their common side. Otherwise 2r<=d<=diam Q. These are exactly
  the eight 5-dimensional pair rows. In this case full finite
  incidence at O is **not** assumed: it could lie beyond the
  third opposite base. Nothing in the certified search discards
  such a pose merely for that reason.
* If all positions coincide, the available angle at an interior
  point exceeds 3 times 60 degrees while the finite triangles all
  lie inside those three cones, and at a square vertex it is
  insufficient for the three disjoint forced open sectors. In
  the remaining case the 60-degree sectors must tile a closed
  half-plane along an ordinary square side. This yields the same
  24 one-dimensional rows.

In all three cases the elementary solid-cover/sector failures
above are the same strict finite-site alternatives used by the
previous theorem. In the 2-coincident row in particular there
is no need to bound d by the aperture-dependent reach of the
last finite base.

## 2. Verify the quantifier in the fixed calculation

The [exact fixed checker](check_three_site_complete_tip_incidence.cpp)
is 50c1ebd6078a544fa1ddeba6ac7fd7a191405fa2.
In its Pair::run the fifth coordinate is the full interval
[2*floor(.069D), ceil(.931D)], D=2^22, and the bisector
half-angle tangent spans [-ceil(.268D),ceil(.268D)] with its
two determinant choices. Those upper bounds enclose diam Q and
tan(pi/12), respectively, by the checks written in the source.
The other coordinates are the free square rotation and the full
possible square-centre range from O in Q. Crucially Pair::check
rejects only when a required apex/compulsory sector point lies
outside Q, a genuine host sample has no possible image, or the
bounded-depth actual Hall tree fails with the rank-three guard.
It does not require O to be in the *third finite triangle*, does
not cut d at that triangle's base, and does not impose a
finite-incidence constraint on any pair-row parameter. Checking
the true finite masks in the host sample / Hall routine is just
using the correct original dissection graph; it is not adding
the missing incidence hypothesis. No other row changes.
Thus the fixed 1,129,200 + 69,202 + 180 = 1,198,582 boxes, maximum
depth 35, unresolved zero, apply verbatim. See the linked
finite-mask proof for the open certificate at boundary contacts
and the at-most-three-point extraction from these short words.

Finally the distance from a varying y_i to C_k is continuous:
in the body frame it is the distance from the continuously
varying vector R_k^T(y_i-y_k) to a *fixed* closed cone. The union
of the open rejecting neighbourhoods contains the entire zero
set of the maximum of these distances. On its compact complement
the maximum has a positive minimum (the assertion is vacuous if
the complement is empty). This proves the uniform version
without needing closedness of the whole point-Hall class.

For an actual layout the same local two-label wedge / forced
foreign hull disk conclusions of 41d0606d §4 apply with this
stronger missing set. The complete angular intersection
P=C_0 intersect C_1 intersect C_2 is uniformly away from at
least one true tip since P is contained in the missing cone.
The separate theorem [that all three infinite cones are needed
on the true square rim](three_infinite_triangle_cones_are_rim_essential.md)
gives, for genuine cores, that P is compact and in int Q.
We do not infer a uniform distance of P from the whole rim from
the present single-tip theorem, nor do we rule out all postures.
