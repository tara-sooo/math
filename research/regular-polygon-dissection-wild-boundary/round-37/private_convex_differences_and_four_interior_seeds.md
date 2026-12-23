# Private convex-hull differences have a common separator

This is a necessary connected-material condition, valid for two disjoint open
colours in the plane. It does **not** say that their full convex hulls, or
the two colours themselves, lie in disjoint halfplanes. It gives a
finite-angle (all translations free) relaxation and an example where four
interior points suffice while seven levels of pointwise rim returns do not.
There is no assertion that triangle versus square, or the convex relaxation
on its own, has been solved.

## 1. Two hulls and their strict differences

Let U,V be nonempty, bounded, connected, disjoint open subsets of the plane
and write C=conv(cl U), D=conv(cl V), both compact convex bodies. There is an
oriented line l with

    C minus D in the closed positive halfplane of l,
    D minus C in its closed negative halfplane.                       (1)

Thus the closures and convex hulls of the *differences* have the same weak
separation. The line may depend on the pair, the host and the placement.
In particular proper transverse intersection between their two chords is
impossible; meeting on l or at endpoints is not ruled out.

Here are details, including contacts and flat sides. If C contains D or
conversely, use a line outside the only nonempty difference. If their
interiors are disjoint, ordinary weak convex separation works. Otherwise
choose o in their common interior. Let c(u), d(u) be their continuous radial
extents, u in the oriented unit circle. The directions where c>d and those
where c<d cannot alternate strictly four times around the circle.

Indeed a strictly positive direction has a point x on its ray, in C but
outside D. A linear functional n strictly separates x from D. Maximize n
over cl U to obtain a genuine point a of cl U on the boundary of
K=conv(C union D), still strictly beyond D. The segment [x,a] stays in C
strictly beyond D, so its radial directions are in the same connected
component of {c>d}. The negative case is symmetric. Four strict alternate
components therefore give four alternately coloured boundary marks on K in
the same cyclic order. They are distinct, each has a small cap avoiding the
opposite entire hull, and the four caps can be chosen pairwise disjoint.
For each colour take nearby points in its open material inside its two caps
and connect them by a polygonal path in that open material. Segments from
the respective marks to the nearby points stay in K and in their cap,
except for their boundary endpoint they are in int K. They miss the other
path and the other end joins. Erasing loops yields two disjoint crosscuts of
the Jordan disk K with alternating boundary ends, which is impossible.
This uses connected open interiors, not local regularity of their boundaries.

When positive and negative directions both occur, cut the circle at a
negative direction. Between the infimum and supremum of the now linearly
ordered positive directions no negative direction occurs; outside them no
positive direction occurs. These two endpoints are distinct and have c=d
(negativity near the cut, positivity on some interval). Their common radial
points p,q on both convex boundaries are distinct. On either convex body,
the counterclockwise arc from p to q is on one prescribed closed side of
the line pq and the other arc is on the opposite closed side. This remains
true when pq is a supporting side. On each intervening ray the two radial
boundary points are thus on the *same* side of pq. All radial segments of
C minus D are on its first side and all radial segments of D minus C on
the other. This proves (1).

There is a useful equivalent test for any two convex bodies of positive
area: (1) holds if and only if no four directions in cyclic order give
strict alternating signs of h_C-h_D, the difference of support values.
For the nontrivial implication, four alternating radial signs give four
alternating boundary marks above; the separating support normals at those
marks are cyclically in their boundary order, with h_C-h_D strictly signed.
Conversely, four alternating strict support signs give four alternating
boundary maximizers in the respective differences on the common convex
hull. Cyclic normal order gives cyclic boundary order, also across flat
sides (opposite signs cannot use the same point or supporting face).
Their two chords cross properly: a collinear triple among the four ordered
marks on this convex boundary would put an intermediate opposite-colour
mark on the segment of two same-colour points and thus in the wrong hull.
This contradicts (1). For actual materials see also the independent
support-order and joint-cap arguments in
`nonalternating_hull_ranks_and_three_contact_caps.md` (8fa1b7576ebe93f6c80d902561b4e4674ae38e7e).

## 2. A four-point conflict, with no must-be-straight paths

In either host suppose a0,a1 are known to belong at least to C, b0,b1 to
D. If a0,a1 lie outside any convex outer bound for D, and b0,b1 outside
any convex outer bound for C, the two chords cannot cross properly. The
points need not be exposed, on the true rim, current endpoints, in the
same connected subpiece or even known to be in the material rather than
its convex hull. True own-colour points, their hull combinations, and
their named rigid images are valid sources of marks. One must not transport
a convex-only mark as an actual point of a material. Nor can arbitrary
unions of masks or another label be substituted for the named outer bound.

For example use the fixed all-interior seven-step posture of
`seven_step_interior_rim_control_and_connected_switch_limit.md`
(e6a51fae5223415b6ec677307efa4b69308fb883). Put
V0=(0,h), V1=(-1/h,0), V2=(1/h,0), h^4=3, h>0, and Q=[0,1]^2.
Four strictly interior points suffice: the S-points with barycentric
weights (1,8,1)/10 and (1,1,8)/10 are uniquely admissible for 1 and
2; Q-points (.8,.9) and (.1,.9) are likewise unique for 1 and 2.
On Q, the segment joining f1 of the first S-point to the first Q-point
crosses that joining f2 of the second S-point to the second Q-point.
In each pair both marks are strictly outside the opposite entire
triangle mask. Four signs alternate with absolute determinants bounded
below by .320084, .472107, .383344, .408847, respectively. All twenty
host/mask sign margin lower bounds exceed .019948 (raw affine slacks,
not unit distances). The fixed standalone rational-interval checker is
`check_four_interior_hull_seeds_at_seven_steps.py`,
d5ff71e57929b3b7a9d708c10d65d3265a0809ec. A neighbourhood of postures
retains this four-point contradiction by strictness. It uses neither rim
switches nor any area inequality. It catches this control; it does not
show that every posture fails at four marks.

## 3. Finite affine tests for an all-direction relaxation

Here is a way to test the strength of (1) without guessing six separator
orientations, without testing a quadratic intersection of two moving
chords, and without fixing translations. For S,Q and fixed orthogonal
linear parts R_i ask for f_i(x)=R_i x+t_i and three compact convex bodies
C_i satisfying

    C_i subset S, f_i C_i subset Q; the two respective unions are S,Q;
    every pair in each tag satisfies (1).                              (2)

Add fixed compact convex nondegeneracy guards in each C_i if desired;
in the 3x4 case fixed small solid triangles at the corresponding true
triangle tips are available from the uniform geometrically exclusive
tip sectors. In what follows pin at least three specified noncollinear
points per body (or fixed small closed triangles); this avoids a
degenerate limit when invoking the support criterion. One may also add
named true points or a feasible common convex-hull point on each host
as *extra necessary* conditions. (2) deliberately drops connected
open material realization, disjoint interiors, and area transfer.

Choose increasing finite dense samples in both hosts and finite direction
samples becoming dense in each circle. For each sample assign one of its
possible three owners (finite disjunction). For each i, tag and sampled
normal choose a support witness as a point of the **source** body, using
its transform when the support is on Q. All pinned points and sampled
owners join this same i-list (a target sample has source coordinate
R_i^T(q-t_i)). Constrain every i-list point to lie in S and its image
to lie in Q. A chosen support witness must maximize the sampled linear
functional over this entire i-list in that tag. Use the resulting support
values on each tag/pair and forbid a strict alternating pattern on
every four sampled normals in cyclic order, with both sign choices.
All constraints for fixed R_i are finite Boolean combinations of affine
equalities and inequalities in t_i, witnesses and optional common
points; the forbidden strictly ordered patterns are weak disjunctions.
Their finite lists of convex hulls realize these same sampled support
values. A given real solution to (2) supplies its actual maxima, and so
passes every finite test.

Conversely if every level passes, take a subsequence of the finite
i-list hulls converging in Hausdorff distance (compact convex bodies
inside S), and translations converging since each i-list has a fixed
source pin and its image lies in bounded Q. The limits have both
containments. On either host every member of the dense sample belongs
to the finite union of the three limit hulls (distance to that union
tends to zero), so the limits really cover each host. Support functions
converge uniformly; any four strict alternating directions of a limit
pair would persist on four sampled directions of a fixed level, an
impossibility. The noncollinear pins and §1 give (1) in the limit.
Thus the finite tests are exact for **(2) with the chosen guards**,
not for the full dissection problem. Rational tangent charts for R_i
and their two determinant signs turn each fixed level into a
three-angle semialgebraic problem after linear variables are projected.
No a priori finite level, computational complexity bound, or area Hall
certificate is claimed.

### Strategy checkpoint

Four pointwise geometric ownership constraints plus connectedness
strictly improve the seven-level walk test on its own hard example.
Testing upper masks themselves for (1) is **not** necessary: it is the
three coupled *actual convex hulls*, which may be smaller, that must
satisfy it. An impossibility proof via (2) needs to rule out every such
choice in each remaining angular family; a feasible certificate for (2)
would instead isolate a residual where full material realization or
area adds information. Neither inference follows just from a failure
or success of the maximal-mask choice.
