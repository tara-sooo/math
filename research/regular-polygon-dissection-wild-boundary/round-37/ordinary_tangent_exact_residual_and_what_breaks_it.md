# An exact two-domino tangent stress test: one-site coverage everywhere, but two distinct positive disks cannot be transported

## Statement and nonstatement

Use the ordinary-tangent two-domino normalization of `two_domino_tangency_has_a_singleton_switch_in_both_tags.md` (a733d96c17a9bb7d9aba602047a91c844269a5d7) and `two_domino_tangent_exact_germ_receivers_and_quarter_stops.md` (742c4fe5ad2e85b775f681f62fd123cce5fca2e3). One can satisfy **simultaneously**, at exact algebraic coordinates:

* full two-way one-point coverage of both *entire closed hosts*, the two named whole adjacent square sides with different owners, two-way endpoint membership of all asserted connected rim traces, the mandatory source-tangent and target-tangent singleton switches of this configuration, singleton choices for all other switches, both earlier noncrossing-bar tests, and numerous other finite incidence/transport conditions;
* both-way protection from a foreign forced-open neighborhood along the *entire untransported true exterior rims*;
* the discrete guard/angle tests described below, allowing continuations up to depth four.

Nevertheless the pose is **not a dissection**. There are two distinct forced square disks of radius 1/100 with identical source preimage. Further, the 1/4 point of one of the actually prescribed source copies of a whole square side would lie in the interior of the wrong material, with a protected open ball of radius 1/10! These are different exact obstructions. Neither extra regularity nor an assumption that seams have area zero is used. This is a reproducible *positive test against one proposed set of necessary controls* and a *negative test for their sufficiency*. It is not a surviving orientation for a real dissection, a counterexample to the component lower bound, or an exclusion of the whole ordinary-tangent family.

## Exact coordinates and reproducibility

Write H=3^(1/4), r=1/H, S=[v0,v1,v2]=[(0,H),(-r,0),(r,0)], Q=[A,B,C,D]=[(0,0),(1,0),(1,1),(0,1)]. Both areas are one. Material i carries v_i to Y_i by f_i(x)=Y_i+O_i(x-v_i); write g_i=f_i^(-1). Put W0=(0,-1), W1=(sqrt(3)/2,1/2), W2=(-sqrt(3)/2,1/2); these are the axis directions of the three source 60-degree cones. The orthogonal O_i respectively have signs (-,+,+), and send W_i to R(delta_i) N_i for N0=(0,-1), N1=(-1,0), N2=(1,0). The exact angles are delta0=-30 degrees, tan(delta1/2)=-267/1000, tan(delta2/2)=-6/25. Slot 0 is tangent to BC, Y0=(1,s), with its source-ray toward v1 pointing to B. Nonapex cone charts are bottom/left/right (third chart 9; counting B,C angularly does NOT mean third material owns B).

Over K=Q(H,sqrt(2)), the 13 coordinates are the common zero of the 13 explicitly indexed affine rows (zero-based)
```
81,52,200,89,87,197,93,147,4805,7117,232,888,17.
```
The exact, self-contained row builder and Gaussian elimination are in `check_exact_ordinary_tangent_rim_control_and_two_to_one.mjs`, commit 4f254a70dfe6fc252556c12e979fe1ec5558f44a. In order they mean s,Y1.x,Y1.y,Y2.x,Y2.y, the source switch fractions v0->v2 and v1->v2, the x-coordinate of the DC switch, the box-normalized x,y of a source site common to all three masks, the two coordinates of a square site common to all three masks, and an angular one-slot witness on AB. The v0->v1 switch fraction is Hs/2 and the right-side switch is Y0 itself; A is the 0/1 switch. All variables lie in [0,1], and the three true tips are distinct. Decimal approximations are display only:
```
(0.9209276206466745, 0.9437401126571674, 0.0010623254552211802,
 0.00012953184087310943, 0.9808423203118461,
 0.23074498642782304, 0.759806857232411, 0.36464108536951056,
 0.36766477985121515, 0.5827566108609179,
 0.6369666491695269, 0.0005188336274468686, 0.344111484230613)
```
K has degree eight: x^4-3 is Eisenstein over Q; Q(H) cannot contain sqrt(2) because it already contains sqrt(3) and would then equal the normal biquadratic Q(sqrt(2),sqrt(3)), whereas a nonreal conjugate iH of H is not in this real field. Reduce products by H^4=3, (sqrt(2))^2=2, use rational BigInt denominators, and invert by the quadratic tower. After treating exact zero as such, obtain signs by outward enclosing positive H,sqrt(2) to successively 96,192,384,768 binary places. There are no floating predicates in the conclusions. The 13 pivots are nonzero exactly. The 7,129 affine rows contain 111 exact equalities; all 324 mandatory rows and all 889 disjunctions pass. For a disjunction we require **all** rows in some branch to hold.

Named controls include: exact triangles protecting 1/16 of each source tip, a protected square-C triangle, the two noncrossing whole source copies of AB and AD and two noncrossing forward maximal arms on their mutual source side, noncrossing and conditional rival membership for further physically marked segments, opposing mask membership at the germ/switch sites, bilateral mask coverage and inverse exclusive-neighborhood tests on the eighth grid, ordinary/reﬂex 90/270 and 120/240 branches (bivalent or potential triple/legitimate rim terminal, four steps), and generic four-step corner/three-step switch continuations with only an eligible exclusive rim as a terminal. “Passing” is necessary geometry, not consistent material assignment to every site in those paths. The 10^(-6) positive margins on the named distinct non-tangent tips, designated germ sites, full-triple mask sites inside their hosts, switch ranges, and relevant remote sides are tested explicitly. Neither all Hall orders nor the existence of the continua/three actual connected open sets is in the discrete test.

## Entire one-site coverage and actual failure of two disks

For a source root p, to be uncovered it must have f_i(p) outside Q for every i. Enumerate 4^3 possible choices of one violated square facet per i, clip S by the three weak exterior halfplanes with exact intersection arithmetic, then compute signed doubled area. A missed point anywhere in S, even on the rim, has a relative neighborhood in S missed by all three closed masks. Its open cell of violated facets has positive area, since S is a full-dimensional convex polygon. No selected cell has positive area. The reverse test on Q enumerates 3^3 choices and likewise every cell has area zero. Thus every point of each closed host really is covered by some whole geometric mask; boundary-nullness of the pieces plays no role.

Now take the open disk E with center z=(1/5,8/25) and radius 1/100 in S. Both f1(E) and f2(E) lie strictly in Q, are disjoint, and cannot be occupied by either of their two rival slots. The exact witnesses are the following triples (intended slot i, rival j, violated unit-normal source facet), with a margin strictly greater than 1/100 at the indicated translated center:
```
(1,0,1), (1,2,1), (2,0,1), (2,1,0).
```
Facet 0 is the bottom source side; further facets have normals W1 and W2. Each square disk is therefore wholly contained in its sole possible actual material. Inverting its own isometry puts E in both source material interiors, impossible. Equivalently two disks of total area 2π/10000 have only one disk of area π/10000 available. No fractal boundary can resolve open interior overlap.

## A cheaper second-transport witness and checks on entire curves

For any two hosts P,T, any z on their relevant physical seam, and any label j, if f_j(z) is strictly inside T and outside both competitor closed masks there, then an open neighborhood of z is in material j. Consequently z cannot be a frontier point or belong to another regular-closed material. The same argument works with g_j. This condition applies **also to named true-rim segments after carrying them once**, not only to the exterior boundary of P or T.

In this exact control z0=g0((1/4,0)) lies on the prescribed inverse whole AB of material 0. Yet q=f2(z0) is strictly inside Q and the rival preimages g0(q),g1(q) strictly outside S, all three separations **greater than 1/10**. This is a geometry-only contradiction even without area arithmetic. The check of that strict margin is independent of the choice of a worst point. In fact untransported rims do not detect this particular defect: for every point of every true S or Q edge and each label j there is no foreign strictly forced open preimage. To verify the continuum, parameterize each segment linearly on [0,1]. For every pair of rival facets intersect the open affine inequalities that the opposite image is in its host interior and both rival images are strictly outside by the stated facets. Endpoints all strict would give an open subinterval as well. Use exact field cross-products and endpoints; genuine equalities are retained. The 3 source and 4 square outer edges, followed by 6 forward source-rim arms and 6 inverse square-rim arms, give 723 facet policies after summing directions, material labels, and (3^2 or 4^2) rival choices. Numbers of open violating policies are 0,0,2,1 in the order true S rim, true Q rim, mapped arms in S, mapped arms in Q. Thus not all once-carried frontiers pass; that failure, rather than merely extra sample density, is part of the result.

Check the companion addition `check_continuous_twice_carried_frontiers_tangent_control.tail.js` at 898c3e3eaad9cd682feceb8d93380fb2a8a5cbd6. From the directory holding both files run

```sh
node check_exact_ordinary_tangent_rim_control_and_two_to_one.mjs
cat check_exact_ordinary_tangent_rim_control_and_two_to_one.mjs check_continuous_twice_carried_frontiers_tangent_control.tail.js | node
```

The key output is
```
rows,zeros,base,groups 7129 111 324 889 violations [] 0 [] []
full one-site cover 0 facet systems 64 uncovered open cells 0 []
full one-site cover 1 facet systems 27 uncovered open cells 0 []
moving positive Hall deficit at source (1/5,8/25), radius 1/100; inverse blockers [[1,0,1],[1,2,1],[2,0,1],[2,1,0]]
continuous frontier-purity policies 723 bad cells true-S/true-Q/mapped-in-S/mapped-in-Q [ 0, 0, 2, 1 ]
inverse AB quarter-point, different slot 2, protected open disk radius 1/10
```

## Direct use without a segment-sampling grid

For a fixed choice of a twice-carried genuine straight arm and active competitor facets, parametrize along the **entire true host side's fixed direction**, not by a segment vector of unknown length. Use t between 0 and the actual switch fraction u. Every required strict slack on the swept point is a_l + b_l t with a_l affine in the free translations/rim fractions at fixed orientations, b_l a function of the orientations only. Include t and u-t among the slacks. The absence of any offending parameter in the open segment is exactly the one-dimensional alternative:
* some b_l=0 and a_l<=0; or
* some b_i>0>b_j and b_i a_j-b_j a_i<=0.
Indeed the positive slopes impose lower bounds -a_i/b_i, the negative slopes impose upper bounds -a_j/b_j. A nonempty strict interval is equivalent to every zero-slope test being positive and every lower bound being strictly below every upper bound. Both kinds of bounds exist owing to t and u-t. An isolated zero-length physical segment is only its endpoint and must be checked separately. For a positive segment an offending endpoint with all strict slacks also violates on a small interior subinterval. All determinant tests remain affine in the displacement/switch unknowns at fixed orientation; no new marker for t is needed. Intersect this finite disjunction for each choice of which rival facet fails. It works for any convex polygon hosts and arbitrary orthogonal signs; it is a necessary constraint on the named actual frontier and does not infer a dissection.

**Remaining question.** Can all ordinary-tangent two-domino poses be eliminated by these moving twice-carried whole-arm constraints and/or general positive exclusive-region transport? Neither this witness nor the separate four all-angle determinant/chart keys settle that. The all-interior-tip two-domino regime and the other square ownership regimes also remain separate.