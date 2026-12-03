# Curved Dudeney — α round 03: actual star itineraries, long-word singularities and affine flag orbits

2026-12-04 JST. Independent ordinary mathematical proof manuscript.
Pinned handoff: [round-03-synthesis.md](https://github.com/tara-sooo/math/blob/62e73dc1df4ed5d0bd96be097721c88e4c501ec2/research/dudeney-curved/round-03-synthesis.md), blob 34d55243f9450776f48a3be638035e0906816205.

## 0. Main new results

A9 (actual star-itinerary theorem). If either placement has only two nondegenerate unordered seam pairs, their common label c must also be the center of the recurrent pair graph in the other placement. The other placement's edge between the two leaves can occur at most once in the unmarked alternating tail. Thus in all these cases the actual tail is generated on C_c by a one-sign positive word in just the two relative motions h_c^{-1}h_j (or both inverses), with both letters infinitely often. In particular different centers in two path adjacency graphs are excluded, even in the unrestricted Jordan model. This excludes labelled cases, not additional entire unlabelled topology pairs.

A10 (unbounded repetitions require a singular rotation). Any fixed finite closed-label block of actual alternating links appearing with arbitrarily many consecutive repetitions on a simple unmarked tail must evaluate to an irrational rotation. Its center is on the corresponding intrinsic boundary, and a finite prefix of the block sends the center to an original junction occurrence. Thus if the word's finite list of prefix images of the center misses all junctions, there is a finite repetition bound. This is stronger than just excluding eventual periodicity and does not assume a uniform local germ radius.

A11 (actual affine supporting-line orbit invariant). For the actual countable motion group G, rather than its closure or rational translation span, every oriented supporting-line orbit has zero signed exterior edge count for EACH of T and S separately. This holds for finite or infinite linear group, even with positive-area boundaries. In particular some triangle side line admits an actual group element preserving the line and reversing its normal. In the preserving case the group contains a half-turn centered ON that line. If no linear part maps distinct unoriented triangle side directions to one another, every triangle side line must have such a reversing element. This sharpens J6/J7.

A12 (actual affine endpoint-flag invariant). In the real vector space of actual orbits of (unoriented line, point on it), twisted by determinant, the oriented vertex flags of T and S agree. If all motions preserve and the three triangle side directions are in distinct linear-group unoriented orbits, at least one triangle side must have either its exact edge vector in the ACTUAL translation subgroup V or its midpoint among actual half-turn centers. This is a new exact motion-class obstruction valid for nondiscrete groups, without a closed material-chain or area-field assumption. Section 5 gives an exact dense-translation order-eight example satisfying all triangle line reversals and J6, but excluded for every square pose by A12.

A9/A10 use J3's necessary infinite ray, hence their application as impossibility results uses the previously audited external polygon theorem. The conditional dynamical statements themselves are elementary. A11/A12 and their motion-class exclusions are unconditional given an actual common dissection, independent of polygonal impossibility and analytic regularity.

## 1. Setup and precise inherited facts

T is equilateral side 2, S square side a=3^(1/4). Three closed Jordan disks P_i give exact covers with pairwise disjoint interiors in both placements, with isometries h_i(x)=A_i x+b_i, h_1=id, A_i orthogonal. Let C_i=boundary P_i, G=<h_2,h_3>, H=L(G), V={v : translation t_v belongs to G}. We use I1-I3 (forced area, unique triangle corner per piece with local 60-degree wedge, finite topology), J1/J2 (finite selected straight skeleton F_i with exact internal matches; selective polygonalization) and J3 (necessary simple infinite unmarked alternating nonlinear ray, all labels recurrent, no eventually periodic itinerary).

The round-02 α manuscript was re-read from own branch and has the expected blob a01fff69fab524591e349119ab023c83302bbf86, [pinned copy](https://github.com/tara-sooo/math/blob/fa3ce3d20ca814aeb50e56e6ca07367517962866/research/dudeney-curved/alpha/round-02.md). Delta's [round-02 §4](https://github.com/tara-sooo/math/blob/826d725c9e5b1d64e24b05dea3277ae06f560553/research/dudeney-curved/delta/round-02.md), δ9, re-read at its pin. Its eventual-period proof uses compactness, classification of a single plane isometry and that C_i cannot contain an entire Euclidean circle: a Jordan circle containing another Jordan circle equals it, incompatible with the source corner wedge. We use this argument and extend it to arbitrarily long finite repetitions below. No assumptions of finite arclength, tangent, measure-zero boundary, or uniform local transport radius.

An occurrence is (i,x) with x in C_i; labels distinguish different pieces even at equal coordinates. A source link has coordinate map x->x, a target link i->j has coordinate map h_j^{-1}h_i. Ordinary means not a junction or polygon corner in the relevant placement. At an ordinary internal point the link is a unique other-piece match of an entire local two-sided arc. Initial mark set M consists of all genuine graph vertices and polygon corners in both placements pulled back to all incident piece circles, <=26 occurrences. The J3 tail avoids M, uses distinct occurrences, alternates the two link colors and is fully nonlinear. Each label and at least two distinct unordered pair types in each placement occur infinitely often. In this report a seam pair means a pair sharing a nondegenerate open internal edge, not merely a triple-point contact.

## 2. A9 — star adjacency forces a two-letter, one-sign tail

### 2.1 Combinatorial theorem

Let E_0,E_1 denote the ordinary seam-pair graphs on the three labels for source and target. From I3/A2 their possibilities are:

| placement topology | E_m |
|---|---|
| Y | K3 |
| V | path with center the piece between the two cut arcs at the outer triple junction |
| II | path with center the piece between the two separate crosscuts |
| L2 | K3 (non-lens pair has two stems) |
| L1 | K3 (non-lens pair has one stem plus a point contact) |
| L0 | path with center the lens piece (non-lens pair has only point contacts) |

The source admits Y,V,II only. There are no loops in a seam-pair graph because a shared open edge always has two distinct owners.

Suppose E_0 is a path with center c and leaves d,e. Write a tail with steps source then target in pairs, and let u_n be its label at the beginning of block n (the source step). Let z_n=1 if u_n=c, 0 otherwise.

If z_n=0, the source step must end at c, and the target step must then leave c for a leaf, so z_{n+1}=0. If z_n=1, the source step ends at a leaf. The target step either returns to c, giving z_{n+1}=1, or uses the leaf-leaf pair, giving z_{n+1}=0. Thus z_n is nonincreasing, and a target leaf-leaf step causes a strict decrease. It can occur at most once. After possibly that one step, every link in either placement connects c to a leaf. The same proof with colors interchanged works if E_1 is a path.

Now use J3's infinite recurrence of all three labels and both colors incident at every ordinary tail occurrence. Both pairs {c,d},{c,e} must occur infinitely often IN EACH PLACEMENT. Thus the recurrent pair graph of the other placement is exactly the same path. In particular, if both placement seam-pair graphs are paths with different centers, no such tail exists. There is no inference that E_0=E_1 when the other graph is K3; its third pair may exist geometrically without recurring in the tail.

**Dudeney consequence (conditional on J2/J3's external polygon theorem).** In each of the five not-yet-fully-excluded unlabelled pairs V-V, V-II, II-V, V-L0, II-L0 the path centers must be the SAME actual piece. The II-II pair remains excluded by A8. In V-L0 and II-L0 the target lens must therefore be the source piece adjacent by a nondegenerate seam to both others. If the lens is a source leaf, the case is excluded. More generally:
- For any V/II source, regardless of target topology (including L1/L2), the source center is the center of both recurrent pair graphs.
- For any V/II/L0 target, regardless of source topology (including Y), the target center is the center of both recurrent pair graphs.
- Only when both full seam-pair graphs are K3 is this argument silent about the recurrence graph, except J3's connectedness condition.

These are genuine labelled-case exclusions within the residual 17 unlabelled topology pairs, not a reduction of 17 to a smaller unlabelled count. No use of pair AREA as a substitute for arc existence.

### 2.2 Exact central return dynamics

On the eventual star tail, truncate to a central occurrence. The labels are

    c, j_0, c, j_1, c, j_2, c, ...    with j_n in {d,e}.

Both letters occur infinitely often. Because the link colors alternate and the central label occurs at even steps, every central departure has the SAME color. Define g_j=h_c^{-1}h_j. If central departure uses source, the two successive links have coordinate map g_j; if departure uses target, they have coordinate map g_j^{-1}. Thus for some fixed sign s in {+1,-1},

    x_{n+1}=g_{j_n}^s(x_n),       x_n in C_c,                      (A9.1)

with all x_n distinct. Every map is applied only on its actual domain: for source-first departure, x must belong to the source seam C_c intersect C_j and to the pullback of the target seam on C_j; its image g_j x is on C_c. For target-first departure, use the inverse of the same partial map. Ordinary interiors of the required shared arcs are used. One may equivalently obtain these partial intervals by intersecting the corresponding two seam sets on the leaf circle; finite topology gives a finite union of intervals before restricting to nonlinear points. These are topological intervals, not assumed length-preserving interval exchange coordinates. On the ordinary domains the direction sign of a central return is det(A_c)det(A_j) by the two germ-link signs of A5/J1, for either choice of s. No assumption that the maps commute.

Equation (A9.1) is stronger than an unrestricted word in G: only two fixed letters, both used infinitely often, and no switching between a letter and its inverse along the tail. In particular a finite closed nonlinear one-sided germ path still has identity holonomy by J1, but there is no such closed path on this simple tail. We do not infer a new global group relation from an arbitrary formal loop.

### 2.3 Monotone-coordinate consequence; rank-one application

Suppose there is a common oriented direction u (unit vector) fixed by every A_i. Write p_i=u·b_i. Then the central return displaces the u-coordinate by s(p_j-p_c). If the p_i are distinct, the two increments must have opposite signs: otherwise they have a common strict sign, and infinitely many steps contradict boundedness of C_c. The same contradiction holds if just one increment is zero and the other is nonzero, because both letters recur infinitely. Hence the center label has strictly intermediate p_i whenever the three projected shifts are distinct.

More precisely let N_d(n) count the letter d among the first n central returns, N_e=n-N_d. Boundedness gives

    |N_d(n)(p_d-p_c)+N_e(n)(p_e-p_c)| <= diam(P_c).

When p_d<p_c<p_e (rename leaves if necessary), this yields

    |N_d(n)-n (p_e-p_c)/(p_e-p_d)| <= diam(P_c)/(p_e-p_d).      (A9.2)

In particular the limit frequency is (p_e-p_c)/(p_e-p_d), with bounded discrepancy uniformly in n. This is a necessary frequency law; it does NOT show the exact binary sequence is Sturmian, periodic, or realized.

Apply J5's rank-one normal form id, A(x,y)=(x+p,y+q), B(x,y)=(x+u,-y), q>0, u!=0, p/u irrational. The common horizontal direction is fixed and shifts are 0,p,u, pairwise distinct. In every path-involved residual topology pair the central label must be the median of {0,p,u}; any other center is excluded, including mismatched candidate target lens labels. The resulting frequency is irrational: rationality of the ratio of the two differences would give a nonzero rational linear relation between p and u, whichever of the three shifts is central. This does not exclude the entire rank-one motion class and is independent of β's folded-profile/Hall constraints. In particular it uses the actual nonlinear ray, not only fractional feasibility. If there is no path in either full seam graph, this median conclusion need not follow.

## 3. A10 — unbounded repeated blocks force an actual singular center

This section is not restricted to star tails. Consider any fixed block of an even positive number L of alternating ordinary links, with fixed labels and colors, beginning and ending at the same label i and returning to the same phase. Let f_1,...,f_L be their coordinate isometries, including identity maps for source links, and W=f_L...f_1. Prefix maps P_0=id and P_j=f_j...f_1 for 1<=j<=L. The formal word may have no actual domain.

Suppose arbitrarily many consecutive copies of this block occur on a simple ordinary infinite ray. For each positive integer k choose a start x_k on C_i admitting at least k consecutive copies (not necessarily the same starting point for different k). By compactness pass to a subsequence with k tending to infinity and x_k tending to x*. For every nonnegative integer r, for all sufficiently large k the point W^r x_k belongs to C_i. Thus W^r x* belongs to C_i by continuity and closedness. Similarly every prefix P_j W^r x* belongs to the respective labelled circle, and each consecutive pair of limiting prefix occurrences has actual boundary contact in the relevant placement, since the physical equalities are closed conditions. This does not assert that the limiting links are ordinary; they may end at junctions.

The classification of plane isometries now gives:
1. If W has finite order m (including identity), m consecutive blocks repeat the same occurrence, contradicting simplicity of the original ray.
2. A nonzero translation or a glide with nonzero square translation has unbounded forward orbit for every x*, impossible in C_i. These are the remaining nonrotations: reversing linear parts are reflections, whose affine maps have square translation.
3. Hence W is a rotation of infinite order, i.e. irrational angle modulo 2pi. If x* is not its center o, the closure of its orbit is a full Euclidean circle contained in C_i. This would make C_i that entire circle, impossible by the source triangle corner wedge (I2). Therefore x*=o and o belongs to C_i.

We claim some prefix occurrence P_j o must be an original geometric junction in a placement of one of the links, not just an arbitrary point of the orbit closure. Suppose instead each of the limiting links were at an ordinary point in its placement. Since its two labels meet there, the point is on an ordinary internal edge, and the two intrinsic circles coincide along an entire local two-sided arc via f_j. Composing these finitely many local identifications shows W maps a two-sided germ of C_i at o to itself, as a germ (one can shrink successively for the finite composition). The cyclic sign of each link is -1 in source and -det(A_r)det(A_t) in target by A5/J1. The product for the even block equals det(linear part W)=+1. So W preserves the order on the two-sided germ and takes each one-sided germ at o to itself. For a sufficiently small radius, the first visit of a one-sided arc to the radius circle is preserved: choose initial arcs on which W and its inverse give the germ correspondence, take the radius small enough to attain that first visit in both, then radius and order preservation imply the first visit is fixed by W. This is a point distinct from o, impossible for a nonidentity rotation. The claim follows. A shared point cannot be an ordinary outer polygon corner with one owner, so if the ordinary-link argument fails at a polygon vertex it is still a genuine junction.

This proves A10. In particular, for a specified block:
- finite-order W gives the explicit bound fewer than ord(W) consecutive copies;
- if W is nonzero translation or glide, powers' displacement yields an explicit diameter bound (for a glide apply its square on even copies);
- for irrational rotation W, the only way to have no finite uniform bound on repetition count is that its center belongs to C_i and the finite list of prefix images of that center hits an actual marked junction on an incident link. The necessary junction may be in either placement. This last condition is not sufficient; the limit path need not be admissible through that junction.

For A9's one-letter blocks the conclusion applies with L=2 and W=g_j^s. In particular if both central relative maps have infinite-order rotations whose fixed centers are disjoint from the appropriate marked prefix sets, then every maximal run of either letter is bounded (bound depends on the particular dissection; no uniform numerical bound is asserted). If both are translations/glides, the bounds follow directly from their displacements; for finite-order rotations from their orders. No conclusion of eventual periodicity from bounded runs.

Every occurrence at a limit prefix of a cyclic alternating block has an incident source link, using the previous/next copy if necessary. Therefore each intrinsic point P_j o belongs to a source intersection of two distinct pieces. By I2 none of these points can be a source triangle vertex. The necessary singular limit is a cut junction, not a triangle corner. This uses genuine actual contacts and not membership in full G-orbits.

Difference from δ9/J3: excluding a periodic infinite itinerary alone does not give a bound on the length of finite repetitions. A10 identifies the exact remaining singular alternative for arbitrarily long repetitions, and for nonsingular words supplies a finite bound by compactness. It neither classifies all aperiodic sequences nor presumes the radius for local germ transport is uniform along the infinite ray.

## 4. A11 — signed actual supporting-line orbits, no averaging

### 4.1 Audit and construction

J1's selected F_i consist of finitely many maximal straight segments, containing all exterior sides in either placement and closed under actual positive-length matches. We use only these finite segments. Their geometric segment endpoints and geometric graph vertices give finite subdivisions in each placement. Away from these vertices every selected internal interval occurs in both incident piece boundaries with opposite outward unit normals. If a piece is reflected, its outward normal still transforms by A_i, WITHOUT determinant: the interior side is carried by the isometry. Positive oriented tangents instead transform with det(A_i) A_i, as in A6b. This verifies the sign in J6/J7; confusing these two transformation rules would invalidate the argument. The selected length is finite, even if the entire boundary has positive planar area or infinite length.

Let an oriented supporting line be the pair L=(n,c) with |n|=1 and real c, the set {x:n·x=c}, with normal n. Write -L=(-n,-c). The isometry g(x)=Ax+b acts by

    g L=(A n, c+(A n)·b).

It commutes with L->-L. Let O(L) be its orbit under the ACTUAL group G. This is a set orbit, not a quotient topology or closure; no use of W=span_Q V and no averaging. Use the free real vector space with one basis vector [O] for each such orbit (only finite sums used). For a selected maximal segment of length l on an intrinsic piece boundary with outward normal n and line L assign

    l( [O(L)] - [O(-L)] ).                                    (A11.1)

This expression is additive under straight subdivision, and is invariant under any g in G since the outward normal transports equivariantly. On a common internal straight subinterval the two outward normals are opposite and the line is the same, so terms cancel exactly. All outer intervals occur and can be recombined into whole polygon sides. Thus equality of the finite selected sums in the two placements yields

    2 sum_{r=1}^3 ([O(L_r)]-[O(-L_r)])
       = a sum_{s=1}^4 ([O(K_s)]-[O(-K_s)]),                    (A11.2)

where L_r are triangle outward supporting lines and K_s square outward supporting lines. No terms from the unselected curved portions are integrated, and no full boundary current is asserted.

In any fixed orbit coordinate the left side is 2 times an integer, right side a times an integer. Since a/2 is irrational, both integers are zero. Therefore for EACH polygon separately and EVERY orbit O,

    number of outward side lines in O
       = number of their negatives in O.                       (A11.3)

This proves A11. In fact it holds in any common dissection of two uniform-edge-length polygonal Jordan targets of irrational edge-length ratio to which J1/A6 applies, with arbitrary finite piece count (the skeleton construction itself does not require three pieces; F_i need not all be nonempty for cancellation).

### 4.2 Consequences for actual motion elements

Negation induces an involution on the orbit set. If O differs from -O, equation (A11.3) forces equal counts of outward sides in O and -O. For the triangle there are three sides, hence an odd total: at least one outward side line L has O(L)=O(-L). By the definition of the ACTUAL orbit there is g in G with gL=-L, equivalently

    A n=-n,        n·b=2c.                                   (A11.4)

Indeed c+(A n)·b=-c gives n·b=2c. Thus g sends the supporting LINE to itself and reverses its normal. This is more than the J6 direction condition.
- If g preserves orientation then A=-I, and g is a half-turn centered at b/2 ON the actual supporting line (not just parallel direction).
- If g reverses orientation, A is reflection-linear with +1 axis tangent to the side line. The affine g is reflection or glide reflection with its mirror/glide axis exactly that supporting line: in coordinates tangential/normal to L it is (s,t)->(s+u,2c-t) with n-coordinate t. No restriction on u. In a mixed case without -I in H, at least one of these actual side-axis glides/reflections is necessary.

For any non-self-negative orbit, (A11.3) pairs its outward side occurrences with outward side occurrences in the negative orbit. In particular every triangle side is either self-reversible by an actual group element or has a partner side line mapped to its opposite orientation by a group element. If no A in H maps the unoriented direction of one triangle side to the direction of another, every triangle side must be individually self-reversible, since each such direction orbit contains exactly one triangle side. These are necessary conditions on the affine group, independent of ray existence.

If all motions preserve and H contains -I, fix one actual half-turn k(x)=-x+2c_0. Every element of G with linear part -I is t_v k for a unique v in V (compose with k^{-1}); conversely every such product is in G. Its center is c_0+v/2. Thus the actual line condition for a side (n,c) is

    2(c-n·c_0) in {n·v : v in V}.                           (A11.5)

When the three triangle side directions are in distinct H-orbits, all three such conditions hold, not just one. Density of V in R² does not imply this membership. In the preserving case this includes H with -I but without rotation through pi/3: if a rotation maps distinct unoriented triangle side directions then its angle is pi/3 or 2pi/3 modulo pi; in presence of -I this implies rotation through pi/3 in H. Without -I impossibility already follows from J6/A11.

### 4.3 Relation to J6/J7, and a concrete strictness check

Forgetting affine offsets in (A11.2) gives J6. Passing instead to oriented line cosets (n,c+n·W) with W=span_Q V gives the quotient version of J7. W is H-invariant; changing an affine representative by a pure translation in V changes c by an element of n·W, so action well-defined. For finite H, averaging over that finite action identifies the same ordinary coinvariant equalities: the projection onto invariants is the average, whose kernel is the span of differences v-hv (v-average(v) is a sum of those differences). This cross-check explains why J7's finite average works, and why no averaging is necessary for (A11.2). Actual orbit equality is generally finer than equality of support cosets. For infinite H no uniform finite or Haar averaging on a countable orbit is being made.

Exact example of lost arithmetic: T with horizontal base y=0. Let H be rotations of order 8 generated by ζ=exp(i pi/4), G generated by rotation about c_0=(0,1/3) with multiplier ζ and translation by (1,0). As proved in §5.3 with any translation length b, V=Z[ζ] here (complex coordinates). It is dense in the plane but its vertical coordinates lie in Z+(1/sqrt(2))Z, so -2/3 is NOT a vertical coordinate of an element of V. There is no actual half-turn centered on the base. The rational span W DOES contain (0,-2/3), so the corresponding base line reversal in the W-quotient is available. The linear group contains -I and lacks pi/3, so all three triangle sides would have to be self-reversible. This G is excluded by (A11.5), regardless of square pose. This example demonstrates strictness of the particular actual-line membership over its rational-span relaxation; it is NOT claimed to meet every other previous condition or any Hall feasibility condition.

## 5. A12 — signed actual point-on-line flags and an unmatched side obstruction

### 5.1 Exact invariant

Define a flag f=(ell,x) with ell an UNORIENTED affine straight line and x in ell. Write g f=(g ell,gx) and epsilon(g)=det(linear part g). Form the quotient of the free real vector space on all such flags by the relations

    [g f] = epsilon(g)[f]   for g in G.                         (5.1)

This is the determinant-twisted coinvariant space. It is algebraic, no continuity or topology used. On each actual orbit it has dimension one unless some stabilizer reverses orientation, in which case it is zero: choose a representative f; if stabilizer signs all +1 the sign of a transporter to any orbit member is well-defined, giving a nonzero functional and reducing every generator to ±[f]. If a stabilizer sign is -1, relation (5.1) gives 2[f]=0, hence zero over R. Distinct orbits do not mix. In particular if every g preserves orientation the space is just freely generated by actual flag orbits.

Orient each selected straight segment by the positive intrinsic Jordan boundary direction. If endpoints are x then y and supporting line ell, assign

    [ell,y] - [ell,x].                                         (5.2)

Subdividing a segment telescopes exactly. At a shared open segment the two positive physical boundary directions are opposite, so the contributions cancel after a common finite subdivision. Under h_i, the positively oriented transported piece-boundary order is corrected by epsilon(h_i); thus the new endpoint difference is epsilon(h_i)([h_i ell,h_i y]-[h_i ell,h_i x]). Relation (5.1) makes this precisely the original expression (5.2). Therefore J1's finite selected skeleton implies

    sum_{oriented T sides x->y} ([ell,y]-[ell,x])
      = sum_{oriented S sides x->y} ([ell,y]-[ell,x])            (A12.1)

in the twisted actual flag space. No need for a finite closed chain of all selected edges in any individual piece, and no unproved cancellation of residual curved endpoint defects: only sums over selected internal edges across pieces are used. All exterior sides are selected. This is a new finite endpoint constraint using the full affine line rather than just its direction. Forgetting the affine offset and replacing x by x+W gives the endpoint quotient in J7 (and finite determinant-twisted H averaging realizes the coinvariant by the same averaging argument applied to the twisted action). Thus the determinant sign and subdivision count in J7 agree. It works for infinite H as well, but not as an average over H.

For mixed signs a flag with an orientation-reversing stabilizer vanishes; do NOT apply the preserving-case endpoint orbit conclusion to it. More generally an unmatched side requires the signed equality of its two endpoint flags: either both vanish due to reversing stabilizers, or an orientation-preserving transporter maps one to the other. A reversing transporter alone gives opposite nonzero flags, not equality. This covers reflections and glides with their true signs.

### 5.2 Unmatched triangle side forces exact translation or midpoint

Assume all motions preserve and that the three triangle unoriented side directions lie in pairwise distinct H-orbits. The square has only two unoriented direction classes before passing to H-orbits. Hence there is some triangle side E=[v,w] whose unoriented direction orbit contains no square side. It also contains no other triangle side. Project (A12.1) onto the direct summand of flags whose line directions lie in this H-orbit. This summand is well-defined because every relation stays within its direction orbit. The right side vanishes, and the sole triangle contribution, with an immaterial overall orientation sign, is [ell,w]-[ell,v]. In the preserving actual orbit space this is zero iff the two flags are in the same actual G-orbit. Thus some g in G sends ell to ell and v to w. An orientation-preserving plane isometry preserving the unoriented direction of ell has linear part I or -I (the only rotations mapping a line direction to itself). Consequently either
- g is translation by w-v, i.e. w-v belongs to V; or
- g is half-turn about m=(v+w)/2, i.e. m belongs to c_0+V/2 if -I is in H and c_0 is any actual half-turn center.

In symbols, for at least one triangle side,

    w-v in V  OR  2(m-c_0) in V.                              (A12.2)

When no -I exists, the first alternative alone would be necessary, though the group is already excluded by A11/J6. The vector sign is irrelevant since V is an additive subgroup. The disjunction is exact and independent of unknown square position and orientation, even for dense V and finite noncrystallographic H. At least one side must pass it; if a specific side direction orbit is unmatched, that side must pass it. This does not assert all side midpoints/edge vectors are in a single group orbit. Also a half-turn centered somewhere on the line from A11 is not necessarily centered at the midpoint: the endpoint invariant supplies the stronger requirement.

### 5.3 Exact dense-plane counterexample to sufficiency of direction and triangle support conditions

Take T vertices (0,0),(2,0),(1,sqrt(3)). Identify plane with C, let ζ=exp(i pi/4), c_0=sqrt(3)-1 (real), b=6-2sqrt(3)>0. Consider the normalized three motions

    h_1(z)=z,
    h_2(z)=c_0+ζ(z-c_0),
    h_3(z)=z+b.

They are all preserving. This is a candidate motion triple, NOT an actual dissection or a fractional feasibility construction.

The group G has linear image the order-eight rotations and pure translation subgroup exactly V=b Z[ζ]. Proof: conjugating h_3 by h_2^k gives translation by bζ^k, generating this additive subgroup. Every word can be reordered as a translation in that subgroup followed by h_2^k, since conjugation rotates its vector and h_2^8=id; if the linear part is identity the remaining h_2 power is identity. Since i=ζ² and sqrt(2)=ζ+ζ^{-1}, the ring contains both 1,sqrt(2) and i,i sqrt(2). The additive subgroup Z+sqrt(2)Z is dense in R (arbitrarily small nonzero elements by pigeonhole on fractional parts, integer multiples approximate any real), hence V is dense in R². All its normalized vectors have both real and imaginary coordinates in Q(sqrt(2)). The half-turn center set is exactly c_0+V/2 because h_2^4 is the half-turn about c_0.

J6's half-turn direction condition holds. H does not identify the three triangle unoriented side directions (multiples of pi/4 are never congruent to pi/3 modulo pi). In fact all three actual triangle-side line reversals required by A11 hold:
- c_0 lies on base y=0;
- c_0+b/2=2 lies on the right side at (2,0);
- c_0+i b/2=(sqrt(3)-1,3-sqrt(3)) lies on the left side y=sqrt(3)x.
These are all actual half-turn centers since b and ib are in V. Thus even the stronger triangle-only support conditions pass.

But no triangle edge vector belongs to V: its horizontal component is ±1 or ±2, whereas 1/b=(3+sqrt(3))/12 and 2/b=(3+sqrt(3))/6 do not belong to Q(sqrt(2)). Similarly no triangle side midpoint belongs to c_0+V/2. For the base midpoint (1,0), the normalized real component of 2(m-c_0)/b is (3-sqrt(3))/6, not in Q(sqrt(2)); for either sloping midpoint the imaginary component of 2(m-c_0)/b is sqrt(3)/b=(1+sqrt(3))/4, also not in Q(sqrt(2)). The fact sqrt(3) not in Q(sqrt(2)) follows by squaring r+s sqrt(2) with rational r,s: the cross coefficient gives rs=0, and neither 3 nor 3/2 is the square of a rational number (prime exponents). Hence all three sides fail both alternatives in (A12.2).

By A12 no exact Jordan common dissection using these motions can map T to ANY square pose of the specified area, even allowing wild or positive-area boundaries. This exclusion is independent of the external polygonal theorem and of the nonlinear-ray hypothesis. It demonstrates that the new endpoint criterion has content beyond the direction-only and triangle supporting-line conditions. We do not assert that the triple passes the square supporting-line conditions, corner containment, Hall inequalities, or all prior analytic constraints. No numerical search is involved.

## 6. Residual chain closure: precise remaining gap

The endpoint relation (A12.1) is a global finite cancellation identity. It does NOT imply that each material piece's selected straight chain is closed. At a relative frontier point of F_i the sum of its selected oriented endpoint differences can be nonzero. Adding a chord for each complementary residual arc closes each material chain formally in that piece, but different residual arcs in the two placements may match only in proper subarcs. In general the chord of a concatenation is not the sum of the subarc chords as a polygonal 1-chain: for three noncollinear points x,z,y the direct segment x->y and the two segments x->z->y differ by a nonzero triangular cycle. Nor do they have the same signed area contribution; the difference is the oriented area of triangle xzy. This is an exact obstruction to that proposed identity, not a T/S counterexample. The arbitrary Jordan problem would need additional finite synchronization or an area cancellation theorem for these triangle corrections. Neither J1 nor A11/A12 provides it, and F10's closed material area chain argument is not imported. Likewise a dense actual orbit cannot be replaced by its closure in A11/A12. This is why we use the finite formal line/flag constraints, which are exact without residual closure.

## 7. Dependencies, validation and next audit

- Handoff J1-J7 in [round-03-synthesis](https://github.com/tara-sooo/math/blob/62e73dc1df4ed5d0bd96be097721c88e4c501ec2/research/dudeney-curved/round-03-synthesis.md), I1-I3 from previous handoff at 71c8871b63d0d4be0e28702c150613c46951bc5c. A9/A10 use actual J3 tail and δ9 (§4 of pinned delta round 2, re-read); no duplication of δ's analytic circular classification. A11/A12 use only finite straight selection J1 (α A6 proof from R2), not J3.
- External reflection-inclusive polygon theorem at v1.0.0, ProblemStatement.lean/DissectionTheorem.lean, prior scope audit recorded in round-02-synthesis §1 and reused by round-03-synthesis. Only A9/A10 applications from existence of a required ray depend on it via J2/J3. No new independent Lean build or dependency audit. A11/A12 are unconditional necessary constraints for the stated arbitrary Jordan model.
- Audit of J6/J7: outward normal vs determinant-corrected oriented endpoint signs, subdivision/cancellation, W quotient well-definedness and finite averaging versus actual orbit coinvariant all checked in §§4-5. J7's endpoint term only requires selected segments, not closed piece chain. No area-field descent.
- No new literature search or novelty claim. No numerical/algorithmic computation, no Lean proof, no external theorem execution. All examples and exclusions here use explicit algebra and ordinary proofs. Independently derived, pending integrator review. Four-piece upper witness from I8 unchanged. Entire T/S 3-piece impossibility remains unresolved; no new fully excluded unlabelled topology pair beyond II-II, but new labelled exclusions in five pairs and a stronger orbit structure for all path-involved pairs, plus new affine group exclusions.
- Suggested integrator audit: A9 monotonic even-index label argument and sign of fixed-letter maps; A10 compact-limit prefix contact and local order at center (distinguish genuine junction from mark of other placement); A11 exact line orbit sign/irrational coefficient separation; A12 determinant-twisted stabilizer zero cases and arithmetic of §5.3. Beta can add median/frequency and actual line/flag membership constraints to rank-one residual, gamma can exploit (A11.5)/(A12.2) in exact translation modules (NOT just span_Q V), delta can apply A9/A10 to actual circular-support paths with fixed word center avoiding junctions. For alpha next round try combine actual affine line/endpoint flags with explicit finite linear-group modules or constrain same-center two-letter dynamics using the actual partial interval domains; no claim that either route necessarily closes.
