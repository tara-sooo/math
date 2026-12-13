# Curved versus polygonal dissection minima — Round 12

2026-12-13 JST. An unrestricted ratio 7/5, rigidity of a sole spare motion across a bent corridor, a quadratic convex upper bound, and convex-cell core control without a global kernel.

## 0. Results and scope

The model is unchanged: positive equal-area simple polygon parents, nondegenerate closed Jordan disk pieces, exact closed covers and pairwise disjoint ambient interiors in both placements, and arbitrary individual Euclidean isometries (including reflections and glides). No rectifiability, smoothness, null boundary area, or finite residual assumption on the Jordan witness. All minima below are unrestricted unless expressly stated.

**SHARED-OWNER-7 (main new lower bound).** There are simple polygon parents with

    d_J = 5,    d_poly = 7.

Consequently G(5)>=7 and sup d_poly/d_J>=7/5>4/3. This is a strict improvement of the unrestricted ratio from R08. The construction uses two elementary R7 rotation-gap modules, NOT the IET/tensor example. Four moving owners are local to the two modules; one stationary Jordan owner is shared through a thin L-shaped corridor. Five distinct prescribed actual maps are forced even at budget six, using exposed square tags. A local folding obstruction forces any sole spare polygonal piece to meet both module cores. In a protected common corridor the spare and its image must then agree locally. BENT-CORRIDOR-RIGIDITY excludes every nonidentity such spare, including all rotations, reflections, glides and translations, for all sufficiently small positive corridor/tag-stem widths. Two local four-polygon repairs with the stationary polygons joined give the matching upper seven. The parameters are specified by finite generic inequalities and a sufficiently-small-width existence proof; no particular numerical width or full coordinate tuple is asserted.

**CONVEX-QUADRATIC.** Every k-piece Jordan witness between arbitrary convex parents, k>=2, admits an unrestricted polygonal replacement of count at most

    4k + 3600000 k M + 200000 M^2,   M=12k-4.

Thus G_conv(k)=O(k^2), improving R11's O(k^2 log k) upper bound. These are upper-order statements, not a Theta estimate. This conservative constant is larger at small k than the earlier bounds; take their minimum. We also sharpen the low-count numerical estimate using the unrelaxed R11 OVERLAY formula:

    4 <= G_conv(3) <= 172042.

This numerical bound uses a finite rational-arithmetic certificate in §5. The new quadratic construction removes the logarithmic loss by separating horizontal-band triangles from small end caps, grouping comparable long-side scales before rectangle enlargement, and estimating the final overlay by two-dimensional periodic displacement and bounding rectangles. The cap areas can be arbitrarily small, and the core aspect ratios unbounded. No core Jordan witness is assumed.

**CONVEX-CELL-CORE (new nonconvex sufficient class).** Suppose the two simple parents have partitions into convex cells by proper pairwise noncrossing chords with endpoints on the original exterior boundary, with total cell count r>=2. Assume every cell in a parent P has diameter >=eta D(P), 0<eta<=1. No global star-shaped kernel is required and no motion compatibility with the cell partition is assumed. Given a k-piece Jordan witness, k>=2, put

    C=4(k-1)+4r-4,
    M=12(k-1)+10r-12.

Then

    d_poly <= C + 3600000 (k/eta) M + 200000 M^2.

This is a vertex-independent bound for that class, O(k^2) for fixed r,eta. The proof marks the cell chord endpoints and cell diameter endpoints before cap removal. Caps lie in individual convex cells; the residual cells retain their diameters. Their individual areas need not match across parents, and some residual cells can degenerate. Convert all positive-area cells to one common rectangle and overlay using the quadratic construction. This extends the upper theory to certain nonconvex parents with empty kernel, rather than merely improving a constant for star-shaped parents. It does not eliminate all additional geometric parameters.

**General status.** G(1)=1, G(2)=2, G(k)>=floor(4k/3) for k>=3 as before, now also G(5)>=7. Convex R05 RATIONAL-STEP gives G_conv(k)>=k+1 for all k>=3. The unrestricted general G(3)<infinity question, a general f(d_J), unboundedness at fixed k, and unboundedness of the unrestricted ratio remain open. We do not strengthen the original R06 IET pair's numerical lower bound. R11's tensor-defect neutralization remains valid; the new 5-to-7 proof is instead a geometric obstruction to a *single shared repair*. It does not automatically exclude multiple spare pieces whose union may be invariant in a corridor even when individual pieces are not.

All new proofs are paper proofs, with one finite exact arithmetic check of the numerical upper bound. No independent referee review, Lean formalization, or literature-priority claim. Only this file is added to the requested branch.

## 1. Fixed inputs and notation

- [General R11](https://github.com/tara-sooo/math/blob/3e10d2ab782b77a48ed9adf5b4e7529f766e08f8/research/curved-polygonal-dissection-equivalence/ROUND-11.md), blob 37af7342d604a9464649174642c3297cf3d22d58: §§2–4 AVERAGED-FAN, cyclic layered overlay, CONVEX-LOG, LONG-KERNEL-CORE; §§5–6 ORTHOGONAL-EXPOSED-FORCE, TENSOR-DEFECT and the one-spare neutralization. We use the exact aggregate fan estimates for convex end caps and the unrelaxed OVERLAY bound for the low-k numerical check. We do not assume a tensor obstruction to every spare translation.
- [General R10](https://github.com/tara-sooo/math/blob/f9e4bc4e54f4c291c7938fa6efaea1f0fe159eaf/research/curved-polygonal-dissection-equivalence/ROUND-10.md), blob 1d1d6340d92f9023c0a54d5a79486d2f5fcb7f5e: CROSS-RETURN-COUNT, DIAMETER-KEEP, convex cap reduction, exact triangle/rectangle and three-piece rectangle slide, BUDGET-EXPOSED-TAG. The thin-arm negative control is retained.
- [General R08](https://github.com/tara-sooo/math/blob/1379a5e0b6c501a196ddf05297258a875862c086/research/curved-polygonal-dissection-equivalence/ROUND-08.md), blob 1a581a6d1cadf4cf6fa82f2f75cabeb99bc68af8: EXACT-AMPLIFICATION gives 3n+s and 4n+s as unrestricted minima; LOCAL-FOLD gives the clipped-disk obstruction used in a new arrangement below.
- [Convex R05](https://github.com/tara-sooo/math/blob/88635807b4628351c6194bca8fe20cb9594346f9/research/convex-polygon-dissection-equivalence/ROUND-05.md): RATIONAL-36, RATIONAL-STEP (convex lower k+1), SATURATED-KNESER, RADIAL-ANGLE. The centered group forcing is a saturated result; we do not apply it to arbitrary spare isometries. The new ratio example is nonconvex and uses neither Kneser nor algebraic independence of angles.
- [General R09](https://github.com/tara-sooo/math/blob/0242b1a4beb2e3fe5d7d107d0993198a83c8732d/research/curved-polygonal-dissection-equivalence/ROUND-09.md), §§2–4: EXTERIOR-RETURN-COUNT, parity of local interior side under returns, convex cap and KERNEL-FAN constructions.
- [General R07](https://github.com/tara-sooo/math/blob/32cf976a02aac9365e2e7fd4a04abc3ff759144e/research/curved-polygonal-dissection-equivalence/ROUND-07.md), blob 7cced75fa85213a91b4151459c096fc7ab10ce59, §§2–4,6: quarter-sector exchange, fold, remote square/stem geometry, four-piece notch repair.
- [General R06](https://github.com/tara-sooo/math/blob/38f93b2540ac334384f882e7e9c942b98c1ce25c/research/curved-polygonal-dissection-equivalence/ROUND-06.md), R11's inherited IET and line-simple obstruction: unchanged. No new IET premise in the present proofs.
- [General R01](https://github.com/tara-sooo/math/blob/ef369e075b06c29bd6dd6d85f8bf5deb18d1d974/research/curved-polygonal-dissection-equivalence/FINITE-SYNCHRONIZATION-AND-TWO-PIECES.md), §2.1 and Theorem A: multi-site bound, ordinary boundary neighbors, equality through two pieces.

Starting branch head 3e10d2ab782b77a48ed9adf5b4e7529f766e08f8 was checked. These are pinned paper premises, not an independent audit of all earlier proofs.

Write D(P)=diam(P), |P| for planar area, R_theta for rotation about zero, J for the linear counterclockwise quarter-turn. In the lower construction we distinguish the actual rotations about two different centers. For polygonal covers we may use ordinary area additivity, since their boundaries are finite unions of segments. For arbitrary Jordan covers in the forcing and diameter arguments we use only exact closed coverage, connectedness and the finite multi-site bound, never null boundary area.

## 2. BENT-CORRIDOR-RIGIDITY

We isolate a geometric mechanism for a single spare piece. Its proof uses no classification of isometry groups and no bounds on the complexity of the spare polygon.

### 2.1 Setup and separation conditions

Let D_1,D_2 be disjoint closed disks of radius r>0. Choose their centers at O_1=(0,0), O_2=(100r,300r). Let m_i be points with ||m_i-O_i||<r/10. Join m_1 to the bend c=(m_(2,x),m_(1,y)) by the horizontal segment, and c to m_2 by the vertical segment. Denote this broken line by Gamma. The horizontal arm points left from c; the vertical arm points up from c. Its portion outside D_1 union D_2 is far from the opposite disk except at its own endpoint. The length of the vertical arm remaining after deletion of the part within distance 2r of O_2 is larger than the maximum distance from c to any point of (D_1 union D_2 union Gamma) on the leftward horizontal ray. In fact the former length is >297r, the latter <102r. Small bounded mouth offsets do not affect this strict inequality.

Consider pairs of compact regions P_delta,Q_delta for all sufficiently small delta>0, with the following properties:

(i) Each parent consists of two separate regions in D_1,D_2 joined only by one thin polygonal corridor following Gamma. Outside the disks it is contained in a C_0 delta-neighborhood of Gamma for a fixed constant C_0. The corridor is common to both placements, and every connected subset meeting the interiors of both disks meets cross-sections approaching every point on either open arm of Gamma outside the disks, up to the bend by closure. In the explicit realization below this follows simply by cutting the horizontal or vertical strip across its full width: the cut separates the two module regions. This cross-section property is the precise hypothesis, not an assertion about arbitrary sets in a tubular neighborhood.

(ii) P_delta,Q_delta converge in Hausdorff distance, as delta decreases to zero, to compact sets P_0,Q_0 contained in D_1 union D_2 union Gamma. The disks themselves are only bounding containers, not additional material.

(iii) There are two fixed open balls U_h,U_v, disjoint from the disks and the bend, each centered on an interior point of the respective arm, such that P_delta=Q_delta within these balls. The limit set there is contained in the corresponding straight line. We call these protected balls. In the application, exact coverage by the old pieces will imply local equality of the spare and its image in the balls.

**Lemma 2.1 (BENT-CORRIDOR-RIGIDITY).** Under these hypotheses there is delta_*>0 such that, for 0<delta<delta_*, no nonidentity plane isometry g and connected compact set W can satisfy all of

    W subset P_delta,    gW subset Q_delta,
    W meets int D_1 and int D_2,
    W intersect U_h = gW intersect U_h,
    W intersect U_v = gW intersect U_v.                (RIGID)

The final two equalities are equalities of sets. No global equality W=gW, no full coverage of the corridor by W, and no fixed lower width of W are required.

### 2.2 The only possible limiting isometry is identity

Suppose instead that there are arbitrarily small widths with a counterexample. Choose a sequence delta_n tending to zero, with W_n,g_n as in (RIGID). The isometries have a convergent subsequence: their orthogonal linear parts lie in a compact group and their translations are bounded, since they carry at least one point of the uniformly bounded P_delta into the uniformly bounded Q_delta. Write g_* for the limit.

Let Gamma_mid be Gamma with each end trimmed to the point on its own arm at distance 2r from the corresponding disk center. (These points exist and lie outside the disks.) For each fixed non-bend point x of Gamma_mid, the cross-section property gives x_n in W_n with x_n->x. Then g_n x_n belongs to Q_(delta_n), so g_* x belongs to Q_0 by Hausdorff convergence. The bend is included by closure. Hence

    g_* Gamma_mid subset Q_0 subset D_1 union D_2 union Gamma.    (LIMIT)

We prove g_*=id using only this containment. The image of the bend has two nonparallel straight arms of length >2r. It cannot lie in either disk: each arm would leave that disk, and immediately after leaving would have to follow the single straight connector line incident to that disk, since the other disk is separated from it and the other connector arm is far away. Two nonparallel lines cannot both do so. This also covers an image bend on the boundary of a disk. Outside both disks and away from c, the containing set is locally one straight line, so cannot contain two nonparallel initial arms. Therefore g_*c=c.

At c, the two image ray directions must be exactly the two original ray directions, in some order. Swapping them would send the >297r long trimmed arm to the leftward horizontal ray, where the containing set ends within <102r of c. This is impossible. Hence both directions are fixed. An orthogonal linear map fixing two nonparallel vectors is the identity, and an isometry of this linear part fixing c is identity. This establishes g_n->id along the selected subsequence. In particular indirect maps are no longer possible on its tail.

### 2.3 Infinitesimal motion and exact local invariance

It is NOT enough to know that g_n tends to identity: a repair could use arbitrarily small nonzero motions. We now exclude those using the two protected balls.

Write

    g_n(x)=R_(theta_n)x+t_n,   theta_n->0, t_n->0,
    s_n=|theta_n|+||t_n||>0.

After passing to another subsequence, theta_n/s_n->omega and t_n/s_n->v, with |omega|+||v||=1. For bounded u>=0, the iterates g_n^floor(u/s_n)(x_n), whenever x_n->x, converge uniformly in u on compact intervals to

    X(u)=R_(u omega)x + integral_0^u R_(z omega) v dz.   (FLOW)

For clarity, use the exact formula for the m-th iterate

    R_(m theta_n)x_n + sum_(j=0)^(m-1) R_(j theta_n)t_n.

The first term converges uniformly as m=floor(u/s_n); the second is a Riemann sum with mesh s_n and coefficients t_n/s_n, whose uniform convergence follows from theta_n/s_n->omega and continuity on a bounded parameter interval. In particular X is differentiable at zero and X'(0)=omega Jx+v. No differential assumption on W_n is involved.

Take any x on an open subsegment of Gamma inside U_h. Choose x_n in W_n converging to x by the cross-section property. Choose u_0>0 small enough that the limit path X([0,u_0]) stays in a compact subset of U_h. All the discrete iterates up to floor(u_0/s_n) are in U_h for large n by the uniform convergence. The equality W_n intersect U_h=g_nW_n intersect U_h implies inductively that each iterate belongs to W_n: it is the image of a point of W_n and remains in U_h. Taking limits, X(u) belongs to P_0 intersect U_h, a subset of the horizontal line. Therefore

    normal_h dot (omega Jx+v)=0

for every x in the open horizontal subsegment. Subtract this equation at two distinct points of that segment. Since J of their nonzero difference is perpendicular to the segment, omega=0. The same equation then says that v is horizontal. Apply the same argument at a point of the open vertical segment in U_v: v is vertical. Thus v=0, contradicting |omega|+||v||=1.

The contradiction proves the small-width assertion of Lemma 2.1. This proves existence of a positive threshold, not a numerical estimate of that threshold. Notice that the proof does not take a limit of the competing piece shapes. Only finitely bounded isometries and points guaranteed by connectedness are used. It excludes an arbitrary sequence of nonzero repair motions of arbitrarily small size, not just motions bounded away from identity.

## 3. SHARED-OWNER-7: exact unrestricted five-to-seven gap

### 3.1 Two local sector-exchange bases and the intended motions

In local coordinates at zero use R07's construction, uniformly scaled by lambda=1/10:

    L0=pi/2, a=(sqrt(2)-1)L0, b=L0-a,
    p=lambda, q=(11/10)lambda, rho=lambda/2,
    B0=conv{0,p e(0),q e(a)},
    C0=conv{0,q e(a),p e(L0)}, e(theta)=(cos theta,sin theta).

The source base is B0 union C0 and the target is R_b B0 union R_(-a) C0. They are simple quadrilaterals in the first quadrant. All nonradial edges of the triangles and their images lie beyond radius rho, by projection on the angular bisector, and both bases are inside the disk of radius 1/4. The original three Jordan owners are the stationary closed radius-rho quarter-sector A0 and the portions of B0,C0 at radius>=rho. These are Jordan disks, with the exact sector-exchange covers by id,R_b,R_(-a). The two baseline triangles are also a two-polygon dissection. Both a and b lie in (pi/6,pi/3) and b/pi is irrational.

Use two copies, with local frames obtained by rotations U_1,U_2 and translations to O_1,O_2. Choose one additional stationary mouth on the positive local x-axis in (0,rho) for a long connecting leg in each copy. Its outward direction ell=e(-pi/8) has positive x and negative y. Take U_1=R_(pi/8), U_2=R_(-3pi/8); these take ell to the global rightward horizontal and downward vertical directions, respectively. All other stationary mouth positions will be strictly below the leg mouth in x order, and their outward slopes x/(-y) will be smaller than the leg's slope.

The actual five maps are

    f_0=id,
    f_(i,B)(x)=O_i+R_b(x-O_i),
    f_(i,C)(x)=O_i+R_(-a)(x-O_i),      i=1,2.

They are distinct: a,b nonzero and different rotation centers give different maps. The local frames are rotations, so the displayed rotation angles are unchanged by them. The centers will be O_1=(0,0), O_2=(100r,300r), with r chosen as a large common core radius below. These are exactly the centers in Lemma 2.1.

### 3.2 Many square tags; simultaneous genericity and scale

Fix the competitor budget K=6 and put m=4K-1=23. In EACH of the three local owner groups A,B,C of EACH copy add m tags, with squares of half-side one. Thus there are six local groups but only five distinct intended actual maps; the two A groups use the same identity. This redundancy is essential for obtaining five Jordan owners rather than six. We give the parameter choices explicitly at the level of open inequalities.

For each local stationary group choose distinct increasing mouth centers strictly in (0,rho), before the leg mouth in x order. Choose its center vectors u_alpha in the open fourth quadrant, of norms in (1,2), with strictly increasing ratios u_x/(-u_y), all less than the leg's fixed ratio. For B,C choose center vectors of norms in (1,2) in their respective open angular intervals (0,a),(a,L0). Their mouths are intersections of their rays with the appropriate nonradial base edge, hence at radius>rho. Choose all center variables independently, subject to these nonempty open order/sector restrictions. With a large scale R put r=10R, O_2=(1000R,3000R), and global source centers

    p_alpha=O_i+R U_i u_alpha.

Target centers are p'_alpha=f_j(p_alpha), where f_j is its intended actual map. Marker stems run from their mouths to their centers, with square axes along and perpendicular to the stem. Source and target square/stem configurations are corresponding isometric images, with stationary attachments unchanged.

Impose the following finite generic conditions in the normalized scale R=1 (the mouths themselves remain at their fixed small base positions and only the center configurations are scaled):

1. Every triple of distinct centers in each local group is noncollinear. The limiting stem directions U_i u_alpha, and their intended rotated target directions, are pairwise nonparallel in each whole placement; they also avoid the two horizontal/vertical connector directions. For stationary stems the actual direction tends to this limiting direction as R increases.
2. Equality of the distance of any unordered source pair of distinct labels and any unordered target pair of distinct labels is permitted only for the IDENTICAL unordered pair of labels whose two intended actual maps are the SAME. This includes A labels in different copies, since both use id. No equality is allowed for a pair in different actual-motion groups.

The conditions are possible by elementary finite polynomial avoidance. Each variable center ranges independently in an open set, apart from strict slope orders (still an open nonempty set). Noncollinearity and nonparallelism are nonzero determinant polynomials, including the direction comparisons after applying the fixed local frame rotations and intended rotations. For squared-distance comparisons with different unordered pairs, a label appearing only on one side contributes a nonzero quadratic term. For the same unordered pair with distinct intended isometries z->A z+t and z->B z+s at normalized scale, if A!=B the bilinear term has nonzero matrix coefficient A^T B-I. If A=B then t!=s gives a nonzero linear coefficient. Thus the distance equality is not an identically zero polynomial. The finite union of zero sets of these polynomials has empty interior. Choose one tuple in the complement. Rational local u coordinates can be used by density, although the fixed frame rotation coefficients need not be rational.

Fix that tuple, and choose R sufficiently large. All forbidden actual pair-distance differences and all distinct center distances are then >8. All triangles of centers in a group have independent differences of scale R. A triple of center matches with errors <=4 consequently forces the matching isometry's linear part to be within C/R of the intended one: subtract two center error inequalities from a third and invert the fixed two-vector basis. Use the maximum of the finitely many constants C over all groups/triples and choose C/R<1/4.

Choose R also large enough that each target or source marker center has its radius-6 neighborhood isolated from the base and every OTHER attachment or connector line segment. Here and in the subsequent thin-strip construction there is a strict margin: within the same module the distance of a normalized center to any other supporting origin-ray line is positive by generic nonparallelism; in actual coordinates this separation grows linearly with R. The A stems' bounded mouth offsets change those supporting lines by bounded distances. The connector's own arm line is parallel to ell in local coordinates, with bounded mouth offset, and its direction is excluded in condition 1. The opposite arm is hundreds of core radii away except near the other module. All ordinary marker regions of the other module are in its own distant disk of radius r/2. Thus the stipulated isolation is feasible before choosing widths. The radius-6 neighborhood suffices for a square image whose center error is <=4, since 4+sqrt(2)<6.

Every base and square and the ordinary tag stem center segment lies inside radius r/2 of its module center for large R (center radii <=2R, square radius sqrt(2), mouth bounded). The limiting pairwise directions remain nonparallel for the actual finite R, including the nonparallel directions of the stems after their intended rotations and the connector arms. For stationary stems choose R large enough that their actual slopes are positive, strictly ordered, and less than the leg slope. The stationary center segments, including the leg along its ray from its later mouth, are disjoint: compare their x coordinates at common local -y values using the ordered mouth centers and slopes. All other stems have distinct radial rays in the first quadrant and disjoint mouths. The target exchanges the B,C angular intervals and preserves the stationary fourth-quadrant rays, so the same separation holds there.

### 3.3 Positive widths and the common L-shaped connector

All ordinary tags are realized as in R07: a square plus a thin quadrilateral stem of transverse half-width delta, bounded by the outward base-edge halfplane and by the inward square side. The stem meets its base along a nondegenerate proper mouth segment and the square along a proper centered segment. For sufficiently small delta>0, all mouths and attachments are disjoint, the stationary mouths are strictly in (0,rho), the stationary attachments lie in x>0,y<=0 in local coordinates and meet only the positive x bounding axis. The attachment is contained in the width-two strip along its stem direction, and the exposed square boundary is the compact connected arc consisting of its entire boundary except the relative interior of the stem-mouth segment on the square's inward side. In particular all four corners are exposed; the convex hull of the arc is the square. The arc converges to the full square boundary as delta->0. All these properties hold exactly in the target under the intended maps.

Let m_i now denote the global point of the extra stationary leg mouth in module i, not the count m. The first connector arm runs rightward from m_1 along its horizontal stem line, the second runs downward from m_2 along its vertical stem line, meeting at c=(m_(2,x),m_(1,y)). Use the common L-shaped polygonal band of half-width delta about these two center segments, ending at the two slanted mouth lines of the respective base edges. One explicit realization is the union of a horizontal rectangle strip cut at the first outward base-edge halfplane and terminated at x=c_x+delta, and a vertical rectangle strip cut at the second outward base-edge halfplane and terminated at y=c_y-delta. They intersect in the bend square; their outer boundary is a simple polygonal L-shaped chain closed at the two mouth segments. For sufficiently small delta the mouth cuts occur only near the two ends, each segment is proper, the band is outside both bases except at those mouths, and it misses all ordinary attachments. Near each module it is precisely a thin straight stem along the extra stationary ray, thus obeys the local fourth-quadrant separation checked above. The remote arm is far from that module. Its interior joins the two module bases; it does not pass through any third material. Width delta is positive throughout.

Let P_delta,Q_delta be the decorated source/target parents obtained by gluing the ordinary attachments to their bases and the common connector to the two stationary leg mouths. All these gluing operations produce simple polygons. Indeed gluing two closed polygonal (or Jordan) disks with disjoint interiors along exactly one proper nondegenerate boundary segment yields a closed polygonal (or Jordan) disk by concatenating their two complementary simple boundary arcs. One first glues the ordinary tags, then the connector at one end, then the other module at its end; no other contacts occur. The connector itself is a simple polygon as described. Thus there is no hole or point-only joining. The two positive-area parents have equal area, since corresponding polygonal decorations are congruent, the sector bases are equiareal, and the band is unchanged.

For the Jordan upper bound use the three local owners with their corresponding tags in each module. Combine the TWO stationary A owners with the whole band by the same boundary-gluing operation into ONE stationary Jordan disk. The other four owners use the four rotations about the local centers. The covers in both placements are exact with pairwise disjoint interiors. This gives d_J<=5 for all sufficiently small delta.

For the polygonal upper bound use the R07 four-piece repair separately in each module, before joining the stationary pieces. In local coordinates choose D=[s,t]x[0,h] inside B0 and the radius-rho sector, with all stationary ordinary tag mouths AND the leg mouth strictly in its bottom segment. Such 0<s<t<rho exist; choose h>0 with sqrt(t^2+h^2)<rho and arctan(h/s)<min(a,b). Let D_a=R_a D, contained in C0 and meeting its lower ray along one proper segment. The four pieces without the common band are D with the stationary ordinary attachments, closure(B0 minus D) with the B attachments, closure(C0 minus D_a) with the C attachments, and D_a. Use respectively id,R_b,R_(-a),R_(b-a). The two notch remainders are simple polygons, the fourth rectangle fills R_b D in the first target triangle and D fills the missing R_(-a)D_a in the second. All moving tags stay outside radius rho. This is the exact R07 repair, and the leg mouth is inside D's bottom segment. Join the two stationary polygons by the full unchanged connector. The union is one polygonal disk, with id motion. The two sets of three other polygons remain separate. This gives d_poly<=7.

### 3.4 Above-saturation exposed-tag forcing with the long connector

We need to force the old five maps even when a sixth map exists. The connector is an extra possible place to hide an exposed square arc, so we give the needed extension of R10 rather than assuming its previous small-base argument unchanged.

**Lemma 3.1.** For all sufficiently small delta>0, if an arbitrary isometry g sends the full exposed arc of a source marker square into Q_delta, then the image of its center is at distance <=4 from some target square center.

Proof. Suppose there are arbitrarily small widths and violations. The set of source labels is finite; pass to a sequence with one fixed label. The images of a fixed exposed corner belong to uniformly bounded parents, so a subsequence of the isometries converges to g_*. As delta->0 the exposed arcs tend to the entire boundary of the square. The limiting target consists of the two small bases, all fixed target squares, finitely many stem center segments and Gamma; this is Hausdorff convergence of the described finite polygons and strips. Hence the entire g_* square boundary lies in that limiting target. Its center is at distance >=4 from every target square center, so its whole square is disjoint from the target squares (sum of circumradii=2sqrt(2)<4). Each of its four sides has a nondegenerate relative open subinterval outside both bases: each base is in a disk of radius 1/4, and their total possible intersection length with a straight side is <=1<2. Such a subinterval must lie in the finite union of the stem/connector segments. Its supporting line must be one of their supporting lines. But those lines have pairwise distinct unoriented directions by the finite generic choice, including the two connector lines. The opposite square sides have distinct parallel supporting lines, so this is impossible. This proves the lemma uniformly over the finite label list. QED.

In any Jordan witness with j<=6 pieces, the number of physical source multi-sites (including exterior incidences) is at most 2j-2<=10 by R01. The exposed arcs are disjoint compact subsets of the parent exterior. Thus in every local group at least m-10=13 of them contain no multi-site. The ordinary-neighbor fact implies that each such full arc belongs to a single actual owner (the unique real owner of exterior points is locally constant on that arc). Among at most six owners, one owner contains at least three of these uncut arcs of that local group. Its actual isometry g gives three center matches by Lemma 3.1.

Center separation >8 implies a partial injection of all <=4-error matches (also apply the inverse to the source separation). The difference of the two center distances for any pair of matches is <=8 by the triangle inequality. The strict generic margins force the identical unordered label pair of a single actual-motion group. For three distinct matched labels, intersect the unordered-pair conditions to conclude that each label is matched to its own target counterpart. This works also for the stationary group, even though both copies have the same intended actual map. The three chosen labels belong to one local group and are noncollinear.

Let f be their intended actual isometry. The triple center estimate gives ||linear(f^(-1)g)-I||<1/4 by the chosen scale. Also each image arc lies in its own intended target attachment: it is in the radius-6 neighborhood of the correct target square center and in the target parent, and that neighborhood excludes all other material. Put h=f^(-1)g. Then h sends each of the three full exposed arcs into its original attachment. Its orthogonal linear part is near identity, hence a direct rotation by an angle phi of absolute value <pi/2. The width of h of the convex hull of an exposed arc in the transverse direction of that attachment equals

    2(|cos phi|+|sin phi|).

The exposed arc and its convex hull have identical projection width, and the attachment strip has width exactly two. Thus phi=0. Now h is a translation; the full width interval fits into the same width-two interval only if the transverse displacement is zero. Two of the stem directions are nonparallel (all the selected directions are distinct), so their two transverse normals force zero translation. Thus g=f exactly.

**Proposition 3.2 (SHARED-TAG-FORCE).** For all sufficiently small positive widths, every Jordan witness of P_delta,Q_delta with at most six pieces contains the five distinct maps f_0,f_(1,B),f_(1,C),f_(2,B),f_(2,C) as actual individual motions. Moreover in EACH local group an actual piece using that group's map contains at least three full exposed arcs of that group.

No word-membership, centering hypothesis, full square ownership, or target ownership hypothesis is used. In particular the count gives d_J>=5. Together with §3.3 it gives d_J=5.

### 3.5 Exclusion of the other module's rotations

Write D_i for the closed radius-r disk centered at O_i and D_i^o for its open interior. Each D_i contains its entire local base and ordinary tags inside radius r/2, and the initial part of its straight stationary connector leg. There is no material from the other module in that disk. Its local intended rotations preserve D_i.

For every one of the four prescribed nonidentity rotations, its image and its inverse image of the OTHER module disk are disjoint from both parents. To verify with a uniform strict margin, rotate the displacement (100r,300r) by any of ±a,±b. Since a,b in (pi/6,pi/3), its x coordinate under the positive rotations is <=100r sqrt(3)/2-150r<-63r; under the negative rotations it is >=50r+150r=200r. For rotation about O_2 use the negative displacement and add O_2; the results are likewise far to the right or left. Radius-r neighborhoods of these rotated centers lie outside the parents' horizontal range [-r-O(delta),100r+r+O(delta)]. Thus an actual piece with one of these old maps cannot own points in the other core in either placement. This conclusion applies regardless of its ownership elsewhere.

### 3.6 Local obstruction unless the spare visits the module

We record the local fold calculation including the stationary connector; the actual competitor need not be restricted to a module.

In module i work in its local coordinates and the open disk D of radius r. Let E_A be the union of its stationary ordinary attachments and the initial stationary leg clipped to the closed disk, and E_B,E_C its two moving attachment unions (wholly inside the disk). Let F be the sum of the four quarter-turn indicator pullbacks, and U rotation of functions by b, as in R07. These operators act on functions on D, since all these rotations preserve D. If P_D,Q_D are the respective parent restrictions, the two baseline triangle exchange and the actual correspondence of attachments give

    F(Q_D)-U F(P_D)=(I-U)F(E_A)              a.e. on D. (DEC)

The two clipped parent areas agree: baseline areas agree, attachments and the clipped leg correspond by radius-preserving isometries. Ordinary area additivity is used only on these known polygonal regions or their disk clips.

Suppose a polygonal competitor with at most six pieces uses only the five forced maps, possibly with repetitions; or has one additional map but its corresponding source piece W misses D_i^o. In this core, all actual pieces contributing positive area in the source then use id or the two local rotations by §3.5. Restrict these actual pieces to D; their images under their local motions remain in the corresponding target disk. They cover the source a.e. and have disjoint interiors. Their images, of the same total area |P_D|=|Q_D|, are in Q_D and have disjoint interiors; hence they also cover Q_D a.e., even if a spare elsewhere or other pieces have some target contacts there. This local area argument does NOT require that the entire actual pieces lie inside D or that the target count be saturated.

Write X_A for the union of the stationary source pieces, clipped to D. Summing the actual polygonal cover identity gives the same left side of (DEC) with E_A replaced by X_A. Thus

    (I-U)(F(X_A)-F(E_A))=0   a.e. on D.                 (FOLD)

By R08 LOCAL-FOLD the invariant function is a.e. constant on D. Here its constituent indicator functions are restrictions of polygon indicators to an open disk, so their essential discontinuity set there is contained in finitely many straight segments. For completeness a nonconstant such function has a nondegenerate essential-discontinuity segment in D (cross a finite line arrangement from one unequal open cell to another); irrational rotation invariance gives segments of infinitely many line directions inside D, contradiction. Near radius 3r/4 the only parent material is the thin stationary leg, and its four folded copies leave an open angular gap. Both F(X_A) and F(E_A) vanish on this gap. Thus the constant is zero.

By regular closedness of each whole stationary polygonal piece X,

    X intersect D^o subset union_(h in quarter-turn group) h E_A.

Indeed any point in the open complement of that closed folded support inside D^o would give positive area of X there, contradicting the a.e. indicator equality. All ordinary stationary tags are strictly inside radius r/2. Their rotated attachment copies are separated compact components, disjoint also from the clipped leg and its rotated copies. In local coordinates the attachments and leg have x>0,y<=0, meet only the positive x bounding axis, and are disjoint within their quadrant. Across adjacent rotated quadrants only one of the two sets can meet the shared bounding axis; they avoid zero. This proves the separation, including boundaries. In particular each isolated ordinary tag component is contained in a small open neighborhood whose closure lies in D^o and misses all other support components.

A global connected piece X containing a point of such an isolated component cannot leave it via the exterior of the disk or the common band: its intersection with that component is both relatively open (by the small neighborhood and support constraint) and relatively closed in X. Proposition 3.2 gives one actual stationary polygonal piece containing at least three full local stationary exposed arcs, in distinct isolated tag components. This is impossible.

We have proved: in a <=6 polygonal competitor the list cannot be solely the old five maps with repetitions. With one additional distinct map g, its source piece W must meet the open disk of EACH module. The argument uses no claim of finite synchronization of the nonlinear original Jordan arcs. It is a local signed polygonal identity applied to a hypothetical polygonal competitor only.

### 3.7 Protected corridor balls and the sole spare

We verify the hypotheses of Lemma 2.1 for the actual parents. Their bounding disks and mouths are those of §2.1. The band is the only connection between the two disjoint decorated modules, and its width is O(delta). Its cross-sections away from the disks and bend have the required separation property: on the horizontal arm a full transverse segment divides the horizontal strip into its parts toward the first mouth and toward the bend; the vertical strip lies on the latter side for all sufficiently small delta. The two parent subunions meet exactly along the cross-section, with one containing the whole first module and the other the whole second module. The analogous statement holds for the vertical arm. For any fixed arm point outside the disks before the bend, this applies at all sufficiently small widths. In particular a connected W meeting the interiors of both disks must meet that section; the selected points converge to the arm point. The limits of the parents are contained in D_1 union D_2 union Gamma, with the tag/leg strips collapsing to segments and the bases and squares fixed. All assumptions (i),(ii) are satisfied.

Choose fixed protected open balls U_h,U_v centered on nonempty open subsegments of the two arms, away from the disks and bend, so that for EVERY old nonidentity map f,

    f(U_h union U_v) misses Q_delta,
    f^(-1)(U_h union U_v) misses P_delta               (PROTECT)

for sufficiently small delta. Here is an elementary existence proof. In the limit both parents are contained in K0=D_1 union D_2 union Gamma. Exclude from each arm the two disks, the bend, and all the sets f(K0),f^(-1)(K0) for the four nonidentity maps. A rotated copy of a connector line is not parallel to either of the two original lines (a,b are not multiples of pi/2), so its intersection with an original arm is at most one point per line. A rotated disk excludes an interval of length at most 2r. At most 16 such rotated disks occur (four maps, two directions, two disks), of total excluded length <=32r on either arm. The original disks exclude at most another 4r. The short arm has length >99r and the long one >299r. Finitely many excluded points and closed intervals of those total lengths cannot cover either arm. Choose a small closed subsegment in the open complement on each, then small open balls with compact closures disjoint from all excluded sets and meeting only the respective straight arm in the limit. By compact separation and Hausdorff convergence the containments (PROTECT) follow for sufficiently small delta. In these balls the parents consist of the identical connector band.

If a six-piece polygonal competitor existed with the extra distinct map g, the other pieces would be exactly the five forced maps, each once. The four nonidentity old pieces cannot have source points in the protected balls or target points there, by (PROTECT) and the exact parent containments. Denote the old stationary piece by X and the spare by W. Within either protected ball the identical two parents are covered in source by X,W and in target by X,gW, with interior disjointness in each. Therefore 1_W=1_gW almost everywhere on that open ball, subtracting the common stationary indicator (ordinary area additivity for polygons). Both W and gW are regular closed, so this is equality of their intersections with the ball as sets: if a point belonged to one and not the other, closedness and regular closedness would give a nonempty open area of difference inside the ball.

By §3.6 W meets both open module disks. Hence all conditions of Lemma 2.1 hold with this g and W. Choose delta small enough for its conclusion, simultaneously with all earlier strict geometric and forcing conditions. The lemma excludes g!=id, contradiction, since g was distinct from the old list including id. This rules out six or fewer polygonal pieces with arbitrary actual isometries.

**Theorem 3.3 (SHARED-OWNER-7).** The above simple polygon parents, for every sufficiently small positive width after fixing the generic center tuple and sufficiently large scale, have exactly

    d_J(P_delta,Q_delta)=5,
    d_poly(P_delta,Q_delta)=7.

The upper and lower counts are both exact. All parameters are finite for any constructed pair. The proof of the small-width threshold is an existence proof by contradiction from a sequence; it does not claim that zero-width parents are valid examples. A particular numerical threshold and full coordinate instance have not been extracted. Rational positive widths below the threshold exist; no numerical approximation of a nontrivial Jordan curve is needed for the exact original witness.

### 3.8 Consequences and limits of the one-spare principle

The construction gives G(5)>=7 and an actual unrestricted ratio 7/5, strictly greater than R08's 4/3. It uses the original R7 sector obstruction, but the new feature is sharing a stationary owner and geometrically prohibiting sharing of the only extra nonidentity repair. A naive sum of two gap counts would give 6 Jordan and 8 polygonal pieces, ratio 4/3. The shared stationary connector reduces both upper counts by one, while the local fold plus corridor rigidity makes the lower count exact.

The lemma's use of a sole spare is essential: with two or more additional pieces, local coverage gives invariance of a sum of indicators (or union) in the protected region, not necessarily W=gW for any one of them. We do not infer additivity for many shared-owner modules, a sequence of arbitrarily large ratios, or fixed-k unboundedness. The R06 IET example's six-piece question remains unresolved; the new proof is not a seven-piece lower bound for that original orthogonal pair. R11's algebraic neutralization of TENSOR-DEFECT is compatible with the present argument. If a different construction forces a sole spare to traverse two protected nonparallel corridor parts with the same local invariance, Lemma 2.1 supplies a geometric obstruction independent of tensor neutralization, but that hypothesis has not been verified for the IET parents.

## 4. QUADRATIC-RECTANGLE: removing the logarithmic factor

This section is independent of the new lower bound. It gives a direct bounded-cost polygonal conversion of convex polygons to a common rectangle, followed by a two-dimensional overlay. It uses R10's triangle/rectangle and three-piece rectangle slide and R11's fan estimates only on small end caps.

### 4.1 Intermediate rectangle properties

For a convex positive-area polygon P of m>=3 genuine vertices, area A and diameter D, and any L>=D, we construct a polygonal dissection of P into

    R_P=[0,L] x [0,A/L]

by convex polygons. For a piece in the placed rectangle write w_i,h_i for its axis-aligned bounding-box width and height. We will prove the following bounds, with intentionally rounded constants:

    N(P) <= 600 (L/D) m + 400 m^2,
    W(P):=sum_i w_i <= 3300 L m,
    H(P):=sum_i h_i <= 1000 A/D,
    B(P):=sum_i w_i h_i <= 500 A.                       (BOX)

All boxes refer to the placed pieces in R_P, not to their orientations in P. They are ordinary finite bounding rectangles, not disjoint parts of P. The bounds remain meaningful for arbitrarily thin polygons. The last bound controls box-area overcount in the final overlay.

Recall two exact R10 constructions:

- A triangle of longest side l and area A_i can be cut into at most three convex polygons and rearranged into a rectangle of width l, height A_i/l. Orient the longest side horizontally; the altitude foot lies between its endpoints. Cut at half the altitude, split the upper triangle at the foot's vertical line, and half-turn its two parts into the lower trapezoid's missing corners. This gives the asserted rectangle by genuine isometries.
- To widen a rectangle of width l to width L' >=l at equal area, let N=floor(L'/l)>=1. Split the source into N equal horizontal slabs and the target into N equal vertical slabs. Each corresponding pair has height ratio in [1,2); R10's three-piece slide gives at most three CONVEX polygons related by TRANSLATIONS inside each slab (at equality one is enough). Thus the final count is <=3N. When composed with an existing convex partition of the old rectangle, intersect with its slab pieces, then transport; positive-area intersections are convex disks. Crucially, translations preserve axis-aligned bounding widths and heights.

We will use the following elementary accounting consequence. When a convex piece is sliced by a horizontal partition, the sum of vertical bounding extents of the resulting fragments is at most its original extent, since their projections lie in disjoint subintervals of its projection. Further splitting each fragment into at most three pieces multiplies that sum by at most three. Translation afterwards does not alter any extent. Cyclic vertical wrapping similarly preserves the sum of extents when pieces are split at the seam, because the split is horizontal and the reassembly only translates. Therefore a triangle converted to width l and then widened to any common width using the above rectangle procedure has total placed bounding heights <=9 A_i/l, regardless of the number N. A subsequent rectangle-widening step multiplies that total by at most three again.

All compositions in this section are by finite intersections of convex polygons, discarding zero-area intersections. They give exact closed covers and disjoint interiors: the finite closed positive-area regions cover the dense subset off the arrangement boundaries, hence the full closed polygon, and an interior overlap would be an open positive-area exception. No disconnected intersection is counted as one disk.

### 4.2 Horizontal bands with a small end-cap cutoff

Orient a diameter segment of P from (0,0) to (D,0). All x projections lie in [0,D] by the diameter property. If the extreme heights above and below this line are h_+,h_-, the triangles on the diameter base to these extremes are contained in the convex polygon, so

    h_++h_- <= 2A/D.                                  (WIDTH)

In particular each is <=D. The horizontal slice width w(y) is a nonnegative concave, continuous piecewise-linear function on the height interval (including endpoint slices, which may be points). Indeed the right endpoint is concave in y and the left endpoint convex. It has maximum D at y=0, so it is nonincreasing upwards and nonincreasing downwards as a function of distance from zero on either side. Take

    q=min(1/2, ln(4m)/m),    tau=qD.

On each side of the diameter line having positive height, if the extreme slice has width >=tau, keep all the bands on that side. Otherwise cut at a level y_0 where the slice width equals tau, and reserve the cap from there to the extreme slice. Continuity and w(0)=D>tau guarantee such a level. Consider the upper cap, if present. From concavity and w(h_+)>=0,

    tau=w(y_0) >= D(1-y_0/h_+),
    h_+-y_0 <= q h_+.

The cap projects horizontally into the width-tau interval of its bottom slice. To check, take a point z at height y>=y_0. The segments from z to (0,0) and (D,0) meet the y_0 line at x coordinates (y_0/y)z_x and (1-y_0/y)D+(y_0/y)z_x. Both lie in the slice interval; since 0<=z_x<=D, these coordinates bracket z_x. Thus z_x lies in that interval. Consequently the cap diameter D_c satisfies

    tau <= D_c <= sqrt(2) tau,

using h_+-y_0<=q h_+<=tau. Its area is <=tau q h_+. The lower cap is identical with sign reversed. There are at most two nondegenerate caps, each a convex polygon of m_c<=m+2 vertices; their combined area satisfies

    sum_caps A_c <= tau q(h_++h_-) <= 2 A q^2.         (CAP)

If a side is absent or its extreme slice is already long, it contributes no reserved cap.

For the rest of the polygon, cut horizontal bands at the vertex heights in the retained interval, at y=0 and at the cap cutoff levels. There are at most m+2 positive-height bands. Within a band both slice endpoints are affine functions of y, since there is no interior vertex height. It is a convex trapezoid with both horizontal bases of length >=tau (redundant collinear vertices harmless). Split it by a diagonal into two triangles, each having a horizontal base of length >=tau. All these normal triangles have longest sides l_i in [tau,D]. Their count n<=2(m+2). If the band height is h, then for its two triangles

    A_i/l_i <= h/2

because each longest side is at least its horizontal base length. Summing over the bands and using (WIDTH) gives

    sum_normal A_i/l_i <= h_++h_- <= 2A/D.             (N-HEIGHT)

This avoids the harmonic loss of the area-weighted fan estimate for the main body. The small end caps will be treated separately, so we do not claim a long-side bound for arbitrary triangles in the tips.

### 4.3 Group normal triangles by long-side scale before widening

Group the normal triangles by intervals [2^j tau,2^(j+1)tau), j>=0, omitting empty groups (include a boundary value in the next interval). Let ell_j be the maximum l_i in group j and n_j its triangle count. Thus l_i<=ell_j<2l_i within each group and ell_j<=D. The number of nonempty groups J_0 is at most 1+log_2(D/tau)<=m, since q>=1/m and 1+log_2 m<=m for m>=3.

Convert each group triangle to its width-l_i rectangle and then widen to ell_j. The width ratio is <2, so the rectangle slide gives at most three convex polygons and the composition gives at most nine per triangle. Stack these rectangles into one rectangle of width ell_j, with n_j horizontal rows, at most nine convex pieces per row. Total placed bounding heights in the group are <=9 sum_i A_i/l_i.

Now widen the ENTIRE group rectangle to width L by the slab procedure with N_j=floor(L/ell_j). Its N_j source horizontal slabs intersect the n_j rows in at most n_j+N_j-1 positive-height intervals, because the endpoint lists are finite one-dimensional partitions. Within each overlap at most nine previous convex pieces are cut by at most three slide pieces. Thus the final group count is at most 27(n_j+N_j). Each final placed piece still has width <=ell_j (it came by translation from the source group rectangle); its total bounding heights are <=27 sum_i A_i/l_i by the slicing observation. In particular the sum of bounding-box areas within this group is at most 27 ell_j sum_i A_i/l_i <=54 sum_i A_i.

The sum of N_j is at most 2L/tau by the geometric series, since ell_j>=2^j tau. The normal contribution therefore has

    N_normal <=27(n+2L/tau),
    W_normal <=27(nD+L J_0),
    H_normal <=54 A/D,
    B_normal <=54 A.

For the width estimate use ell_j N_j<=L. These bounds do not charge L/l_i separately for every short triangle; the cost of widening from a given scale is incurred for the assembled group rectangle and the one-dimensional row/slab refinement is additive, not multiplicative.

### 4.4 Treat each small cap with an averaged fan and a second widening

For each nonempty cap use R11 AVERAGED-FAN with its own diameter D_c. It gives m_c triangles of longest sides l_i and areas A_i, with

    sum_i 1/l_i <=4 m_c ln(4m_c)/D_c,
    sum_i A_i/l_i <=4 A_c(ln m_c+1)/D_c.

The cap is convex positive-area and m_c>=3, so the stated hypotheses hold. Convert each triangle to a rectangle of width D_c via the first triangle conversion and widening. In its row there are at most 9 n_i convex pieces, n_i=floor(D_c/l_i); total bounding heights <=9 A_i/l_i. Stack the rows to form the cap rectangle of width D_c and height A_c/D_c.

Widen this assembled cap rectangle to width L by N_c=floor(L/D_c) horizontal source slabs. Before making those slab cuts, cyclically shift the row partition vertically modulo the cap rectangle's height (split wrapping pieces at the seam, translate). Choose the offset to control the weighted overlap count. For uniform offset the expected number of slab intervals meeting row i is

    1+N_c A_i/A_c.

This follows by counting the N_c periodic slab endpoints in the interior of that cyclic row. The slab partition already has a seam at height zero, so wrapping creates no additional uncounted interval. Away from finitely many coincidence offsets the count is a finite step function. Some offset gives no greater than average weighted overlap. Each overlap contributes at most 27 n_i pieces after composition with the three slide pieces. Therefore the final cap count is at most

    27 sum_i n_i(1+N_c A_i/A_c)
      <=108[m_c ln(4m_c)+N_c(ln m_c+1)].             (CAP-N)

Again each placed piece has width <=D_c, because the second widening uses translations from the cap rectangle. Its total bounding heights are at most 27 sum_i A_i/l_i, since horizontal slicing and the cyclic seam obey the height accounting. Hence

    W_c <=108[D_c m_c ln(4m_c)+L(ln m_c+1)],
    H_c <=108 A_c(ln m_c+1)/D_c,
    B_c <=108 A_c(ln m_c+1).

This is the sole use of the logarithmic fan estimates in the new construction. The cap is small enough, and the cutoff large enough relative to D/m, that their logarithms are absorbed in the final count and box estimates.

### 4.5 Verify the uniform box bounds

Put lambda_L=L/D>=1 and u=ln(4(m+2)). For m>=3 the following conservative elementary inequalities hold:

    1/m<=q<=1/2,   u<=m,
    q u<=4,       u/q<=2m,       q^2 u<=2.

For u<=m use ln20<3 and monotonicity of x-ln(4(x+2)) for x>=3. For q u use u<=ln(8m) and q<=ln(4m)/m; the function ln(8x)^2/x is decreasing for x>=3 and its value at 3 is <4. For u/q, if q=1/2 use u<=m; otherwise u<=2 ln(4m). The remaining inequalities follow immediately. They can equally be verified using the elementary logarithm series in §5.3.

Normal triangles have n<=2(m+2)<=(10/3)m, J_0<=m. Their count and width sums are <=90m+54 lambda_L m and <=90 Dm+27 Lm respectively. The normal height/box estimates are given above.

For a cap, m_c<=m+2, ln(4m_c)<=u, ln m_c+1<=u, and D_c>=tau, so N_c u<=lambda_L u/q<=2lambda_L m. Summing (CAP-N) over at most two caps gives <=360 m u+432 lambda_L m. Add the normal count, use u<=m,lambda_L>=1, and obtain N(P)<=600 lambda_L m+400m^2.

For the cap widths, D_c<=sqrt(2)tau<=2Dq implies D_c m_c u<= (40/3) Dm by q u<=4 and m_c<=5m/3. The two caps together have width sum <=2880 Dm+216 Lm. Including the normal contribution and D<=L gives W(P)<=3300 Lm.

The sum of cap heights is <=108 u (sum A_c)/tau <=216 q u A/D <=864 A/D by (CAP). With the normal height estimate, H(P)<=1000 A/D. The cap box-area sum is <=108 u sum A_c <=216 q^2 u A <=432 A. Add the normal bound 54A to obtain B(P)<=500A.

This proves all of (BOX). Finally stack all widened group and cap rectangles into R_P of width L and height A/L. Stacking translates their constituent pieces without changing any box dimensions. This completes the constructive proof of the intermediate rectangle theorem.

## 5. TORUS-OVERLAY and the quadratic convex upper bound

### 5.1 Two-dimensional periodic displacement

Suppose two polygons (or finite lists of convex cells of equal total area A) have been dissected into the same rectangle R=[0,L]x[0,H], H=A/L, with convex placed pieces P_i,Q_j. Write N_P,N_Q and W_P,H_P,B_P, W_Q,H_Q,B_Q for their count and box sums as above. In this subsection H_P,H_Q denote sums of piece heights, not the rectangle height H.

Translate the second partition by a displacement z uniform in the rectangle with coordinates modulo (L,H). Its wrapping pieces are split along the rectangle seams and translated by lattice vectors. Instead of counting that split separately, intersect each P_i with every copy Q_j+z+(aL,bH) for integers a,b. Every positive-area intersection is convex. Pull back to the two original regions by their dissection isometries and the indicated translation. Only finitely many intersections occur for each z, and zero-area intersections are discarded as before, giving exact closed covers with disjoint interiors. This does not require the periodic displacements to be actual original witness maps.

For a fixed pair i,j the displacement values in the plane for which such an intersection can be nonempty belong to the difference of their bounding rectangles, a rectangle of side lengths w_i+w_j and h_i+h_j. The expected number of integer translates of z in this difference rectangle is its area divided by A: integrate over one period rectangle and sum the indicator over its lattice translates, which tile the plane up to boundaries. This counts all wrapping copies, including the possibility that more than one contributes for a given pair. Summing the bound for all pairs proves existence of a displacement with positive-area intersection count at most

    [ N_Q B_P + N_P B_Q + W_P H_Q + W_Q H_P ] / A.    (TORUS)

Indeed the actual count is a bounded measurable integer-valued function of z (convex polygon intersections; positivity is an open condition away from the seams), and its average is bounded by that expression. One can even choose an offset from finitely many open cells of the relevant translated-edge arrangements; no numerical probabilistic approximation is needed.

### 5.2 Convex parents, and a useful general metric-count version

Let two equal-area positive-area convex polygons have m_P,m_Q vertices and two-way diameter ratio <=K0, K0>=1. Let M=m_P+m_Q and L=max(D_P,D_Q). Convert both by §4. Then N_P+N_Q<=600 K0 M+400 M^2, each box-area sum <=500A, and the cross terms satisfy

    (W_P H_Q + W_Q H_P)/A
       <=3300000 L (m_P/D_Q+m_Q/D_P)
       <=3300000 K0 M.

Use (TORUS) to get the explicit upper bound

    d_poly(P,Q) <=3600000 K0 M+200000 M^2.            (Q-CORE)

This theorem requires no Jordan witness for the two convex polygons. It also applies to *lists* of positive-area convex cells of equal total area, if all cell diameters are <=L and >=L/K0: convert every cell to width L, stack the cells' rectangles within each list, and sum the box estimates. In this list version each area is its cell area, so H_P<=1000 K0 A/L and B_P<=500A. Counts and widths sum with total listed vertex count M, using sum m_i^2<=M^2. The same (Q-CORE) follows. All final pieces are assigned to their original cells by inverse isometries, and hence give exact covers of any parent unions with disjoint cell interiors.

For the original convex parents S,T with a k-piece Jordan witness, R10 DIAMETER-KEEP gives at most 4k matched nondegenerate caps and equal-area convex residual cores whose total genuine vertex count is <=M=12k-4. If their area is zero the caps alone suffice. Otherwise both cores retain the original diameters. R10's connected-intersection-graph diameter estimate gives their two-way ratio <=k: the source owners each have diameter <=D(T), and a simple chain through at most k intersecting owners bounds the distance between any two source points; the inverse gives the other inequality. This uses no piece-boundary area assumption.

Apply (Q-CORE) with K0=k and add back the caps:

**Theorem 5.1 (CONVEX-QUADRATIC).**

    d_poly(S,T) <=4k+3600000 k(12k-4)+200000(12k-4)^2,  k>=2.

It follows that G_conv(k)=O(k^2). The leading coefficient in the displayed conservative expression is 72000000, so no low-k numerical improvement is asserted from this expression by itself. Take the minimum with R10/R11. The proof removes the log factor by a different construction, not by dropping it from the earlier inequality. The upper remains independent of all parent vertex counts and aspect ratios, including when the cores are arbitrarily thin or of very small positive area. The two original minimum levels 1 and 2 retain their sharper exact upper bounds.

### 5.3 Improve the k=3 numerical bound separately

R11's unrelaxed OVERLAY formula is more useful at small k than the large constants of §5.2. For k=3 the two convex core vertex counts p,q satisfy p,q>=3, p+q<=32, and the two factors L/D_P,L/D_Q are one and at most three (in either order). There are at most 12 caps. Thus a valid upper is the maximum over these finitely many integers of

    12+324 max(3a+b, a+3b),
    a=p ln(4p)+q(ln p+1),
    b=q ln(4q)+p(ln q+1).

We evaluated a rational upper certificate, not a floating-point-only optimization. For a positive integer n use n=2^e y with 1<=y<2 and z=(y-1)/(y+1). The logarithm formula

    ln y=2 sum_(j>=0) z^(2j+1)/(2j+1)

has a nonnegative remainder after N terms bounded by 2 z^(2N+1)/[(2N+1)(1-z^2)]. Use the same formula at z=1/3 for ln 2. The following standalone Python rational-arithmetic certificate was executed (no external packages):

```python
from fractions import Fraction as F
def logU(n, N=12):
    e = n.bit_length()-1
    def upper(z):
        return (2*sum((z**(2*j+1)/F(2*j+1)
                       for j in range(N)), F(0))
                + 2*z**(2*N+1)/(F(2*N+1)*(1-z*z)))
    y = F(n, 2**e)
    return e*upper(F(1,3))+upper((y-1)/(y+1))
best = F(0)
arg = None
for p in range(3,30):
    for q in range(3,33-p):
        a = p*logU(4*p)+q*(logU(p)+1)
        b = q*logU(4*q)+p*(logU(q)+1)
        v = 12+324*max(3*a+b,a+3*b)
        if v > best:
            best, arg = v, (p,q)
assert best < 172043
assert best.numerator//best.denominator == 172042
print(arg, best.numerator//best.denominator)
```

The rational upper maximum was attained at (7,25) in this enumeration, with decimal value about 172042.17866834 (decimal not used for the certificate). All logarithm coefficients in the formula are nonnegative, so replacing them by these rational upper values is valid. Since the constructed number of pieces is an integer,

    4 <= G_conv(3) <=172042.

The lower bound is supplied by the pinned convex examples. This only tightens the conservative numerical upper from R11; it does not establish an exact value or a practically sharp small constant.

## 6. CONVEX-CELL-CORE without a global star kernel

### 6.1 Hypotheses and seed cuts

Let S,T be arbitrary simple polygon parents with a k-piece Jordan witness, k>=2. Suppose each is partitioned into finitely many positive-area convex polygonal cells by proper chords: each chord is a straight segment whose endpoints are on the original exterior boundary and whose relative interior is in the parent interior. Chords have disjoint relative interiors and meet only at common endpoints. Let r_S,r_T be the cell counts and r=r_S+r_T. There are r_S-1 and r_T-1 chords, respectively (add noncrossing proper chords successively, each splitting one disk cell into two). Equivalently one may take such a convex cell decomposition as part of the hypothesis. All cell vertices lie on the original parent boundary. Require, for every cell E in parent P,

    D(E) >= eta D(P),   0<eta<=1.

This is not the assertion that every bounded-reflex-count parent has such a partition with eta bounded below. The metric hypothesis is explicit, and no relation of these cells to the original Jordan owners is required. A parent with no common kernel can satisfy it.

Start from the R09 exterior-return pairing with the R10 cross-pair bound. Add as seed cuts on the physical exterior:
- both endpoints of every convex partition chord;
- both endpoints of a diameter segment of every convex cell, choosing extreme vertices (they are exterior parent points).

There are at most 2(r-2)+2r=4r-4 operations in both parents. For each seed point also add its returned partner as in R10 DIAMETER-KEEP. A self-pair is refined at both corresponding points. Restrict the return isometries to the new arcs, so pairing and side parity persist. Each operation adds at most two cuts and one cross-placement pair. Therefore

    total refined physical cuts <=12(k-1)+8r-8,
    cross-pair count <=C=4(k-1)+4r-4.                  (CELL-CUT)

### 6.2 Remove the caps within convex cells

Every refined exterior arc belongs to the boundary of one convex cell (cell-change endpoints were marked). Its hull is a convex cap inside that cell and its local interior side is the parent's interior side along the arc. Thus any nonstraight such arc must return across the two placements: as in R09/R11, a same-placement return reverses the local interior side after isometric transport, whereas the positive-area cap is sent to the convex hull of the returned arc inside its own supporting cell. A nondegenerate cap has points strictly on the original interior side of a subsegment, contradiction after reversal.

In each convex cell, join consecutive listed boundary cut points by chords, including the endpoints of its partition chords and the selected diameter endpoints. Along the existing partition chord sides the segment between the endpoints is already straight. The cell is exactly covered by the convex hull of the listed points and its exterior-arc caps, with disjoint interiors, by the same convex cap argument of R10 (applied to the cell). Cells with no original exterior arc are already retained whole. No cap overlaps another cell interior, since it stays in its own convex cell. All nondegenerate caps are matched by actual return isometries, at most C pairs. A degenerate residual cell requires no positive-area piece, since its parent cell is covered by the nondegenerate caps and their closures. As a result the two lists of residual cells have equal total area A. No equality of individual cell areas is asserted or needed.

Every positive-area residual cell retains its original cell diameter endpoints and lies in that cell. Hence it retains the full cell diameter. For the total listed vertex budget, count a refined exterior cut once unless it is incident to several partition chords. At a boundary point with j incident chords it belongs to at most j+1 cells, since those chords split the local interior angle into that many sectors. The total extra multiplicity beyond the number of distinct cuts is at most the number of chord endpoints counted with multiplicity, 2(r-2). Thus the sum of genuine vertices of all positive-area residual cells in both parents is at most

    M=12(k-1)+10r-12.

This includes all cell vertices along partition chords, since their endpoints were marked and there are no interior chord-crossing vertices.

### 6.3 Common rectangle without matching individual cell areas

If A=0 the paired caps suffice. Otherwise take L=max(D(S),D(T)). The original Jordan witness gives D(S),D(T)>=L/k by the diameter budget. Every positive-area residual cell has diameter between eta L/k and L. Apply the list version of (Q-CORE), with K0=k/eta, to all retained cells. Each is converted to width L at its own area, and stacking the rectangles uses only equality of the total retained areas. Pull the overlay pieces back into the cells. This gives exact closed coverage of the residual cell unions with disjoint interiors, even if the unions are not convex or not connected. Adding back the paired caps covers the original simple parents.

**Theorem 6.1 (CONVEX-CELL-CORE).**

    d_poly <= C + 3600000 (k/eta) M + 200000 M^2,
    C=4(k-1)+4r-4, M=12(k-1)+10r-12.

This is an upper for a nonconvex witness class, independent of the total original vertex counts, all motion centers, and nonlinear residual complexity. For fixed r,eta it is O(k^2). For example a non-star-shaped U-shaped region decomposed by boundary chords into three long rectangular cells has empty kernel, and satisfies a positive eta condition if the lengths of those cells are a controlled fraction of its diameter. Convex outer chains within cells may have arbitrary additional vertex complexity. The theorem does not use a kernel segment connecting all cells, nor assume a Jordan witness between any particular pair of residual cells.

For r=2 there is one convex cell per parent, eta=1 and the constants reduce to the convex theorem. The R11 LONG-KERNEL-CORE bound remains a separate sufficient criterion; neither set of additional hypotheses is asserted to imply the other with uniform parameters.

The restriction on individual cell diameters is meaningful. The thin-arm control of R10 shows that bounded vertices and a global diameter ratio alone cannot control nonconvex dissections. Our result preserves local convex scale through explicit diameter-endpoint cuts; it does not prove that a fixed number of Jordan owners gives a bounded number of long convex cells. Arbitrarily many reflex vertices or arbitrarily small relative cell diameters can defeat this construction's parameters. We have not eliminated r and eta from a general upper bound.

## 7. Quantitative conclusions and remaining tasks

The established unrestricted lower results are

    G(1)=1, G(2)=2,
    G(k)>=floor(4k/3) for k>=3,
    G(5)>=7,
    sup_(S,T) d_poly/d_J >=7/5.

The first general lower family comes from R08; the strict ratio improvement and exact example 5 versus 7 come from §3 of this round. Convex R05 adds the lower G_conv(k)>=k+1 for every k>=3. The new lower does not claim convexity, orthogonality, or a stronger lower bound on the fixed R06 IET parents.

The new general convex upper is O(k^2), with the explicit expression of §5.2; at k=3 the best new certified bound here is 172042, by §5.3. The bound 4k-4 (interior common center) or 4k-3 (boundary allowed) from R10 remains stronger in its common-center kernel witness class. The nonconvex convex-cell upper removes the global star-kernel condition but retains the cell count and relative diameter parameters. General G(3) remains open: we neither prove a universal finite upper nor produce an unbounded fixed-three family. The existence of an unrestricted f(d_J), its growth order if finite, and boundedness/unboundedness of the unrestricted ratio are unresolved.

The one-spare mechanism is genuinely geometric: old actual-map forcing by uncut exposed arcs, folding inside two separated disks, area balance without assuming whole-owner localization, a shared stationary connector, exact local equality of the spare with its image, and a compactness/infinitesimal-rigidity argument. It handles arbitrarily small direct motions and arbitrary indirect competitors. Multiple spare motions cannot be handled by replacing their individual local invariances with an unjustified inference from equality of unions. This is the principal obstacle to using the new ratio example to prove arbitrarily large ratios or larger exact shared-owner amplifications.

The quadratic upper instead uses diameter and width control, explicit convex polygonal dissections and exact finite averaging. It avoids a purported triangulation into uniformly long triangles without a proof of noncrossing: only the main horizontal bands have a long-side threshold, and the small caps are handled by a separate count. All use of ordinary area additivity in the lower obstruction is for hypothetical POLYGONAL witnesses; arbitrary Jordan competitors in the tag argument require only their topology and exact set containments. No regularity of the original Jordan curves is assumed.

Verification: the finite log upper certificate in §5.3 was executed using rational arithmetic. The remaining proofs and geometric existence choices are paper proofs relative to the pinned earlier results. The small positive width threshold of §2–3 is existential, not a numerical instance, and no independent referee or Lean verification has been performed. No other research branch, previous round, or Context file is modified.
