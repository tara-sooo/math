# Curved versus polygonal dissection minima — Round 11

2026-12-13 JST. A subcubic convex bound, long-kernel control of nonconvex residual cores, and translation forcing above saturation.

## 0. Results and precise scope

The ambient model is unchanged. The two parents are positive equal-area simple polygons. A Jordan witness consists of finitely many closed Jordan disks and arbitrary individual plane isometries, including reflections, with exact closed covers and pairwise disjoint ambient interiors in both placements. We do not assume rectifiability, smoothness, null boundary area, or a finite residual orbit of the original Jordan pieces. Unless explicitly restricted, all polygonal minima are unrestricted.

**CONVEX-LOG (main quantitative improvement).** For any two convex parents with a k-piece Jordan witness, k>=2, we have the constructive unrestricted upper bound

    d_poly <= 4k + 324(k+1)(12k-4) ln(48k-16).

In particular

    G_conv(k) = O(k^2 log k),
    4 <= G_conv(3) <= 201236.

Here ln denotes the natural logarithm. This improves R10's cubic bound and its numerical bound 449481 at k=3. One may take the minimum of the two proven bounds. We do NOT obtain O(k^2) or O(k), and do not determine G_conv(3). The proof does not require the residual cores to inherit a Jordan witness. It uses R10's diameter-preserving cap reduction, an averaged fan estimate, and an averaged cyclic offset of the horizontal layers in the common rectangle. The latter controls the total weighted overlap count rather than multiplying the largest slab count by the total number of layers.

**LONG-KERNEL-CORE (new nonconvex upper class).** Let S,T be arbitrary simple star-shaped polygon parents, with a k-piece Jordan witness, k>=2, having completely arbitrary relative motions. Suppose each parent's kernel has nonempty plane interior and contains two points in that interior whose distance is at least eta times that parent's diameter, where 0<eta<=1. Let R be the TOTAL number of reflex vertices of the two parents. Then

    C = 4(k-1)+R+16,
    M = 12(k-1)+2R+32,

and there is a polygonal dissection with

    d_poly <= C + (324/eta)(k+1) M ln(4M).

This bound is independent of the total number of vertices, the number of segments in an exterior-return arc, and the nonlinear interior residual. For fixed R and eta it gives O(k^2 log k), including nonconvex parents and noncentered Jordan witnesses. This is a strictly different sufficient class from common-center KERNEL-FAN. The new geometric ingredient is to refine the exterior-return pairing at reflex vertices and a bounded number of directions as seen from TWO kernel points in each parent. Every resulting exterior arc has a convex radial sector; its chord leaves both designated kernel points on the correct side. Removing the congruent caps therefore preserves a long segment in the kernel of each residual polygon. The original witness supplies the diameter comparison and the surviving segment controls the transverse width of the core in terms of its own area. No inheritance of the original owners is asserted.

**ORTHOGONAL-EXPOSED-FORCE.** For every finite competitor budget K>=5, the R06 five-translation IET construction can be decorated by arbitrarily many orthogonal square-and-stem attachments so that EVERY Jordan or polygonal competitor with at most K pieces contains the EXACT five prescribed translations among its actual individual motions. All parent edges remain horizontal or vertical. This improves the saturated-count forcing of R06 to above-saturation forcing, without changing the tensor discrepancy. It uses the exposed square boundary, and after horizontal alignment, an entire vertical side of the square forces the vertical translation as well. No full square ownership, inverse ownership, common center or known determinant is assumed.

**TENSOR-DEFECT (new group obstruction without line-discrete synchronization).** For any rational vector subspace H of the plane containing all the actual translations of a polygonal witness between orthogonal parents, the tensor area discrepancy belongs to

    K(H)=span_Q{ x(a) tensor y(b)-x(b) tensor y(a) :
                 a,b in H, a,b collinear over R }.

This is proved using translation-covariant edge potentials on line orbits, additive under all collinear subdivisions, with values in the quotient by K(H). In particular the invariant remains useful when synchronization itself is infinite.

**ONE-SPARE-TEST.** Apply the last theorem to the FULL-AVOID specialization of R06, with five old translations and exactly one additional translation t, for the enlarged orthogonal tag family. If a polygonal witness of this form exists, the rational span of the old translations and t must have at least THREE distinct oblique line directions with rational rank two. The old rank-one directions within these exceptional lines must have a nontrivial rational dependence. Moreover there is an explicit choice of t for which three such lines exist and their tensor defects already generate the nonzero required discrepancy. Thus the tensor-quotient obstruction alone cannot exclude every extra translation. This is a precise negative control, not a six-piece construction. Arbitrary extra rotations and reflections are not excluded by this test.

**Unresolved general questions.** The unrestricted G(3) over all simple polygon parents is still not bounded above or proved infinite here. Neither existence of a general f(d_J), nor a ratio above 4/3, nor unboundedness of the unrestricted ratio is established. The new orthogonal marker family still has d_J=5 and d_poly>=6, not a proved lower bound of seven. We do not claim an improvement of the minimum for the original 15-marker R06 pair. The R08 exact lower family remains valid as a pinned premise. All new results are paper proofs; no Lean formalization, independent referee review, or literature-priority claim.

## 1. Fixed inputs and notation

- [R10](https://github.com/tara-sooo/math/blob/f9e4bc4e54f4c291c7938fa6efaea1f0fe159eaf/research/curved-polygonal-dissection-equivalence/ROUND-10.md), blob 1d1d6340d92f9023c0a54d5a79486d2f5fcb7f5e, §§2–5: CROSS-RETURN-COUNT, parent diameter budget, DIAMETER-KEEP, convex core reduction, triangle and rectangle dissections and layered overlay. §7: BUDGET-EXPOSED-TAG. §6: the nonconvex thin-arm negative control.
- [R09](https://github.com/tara-sooo/math/blob/0242b1a4beb2e3fe5d7d107d0993198a83c8732d/research/curved-polygonal-dissection-equivalence/ROUND-09.md), blob e10da040bd59b582c875e6e5ff32fa8337d70c8e, §§2–4: EXTERIOR-RETURN-COUNT, side parity, KERNEL-FAN and CONVEX-CORE-REDUCTION. We use finite whole exterior returns and do not assert that all interior residuals synchronize. §§5–7: REFLECT-SPLICE-4, BUDGET-WORD, ANGLE-AREA.
- [R06](https://github.com/tara-sooo/math/blob/38f93b2540ac334384f882e7e9c942b98c1ce25c/research/curved-polygonal-dissection-equivalence/ROUND-06.md), blob 20a89f3efd23a751ab887e2c74dd361d211eee1e, §§2–4: tensor obstruction and orthogonal marker construction; §5.3: FULL-AVOID specialization of the same IET. We explicitly choose that specialization for the one-spare tensor test, not assume the original R05 recursive instance automatically has FULL-AVOID.
- [Convex R04](https://github.com/tara-sooo/math/blob/f2a164657b2df59b279ee6c4537c67da1ab860b9/research/convex-polygon-dissection-equivalence/ROUND-04.md), §0 and relevant construction/forcing statements: CONVEX-13 and RATIONAL-78 give convex d_J=3,d_poly=4 examples, including rational coordinates. KNESER-CENTER strengthens centered-word forcing at the saturated count; it does not exclude arbitrary spare generators. We use the lower bound four, not the Kneser theorem or an unproved generalization of it.
- [R08](https://github.com/tara-sooo/math/blob/1379a5e0b6c501a196ddf05297258a875862c086/research/curved-polygonal-dissection-equivalence/ROUND-08.md), EXACT-AMPLIFICATION: d_J=3n+s, d_poly=4n+s. In particular the general lower bound floor(4k/3) is unchanged.
- [R05](https://github.com/tara-sooo/math/blob/bb0237cf90f0851e7f57819173e2981d4b353743/research/curved-polygonal-dissection-equivalence/ROUND-05.md), §§5–7: line-simple IET construction and STAIR-12 upper bound. Only the orthogonal lower-bound section of the present round depends on the pinned IET premises.
- [R01](https://github.com/tara-sooo/math/blob/ef369e075b06c29bd6dd6d85f8bf5deb18d1d974/research/curved-polygonal-dissection-equivalence/FINITE-SYNCHRONIZATION-AND-TWO-PIECES.md), §2.1: the multi-site incidence inequality and ordinary boundary neighbor fact; Theorem A: equality through two pieces.

Branch start: f9e4bc4e54f4c291c7938fa6efaea1f0fe159eaf. The fixed inputs were checked in the indicated scope, not comprehensively re-refereed. No new external literature search is needed for the direct geometric and tensor-quotient proofs.

Use D(P)=diam(P), |P| for ordinary area, and ker(P) for the set of points p from which every x in P can be joined by the contained closed segment [p,x]. A strict kernel point in this paper means a point in the plane interior of ker(P). In particular a kernel consisting only of a line segment does not satisfy the strict kernel hypothesis in §4. All pieces constructed for the upper bounds are nondegenerate closed polygonal Jordan disks.

## 2. Averaged fan and layered overlay

This section improves the most expensive part of the R10 convex-core upper bound. It also supplies a version usable for nonconvex cores if a long kernel segment survives.

### 2.1 A fan with inverse-length sum and area-weighted inverse-length sum

Let P be a polygon of area A>0 and m>=3 vertices after suppressing redundant collinear vertices. Let a horizontal reference segment [u,v] of length d>0 determine orthonormal coordinates so that u has x-coordinate 0 and v has x-coordinate d. Assume:

(i) for every t in (0,d) there is a strict kernel point p(t) whose projection coordinate is t;

(ii) the transverse width of P in the direction perpendicular to [u,v] is <=2A/d.

These hypotheses hold in either of the following cases.

- P is convex and [u,v] is a diameter segment, d=D(P). The projection of its plane interior onto the diameter direction is (0,d), since all vertices project to [0,d], including the extreme endpoints. Thus p(t) can be chosen in the interior. For the transverse width bound, take the extreme points on either side of the diameter line, with perpendicular heights h_+,h_-. Their two triangles on base [u,v] lie in P, with disjoint interiors, so A>=d(h_++h_-)/2. This is precisely (ii).
- u,v are both strict kernel points of an arbitrary simple polygon. Then the whole segment consists of strict kernel points; see the elementary strict-side criterion proved in §4.1. Take p(t) on that segment. The triangle conv(u,v,x) for any x in P lies in P: every point of [u,x] is in P, and joining v to all those points is allowed by v in ker(P). Thus the same two extreme triangles prove (ii), even though the entire polygon need not be convex.

At a strict kernel point p, the triangles from p to the consecutive boundary vertices of P are nondegenerate, have pairwise disjoint interiors, and cover P exactly. In the convex case this is the usual fan triangulation. In the second case every oriented boundary edge has p strictly on its interior side, and the argument of the boundary about p increases strictly through one full turn. Therefore the radial triangles partition all angular directions, with their closed union giving P. This fact is also proved in §4.1. There are m triangles.

For each triangle i, write l_i for its longest side and A_i>0 for its area. Put epsilon=d/(4m). Let x_j be the vertex projection coordinates, and let c_j be x_j clamped to [0,d] (that is, 0 for x_j<0 and d for x_j>d). Remove from the interval [0,d] the open epsilon-neighborhoods of all c_j. The remaining good set has length at least

    d-2m epsilon = d/2.

Its intersection with (0,d) has the same measure. For t in the good set,

    |x_j-t| >= |c_j-t| >= epsilon.

For any c in [0,d],

    integral_(0<=t<=d, |t-c|>=epsilon) dt/|t-c|
        <= 2 ln(d/epsilon) = 2 ln(4m).

Thus the average over the good set of sum_j 1/|t-c_j| is at most 4m ln(4m)/d. Choose a t in its interior-coordinate range at which this bound holds. Since the triangle with boundary side v_i v_(i+1) has side from p(t) to v_i of length at least |x_i-t|, we obtain

    l_i >= epsilon,
    sum_i 1/l_i <= 4m ln(4m)/d.                         (L1)

This is an aggregate bound, not a uniform assertion that every triangle has side comparable to the diameter by an absolute constant. In particular it avoids a proposed two-endpoint fan construction whose diagonals can cross; no long-triangle triangulation without that issue is assumed.

There is a second bound which is independent of the choice of good t. For r>0, let

    F(r) = sum_(i: l_i<=r) A_i.

Every such triangle lies in the vertical strip |x-t|<=r, since all its vertices are within distance r of p and the strip is convex. Their interiors are disjoint. By (ii), the area of P in this strip is at most 2r*2A/d=4Ar/d. Hence

    F(r)=0 for r<epsilon,
    F(r)<=A min(1,4r/d).

The elementary layer-cake identity for the finite list of positive lengths is

    sum_i A_i/l_i = integral_0^infinity F(r) dr/r^2.

Indeed each A_i contributes A_i times the integral from l_i to infinity of r^(-2). Splitting the upper estimate at d/4 gives

    sum_i A_i/l_i
      <= (4A/d) integral_epsilon^(d/4) dr/r
         + A integral_(d/4)^infinity dr/r^2
      = (4A/d)(ln m+1).                               (L2)

**Lemma 2.1 (AVERAGED-FAN).** Under (i),(ii), there is a fan triangulation satisfying (L1),(L2). Both estimates refer to the same chosen fan. For the strict-kernel case the reference segment need not be the polygon's diameter.

The first estimate limits the sum of the rectangle enlargement costs. The second is what controls the expected cost of intersections with a randomly offset layer partition. Using only the worst lower bound l_i>=epsilon would lose a factor of order m.

### 2.2 Conversion to rows of one common rectangle

We recall the constructive R10 §4 machinery, with the properties needed for the new count.

For a triangle with longest side l and altitude h to it, orient its vertices as (0,0),(l,0),(c,h), 0<c<l. Cutting at y=h/2 leaves a lower trapezoid and an upper triangle. Split the upper triangle along x=c. Half-turn its two resulting triangles to the missing left and right corners of the rectangle [0,l] x [0,h/2], leaving the trapezoid stationary. This is an exact dissection by at most three convex polygons (the vertices map as in R10 §4.1). Its rectangle has area equal to the original triangle.

For any common width L>=l, enlarge this rectangle to width L and height lh/(2L). With N=floor(L/l)>=1, split the old rectangle into N equal horizontal slabs and the new rectangle into N equal vertical slabs. Corresponding slabs have equal area and their larger-to-smaller height ratio is L/(Nl) in [1,2). R10 §4.2 gives an exact at-most-three-piece translation slide for equal-area rectangles of height ratio <2, with each piece convex; at ratio 1 they are congruent. In particular every target vertical slab contains at most three slide pieces. For reference, with old width p and height a, new width q<p and height b<2a, pa=qb, the coordinate t=x-(q/a)y produces a left triangle over [-q,0] translated by (q(b-a)/a,b-a), a middle triangle under y=a(p-q-t)/q over [0,p-q] translated by (q,a), and one unchanged convex remainder. Their closed slices give the two rectangle covers exactly. Reverse the construction to enlarge the width if necessary.

Compose the triangle conversion with the slide by intersecting their convex intermediate pieces in the first rectangle, discarding zero-area intersections. Every positive-area intersection is convex, so it gives a single polygonal Jordan disk. Finite closed coverage follows by density of the complement of the finite boundary segments; interiors remain disjoint. In each target slab there are at most nine resulting convex polygonal pieces.

Now choose a common width L at least the diameters of both polygons under comparison. For each fan triangle i, use this conversion and put its final rectangle into one horizontal row of width L and height A_i/L, stacking all rows into

    R_*=[0,L] x [0,H],    H=A/L.

Within row i the vertical slab count is N_i=floor(L/l_i), and each slab contains at most nine convex polygonal pieces. The other polygon has an analogous exact convex partition of the same rectangle into rows j of height B_j/L and slab counts M_j. No arbitrary Jordan-piece boundaries occur in this intermediate construction.

### 2.3 Cyclic shift of one row partition

Regard the height coordinate modulo H as a circle, the rows of either partition as a cyclic interval partition of that circle. Fix the first partition with one endpoint at height zero. Translate the SECOND row partition (including all its contained convex pieces) vertically by a parameter z modulo H. In the actual rectangle this means cutting any wrapping pieces at the seam and translating their parts by integer multiples of H. Those parts are convex. They still give a polygonal dissection of the second polygon into the common rectangle, with the corresponding pullbacks of the seam cuts. We count the resulting pieces only in the final refinement, not as an untracked additional cost.

For almost every z there are no coincident row boundaries. For every row i of the first partition, the number of positive-height overlaps with second rows is exactly

    1 + number of second-row endpoints in the interior of row i.

For a row j of the second partition, the analogous count is 1 plus the number of first-row endpoints in its interior on the height circle. Cutting the common refinement at zero creates no additional overlap interval since zero is already a first-row endpoint. In particular a wrapping second row is correctly counted by the endpoints on the circle, and no overlapping cell is counted across the seam. These statements are just the count of the complementary intervals of a finite set of points in one interval.

Within a given row overlap (i,j), the two vertical slab partitions of [0,L] have at most N_i+M_j-1 positive-width overlap intervals, obtained from the union of their endpoint lists. Each resulting rectangular cell has interior contained in one slab of each partition. At most nine convex pieces from each can contribute there, including when a piece was split by the seam (a cell lies on one side of the seam). The pairwise positive-area convex intersections therefore give at most 81 polygonal disks in that cell. Pull each intersection back by the corresponding dissection isometries to the two original polygons. As in R10, zero-area intersections need not be retained: the finite positive-area pieces give exact closed covers by density, and all interior overlaps would be open positive-area exceptions. Each intersection belongs to the two specified original rows and slabs, so counting cells is a valid bound even if some adjacent cells could be merged.

Let c(z) be the sum of N_i+M_j over the positive-height row overlaps. Dropping the -1 gives the upper bound 81 c(z) on the constructed count. Choose z uniformly on the height circle. Each one of the second row endpoints lands in the first row i with probability A_i/A. Thus the expected number of overlaps for first row i is 1+m_Q A_i/A, where m_Q is the number of second rows. The analogous expectation for second row j is 1+m_P B_j/A. By finite linearity of expectation,

    E[c(z)] =
       sum_i N_i (1+m_Q A_i/A)
       + sum_j M_j (1+m_P B_j/A).                    (SHIFT)

There exists an offset with c(z) no greater than this average, since away from the finitely many endpoint-coincidence offsets the count is a finite integer-valued step function. This is a finite deterministic existence argument: one may enumerate the finitely many open intervals between all endpoint coincidences and select an offset with smallest count. No stochastic approximation to the dissection is used.

In particular, combining (SHIFT) with (L1),(L2) and N_i<=L/l_i, M_j<=L/l_j gives

    d_poly(P,Q) <= 324 [
       (L/d_P)(m_P ln(4m_P)+m_Q(ln m_P+1))
      +(L/d_Q)(m_Q ln(4m_Q)+m_P(ln m_Q+1)) ].          (OVERLAY)

Here P,Q have common area A, reference segments of lengths d_P,d_Q satisfying §2.1, and L is at least both diameters. If m_P+m_Q<=M, use ln m+1<=ln(4m)<=ln(4M) to obtain the simpler formula

    d_poly(P,Q) <= 324 M ln(4M) (L/d_P + L/d_Q).       (UNIFORM)

**Theorem 2.2 (AVERAGED-LAYERED-OVERLAY).** Both (OVERLAY) and (UNIFORM) hold in the stated reference-segment class. This is a constructive upper bound in the unrestricted model, not an estimate of the number of pieces in an arbitrary Jordan witness. It uses only polygonal input to the fan/rectangle steps. The essential saving relative to R10 is that each row cost is counted once plus an area-weighted number of extra crossings, rather than charging the worst slab count to every row pair.

## 3. CONVEX-LOG

Let S,T be arbitrary equal-area convex polygons with a k-piece Jordan witness, k>=2. Recall the two R10 estimates:

- The ratio of their diameters is at most k in both directions. Indeed the intersection graph of the finite closed Jordan pieces is connected, each piece has diameter <=D(other parent), and chaining at most k pieces through their contact points bounds the distance between any two parent points. Apply this in both placements. No area-additivity assumption on Jordan pieces is needed.
- The R09 finite exterior-return partition has at most 12(k-1) cut intervals on the two parent boundaries in total; by R10 CROSS-RETURN-COUNT it has at most 4(k-1) cross-placement paired intervals. Nonstraight exterior return arcs of convex parents must return across the two placements by the side-parity argument.

Before removing the paired convex caps, add the two endpoints of one diameter segment in each parent, and their returned partners. Subdividing a returned interval at a point and its returned image preserves the involutive pairing and adds at most two cuts and one cross pair. For a self-pair include both points in the same interval. Thus after the four endpoint operations the number of cross pairs is at most 4k and the total number of cuts is at most

    M=12(k-1)+8=12k-4.

The convex hull of each nonstraight exterior arc is its polygonal cap, contained in its own parent. Paired caps are isometric. The core of each convex parent is the convex hull of all its cut points; the cap-and-core partition has disjoint interiors and exact closed coverage (R10 §3.3). The caps cancel in area. If the two cores have zero area, the paired caps alone suffice. Otherwise the cores are convex positive-area polygons of equal area, with total genuine vertex count <=M. They contain the original diameter endpoints, so their diameters are exactly D_S=D(S), D_T=D(T).

Apply Theorem 2.2 with the diameter segments of the cores as the reference segments and L=max(D_S,D_T). The hypotheses of §2.1 are satisfied by convexity. One of L/D_S,L/D_T equals one and the other is at most k. Thus

    core polygonal count <= 324 M ln(4M)(k+1).

Adding back the at most 4k congruent caps proves:

**Theorem 3.1 (CONVEX-LOG).** For arbitrary convex parents with a k-piece Jordan witness,

    d_poly <= 4k+324(k+1)(12k-4) ln(48k-16),   k>=2.

In particular, substituting k=3 gives 12+41472 ln(128), approximately 201235.3991; taking the ceiling gives the stated safe integer upper bound 201236. The exact expression is the theorem (the numerical value is not used in the proof). R10's 449481 is thus improved by more than a factor of two. Convex R04 gives a strict three-to-four gap, so

    4 <= G_conv(3) <= 201236.

For k=1,2 the existing congruence/two-piece results are stronger than the general upper formula. As k grows, the new bound is O(k^2 log k). We do not claim this is the exact growth rate or a quadratic bound. The logarithmic factor comes from the inverse-distance estimate in the averaged fan; the original cubic bound lost an additional factor proportional to the number of vertices. Removing the logarithm or producing a qualitatively different linear construction remains a separate task.

In particular the argument works for extremely thin convex parents and for cores whose areas are arbitrarily small compared to the parent areas. The reference scale is diameter, not a positive lower fraction of the total parent area or inradius.

## 4. LONG-KERNEL-CORE: a nonconvex residual-core theorem

### 4.1 Strict kernel criterion and radial sectors

Let P be any simple polygon with counterclockwise oriented boundary. If p is in the kernel, then it lies on the closed left (interior) side of every oriented boundary edge: join p to a relative interior point of that edge and use the local polygon interior side. If p is in the plane interior of the kernel, these inequalities are all strict, since a small disk about p lies in the kernel.

Conversely suppose p is strictly on the left side of every oriented edge. For each edge from x to y,

    det(x-p,y-p)>0.

The argument about p increases by an angle strictly between zero and pi along that edge (a continuous lift along the segment exists because the line misses p). The point p is not on the boundary. The winding number of the counterclockwise simple polygonal boundary about p is 0 if outside and 1 if inside. Since the total angular change is positive, p is interior and the total change is 2pi. The argument therefore increases strictly through exactly one full turn along the whole boundary. Every ray about p meets the boundary once, and the interval from p to that point lies in P; otherwise there would be an earlier boundary crossing. Thus p lies in ker(P). The finite strict inequalities hold also in a small open neighborhood, so p is a strict kernel point.

It follows also that the segment between two strict kernel points consists of strict kernel points, by the convexity of the intersection of the finite open left halfplanes. This proof requires no external kernel characterization. It handles reflex vertices by using only the local edge sides and the simple boundary winding number.

Fix a strict kernel point u. Take any relatively closed proper exterior boundary arc J whose angular span about u is in (0,pi), and suppose it has no reflex vertex in its relative interior. The radial fan sector made from u and J is a simple polygon: each ray over its angular interval meets the sector up to its unique point on J, and the two bounding radial segments and J form a simple boundary. This sector is CONVEX. At its intermediate vertices the turn is the same nonnegative turn as that of the parent. At u the interior angle is less than pi. At the two endpoints of J the strict left-side condition on the first and last edge gives nonnegative (indeed positive) turns when joining the radial segments. Hence every vertex turn is nonnegative. An elementary simple-polygon criterion then implies convexity (or intersect its supporting left halfplanes; for a simple polygon with all turns nonnegative the edge direction increases through one turn and each edge is supporting). Redundant collinear vertices do not affect the conclusion.

In particular conv(J), the polygonal cap between J and its endpoint chord, lies within that convex radial sector. If J is straight its hull has zero area and its chord is J itself. Distinct such sectors over disjoint open angular intervals have disjoint interiors, so the caps can be removed independently. This is the needed replacement for the unconditional convex cap argument of R09. We will ensure its hypotheses by refining at only a bounded number of points even when the boundary has arbitrarily many convex vertices.

### 4.2 Refine the return pairing at reflex vertices and kernel directions

Suppose S,T admit a k-piece Jordan witness, k>=2. For each parent P choose strict kernel points u_P,v_P with

    d_P=||u_P-v_P|| >= eta D(P),    0<eta<=1.

We require actual strict points of the plane kernel. A merely nonempty or line-dimensional kernel is not sufficient for this theorem. One sufficient metric condition is a kernel of nonempty plane interior whose diameter is strictly greater than eta times the parent diameter: approximate its diameter endpoints by points in its plane interior.

Let R count the total number of genuine reflex vertices of S,T (interior angle>pi), ignoring straight redundant vertices. Start with R09's finite exterior-return pairing and R10's cross-pair count. In EACH parent, add as seed cut points:

- all its reflex vertices;
- the four boundary intersections of four equally spaced rays about u_P;
- the four boundary intersections of four equally spaced rays about v_P.

Choose the starting directions for each set of rays so they avoid the finitely many vertex directions. A strict kernel point gives one boundary intersection for every ray, as proved above. The new points may already be cut points; no harm. As in DIAMETER-KEEP, add the returned partner of every newly inserted point, refining the paired arcs by restriction of their isometry. For a self-pair add both corresponding cuts. The pairing remains involutive, since a return isometry and its reverse are inverse on the arcs.

There are at most R+16 seed operations, each adding at most two cut points and at most one cross-placement pair. Hence the refined cuts and cross pairs are bounded by

    M=12(k-1)+2R+32,
    C=4(k-1)+R+16.                                   (REFINE)

Every resulting proper open boundary interval has no reflex vertex in its interior. Its closure has positive angular span at most pi/2 about EACH of the two designated strict kernel points in its parent. Indeed the boundary angular coordinate increases strictly, and all four equally spaced ray cuts have been included. Additional returned partner cuts cannot spoil these properties. This is why it suffices to mark a bounded number of directions per point, not every convex vertex.

### 4.3 The nonstraight pairs are cross-placement pairs

By §4.1 the fan sector of any refined closed arc J about u_P is convex and lies in P. Its cap conv(J) is thus contained in P; it lies on the parent interior side of every edge along J because that edge supports its own sector, with the same interior side as the parent on that arc.

Suppose a nonstraight returned interval were paired in the same placement. The finite return isometry maps its whole closure J to its partner J'. By R09's side-parity lemma, the transported interior side on a straight subsegment is the OPPOSITE of the terminal parent interior side for a same-placement return. Choose a subsegment of J for which the nonstraight cap has a point strictly on its sector interior side; such a subsegment exists because a nonstraight arc has positive-area hull and contains a nondegenerate edge. Its image lies strictly on the transported side. But the cap of J' is the isometric image of the original hull, and the sector of J' is convex on the terminal parent's interior side. Contradiction. Thus every nonstraight pair is a cross-placement pair. This reasoning needs convexity only of the individual two sectors, not of the entire parents. Straight intervals contribute no positive-area cap.

Remove all paired nondegenerate caps. They are at most C in number of pairs, congruent in the two placements, and disjoint in each placement by the fan-sector separation. The residual core P_c has as boundary the polygonal chain obtained by replacing each refined arc with its endpoint chord. Its exact region is the union of the triangles from u_P to these chords. To see this, each convex sector is partitioned by its chord into its triangle and the convex cap; the sectors partition the parent. The chords themselves form a simple polygonal boundary: their angular intervals about u_P are consecutive, strictly positive and at most pi/2; each chord avoids u_P and intersects each intermediate ray once. The finite positive radial profile gives a simple closed polygonal curve. Its interior contains a disk of positive radius around u_P, since every chord line has positive distance from u_P on the interior side. Thus the core has positive area, not merely a closed collection of residual segments. Its genuine vertex count is at most the number of refined cuts.

### 4.4 Retaining a kernel segment and controlling core width

For each chord from x to y of the core boundary, the positively oriented angular interval about v_P also has span in (0,pi), by the cuts in §4.2. Therefore

    det(x-v_P,y-v_P)>0.

So v_P lies strictly to the left of every oriented core chord. The same holds for u_P. By the strict kernel criterion of §4.1, both u_P,v_P are strict kernel points of P_c. Their distance remains d_P. This conclusion is not obtained by assuming that the entire old kernel survives; it follows from the additional angular cuts as seen from the second endpoint.

The two cores have equal area A>0, since the original parents had equal area and all nondegenerate removed caps were paired by isometries. Their total genuine vertex count is at most M. Each lies inside its original parent, so its diameter is at most that parent's diameter. Its surviving strict kernel segment supplies the transverse-width condition needed in §2.1: if h_+,h_- are the extreme heights on each side of that segment, the two triangles from the segment to the extreme points lie in the core by kernel visibility, with disjoint interiors. Hence h_++h_-<=2A/d_P even for the nonconvex core.

Put L=max(D(S),D(T)), using the ORIGINAL parent diameters. The parent diameter budget from R10 remains valid for nonconvex parents and arbitrary original Jordan boundaries. Thus

    L/d_S+L/d_T <= (1/eta)(L/D(S)+L/D(T))
                  <= (k+1)/eta.

In particular we do not need to retain both original diameter endpoints in these nonconvex cores; the surviving kernel segments are the reference scales instead.

Theorem 2.2 now gives a polygonal dissection of the equal-area cores with at most (324/eta)(k+1) M ln(4M) pieces. The fan triangles are defined from a strict kernel point on the surviving segment, and the rectangle conversion/overlap construction applies without any convexity of the whole cores. All intermediate and final pieces are convex polygons. Adding back the C matched caps gives exact closed covers of the original nonconvex parents.

**Theorem 4.1 (LONG-KERNEL-CORE).** Under §4.2's hypotheses,

    d_poly(S,T) <= C+(324/eta)(k+1) M ln(4M),
    C=4(k-1)+R+16,  M=12(k-1)+2R+32.

The bound depends on k, reflex count R and the lower relative kernel-length parameter eta, not on the total vertex count, exterior arc lengths, or the original internal boundary complexity. For fixed R and eta it is O(k^2 log k). It covers arbitrary original motion centers and determinants, so is not an application of KERNEL-FAN. It permits arbitrarily many convex boundary vertices. When a minimum witness of count k exists, the bound applies with that k. We have not proved that R or eta is controlled by k alone.

For example a star-shaped polygon with only a few inward notches and a kernel of positive relative length can have arbitrarily many convex vertices on its outer chains, without changing the stated count parameters. The proof does not require any compatibility between the kernel segments and the original individual isometries.

### 4.5 Why the proof does not cover arbitrary simple parents

The two surviving segment hypotheses are significant. Without kernel visibility, a radial sector may not be inside the parent and its fan may overlap itself or other sectors. Without marking reflex vertices or finding an alternative cap cancellation, a returned nonstraight arc can have a hull crossing the exterior of a nonconvex parent; it may even return within the same placement. Without a lower relative kernel length the bound above can diverge. These are genuine restrictions on the present argument, not inferred necessary conditions for a general upper bound.

R10's THIN-ARM CONTROL already shows that equal area, bounded vertex count and bounded diameter ratio alone do not suffice for arbitrary nonconvex cores; its original Jordan count also grows. The new theorem retains more geometric information: it uses a long reference segment in the actual kernel of each core and controls the transverse width relative to the CORE area, no matter how small that area is. We do not assume the original Jordan owners restrict to a witness of the cores.

A finite bound for arbitrary nonconvex parents with k=3 remains open in this round. In particular we cannot replace the R and eta dependence of Theorem 4.1 by functions of k, nor prove that every three-piece witness has the needed star-shaped parent geometry. The common-center kernel bound 4k-3 of R10 remains a separate, much stronger count in its own witness class.

## 5. Orthogonal motion forcing with spare pieces

This section deals with the R06 lower-bound direction. It uses the pinned exact IET existence and its five translated Jordan owners, not a new IET construction.

### 5.1 Starting pair and marker realization

In the notation of R06 §2 and R05, take the source rectangle [0,1]x[0,4] and the target four-column histogram with widths w_i and heights 4+e_i in its permuted order, with

    d=Omega w,   e=Omega b,
    Omega = [[0,1,0,1],[-1,0,0,1],[0,0,0,1],[-1,-1,-1,0]],
    v_0=0,  v_i=(d_i,e_i), i=1,...,4.

The original IET graph gives one fixed lower owner and four translated upper caps, all Jordan disks. Their tensor discrepancy is Delta=sum_i w_i tensor e_i !=0. The horizontal shifts d_0,...,d_4 are pairwise distinct by independence of w and the distinct nonzero rows of Omega. Both w,b are positive length vectors with sum one. Uniform scaling in the vertical coordinate by epsilon>0 conjugates the translations to

    v_i^epsilon=(d_i,epsilon e_i)

and keeps the parents orthogonal. The scaled bases are contained in the horizontal band 0<=y<=5epsilon. The fixed owner has accessible bottom boundary, each cap an accessible interval of the top boundary in both placements. This is the R06 construction.

Fix any finite K>=5 and put m=4K-1. In EACH of the five owner groups choose m markers instead of the three of R06. Choose centers p_alpha=(X_alpha,Y_alpha) with X strictly inside the required source strip, 2<Y<3 for the four cap groups, and 0<X<1, -3<Y<-2 for the fixed lower group. The limiting target centers at epsilon=0 are p_alpha+(d_i,0). Impose the same finite generic conditions as R06 §3.1: distinct source x and distinct target x; all triples within each group noncollinear; every source-pair/target-pair center-distance comparison unequal except the identical unordered pair within one group. These are finite nonzero-polynomial exclusions on the independent center variables. For different unordered pairs a squared norm variable occurs only on one side; for the same pair from different groups the difference is a nonconstant affine polynomial because d_i are distinct. Noncollinearity and distinct x are also nonzero-polynomial conditions. Thus all can be imposed in the indicated open product, and one may select rational centers. The R06 wrong-group horizontal exclusions may also be imposed, although the exposed-arc argument below does not need full wrong-owner exclusion.

Choose each marker to be a closed axis-aligned square K_alpha of half-side r>0 centered at p_alpha, with its target square translated by v_i^epsilon. Attach it to its intended base boundary interval by a thin vertical rectangular stem of half-width a<r, as in R06. The upper cap stems attach at the bottom middle of the square, the fixed group's stems at the top middle. The entire attachment is within [X_alpha-r,X_alpha+r] in x, and the two vertical boundary lines x=X_alpha+-r meet it exactly in the corresponding full vertical sides of the square, because a<r. Its target counterpart has exactly the same properties in translated coordinates.

The parameter choices in R06 work for any finite marker list: choose small r after all centers, using their strictly positive distance and x gaps and the finite noncollinear triple estimates; then choose small positive epsilon so the target distance margins persist, and finally small positive a so the stems are narrow. In particular require:
- distinct centers and all forbidden pair-distance gaps >4sqrt(2)r in both actual configurations;
- square/stem footprints pairwise disjoint, with horizontal gaps between different stem strips greater than 2sqrt(2)r;
- for all possible matching triples in a group, the standard NEAR estimate from R06 (subtract two independent center differences) gives linear error <1/4, and the image of a matched square's exposed arc lies in a neighborhood of its correct target square that misses every other attachment and the base. This is obtained uniformly over the finitely many triples by taking r sufficiently small, using center x gaps and the fixed vertical separation from the thin base;
- epsilon and a small enough for the thin-cross lemma below.

All choices are strict finite inequalities, with r chosen before epsilon and a. The target x gaps do not change with epsilon; the vertical centers shift continuously. Thus no circular dependency occurs. Gluing the square-and-stem attachments along disjoint proper boundary intervals gives orthogonal simple parents and exactly five Jordan disks in the original witness. All target attachments are their prescribed translates, so the equal-area property and nonzero tensor discrepancy are unchanged. The latter follows from orthogonal tensor additivity, since every added orthogonal polygon occurs on both sides by translation. The R05 STAIR-12 construction, scaled as in R06 and with all 5m attachments separate, gives an explicit finite polygonal upper bound 12+5m.

### 5.2 A square exposure cannot hide in a thin cross

Let J_alpha be the exposed boundary arc of a marker square, obtained by removing only the relative interior of its stem-mouth segment. It contains three entire square sides: both vertical sides and its outer horizontal side. Its convex hull is the square. Distinct exposed arcs are disjoint compact subsets of the parent exterior.

We use the following elementary compactness lemma, stated at a fixed normalized scale to make the parameter order precise.

**Lemma 5.1 (THIN-CROSS).** There exists delta_0>0 such that no isometric image of three full consecutive sides of the half-side-one square is contained in the union of a horizontal strip of width at most delta_0 and a vertical strip of width at most delta_0, regardless of strip locations or the orientation and translation of the square.

Proof. Otherwise for each integer n choose a containment with both widths <=1/n. Translate coordinates so the square image center is zero. Its orthogonal linear maps lie in the compact orthogonal group, so a subsequence converges. The two strip midline offsets, if bounded, have convergent subsequences; if unbounded they miss the compact square neighborhood eventually and can be discarded. Passing to a common subsequence, the limiting three full sides lie in the union of at most two lines, one horizontal and one vertical. More explicitly any point of the fixed three-side set maps continuously under the convergent matrices, and its distance to the union of the surviving lines tends to zero; the limiting union is closed. A nondegenerate line segment contained in a union of two lines must be contained in one of them. But the three sides have three distinct supporting lines, impossible. QED.

By similarity the assertion at half-side r holds for strip widths <=delta_0 r. The compactness proof gives existence of a strictly positive constant; an explicit value is unnecessary for the construction.

Make 5epsilon and 2a less than delta_0 r. If an isometry g sends a whole exposed arc J_alpha into the target parent but its full image square misses ALL target squares, the arc is contained in the base band together with vertical stems. Its diameter is 2sqrt(2)r, so it cannot meet two different stem strips by the stipulated horizontal gaps. Consequently it is contained in a horizontal band of width 5epsilon and at most one vertical strip of width 2a. If no stem is met, add any vertical strip to use the same assertion. This contradicts THIN-CROSS. Thus gK_alpha must geometrically meet some target square. This is the orthogonal counterpart of the R10 exposed-corner argument, even though the scaled rectangular base has horizontal length one rather than very small diameter.

### 5.3 Three exposed matches force an exact translation

Consider ANY Jordan witness with j<=K pieces. Include the exterior disk in each placement. By the R01 planar incidence bound, the number of physical source multi-sites is at most 2j-2 (zero for one piece). A multi-site can hit at most one exposed arc, since those arcs are pairwise disjoint. Consequently in each group at least

    m-(2K-2)=2K+1

exposed arcs contain no physical multi-site at all. The ordinary-neighbor fact implies that each such connected arc lies wholly on the boundary of a single real owner: the unique real neighbor of the exterior is locally constant away from multi-sites, and the arc is connected. Closedness includes its endpoints. Its actual image lies in the target parent, so §5.2 gives a geometric square match. Pigeonhole among at most K actual pieces: one actual owner contains at least three such arcs of the group.

As in R06, one isometry cannot match a source square to two target squares, or vice versa, by the separation >4sqrt(2)r. A geometric match gives center distance error <=2sqrt(2)r. Two matches therefore give a source-pair/target-pair distance comparison within 4sqrt(2)r, which by the strict margins must use the identical unordered pair within a single group. For the three matches their individual labels consequently coincide. The actual isometry g has three corresponding center matches, so subtracting the errors along two independent fixed center differences gives the R06 NEAR bounds

    ||linear(g)-I|| <= C_1 r,
    ||g(z)-(z+v_i^epsilon)|| <= C_2 r

on a fixed bounded disk containing the markers. The constants depend on the chosen finite tuple, not on r, epsilon or the particular competitor, and the prescribed target translation cancels in the differences. We already chose the margins so that the linear bound is <1/4 and the full image of each matched exposed arc is contained in the correct target attachment: it lies in the isolated neighborhood of the corresponding center and is known to lie in the target parent.

Compose with the inverse of the prescribed translation and write h=g-v_i^epsilon. For a matched label, hJ_alpha is contained in its original attachment E_alpha. Since conv(J_alpha)=K_alpha, its projection on the horizontal axis has the same width as the projected square. The linear part of h is near identity and orthogonal, hence direct (an indirect orthogonal map has eigenvalue -1). Its rotation angle phi can be chosen with |phi|<pi/2. Containment in the width-2r vertical strip gives

    2r(|cos phi|+|sin phi|)<=2r.

Thus phi=0 exactly. Horizontal displacement is zero as well because the full projected interval of the exposed arc has width 2r and fits into the identical horizontal interval of the attachment.

Now h is a vertical translation. The two full vertical sides of the square belong to J_alpha. Each is of length 2r and lies on one of the two extremal vertical lines of the attachment. The intersection of either line with E_alpha is EXACTLY the corresponding original side of length 2r (the stem is strictly narrower). Therefore the translated full side of length 2r must coincide with that side, forcing the vertical displacement to vanish. This argument works for the downward as well as the upward attachments, and it uses forward containment of the exposed boundary ONLY. In particular there is no need to force the full square interior, or to assume that the corresponding target arc is owned by the same piece. It is stronger than the two-way extreme-coordinate argument of the original saturated R06 construction.

**Theorem 5.2 (ORTHOGONAL-EXPOSED-FORCE).** For each finite K>=5, the orthogonal tagged parents just constructed have a five-piece Jordan witness, and every Jordan witness with <=K pieces contains all five prescribed translations as actual individual maps. The proof allows arbitrary additional maps, including rotations, reflections and glides, and never assumes that all actual motions are translations.

Since the prescribed five maps are distinct, d_J=5. At count five the actual list is exactly the prescribed list. The R06 line-simple synchronization/tensor contradiction then excludes five polygonal pieces, giving

    5=d_J < d_poly <= 12+5m.

The numerical lower bound remains six. We have not strengthened the lower bound of the ORIGINAL R06 fifteen-marker pair: this is an enlarged family depending on K. For K=6, the result reduces a possible six-polygon competitor to five known actual translations plus one completely unrestricted isometry (including a possible repetition). The next section addresses the spare-translation subcase.

## 6. TENSOR-DEFECT: line-orbit potentials and the one-spare test

### 6.1 Quotient tensor invariant for any translation group

Write T=R tensor_Q R. For plane vectors a,b use the alternating rational-bilinear form

    B(a,b)=a_x tensor b_y - b_x tensor a_y.

For an oriented polygonal vertex list the tensor area of R06 is (1/2)sum B(x_i,x_(i+1)). Subdivision of an axis-parallel edge does not alter that sum, but arbitrary oblique subdivision may do so. In this section let H be ANY rational vector subspace of R^2; the actual finite list of translations need only lie in H. Define the rational subspace

    K(H)=span_Q {B(a,b): a,b in H, a,b lie on the same real line through zero}.

Zero vectors can be included, contributing zero. For horizontal or vertical pairs the form is already zero. Let [B] denote the image of B in the quotient rational vector space T/K(H).

We construct an additive directed-segment function E(x,y) with values in this quotient, satisfying

    E(x,y)+E(y,z)=E(x,z)        if x,y,z collinear,
    E(y,x)=-E(x,y),
    E(x+t,y+t)=E(x,y)+(1/2)[B(t,y-x)]   for t in H.  (EDGE)

Here E(x,x)=0. The function need not be continuous in endpoint coordinates. Only finite sums and exact additivity will be used. On horizontal and vertical segments define it by (1/2)[B(x,y)]; the three properties hold since B of collinear axis vectors is zero.

For any fixed unoriented oblique direction ell, consider the orbits of parallel affine lines under translations by H. Choose a representative line L0 for each such orbit. Let H_ell=H intersect ell, the subgroup preserving that line. On the points of L0 choose one representative p for each coset under H_ell. Define a potential psi on L0 by

    psi(p+h)=(1/2)[B(h,p)],  h in H_ell.

The representation relative to the chosen point representative is unique. For any z in L0 and h in H_ell we then have

    psi(z+h)-psi(z)=(1/2)[B(h,z)].

Indeed write z=p+h0; the difference of the two defining values is (1/2)[B(h,p)], and [B(h,h0)]=0 because h,h0 lie on the same real line and belong to H. This is exactly why the quotient K(H) is sufficient even if H_ell is dense in that line.

For a line L=L0+t, t in H, put, for x,y in L0,

    E(x+t,y+t)=psi(y)-psi(x)+(1/2)[B(t,y-x)].

This is independent of the choice of t carrying L0 to L. If t is replaced by t+h, h in H_ell, replace x,y by x-h,y-h. The potential difference changes by -(1/2)[B(h,y-x)], and the added term changes by the opposite amount. This proves well-definedness. Additivity on each line is immediate from the potential difference and linearity in y-x; the translation law follows by replacing t by t+t' for t' in H. Antisymmetry is immediate as well. This completes (EDGE) for all directions, including reversal along the same line.

For any simple polygon P define I(P) as the sum of E over its positively oriented edges. This is invariant under all translations in H, since the translation terms in (EDGE) telescope around the closed boundary. It is unchanged by finite collinear subdivisions and is additive over any finite polygonal partition: split all physical edge intersections and shared edge endpoints, and cancel the equal/opposite interior subsegments. The interior angles and connectedness of the pieces do not otherwise enter this cancellation. On an orthogonal parent I(P) equals the class of its tensor area D(P), because E agrees with (1/2)[B(x,y)] on each axis edge.

**Theorem 6.1 (TENSOR-DEFECT).** For any finite polygonal translation dissection of orthogonal simple polygons S,T with all actual translations in H,

    D(T)-D(S) belongs to K(H).

Proof. Sum I over the source pieces and their translated images, use translation invariance and finite polygonal additivity, then use the orthogonal parent formula. QED.

This proof requires no finite synchronization of the oblique edges and no topological statements about infinite line orbits. It is an obstruction only for translation witnesses. It subsumes the zero-defect consequence of the R06 line-simple argument: if every oblique collinear pair in H is rationally dependent, then all its generators B(a,b) vanish and K(H)=0. No assertion about nonpolygonal pieces is made.

### 6.2 Arithmetic specialization and old rank-four space

For the rest of this section choose the R06 §5.3 FULL-AVOID specialization, which is a permitted choice of IET parameters independently of the exact R05 recursive instance. Thus w,b are positive rationally independent length vectors with sum one, and

    w^T C b !=0 for all C in Mat_4(Q) outside Q Omega,
    w^T Omega b=0.

Use the vertical scale epsilon of the marker construction, and write beta=epsilon b. Multiplication by a nonzero real scalar preserves these rational bilinear avoidance relations. Define

    W=span_Q{w_i}, Y=span_Q{beta_i},
    u_i=(w_i,beta_i),
    V=span_Q{u_1,u_2,u_3,u_4}.

The rational span of the old five translations is exactly V, since the four translated cap vectors are the combinations with rows of the invertible integer matrix Omega. Both projections of V onto W and Y are injective rational-linear maps. The tensor discrepancy of the augmented parents is

    Delta = sum_ij Omega_ij w_i tensor beta_j
          = sum_(i<j) Omega_ij B(u_i,u_j) != 0,         (DELTA)

and lies in W tensor_Q Y, viewed as an injectively included subspace of T. The ordinary area discrepancy is zero, i.e. w^T Omega beta=0.

We recall the FULL-AVOID consequence for the larger product W x Y. On an oblique real line, any two nonzero vectors in W x Y that are collinear must be rationally dependent. Indeed write their coordinate pairs using rational coefficient rows q,r and q',r' in the w,beta bases. If the x coefficient rows are rationally dependent, actual x coordinates are nonzero on an oblique line, and collinearity forces the same rational ratio in y; hence the full vectors are rationally dependent. Otherwise q,q' are independent, and similarly r,r' are independent. Their determinant-zero relation is

    w^T (q r'^T-q' r^T) beta=0,

with a nonzero rank-two rational matrix. It cannot be a nonzero multiple of the rank-four Omega, contradicting FULL-AVOID. This establishes the assertion. In particular V meets every oblique line through zero in a rational vector space of dimension at most one.

### 6.3 Necessary exceptional directions for one spare translation

Suppose a polygonal competitor with at most six pieces exists for the enlarged parents with K>=6, and suppose its one possible extra map is a TRANSLATION by t. The old five maps occur by Theorem 5.2. Thus its actual translations lie in

    H=V+Q t.

If t in W x Y, the FULL-AVOID consequence shows that K(H)=0, including on the coordinate axes where B vanishes automatically. Theorem 6.1 contradicts DELTA. Hence any such extra translation must be outside W x Y; in particular it is outside V.

Call an oblique real line through zero exceptional if dim_Q(H intersect ell)>=2. Since H/V has dimension one and V intersects such a line in dimension at most one, every exceptional line has exactly rank two and V intersects it in rank one. Choose a nonzero generator v_ell of V intersect ell, and choose a_ell in V such that t+a_ell lies on ell (scale the coefficient of t to one in a vector outside V). Then the tensor defects from that line span the at most one-dimensional subspace generated by

    B(v_ell,t+a_ell).

All nonexceptional oblique lines and both axes contribute zero. Thus K(H) is the rational span of those exceptional-line tensors, whether the set of exceptional directions is finite or infinite. Every element of this span is a FINITE rational combination.

Assume Delta belongs to K(H), as required by Theorem 6.1, so

    Delta=sum_ell c_ell B(v_ell,t+a_ell),  c_ell in Q

over finitely many distinct exceptional lines. If t_y not in Y, project the second factor of T onto R/Y. Since Delta belongs to W tensor Y and a_ell,v_ell in V, the equation becomes

    (sum_ell c_ell (v_ell)_x) tensor [t_y] = 0.

The second tensor factor is nonzero; over Q this implies the first factor is zero (apply a rational linear functional taking [t_y] to 1). Injectivity of the x projection on V gives

    sum_ell c_ell v_ell=0.                             (DEP)

If instead t_x not in W, use projection of the first factor onto R/W and injectivity of the y projection to obtain the same conclusion. At least one case holds because t is outside W x Y.

No single nonzero v_ell can satisfy (DEP) with nonzero coefficient. Any two v_ell from distinct real line directions are linearly independent over R and hence over Q, so two directions also cannot suffice. We have proved:

**Theorem 6.2 (ONE-SPARE-TEST).** A polygonal translation witness with the five forced old translations and just one extra translation must use an extra vector outside W x Y, whose rational extension H has at least three distinct exceptional oblique line directions. In any finite expression of the nonzero discrepancy via these directions as above, their old directions satisfy the nontrivial rational relation (DEP). In particular any extension with at most two such directions still cannot yield a polygonal witness.

This is an exact necessary condition that goes beyond simply requiring failure of line-discreteness. It does not prove that an extra translation meeting these conditions exists as an actual dissection motion. It does not apply to an extra rotation, reflection, or glide.

### 6.4 A single vector can neutralize this tensor invariant

It is tempting to hope that FULL-AVOID prohibits the configuration of three exceptional directions required above. It does not. We give an explicit algebraic counterexample to that hoped-for inference, using the actual Omega of R06.

By the displayed entries of Omega,

    Delta=B(u_1,u_2+u_4)+B(u_2+u_3,u_4).

Set

    v_1=u_1,       a_1=u_2+u_4,
    v_2=u_2+u_3,   a_2=u_4.

These v_1,v_2 are rationally independent vectors in V with nonzero x and y coordinates. They are linearly independent over R by FULL-AVOID; otherwise they would be a rationally dependent oblique collinear pair. There is a unique real vector t solving the two real linear equations

    det(v_1,t+a_1)=0,
    det(v_2,t+a_2)=0.                                (SOLVE)

Indeed the coefficient linear forms in t are independent, because v_1,v_2 are not parallel. Since the ordinary real determinant image of B(v_1,a_1)+B(v_2,a_2)=Delta is zero by the equal-area relation,

    det(v_1+v_2,t)=
       -det(v_1,a_1)-det(v_2,a_2)=0.

In the rational extension H=V+Qt the three tensors

    B(v_1,t+a_1), B(v_2,t+a_2), B(v_1+v_2,t)

are therefore in K(H), being formed by collinear pairs in H. Their linear combination is exactly

    B(v_1,t+a_1)+B(v_2,t+a_2)-B(v_1+v_2,t)=Delta.

If t were in W x Y, FULL-AVOID would make every one of those collinear-pair tensors zero (axis pairs also have zero B), contradicting Delta!=0. Hence t is outside W x Y and V. Each of the three collinear pairs consists of rationally independent vectors: its second vector has coefficient one on t modulo V, and its first vector is a nonzero vector of V. Their real directions are distinct (v_1,v_2,v_1+v_2), and are oblique because w,beta are positive and the chosen coefficients of these directions are nonnegative, nonzero. Thus these are three exceptional lines, with precisely the dependence of their old direction vectors needed in §6.3.

**Proposition 6.3 (DEFECT-NEUTRALIZATION).** A one-generator extension H of the old rank-four space for the FULL-AVOID IET can already satisfy the necessary condition Delta in K(H). The vector is given by the real two-by-two system (SOLVE).

This is only an algebraic neutralization of the tensor-quotient invariant. It does not give a six-piece polygonal dissection, or establish that K(H) is the complete set of obstructions. Its purpose is to delimit the invariant: the old nonzero tensor discrepancy and generic rank-four arithmetic by themselves cannot exclude every possible spare translation using Theorem 6.1. Any proof of the desired seven-piece lower bound must control more than this quotient (for example actual support, legal contact paths, or the placement and connectivity of the additional piece).

### 6.5 Additional diagonal-motion observation

For completeness the same FULL-AVOID tagged parents cannot have a finite polygonal witness ALL of whose actual maps are of the form

    (x,y) -> (s x+t_x, r y+t_y),
    s,r in {+1,-1}, t_x in W, t_y in Y.

This follows by the R06 §2,§5.3 finite-synchronization argument, without restricting the total count. Take the finitely generated additive module of the actual coordinate shifts in W and Y, closed under both sign changes. Its intersection with every oblique line is discrete: its rational rank there is at most one by FULL-AVOID, and a subgroup of a finitely generated free abelian group of rank at most one is cyclic (or zero). The relative linear group has at most four elements and a finite direction orbit for each edge direction. Propagation of oblique edge marks lies in finitely many translated cosets of that discrete-on-oblique-lines module, allowing a finite simultaneous oblique subdivision just as in R06. Axis subdivisions do not change D. Diagonal signs multiply B by sr; reorienting the transformed polygon positively multiplies by the determinant sr a second time, so the tensor area after synchronized subdivision is invariant. Internal segments cancel and the parent discrepancy would be zero, contradiction. This excludes extra diagonal maps with projected shifts in the old product. Axis swaps and genuinely general rotations, as well as shifts outside that product, are not covered by this argument.

## 7. Quantitative status after Round 11

The established general lower theory is unchanged:

    G(1)=1, G(2)=2,
    G(k)>=floor(4k/3) for k>=3.

R08 supplies the exact examples and unbounded additive difference. The new work does not improve their unrestricted ratio 4/3. The upper theory has been improved in two directions:

- ALL convex parents: G_conv(k)<=4k+324(k+1)(12k-4) ln(48k-16), hence O(k^2 log k), with G_conv(3)<=201236. This applies to arbitrary original relative isometries. Neither the exact G_conv(3) nor a quadratic or uniform linear ratio bound has been proved.
- Nonconvex strict-kernel parents with bounded reflex count and a controlled relative kernel-segment length: Theorem 4.1 gives an explicit bound independent of total vertex count. It is valid even without a common fixed point of the actual motion group. R10's common-center KERNEL-FAN bound remains valid with its own hypotheses.

The general G(3) question is still open. A path toward a more general upper bound would need to handle nonconvex exterior-return arcs without a bounded reflex-cut budget, or obtain a different residual partition with controlled local lengths and thicknesses even when the kernels are empty or very small. The present nonconvex theorem uses R and eta as extra parameters; it does not claim those parameters are bounded by the Jordan count.

The orthogonal lower-bound direction now has exact forcing of the old five actual translations even above saturation and a tensor-quotient invariant that survives infinite oblique subdivisions. For one spare translation the invariant requires several exceptional directions with dependent old vectors, but the explicit neutralization system shows that such directions are not arithmetically impossible. It therefore does not settle six-piece polygonal competitors, and we have not ruled out arbitrary spare rotations/reflections. The original R06 pair's numerical bounds are not changed in this round.

Proof and verification status: the new upper theorems use the pinned R09/R10 exterior-return results, elementary strict-kernel geometry, finite convex polygonal dissections, exact integral estimates and finite cyclic layer averaging. No regularity or area-additivity assumption on the original Jordan boundaries is introduced. The lower-direction construction uses the pinned R06 FULL-AVOID/IET premise and finite generic inequalities; the quotient invariant and two-by-two neutralization are direct algebraic proofs. No external theorem beyond the fixed inputs and elementary geometry is required. No independent refereeing or Lean formalization has been performed. The proposed diameter-half two-endpoint fan was not used because the noncrossing triangulation step was not established. Only ROUND-11.md is added to the requested research branch; other branches and Context are not modified.
