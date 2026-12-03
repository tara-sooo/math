# β — round 1: half-weight indicators and radial boundary rigidity

2026-12-04 JST. Independent measure/analysis research under [the pinned round-1 plan](https://github.com/tara-sooo/math/blob/64ad78594d49b3e69d501db60c38a13a83f3ead5/research/dudeney-curved/README.md).

## Summary and scope

The following are paper proofs, not Lean formalizations. All three principal results hold for **arbitrary Jordan disks**, including positive planar measure boundaries.

* BETA1: a canonical equivariant half-weight indicator gives exact a.e. partition identities in both placements. In particular area equality follows even if square size is not fixed in advance.
* BETA2: exclude every relative motion group with a common fixed point (arbitrary rotations/reflections about it, including dense rotation groups); also exclude all-translation relative motions and, more generally, any group preserving an oriented linear coordinate. The radial proof is not restricted to a center inside either target.
* BETA3: for properly discontinuous finite-linear-part affine groups, recover the spatial odd normal invariant of D23–26 **on the targets** without any regularity of piece boundaries; recover the triangle-corner orbit congruence without any polygonal corner matching graph. This establishes two previously missing hypotheses in the curved version of the D half-turn route, but does not transfer its coefficient-field obstruction F10.

We use ordinary two-dimensional Lebesgue measure, denoted |.|; H^1 denotes length. T is the closed equilateral triangle of side 2, h=sqrt(3)=|T|; S is a closed square of side a=sqrt(h). The general square side b>0 is considered in BETA1. A piece P is the closure of the bounded component of the complement of a Jordan curve. The Jordan–Schoenflies theorem identifies P with a closed topological disk and its interior with the open disk. A cover has disjoint interiors, not necessarily disjoint closed sets. Normalize by a global target isometry so g1=id and write G=<g2,g3> (or fewer generators). No regularity assumption on the cuts occurs in BETA1–3.

## BETA0. Corner ownership

For equal areas, diam(T)=2 and diam(S)=sqrt(2)a<2, since their fourth powers are 16 and 12. Every P_i is contained in an isometric copy of S, hence contains at most one T vertex. Covering the three vertices needs at least three pieces. With exactly three pieces, each vertex is contained in exactly one P_i: otherwise the total number of vertex-piece incidences exceeds three. Closedness and finiteness give a positive distance from the vertex to all other pieces, so its entire T-relative neighborhood is in the owning piece. For variable side apply BETA1 first to obtain a.

## BETA1. An additive half-weight indicator for wild boundaries

### BETA1.1. Triple contacts are finite

For any three distinct Jordan disks P,Q,R with pairwise disjoint interiors, their triple intersection contains at most two distinct points.

Proof. If x is in P cap Q and x is in int(P), the density of int(Q) in Q gives a point of int(Q) in the open neighborhood int(P), contrary to disjoint interiors. Thus every common point belongs to both boundaries. Suppose three distinct x_1,x_2,x_3 belong to all three disks. For each disk, choose a homeomorphism from the closed unit disk onto it by Jordan–Schoenflies. Map the three radial segments from the origin to the preimages of x_1,x_2,x_3. They are three embedded arcs from an interior hub to the three boundary points, with all their nonendpoint parts in the open disk, disjoint except at their hub. Arcs belonging to distinct disks have disjoint interiors and cannot hit any of the other disk's endpoints except at their designated common endpoint (all endpoints are outside all three interiors). Their union would give an embedded K_{3,3} in the plane, impossible. For completeness, an embedding of this connected simple bipartite graph would have V=6,E=9,F=5 by Euler; every face boundary has length at least 4 (no bridges and no odd cycles), whence 18=2E>=4F=20. Contradiction.

For any finite number k of Jordan disks the set of points of multiplicity at least three therefore has cardinal at most 2 binom(k,3). This bound is sufficient; we do not claim it is sharp. The argument is local to each placement and independent of all isometries.

### BETA1.2. Exact a.e. identities

Define the canonical intrinsic function

    f_P = (1_P + 1_int(P))/2
        = 1 on int(P), 1/2 on boundary(P), 0 elsewhere.

It is bounded, measurable, compactly supported, and f_{gP}(x)=f_P(g^{-1}x) for every plane isometry, including reflections and glides.

Let a closed polygon K be covered by finitely many Jordan disks with disjoint interiors. At any x in int(K), an interior point of a piece belongs to no other closed piece by the preceding argument. If x is not in any piece interior, then x is a boundary point of at least one piece. It cannot belong to exactly one: all other pieces are closed and finite in number, so a small open ball about x in int(K) would avoid them, and cover would place the ball in that one piece, making x an interior point. Thus x belongs to at least two boundaries. Except at the finite triple-contact set it belongs to exactly two. In both cases the sum of the f_P values is 1. Outside K the sum is zero. The polygon boundary is null, and so is the finite exceptional set. Consequently

    1_K = sum_i f_{P_i}       a.e.                         (1)

This proof does not assert that boundary(P_i) has zero area. In particular it handles an Osgood-type positive-area interface by splitting its area equally between its two owners. No measurable selection of one owner, simultaneous matching of boundary points, rectifiability or finite perimeter is necessary. The exceptional sets of each placement separately are null; a finite union of their isometric preimages is also null.

For T and S, set U_g f=f∘g^{-1}. Applying (1) in both placements,

    1_T = sum_i f_i,       1_S = sum_i U_{g_i}f_i          (2)
    |T| = sum_i (|int(P_i)|+|P_i|)/2 = |S|.              (3)

Thus even a variable positive square side is forced to be a=3^(1/4). BETA0 then applies. This argument works for any finite number of pieces and any null-boundary targets which are closures of their interiors (the ball argument applies at their interior points).

The two unweighted indicators have distinct exact defect identities. Write B_i=boundary(P_i), B=union_i B_i. Outside the same null exceptional set,

    sum_i 1_{P_i} = 1_K + 1_{B cap int(K)},
    sum_i 1_int(P_i) = 1_K - 1_{B cap int(K)}.

In particular the separate closed-set and open-set partitions generally cannot be treated as a.e. partitions. For the two placements the total interface areas agree by isometry and (3), since |B cap int(K)|=(1/2)sum_i |B_i|; this does not force that common area to vanish.

An immediate general principle: for any locally integrable test w bounded on the relevant compact supports, invariant under the relative group (w∘g_i=w a.e.), (2) implies integral_T w=integral_S w. Also

    1_T-1_S = sum_i (I-U_{g_i})f_i
    D1_T = sum_i Df_i,     D1_S = sum_i D(U_{g_i}f_i)

as distributions. For a vector test field phi smooth and compactly supported, <Df,phi>=-integral f div(phi). If g(x)=Lx+t, the orientation-safe identity is

    <D(U_g f),phi> = <Df,L^T phi∘g>.

It follows by change of variables and div(L^T phi(g(x)))=div(phi)(g(x)). In the finite-measure case this means D(U_g f)=L g_* Df; there is no extra det(L). The sign of an oriented tangent under a reflection is different: for CCW tangent J nu, J L=det(L)L J. Confusing the two transformations would invalidate odd-normal cancellation. For arbitrary f_P no assertion that Df_P is a Radon measure is made.

## BETA2. Motion-class exclusions without cut regularity

### BETA2.1. Radial rigidity for polygons with incommensurate uniform side lengths

Theorem. Let K,H be nondegenerate bounded convex polygons, all edges of K having length l>0 and all edges of H length m>0, with l/m irrational. For any point c in the plane, the two measures obtained by pushing planar area on K,H forward by x↦|x-c| are different.

Proof. Translate coordinates by -c, write r=|x|, and suppose the radial measures equal. For any smooth compactly supported function phi on (0,infinity), the vector field F(x)=x phi(r) is smooth on the whole plane (zero near the origin), with divergence 2phi(r)+r phi'(r). By the divergence theorem for the two polygons and the assumed equality of radial area measures,

    sum_{E edge of K} d_E integral_E phi(r) ds
      = sum_{E edge of H} d_E integral_E phi(r) ds,       (4)

where d_E=x·nu_E is the signed distance of the supporting line from the origin, nu_E the outward unit normal. In particular d_E may be negative or zero; the origin need not be in either polygon. Edges with d_E=0 contribute zero.

Set d=|d_E|>0. Parametrize the supporting line by x=d_E nu_E+t tau_E for a unit tangent tau_E, with t in the closed finite interval [p_E,q_E] parametrizing the edge (choose the sign of tau_E and order p_E<q_E). Then r=sqrt(d²+t²). For r>d define

    N_E(r)= number of t in (p_E,q_E) with t²=r²-d²,

and set N_E(r)=0 for r<d; the values at the finitely many breakpoints are immaterial. N_E belongs to {0,1,2}, is piecewise constant, and has bounded support. Changing variables on the positive and negative t intervals gives

    integral_E phi(r) ds
      = integral_d^infinity phi(r) N_E(r) r/sqrt(r²-d²) dr.   (5)

The possible singularity at d is integrable; no atoms occur (a circle intersects a straight line in at most two points). In particular the same integral with phi=1 equals the full edge length.

Let D be the finite set of positive |d_E| occurring in either polygon, and define for each d in D the integer-valued step functions

    A_K(d,r)=sum_{E in K: |d_E|=d} sign(d_E) N_E(r),
    A_H(d,r)=sum_{E in H: |d_E|=d} sign(d_E) N_E(r).

Equations (4)–(5) imply, as a locally integrable function of r>0,

    sum_{d in D, d<r} d [A_K(d,r)-A_H(d,r)] r/sqrt(r²-d²)=0 a.e.   (6)

Partition the positive real axis at all positive d and all endpoint radii of all edges. On any resulting nonempty open interval I the active distances d<r and all their A functions are constant. Each summand is analytic there, so equality holds identically on I.

**Independence lemma.** For distinct nonnegative d_1,...,d_n, functions r/sqrt(r²-d_j²) are linearly independent on any nonempty open interval in (max_j d_j,infinity). Indeed any real linear combination vanishing there vanishes on that full connected interval by the real analytic identity theorem. At infinity their convergent power series are

    (1-d_j²/r²)^(-1/2)
       = sum_{k>=0} binom(2k,k) d_j^(2k)/(4^k r^(2k)).

Comparing coefficients k=0,...,n-1 yields a Vandermonde system with distinct nodes d_j². Its determinant is nonzero, so all coefficients vanish. The n=0 case is vacuous.

Applying this lemma to (6) on each I (every active d is strictly below I) shows A_K(d,r)=A_H(d,r) for a.e. r, for every d>0. Inactive distances contribute zero by definition. Integrate each equality separately against r/sqrt(r²-d²) on (d,infinity). By (5),

    l n_K(d)=m n_H(d),                                  (7)

where n_K(d)=# edges of K with d_E=d minus # with d_E=-d, and likewise n_H(d). These are integers, so irrationality forces both zero for every d>0. But applying the divergence theorem to x on K gives

    2|K| = sum_{E in K} d_E length(E)
         = l sum_{d in D} d n_K(d) = 0,

contradicting nondegenerate area. QED.

No genericity is used: coincident line distances, feet outside edges, feet at endpoints, center on an edge or vertex, coincidences of endpoint radii, and cancellation of oppositely signed edges at the same distance are all included. The independence is of analytic functions on a radius interval, not of arbitrary boundary derivatives. The signed sums (7) are sufficient; individual edges of coincident distance need not be distinguishable.

Corollary. No T-to-S common Jordan dissection with relative motions having a common fixed point c exists. By BETA1, radial tests w(x)=psi(|x-c|) give equality of radial area measures, while l=2,m=3^(1/4) are incommensurate. Irrationality follows from a^4=3 and rational root/prime valuations. All relative rotations/reflections about c, arbitrary angle orders and dense subgroups are covered. In fact the obstruction holds for any finite number of Jordan pieces satisfying the two placements and such relative motions, not just k=3. In particular all finite relative groups are excluded: averaging any point over a finite group gives a common fixed point. This does not exclude two rotations about different centers or a glide without a common fixed point.

### BETA2.2. An invariant oriented linear coordinate is impossible

Suppose some unit vector e satisfies e·g_i(x)=e·x for all i,x. Equation (2) with tests in e·x shows equality of the one-dimensional area projections (slice length densities).

For a triangle with distinct ordered vertex projections x1<x2<x3, its slice density is continuous and affine on each of (x1,x2),(x2,x3), zero at the two extreme endpoints and positive at x2. This follows because the intersections with the two relevant sides are affine in the projected coordinate. If two vertices share an extreme projection, the density is affine on the whole interior support, with a positive one-sided limit at the coincident extreme and zero at the other. Three coincident projections are impossible.

A square is a parallelogram spanned by perpendicular side vectors v,w of length a. The projection of uniform area is the convolution (times area) of the two uniform interval probability measures of lengths r=|e·v|, s=|e·w|, translated by its least projection. If both positive the density rises linearly, has a plateau of length |r-s|, and falls linearly to zero; when r=s it is a symmetric tent. If one is zero it is a constant rectangle density, with nonzero one-sided limits at both extremes. (These formulas follow by computing the overlap of two intervals.) Equality a.e. requires equal support and equal one-sided limits, so the repeated-projection triangle and rectangle cases are excluded. In the distinct-projection case the square must be a symmetric tent, and x2=(x1+x3)/2. In an equilateral triangle the vector from the midpoint of the extreme vertices to the third is perpendicular to their edge. The midpoint projection equation makes e perpendicular to that vector, hence parallel to the extreme edge. Therefore triangle support width is 2. The square projection width is at most its diameter a sqrt(2)<2, impossible. QED.

This includes all parallel translations and reflections across lines perpendicular to e that actually preserve the coordinate only when their linear part fixes e (i.e. mirror lines parallel to e); more precisely the exact condition is e·g_i(x)=e·x, not merely preservation of a family of parallel lines. For reflections with sign reversal of this coordinate this theorem is not invoked.

### BETA2.3. All translations (k<=3)

With normalized g1=id and two translations, if the translation vectors are linearly dependent, a perpendicular e exists and BETA2.2 applies (all zero also included). Otherwise they generate a full-rank discrete lattice Lambda. Equation (2) can be periodized over Lambda to obtain equality a.e. of the locally finite sums of translated polygon indicators (see BETA3). Their distributional derivatives are equal. Choose a T edge E whose unoriented direction is not a square edge direction; there is one because T has three distinct line directions and S only two. On its supporting line, every T translate with collinear edge has the very same outward normal, and no square edge is parallel to E. The remaining nonparallel edges meet E at at most a locally finite set of points (each polygon translate locally finite). Remove these points and test the vector measures on the rest of E. The T derivative has a nonzero contribution with one sign in the normal direction, including the identity copy, whereas S has zero. Contradiction. This includes independent lattice translations with overlapping projected pieces or long edges; no injectivity on a fundamental domain is assumed.

## BETA3. D23–26 beyond finite perimeter: recover target invariants after averaging

### BETA3.1. Finite-perimeter formulation (restricted subclass)

For null-boundary pieces of finite perimeter, f_i=1_{P_i} a.e. and D1_{P_i}=-nu_i H^1 restricted to the reduced boundary, by the standard finite-perimeter structure theorem. The normal nu_i is the measure-theoretic outward normal. For finite perimeter of BOTH int(P_i) and P_i (not necessarily null boundary), use Df_i as half their two derivatives. This is a sufficient condition for f_i in BV, and does not assert equivalence of finite perimeter and rectifiability of the topological Jordan curve. A finite-length Jordan curve is null in planar measure and its interior has finite perimeter (standard rectifiable Jordan/Green theorem); piecewise smooth finite-length boundaries are included.

For a finite-perimeter E define a signed spatial odd-normal measure on plane × unit circle by

    mu(E) = integral_{partial* E} (delta_(x,nu_E(x)) - delta_(x,-nu_E(x))) dH^1(x).

For f_i with the above two finite-perimeter sets use half their two mu's. This is not defined for arbitrary wild f_i. For the stated class, the measures sum to mu(T) or mu(S) in the corresponding placement. To see this, the standard reduced-boundary rectifiability theorem gives countably 1-rectifiable sets, with approximate tangent line perpendicular to nu. At H^1-a.e. point shared by two such sets their approximate tangent lines coincide (restrict to common measurable rectifiable subsets and use density/uniqueness of approximate tangent); there are finitely many sets here. Thus, with respect to H^1 on the union of their reduced boundaries including the target, all nonzero derivative vectors are collinear, up to sign. Equality of the vector measures from (2) says the signed scalar coefficients along this common normal sum to zero after moving the target to the other side. Replacing nu by delta_nu-delta_-nu is odd, so the same cancellation holds for the spatial measures. Under g the spatial point and normal transform by g and L respectively; determinant is not multiplied in. This proves the analogue of D23 in the finite-perimeter subclass using measure-theoretic rather than material boundaries. Standard BV structure facts used here are not required for the unrestricted results BETA1–2 or BETA3.2–4 below.

### BETA3.2. Properly discontinuous averaging of indicators

Let G contain a normal discrete translation subgroup Lambda of rank 0,1,2 with finite quotient G/Lambda. This includes discrete lattice cases of D26; it does NOT follow just from finiteness of the linear parts, since translation vectors may generate a nondiscrete subgroup. Choose finitely many coset representatives. For any bounded compactly supported f, define on the plane

    A_G f(x) = sum_{g in G} f(g^{-1}x).

For each compact set of x only finitely many terms can be nonzero: for each representative, the necessary translation vectors lie in a bounded subset of the discrete Lambda. This also proves local integrability and justifies differentiating the sum as a distribution. Since G is countable, the null exceptions in (2) remain null after all translates. Right multiplication permutes G, giving A_G U_{g_i}f=A_G f. Thus

    A_G 1_T = A_G 1_S a.e.                              (8)

Even when no piece boundary has finite perimeter, the two sides of (8) are locally finite sums of polygon indicators. This bypasses any construction of a length measure on the cuts.

### BETA3.3. Recover D23 and D26 on the targets

Differentiate (8). Each side is a locally finite sum of signed polygonal outward normal length measures, with the common minus sign for D1. For any compact region, nonparallel supporting lines of the finitely many polygon edges intersect in finitely many points. Their length measures give those points zero mass. Parallel edges on distinct lines have disjoint supports, and collinear edges have normals equal or opposite. Hence equality of vector measures implies equality of signed spatial odd-normal measures: at all length-relevant points the direction line can be recovered from the supporting line of the union, and equality of its vector coefficient implies equality of its odd coefficient. Equivalently restrict to each unoriented normal class away from intersections, choose its unit normal, and compare scalar measures. In the plane,

    sum_{g in G} mu(gT) = sum_{g in G} mu(gS)            (9)

as locally finite signed measures on plane × unit circle. Here mu of a target polygon is the ordinary edge-length measure with (delta_n-delta_-n) at each edge; no mu of an individual piece is needed. The measures are Lambda-periodic. Passing to the quotient plane/Lambda gives the finite sum over coset representatives of projected edge measures, exactly the D26 form. One justification for the descent is to restrict to a Borel fundamental domain (half-open in the lattice coordinates, unrestricted in orthogonal directions) and push forward; every point has exactly one representative, so even edges lying along a fundamental-domain face are counted once. Local finiteness ensures this works on compact sets in the quotient; for rank zero it is immediate. Equivalently, test with a continuous compactly supported quotient test lifted to the plane and multiplied by a compactly supported partition-of-unity factor for Lambda.

This establishes the hypothesis of D23.2 for any unmatched normal orbit with only identity and half-turn contributions, not the existence of enough unmatched directions. The D23 endpoint and support consequences can be rederived directly: if the quotient pushforwards of ds_E and ds_{-E} agree for E=[X,Y], integrate the derivative of a smooth quotient test in direction (Y-X)/|Y-X|. The endpoint identities give delta_[X]+delta_[-X]=delta_[Y]+delta_[-Y], hence [Y]=[X] or [-X]. Equality of supports also gives 2X in Lambda+R(Y-X), since [X] belongs to the projected segment -E. This is valid even for wrapping or closed geodesic edges.

What is lost by taking only Df_i is the separate normal distribution at arbitrary points of the cut (and any cancellation of opposite normals in it). But for the locally finite target polygons, the nonparallel intersections have length zero, allowing exactly the needed directional recovery after averaging, with no bound on cut variation. We do not claim that an arbitrary signed vector distribution determines a direction-resolved cut measure.

### BETA3.4. Triangle-corner orbit congruence without material angles

For any x in the plane let O=Gx and H_x={g in G: gx=x}. Its stabilizer has finite order m_x>=1 by local finiteness of the group action. For each y in O, exactly m_x elements map y to x, since that fiber is a coset of H_x. Only finitely many points of O lie in a compact polygon.

Integrate (8) over a ball B(x,epsilon) and divide by its area, then take epsilon down to zero. The sums are locally finite, so take limits term by term. For each polygon K the limiting density at y is 1 inside, 0 outside, 1/2 on a nonvertex edge, and theta/(2pi) at a vertex of interior angle theta (small balls see exactly the polygonal sector). Divide the resulting equality by m_x. Each orbit point then contributes once. If t is the number of T vertices in O and s the number of S vertices in O,

    t/6 - s/4 belongs to (1/2) Z,
    equivalently t/3 - s/2 is an integer.                (10)

This uses only the exterior target polygons, not any tangent or angle at a cut point. Since t∈{0,1,2,3}, s∈{0,1,2,3,4}, multiplication by 6 and reduction modulo 3 gives t divisible by 3. Thus all three T vertices lie in ONE G-orbit, and s is even on every orbit. Coincident projected vertices and stabilizer multiplicities are included.

### BETA3.5. Half-turn branch: precise surviving part of D22–25

Take relative A(x)=-x in coordinates centered at the actual half-turn center, and B(x,y)=(x+u,-y+v) in orthonormal eigenaxes of its linear reflection. Then Lambda generated by (2u,0),(0,2v) is discrete even when one or both components vanish. It is normal under A,B, and quotient by it has exactly four elements because A²,B²,(AB)² are translations in Lambda and the four linear parts are distinct. So (8)–(10) apply, including degenerate rank. In particular the triangle vertices lie in one affine G-orbit. If their projections on an axis are three distinct values, the corresponding u or v cannot vanish, since its projected orbit would otherwise have cardinal at most two.

This supplies D22's actual corner orbit and D23's spatial invariant directly for arbitrary Jordan disks. D23's direction-count argument additionally requires excluding certain special mirror directions, using the polygonal F10 field obstruction. F10 uses finite material-side length/normal deformation and signed face cycles; it has not been transferred here. Even for the generic mirror directions, D25 case 1 ends with a totally real coefficient field, which by itself is no contradiction for arbitrary Jordan disks. Do not cite D25 as a proved curved half-turn elimination. The common-fixed-point half-turn/reflection subcase is already excluded by BETA2.1.

For comparison, the same periodization proof is available for any finite quotient by discrete translations; in dense translation cases it gives no locally finite measure or orbit-density formula. The radial theorem does not depend on discreteness at all.

## Verification, dependencies, and next round

* Pinned plan: https://github.com/tara-sooo/math/blob/64ad78594d49b3e69d501db60c38a13a83f3ead5/research/dudeney-curved/README.md
* Read D22–26 in full: https://github.com/tara-sooo/math/blob/57b92d2e3cd348c8bba54a49c2a448c307f6075d/research/dudeney-reflections/D-round-05.md . D23–26 motivate BETA3; their polygonal graph dependencies are not used to prove BETA1–3.
* Read F10's actual proof in https://github.com/tara-sooo/math/blob/274266c3acd8eb6dd58926305d5ace66a6a92439/research/dudeney-reflections/F-round3.md ; its finite graph hypothesis is why it is not imported. Standard mathematical tools explicitly used: Jordan–Schoenflies, Euler planar graph formula, elementary change of variables, polygon divergence theorem, real analytic identity theorem and Vandermonde determinant; additionally the standard De Giorgi reduced-boundary structure theorem and rectifiable-set tangent agreement only in BETA3.1.
* No numerical search, symbolic computation, Lean build, axiom audit, or public submission. No claim of literature priority; independent derivation relative to the pinned plan. No external literature hunt or verification of the four-piece witness performed in this role; plan assigns the upper witness verification to integration.
* Exact excluded classes: k<3; unequal area even for variable square side; all normalized translations for k<=3; groups preserving an oriented linear coordinate; every group with a common fixed point (finite or infinite, for any finite k). Arbitrary Jordan, positive area boundary included. The finite-perimeter subclass has an additional intrinsic additive normal measure; the unrestricted proof obtains a target-only version under discrete finite quotient. No complete lower bound k>=4 has been established here.
* Next-round task: use (2), (9), (10) to attack mixed R=-I with nonzero glides, including special mirror slopes, independently of F10, or derive a replacement for the coefficient-field obstruction using a finite orbit of boundary directions and exact moment constraints. For nondiscrete groups investigate invariant projections or other test families rather than assuming quotient periodization is valid. Key claims for cross-role audit: the K_{3,3} triple-contact proof and hence half-weight a.e. identity; radial independence step (6)–(7), especially centers outside the targets and distances with opposite signs; stabilizer multiplicity division in (10). The half-weight functions are necessary constraints, not a sufficient reconstruction of a Jordan dissection.
