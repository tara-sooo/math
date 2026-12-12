# Curved versus polygonal dissection minima — Round 10

2026-12-13 JST. Diameter-preserving convex core reduction, a vertex-independent constructive upper bound, sharper exterior-return counting, and exact actual-motion forcing with spare pieces.

## 0. Main results and their scope

The original model is unchanged: positive equal-area simple polygon parents, arbitrary closed Jordan disks as the original pieces, exact closed covers and pairwise disjoint ambient interiors in both placements, and arbitrary individual plane isometries, including reflections. No boundary length, tangent or null-boundary-area assumption is imposed on the Jordan witness. All stated d_poly upper bounds are constructions in the unrestricted model.

**CONVEX-UNIVERSAL (main theorem).** For ANY two equal-area convex polygons with a k-piece Jordan witness, k>=2, even with unrelated motion centers and mixed determinants,

    d_poly <= F(k)
            = 4k + 81(12k-5)(24k^2-12k-1).

Consequently, if G_conv is the supremum restricted to convex parents with d_J=k,

    G_conv(k) <= F(k) = O(k^3), k>=2,
    4 <= G_conv(3) <= 449481.

The lower bound four is the pinned convex R03 example. As before G_conv(1)=1, G_conv(2)=2 by the two-piece theorem; F(2) is not the best bound. The constant in F is deliberately conservative; it is a proven finite constructive count, independent of the number of parent vertices, parent diameter, aspect ratio, motion-word lengths, and original nonlinear residuals. In particular fixed-k unbounded polygonal minima are excluded for convex parents. This is a new universal upper theorem in the entire convex-parent class, NOT just the previously solved common-center convex subclass.

The main idea is DIAMETER-KEEP: before removing the congruent convex exterior caps of R9, refine the return intervals at both diameter endpoints of each parent and at their returned partners. This costs at most eight additional cut points in total, preserves the pairing, and retains the full parent diameters in the remaining cores. The original Jordan witness bounds the ratio of the two parent diameters by k in both directions. Thus the cores have a bounded diameter ratio as well as equal area and bounded vertex count, without needing to inherit ANY Jordan witness. LONG-FAN then chooses one interior point of each convex core avoiding all vertex projections by a controlled fraction of its diameter; all fan triangles have a long side. A constructive triangle/rectangle conversion and a common-rectangle overlay, exploiting row and column structure, complete the polynomial bound. The core area may be arbitrarily small; no lower fraction of parent area is needed.

**CROSS-RETURN-COUNT.** For the original R9 exterior cut set, the number of cross-placement returned arc pairs (straight or nonstraight) is at most 4(k-1), improving the previous crude bound 6(k-1) on those pairs. The total cut count remains bounded by 12(k-1). The improvement counts connected physical point components and the two incident exterior endpoint germs, not just total marked-germ vertices. This yields the improved **KERNEL-FAN** bound

    d_poly <= 4k-4    if the common center is interior to both parents;
    d_poly <= 4k-3    if the center is in both kernels, boundary allowed.

It applies to arbitrary simple star-shaped parents in the stated common-center class, including relative reflections. At k=3 this improves 12/13 to 8/9, without cyclicity, general-position or convexity assumptions.

**CORE-SHAPE.** The positive-area diameter-preserving convex cores have common area A and diameters D_S,D_T with 1/k<=D_S/D_T<=k. Their minimum widths w and inradii r satisfy

    A/D <= w <= 2A/D,      A/(6D) <= r <= A/D.

Thus their minimum-width ratios lie between 1/(2k) and 2k, and inradius ratios between 1/(6k) and 6k. These are derived from the original witness through diameter preservation and elementary convex geometry; the cores are not assumed to inherit that witness.

**BUDGET-EXPOSED-TAG.** For every fixed K>=3 the R7 sector-exchange marker family can be enlarged to force the EXACT three original actual motions in EVERY Jordan or polygonal competitor with at most K pieces, regardless of additional isometries, arbitrary centers, reflections or glides. Take 4K-1 sufficiently separated tags in each of the three groups. The new principle is to use the entire exposed boundary arc of a tag, rather than its whole area or full ownership. Only 2K-2 outer multi-sites can interrupt such arcs, and a right-angle portion of an exposed square cannot be carried into the narrow tag-free part of the target. Three uncut matched exposed arcs force a full isometry by their widths and two nonparallel stem directions. This strengthens R9's above-saturation WORD membership to actual individual maps in this nonconvex family, without first proving a common center. It also allows a spare motion that steals small positive-area subsets of the tags. The known four-piece repair still works, so the unrestricted minima of this family remain 3 and 4; this forcing is not a new numerical gap.

**Limitations.** The unrestricted G(3) over ALL simple polygon parents is not determined here, nor is the existence of an upper f(d_J) for all such parents proved. Convexity is essential to the proof of the convex core cap removal and the long-fan construction. We include a rigorous negative control showing that bounded vertex count, equal area and bounded diameter ratio alone are insufficient for nonconvex cores. We do not obtain a ratio larger than 4/3 or an unrestricted fixed-k unbounded family. The R8 exact lower family is unchanged. The finite upper on G_conv(k) does not itself yield a uniform bound on the ratio as k increases. All new proofs are paper proofs, not independently refereed or Lean-verified.

## 1. Fixed inputs

- [General R09](https://github.com/tara-sooo/math/blob/0242b1a4beb2e3fe5d7d107d0993198a83c8732d/research/curved-polygonal-dissection-equivalence/ROUND-09.md), blob e10da040bd59b582c875e6e5ff32fa8337d70c8e, §§2–4: EXTERIOR-RETURN-COUNT, KERNEL-FAN, CONVEX-CORE-REDUCTION. We use the actual finite exterior cut arcs and their actual contact transport words, and the cap and fan constructions, not an assertion of full interior synchronization. §§5–7: REFLECT-SPLICE-4, BUDGET-WORD, ANGLE-AREA.
- [General R08](https://github.com/tara-sooo/math/blob/1379a5e0b6c501a196ddf05297258a875862c086/research/curved-polygonal-dissection-equivalence/ROUND-08.md), blob 1a581a6d1cadf4cf6fa82f2f75cabeb99bc68af8, EXACT-AMPLIFICATION gives d_J=3n+s and d_poly=4n+s for its connected nonconvex family. ONE-SIDED-FORCE and SPLICE-4 motivate §7.
- [Convex R03](https://github.com/tara-sooo/math/blob/670fe5bfd8a3c8a513821ae9717bb8a4579a3886/research/convex-polygon-dissection-equivalence/ROUND-03.md), blob c2704d36d73a15dbf4038cdf9d507969132d2469, CONVEX-16 gives an unrestricted convex example d_J=3,d_poly=4; WORD-BUDGET forces prescribed words and at saturation a common center. Its CONVEX-LIST-AMPLIFICATION is restricted to an old list or centered maps, not an unrestricted ratio lower bound. CYCLIC-BLOCK is a more specialized vertex-independent upper.
- [General R07](https://github.com/tara-sooo/math/blob/32cf976a02aac9365e2e7fd4a04abc3ff759144e/research/curved-polygonal-dissection-equivalence/ROUND-07.md), blob 7cced75fa85213a91b4151459c096fc7ab10ce59, §§2–4,6: remote square-and-stem geometry, sector exchange, POLY-FOLD and explicit four-piece repair. Used for the new above-saturation tag realization.
- [General R05](https://github.com/tara-sooo/math/blob/bb0237cf90f0851e7f57819173e2981d4b353743/research/curved-polygonal-dissection-equivalence/ROUND-05.md), §7: three-piece rectangle slide for side ratio less than two. Reproved in §4.2 below with convexity of each resulting piece checked, because the overlay count needs that property. No IET existence theorem is used.
- [General R01](https://github.com/tara-sooo/math/blob/ef369e075b06c29bd6dd6d85f8bf5deb18d1d974/research/curved-polygonal-dissection-equivalence/FINITE-SYNCHRONIZATION-AND-TWO-PIECES.md), §2.1: finite multi-site incidence budget, ordinary neighbor fact, and Theorem A for equality through two pieces.

Branch head before the round: 0242b1a4beb2e3fe5d7d107d0993198a83c8732d. These are pinned paper premises, not a comprehensive independent audit of the earlier rounds. The present new constructions require no new literature existence theorem. The model permits individual Jordan piece boundaries of positive area; ordinary area additivity in the new cap and rectangle construction is applied only to polygonal regions, and the argument deriving diameter constraints uses only closed coverage and connectedness.

Throughout, D(P)=diam(P) means the ordinary Euclidean diameter, not the tensor area D of earlier rounds. Area is denoted |P|. Core vertices mean genuine extreme vertices after deleting redundant collinear cut points. Every polygonal piece we construct is a nondegenerate closed Jordan disk.

## 2. CROSS-RETURN-COUNT

### 2.1 Physical point graph

Use the R9 exterior-return cut set before adding any new cuts. Recall its definition: the intrinsic one-sided germs marked at physical multi-sites of either placement are followed through alternating ordinary side correspondences; a physical exterior point is cut if one of its exterior side incidences is in a component containing a marked germ. Both exterior incidences are then in such components. In R9 the cuts are finite, include all exterior multi-sites, at least two on each parent for k>=2, and their total number is at most 12(k-1). Their complementary proper open arcs are paired by whole-arc returns along actual finite contact transport words. The partner closures are isometric. We use these precise properties.

For each placement add the exterior disk on the sphere. A physical multi-site x has d(x)>=3 incident disks including the exterior if present. In either placement the R1 planar incidence bound is

    sum_(multi-sites x) (d(x)-2) <= 2k-2.              (1)

For reference, choose any finite set of multi-sites and join their incident disk-center vertices by disjoint radii in disk parametrizations. The resulting simple bipartite planar incidence graph gives (1), which also proves finiteness by positivity of each summand. Ordinary boundary points have exactly two incident disks and the local boundaries agree with opposite interior sides. Thus all exterior ordinary points have one real owner, with locally constant identity along a multi-site-free exterior interval.

Make a different graph P, on all physical real-owner boundary points, with source and target kept as disjoint levels. For each owner i and each x on its source boundary, insert an edge from the source vertex x to its target vertex g_i x. Keep parallel edges if several owner occurrences share the same pair of physical endpoints. This is a possibly infinite multigraph, with the usual finite-path notion of connectivity. There are no graph loops since the levels are distinct. At every vertex its degree equals the number of real owner disks incident at that physical point. Thus:

- ordinary exterior point: degree 1;
- ordinary interior boundary point: degree 2;
- interior multi-site: degree d(x);
- exterior multi-site: degree d(x)-1.

Every original R9 cut point belongs to a graph component containing a physical multi-site. Indeed a marked intrinsic occurrence has a physical multi-site at one of its two levels, and the two levels of that occurrence are joined by its owner edge. Any finite germ path to the mark gives a finite physical point path: at same-placement switches use the same physical vertex, and at congruence transports use the corresponding owner edge. This does not assert equality of germ components with point components. The latter may merge the former, which is harmless for the count.

For a point-graph component C containing multi-sites let

    E_C = sum_(multi-sites x in C) (d(x)-2),
    c_0(C), c_1(C) = numbers of R9 cut points in C at the two levels,
    c(C)=c_0(C)+c_1(C).

All these are finite. Components with no cuts make no contribution to the subsequent estimate. Each component with cuts has E_C>=1.

**Lemma 2.1.**

    c(C) <= E_C+2.                                    (2)

Proof. Choose a finite connected subgraph containing all multi-sites of C and all cut points of C: take the finite union of connecting finite graph paths. Include an additional edge if needed so it has at least two vertices. Each ordinary exterior cut point has degree one in the full graph and hence degree one in this subgraph. For any finite connected multigraph with at least two vertices, the number of degree-one vertices is at most two plus the sum of degree minus two over all vertices of degree at least three. This follows from sum deg=2 edges and edges>=vertices-1 (parallel edges do not affect the inequality).

In the selected subgraph only full-graph multi-sites can have degree at least three. At an interior multi-site the positive excess is at most d-2; at an exterior multi-site it is at most d-3, nonnegative because d>=3. The count of ordinary exterior cuts is therefore at most two plus the sums of these two types of excess bounds. The remaining cuts are exterior multi-sites, each counted once; adding their number replaces each d-3 bound by d-2. This gives (2). No assumption that C is a tree or that all its unmarked vertices are finite is required. QED.

### 2.2 Count the returned endpoints

Each cross-placement pair of exterior intervals has two endpoint correspondences, given by the limiting isometry of its finite return word. Each endpoint pair consists of a source and a target cut point in the SAME point-graph component. To justify this even at multi-sites, take limits in the finite sequence of transported arcs: each owner boundary is closed, and a same-level contact at the limit belongs to all owners incident to that transported germ. Each transport is therefore a valid owner edge of the point graph at the endpoint. The correspondence need not be uniquely extendible as a point path; its existence suffices.

Regard all cross-placement endpoint correspondences as edges of a second, finite multigraph on the cut points, counting parallel edges and each incidence separately. Every vertex has degree at most two because there are exactly two adjacent exterior cut intervals, each of which can be used in just one returned pair. Every edge joins opposite levels and stays within its point component C. Thus the number e_cross(C) of such endpoint edges in C is at most

    2 min(c_0(C),c_1(C)) <= c(C).

For E_C>=2, (2) gives c(C)<=E_C+2<=2E_C. For E_C=1, (2) gives c(C)<=3, and the integer bound 2 min(c_0,c_1)<=2 also gives e_cross(C)<=2E_C. Therefore in every contributing component

    e_cross(C) <= 2 E_C.

Summing over components and using (1) in BOTH placements gives

    sum_C e_cross(C) <= 2*4(k-1) = 8(k-1).

Each cross-placement interval pair contributes exactly two endpoint edges (the intervals are proper arcs with distinct endpoints, so these are counted even when other pairs share the same endpoint vertices). We have proved:

**Theorem 2.2 (CROSS-RETURN-COUNT).** The R9 exterior decomposition has at most 4(k-1) cross-placement interval pairs. The total number of original cuts is still at most 12(k-1). This improves only the cross-pair count, not a bound on return-word length or on full internal residual complexity.

### 2.3 Improved KERNEL-FAN

Normalize one original motion to identity and suppose all relative motions fix O, with O in the kernel of both normalized parents. R9 §3 shows that any returned arc containing a nonradial segment joins opposite placements: a nonradial edge's interior side contains O, the transports preserve O, and each ordinary owner switch reverses the interior side. Thus same-placement returns are radial-only and contribute no positive-area fan.

For each cross-paired nonradial exterior arc take the union of triangles from O to its straight subsegments. R9 proves this fan union is one simple polygon if the arc avoids O in its relative interior; each ray sees at most one nonradial exterior crossing, consecutive angular triangles share a proper radial interval, and their finite unions give the exact closed parent covers. The isometry of the whole return arc also fixes O, so takes the fan polygon exactly onto its paired fan. This applies to reflections as well as rotations. If O is on the boundary, split the at most one source arc whose interior contains O, and split its partner at O; the extra fan pair count is at most one. Radial-only arcs are discarded, and closed coverage follows from the union of all nondegenerate radial triangles. When O is interior to both parents no split is needed.

Using Theorem 2.2 instead of the earlier 6(k-1) bound yields

    d_poly <= 4k-4  (O interior in both),
    d_poly <= 4k-3  (O in both kernels, boundary allowed).

At k=3 these bounds are 8 and 9. For k=2 use the stronger R1 theorem if desired. No new full synchronization of internal arcs is asserted. This improves the general common-center star-shaped bound without the distinct-center-angle hypotheses of convex R03 CYCLIC-BLOCK.

## 3. DIAMETER-KEEP and convex core geometry

### 3.1 The parent diameter budget

**Lemma 3.1.** For ANY k-piece Jordan witness between connected compact parents S,T,

    D(S) <= k D(T),     D(T) <= k D(S).                 (3)

Proof. Each source piece has diameter at most D(T) because its congruent image is contained in T. The intersection graph of the finite closed source pieces is connected: otherwise split the finite union into two nonempty disjoint compact subunions, contradicting connectedness of S. For any p,q in S, choose owners containing p and q and a simple path of at most k owners in this graph connecting them. At each consecutive intersection choose a contact point. Apply the triangle inequality through these points, with each within-one-owner distance at most D(T). Thus ||p-q||<=kD(T). Take the maximum, and apply the same argument to the inverse witness for the other inequality. No piece-area formula is used. QED.

This is a general necessary condition but, by itself, not a general polygonal upper bound.

### 3.2 Refine exterior returns at four diameter endpoints

Assume now that S,T are convex polygons and k>=2. Use the R9 returned exterior arcs and cuts. Choose two distinct diameter endpoints p_S,q_S of S and p_T,q_T of T. They are boundary points (indeed extreme vertices can always be chosen). Make each endpoint a cut if it is not one already, and also cut its returned partner. If an endpoint is in an open returned arc, the finite return isometry takes it to the interior of the paired arc; subdivide BOTH at these corresponding points. For a self-paired arc, cut at the point and its image under the self-pairing (one point if fixed); the pairing then permutes the resulting subarcs because the pairing is an involution. If the point is already a cut, do nothing. Repeat for the four selected diameter endpoints. Every refined interval still has its returned partner by restricting the old isometry; the parity of its return side is unchanged.

Each endpoint adds at most two distinct cut points and at most one additional CROSS-placement arc pair. Thus the refined cut set satisfies

    total number of cuts <= M := 12(k-1)+8 = 12k-4;
    cross-placement pair count <= 4(k-1)+4 = 4k.       (4)

We use Theorem 2.2 only for the original R9 cut set, before these additional diameter cuts. The added points need not be in marked-germ components, so applying the sharper marked-component bound directly to the refined set would not be justified.

### 3.3 Remove the matched convex caps

Every nonstraight exterior return in the convex case joins opposite placements (R9 §4). Recall the side proof: the convex hull of a nonstraight contiguous arc lies in the convex parent, with a point strictly on the parent's interior side of some supporting line of a subsegment of that arc. If the return were same-placement, the local side parity would reverse the interior side under its isometry, yet the transported hull is still contained in the parent as the hull of the partner arc. This is a contradiction.

For every nonstraight pair of refined arcs take the convex hulls of the closed arcs. These are congruent nondegenerate convex polygonal caps, with the endpoint chord as the inward side. In each parent the caps and the convex hull of all its refined cut points form an exact closed cover with pairwise disjoint interiors. To see this, traverse the boundary cuts in cyclic order and join consecutive cuts by chords. The chords bound the core hull; each convex cap lies on the outer side of its own chord, the other arcs and cut points are on the other closed side, and their regions fill the difference between the outer parent boundary and the core chord cycle. Straight intervals contribute only degenerate caps, omitted. In the degenerate core case the same closed cover is given by the caps: for two cuts the common chord separates the two boundary caps (possibly one is degenerate); if more cuts are collinear they lie on a common boundary line, unless the line crosses the interior and then has only two boundary intersections. The wraparound cap in the common-boundary-line case fills the parent. These are exactly the R9 convex cap facts; subdivision by extra cuts does not change their validity.

Denote the two remaining convex cores by S_c,T_c. The caps cancel by isometry, so

    |S_c|=|T_c|=:A.

If A=0 the nondegenerate matched caps alone cover the parents exactly with disjoint interiors; the degenerate core is a closed subset of their union by regular closedness of the parent. Their count is <=4k, and no core dissection is needed.

If A>0, each core is a positive-area convex polygon. Its number m_S or m_T of genuine vertices is at most its listed cut count, giving

    3<=m_S, 3<=m_T, m_S+m_T<=M.                       (5)

Crucially each core contains the selected pair of diameter endpoints, and lies in its own parent. Therefore

    D_S:=D(S_c)=D(S),     D_T:=D(T_c)=D(T).            (6)

Equations (3) and (6) give the two-way diameter ratio bound k on the cores. We have NOT assumed that any restriction of the old Jordan pieces to the cores maps between them, nor that the cores inherit any bounded-count witness. No such restriction is needed for the new construction.

### 3.4 Width and inradius bounds

Let P be any positive-area convex compact polygon, area A, diameter D. Write w for its minimum width (minimum separation of a pair of parallel supporting lines), and r for its inradius (largest radius of a contained closed disk).

A bounding rectangle in the minimum-width direction has width w and length at most D, so A<=Dw. For a diameter segment AB of length D, let h_+,h_- be the largest perpendicular distances of points of P on each side of its line (zero if that side is empty). The two triangles with base AB and those extreme points are contained in P by convexity and have disjoint interiors, so A>=D(h_++h_-)/2. The minimum width is at most that transverse width. Hence

    A/D <= w <= 2A/D.

Conversely the bounding rectangle along AB gives A<=D(h_++h_-). The larger of h_+,h_- is at least A/(2D). Its triangle with base AB has perimeter at most 3D; its incircle radius is twice its area divided by its perimeter, at least h/3>=A/(6D). That triangle is contained in P. Any inscribed disk has diameter at most w, so r<=w/2<=A/D. Thus

    A/(6D) <= r <= A/D.

For the two cores (6) with common positive area A, these imply width ratios between 1/(2k) and 2k, inradius ratios between 1/(6k) and 6k. This is quantitative shape information from the original witness; the absolute aspect ratio of either core need not be bounded. The dissection in §4 works even when both are arbitrarily thin, and even when A is arbitrarily small compared with the original parent areas.

## 4. Equal-area convex polygons of bounded diameter ratio: direct polygonal construction

This section is a separate geometric theorem about two convex cores. It requires no original Jordan witness.

### 4.1 LONG-FAN and triangle-to-rectangle

Let P have m>=3 genuine vertices, positive area and diameter D. Choose the x-axis along a diameter segment and take its endpoints at x=0,D. Every vertex projection belongs to [0,D] (a projection outside this interval would give a distance >D to the other endpoint). Sort the distinct vertex projections; they include 0,D, and there are at most m of them. A largest consecutive gap has length at least D/(m-1). Let t be its midpoint.

There is an interior point p of P whose projection is t: the projection of the nonempty open convex interior is the open interval between the two extreme projections, [0,D] with endpoints deleted. Alternatively, use the segment between sufficiently small interior perturbations of the diameter endpoints. Take any such p. The triangles conv(p,v_i,v_(i+1)) for the cyclic vertex list give an exact fan triangulation, all positive area because p is interior and each boundary edge is supporting. They have disjoint interiors. In each triangle the distances from p to each boundary vertex are at least the projection difference D/(2(m-1)). All their distances are at most D. Thus if l_j is its longest side,

    D/(2(m-1)) <= l_j <= D.                           (7)

This is why arbitrarily short original edges do not make the rectangle conversion cost unbounded. The fan center need not be the centroid, incenter, or midpoint of a specific edge; its projection is chosen to avoid all boundary vertices.

Every triangle with longest side l and altitude h to that side has a convex-polygon dissection into the rectangle of width l and height h/2 using at most three pieces. Here is an explicit proof. In orthonormal coordinates use vertices (0,0),(l,0),(c,h), with h>0. Since the base is a longest side, 0<c<l (otherwise the distance to the opposite endpoint is >l). Cut at y=h/2, leaving a lower trapezoid and an upper triangle with base endpoints (c/2,h/2),((l+c)/2,h/2). Split that upper triangle by the segment x=c from its base to apex. Rotate the left triangle by a half-turn sending (c,h) to (0,0); its other two vertices go to (0,h/2),(c/2,h/2). Rotate the right triangle by a half-turn sending (c,h) to (l,0); its other vertices go to (l,h/2),((l+c)/2,h/2). They fill the two missing corners of [0,l]x[0,h/2] around the unchanged trapezoid. The covers are exact, the pieces are convex and have disjoint interiors. This also verifies the rectangle's area is the triangle's area. Rigid placement of the triangle before the cuts and translation of the final rectangle are allowed.

### 4.2 A bounded-cost rectangle slide

For completeness we reprove the R5 §7 lemma and explicitly verify the convexity needed in the subsequent overlay. Let two equal-area rectangles have wider width p, lower height a, and narrower width q, taller height b, with

    p a=q b,   a<b<2a,   q<p.

Align them as [0,p]x[0,a] and [p-q,p]x[0,b]. Write t=x-(q/a)y and D0=b-a. This is an invertible linear coordinate change used ONLY to describe cuts and translations, not to change the Euclidean congruence model. The source and target vertical y-slices in these coordinates are:

    -q<=t<=0:
        source [-a*t/q,a], target [D0-a*t/q,b];
    0<=t<=p-q:
        source [0,a], target [s(t),a+s(t)],
        s(t)=a(p-q-t)/q;
    p-q<=t<=p:
        both [0,a(p-t)/q].

Intersecting x=t+(q/a)y with the rectangle inequalities proves these formulas; D0=a(p-q)/q by equal area. Partition into the left triangle over [-q,0], the middle triangle over [0,p-q] with 0<=y<=s(t), and the remaining closed region. Translate the left by (q D0/a,D0) in physical (x,y) coordinates, the middle triangle by (q,a), and leave the remaining region stationary. The first two translations preserve t and shift y by D0 and a respectively, filling exactly the missing target slices. The remaining region is the convex intersection

    t>=0, y>=0, y>=s(t), y<=a, y<=a(p-t)/q

in the (t,y) plane, where s is extended by its affine formula; its y>=s(t) constraint is redundant for t>=p-q. It has positive area because s(0)=D0<a. It is a convex polygon also in physical coordinates. The other two pieces are nondegenerate convex triangles. The listed slices verify both exact covers with disjoint interiors, with common endpoints and transition lines retained. Reversing the dissection covers the opposite orientation of the two dimensions. Equal-width equal-area rectangles are congruent and use one piece.

**Rectangle enlargement with a uniform ratio count.** Let R be a rectangle of width l and height h, and require the target rectangle to have a specified width L>=l and height lh/L. Put N=floor(L/l)>=1. Divide the source into N equal horizontal slabs of height h/N. Divide the target into N equal vertical slabs of width L/N. Each pair has equal area, and the ratio of its larger to smaller height is L/(N l), belonging to [1,2). Apply the three-piece slide (or congruence when equal) to each pair separately. This gives at most 3N convex polygonal pieces. In the target, each of the N vertical slabs contains at most three of them.

It is important that the count depends on the WIDTH ratio L/l, not on an absolute rectangle aspect ratio. In particular the construction is valid for arbitrarily small h/l and for arbitrarily small triangle areas.

### 4.3 Common width and layered partitions

Let P,Q now be two equal-area positive-area convex polygons with m_P,m_Q genuine vertices and diameters D_P,D_Q satisfying

    max(D_P,D_Q)/min(D_P,D_Q) <= K0,  K0>=1.

Put L=max(D_P,D_Q). Apply LONG-FAN to each, then the triangle-to-rectangle construction to each fan triangle of longest side l_j, and finally enlarge that rectangle to width L. By (7), the integer N_j=floor(L/l_j) satisfies

    1<=N_j<= floor(2 K0(m_P-1))  for a P triangle,
    1<=N_j<= floor(2 K0(m_Q-1))  for a Q triangle.      (8)

Compose the triangle-to-rectangle dissection with the enlargement by intersecting their convex intermediate polygonal pieces inside the intermediate rectangle. For every positive-area intersection take its inverse image under the first isometry and its forward image under the second. Intersections are convex polygons, so each resulting piece is one Jordan disk, not a disconnected collection. Ignore zero-area intersections. The finite closed pieces cover exactly: the open points off the finite arrangement lines lie in some positive-area intersection, their density in the original polygon gives coverage of all boundary points, and any interior overlap would contain an open positive-area exception. Thus composition does not hide an unbounded component count. The enlarged rectangle contains at most nine final pieces in each of its N_j vertical slabs, because each of the at most three enlargement pieces in that slab is cut by at most three convex first-stage pieces.

Stack the enlarged rectangles, one per fan triangle, along their common width L. The resulting common rectangle for BOTH polygons is

    R_*=[0,L] x [0, |P|/L].

All row heights are positive, the sum is |P|/L, and the same holds for Q. We now have two exact partitions of R_* into convex polygons, one from P and one from Q. They have the following structure:
- for P there are m_P horizontal rows, one per fan triangle, each divided into its N_j vertical slabs;
- each slab contains at most nine final convex polygons;
- Q has the analogous structure with its own row heights and N_j.

This structure controls the cost of the final composition.

### 4.4 Layered overlay count

Take the common refinement of the two row partitions on the vertical axis. There are at most m_P+m_Q-1 positive-height overlap intervals, since they come from the union of the two finite lists of row endpoints. Over each overlap, there is one P row and one Q row. Within that row overlap, intersect their slab subdivisions along the horizontal axis. At most N_P+N_Q-1 positive-width overlap intervals result.

Each resulting rectangular cell is inside a single slab from each partition, so at most nine convex polygons from each of the two partitions can meet its interior. Their pairwise positive-area intersections are at most 81 convex polygonal disks. In fact each intersection is already contained in the corresponding row/slab overlap; it cannot contribute to multiple cells with positive area since its parent pieces each lie in their own row and slab. Pull each intersection back to P and Q using the appropriate two composite isometries. As above, discarding zero-area intersections still gives exact closed covers and disjoint interiors. Each source piece and its target are congruent by a genuine Euclidean isometry, possibly using reflection if needed; all steps before composition were rotations, translations and half-turns.

By (8) the total number is at most

    81 (m_P+m_Q-1)
       [ floor(2K0(m_P-1)) + floor(2K0(m_Q-1)) - 1 ]
    <= 81 (m_P+m_Q-1) [2K0(m_P+m_Q-2)-1].            (9)

**Theorem 4.1 (LONG-FAN RECTANGLE).** The unrestricted polygonal dissection number for equal-area positive-area convex polygons of m_P,m_Q vertices and two-way diameter ratio at most K0 is bounded by (9). The theorem requires neither a Jordan witness nor a bound on either individual aspect ratio. It gives an explicit finite construction. The bound is not claimed sharp.

The layered overlay is useful for the order of growth: naively multiplying the total numbers of pieces of the two individual rectangle constructions gives a larger polynomial. Here both the vertical row overlaps and the horizontal slab overlaps are counted by unions of one-dimensional cut lists, with at most 81 pieces per cell.

## 5. CONVEX-UNIVERSAL and quantitative consequences

**Theorem 5.1.** If equal-area convex polygons S,T admit a Jordan dissection with k>=2 pieces in the unrestricted motion model, then

    d_poly(S,T) <= 4k+81(12k-5)(24k^2-12k-1).

Proof. Construct the diameter-preserving refined return cap decomposition of §3. It gives at most 4k paired nondegenerate caps and two equal-area convex cores. If the cores have zero area the caps already suffice. Otherwise m_S+m_T<=M=12k-4 and the two-way core diameter ratio is at most k. Apply Theorem 4.1 with K0=k. The polynomial on the right side of (9) increases with m_S+m_T>=6, so the core count is at most

    81(M-1)[2k(M-2)-1]
      =81(12k-5)(24k^2-12k-1).

Use its polygonal dissection of the cores and the paired exterior caps together. Every cap is a convex Jordan polygon; each core piece is a convex polygon. All corresponding parts are congruent by actual isometries, and the cap/core covers have disjoint interiors and exact closed coverage. Hence the combined list is an exact polygonal dissection of S,T with the asserted count. QED.

For k=3, M=32 and the value is

    4*3 + 81*31*(6*30-1)
      = 12 + 81*31*179
      = 449481.

The leading term is 23328 k^3. No attempt is made to optimize the large constant, choose alternative long-fan centers for different caps, or sharpen the rectangle overlay in low k. The point is the FINITENESS uniformly in all convex parent vertex counts and all metric degenerations. A minimal Jordan witness gives the same bound with k=d_J. In particular

    G_conv(1)=1,  G_conv(2)=2,
    4 <= G_conv(3) <= 449481,
    G_conv(k) <= F(k)=O(k^3) for every k>=2.

The lower bound G_conv(3)>=4 is convex R03 CONVEX-16. We have not determined the exact value of G_conv(3). The result gives an O(k^2) bound on d_poly/d_J within this class for each given k, not a constant bound uniform over k.

The proof resolves the specific missing step in R9 CONVEX-CORE-REDUCTION: bounded vertices alone were insufficient, but preserving the diameter endpoints adds only bounded cut complexity, and the original Jordan count controls the diameter ratio. LONG-FAN RECTANGLE converts this combined information to an actual dissection. The cores need not possess the original witness or share any of its motions. No limitation on original residual holonomy or return-word lengths is imposed.

## 6. Extension limits for nonconvex parents

The general physical point-component theorem and the diameter budget apply without convexity. The core method also has the following conditional extension: whenever a finite list of matched exterior caps (possibly from nonconvex parents) can be removed with exact closed coverage, disjoint interiors, and convex positive-area residual cores containing the chosen original diameter endpoints, with the counts of (4) and (5), Theorem 5.1's construction works unchanged. More generally, §4.2–4.4 requires only triangulations of the two equal-area residual cores having bounded counts and a common lower bound on the longest side of every triangle as a fraction of max(D_S,D_T). Convexity supplied those hypotheses automatically through LONG-FAN; we do not claim such triangulations exist for arbitrary nonconvex cores.

There are two distinct obstacles to a general extension:

1. The chord between endpoints of a contiguous nonconvex exterior arc can leave the parent, or its hull can cross other exterior arcs. The cap removal then need not be a valid partition. Even if both parents have matching exterior arcs, their convex hulls need not give disjoint removable regions. R9's nonstraight-cross-return proof itself used the convex side condition. We do not discard signed caps or overlapping hulls as if they were actual pieces.
2. Even if one somehow obtains equal-area bounded-vertex simple nonconvex cores retaining the original diameters, diameter ratio alone does not guarantee a bounded polygonal dissection number. The following explicit negative control demonstrates that failure.

**Proposition 6.1 (THIN-ARM CONTROL).** For N>=2 let

    P_N=[0,1]^2 union ([1,N] x [0,1/N^2]),
    A_N=1+(N-1)/N^2,
    Q_N=[0,N] x [0,A_N/N].

These are simple equal-area polygons (P_N is the square with one rectangular arm glued along a proper side segment, with a fixed number of vertices). Their diameter ratio is bounded by two in both directions: D(P_N)=sqrt(N^2+1), and D(Q_N)=sqrt(N^2+(A_N/N)^2). Yet d_J(P_N,Q_N) and hence d_poly(P_N,Q_N) tend to infinity.

Proof. Every source owner in ANY Jordan witness has a congruent image in the thin rectangle Q_N, so is contained in some infinite strip of width A_N/N. The area of its intersection with the unit square is at most sqrt(2) A_N/N: integrate in the transverse strip coordinate, each parallel line meets the unit square in length at most its diameter sqrt(2). Exact cover of the unit square and finite area subadditivity yield

    1 <= k sqrt(2) A_N/N,

hence k>=N/(sqrt(2) A_N), which diverges. This uses no null-boundary-area assumption. QED.

This proposition is NOT a fixed-k counterexample; its Jordan counts already diverge. Its role is to prevent an invalid conclusion from bounded vertex count plus diameter ratio for arbitrary nonconvex residual cores. The original parent Jordan witness supplies further constraints, but we have not transferred enough of them to a general nonconvex residual core. In particular no general finite bound on G(3) follows from Theorem 5.1.

## 7. BUDGET-EXPOSED-TAG: exact actual-motion forcing above saturation

This section is independent of the convex upper theorem. It addresses the other direction of the research: can additional motions be controlled without assuming the list is saturated? We give a new positive forcing principle in a particular nonconvex family. It avoids the word-versus-actual-motion gap of R9 BUDGET-WORD, which with spare generators did not force a common center. It uses the finite outer ownership-switch budget rather than area dominance or a center assumption.

### 7.1 A realization with arbitrarily many tags in each of three groups

Fix a finite competitor budget K>=3. Use the R7 elementary sector exchange, uniformly scaled down so that both base parents are contained in the open disk of radius 1/4 about O. More explicitly set

    L=pi/2, a=(sqrt(2)-1)L, b=L-a,
    p=lambda, q=(11/10)lambda, rho=lambda/2,

with 0<lambda<1/10. In notation e(theta)=(cos theta,sin theta), take source triangles B0=conv(0,p e(0),q e(a)) and C0=conv(0,q e(a),p e(L)). Their two moving images by R_b,R_(-a) are the target baseline. Both bases are in the disk of radius 1/4. The stationary inner radius-rho sector, and the two outer caps, form the R7 three-Jordan witness; the two base triangles give a two-polygon baseline. All outer nonradial edges lie beyond rho by the bisector projection bound from R7.

For each group A (stationary), B (R_b), C (R_(-a)) take

    m=4K-1

square-and-stem tags, each square having half-side one. As in R7 §3 and §6, choose A mouth centers at distinct increasing positions strictly between 0 and rho on the positive x axis. Choose A center vectors u_alpha in the open fourth quadrant with strictly increasing ratios u_x/(-u_y) in their label order. For B and C choose center vectors in their respective open angular sectors, with norms bounded away from zero and infinity. Their mouths lie at the intersections of the corresponding rays with the nonradial base edges, beyond rho. Put p_alpha=R u_alpha for a large R. Orient each square with axes along and perpendicular to its stem from mouth to p_alpha, and attach it by a thin positive-width quadrilateral stem along a proper segment centered on the inward square side. The target attachments are exactly their images under the intended map f_i, which is id,R_b,R_(-a) according to group.

Require the following finite strict generic conditions:
- all source center-ray lines distinct, all target center-ray lines distinct (parallel unoriented directions excluded); every triple in each group noncollinear;
- no source pair of distinct labels and target pair of distinct labels have the same center distance in the u-scale except the SAME unordered pair of labels within a single group.

These follow by the same nonzero-polynomial avoidance argument as R7: independent variables for the centers, determinant and noncollinearity polynomials nonzero; a pair-distance equality with different unordered pairs has a variable appearing quadratically only on one side, and for the same unordered pair in different groups the squared-distance difference is a nonzero bilinear polynomial since their rotation matrices differ. The ordered-slope and sector constraints define a nonempty open set. The finite union of forbidden polynomial zero sets cannot cover it. We may choose generic rational u coordinates in the resulting open set. This is existence for each finite K; no numerical limit is a parent.

For sufficiently large R, the A center segments from the ordered mouths are disjoint, by comparing x coordinates at each common value of -y (the slopes converge to the distinct ordered ratios). The other segments occupy distinct rays in the open sectors, and all attachments can be made disjoint, including at the mouths. The target B,C rays are in their reordered angular sectors, A unchanged. Correct target center neighborhoods of any prescribed FIXED radius around each transformed tag miss all other attachment supports for large R: the distance to any other supporting ray line is a positive constant times R, and all stems lie in bounded neighborhoods of their own ray lines (mouths bounded and stem widths bounded). The base is bounded as well. These facts hold in each placement, with a finite set of generic margins. Require also that every forbidden distance difference and every pair of distinct centers is separated by a strict margin >4 sqrt(2) in the actual R scale. This is possible by scaling the finitely many nonzero differences. Every actual triple of distinct group centers gives the NEAR estimate of §7.3; choose R large enough for all finitely many triples. Finally choose all positive stem half-widths eta so small that the total transverse strip width 2eta is strictly less than 1/(4 sqrt(2)), and all separation and mouth properties hold. These choices are compatible since after fixing R all center segments and mouths have the strict separations of the R7 geometry. The exact strip for a stem is the intersection of a strip about its center line, the outward halfplane of its base edge and the halfplane terminating at the square's inward side; it is a bounded quadrilateral. Its width may be reduced further as needed. The full attachment including the square is in a strip of width 2 parallel to the stem.

As in R7, gluing along proper nondegenerate boundary segments gives simple polygon parents and three decorated Jordan owners. There is no zero-width connection. All exposed square boundary arcs are pairwise disjoint in the physical parent exterior, since the entire attachments are disjoint. The intended maps are exact, and the one-sided notch repair of R7 §6.3 works for all A mouth intervals, with B,C tags on the outer edges, regardless of their increased counts. Thus the parents have d_J<=3 and d_poly<=4.

The total area away from the squares can if desired be made small, but no such area inequality will be used in the new forcing lemma. The only metric smallness used in the next step is the small base radius and the strip widths of the stems.

### 7.2 Uncut exterior arcs must give geometric tag matches

For a tag K_alpha, let J_alpha be its exposed exterior arc: the square boundary minus the relative interior of its stem-attachment segment on the inward side. This is one compact proper arc of the parent exterior and contains all four square corners. Its convex hull is the whole square. It includes two consecutive outer corners (at distance two), each with both adjacent straight boundary arms of length at least 1/4. The latter arms are unaffected by the inward mouth.

**Lemma 7.1.** For ANY isometry g with g J_alpha contained in the target parent, g K_alpha meets at least one target square.

Proof. Suppose not. Then g J_alpha lies in the base together with the thin stems but misses ALL target squares. Of the images of the two indicated outer corners, at least one has norm at least one, by the triangle inequality since their distance is two. The image of the union of its two length-1/4 perpendicular arms stays outside the disk of radius 3/4 about O, so it misses the base (inside radius 1/4). It is connected and lies in the finite union of mutually disjoint closed target stems. It must lie in just one stem: each stem is positively separated from all the others, since the stem quadrilaterals and their mouths are disjoint compact sets. But any strip containing a right-angle pair of arms of length 1/4 has width at least 1/(4 sqrt(2)). For any unit transverse normal n, the two perpendicular unit arm directions e_1,e_2 satisfy max(|n dot e_1|,|n dot e_2|)>=1/sqrt(2). The projection span of the common endpoint and the two arm endpoints is therefore at least that lower bound on width. This contradicts the chosen strictly smaller stem width. QED.

Now consider any Jordan witness with j<=K pieces. Its physical source multi-sites, including the exterior disk, number at most 2j-2 by the R1 incidence inequality (for j=1 there are none). At most 2K-2 of the pairwise disjoint exposed tag arcs can contain any such multi-site. Every other exposed arc has a single owner throughout: every point is an ordinary exterior point with locally constant real neighbor and the arc is connected. The entire closed arc belongs to that owner by closedness. Lemma 7.1 applied to its actual map shows that this particular tag has a geometric match. This is stronger than merely using area to obtain some geometric match of a tag; the entire exposed arc is owned by a single actual source piece. We do not require its entire interior square to be owned by that piece.

In EACH group there are m-(2K-2)>=2K+1 uncut exposed arcs. Among at most K actual owner pieces, at least one owner thus contains at least three of these uncut arcs in that group. Its actual map g matches their three squares by Lemma 7.1.

### 7.3 Three exposed matches force the actual isometry

For unit half-side squares, a geometric intersection of gK_alpha with K'_beta implies

    ||g(p_alpha)-p'_beta|| <= 2 sqrt(2).

Center separation >4 sqrt(2) makes the match relation a partial injection (use the source square diameter and the distances to target centers; also apply the inverse). The distances of any two matched centers differ by at most 4 sqrt(2). The generic strict margins then imply that the unordered matched label pair is precisely the same source/target pair in a single original group. For three distinct matches, applying this to all three pairs forces each label to match its own corresponding target label. Thus the three chosen exposed arcs' centers are individually matched to f_i p_alpha.

As in R7/R8, if g(x)=A x+t with A orthogonal and f_i(x)=V_i x, subtract the center estimates at one label from the estimates at the other two. Their independent difference vectors in the u-scale form a basis, so

    ||A-V_i|| <= C/R,   ||t|| <= C'

with constants for that triple independent of R and the stem widths. On the fixed-scale disk containing the tags, ||g(x)-f_i(x)|| is bounded by another constant independent of R. Take maxima over the finitely many triples. These are the bounds used when choosing R in §7.1; they do not require an exact match at any center or a known determinant of g.

Every one of the THREE exposed arcs is contained in its actual owner, hence its image is contained in the target parent. The correct-center neighborhood isolation of §7.1 now puts the whole image arc in its own intended attachment: the neighborhood misses the target base and every other stem or square. Define h=f_i^(-1)g. We have h J_alpha subset E_alpha for those three labels, where E_alpha is the full original attachment. Since conv(J_alpha)=K_alpha, taking projections to the transverse direction n_alpha shows that h J_alpha has precisely the same width as h K_alpha. The whole attachment is contained in its strip of width two. Thus

    width_(n_alpha)(hK_alpha) <= 2.

The linear part of h is within distance <1/2 of identity for sufficiently large R. An orientation-reversing plane orthogonal map has eigenvalue -1, so h cannot be orientation reversing. Its linear part is a rotation of absolute angle phi<pi/2. In the square's transverse direction the width is 2(|cos phi|+|sin phi|); for nonzero phi in that range it is strictly larger than two. Hence phi=0. Now h is a translation, and containment of the arc's projection (whose convex hull is the full transverse interval of the original square) in the identical width-two strip implies zero transverse component of that translation. The three stem directions include two nonparallel ones (for A their directions converge to distinct ray directions; for B,C they are exactly the distinct rays). Their normals span the plane. Thus the translation is zero, and h=id, i.e. g=f_i.

No inverse ownership, target-piece count, or exact full source-square ownership was used. The argument is also valid if an additional piece owns a portion of a matched square's interior or cuts tiny parts of other markers. The key is that with a bounded number of pieces it cannot interrupt ALL the many disjoint exposed boundary arcs. This addresses a specific weakness in using only the previous full-square forcing outside a saturated budget.

**Theorem 7.2 (BUDGET-EXPOSED-TAG).** For each finite K>=3 the constructed R7-based simple polygon parents admit three Jordan pieces, and every Jordan witness of count <=K has the three EXACT prescribed isometries id,R_b,R_(-a) among its ACTUAL individual motions. This includes arbitrary new maps and orientation-reversing competitors. The theorem does not say that extra maps must be centered, nor that there is only one piece per prescribed map when the count exceeds three. Its statement is about actual motions, stronger than mere membership in a relative group.

The same proof of forcing works for a different finite marker family with intended arbitrary distinct isometries if the stated pair-distance genericity, thin tag-free base/stem containment, exposed-arc ownership budget, noncollinear triples and two nonparallel stem directions and correct-neighborhood isolation are realized. For an intended reflection the composition f_i^(-1)g is near identity and the same width proof applies. The present explicit realization is for the R7 rotations, not a claim that every witness (including hidden interior owners) permits those attachments.

### 7.4 Exact minima and why this does not yet give a larger ratio

With at most two pieces the three distinct intended motions cannot all occur, so d_J=3. In a three-piece polygonal witness the list is exactly the three intended maps. The stationary piece contains at least three exposed A arcs by the above pigeonhole argument. R7 POLY-FOLD for the stationary appendages says the stationary polygon is contained in the union of their four quarter-turn copies, each a separated compact component. This follows by subtracting the two folded cover identities and using that a bounded polygonal step function invariant by the irrational rotation is zero. Each A attachment is in x>0,y<=0 and touches only the positive x bounding axis; distinct attachments are disjoint and their four rotated copies are separated as in R7. The stationary piece is connected, but meets at least three different original attachment components via the exposed arcs. Contradiction. Thus d_poly>=4. The explicit four-piece notch repair of R7 §6.3 was already checked for this geometry in §7.1, giving d_poly=4.

This family forces old individual maps even at larger budgets, but a fourth map that need not touch any exterior marker can still perform the local interior repair. It is therefore not an example of a stronger unrestricted gap. Convex R03 WORD-BUDGET and R9 ANGLE-AREA give additional constraints for certain centered competitors, but the remaining problem is to exclude all extra repairs, including noncentered and reflected ones. The marker theorem alone does not do so. In particular even forcing all old motions at count K does not force the relative group to be the old one.

## 8. Status of the quantitative problem

- General unrestricted lower theory remains G(1)=1, G(2)=2 and G(k)>=floor(4k/3) for k>=3 by R1 and R8. R8's unbounded additive difference and required linear coefficient >=4/3 remain valid. No new example with ratio >4/3 is obtained.
- The major new upper theorem is for ALL convex parents with any k-piece Jordan witness: G_conv(k)<=4k+81(12k-5)(24k^2-12k-1), in particular G_conv(3)<=449481. This resolves finiteness in that full convex class, not the exact values, and not the boundedness of its ratio across k. It is a constructive bound, not just a metric necessary condition.
- The new sharper common-center kernel-class upper is 4k-4 or 4k-3, improving R9's 6k-6 or 6k-5, and applies also to nonconvex star-shaped parents. It does not cover arbitrary common-center witnesses when the center lies outside the kernel, nor noncentered arbitrary simple parents.
- The general cross-return theorem and diameter budget are unconditional in the Jordan model. The new convex-core proof preserves diameter through only four added endpoint refinement operations, allowing the original Jordan witness to control the residual shape without transferring its individual owners.
- BUDGET-EXPOSED-TAG supplies a concrete exact actual-motion forcing principle with spare pieces, stronger in its realized nonconvex family than merely forcing a word. It does not defeat the known four-piece repair.
- Still unresolved: finite upper bound for unrestricted G(3) over all simple polygon parents, finiteness of G(k) in general, ratio >4/3, and boundedness/unboundedness of the unrestricted ratio. The convex theorem rules out fixed-k unbounded convex examples but neither proves nor refutes fixed-k unboundedness in the general nonconvex model. The nonconvex thin-arm control is explicitly NOT such an example.

Proof status: elementary connected-graph counting, finite exterior arc pairing as pinned, exact convex cap removal, diameter/width/inradius estimates, explicit triangle and rectangle dissections and convex layered overlay, finite generic remote-marker construction and local width estimates. The numerical substitution for k=3 was checked by integer arithmetic (12+81*31*179=449481). The new upper bound is not a computational search or a numerical approximation to a Jordan witness. All original arbitrary Jordan covers are used without a null-boundary-area or smoothness assumption. No independent refereeing or Lean formalization has been performed. Only ROUND-10.md is added on the requested branch; previous rounds, other research branches and Context are not modified.
