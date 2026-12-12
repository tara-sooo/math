# Curved versus polygonal dissection minima — Round 09

2026-12-13 JST. Vertex-independent bounds in the common-center radial class, two-sided repair, and motion constraints above saturation.

## 0. Results and limitations

The ambient model is unchanged: the two parents are equal-positive-area simple polygons, the Jordan pieces are arbitrary closed Jordan disks, each piece may use any Euclidean isometry including reflection, and both placements are exact closed covers with pairwise disjoint ambient interiors. In particular no rectifiability, tangent, null-boundary-area, or finite synchronization hypothesis is imposed on the input Jordan witness. Unless a restriction is expressly stated, the minimum d_poly is taken over all polygonal Jordan-disk dissections and all individual isometries.

**EXTERIOR-RETURN-COUNT (new general structural theorem).** Every k-piece Jordan witness, k>=2, between arbitrary simple polygon parents induces a finite pairing of the relatively open exterior boundary arcs after cuts at finitely many physical exterior points. Each paired arc is transported onto its partner by a finite word of actual contact switches and prescribed isometries. Pairs may join the same or opposite placements (and a self-paired interval is allowed). The TOTAL number of cut intervals on the two parent boundaries is at most

    B = sum_(both placements) sum_(multi-sites x) d(x)
      <= 12(k-1),

where d(x) counts all incident disks including the exterior disk. A sharper explicit bound by the number of path components of a finite marked-germ graph is given in §2. This count is independent of the number of parent vertices, the number of straight carriers, and the length of the transport words. The proof uses one-sided germs and their two partial involutions; it is not the assertion that the full residual orbit is finite.

**KERNEL-FAN (new linear constructive upper bound).** Normalize one actual isometry to identity. Suppose all relative motions fix a point O, and O lies in the kernel of BOTH normalized simple polygon parents (each segment from O to any point of the parent is contained in that parent). Convexity is NOT required. Then for every such k-piece Jordan witness, k>=2,

    d_poly <= B/2+1 <= 6k-5.

If O is interior to both parents, omit the +1, so d_poly<=6k-6. One can take the floor of a nonintegral displayed bound. The construction works also with relative reflections. Every nonradial exterior return joins opposite placements by the local side sign, and the union of the radial triangles over a returned arc is a single simple polygon (split at O if needed). This is a bound in terms of piece count alone in this subclass, not the earlier parent-edge-count CENTER-FAN bound. For a three-piece witness in this class it gives at most 13 polygons (at most 12 for interior center). If the witness is minimal, replace k by d_J in the formula. It does not assume that the original pieces themselves are star-shaped.

**CONVEX-CORE-REDUCTION.** Even without a common center, for convex parents every NONSTRAIGHT exterior return joins opposite placements. The convex hulls of the paired nonstraight arcs give at most B/2 congruent polygonal caps. After removing them the two convex cores have equal area and at most B exterior-cut vertices each (in fact their total number of cut points is <=B). If the cores have zero area, the caps already give a polygonal witness with at most 6k-6 pieces. For positive-area cores no uniform count for their dissection is claimed: a bounded number of polygon vertices alone is insufficient for a universal piece bound. This is a reduction, not a complete arbitrary-convex upper theorem.

**REFLECT-SPLICE-4.** The fourth-piece repair of R7–R8 extends to stationary appendages on BOTH radial boundary sides of a two-sector exchange, including arbitrarily many appendages, without a single common notch in just one of the moving sectors. Take a symmetric triangular inner sector D. The preimage under the two-sector exchange of D, minus D, is one polygonal disk W crossing the angular cut; reflection in the wedge bisector sends W onto the needed target difference. Two polygonal outer caps, D with all stationary appendages, and W give a four-piece polygonal dissection. The repair applies to arbitrary polygonal outer radial graphs satisfying the stated separation hypotheses, and to both rational and irrational exchange angles. Thus simply placing R7 stationary markers on both sides of its wedge is not a route to a five-piece lower bound when reflection is allowed.

**BUDGET-WORD and BUDGET-RIM.** For any prescribed finite competitor budget K>=3, lengthen the three independent circular-vertex blocks of convex R02 to 6K vertices each. Then EVERY polygonal competitor with <=K pieces, using arbitrary isometries and arbitrary new motions, has the three prescribed rotations in its actual relative group (with identity in the actual-motion coset). If the group has a common fixed point it must be the original O; in that case even allowing reflections and extra pieces, the three prescribed actual maps themselves occur. This extends the algebraic forcing past the original saturated three-piece budget. A general r-generator CENTER-FORCE lemma explains precisely the saturated implication and why it does not automatically persist with a spare generator.

**ANGLE-AREA (new necessary condition above saturation).** Given a centered direct-rotation Jordan witness, let A be the rational span of pi and its actual rotation angles. In any centered DIRECT polygonal witness, let r be the number of pieces whose rotation angle is outside A. The rational dimension t of their angle classes modulo A satisfies

    t <= r-1  if r>0.

More strongly the positive areas of those pieces satisfy the rational linear system of their angle classes; if t=r-1 all their pairwise area ratios are rational. In particular a lone new centered direct rotation outside A is impossible. If the three actual prescribed motions of a BUDGET-RIM family are present, a fourth direct centered motion must have angle in Q pi + Q a + Q b. Two genuinely new angle classes require a rational dependence of opposite signs and a rational area ratio. Reflections and noncentered motions are not excluded by this last theorem.

**Unrestricted numerical status.** We do NOT obtain a pair with d_J=3 and d_poly>=5, a ratio greater than 4/3, or a universal bound for arbitrary simple polygon parents. The R8 exact family still gives G(k)>=floor(4k/3) for all k>=3 and unbounded unrestricted additive difference. The present new upper bounds concern specified witness classes, not all witnesses with a fixed minimum. The questions G(3)=4 versus G(3)>4, finiteness of G(k) for arbitrary fixed k>=3, and boundedness of the unrestricted ratio remain unresolved. We have investigated both the repair and forcing directions; the new results are quantitative partial progress, not a determination of the requested general suprema.

All proofs below are paper proofs. No Lean formalization, independent refereeing or literature-priority claim is made. No external existence theorem about interval exchanges is needed.

## 1. Fixed inputs and conventions

- [Equivalence R8](https://github.com/tara-sooo/math/blob/1379a5e0b6c501a196ddf05297258a875862c086/research/curved-polygonal-dissection-equivalence/ROUND-08.md), blob 1a581a6d1cadf4cf6fa82f2f75cabeb99bc68af8, §§2–6: EXACT-AMPLIFICATION, COLUMN-EXCLUSION, ONE-SIDED-FORCE, LOCAL-FOLD, SPLICE-4. We retain its exact unrestricted counts 3n+s,4n+s; no additivity for arbitrary examples is assumed.
- [Equivalence R7](https://github.com/tara-sooo/math/blob/32cf976a02aac9365e2e7fd4a04abc3ff759144e/research/curved-polygonal-dissection-equivalence/ROUND-07.md), blob 7cced75fa85213a91b4151459c096fc7ab10ce59, §§2–6: THREE-GAP, POLY-FOLD, ROTATIONAL TAG-FORCE, MARKER-FAMILY, and one-sided notch repair.
- [Convex equivalence R2](https://github.com/tara-sooo/math/blob/f15b955a85fc7b523d12233eff12d8b633afc6ae/research/convex-polygon-dissection-equivalence/ROUND-02.md), blob e68c5f3bd05667cb49ebcad3357515dacef36ebc, §§2–7: CONVEX-THREE-GAP, ANGLE-ORBIT, PARITY-FORCE, WORD-FORCE, CENTER-FORCE, RIM-FORCE, WEDGE-FOLD. It gives a convex d_J=3,d_poly=4 example, not a convex equivalence theorem.
- [Equivalence R1](https://github.com/tara-sooo/math/blob/ef369e075b06c29bd6dd6d85f8bf5deb18d1d974/research/curved-polygonal-dissection-equivalence/FINITE-SYNCHRONIZATION-AND-TWO-PIECES.md), §§2–3: finite multi-site incidence bound, ordinary boundary matching, finite straight-carrier selection, and diameter packing. We give the relevant details in §2 and §7. R1 Theorem A gives G(1)=1,G(2)=2.
- [Convex equivalence R1](https://github.com/tara-sooo/math/blob/eb2f0e213da71639371cd967a509946e061b3caf/research/convex-polygon-dissection-equivalence/ROUND-01.md), §§1–2: finite straight trace cancellation and CENTER-FAN. The latter's parent-edge bound is replaced here, under the kernel/common-center hypotheses, by a count of transported whole exterior arcs.

The branch head before this round was exactly 1379a5e0b6c501a196ddf05297258a875862c086. We use the fixed results at the indicated scope; no full prior-round re-audit was requested or undertaken.

For a plane isometry g and a set X, write gX for its image. For a polygon P, |P| denotes ordinary area. A Jordan disk is the closure of its connected nonempty interior. Intrinsic boundary occurrences mean points of the disjoint union of the k owner boundary circles, with owner tags retained. Source/target physical positions of a point are related by its owner's prescribed isometry. The two placements are called colors 0 and 1.

## 2. EXTERIOR-RETURN-COUNT for arbitrary simple parents

### 2.1 Finite multi-sites and one-sided ordinary neighbors

In each placement add the closed exterior disk on the sphere. A multi-site is a point belonging to at least three of these k+1 disks. Write d(x) for its total number of incident disks, counting the exterior if present.

For any finite collection of s such sites, draw a vertex in each disk and a vertex at each site; draw the incidence edges inside the corresponding disk by the images of radial segments under a Jordan-Schoenflies disk parametrization. The resulting graph is simple bipartite planar. For k>=2 its number of edges is at most 2(k+1+s)-4. Hence

    sum_x (d(x)-2) <= 2k-2

for every finite collection of multi-sites. Each summand is >=1, so there are only finitely many multi-sites and the same inequality holds for the entire set. This is R1 §2.1.

At each point of a real owner boundary there is at least one other incident disk: take points on its other side, use the finite closed cover and pass to a subsequence. No boundary point of one disk is interior to another because every neighborhood meets the first interior. At a non-multi-site exactly two disks meet, their boundaries coincide locally and their interiors occupy opposite local sides; all other disks have positive distance from the point. Thus on an open owner boundary arc without multi-sites in a given placement, the other incident disk is locally constant and hence constant. If it is another real owner, the arc matches a corresponding arc of that owner under the physical-coordinate identifications. If it is exterior, the arc lies on the exterior boundary.

In particular, on each physical exterior boundary the owner of any multi-site-free open arc is unique. There are at least two exterior multi-sites in each placement for k>=2: otherwise the exterior circle minus zero or one sites is connected and would have a single real neighbor throughout; closure would put the entire exterior Jordan curve on that one owner's Jordan curve, so the curves coincide. A Jordan circle cannot be a proper subset of another Jordan circle, and the owner's bounded disk would then equal the parent, leaving no interior for a second nondegenerate piece. This is also the exterior case of R1 §2.1.

Now mark, in intrinsic coordinates, ALL occurrences of physical multi-sites of EITHER placement, taking their finite union. We do not need to mark ordinary parent vertices. Such a vertex is an ordinary boundary point for the contact system unless it is a multi-site. A one-sided germ means one of the two intrinsic sides of an owner boundary at any point (use a circle parametrization, not a tangent). There are two germs at every occurrence, even for a wildly oscillatory arc.

For each color and every one-sided germ, a sufficiently short arc on that side avoids all multi-sites of that color apart from the endpoint. It has a unique other incident disk throughout by the ordinary-neighbor fact. If this disk is real, the isometric identification of the coincident local arc maps the germ to a unique germ on the partner owner. This is a partial involution on the set of all germs: the inverse is the same-color identification. If the other disk is exterior, leave the involution undefined on this germ. The germ is then terminal for that color. At a physical multi-site the choice is determined by the SIDE germ, not by the point alone, so there is no branching of this germ correspondence. This remains true if several tangent directions coincide or no tangents exist at all.

Form an abstract graph on the set of all germs, with one edge of color c for each defined partial involution pair. Distinct colors giving the same pair are parallel edges, counted separately. There are no loops because an interior partner is a different owner. The colored degree is at most one per color and the total degree at most two. Each connected component is a finite path, a cycle, an infinite one-sided path or a two-sided path, or an isolated vertex. An isolated vertex with both colors undefined has TWO terminal incidences, one for each missing color. In every component the total number of terminal incidences is at most two: follow either of the two possible alternating paths from any vertex; a terminal is an endpoint, and cycles have none. This argument concerns a possibly uncountable graph, but each component is countable and the degree statement is purely combinatorial.

### 2.2 Finite marked-germ budget

Let H be the finite graph whose vertices are the two germs at every marked occurrence (union of both placement lists). Include the same-color real-real germ edges at physical multi-sites of the USED color. We need not include additional edges whose endpoints happen both to have been marked in the other color. The graph H is a subgraph of the full germ graph and has degree at most two, parallel edges counted with their colors.

Let V_H,E_H denote its vertex and edge counts. At an interior multi-site with d real disks there are 2d real side germs and all pair up into d edges of that color. At an exterior multi-site with total d disks there are 2(d-1) real side germs. Exactly two are exterior germs, corresponding to the two outgoing sides of the physical parent boundary, each of which has a unique owner on a sufficiently short open boundary arc. The remaining 2(d-2) germs pair up into d-2 edges of that color. These counts use actual side-germ matches, not geometric angles.

A finite graph of maximum degree two with no loops has V_H-E_H noncyclic path components, isolated vertices included; each cycle contributes zero. A cyclic component of H is already degree two at each vertex in the FULL germ graph and therefore has no connection to an exterior terminal. Consequently the number of full germ components containing both a marked germ and a terminal incidence is at most

    C := V_H-E_H.

Indeed each such component contains at least one noncyclic component of H, and distinct full components contain disjoint ones. Now V_H is at most the sum of the germ counts over the two lists (a germ marked in both colors is counted at most twice in that sum), while the included edges at multi-sites of each used color are all distinct, with different colors counted separately. The preceding counts give

    C <= sum_(interior multi-sites, both colors) (2d-d)
         + sum_(exterior multi-sites, both colors) (2(d-1)-(d-2))
      = sum_(all multi-sites, both colors) d
      = B.

Since d>=3 implies d<=3(d-2), the incidence inequality gives

    B<=12(k-1).                                       (BUDGET)

The number of terminal incidences lying in full components with a marked germ is at most 2C.

### 2.3 Cut the physical exterior circles

A physical exterior point x in either placement has two outgoing exterior side germs, one on each side of its physical exterior circle, carried by their respective real owners. Each is a terminal incidence of that color. Declare x a cut point if at least one of these incidences lies in a full germ component containing a marked germ.

Both incidences then lie in such components. At a physical multi-site both outgoing germs are themselves marked. At an ordinary exterior point the two outgoing germs belong to the same real owner occurrence. If it is marked (because of the other placement), both germs are marked. Otherwise follow the alternating path from the first terminal until its first marked germ. Before this first marked occurrence, at every occurrence both sides have the same ordinary neighbor in the color being used, or both sides terminate at exterior. Thus the opposite germ follows the same point occurrences, with its opposite side transported by each isometry. Since the first path reaches a mark before terminating, so does the second. This proves the assertion without assuming that the later paths through the marked site coincide.

Every declared cut point therefore accounts for TWO distinct terminal incidences in the counted components. Distinct cut points, even at different colors on the same intrinsic germ, account for distinct incidences. If c_0,c_1 denote the numbers of physical exterior cut points, we have

    c_0+c_1 <= C <= B <=12(k-1).                       (CUT)

Every physical exterior multi-site is a cut point. In particular for k>=2 each exterior circle has at least two cut points, and its complementary open arcs are proper intervals with distinct endpoints. Their numbers are c_0 and c_1. On each such open interval there is a single real owner throughout and no marked occurrence on it.

### 2.4 Whole-interval return and termination

Start from any ordinary exterior point that is not a cut point. Move to the other placement using the owner's prescribed map or inverse. If the point is exterior there, terminate. If not, switch to the unique real partner at that physical point, then move to the other placement and repeat. In intrinsic coordinates this is the alternating point-match system with the next color specified. No marked occurrence can be encountered before termination: following either side germ would then connect the original exterior terminal to a marked germ, contrary to the cut definition. At every visited point both side germs therefore have the same ordinary point partner (or both are exterior).

For an entire open exterior cut interval J, the same sequence of owner matches or termination holds for all its points. This is induction on the steps. The first owner is constant; the image of the interval is a connected open intrinsic arc (an isometric copy of J). It contains no marked occurrence, by the point argument. In the color being used it has one constant ordinary neighbor or is entirely exterior. If it has a partner, transport the WHOLE interval and continue. No discontinuity inside J is possible. Endpoints need not avoid marked sites; they are recovered by continuity.

It remains to rule out infinite transport of this whole open interval. Use states (owner occurrence, next color). The ordinary transition, wherever defined, is injective, with inverse the previous-color involution. The initial states for J have no predecessor: the previous color is exterior. Thus if two forward iterates of initial states coincide, they have equal iteration numbers and identical initial states. To see this, invert the shorter number of steps. If iteration numbers were different an initial state would have a predecessor, impossible. Equal iteration numbers give equality of the initial states by injectivity.

If J never returned, its infinitely many interval copies at steps with the same next color would have pairwise disjoint relative interiors on each intrinsic boundary circle. Otherwise the overlapping occurrence with the same next color would violate this injectivity argument. There are only k circles and two colors. The copies all have the same positive Euclidean diameter, since each transport is an isometry. Finitely many parametrized compact Jordan circles cannot contain infinitely many subarcs of diameter at least a fixed positive number with disjoint relative interiors: uniform continuity of their circle parametrizations gives a positive lower bound on the parameter lengths of such arcs. This is the diameter-packing argument of R1 §3. Hence the whole interval returns after finitely many steps.

The resulting exterior interval J' is a full cut interval, not a proper subinterval. Its interior avoids cut points: both sides of a point on J' follow the reverse finite unmarked trajectory to the original exterior endpoint, so neither terminal incidence lies in a component with a marked germ. Thus J' lies inside some open cut interval K of the returned placement. Apply the whole-interval return argument to K. On J' its return is exactly the inverse path, so by constancy on K this inverse word maps all of K into the cut interval J. Since it already maps J' onto J and is injective, K=J'. The same reasoning covers a return within the starting placement. At the endpoints the transport extends as an actual plane isometry by continuity.

**Theorem 2.1 (EXTERIOR-RETURN-COUNT).** The c_0+c_1 exterior cut intervals of arbitrary simple polygon parents are paired by the just-described involutive return, with c_0+c_1 bounded by (CUT). Each partner arc is the image of its whole open arc by a finite word of actual contact identifications; its closure is mapped onto the partner closure. Same-placement pairs, including possible self-pairs, are permitted in this general statement.

This theorem gives a count of exterior intervals, not a bound on the return-word length or on the number of segments in a transported polygonal exterior arc. In particular it does not imply finite full nonlinear synchronization. Internal components with no exterior return can still support infinite residual dynamics. The proof deliberately never estimates the arclength of an arbitrary owner boundary.

### 2.5 Side parity of a return

In physical coordinates, start on an exterior arc of a real owner. Every transport to the other placement is an isometry of that owner's boundary and its local interior side. Every real-real contact switch changes the side of the shared ordinary arc occupied by the owner, because the interiors are disjoint. On a small nondegenerate straight subsegment away from endpoints and ordinary corners, record this side as one of the two halfplanes. After m interior switches the terminal owner is on the transported original side for even m and the opposite side for odd m.

The ending exterior arc is in the opposite placement iff m is even: the initial transport goes to the other placement, and each switch is followed by one more transport. Therefore a same-placement return reverses the local interior side after comparison by the final isometry. This statement is valid with reflections, which transport both the line and its chosen halfplane.

## 3. KERNEL-FAN: a piece-count-only upper bound

Normalize the target by the inverse of the first actual motion, so all relative motions fix a point O, and translate coordinates to O=0. Assume that the kernel of each normalized simple polygon parent contains O. Here kernel means the set of points from which every point of the polygon is visible by a contained closed line segment; it is not assumed that the owner disks are convex or star-shaped. Every return word from §2 now fixes O.

Call an exterior straight segment radial if its supporting line passes through O. A nonradial exterior segment of a star-shaped parent has O on its local interior side: for a point in the relative interior of that segment, the segment toward O stays in the parent and, since the supporting line misses O, points toward O immediately lie in the interior halfplane. This side property is all that is needed in the following matching argument.

### 3.1 Nonradial arcs must return across the two parents

If a returned exterior interval contains a nonradial segment, its partner contains one as well, since the return isometry fixes O. The local owner interior side at both ends of the return is the exterior parent's side containing O (away from the finite multi-sites). As every transport fixes O, the transported side containing O is always the side containing O. Thus the two exterior sides agree after transport. By §2.5 the number of interior switches must be even, and the return joins OPPOSITE placements.

An interval with only radial segments has a radial-only partner and will contribute no positive-area fan piece. It may return within one placement; nothing is inferred about it beyond the general return theorem. The number of paired intervals containing a nonradial segment is at most

    (c_0+c_1)/2 <= C/2 <= B/2.

### 3.2 Radial fan over an exterior interval is a polygonal disk

For completeness, the following elementary fan facts also cover nonconvex simple star-shaped polygons and radial boundary edges.

Take any simple polygon P with O in its kernel. Subdivide its finite boundary edge list at all the exterior cuts, and at O if O is a boundary point on an edge. For every nonradial subsegment e, the closed triangle conv(O,e) is nondegenerate and contained in P by the kernel property. Two distinct such subsegments have disjoint open angular intervals seen from O: otherwise a ray meets both relative interiors at different radii. Because the ray intersects P in a closed interval from O to its last point (or just O), a transverse crossing of the parent boundary before the last point is impossible. A line not through O crosses the ray transversely at a positive radius. This proves the claim and disjointness of triangle interiors.

These triangles cover P exactly. Rays avoiding the finitely many vertex directions and radial supporting lines have their last point, whenever the ray contains interior material, on the interior of a nonradial segment, so all their points in P lie in a triangle. Such rays cover a dense subset of int P; their finite closed triangle union is contained in P and contains its closure P. This also handles the finitely many exceptional rays. No isolated positive-length radial boundary portion outside the triangle union can remain, because P is regular closed.

Consider a contiguous exterior arc whose relative interior avoids O, and take the union of its nonradial triangles (if none, discard it). This union is a simple polygon. To see it carefully, use the positive boundary orientation. On each nonradial edge the angle about O strictly increases along the oriented edge: writing a local position x and edge tangent t, the condition that O lies strictly on the interior (left) side is det(t,-x)=det(x,t)>0. On radial edges not passing through O the angle is constant. On the arc choose a continuous angle lift (at an endpoint O take the one-sided ray direction). Consecutive nonradial triangles have consecutive angular intervals; intervening radial boundary edges have constant angle, with positive endpoint radii for the nonradial segments. The total angular span is at most 2pi by disjointness of the open angular intervals just proved.

If the span is less than 2pi, successively glue the triangles in boundary order. The next triangle meets the previous union exactly along the closed radial interval from O to the nearer of the two relevant positive-radius endpoints, since no other earlier angular interior or nonadjacent ray is shared. This is a nondegenerate proper boundary segment of both regions. Their union is again a polygonal Jordan disk by concatenating the complementary boundary arcs. Induction gives one polygonal disk, even if there are radial jumps in the outer radial graph. The first or last radial-only part of the arc need not itself contribute a triangle. If the span is 2pi, no other boundary arc contains a nonradial interval of positive angle; the fan union is the whole parent by the exact-coverage fact. It is also a polygonal disk. An arc avoiding O but having O as an endpoint is covered by the same reasoning: all actual nonradial triangles have endpoints of positive radius. For O on the boundary of a simple polygon the local exterior contains a nonempty angular sector, so the entire fan cannot have angular span 2pi in this case.

If an exterior interval contains O in its relative interior, its radial triangle fan may meet at O across a missing angular sector. Split that interval at O before forming a piece. Its partner is also split at O, because the return fixes O. At most one source exterior interval contains O in its relative interior; if it is a radial-only interval no extra piece is necessary. This adds at most one paired fan piece. If O is interior to both parents, no split is needed. O is a unique physical point on either simple boundary when it belongs to that boundary; no assumption on the equality of the individual owner incidences at O is needed.

### 3.3 Construction and bound

For every nonradial cross-placement returned interval (split at O as above) take the union of its nonradial triangles as one polygonal piece. Its return isometry maps this entire union to the fan union over the corresponding target interval, since it fixes O and maps the exterior arc onto its partner. A source subsegment may map to a subdivision of a target edge; subdividing a segment does not change its triangle union. Thus there is exact congruence of the fan pieces.

They cover the two parents exactly and have disjoint interiors by the radial-fan facts. For disjointness of fan-piece interiors, any interior overlap would be open and meet the interiors of two distinct underlying triangles, which was excluded. Radial-only arcs are discarded; the finite closed union of nonradial triangles still covers every boundary point.

**Theorem 3.1 (KERNEL-FAN).** For a k-piece Jordan witness, k>=2, with a global common fixed point of the normalized relative motions belonging to both parent kernels,

    d_poly <= floor(C/2)+1 <= floor(B/2)+1 <= 6k-5.

If O is interior to both parents, omit the added 1. The final actual maps after restoring normalization are the appropriate composed isometries from the original relative group followed by the original base motion. Reflection is allowed. The construction does NOT require that the original k maps individually be retained, that the original piece areas be retained, or that the original contact graph be retained.

For k=1 congruence gives one piece; for k=2 the existing exact two-piece theorem is stronger. At k=3 the new general kernel-class upper is 13 (12 for an interior center). This is a genuine vertex-independent linear bound even for nonconvex star-shaped parents. It is not a bound for G(3) on arbitrary parents: for example the remote-marker parents of R7 need not be star-shaped about their exchange center, and arbitrary minimal three-piece witnesses need not have any common center at all.

The distinction from earlier CENTER-FAN is the number of pieces: a single returned exterior arc may have arbitrarily many vertices, but its whole fan is one polygon. Counting returns by multi-site resources rather than counting parent edges removes vertex complexity from the stated bound.

## 4. CONVEX-CORE-REDUCTION without a common center

The exterior theorem has a useful independent corollary in the arbitrary-motion convex class. It does not require a common fixed point or radial coordinates.

Let S,T be convex. A nonstraight exterior interval closure J has a convex hull of positive area contained in its parent. Since J is a contiguous arc of a convex polygon boundary, the hull is the cap bounded by J and its endpoint chord. Choose one nondegenerate straight subsegment of J for which some point of J is off its supporting line; such a segment exists if J is nonstraight. The hull has points strictly on the parent interior side of that line.

Suppose this arc returned to the same placement. By §2.5 the terminal parent interior side is opposite the transported original side. Yet the return isometry takes the convex hull of J to the convex hull of the returned arc; all points of that hull are in the terminal convex parent, and some are strictly on the transported original side of the image line. This is impossible. Thus every nonstraight return joins the opposite placement. Its partner is also nonstraight, and their caps are congruent. Straight intervals may return to the same placement and their caps are degenerate; discard them.

In each convex parent, the chords between consecutive exterior cut points in cyclic boundary order give a convex core, the convex hull of the cut points, and the caps along the exterior intervals. Their closed union covers the parent, and interiors are disjoint. For a positive-area core this follows directly from convexity: each nondegenerate cap lies on the outer side of its endpoint chord, all other cut points and other exterior arcs lie on the opposite closed side, and the core is the intersection of the inner halfplanes of its consecutive chords. If the core is degenerate with only two distinct cut points, their chord divides the parent into the two boundary caps (one may be degenerate). With more collinear boundary cut points, they must lie on a common boundary face, since a line passing through the interior of a convex disk has only two boundary intersections; the wraparound cap is then the whole parent and the other caps are degenerate. These exhaust the degenerate cases. Redundant collinear points may be suppressed.

**Theorem 4.1.** An arbitrary k-piece Jordan witness between convex polygons, k>=2, yields at most B/2<=6k-6 cross-placement congruent nondegenerate convex polygonal cap pairs. After removing the caps, the remaining convex cores have equal area and their total number of listed cut vertices is at most B<=12k-12. If their area is zero, the caps alone give a polygonal dissection of the original parents with at most 6k-6 pieces. If their area is positive, any polygonal dissection of the cores, together with the paired caps, gives a polygonal dissection of the original parents.

This is an actual bounded-vertex reduction plus an explicit cap count, but NOT by itself a universal upper bound in terms of k. Two equal-area convex polygons of fixed vertex count may require arbitrarily many pieces (compare a very long thin rectangle with a unit square: each piece has diameter at most sqrt(2), and a connected union of j such pieces has diameter at most j sqrt(2)). No bound on the requisite aspect/diameter comparison of the residual cores has been proved here from the original Jordan witness. Nor have we proved that the two cores inherit a Jordan witness of bounded count. These are the precise remaining gaps in using the reduction for a general upper theorem. The kernel theorem avoids them by coning the returned exterior arcs directly.

## 5. REFLECT-SPLICE-4: a two-sided repair

This construction is independent of the general return theorem. It extends the R8 SPLICE-4 notch mechanism; it is not a theorem for arbitrary three-motion witnesses.

### 5.1 Setting

Choose a,b>0 with L=a+b<pi, and write e(theta)=(cos theta,sin theta). Let B0 and C0 be simple polygonal sectors about zero with respective angular intervals [0,a] and [a,L]. More explicitly assume they have continuous positive outer radial functions on their closed angular intervals, piecewise given by nonradial line segments, and each radial slice is the full interval from 0 to that outer radius. The two outer radii at the shared split ray may differ; their radial segments still overlap from zero by a nondegenerate interval. Assume the source and exchanged target baseline unions

    S0=B0 union C0,
    T0=R_b B0 union R_(-a) C0

are simple polygons. The radial hypotheses ensure the angular intervals exchange without interior overlap. Choose r>0 strictly below all outer radial lengths in the two sectors; thus the whole closed radius-r wedge lies inside both baselines. This is satisfied by the R4/R7 triangles with r<=rho, and by the two central polygonal sectors of convex R02.

There may be stationary polygonal appendages E along BOTH outer radial sides (angles 0 and L), and other polygonal appendages E_B,E_C attached to the respective moving sectors. Require exact simple polygon parents after attachment in both placements, disjoint interiors, and correspondence by id,R_b,R_(-a), respectively. The moving attachments and their mouths must stay away from the radius-r interior repair (it is enough to attach on outer edges strictly beyond r). For the stationary attachments require that D union E is a simple polygon, where

    D=conv{0,r e(0),r e(L)}.

For example this holds for any finite number of mutually disjoint appendages attached along distinct proper mouth segments contained in the relative interiors of the two radial sides of D, otherwise outside the baseline. It also holds for the two polygonal wings of convex R02 that share radial boundary segments with D and do not intersect each other except at zero. The assumption is expressly a Jordan-gluing condition; it excludes attachments whose mouths are inaccessible to D.

### 5.2 The symmetric triangular profile

For theta in [0,L], the radial length of D is

    f(theta)= r cos(L/2)/cos(theta-L/2).

It is positive and continuous, with f(0)=f(L)=r and f(L-theta)=f(theta). Regard f as a continuous periodic function of period L. It is a strictly decreasing function of the circular distance to 0 on the interval of distances [0,L/2]: the distance increases as theta runs from 0 to L/2 and the displayed denominator increases strictly. Consequently

    f(theta+b)>f(theta)

iff theta on the length-L circle is closer to a=-b mod L than to 0. In the real representative interval [0,L] this is precisely

    a/2 < theta < (a+L)/2.

The two equality points are the midpoints of the two circle arcs between 0 and a. At theta=a the inequality is strict; at theta=0 and L it is reversed. This is ordinary circular distance, not a claim about a nonperiodic Euclidean angular coordinate.

Let J be the baseline angular exchange theta -> theta+b mod L, with the radius unchanged. Its two branches are R_b on [0,a] and R_(-a) on [a,L], ignoring the finitely many cut rays in set equations modulo area zero. Define W as the closed region between radial lengths f(theta) and f(theta+b) over the interval [a/2,(a+L)/2]:

    W = { t e(theta) :
          a/2<=theta<=(a+L)/2,
          f(theta)<=t<=f(theta+b) }.

The two radial graphs are finite polygonal arcs: the second is the inverse-branch image of the outer chord of D, with a cut at theta=a; it is continuous at that cut because f(0)=f(L). They meet exactly at the two stated endpoint angles and are strictly separated in between. They lie at positive radius, and the angular interval is a proper subinterval of (0,L). Concatenating these graphs gives a simple polygonal Jordan curve, so W is a nondegenerate polygonal disk. It crosses the source angular cut at a with a nondegenerate radial interval and lies at radius<=r. Up to null boundary sets,

    W = J^(-1)D minus D,
    JW = D minus JD.

Let M denote the genuine plane reflection about the bisector at angle L/2. It maps theta to L-theta within the wedge. The symmetry and periodicity of f give

    f(L-theta)=f(theta),
    f((L-theta)-b)=f(theta+b).

The target JD has radial length f(theta-b). It follows that

    MW = JD minus D       modulo boundaries.          (REFLECT)

Thus the single connected source correction W is congruent by reflection to the target correction. It is not necessary that W lie wholly within either old moving sector, unlike the single-notch SPLICE-4 hypothesis.

### 5.3 Four exact polygonal pieces

Put D_sharp=D union W. Its radial profile over the whole wedge is the continuous positive maximum of f(theta) and f(theta+b); it is polygonal and <=r. In the source take

    X = D union E,
    Y = closure(B0 minus D_sharp) union E_B,
    Z = closure(C0 minus D_sharp) union E_C,
    W as above.

Use respectively the maps id,R_b,R_(-a),M.

The first piece is a simple polygon by the stated attachment hypothesis. The two outer remainders in the second and third are simple polygonal disks: on their angular intervals the inner and outer positive continuous polygonal radial graphs are strictly separated, joined at the two radial ends; outer radii are >r. The appended outer polygons are disjoint from the repair, so the same boundary-gluing condition gives polygonal disks after attachment. W is a simple polygon as proved. They cover the source with disjoint interiors.

For the target, the moved outer remainders cover T0 minus J D_sharp up to boundaries, and

    J D_sharp = JD union D      modulo boundaries

because JW=D minus JD. The first piece fills D and its stationary appendages. The reflected fourth piece fills JD minus D by (REFLECT). All moving attachments are in their prescribed positions. These region identities give a cover and no interior overlaps almost everywhere. They give EXACT closed coverage and pairwise disjoint interiors as well: the four images are regular closed polygonal disks contained in the closed target, their finite closed union contains the dense subset of the target interior outside their finitely many boundary segments, and any interior overlap would be a nonempty open positive-area exception. Containment of the closed pieces follows from the same almost-everywhere containment and regular closedness (or directly from the radial formulas).

**Theorem 5.1 (REFLECT-SPLICE-4).** Under §5.1's hypotheses there is a four-piece polygonal dissection. If the original three-sector Jordan witness is also present (a stationary circular sector of adequate radius joined to E, and the two moving outer caps), this is a one-extra-piece polygonal repair. Irrationality is not required for this upper bound.

This removes a tempting route to G(3)>=5: taking R7's stationary appendages along both boundary rays, with arbitrarily many mouths within the common inner radial region, does not defeat a four-piece repair. The new motion may be a reflection, allowed by the actual problem. The lemma says nothing about multiple curved regions not realizable in this radial two-sector geometry, nor about arbitrary noncentered three-motion witnesses.

## 6. Algebraic forcing beyond the saturated count

### 6.1 ANGLE-ORBIT for arbitrary polygonal competitors

We recall the exact scope of convex R02's point-orbit invariant; convexity is unnecessary for the invariant itself. Let S,T be simple polygons with a polygonal witness of k pieces and actual isometries g_1,...,g_k. Form the two-level point orbit graph by connecting x at source level to g_i x at target level for every x and every i, with no actual ownership requirement. Its source orbits are those of

    G=<g_1^(-1)g_i : i>=2>,

and corresponding target orbits are g_1 Gx (with target group g_1 G g_1^(-1)). For each two-level orbit the sum of the signed exterior angles pi-interior_angle at the source parent vertices equals the corresponding target sum modulo pi.

Proof. At each physical point among the finitely many piece and parent vertices in one placement, sum the incident piece interior angles, including pi for a piece side interior there. The result is 2pi at a parent interior point, pi on a parent side interior, and the parent interior angle at a parent vertex. Therefore the sum of piece exterior angles is zero modulo pi except at a parent vertex, where it equals the parent exterior angle modulo pi. Every intrinsic piece vertex transports its exterior angle by the same isometry to a vertex in the same two-level orbit, even under reflection. Subdivision at a side point contributes exterior angle zero. Sum the finite identities orbit by orbit. This is R02 ANGLE-ORBIT; it uses only polygonal competitors, never angles of arbitrary Jordan germs.

### 6.2 A budget-dependent convex family

Fix any integer K>=3 and N=6K. Use exactly the sector and wing construction of convex R02 §2, with three blocks A^-,B,C of N independent circular vertices each in place of its 16-vertex blocks. The parameter intervals are

    3/5<a<7/10, 4/5<b<9/10, L=a+b,
    -3/20<alpha_1<...<alpha_N<-1/20,
    1/20<beta_1<...<beta_N<11/20,
    18/25<gamma_1<...<gamma_N<27/20,
    33/20<delta<7/4.

Write z(theta)=exp(i theta). Choose z(a),z(b), all z(alpha_j),z(beta_j),z(gamma_j), and z(delta) algebraically independent over Q. This is possible by choosing the angles in successive disjoint small open subintervals, avoiding the countable algebraic closure of the previously generated countable field at each step. Each open unit-circle arc is uncountable. The source outer angular sequence is alpha-block,0,beta-block,a,gamma-block,L,delta, and the target is alpha-block,0,(gamma_j-a)-block,b,(beta_j+b)-block,L,delta. Add zero as the remaining vertex and take the convex hull in each placement. All outer vertices have radius one, and the total angular width is less than pi; they are all genuine convex vertices by exposure at their respective circle tangents, and zero is also exposed by a through-zero supporting line. The order intervals above ensure both lists strictly increasing and the same endpoints.

The geometry and exact covers of convex R02 remain valid with N vertices: the two central radial convex sectors exchange by R_b,R_(-a); the two stationary wings lie outside their angular wedge and share proper radial sides with a small fixed inner circular sector. With radius rho=1/2 every nonradial outer chord is strictly beyond rho (each angular gap is <8/5<2pi/3). The original three closed Jordan pieces are the stationary wings plus inner sector, and the two outer caps; their Jordan property follows by tracing their simple boundary arcs in disjoint angular intervals, with nondegenerate radial attachments. A four-piece polygonal witness uses the two separate wings and two central sectors. Thus d_J<=3,d_poly<=4 for every K. Since these are the same R02 pattern with longer blocks, the saturated proof below also gives d_poly>=4 and, by R1, d_J=3.

The point of choosing N depending on K is to force WORD membership for ALL competing polygonal witnesses up to K, including K>3 when the actual count need not be saturated.

### 6.3 BUDGET-PARITY and BUDGET-WORD

Let a polygonal competitor have k<=K arbitrary motions. Set F=Q(z(a),z(b)), a field closed under complex conjugation. All independent circular vertex variables are algebraically independent over F. On any one of the three length-N blocks, write z_j for the source vertex and V_i z_j for its corresponding target vertex, with V_i one of the prescribed rotations id,R_b,R_(-a). For a given two-level point orbit write x_j,y_j for the two membership indicators and d_j=x_j-y_j.

For a consecutive triple of circular vertices with angles theta_(j-1),theta_j,theta_(j+1), the exterior angle at the middle vertex is (theta_(j+1)-theta_(j-1))/2. This follows from the chord direction formula. At the first or last outer vertex adjacent to the origin edge the doubled exterior angle has an additional pi and the corresponding first difference; at zero it is 2pi minus twice the full outer angular span. Thus for each interior variable theta_j of a block, 2<=j<=N-1, its coefficient in the doubled ANGLE-ORBIT relation is precisely d_(j-1)-d_(j+1): that variable occurs only at the preceding and following vertices in each list, with opposite signs. At the extreme of the alpha block the adjacent origin-edge formula has the same coefficient for theta_2. All other terms are integer combinations of the other independent angles and a,b,pi.

Exponentiating the doubled angle relation and using algebraic independence of the unit multipliers forces every integer coefficient to vanish (a nontrivial Laurent monomial relation would give a nonzero polynomial relation). Hence

    d_(j-1)=d_(j+1),  2<=j<=N-1.

Each of the two parities has N/2=3K indices with a common value in {-1,0,1}.

For the orbit budget write every relative generator as z -> u z+t or u conjugate(z)+t, |u|=1. Its coefficients and their conjugates lie in the field obtained by adjoining u,t,conjugate(t) to F, since conjugate(u)=u^(-1). The field of the coefficients of the at most k-1 source relative generators and all their words has transcendence degree <=3(k-1) over F. A single source orbit containing an independent unit-circle vertex z_1 lies in that field adjoined z_1, since conjugate(z_1)=z_1^(-1). It can contain at most 3(k-1)+1=3k-2 independent unit-circle vertices. The target group has its own analogous field and bound, using its at most k-1 conjugated relative generators. Target independent vertices remain independent over F because they are their source variables multiplied by nonzero elements of F.

If a parity value were +1 or -1, the relevant source or target orbit would contain 3K independent vertices, contradicting 3k-2<=3K-2. Thus all d_j=0 in every orbit. In particular each z_j and its corresponding V_i z_j belong to the same two-level orbit.

Now take the conjugation-closed field K_all generated over F by the coefficients of all k actual motions, using at most 3k extra generators as above. For each block vertex there is an actual-motion coset word h_j in g_1 G with

    h_j(z_j)=V_i z_j.

If h_j is direct and differs from V_i, this equation gives z_j in K_all: writing V_i z=v_i z, it is (u-v_i) z_j+t=0, and u=v_i with t nonzero has no solution. If h_j is indirect, then v_i z_j^2-t z_j-u=0 is a nonzero polynomial over K_all, so z_j is algebraic over that field. If every h_j differs from V_i, all N independent block variables are algebraic over K_all, contradicting trdeg_F K_all<=3k<=3K<N. Hence for each of the three blocks at least one word is EXACTLY V_i.

**Theorem 6.1 (BUDGET-WORD).** For the length-6K family, every polygonal witness with k<=K satisfies

    id,R_b,R_(-a) in g_1 G.

In particular id in g_1 G gives g_1 in G and g_1 G=G, so the three prescribed rotations lie in the actual relative group and all actual maps lie in that group. This theorem does not assume their actual occurrence as three individual pieces, or the absence of additional group elements. It permits arbitrary reflections, glides and translations in the competing list.

The budget matters: we choose the parent vertices using K. We do not claim that a SINGLE finite block forces this conclusion for unbounded competitor count.

### 6.4 General CENTER-FORCE at saturation, and its limitation

The following generalizes the two-generator argument of convex R02 §5.2. Suppose G is generated by at most r plane isometries and contains r rotations about the same O with algebraically independent complex unit multipliers. Then G consists entirely of direct rotations about O.

Normalize O=0. If some generator is indirect, select one such s and replace every other indirect generator h by the direct map h s^(-1). Then the linear group is generated by one reflection and at most r-1 direct rotations. A linear reflection squares to identity and conjugates a rotation to its inverse. Its direct rotation multipliers therefore belong to the multiplicative group generated by at most r-1 unit numbers. Their field has transcendence degree at most r-1 over Q, contradicting the r independent prescribed multipliers. Thus all generators are direct, and exactly r are needed.

Write them as h_j(z)=u_j z+t_j, 1<=j<=r. The prescribed multipliers are products of integer powers of the u_j. It follows that the u_j are themselves algebraically independent over Q and that the r exponent-sum row vectors of the prescribed rotation words are rationally independent (a dependence would give a nontrivial multiplicative relation of the independent prescribed multipliers).

For any word w its translation part is sum_j P_(w,j)(u_1,...,u_r) t_j with integer Laurent-polynomial coefficients, by induction from the product and inverse formulas. Substitution of all u variables by 1 gives the exponent sums, because the generators then act as translations. For the r prescribed rotation words, the determinant of the r by r coefficient matrix is thus a nonzero Laurent polynomial (its evaluation at all ones is the nonzero exponent determinant). Algebraic independence of the u_j makes its actual evaluation nonzero. Each prescribed word fixes zero, so all r translation equations have right side zero, and invertibility gives t_j=0 for all j. QED.

For r=2 and k<=3, BUDGET-WORD supplies the hypothesis of this lemma (z(b),z(-a) are algebraically independent); the actual maps belong to G and are centered direct rotations. With one more generator the group-membership conclusion alone cannot force a common center: the group generated by the two prescribed rotations and any nonzero translation contains both rotations and identity but has no fixed point. An off-center reflection can also be added. These are GROUP examples showing a logical limitation, not claims of actual polygonal four-piece dissections for the constructed parents.

### 6.5 BUDGET-RIM with extra centered motions, including reflection

Suppose in addition that all actual maps of a <=K competitor fix O. For the BUDGET-WORD family it suffices instead to assume the actual relative group has any common fixed point: its two prescribed nonidentity rotations already fix only O, and all actual maps belong to that group.

All source rim vertices are on the unit circle. The only points of either parent on that circle are its listed rim vertices: a unit vector x satisfies x dot y<=1 on the unit disk, with equality only at x, so a convex combination equal to x must use x itself as a constituent vertex. Thus any actual centered map covering a source rim vertex must send it to one of the target rim vertices.

For a direct centered map z->u z matching two different independent labels z_j,z_l in the same prescribed block to w,w', the ratio equality z_l/z_j=w'/w forces the target labels to be the corresponding ones. Indeed target rim vertices are independent variables multiplied by their prescribed nonzero F factors, or the three fixed F-valued partition vertices. Comparison of Laurent monomial exponents in the independent variables allows only w=v_i z_j and w'=v_i z_l. Therefore that actual map is exactly V_i.

For an indirect centered map z->u conjugate(z), matching two distinct block labels gives u=z_j w=z_l w'. The same exponent comparison forces w=v_i z_l and w'=v_i z_j (the transposition is now possible), hence u=v_i z_j z_l. It cannot match a third independent label of the block: the monomial z_h times any listed target variable or F constant has positive exponent of z_h and cannot equal this product of the two other variables. Hence an indirect map matches at most two block labels.

If V_i were absent from the actual list, the at most K motions could geometrically match at most 2K of the N=6K vertices of its block. Exact coverage requires all N to be matched, impossible. Thus each of id,R_b,R_(-a) occurs as an actual map.

**Theorem 6.2 (BUDGET-RIM).** In the BUDGET-WORD family, any <=K polygonal competitor whose relative group has a common fixed point uses the three prescribed rotations as actual individual motions, even if arbitrary extra centered reflections or rotations are allowed. The rim argument itself works also for an arbitrary Jordan competitor if its actual maps are known to fix O; only WORD and the group-to-center step needed polygonality.

At k<=3, the preceding CENTER-FORCE gives the common center automatically, the actual list is exactly the three prescribed maps, and convex R02's WEDGE-FOLD excludes a single stationary polygon joining its two wings. The WEDGE-FOLD proof is unchanged by increasing the number of rim vertices: the angular support of the two wings, not their vertex counts, is used. Thus the enlarged family retains d_J=3,d_poly=4. For k>=4 we do not infer a common center just from word membership; the R02 four-piece baseline (two stationary wings as separate pieces) is already a valid competitor. The purpose of this family is robust motion constraints, not a stronger gap.

## 7. ANGLE-AREA: a new restriction on spare centered rotations

This section uses a different additive invariant. It does not rely on the parent being convex, cyclic, star-shaped, or on the word-forcing construction. It gives an exact algebraic restriction on actual new angles in the centered direct class even when the original and new lists have different counts.

### 7.1 Define the tensor-valued angular moment

Fix a center O=0 and a rational vector subspace A of R containing pi. Write [theta] for the class of a real angle in the rational quotient vector space V=R/A. This is well-defined on a direction angle modulo 2pi, and opposite normals have the same class because pi is in A. Work in the rational tensor product R tensor_Q V (equivalently the real vector space obtained by extension of scalars).

For a polygon P with boundary oriented positively, let e run over its edges, let ell_e>0 be their lengths, let n_e be the actual outward unit normal, and let h_e=n_e dot x_e for any point x_e on the edge. The number h_e is signed: it may be negative on a nonconvex polygon. Define

    M_A(P) = (1/2) sum_e (ell_e h_e) tensor [arg n_e].

This is independent of finite subdivision, including collinear vertices. On an interior shared subsegment, the two outward normals are opposite, their angles have equal classes, and the signed heights are opposite. Thus these contributions cancel. Refining at the finitely many polygonal junctions proves exact additivity of M_A on polygonal partitions into disks (no convexity required).

The elementary signed area formula gives

    (1/2) sum_e ell_e h_e = |P|.

For instance orient an edge from x to y counterclockwise around P; ell_e n_e is the clockwise quarter-turn of y-x, and ell_e h_e=det(x,y). Summation is the shoelace formula, valid also for simple nonconvex polygons.

A rotation R_phi about O sends n_e to R_phi n_e, preserves ell_e and h_e, and adds phi to the angle. Consequently

    M_A(R_phi P) = M_A(P) + |P| tensor [phi].          (ROT-MOM)

For a reflection M about an axis of angle psi through O, its action on normal angles is theta->2psi-theta. The normal still transforms as an outward normal (there is no orientation mistake from reversing traversal), lengths and signed heights are preserved, so

    M_A(M P) = -M_A(P) + |P| tensor [2psi].             (REF-MOM)

We do not assert these formulas for noncentered isometries; in particular translation changes the signed height of an individual edge and may change this moment.

### 7.2 The parent equality for an arbitrary Jordan witness

Suppose S,T have a Jordan witness all of whose actual maps, in the chosen normalized frames, are direct rotations about O with angles theta_1,...,theta_k. Set

    A=span_Q{pi,theta_1,...,theta_k}.

Even if its pieces have nonrectifiable or positive-area boundaries, we have

    M_A(S)=M_A(T).                                    (PARENT-MOM)

Here is the finite straight-trace justification, following the pinned R1 §3 and convex R1 §1.1. Mark physical multi-sites and all parent vertices on their incident real owner boundaries in both placements. A maximal straight carrier is a maximal nondegenerate closed boundary subarc whose image is a line segment. Distinct carriers on a Jordan circle have disjoint relative interiors, and only finitely many have diameter at least any prescribed positive threshold by diameter packing. At most two carriers contain a given marked occurrence. The finitely many carriers containing marks have a finite nonempty set of positive lengths (parent edges ensure nonemptiness). Choose all carriers with lengths at least the minimum of that set. This is a finite isometry-equivariant selection on the intrinsic owner boundaries.

Whenever selected straight carriers meet across an ordinary internal seam, the partner maximal carrier is also selected. If they are the same physical segment their lengths agree. If different but overlapping in a nondegenerate subsegment, some endpoint of one is in the other's relative interior. That endpoint must be marked in the used placement; otherwise the ordinary local boundary equality extends the shorter carrier, contradicting maximality. Thus both carriers contain a mark and are selected. On each physical placement, cut the finitely many selected carriers at junctions and overlap endpoints. Internal selected subsegments cancel by the opposite-normal property of M_A, and every exterior subsegment occurs once. This needs no definition of an integral over a nonstraight boundary part. The sum of contributions of the selected segments on an individual owner is unchanged by its prescribed rotation: each summand has the same ell,h and its angle class is unchanged since theta_i in A. Summing in the two placements gives (PARENT-MOM).

Alternatively, if a polygonal baseline is already known using only angles in A, (PARENT-MOM) follows immediately from additivity and ROT-MOM. The Jordan argument shows no such baseline hypothesis is needed.

### 7.3 New angle classes and positive area relations

Let X_1,...,X_j be ANY polygonal witness between the same S,T using direct rotations R_(phi_i) about the SAME O. Additivity, ROT-MOM and (PARENT-MOM) give the exact equation

    sum_(i=1)^j |X_i| tensor [phi_i] = 0
         in R tensor_Q (R/A).                          (BAL)

Let r be the number of pieces for which [phi_i] is nonzero; these are the new angle classes. Reindex those pieces by 1,...,r, and let t be the rational dimension of the span of their classes. If r>0, choose a rational basis of this finite-dimensional span, and write the t by r rational coordinate matrix C of the classes. The inclusion of this span into R/A remains injective after extension of scalars (extend a rational basis). Equation (BAL) says exactly

    C (|X_1|,...,|X_r|)^T = 0 over R.

The matrix has rank t over Q and R, and all the entries of the area vector are strictly positive because the pieces are nondegenerate polygonal Jordan disks.

**Theorem 7.1 (ANGLE-AREA).** If r>0 then t<=r-1. If t=r-1, the positive area vector is a real scalar multiple of a rational vector (the kernel is one-dimensional over Q and R), so every pairwise ratio of those r areas is rational. More generally the rational columns of C must admit a strictly positive real dependence; a rational linear functional strictly positive on all those columns would contradict (BAL).

In particular:
- r=1 is impossible. A polygonal direct-rotation dissection with exactly one actual angle outside the old rational angle span cannot exist.
- If r=2, both nonzero angle classes must be rationally collinear with opposite signs, and the corresponding two piece areas must have rational ratio.
- Independent new angle classes require at least one further piece among the new angles, irrespective of how many old-angle pieces are present.

This is an actual-motion and positive-area obstruction, not just a statement that some group contains the prescribed angles. It applies to arbitrary polygonal competitors in the centered direct class, without requiring any marker ownership, a saturated count, or the original list to be present.

For the length-6K BUDGET-RIM family, if the competitor is centered direct and has four pieces (K>=4), its prescribed three maps occur. Thus any fourth angle must lie in

    Q pi + Q a + Q b.

For five pieces, if there are genuinely new classes among the two additional maps, either there are none or there must be two with the opposite-rational-dependence and rational-area-ratio property. The same statement for R7, whose b=L-a with L=pi/2, has old span Q pi+Q b whenever its three actual maps are known to occur. These are restrictions on exact angles, not numerical near-identity tests.

A spare centered reflection is different. If there is just one such reflected piece W and all other centered direct motions have angle in A, REF-MOM and parent equality give

    2 M_A(W)= |W| tensor [2psi].

This does not imply a contradiction or force the reflecting axis into the old rotation subgroup. The reflection repair in §5 illustrates why an unrestricted proof must allow that possibility. If actual motions are not centered at O, the signed height changes and (BAL) is not available as written. No noncentered competitor is excluded by this theorem alone.

## 8. Quantitative status and research boundary

1. **General unrestricted lower bounds:** R8 still supplies exact examples d_J=3n+s,d_poly=4n+s for all n>=1,s>=0. Thus G(1)=1,G(2)=2 by R1, and G(k)>=floor(4k/3) for k>=3. Unrestricted additive difference is unbounded and any universal asymptotic affine upper coefficient must be at least 4/3. We do not improve that numerical lower ratio in this round.
2. **New upper bound in a witness class:** common-center kernel-star-shaped parent pairs with a k-piece Jordan witness satisfy d_poly<=6k-5 (<=6k-6 for interior center), regardless of parent vertex counts. This is a uniform piece-count-only bound in the specified class, with actual constructive polygonal pieces. In particular if a minimal three-piece witness belongs to it, d_poly<=13 (12 for interior center). It does not imply a uniform bound on G(3) for all parents.
3. **General structure and noncentered reduction:** arbitrary simple-parent Jordan witnesses have at most 12(k-1) cut exterior intervals with finite whole-arc return matching. This rules out one form of uncontrolled exterior-return complexity; long words and internal infinite residuals are still possible. For convex parents it strips off congruent polygonal caps and leaves equal-area bounded-vertex cores even with noncentered/reflected motions. A diameter/shape bound or bounded-count Jordan witness for these cores is missing; the core reduction does not establish an unrestricted convex upper depending only on k.
4. **Four-piece repairs:** two-sided stationary attachments in the elementary two-sector exchange can be repaired by one extra reflected polygonal disk. This substantially enlarges the simple R7/R8 repair class. A possible five-piece counterexample must go beyond that repair geometry or obstruct every possible new motion, not just extra rotations of the old list.
5. **Forcing above budget saturation:** lengthening independent rim blocks forces exact prescribed WORD membership up to any specified finite competitor budget. Once centering is known, it also forces the actual prescribed maps including in the presence of extra reflections. ANGLE-AREA restricts the remaining direct centered angles and positive areas. None of these results forces centering for arbitrary spare generators. An additional generator can enlarge a group beyond the centered class, as the explicit group example of §6.4 shows.
6. **Still open:** whether G(3)=4, is larger finite, or is infinite; whether all G(k) are finite; whether the unrestricted ratio sup d_poly/d_J is finite; and whether a ratio strictly above 4/3 is achievable. The fixed-list unboundedness from R7 is not evidence of an unrestricted ratio bound or gap, and R8 amplification increases both counts rather than amplifying the ratio. We have no new strict example above its ratio. The new work gives partial quantitative upper bounds, constructive repairs, and above-saturation forcing, not a general f(d_J).

The entire exterior-return and kernel-fan proof concerns arbitrary original Jordan arcs without differentiability, rectifiability or boundary-area assumptions. The polygonal angle-orbit and ANGLE-AREA competitor equations are deliberately used only where polygonality supplies the finite local angle or straight edge identities. No numerical search or conjectural inequality is used in the proofs. The underlying planar topology and R1 two-piece theorem are the stated fixed inputs; prior proofs have not been independently re-refereed. Only ROUND-09.md is added to the specified branch. Other research branches and Context remain read-only.
