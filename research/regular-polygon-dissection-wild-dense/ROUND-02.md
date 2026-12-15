# Dense wild-boundary Round 02 — Jordan overlays, facewise recovery, and framed contact transport

2026-12-15 JST. Paper proofs. Continue the independent full-plane-dense lane. No Lean execution, independent referee audit, or resolution of the unrestricted theorem is claimed.

## 0. Results and exact status

Use the exact compact-set model and reduction of [R1–R3, D1]: in a hypothetical dissection of distinct equal-area regular polygons with total interior-component count at most three, there are exactly three hole-free regular closed cores A,B,C, with nonempty connected interiors and distinct motions. At least two cores are non-Jordan. Boundaries may have positive area. The group in this lane has closure containing all plane translations.

The exactly-two-wild case has priority. By R2 WILD-LOCUS, normalize the two wild labels to motions id,g, with g a nonidentity finite-order isometry. Write h for the third motion and H=<g>, |H|=q. The third core C is a closed Jordan disk. Retain D1's actual cyclic equations, forced/free region F, and overlay L.

New results:

* **CYCLIC-FINITE-OVERLAY:** the finite-segment condition of D1 DENSE-CYCLIC-POLY is replaceable by the condition that L, the finite union of the H-images of the four Jordan curves frontier S,T,C,hC, has finitely many complementary components. Under this condition we construct an exact replacement, with the same motions, the third core unchanged, and all three interiors connected; the new first two cores are locally connected. Thus distinct regular hosts are impossible. In particular this covers arbitrary finite circular-arc/straight-arc Jordan disks and, more generally, finite intersection-component overlays. It does NOT require that C have polygonal boundary or be rectifiable.
* **OVERLAY-NULL:** a finite union L of Jordan curves is finitely Suslinian (every family of pairwise disjoint subcontinua of uniformly positive diameter is finite). Its bounded complementary domains form a null family in diameter. The closed exceptional set where L is not locally a single arc is totally disconnected.
* **FACEWISE-RECOVERY:** one need not make the whole overlay finite. If an exact connected-interior replacement has seams in each free complementary face carried by finitely many compact Jordan arcs/circles in that face's closure, then the complete frontier is contained in a finitely Suslinian compact set, even for infinitely many faces. The two wild cores then become Jordan. This is a sufficient condition for the missing replacement, not a construction of it in every face. Any surviving exactly-two-wild example must have a free face where such a finite-arc carrier fails.
* **INFINITE-OVERLAY-EXAMPLE:** there is an exact congruent-square dissection with two non-Jordan cores, a genuinely nonpolygonal Jordan third disk, finite-order relative motion of the two wild cores, full-plane dense translation closure, and infinitely many overlay faces. Thus finite overlay cannot be inferred just from finite H, the Jordan third disk, the three connected interiors, exact two-placement cover, or density. It is NOT a distinct-regular-host counterexample.
* **CONTACT-TRANSPORT:** for any three compact regular closed cores and any relative group, two generic infinitesimal probes transported by actual frames define a signed boundary-contact graph of degree at most two. Each rim jump lifts either to a finite path ending at a rim jump of opposite charge, or to a one-sided infinite path. Interior transport has no branching, even at triple physical contacts. This supplies a new actual-path invariant without assuming Jordan boundaries, finite pair orders, transverse slices, or null piece boundaries.
* **TWO-LABEL-ESCAPE:** in the all-three-wild case, if no relative pair has finite order, two-label runs are uniformly bounded away from the finitely many relative rotation centers. Any one-sided infinite transport path from a generic rim point uses all three labels infinitely often. A possible infinite two-label tail at a pair's rotation center forces the two physical points to be interior to their hosts and a triple physical contact in at least one placement.
* **ACTUAL-SUPPORT-MASS:** a support-refined version of the earlier AREA-HALL/FRACTIONAL-EXACT relaxation: actual piece interiors and closed supports, not just host overlaps, admit consistent fractional mass weights in both placements, including the positive-area boundary residue. An explicit quantitative radial near-common-center exclusion is recorded as a corollary of the Hall constraint.

No arbitrary-Jordan cyclic replacement has been proved. In particular the infinite forced-face connectivity problem of §3.3 remains. No noncongruent regular-host three-core witness has been found. No unconditional side-count bound for the full-density regime or complete exclusion of the all-three-wild no-finite-pair regime is claimed.

The parallel wild-boundary branch has advanced to [R4]: the proper nondiscrete closure case is narrowed to the triangle/square and square/hexagon pairs, with further motion restrictions. R4's two parent-level examples are not dissections. That regime is outside this lane; no change to it is made here.

## 1. Finite Jordan overlays: topology without finite intersections

Let L be a finite union of compact Jordan curves. Some statements below also allow compact Jordan arcs. All topology is in the actual plane.

### 1.1 Local single-arc lemma

If M is a nondegenerate compact continuum contained in a finite union of Jordan curves/arcs, there is a point of M with a plane neighborhood in which the union is locally a single arc. Moreover M contains a nondegenerate subarc within such a neighborhood.

Proof: by Baire on M, one member curve/arc contains a nonempty relatively open part of M. Take a small closed ball centered at a point of that part, with its intersection with M contained in the member, and not containing all of M. The component of M in the ball containing the center must meet the sphere by boundary bumping (R2 §4.2: otherwise compact component/quasicomponent separation gives a nonempty proper clopen subset of M). Hence it is nondegenerate. A connected subset of a Jordan curve or arc containing two points contains a nondegenerate subarc. Within an open part of that subarc, remove the relative boundaries of its intersections with the other finitely many curves/arcs, and their finitely many arc endpoints. The relative boundaries are closed nowhere dense in the open subarc. At a remaining interior point, every other member either misses the point or contains a whole subarc neighborhood of it. A missing compact member has positive clearance; a containing member has no unrelated part accumulating at the point, by the compact inverse of its circle/interval parametrization. Therefore the finite union is locally exactly that arc, and a short part of the arc lies in M. The planar arc form of Schoenflies supplies a local split chart. No differentiability or rectifiability of the arc is used.

### 1.2 OVERLAY-NULL and finite Suslinian property

Call a compact metric space finitely Suslinian if for every epsilon>0 it contains only finitely many members of any pairwise disjoint family of subcontinua having diameter at least epsilon. This property passes to compact subsets.

Suppose disjoint continua M_j subset L have diameters >=epsilon. Take a Hausdorff-convergent subsequence (compactness of the nonempty compact subsets of a compact metric space); its limit M is a continuum of diameter >=epsilon. By §1.1 choose p in M and a local arc chart, then a small closed chart disk Q of diameter <epsilon/2 centered in that chart about p, with boundary meeting L in exactly two points. For all sufficiently large j, M_j meets int Q and has a point outside Q. Boundary bumping forces M_j to contain a point of L intersect frontier Q. There are just two possibilities, contradicting pairwise disjointness. Thus L is finitely Suslinian.

Every compact subcontinuum of L is consequently locally connected. Indeed a failure of local connectivity at p gives, by R2 §4.2's boundary-bumping argument, a small fixed ball about p and infinitely many distinct components of the intersection with the continuum, approaching p and all meeting the sphere. These are pairwise disjoint compact continua with diameters bounded below. This contradicts finite Suslinianity. This argument does NOT assert that arbitrary disconnected closed subsets of L are locally connected.

The bounded complementary domains D_j of L also form a null family: for each epsilon>0, only finitely many have diameter >=epsilon. All bounded domains lie in a fixed large disk. If there were infinitely many distinct domains of diameter >=epsilon, choose in each a compact connected subset of diameter >=epsilon/2 (join two points by a path within the open domain). Take a Hausdorff limit M, still a nondegenerate continuum. It lies in L, since a small ball about a point outside L is contained in one complementary domain and cannot meet infinitely many distinct ones. At a point of M given by §1.1, a local split chart has only two connected open sides, each in one global complementary domain. Again infinitely many of the approximating continua cannot meet the chart, contradiction.

Let E be the set of points of L where no such local single-arc chart exists. E is closed in L because existence of a local chart is relatively open. If E contained a nondegenerate compact continuum, §1.1 would give a point not in E. Every connected component of the compact E is thus a singleton, i.e. E is totally disconnected. In particular E admits finite clopen partitions of arbitrarily small mesh (component=quasicomponent for compact metric spaces, followed by a finite subcover). This is an exact restriction on the locus of infinite overlay complexity; it need not be finite or countable.

### 1.3 Finite number of complementary components implies finite embedded graph

Suppose the complement of L has only finitely many connected components, including its exterior. Add the Jordan curves one by one. Inductively the previously added curves form a finite plane graph Gamma, allowing disconnected components. If the new curve J is disjoint from Gamma, add a circle; if contained in Gamma, add nothing. Otherwise each component of J minus Gamma is an open arc with endpoints in Gamma. When J meets Gamma in just one point the one complementary arc has the same endpoint at both ends, a loop. Distinct open arcs are disjoint.

Choose any finite collection of these arcs, and insert their closures into Gamma in sequence, subdividing at endpoints. Each arc with endpoints in distinct graph components joins two components; at most #(components Gamma)-1 arcs can do this. Every other arc increases the number of complementary domains by one, by the elementary planar finite-graph Euler formula (or its simple-cycle/Jordan proof). A loop at a single endpoint has the same effect. The resulting finite graph is a subset of L. Every open complementary component of this graph contains a point outside L because L is nowhere dense, and different such components cannot be joined in plane minus L. If infinitely many arcs were available, arbitrary finite selections would force arbitrarily many complementary components of L. Contradiction. Thus only finitely many new arcs are needed at each step. Subdivide at their finitely many endpoints; the union remains a finite embedded graph.

Conversely a finite plane graph has finitely many complementary domains. Hence the two conditions are equivalent for this finite union of Jordan curves. One convenient sufficient condition is that every pairwise intersection of curves have finitely many connected components: each such component is an arc, point, or full coincident circle on the curves; mark all endpoints and identify common open arcs. In particular a finite union of line segments and circular arcs has this property, since distinct supporting lines/circles meet finitely, and coincident carriers subdivide at finitely many arc endpoints.

## 2. CYCLIC-FINITE-OVERLAY — replacement with a Jordan third disk

### 2.1 Cyclic algebra and a finite equivariant triangulation

Retain D1 §1. Normalize the two distinguished motions to id,g, and the third to h, with g finite order q. The set D of generic points obtained by deleting all G-inverse images of host/core boundaries is dense and G-invariant. With a,b,c the three interior indicators, p,t the two parent indicators, r=p-c and w=t-c o h^-1, on D:

    b(x)-b(g^-1 x)=r(x)-w(x),       a(x)=r(x)-b(x).       (2.1)

On each actual H-orbit this binary equation has a unique feasible solution unless r=w=1 everywhere; in that case either constant binary b is feasible. Define

    R=int S minus C,   W=int T minus hC,
    F=intersection_(k=0)^(q-1) g^k(R intersect W),
    L=union_(k=0)^(q-1) g^k(frontier S union frontier T
                            union frontier C union frontier(hC)).

Then F is bounded open H-invariant, disjoint from L. Each open complementary face of L is either forced or free, with the source labels on forced faces constant (A,B,C,or outside S). On F the original U_A and U_B intersections are H-invariant, by the dense-point equality and regular closedness, exactly as D1 §1. No assertion that D has full measure is needed.

Assume L has finitely many complementary domains. It is a finite plane graph by §1.3. The following finite triangulation fact is useful here; it is a construction on L, not on the wild original frontiers.

LEMMA (finite equivariant topological triangulation). For a finite plane graph invariant under a finite cyclic plane isometry group H, choose a large H-invariant closed disk P containing it in its interior. There is a finite topological triangulation of P containing the graph in its 1-skeleton, with H acting simplicially in the abstract triangulation.

Details of the underlying ordinary relative triangulation: a finite topologically embedded graph in a disk, including the disk boundary as additional edges, can be made a subcomplex of a finite topological triangulation. Subdivide loops; choose disjoint small vertex disks (half disks at the rim) with the incident initial arcs as finite radial stars in local topological charts. This local star statement follows by the planar arc form of Schoenflies: straighten two initial arms as one simple arc, or the one arm for degree one. Each further arm initially lies in a sector between the already straightened arms, after shrinking away from the compact far portions. Its initial segment up to first exit from a small sector disk is a crosscut, which is straightened relative to the sector boundary by Schoenflies on the two resulting disks. Repeat finitely often and shrink away from unrelated tails. At a rim vertex the two boundary directions supply the initial chart and the relative constructions fix that boundary. For an isolated vertex use a small disk. The finitely many remaining compact edge arcs have disjoint narrow rectangular neighborhoods joining the chosen vertex disks along separate short intervals. These strips follow from the same planar arc straightening with the endpoint collars in the star charts; choose them with clearance from all unrelated compact arcs and vertex disks. The disks and strips form a finite regular neighborhood, with the graph along the radial arms and strip axes. Triangulate these topological disks with their finitely marked common boundary intervals, using compatible boundary parametrizations and Schoenflies/radial extension. The remainder has finitely many disjoint Jordan boundary components. Each of its connected surfaces can be cut along finitely many disjoint joining arcs between boundary circles to reduce it to a disk, and triangulated with matching copies of the cut arcs. Joining arcs exist by paths in the connected open surface and the boundary collars. Gluing and subdividing gives the claimed finite triangulation. This proof uses the standard planar single-arc/crosscut Schoenflies facts; it is not a claim of a Jordan chart for an arbitrary wild frontier.

For equivariance, take an H-invariant finite subdivision of the graph (take all images of the vertices and split at them). For rotations include the center as vertex if on the graph, or as an additional marked point. A nontrivial rotation cannot stabilize an open interval edge setwise: a finite-order homeomorphism of the interval has a fixed point unless it is the identity, and rotation has none away from its center. For a reflection, an invariant edge is either fixed pointwise on its axis or reversed, with a single fixed midpoint; split at such midpoints. Thus the graph descends to a finite embedded graph in the quotient disk. In the rotation case P/H is a disk by the polar quotient (r,theta)->(r,q theta); include the center as a marked triangulation vertex. In the reflection case the quotient is the half disk, with the mirror as part of its boundary. Triangulate the quotient by the preceding relative construction. Lift each simplex in the rotation case: away from the center the quotient is a finite covering, each simplex minus its possible center vertex is simply connected, and each lift extends to that vertex by continuity of the polar radius. Its closure is a topological simplex. In the reflection case double the half-disk triangulation across its mirror. Choose simplex parametrizations by the quotient parametrization and its lifts. The resulting finite topological triangulation is H-equivariant; the H action permutes simplices with their abstract affine coordinates. Further finite barycentric subdivisions are equivariant. This proves the lemma.

### 2.2 Finite connected selection on coarse triangles

Work in the abstract triangulation coordinates supplied by the lemma. Every coarse open triangle is in one complementary face of L, hence has forced or free status. (Extraneous triangulation edges inside a face only refine it.) Original U_A,U_B remain open connected. We need to preserve their global connectivity, not the number of their possibly infinitely many components within a triangle.

For i=A,B make the actual graph M_i of components of U_i intersect each coarse open triangle. Two such components in triangles sharing an open edge are adjacent if a point of that edge belongs to U_i with both small half-neighborhoods in the components. The graph M_i is connected: take a path within U_i between points in triangles, then in the abstract finite triangulation make a finite PL perturbation in its open preimage, avoiding the finite vertices and crossing edges transversely. This exists by finite local PL charts and compact path clearance. Each crossing gives an actual adjacency. We do not infer adjacency from meeting at a vertex. The induced free-vertex graph is H-invariant: invariance of original free interiors proves the vertex statement; for a free-free adjacency, the two image half-neighborhoods lie in the same original color and their dense union in the image ball forces that ball into the original regular closed core, hence into its interior.

There are finitely many forced vertices (one per forced triangle of that color). Seed every free coarse triangle with one original interior point off the boundaries, selecting its vertex of the corresponding color. For each color choose a nonempty finite connected subgraph containing all its forced vertices and chosen seeds, by finite graph paths in M_i. Enlarge it to a finite connected subgraph J_i with invariant free vertices and invariant free-free edges as follows, reproducing the essential attachment argument of D1 §2.2.

Take the H-saturation V0 of its selected free vertices. The free connected components K of M_i^F meeting V0 form a finite invariant family. If there are forced vertices of this color, every represented K has an actual attachment edge to a forced vertex (take a path to a forced vertex and its first exit from K). Choose one attachment per K and add the H-images of its free endpoint to V0. All such images remain in the same invariant family of K. Within each represented K select a finite connected subgraph containing the current V0 vertices and selected free-free edges and their H-images in K. Saturate these subgraphs by H. In a target K each image subgraph meets the original selected subgraph at an anchor vertex of the invariant V0, so their union is connected there. Add the actual chosen attachment edges and the initial connected subgraph. Every new free component is connected to a forced vertex already selected. If no forced vertex exists, the full graph is free and connected; connect the finite orbit-saturated seed set and selected edges by finite paths, then saturate, using the same anchor argument. If no free vertex is selected, no enlargement is needed. Thus both J_i are finite, connected and have the required invariant free part. No finite bound on M_i itself is assumed.

### 2.3 Finite equivariant refinement and flooding

Realize the selected graph using PL patches in the abstract triangulation, then carry them to the actual plane by the triangulation homeomorphism. For each selected edge with a free endpoint choose a witness point on the common open coarse edge and a small open polygonal crossing patch contained in the original U_i in the abstract chart. The patch meets only the two indicated triangle halves and their edge. For free-free edges include all H-images of the full patch and its portions. For free-forced edges include the original crossing patch for attachment and all H-images of its free-face portion only; do NOT require the images of the forced attachments to have the same color. Seed each selected free vertex by a small open polygon and its H-images. Prescribed free portions are invariant and each lies in its actual original vertex component.

In each selected free component, connect its finitely many prescribed patches by finitely many PL paths and open polygonal tubes contained in that component (the component is open and path connected in the triangle). This gives a connected finite polygonal network in that coarse triangle. Saturate networks by H; all image networks in a target component meet the original network in its prescribed anchor patches, so connectedness persists. Networks of distinct colors remain disjoint because they lie in their original interiors.

Refine each coarse triangle by the finite PL patch boundaries, all H-images, and the corresponding finite marks on its edges. This can be done by supporting lines in each abstract triangle, common edge subdivisions, and barycenter fans in the finite resulting polygonal cells, hence equivariantly and with matching neighboring edge subdivisions. No PL assumption on the physical curves L is involved; all such constructions take place in simplex coordinates. Assign every fine open triangle in a forced coarse triangle its forced label. Assign fine open triangles in the selected free networks their color; these are invariant and conflict-free. A selected crossing is realized by a fine open edge within its crossing patch with assigned faces of its color on both sides. Within a network or forced triangle the assigned fine-face adjacency graph is connected by paths in the open network/triangle. Consequently each entire currently assigned color graph is nonempty and connected, by J_i. Every free coarse triangle has an assigned seed.

Flood unassigned fine triangles: in any free coarse triangle with some unassigned fine triangles, its full fine-face adjacency graph is connected. Choose an unassigned face sharing an open edge with an assigned face of this triangle. Assign it and its full H-orbit the color of the assigned neighbor. Every orbit member was unassigned, and its corresponding neighbor image is already assigned that same color. Thus global color connectivity and free invariance persist. There are only finitely many fine triangles; the process terminates.

Take A',B' as closures in the actual plane of the unions of their assigned open fine triangles; retain C. These are compact regular closed sets. Each of the two new interiors is nonempty and connected: same-color triangles sharing an open edge are connected through an interior neighborhood of that edge, and the connected set formed by these triangles and crossings is dense in the interior of the closure. Any extra open component would meet it, contradiction. Moreover A',B' are locally connected, being homeomorphic to finite unions of closed triangles.

Off the finite fine triangulation skeleton, their indicators obey (2.1), by forced uniqueness and H-invariant free assignment. The fine skeleton is H-invariant; the original C,hC and host frontiers are included in it. Hence the two source/target generic indicator sums are exact on a dense open set in the actual plane (outside P all source/target cores and hosts are absent; P was chosen large enough for the given source/target geometry). For the target equation it suffices to use a'(x)+b'(g^-1 x)+c(h^-1 x)=t(x), with C and hC unchanged. A possible open overlap or interior protrusion contradicts this equality on a dense open set; regular closedness removes any non-interior protrusion. Closedness and density of the host interiors give exact closed coverage. All three motions are the original actual Euclidean motions; the topological coordinate chart was only used to choose the replacement regions.

For distinct equal-area regular hosts, R1 WILD-HOLES excludes holes in these new cores. The locally connected A',B' with connected interiors and connected complements are Jordan disks by CORE §9 / DG's two-domain recovery (equivalently their finite triangulated core topology now has a single boundary cycle). The unchanged C is Jordan. CORE-J3 excludes this exact three-core dissection. This proves CYCLIC-FINITE-OVERLAY.

The proof establishes a genuine extension of D1's polygonal third-disk result, including finite circular-arc Jordan disks and any Jordan third disk satisfying the finite overlay hypothesis. It is not valid to skip that hypothesis and apply a finite triangulation to arbitrary L.

## 3. FACEWISE-RECOVERY and the precise infinite-overlay obstruction

### 3.1 A null-face gluing theorem

Let L be a finite union of Jordan curves, with bounded complementary domains D_j. In each selected bounded domain closure cl D_j choose K_j, a finite union of compact Jordan arcs/circles (points are harmless), with K_j subset cl D_j. Empty choices are allowed, with no uniform bound on the number of arcs or on their lengths. Put

    K = L union union_j K_j.

Then K is compact and finitely Suslinian.

Compactness: L is compact, each cl D_j is bounded in a fixed disk, and diam D_j tends to zero along distinct domains by §1.2. Every bounded domain has nonempty frontier in L. Therefore a sequence of points in distinct K_j can accumulate only on L. Sequences in a fixed finite family of K_j have their limits in that compact family.

Suppose pairwise disjoint compact continua M_n subset K have diameters >=epsilon. Pass to a nondegenerate Hausdorff limit M subset K. We show M contains a point near which K is locally a single arc.

If M meets some D_j, take a small closed ball inside D_j about such a point, not containing all M. Boundary bumping gives a nondegenerate continuum in that ball, lying in K_j (other domain closures and L cannot meet D_j). Apply §1.1 to the finitely many arcs/circles of K_j to obtain a local arc chart in D_j. Any isolated marked points can be avoided since the subarc is nondegenerate.

If M is contained in L, apply §1.1 to obtain a subarc of M in a local split chart of L. Inside this chart only the two complementary sides of L occur, in at most two global complementary domains. Hence locally K consists of that arc and the finite K_j families from those at most two faces (if one is the exterior, no K_j there is needed). Choose a smaller subarc of M compactly inside the chart, and apply §1.1 again to the finite family consisting of a closed local arc of L and these K_j arcs/circles. The resulting point has a local single-arc chart for K itself, after shrinking inside the original chart.

Now take a small closed split-chart disk Q about the resulting point of M, diameter <epsilon/2 and frontier meeting K in just two points. All sufficiently large M_n meet int Q and also the exterior of Q. Boundary bumping forces them through one of those two points, contradiction. This proves the gluing theorem. Notice that individual K_j arcs may have arbitrary shape; the argument uses the actual two local sides at regular points of L rather than a uniform straightness or length estimate.

### 3.2 Consequence for the replacement problem

Suppose in the cyclic setting one constructs exact closed regular closed A',B',C with unchanged C and the original motions, and the three interiors connected. D1's forced/free equation still implies

    (frontier A' union frontier B') minus F subset L.

If, in every free face D_j, the portion of frontier A' union frontier B' lying in D_j is contained in a finite union K_j of compact Jordan arcs/circles in cl D_j, then both complete frontiers are subsets of the compact finitely Suslinian K of §3.1. The same argument applies to the original cores if they already have this property.

In the distinct regular-host setting R1 WILD-HOLES gives the two-domain, hole-free model. Each core frontier is a compact continuum. One elementary justification of connectedness: if a compact common frontier of two connected complementary domains were separated into two disjoint nonempty compact parts, a finite polygonal neighborhood of one part, avoiding the other, supplies a simple polygonal loop disjoint from the frontier separating points of the two parts (use a finite small-square cover with a slight polygonal boundary regularization). That loop lies entirely in one of the two domains. The other connected domain, disjoint from the loop, lies on one side, as does its closure's frontier, contradicting the two separated points. Thus the frontier is connected. Finite Suslinianity inherited from K makes it locally connected by §1.2's boundary-bumping argument. The two-domain recovery in DG/R2, or CORE's locally connected core criterion after using the frontier as a closed LC barrier, makes each core Jordan. CORE-J3 again excludes the witness.

This reduces the arbitrary-Jordan extension to producing a facewise finite-arc replacement, not necessarily a globally finite graph. In particular any genuine remaining exactly-two-wild witness has at least one free face D for which the seam within D is NOT carried by any finite family of compact Jordan arcs/circles in cl D. Wildness cannot be explained only by accumulation of otherwise finite-arc seams in a null family of distinct faces.

There is also a useful localization of a possible boundary obstruction. If the closed bad locus has no point in F, D1 gives B_A=B_B subset cl F minus F subset L. The last inclusion holds because membership of F is constant on each complementary domain of L. R2 §4.2 supplies a nondegenerate continuum of actual non-LC points. By §1.1 it has a subarc along a regular part of L. Locally at such an arc there is just one free side: at least one of the defining Jordan constraint boundaries is present, and crossing it violates one of the requirements for F, whereas the arc is in cl F. Both bad loci lie in both core frontiers, so neither of the two owner interiors crosses the subarc. Thus a remaining non-LC interval supported on L is a one-sided free-face obstruction, not a continuum wholly inside the totally disconnected exceptional set E.

### 3.3 What remains unproved

The finite selection of §2.2 relies on a finite number of forced vertices and free seeds. For arbitrary Jordan C there can be infinitely many forced faces. Their diameters form a null family, and the exceptional locus is totally disconnected, but a path connecting a tiny forced face to its owner can make a long excursion inside one large free face. Infinitely many such paths can have infinitely many different components within that free face. It is not valid to assert that small face diameter implies small connecting path, that finite orbit saturation preserves the global connectivity of an arbitrary countable selection, or that a locally finite polygonal seam inside a face has LC closure at its boundary (the oscillatory comb/sine seam gives exactly this failure).

The missing lemma is a simultaneous two-color connected replacement in a countable Jordan overlay with H-invariant allocation on F and with a finite-arc carrier in each free face (or any sufficiently strong alternative ensuring both frontiers LC). It must preserve all forced portions in BOTH placements, not merely a finite set of witness points. The present gluing theorem proves the required final topological step once such replacement is constructed. It does not prove the required connectivity/finite-arc construction.

Possible next subtargets: compress long connections through a fixed free face while keeping both global color graphs connected; use the totally disconnected E to organize shrinking exceptional windows; or exploit the cyclic equation and noncongruent host rim constraints to eliminate the necessary infinite facewise seam. None of these is asserted solved here.

### 3.4 INFINITE-OVERLAY-EXAMPLE: finite overlay is not automatic

Adapt R3's exact congruent-square example, using coordinates that make a rotated Jordan obstacle cross the rim infinitely often.

Let S=T=[0,10]^2. Let O=(8,1) and P=(8,19/2). Let A_0 be the regular octagon with apothem 1 centered at O, vertex phases pi/8+k*pi/4. Its bottom side lies on y=0, top on y=2, and it lies strictly away from the other three rim lines. It is invariant under the quarter-turn g about O. Let C_0 be the regular hexagon with apothem 1/2 centered at P, vertex phases k*pi/3. Its bottom side lies on y=9, top on y=10. It lies away from the other rim lines, is disjoint from A_0 with large clearance, and is invariant under the order-three rotation h about P.

Make A wild using R3 §7.2's topologist-sine-graph-and-limit-segment template in four sufficiently small g-related rectangles at diagonal side midpoints, all in int S. This preserves gA=A, the old bottom rim contact, connected interior, and the complement owner's connected interior locally. For C use a different, genuinely Jordan replacement. In a small rectangle across the midpoint (8,9) of its bottom side, replace the straight side by the continuous graph

    y=9+u(x-8),
    u(s)=eta chi(s) s sin(1/s) for s>0,
    u(s)=0 for s<=0.

Here chi is a continuous taper equal to 1 near 0 on the right, equal to 0 outside a sufficiently small interval, and eta>0 is chosen small. Keep the upper local half as the interior of C and the lower half as complement. This is a continuous graph, including at s=0, not a topologist-sine limit segment. The new boundary is a Jordan circle: replace a compact side subarc by a simple graph agreeing at the ends and on an end collar, with the other boundary arcs disjoint from its small rectangle. Make the identical rotated replacement on the h-orbit of that bottom side (three sides total, none the top side), using disjoint rectangles inside S. Thus C is a nonpolygonal Jordan disk, hC=C, and its top rim contact is unchanged.

Let B be the closure of int S minus (A union C), with the indicated open owner allocation in the local patches. The unmodified remainder of the two convex base obstacles is connected: their y bands are disjoint, at any height a nonempty obstacle section is one interval, and a point outside the obstacle can escape horizontally to the left or right clear vertical corridors, which connect through the empty middle band. The local replacements preserve connectedness by the same finite detour argument as R3 §7.2: outside their compact supports old paths detour in the unchanged local half-rectangle collars; inside a new lower/upper region points move vertically in local coordinates to the unchanged lower/upper collar. This applies to both the wild graph-and-segment template and the continuous graph template. All interiors are nonempty, their closures cover S exactly, and at every local seam both adjacent interiors approach, so regular closedness and pairwise interior-disjointness hold. Each owner has a rim point with a relative open host neighborhood contained solely in that owner (A bottom, C top, B away from both). The same argument as R3 gives connected complements and thus hole-free cores. A and B are genuinely non-LC at the two sides of the wild template, while C is Jordan.

Use motions g for A, id for B, h for C. The target is the identical exact cover, since gA=A,hC=C. The relative group generated by g,h has nonzero commutator translation (distinct rotation centers) and finite linear rotation group of order 12. By R3 DENSE-MOTION its translation closure is the whole plane, since order 12 is noncrystallographic. The two bad cores' relative group H is the quarter-turn group.

But g(x,y)=(9-y,x-7). The modified bottom graph of C is mapped to

    x=-u(s),   y=1+s.

For infinitely many successive positive zeros s of sin(1/s), between the zeros the graph lies strictly on one side of x=0. Each such interval forms a nondegenerate Jordan lobe with the corresponding rim interval of S on x=0. These open lobes have disjoint y intervals, and their entire boundaries lie in frontier S union frontier(gC), hence in L. Each lobe contains a point outside L (a finite union of Jordan curves is nowhere dense), and no complementary component of L can join distinct lobes across their Jordan boundaries. Thus L has infinitely many complementary components. This verifies the exact failure of automatic finite overlay, even with full-density group, exactly two wild cores, and a Jordan third core.

The hosts here are congruent. The construction neither disproves the distinct-host theorem nor establishes an obstruction to all possible Jordan replacements of this particular congruent example. It is a regression test for any attempt to infer finite overlay simply from the cyclic model and density.

## 4. CONTACT-TRANSPORT — new invariant without finite-order relative pairs

Return to any exact three-core compact regular closed dissection, with motions f_0,f_1,f_2 (normalized if desired), countable group G generated by them, and dense invariant generic set D of R1. This section does not assume a finite pair, does not assume Jordan boundaries, and is valid in particular in the full-plane-dense all-three-wild regime.

### 4.1 Two probes and actual framed states

Write an actual isometry g as g(x)=Q_g x+t_g with Q_g orthogonal. Fix a base point z. Choose two unit directions v^+,v^- not parallel to any transformed host-side direction Q_g^-1 e, for any g in G and any parent-side direction e. There are only countably many excluded directions. Choose epsilon_n>0 tending to zero and probes z_n^+,z_n^- in D within epsilon_n^2 of z+epsilon_n v^+,z+epsilon_n v^-, respectively. Density of D ensures such choices even if an exact ray is exceptional. Every isometry preserves the error bound. The parent membership limits at g z exist and are determined as follows: at an interior/exterior point they are constant, and at a rim point each is 1 precisely when Q_g v^+ or Q_g v^- points strictly into the polygon's tangent cone. The direction exclusions avoid the cone's boundary. This includes corners and either host, with no piece tangent assumptions.

For all g and all labels take a diagonal subsequence on which the binary interior indicators of the two probes converge. Define

    a_i^+(g)=lim 1_(U_i)(g z_n^+),
    a_i^-(g)=lim 1_(U_i)(g z_n^-),
    d_i(g)=a_i^+(g)-a_i^-(g) in {-1,0,1}.

At target frame h, the corresponding target-label limits are a_i^+(f_i^-1 h), a_i^-(f_i^-1 h), by exact transport. Generic source/target owners were unique, so the limits at each frame have at most one 1 in each of the two probe allocations. Let P^+(g),P^-(g),T^+(g),T^-(g) be the deterministic parent membership limits. Then

    sum_i d_i(g) = P^+(g)-P^-(g),
    sum_i d_i(f_i^-1 h) = T^+(h)-T^-(h).                   (4.1)

This is a local exact integer conservation law on actual frames. A state is the tagged physical point g z and linear frame Q_g, which together specify the actual isometry g uniquely. Thus repeated physical positions with distinct frames are not silently identified; there is no freeness assumption about the unframed point action and no counting of distinct formal words representing the same isometry.

### 4.2 Degree-two signed contact graph

Retain an edge of label i from the source frame (g z,Q_g) to the target frame (f_i g z,Q_f_i Q_g) exactly when d_i(g) is nonzero. It is an actual physical boundary contact: one probe lies eventually in U_i and the other eventually outside U_i, while both converge to g z; hence g z belongs to frontier A_i, and its image to frontier(f_i A_i). If the point were in the interior or outside the closed core, both limits would agree.

Orient the edge source->target for charge +1 and target->source for charge -1. At each source or target frame there are the following exhaustive cases, because each of the two probes has at most one interior owner:
* both probes outside the host, or both in the same owner: no edges;
* one probe inside and one outside the host: exactly one edge;
* both probes inside in distinct owners: exactly two edges of opposite label charge, hence one incoming and one outgoing.

In particular degree is at most two, even at triple physical contacts; nonzero divergence is exactly a degree-one vertex. Source outdegree minus indegree is P^+-P^-, and target outdegree minus indegree is -(T^+-T^-), by (4.1). A degree-one vertex is necessarily a physical rim point with a nonzero parent jump between the two directions.

Consequently each nontrivial component is a finite path, a cycle, a one-sided infinite path, or a two-sided infinite path. A path started at a nonzero rim charge either terminates at a rim charge of the opposite divergence or is one-sided infinite. A directed finite path cancels its two endpoint charges exactly; a cycle has no rim charge. At an internal vertex of any transport path both probes are inside the host in different owners. Consecutive labels differ. This is stronger than the degree-at-most-three bad-locus graph as a transport statement: it selects actual edges by two local ownership probes, excludes branching, and carries host charges with their transported frame directions. It does NOT imply that every boundary point is an active contact for these probes, or that every transport path terminates.

For any chosen rim point, directions giving a nonzero jump at its base frame exist: choose one strictly inside the tangent cone, one strictly outside, avoiding the countable forbidden directions. Thus every rim point can be tested, including a polygon vertex. The graph and its interior allocation limits may depend on the probes and subsequence. The host jumps do not.

### 4.3 TWO-LABEL-ESCAPE: bounded runs and exceptional centers

Assume now all three cores are hole-free and non-Jordan and that no relative transformation f_j^-1 f_i, i!=j, has finite order. For any two distinct labels i,j put k=f_j^-1 f_i. Along a segment of a transport path using only those labels the labels alternate. On passing through consecutive source frames in a fixed traversal direction their physical positions are successive k-powers of one point (or successive k^-1-powers). Every internal source vertex incident to both labels lies in the compact set

    K_ij = frontier A_i intersect frontier A_j.

The analogous statement holds in the target. If k is a nonzero translation, the number of consecutive internal source positions is bounded by the diameter of K_ij divided by the drift length, plus one. If k is a glide reflection with nonzero drift, apply the same bound to the even powers k^2 and allow the odd positions as well. These are uniform bounds independent of the probes and of the rest of the path.

Otherwise k is an infinite-order rotation about some center O_ij. For each delta>0 there is a uniform finite bound on the number of consecutive internal source positions of a two-label run at radius >=delta from O_ij. If not, take arbitrarily long such runs, start at their first internal source positions, and pass to a convergent subsequence in K_ij with limit p at radius >=delta. For any fixed m>=0 the corresponding k^m p (or k^-m p, after taking a fixed-sign subsequence) belongs to K_ij by closedness. The infinite circular orbit is dense on the circle of radius |p-O_ij|, so that full nondegenerate circle lies in frontier A_i. This is impossible: the frontier of a hole-free non-Jordan core is a common frontier of two connected complementary domains and contains no Jordan curve (R2 §4.2 / DG cycle certificate). Thus the bound exists. This compactness proof does not give a uniform numerical bound as delta tends to zero.

Let P be the finite set of rotation centers of the infinite-order relative rotations (there are at most three unordered pairs). Its G-orbit union is countable. If the base point z is outside this countable set, no physical source state on any transport path can be a relative rotation center. An infinite tail using at most two labels is impossible: a single label cannot persist across an internal vertex, fixed-point-free relative motions drift out of the compact boundaries, and an infinite-order rotation at nonzero radius forces the forbidden circle just proved. Therefore every one-sided infinite transport path from such a generic base point uses EACH of the three labels infinitely often. This is an actual contact-path statement. In particular it holds for all but a countable set of points on each parent side (with the base frame taken in the appropriate placement).

There is a further restriction on the exceptional case. If an infinite two-label tail is based physically at the center p of k, then its target position is constant q=f_i p=f_j p. At every internal frame along the tail both probes are inside their host, but their transported direction frames run through an irrational rotation orbit. If p were on a parent rim, its proper polygon tangent cone could not contain the resulting dense orbit of even one probe direction; likewise at q in the target. Hence p and q lie strictly inside their respective hosts.

If the third closed core were absent at p in the source and its corresponding image absent at q in the target, take small corresponding balls about these points missing that third core and lying in the two host interiors. Normalize the target locally by f_i^-1. The source and target balls are the same ball centered at p, invariant under k (or k^-1, depending on the normalization). Only the two labels are present there, so on the invariant dense generic set their indicators obey b(x)=b(k x). Density and regular closedness give invariance of their interiors in this ball: a small interior neighborhood is mapped into the closed core by dense good points, hence into its interior. Iterating and taking the dense rotation closure gives invariance under all rotations about p (use a small interior ball, rotate its centers/points, and closedness). Since both labels have p on their frontier, one label has an interior point at positive radius arbitrarily close to p; the full circle of that radius lies in its interior. The other label has interior points inside that circle, hence outside the first closed core. The latter's connected open complement cannot contain a path from such an inside point to infinity without crossing the circle. Contradiction to hole-freeness. Therefore an infinite two-label tail at a center forces a triple physical contact at p or q. The third core there is a boundary owner, since its interior cannot contain a frontier point of another regular closed core.

The argument uses actual physical coordinates, not the density of G in E(2). It does not assert that paths using all three labels have dense positions, nor that infinite paths with all three labels are impossible. R3's congruent-host examples remain consistent: in them the finite local pair orders are precisely a way for global group density not to propagate to local paths.

### 4.4 New exterior-return target

In a putative all-three-wild no-finite-pair witness, failure of a finite return for a generic rim probe must now produce an actual degree-two ray with all labels recurring infinitely; away from small neighborhoods of the finitely many pair centers its two-label runs have uniform finite length. This is a more specific obstruction than the abstract dense group or the unrestricted degree-three bad-locus graph. It may be combined with host-side direction classes, actual translation modules of R3, or a compactness/recurrence argument on framed states. In particular one should prove termination or a signed balance of the infinite rays before asserting a finite rim pairing or the CORE angle ledger. Neither conclusion follows merely from (4.1). No such termination proof is supplied in this round.

## 5. ACTUAL-SUPPORT-MASS — boundary-area-safe weighted transport

The earlier X1 AREA-HALL/FRACTIONAL-EXACT results, retained by R1, concern the allowed host-overlap supports S intersect f_i^-1 T. Here is an explicit support refinement for an ACTUAL compact regular closed dissection. It may be useful independently of finite pair orders.

### 5.1 Exact weights on actual cores

There exist measurable rho_i:plane->[0,1] satisfying, a.e.,

    rho_i=0 off A_i,       rho_i=1 on int A_i,
    sum_i rho_i=1_S,
    sum_i rho_i o f_i^-1=1_T.                              (5.1)

No assumption on the area of frontier A_i is made. Proof: let F_n be finite nonempty left Følner sets in G for the finitely many f_i, so |f_i F_n symmetric_difference F_n|/|F_n|->0. Existence is the elementary abelian-extension argument of X1 §3.1 (the plane isometry group has abelian translations and virtually abelian linear quotient); DG's explicit boxes are an alternative averaging input. Choose delta_n->0 and a Borel map s_n from the plane into D at distance <delta_n from its argument, by choosing the first point of a fixed countable dense subset of D within that distance. Set

    rho_(i,n)(x)= (1/|F_n|) sum_(g in F_n)
                      1_(int A_i)(g s_n(g^-1 x)).

The sampled point is within delta_n of x. Thus each weight lies in [0,1], is supported in the delta_n-neighborhood of A_i, and equals 1 on every compact subset of int A_i for all sufficiently large n. The source sum is the average host-interior indicator at the sampled points, by generic uniqueness. It differs from 1_S only in the delta_n-neighborhood of the host frontier.

For the target sum, replace each term's index g by h=f_i g. Then

    rho_(i,n)(f_i^-1 y)
       = (1/|F_n|) sum_(h in f_i F_n)
                      1_(int(f_i A_i))(h s_n(h^-1 y)).

Replacing f_i F_n by F_n in each sum changes their sum by at most sum_i |f_i F_n symmetric_difference F_n|/|F_n|, uniformly in y. With the common index set F_n it is the average target host-interior indicator at generic sample points within delta_n of y. Hence the target sum tends to 1_T in L1 on the common bounded support; the source sum likewise tends to 1_S. Only neighborhoods of polygon host boundaries have been treated as small in area.

All rho_(i,n) are uniformly bounded in L-infinity on one fixed bounded region. Take a common weak-* convergent subsequence (weak-* compactness, separability of L1 on this region). Positivity, bounds, zero outside the closed support, and equality 1 on the open interior pass to the limits by tests on compact subsets/open sets. Pullback by a fixed isometry is weak-* continuous on these bounded supports. Both exact a.e. equalities in (5.1) follow. This proves the refinement, not an integer allocation or a replacement of the original cores.

For every Lebesgue measurable E subset S, let N_A(E)=union_i f_i(E intersect A_i), the actual permitted physical images. Integrating (5.1) gives

    area(E) <= area(N_A(E)),

and the reverse-placement analog. The inequalities hold for the actual piece supports, not merely the parent overlaps.

In particular define the boundary residue Z_S=S minus union_i int A_i and Z_T=T minus union_i int(f_i A_i). For a regular closed core its boundary cannot meet any other owner's interior: such an open neighborhood would meet its own interior. Thus actual permitted images of points in Z_S, through a label containing them, belong to Z_T, and conversely. Formula (5.1) restricts to a consistent fractional transport of Lebesgue measure on these two residues, even when they have positive area; all interior weights are already fixed at 1 for the unique owner. The same actual-support Hall inequalities hold on every measurable subset of the residue. This is an analytic constraint on the boundary-contact realization complementary to §4's integer framed germ transport. It does not infer that an arbitrary bad-locus subset alone has balanced measure or that boundary transport is unique.

### 5.2 Quantitative radial Hall corollary

Here the host-overlap Hall constraint alone suffices (so the following does not rely on the stronger actual-support statement). Fix any point O in the common plane coordinates, normalize the motions as desired, and let

    delta=max_i |f_i O-O|,
    H_P(r)=area(P intersect closed_ball(O,r)),   r>=0.

For all x, ||f_i x-O|-|x-O|| <= |f_i O-O| by the triangle inequality and isometry. Apply Hall to the intersection of either host with the ball: for every r>=0,

    H_S(r) <= H_T(r+delta),    H_T(r) <= H_S(r+delta).      (5.2)

The radial distributions of distinct equal-area regular polygons cannot agree for any O, by the parent-only signed radial support calculation in R1 WILD-CENTER §3: equality of radial distributions gives the divergence identity and forces separate signed edge-length counts to vanish by CORE §6, contradicting positive area. That calculation itself does not require motions fixing O once the radial equality is given. Thus for every fixed O there is r with Delta=|H_S(r)-H_T(r)|>0. By (5.2) and the full-plane annular area bound,

    Delta <= pi ((r+delta)^2-r^2),
    max_i |f_i O-O| >= sqrt(r^2+Delta/pi)-r > 0.           (5.3)

This is an explicit positive exclusion radius for motions nearly fixing O, computed solely from actual parent polygons. It applies to all density regimes and to arbitrary relative orders, including perturbations of a common-center configuration into a full-density group with no finite pair. It is a quantitative corollary of Hall and R1's radial obstruction, not a universal lower bound uniform over all O or all side counts, nor a claim that satisfying it guarantees a dissection.

## 6. Remaining theorem and dependencies

Exactly two wild cores: finite pair order from R2 remains essential. D1 ruled out polygonal third cores and third cores lacking straight boundary intervals; this round excludes all finite Jordan overlays, including finite circular-arc boundaries, and isolates the countable connectivity problem using OVERLAY-NULL and FACEWISE-RECOVERY. The infinite overlay congruent example shows why the finite hypothesis cannot just be dropped. For arbitrary Jordan C the complete exclusion is still open.

All three wild, no finite-order pair: CONTACT-TRANSPORT and TWO-LABEL-ESCAPE are exact new constraints independent of Jordan physical topology. Any unresolved generic rim ray must use all three labels infinitely often; its pair-run and exceptional-center restrictions are explicit. The missing step is to rule out (or balance) these genuine infinite three-label rays using the noncongruent regular exterior geometry. ACTUAL-SUPPORT-MASS gives a separate boundary-area-safe measure constraint, not a proof of termination. The all-three-wild case with finite pair also remains open in general.

No claim that all arbitrary Jordan overlays are finite, that finite Suslinianity is hereditary LC for arbitrary disconnected subsets, that small complementary faces imply small witness paths, that two-probe limits are unique, that whole-group density implies local orbit density, or that finite Jordan CORE topology applies to the original wild cores. No genuine noncongruent-host counterexample, unconditional side-count bound for this dense regime, or exhaustive continuous-parameter search is claimed.

Dependency map:
* R2 boundary bumping and D1 local-arc fact + standard planar arc/crosscut Schoenflies -> §1.
* D1 cyclic equations and finite connected selection + §1.3 + finite topological graph triangulation/covering construction -> §2. Apply R1 hole exclusion and CORE-J3 only after constructing the new locally connected cores.
* §1.1–1.2 + D1 forced/free classification + DG two-domain recovery -> §3.1–3.2. §3.4 uses the exact local template, connectivity checks, and density classification of R3, with a different Jordan obstacle and explicit infinite rim crossing.
* R1 dense good set and R2 no-Jordan-curve certificate -> §4. No finite-order pair, finite physical graph, or transverse direction is assumed there.
* X1 §3.1 finite Følner construction and R1 generic ownership -> §5.1. X1/R1 Hall and R1 WILD-CENTER's parent-only radial calculation -> §5.2.

## Source and persistence ledger

Fixed project inputs:
* [D1] [Dense ROUND-01.md, 4e4a57c7c73bf58ec1f22f7e57e0edb5a659fb90](https://github.com/tara-sooo/math/blob/4e4a57c7c73bf58ec1f22f7e57e0edb5a659fb90/research/regular-polygon-dissection-wild-dense/ROUND-01.md), blob acc0e6279db5305eddf5c241e7bd7fee3650432c, §§1–5. Cyclic forced/free identities, finite connected graph selection, free-locus localization and local-arc fact. Latest dense head at the start of this round.
* [R1] [Wild-boundary ROUND-01.md, 0df4e47baa567ccbaa30d21eb673a4b9ef44b59b](https://github.com/tara-sooo/math/blob/0df4e47baa567ccbaa30d21eb673a4b9ef44b59b/research/regular-polygon-dissection-wild-boundary/ROUND-01.md), §§1–6,8. Regularization, good-point identities, radial obstruction, hole elimination, Hall references.
* [R2] [Wild-boundary ROUND-02.md, 9f3f27edeb8765ec788c3fc2e4b232b32f3c6526](https://github.com/tara-sooo/math/blob/9f3f27edeb8765ec788c3fc2e4b232b32f3c6526/research/regular-polygon-dissection-wild-boundary/ROUND-02.md), §4. Boundary bumping/Hausdorff-limit non-LC continuum, WILD-LOCUS, no Jordan curve in non-Jordan hole-free frontier, finite pair when exactly two wild.
* [R3] [Wild-boundary ROUND-03.md, 4930f4eca545ecfac044546ed38f7e59182600f7](https://github.com/tara-sooo/math/blob/4930f4eca545ecfac044546ed38f7e59182600f7/research/regular-polygon-dissection-wild-boundary/ROUND-03.md), §§5–7. DENSE-MOTION, DENSE-WILD-EXAMPLE, existing bad-locus graph. The new framed two-probe graph of §4 differs from that graph.
* [R4] [Wild-boundary ROUND-04.md, 4eac6cda6439be8f27b400b91c6bed31843b7ba1](https://github.com/tara-sooo/math/blob/4eac6cda6439be8f27b400b91c6bed31843b7ba1/research/regular-polygon-dissection-wild-boundary/ROUND-04.md), blob 731ac05db20826515f5a715233c33aeba6e38636. Parallel latest head checked 2026-12-15, proper closure TRANSVERSE-TWO and INVARIANT-LIMIT. Not imported as a dense-regime theorem.
* [CORE] [ROUND-02-AUDITED-PROOF.md, 7c81e7f8259201c8be2b99eb5747b91df483d434](https://github.com/tara-sooo/math/blob/7c81e7f8259201c8be2b99eb5747b91df483d434/research/regular-polygon-dissection-core/ROUND-02-AUDITED-PROOF.md), §§1,6,8,9. Finite topology only on genuine Jordan disks, irrational scale, CORE-J3/FILL. Head unchanged at the time checked.
* [DG] [ROUND-02-ELEMENTARY.md, f7e66a300a38ffb1a2acf980a3a45d7296ab4325](https://github.com/tara-sooo/math/blob/f7e66a300a38ffb1a2acf980a3a45d7296ab4325/research/dudeney-curved/generalization/ROUND-02-ELEMENTARY.md), §§2,5 and averaging. Two-domain recovery and cycle certificate. Head unchanged at the time checked.
* [X1] [Breakthrough ROUND-01.md, b3d9265ae2b6d92f660348950c5caf67cb36e84f](https://github.com/tara-sooo/math/blob/b3d9265ae2b6d92f660348950c5caf67cb36e84f/research/regular-polygon-dissection-breakthrough/ROUND-01.md), §§2–3. ORBIT-HALL, AREA-HALL, FRACTIONAL-EXACT and elementary Følner extension. §5.1 refines the support to the actual compact cores and explicitly constructs weights; §5.2 is a quantitative corollary, not a rebranding of the earlier Hall existence theorem.

Research base: D1 commit 4e4a57c7c73bf58ec1f22f7e57e0edb5a659fb90. Add only this ROUND-02.md to research/regular-polygon-dissection-wild-dense. No changes to other branches or ChatGPT-Context. All new results are paper arguments with the stated hypotheses; no Lean verification, independent referee audit, or general novelty-in-literature claim.
