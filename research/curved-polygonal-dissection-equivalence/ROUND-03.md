# Curved versus polygonal dissections — independent research, Round 03

2026-12-12 JST. Circular residuals and rigidity of minimum dissections. Paper proofs relative to the pinned prior results; no Lean certification or independent referee review. Same exact closed-cover, pairwise-disjoint ambient interior, arbitrary closed Jordan-disk model as R1–R2. Parents are equal-area simple polygons, not necessarily convex; individual reflections are allowed. No length, boundary area, differentiability, or finite general internal-orbit assumption.

## 0. Principal results

**DISK-3 (unconditional round-disk case).** Every three-piece Jordan dissection containing a genuine round-disk piece admits a polygonal three-piece dissection with the other two motions unchanged. After normalizing one of the other motions to the identity, the remaining other motion has finite order, and the target disk center belongs to its finite orbit of the source disk center. The disk motion can be chosen as a power of that other motion. This removes the CONTACT hypothesis of R2 DISK-CHANGE, including exchanges with other same-radius circular arcs, with no additional regularity.

**TWO-MOTION.** For any number k of pieces, a witness using at most two distinct actual plane isometries implies a polygonal Jordan dissection with at most k pieces. In particular if a minimum Jordan witness has at most two distinct motions, its minimum equals the polygonal minimum. The only non-discrete cyclic relative-motion regime is an irrational rotation. In that regime, infinite actual residual synchronization forces a complete separating circle between the two motion classes. The entire interior cluster can be merged to a disk and its motion changed to that of the exterior neighbors on the circle. This works without a round-disk owner in the original witness.

**TWO-ACTIVE-CIRCLE.** Suppose the global relative-motion group has a common fixed point (compact closure), and on each circle centered there at most two distinct motion classes actually participate in ordinary circular seams between different motion classes, counted over both placements. Then a polygonal dissection with at most k pieces exists, with the same merge/change construction. In a minimum witness any complete separating circle forced by an infinite residual encloses precisely one original piece, and at most one motion needs to change before finite synchronization applies. This extends beyond two global motions and is a conditional all-k compact-holonomy theorem.

**TANGENT-FINITE.** If the group of linear parts of the relative motions is finite, no nonisolated residual material can contain even one regular C^1 open subarc. This is a restriction on actual infinite residuals even in the full-plane translation-closure regime. It does not assume that the original boundary, or the seeds, have tangents everywhere.

**Exact negative control.** A three-piece stadium construction violates CONTACT, even with convex polygon parents, by exchanging the circle on which a neighbor contacts the disk. DISK-3 applies to it.

Consequently a counterexample with Jordan minimum 3 must have no round-disk piece in ANY minimum witness, and every such witness must use three pairwise distinct motions. For a minimum witness having global compact relative holonomy, the two-active-circle condition must fail if the minima differ. The arbitrary three-piece and arbitrary regular four-piece threshold problems remain open; no strict minimum inequality is proved. The new results concern existence with allowed motion changes or merging, not original polygonality.

## 1. Pinned inputs and conventions

- [R1 overview and Proposition 2.1](https://github.com/tara-sooo/math/blob/ef369e075b06c29bd6dd6d85f8bf5deb18d1d974/research/curved-polygonal-dissection-equivalence/ROUND-01.md): actual residual closure is a finite union of proper compact arcs and isolated points, or an entire intrinsic boundary circle; no locally straight open subarc belongs to its nonisolated material.
- [R1 finite synchronization, Theorems A–C, §§2–4](https://github.com/tara-sooo/math/blob/ef369e075b06c29bd6dd6d85f8bf5deb18d1d974/research/curved-polygonal-dissection-equivalence/FINITE-SYNCHRONIZATION-AND-TWO-PIECES.md): finite physical multi-sites, finite straight skeleton F, actual residual graph R, exact polygonalization preserving motions when R is finite; discrete relative group suffices. Each placement's total excess (incident disk count minus two, including exterior) is at most 2k-2. A fixed positive diameter bounds the number of pairwise interior-disjoint subarcs of finitely many Jordan circles, by uniform continuity of their parametrizations.
- [R2](https://github.com/tara-sooo/math/blob/76e3681eaa7de5bb3330940e4aca24fdf211a772/research/curved-polygonal-dissection-equivalence/ROUND-02.md), §§2–6: LINE-LHP, CIRCLE-LHP, Lemma 3.1 (a round disk in a three-piece partition has exactly two proper nondegenerate contact arcs, one to each other owner), conditional DISK-CHANGE, CAP-SURGERY, EXTERIOR-DIVERSITY, examples with and without whole intrinsic residual circles.
- [Theory R5](https://github.com/tara-sooo/math/blob/1a7f53792378c8e7d7e5e19cc852b230c1cb6570/research/regular-polygon-dissection-theory/ROUND-05.md): GAP, LHP, LOW-POLY, local slots and actual point-labeled endpoint lifts.
- [Theory R6](https://github.com/tara-sooo/math/blob/4284d1baaeccf61e52ca2c048b3146464cd2f39a/research/regular-polygon-dissection-theory/ROUND-06.md): ANG-FLOW and LONGWORD; the angular-flow statements assume complete exterior-record coverage. The varying-angle two-piece hexagon family rules out a uniform expanded-word bound from the earlier finite skeleton data alone. Our argument below does not assume complete record coverage, or any bound on those word lengths.

Use the above paper theorems at the immutable pins, not a new independent audit of all their proofs. In particular R1 finite-gap closure is a premise of the synchronization results in §§4–6 below, but DISK-3's new center-orbit argument does not need that closure theorem. No outside literature-priority claim is made. The branch head at start was 76e3681eaa7de5bb3330940e4aca24fdf211a772.

Write the intrinsic source pieces as A_i, motions f_i, parents S,T. Composition is right-to-left. A common target normalization f_1^{-1} changes all motions to f_1^{-1} f_i; it can always be undone. R is the actual saturation in the disjoint union of the intrinsic owner boundaries, using contacts in either placement outside the selected straight skeleton F. Marks are the original parent vertices and multi-sites with owner tags, in both placements. This is not the unrestricted affine group orbit.

## 2. Signed circle traces: cancellation without boundary length

### 2.1 The trace and the balance identity

Fix a radius rho>0. For a center c let C(c,rho) be the geometric circle, B(c,rho) its closed disk. For a Jordan disk A define a function on that circle

    sigma_A(c,x) = +1  if the local boundary germ at x is the circle
                        and the interior of A is locally on the disk side;
                   -1  if the germ is the circle and the interior is
                        locally on the exterior-of-disk side;
                    0  otherwise.

A circle germ means an open relative arc of the intrinsic Jordan boundary, through x, agreeing with an open arc of the geometric circle. By Jordan–Schoenflies, the two local sides are well-defined; no tangent of any other boundary is required. Nonzero sets are relatively open on each geometric circle, hence measurable. Integrals or equality almost everywhere below use ordinary normalized angular measure on that one circle, not a perimeter measure on arbitrary Jordan curves. Write e_c for the trace of the round disk B(c,rho), equal to 1 on its own circle and zero on all other circles of this radius.

For a plane isometry g the trace transforms by

    (g_* sigma)(c,x)=sigma(g^{-1}c,g^{-1}x).

This holds also for reflections: sign is the disk side, not the counterclockwise orientation of a parameter.

**BALANCE lemma.** For a finite Jordan dissection of a simple polygon, for every center c,

    sum_i sigma_{A_i}(c,x)=0  almost everywhere on C(c,rho).

In fact the equality holds off the finitely many physical multi-sites and polygon vertices. At an ordinary internal boundary point the two incident owners share a local boundary germ and occupy opposite sides. If that germ is circular their signs cancel, and otherwise both traces vanish. At an ordinary exterior point the germ is straight; a polygon has no nondegenerate circular exterior arc. All other points contribute zero. The finite physical topology is R1 §2. In the second placement the same argument gives sum_i f_{i*} sigma_{A_i}=0. The statements are for each fixed circle separately; they do not sum uncountably many measures or assume the total length of circular material finite.

For any subset I of owners let sigma_I=sum_{i in I} sigma_{A_i}. At ordinary points this is nonzero exactly on circular seams between I and its complement; it has sign +1 or -1 according to which side the I owner occupies. Seams internal to I cancel. This is a signed interface trace, not the number of arc occurrences.

### 2.2 Transport along an infinite center orbit

**Lemma 2.2 (no nonzero constant tail).** Let h be any plane isometry, let the centers h^n c, n in Z, be pairwise distinct, and let b be the trace of one Jordan disk (or the sum of traces of finitely many Jordan disks). On the fixed reference circle define

    b_n(x)=b(h^n c,h^n x).

If b_n agrees almost everywhere with a fixed function on an infinite one-sided tail of indices, that function is zero almost everywhere.

Proof. Otherwise choose a tail index with nonzero trace on a positive-measure set. For an individual owner its nonzero trace is locally constant near a circular germ. For a sum from a physical partition the same holds away from the finite multi-sites, by the balance argument. More generally for a finite sum, an open nonzero arc for the sum need not be assumed: it is enough that at least one of the finitely many owner boundaries contains a nondegenerate circle subarc on which the sum is nonzero almost everywhere. For our uses the sum is always from a physical partition, so the ordinary-point argument gives such an open arc directly. Choose a compact nondegenerate subarc J of it. For every tail index the equal trace implies that almost every point of h^n J lies in the union of those finitely many owner boundaries. Closedness puts the entire h^n J in that union.

For one owner (the only use of the constant-tail assertion below), this immediately gives infinitely many same-positive-diameter subarcs of a single intrinsic Jordan circle. Their relative interiors cannot overlap on that intrinsic circle: different geometric circles meet in at most two points. This contradicts diameter packing. For a sum from a physical partition, subdivide h^n J at the finitely many physical multi-sites. At least one resulting subarc has angular length at least length(J)/(M+1), where M is the number of multi-sites, and is on a single owner boundary. These subarcs still have a common positive lower bound on diameter (choose J shorter than a semicircle), so the same packing contradiction applies on finitely many owner circles. QED.

We will only invoke the individual-owner case and the physical-partition sum case. No assertion about arbitrary cancellation of infinite signed lengths is used.

## 3. DISK-3: removing CONTACT completely

**Theorem 3.1.** Suppose A,B,D form a three-piece witness, with D a round disk of radius rho and center c. Let f_A,f_B,f_D be the original motions. Normalize the target by f_A^{-1}, set h=f_A^{-1}f_B and c'=f_A^{-1}f_D(c). Then h has finite order and c'=h^j c for some integer j. Replacing the normalized disk motion by h^j preserves the actual target disk. The whole witness has a polygonal replacement with the other two original motions unchanged.

Proof. Let a,b denote the radius-rho traces of A,B. The source and normalized target balance identities are

    a+b=-e_c,
    a+h_*b=-e_{c'}.

Hence on every circle, almost everywhere,

    h_*b-b=e_c-e_{c'}.                                  (TRACE-DIFF)

By R2 Lemma 3.1, B shares one proper nondegenerate circular arc with D, and A the complementary proper arc. In particular b is not zero on the circle centered at c. B cannot itself be a round disk of radius rho (indeed cannot be any round disk sharing such an arc), since two distinct circles cannot share a nondegenerate arc, and coincident bounded round disks have overlapping interiors. A full-circle trace +1 or -1 almost everywhere on any radius-rho circle would put the entire circle in the closed Jordan boundary of B, by density. A Jordan circle contained in another Jordan circle is equal to it (R1 §2); B would then be the bounded disk. Thus b is never a nonzero constant of magnitude 1 almost everywhere on a whole circle.

First consider a finite center orbit O of h. Integrate TRACE-DIFF over each of its circles with normalized angular measure and sum. Isometry invariance and cyclic permutation of O make the left side zero. Therefore O contains c if and only if it contains c'. This works even if h acts nontrivially on a circle with fixed center.

Next consider an infinite center orbit and pull TRACE-DIFF back to one reference circle using h^n. It becomes

    b_{n-1}-b_n = 1_{h^n c0=c} - 1_{h^n c0=c'}.        (DIFF-Z)

Only at most two indices have nonzero right side. Both tails are constant almost everywhere and thus zero by Lemma 2.2. If the orbit contains exactly one of c,c', the two zero tails contradict the single jump. If it contains both at distinct indices, the intermediate b_n is identically +1 or -1 almost everywhere, which was just proved impossible. It follows that if c and c' are distinct, they belong to the same FINITE center orbit.

Suppose now that h has infinite order. A plane isometry of infinite order is a nonzero translation, a glide reflection with nonzero glide, or a rotation of irrational angle modulo 2pi. For the first two there are no finite center orbits; for the last only its fixed center is a finite orbit. This follows directly from the elementary affine normal forms (the square of a glide reflection is a nonzero translation). The preceding conclusion forces c'=c. TRACE-DIFF then gives h_*b=b. If the orbit of c were infinite, Lemma 2.2 would force b=0 almost everywhere on its circle, contrary to the B-D contact arc. Hence h fixes c and is an irrational rotation.

There is now a contradiction even without using the full trace: h fixes the disk circle, and the A contact arc is unchanged because A is stationary. The B target contact is the complementary proper arc by R2 Lemma 3.1, so h maps the B source contact arc onto itself. No irrational circle rotation preserves a proper nondegenerate closed arc; for example, the orbit of any one point is dense in the circle. Thus h must have finite order.

All center orbits are now finite, so the integration argument places c' in the h-orbit of c. Choose normalized disk motion h^j. It carries D to precisely the original target disk, regardless of its original orientation. The new relative group is contained in the finite cyclic group generated by h. R1 Theorem C gives an exact simultaneous polygonalization, preserving these new motions. Undo the target normalization. QED.

This is an unconditional three-piece result with respect to the class containing a round-disk owner. It requires neither that other same-radius arcs be absent, nor that the disk be strictly interior, nor that the original motions generate a compact group. It is stronger than the R2 CONTACT case: the normalized non-disk motion can be any finite-order plane isometry consistent with the trace identities, not just identity or a single bisector reflection. The original disk motion itself may have infinite order.

### 3.2 Exact CONTACT-failure example

Take the convex rectangle S=T=[-3,3] x [-3,1]. Let W be the closed stadium equal to the Minkowski sum of the horizontal segment [(-1,0),(1,0)] and the closed unit disk about the origin. Let D be the unit disk centered at (-1,0). Put

    B=closure(W minus D),   A=closure(S minus W).

These closure definitions deliberately exclude unattached boundary-only arcs. The stadium has two horizontal straight segments and left/right semicircular ends. B has Jordan boundary obtained by following the stadium boundary from (-1,1) around the right end to (-1,-1), then the right semicircle of D back to (-1,1). The two paths intersect only at those endpoints. A has Jordan boundary obtained from the rectangle boundary by replacing its top segment from (-1,1) to (1,1) by the long stadium boundary path around its left end, bottom and right end. That path is strictly inside the rectangle except at those endpoints. Thus A,B,D are closed Jordan disks with pairwise disjoint interiors and exact cover S; W=B union D. D contacts A along its left semicircle and B along its right semicircle (and the top endpoint is on the exterior).

Use f_A=id and f_B=f_D=h where h(x,y)=(-x,y). The stadium is invariant as a set under h; hD is the right unit disk, and hB and hD cover W with disjoint interiors. Hence the target is again S. But f_A does not take the disk center to its target center, and its left semicircular contact is replaced by a right semicircular contact on a different circle. CONTACT fails. The circle trace formalism includes both carriers; h has order two and DISK-3 polygonalizes this witness. Both unrestricted minima are 1, so the example is not a strict minimum counterexample.

## 4. Complete-circle separation and cluster surgery

The following framework allows more than two actual isometries, but assumes a global common center. Normalize the target so that all normalized motions g_i fix c. They act as orthogonal maps about c, so every centered circle and disk is invariant as a set. Group owners by equality of the full normalized isometry. For a motion class g let sigma_g be the aggregate trace of its owners on C(c,rho) in the source. Since each class moves rigidly, its target trace is g_* sigma_g.

Call a class active at radius rho if in either placement one of its owners shares an ordinary open circular seam on C(c,rho) with an owner of a different motion class. Here ordinary means the open arc avoids physical multi-sites and parent vertices. Only actual cross-class contacts count; a circle that intersects a boundary at unrelated points does not make a class active. By BALANCE, a class is active exactly when at least one of its source or target aggregate traces is nonzero on a nondegenerate open arc (equivalently nonzero almost everywhere is not the zero function in angular measure). In particular source and target activity agree: sigma_g is transported by one isometry preserving the circle. This definition does not count intra-class circular seams, which cancel in the aggregate trace.

### 4.1 Two active classes force a full circle when their relative order is infinite

**Lemma 4.1.** If exactly two motion classes u,v are active at a radius rho, and v^{-1}u has infinite order, the entire circle C(c,rho) is a separating interface between those two classes, with one class on the inner side and the other on the outer side in both placements, except for the finite multi-sites where additional owners may touch.

Proof. Restrict BALANCE to this circle. All other aggregate traces vanish almost everywhere in both placements. Therefore

    sigma_u+sigma_v=0,
    u_*sigma_u+v_*sigma_v=0.

It follows that sigma_u is invariant almost everywhere under v^{-1}u. Since both isometries fix c, infinite order means an irrational rotation. Take an ordinary open circular arc of nonzero trace, with sign epsilon in {+1,-1}. Its integer rotation translates cover the circle, by density of the rotation. Equality almost everywhere under each of the countably many powers implies sigma_u=epsilon almost everywhere on the full circle. Similarly sigma_v=-epsilon. The target has the same signs, since u,v preserve the disk side.

The closed union of the pairwise boundary intersections of owners belonging to these different classes contains a full-measure subset of the circle, hence contains the entire circle. At an ordinary site on it the unique two incident owners belong to those classes. The physical seam contains a local geometric circle arc: take a neighborhood excluding all other owners, then use the closed circle inclusion and the two Jordan boundaries. An open subarc of a Jordan curve is locally its whole germ at its interior points. The sign at this ordinary site must be epsilon for u because its local sign is constant on an open arc and agrees almost everywhere. Thus the stated side assignment holds at all ordinary sites. No owner interior meets the circle, including at multi-sites: every circle point is on a piece boundary, and R1 §2 shows that a boundary point of one piece cannot be inside another. QED.

This uses the signed trace, rather than just invariance of an unrestricted group orbit. A nonzero circular seam and its actual cancellation partner are essential.

### 4.2 Merging and reassignment on a separating circle

**Lemma 4.2 (cluster surgery).** Under the global common-center hypothesis, suppose the whole centered circle is contained in the union of piece boundaries and every ordinary exterior-side contact along it is owned by one motion class v in both placements. Then all pieces inside it can be replaced by the one round disk B(c,rho) and assigned motion v. The outside pieces and their motions are unchanged, and the two exact covers remain valid. The modified witness has no cross-motion ordinary circular seam on that circle.

Proof. Since no piece interior meets the circle and each interior is connected, the interior of each owner is entirely on its inside or entirely on its outside. Each Jordan disk is the closure of its interior, so its whole set is in the corresponding closed disk or closed exterior. The parent contains the circle and hence its bounded disk (Jordan separation, as in R2 EXTERIOR-DIVERSITY). The union of the inside pieces covers the open disk by the exact cover, since no outside owner can meet its interior. Finite closedness gives the full closed disk. These inside pieces all remain inside the same centered disk in the target, and the same argument applies there. Replace their entire union in both placements by the one disk. Its assigned motion v fixes the disk as a set, so the new witness has exact covers, disjoint interiors, and Jordan pieces. On the circle at any point of an ordinary open circular contact, the outside owner is in class v by hypothesis. Possible isolated contacts with other classes at original multi-sites do not create new open arcs: the geometry outside the circle has not changed and those sites are finite. Thus there is no cross-motion ordinary circular seam at this radius afterwards. At larger radii the partition and motion labels on the seams are unchanged; at smaller radii there is only the disk interior. QED.

In a minimum Jordan witness the number of inside pieces must be exactly one, since otherwise the surgery strictly reduces the count. That single piece is itself the round disk. In particular complete separating circles of different radii cannot be nested in a minimum witness: the larger would enclose the smaller disk and at least one more interior piece. The latter assertion uses an open annulus between circles; finitely many Jordan curves have empty interior, so a point of that annulus lies in a piece interior.

More generally, for any finite witness there are only finitely many distinct radii of complete separating circles: given any finite sorted list of such radii, each of the open disk and successive open annuli contains an interior point of a distinct owner, since no interior can cross a listed circle. Thus the length of any such list is at most k (in fact k-1, since the polygon parent is not exactly the largest closed round disk and has interior points outside it). We may choose the outermost of any nonempty family of complete separating circles.

## 5. Actual synchronization and the all-k reduction

### 5.1 Residual graph at centered radii

**Lemma 5.1.** Under the global common-center hypothesis, actual R is contained, in intrinsic coordinates, in finitely many circles about c and possibly c itself. There is a finite set E of tagged residual states such that every remaining R point has an ordinary local circular germ on its owner in BOTH placements, with its actual transitions along circles of the same radius.

Proof. A source contact preserves the intrinsic physical coordinate; a target contact sends it by g_j^{-1}g_i. Each such motion fixes c. Hence radii of R are among the finite seed radii. The same containment holds for K_i=closure(R intersect C_i) on each intrinsic owner. R1 Proposition 2.1 says these K_i have finitely many compact arc components and isolated points (or an entire intrinsic circle). A nondegenerate connected arc in finitely many disjoint concentric circles and the center is contained in one positive-radius circle. At each intrinsic interior point of a material arc its boundary germ is circular, since the intrinsic arc is relatively open near that point. The entire intrinsic circle case is itself a round circle. Put into E the residual states at arc endpoints, isolated points, the center, and all original marks in either placement. This is finite. Off E a point is ordinary in both placements, and its germ is circular in either placement because its owner motion preserves the centered circles. QED.

The finite exceptional set is crucial: just bounding the affine orbit by a circle would not make every point of an arbitrary Jordan curve on that circle a circular germ.

**Lemma 5.2.** Suppose on each centered radius there are at most two active classes (over the two placements), and whenever there are two, their relative isometry has finite order. Then R is finite.

Proof. Delete E of Lemma 5.1 from the actual residual graph. Every remaining edge is an ordinary contact between circular germs. If the owners have equal motions, their intrinsic coordinates agree even in a target contact. If they have different motions, their classes are active at that radius. Thus along a connected component of the remaining graph, all transitions of intrinsic coordinates either are identity or use one relative isometry h=v^{-1}u or its inverse, for the two active classes of that fixed radius. In the zero-active case there are only identities. In the finite-order case there are finitely many possible coordinates in the orbit of any one coordinate under h. At a fixed coordinate there are at most k owner tags. Thus every component is finite.

There are only finitely many such components reached in R: each R point is reachable from a seed; every seed belongs to E, and any component of R minus E must have an edge to E along a seed path. The graph is of finite degree (at most 2(k-1) distinct contact edges per tagged state before deduplication). The finite set E has only finitely many neighbors. The finite sum of finite components and E is finite. QED.

This proof uses the actual legal graph after deleting its exceptional states, not all rotations available in the global group. In particular finite-order relative isometries on different radii need not generate a finite global group.

### 5.2 TWO-ACTIVE-CIRCLE

**Theorem 5.3.** If a finite Jordan witness has global relative motions fixing a common point and at most two active motion classes at each centered circle, then there is a polygonal Jordan dissection of the same parents with at most k pieces. If it is a minimum Jordan witness, a polygonalization with exactly k pieces exists after changing at most one actual owner motion, with all remaining motions unchanged.

Proof. Normalize as in §4. Let B be the set of radii with two active classes having an infinite-order relative isometry. Each such radius is a complete separating circle by Lemma 4.1, and has an outer motion class valid on all ordinary outside contacts in both placements. If B is empty, apply Lemma 5.2 and R1 Theorem B. If B is nonempty, choose its outermost circle, which exists by the finite-layer argument of Lemma 4.2. Apply cluster surgery there, assigning its inner disk to the common outside class.

The resulting witness still has global motions fixing c. At smaller radii there are no seams; at the chosen radius no cross-motion ordinary circular seam remains; at larger radii all previous ordinary circular seams and their motion classes are unchanged. Thus the two-active hypothesis still holds and all remaining two-active relative isometries have finite order. Lemma 5.2 now gives finite actual R for the NEW witness (recompute the straight skeleton and seeds; no assertion that the old R survives). R1 Theorem B yields exact polygonalization preserving the new motion list. If the initial witness was minimal, the inner cluster consisted of exactly one owner, so the surgery changed only its motion and did not change the count. QED.

A useful necessary condition: in the global compact-closure regime, a minimum witness for a strict inequality of minima must have at least one centered circle with THREE or more distinct active motion classes. In particular compactness of the global group alone is not asserted sufficient. Local compact holonomies in R5–R2 may have different centers in different complements, and need not give one common global center. Theorem 5.3 is not an automatic theorem for all such local configurations.

### 5.3 TWO-MOTION, arbitrary parents and piece count

**Theorem 5.4.** A Jordan witness with at most two distinct actual isometries implies a polygonal Jordan witness with at most the same number of pieces. If it is minimal then equality of the minima follows.

Proof. Normalize one motion to identity. For one motion, the parents are congruent (the exact cover is transported by that motion). Otherwise let the second be h. If the cyclic group generated by h is discrete, R1 Theorem C directly polygonalizes the given witness. A plane isometry of finite order, a nonzero translation, and a nontrivial glide reflection all generate discrete cyclic groups: in the last case its square is a nonzero translation. The only remaining possibility is an irrational rotation about a point c. The global group then fixes c and at most two classes are active at every radius, so Theorem 5.3 applies. This proves the arbitrary-k statement. For a minimum witness the constructed count cannot be smaller than its minimum, because every polygonal Jordan witness is a Jordan witness. QED.

**Corollary 5.5 (stronger three-piece repeated-motion case).** If S,T are noncongruent and a three-piece Jordan witness has at most two distinct motions, its actual residual R is finite and it can be polygonalized preserving the original motions and physical graphs.

Proof. Only the irrational-rotation case needs discussion. If R were infinite, Lemma 5.2 would imply a radius with two active classes of infinite relative order, giving a full separating circle. At least one piece lies inside it. At least two pieces must lie outside it, since otherwise the sole outside owner would contain the whole polygon exterior boundary: the circle disk is inside the polygon, touches its exterior only at finitely many points (a circle intersects each polygon edge in at most two points), and inside owners cannot contain any exterior open segment. Closedness and Jordan separation would force that sole outside owner to equal the parent, contradicting the inside piece. Hence there is exactly one inside piece, the round disk. By R2 Lemma 3.1 it shares an open circular arc with each of the two outside pieces. Lemma 4.1 assigns both outside pieces the same motion v. All exterior ownership intervals belong to these two pieces, so EXTERIOR-DIVERSITY (R2 §6) forces T congruent to S, a contradiction. Thus R is finite. QED.

Corollary 5.5 concerns noncongruent parents; the R1 stationary-exterior/rotating-disk counterexample with congruent parents remains valid. The two-motion theorem also treats the R2 four-piece counterexample with two rotating semicircular pieces: merge the entire inner disk cluster, then reassign its motion, which is permitted when the objective is an upper bound on the minimum. No claim of polygonalization with the original prescribed list is made in general.

## 6. A finite-linear-part obstruction in the full-plane regime

The compact-center argument does not apply when the local closure contains the entire translation plane. Here is an additional restriction on actual residual material that does not assume rectifiability.

Use an unoriented tangent line at a point of an intrinsic Jordan circle in the following precise sense: the limiting direction in the projective line of all secants from that point to nearby distinct boundary points exists. This is a two-sided local germ property, independent of parametrization, preserved by Euclidean isometries. It need not exist at a marked junction.

**Theorem 6.1 (TANGENT-FINITE).** Suppose the group generated by the orthogonal linear parts of all f_j^{-1}f_i is finite. Then the nonisolated part of K_i cannot contain a nondegenerate relatively open subarc admitting a regular C^1 parametrization. In particular if every nondegenerate material arc component of the residual closure has such a subarc, R is finite and fixed-motion polygonalization follows. No tangent assumption on the original seeds or elsewhere on the boundary is needed.

Proof. Let L be the finite linear group. Of the finitely many residual seeds (original marks outside F), retain the tangent lines only for those at which the defined two-sided tangent exists. This gives a finite list of directions, possibly empty. Let V be their orbit under L, still finite.

Take any x in R with a tangent line. Choose an actual residual path to it from a seed, and take the LAST vertex of this path which is a seed. If x itself is a seed, its direction belongs to V. Otherwise all later vertices are unmarked in both placements: any original mark outside F is a seed. Every edge after the last seed is an ordinary local match, including the edge departing that seed. Indeed at a multi-site or parent vertex marked in the used placement all incident owner occurrences are marked in that placement, so a destination outside F would also be a seed. Thus each of these edges identifies whole local boundary germs by an isometry (identity in source coordinates or f_j^{-1}f_i in target coordinates). Existence of the tangent at x transports backwards through these germs to the last seed. The tangent at x is therefore the L-image of one of the finite seed directions, and belongs to V.

Now suppose a regular C^1 open subarc J lies inside nonisolated residual material. Its relative interior on the intrinsic owner boundary is open, its nonzero derivative gives a continuous tangent-line direction, and R is dense there by definition of K_i. At every R point of J the tangent direction lies in V. Continuity forces the direction on all of J to lie in the closed finite set V. Connectedness makes it constant. A regular C^1 plane arc with constant unoriented tangent line is straight: project its parametrization onto the perpendicular direction, whose derivative vanishes identically. This contradicts R1's absence of locally straight points in K_i. This proves the assertion. The finite-component structure in R1 then gives finiteness of R under the stated subarc hypothesis. QED.

For example this applies to all translation-only motion lists (even if their group closure contains R^2), or to lists with a finite group of relative rotation/reflection linear parts. An infinite noncircular residual in such a full-plane regime would have to be nowhere regularly C^1 on its nonisolated material. The theorem makes no claim that all Jordan arcs are smooth somewhere; they need not be. It does not establish the same conclusion for infinite linear-part groups, or rule out genuinely wild noncircular infinite residuals. The last-seed argument is about legal contacts, not all group iterates.

## 7. Consequences for the main conjecture, and precise remaining cases

Let d_J,d_poly be the minima from the question. Always d_J<=d_poly; R1 proved equality for d_J<=2. The following are new unconditional statements about classes of minimum witnesses:

- If a minimum three-piece witness contains a round disk, DISK-3 gives d_J=d_poly=3, without CONTACT. Therefore any counterexample with d_J=3 must have no round-disk owner in ANY minimum witness.
- If a minimum witness of any count uses at most two distinct motions, TWO-MOTION gives equality. For three pieces all three motions must therefore be pairwise distinct in every minimum witness of a strict counterexample. For noncongruent parents Corollary 5.5 even preserves the original motion list if two coincide.
- If a minimum witness has a global common center and at most two active motion classes per centered circle, TWO-ACTIVE-CIRCLE gives equality. Its infinite residual can be removed by merging in nonminimum witnesses or changing a single disk motion in minimum witnesses.
- If a compact-global witness has an infinite actual residual but none of its centered circles has three active classes, a full separating circle is necessary. Partial circle orbits not making such a circle cannot yield infinite residual in this regime. This follows from Lemmas 4.1 and 5.2.
- In the finite-linear-part regime a hypothetical full-plane-closure obstruction has nonisolated residual arcs with no regular C^1 open subarc, by Theorem 6.1. This is a necessary condition on material, not on arbitrary inactive boundaries.

What remains unresolved:

1. General three-piece minimum equality. In the compact-global case with all three distinct active classes on the same radius, the signed trace balance has three terms; it does not imply invariance under a single relative rotation. Angular partial isometries on arcs may have several different shifts/reflections. A classification of their finite discontinuity sets and physical triple sites, or a motion-changing construction for them, is still needed. Theorem 5.3 cannot be used by ignoring a third active class. For merely local compact holonomies there is the additional problem of connecting slots whose circle centers are transported differently; there may be no globally invariant disk to merge.
2. The full-plane closure regime. Finite linear parts give the tangent restriction, but even in that subclass an arbitrary Jordan arc may be nowhere regularly C^1. No realization of a genuinely noncircular infinite residual is provided, nor is it excluded. A useful further direction is to use finite material-arc partitions of R1 and actual partial-isometry domains, rather than full affine-group orbits, to obtain a recurrence rigidity theorem without tangent or length assumptions.
3. Four-piece regular-polygon existence equivalence. The inherited (3,9) and (6,8) equivalences remain valid, and Theory R6 strengthens the latter in several complete-record subclasses without closing the pair. The new all-k criteria apply to any other regular-polygon witness meeting their hypotheses, but no complete verification for the other candidate pairs or new unconditional pair-level result is made. Theory R6's ANG-FLOW is a complete-record tool, so cannot simply be assumed on the unrecorded circle material in this round.
4. No strict inequality of the unrestricted minima is established. The CONTACT-failure example has congruent parents. A genuine negative result would have to exclude all polygonal witnesses of the candidate count with changed motions, not merely show that one signed trace or residual orbit is infinite.

All new claims distinguish original polygonality, fixed-motion replacement, and minimum equivalence. In particular a cluster merge gives an upper bound on a polygonal minimum after finite synchronization, not necessarily the same number of pieces for a nonminimum witness. No whole-plane orbit is used as a substitute for actual transitions. No original boundary is assumed to have zero area, finite perimeter, or finite internal orbits. No other research branch or Context is changed.
