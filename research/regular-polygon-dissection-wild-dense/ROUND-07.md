# Dense wild-boundary Round 07 — complete involutory bad-pair exclusion and one-sided separated-locus dynamics

2026-12-16 JST. Ordinary paper proofs. Continue the independent full-plane-dense triangle–square (Dudeney) lane. No Lean execution or independent referee certification. The general exactly-two-wild problem, for rotations of order >=3, and the general all-three-wild overlapping-locus problem are still OPEN.

## 0. Results

Use the exact compact-cover reduction of [R1,R2,DG,D1–D6]: unit equilateral triangle S, equal-area square T of side s=3^(1/4)/2 and diameter D=3^(1/4)/sqrt(2), exactly three regular closed cores with nonempty connected interiors and connected complements, three distinct motions, and one unique triangle tip in each core. All reflections and positive-area boundaries are permitted.

**INVOLUTION-DUDENEY (complete exclusion).** There is NO three-core witness with exactly two non-Jordan cores whose relative isometry has order two, including BOTH half-turns and reflections. No assumption about the full group closure, boundary length, boundary area, finite intersections of Jordan curves, or finite forced-block incidence is used. This is a full solution of the order-two subcase, not an extra necessary condition. The proof has three new ingredients:
1. **EXPOSED-TIP-RIM:** for an involutory relative pair, the actual unique bad tip ownership forces the third Jordan disk to meet the square rim in a nondegenerate arc. In particular both remaining two-owner regions are Jordan domains by D6 ONE-CROSSCUT.
2. **INVOLUTORY-PORT-SEPARATION:** when the two residual masks are Jordan domains and the relative pair is involutory, each free face is a Jordan domain. A path of either color outside such a face can be shortened along its Jordan rim without passing through the other color's (possibly saturated) admissible port set. The ACTUAL two-slot vacancy condition makes the two saturated port sets disjoint even at this stronger shortcut level. Consequently actual regular attachment ports of the two colors cannot alternate around the free face, even when both sets are infinite.
3. **INVARIANT-CROSSCUT-REPLACEMENT:** each free face with ports of both colors admits one Jordan crosscut separating all of those ports, chosen equivariantly over its finite orbit. Invariant half-turn faces cannot have ports of both colors at all; invariant reflection faces have an invariant crosscut. In the other faces use D3's one-sided construction. Every original regular attachment and all needed component connectivity survive, with forced labels and C unchanged. D2 FACEWISE-RECOVERY and CORE-J3 contradict the exact resulting all-Jordan dissection.

The replacement theorem in items 2–3 applies more generally to any finite-pair exact two-color allocation with an involution and two Jordan residual masks. It overcomes D4's abstract double-infinite obstruction by using the actual availability of both placements, not just null forced blocks or a finite symmetry.

**ONE-SIDE-SEPARATION:** for any actual three-core witness in the R2 WILD-LOCUS setting, for every pair i,j,

    B_i intersect B_j = empty
       iff f_i B_i intersect f_j B_j = empty.

Here B_i is the closed locus of non-local-connectivity of the core. One separated placement suffices for the full finite clopen itinerary conclusion of D6. This is a new compact partial-dynamics theorem: if a continuous map on a compact set is an isometry on each member of a finite disjoint compact partition, and its image COVERS its domain (but is not assumed contained in it), then its image actually EQUALS its domain and the map is bijective, with finitely many forward itineraries and periodic itinerary classes. The proof uses backward histories and finite separation, not measure or rectifiability.

**ANISOTROPIC-LONG-TRANSLATION:** normalize motions to id, translation by t, and a direct irrational-angle rotation h. With D_* the largest ACTUAL core diameter, no witness exists whenever

    t notin D_* (S-S).

The difference hexagon S-S here is for the unit triangle, centered at zero. In particular |t|>D_* suffices without any separate source separation hypothesis; D_*<D, so |t|>=D is now fully excluded. There is a uniform strict threshold D_0<D from D6's compact anchored-triangle geometry; |t|>D_0 is sufficient. Directionally, a translation perpendicular to any triangle side of length >=(sqrt(3)/2)D is already excluded. This is a genuine extension into translations shorter than the square diagonal. It uses the exact difference body of the trimmed bad-locus region and ONE-SIDE-SEPARATION.

**NO-TRIPLE-ITINERARIES:** if there is no common point of all THREE bad loci in EITHER placement, the bad-locus partner dynamics on the compact disjoint union of intrinsic tagged bad loci has a finite clopen partition into complete itinerary classes. Its map is periodic on the entire tagged space; every class return is a finite-order actual isometry, possibly identity. This applies even when ALL three pairs have nonempty overlapping bad loci. In the id/translation/irrational-rotation case every class return is an actual identity word. Thus any nonperiodic bad-point dynamics in this regime must encounter, or accumulate through, triple overlaps; we do not claim all triple overlaps are impossible. A finite pair overlap is necessarily contained in the triple overlap, by perfectness of the closed bad loci. At the six extreme vertices of the allowed translation difference hexagon, possible target pair overlap is at most a single triple-bad point; if it is absent the same exclusion follows.

Limits: finite bad rotation order >=3 is not solved. At such an order, a nonfree orbit can have multiple available slots and the stronger saturated port disjointness proved below need not hold. For three wild cores, overlapping branches including triple bad points are not reduced to a continuous finite-branch map. Even without triple points, identity return words can occur in the actual group, so periodicity alone is not a full exclusion. No genuine noncongruent-host witness is constructed. These results do not substitute whole-plane measured cancellation for actual orbit cancellation.

The latest parallel [R9] still concerns the proper nondiscrete square–hexagon lane; the complete proper nondiscrete triangle–square exclusion of R7 is unchanged. No R9 finite period enumeration is imported here.

## 1. Two Jordan residual masks are forced in the involution case

Assume exactly two non-Jordan cores A,B and Jordan disk C. Normalize motions to id,g,h. By R2 the bad pair has finite relative order. Here suppose g^2=id, g!=id. Let x,y,p be the source tips of A,B,C respectively. Define

    R=int S minus C,        W=int T minus hC.

D6 ONE-CROSSCUT gives a single internal Jordan crosscut of C in S, with the rest of its boundary a rim arc consisting of the two arms at p. In particular R is the other Jordan cell. Recall the exact binary recurrence on the dense invariant generic set, and its cyclic sum:

    b(z)-b(g^-1 z)=r(z)-w(z),    0<=b(z)<=r(z),
    r=1_R, w=1_W,
    r(z)+r(gz)=w(z)+w(gz).                              (1.1)

The indicators in (1.1) are on the generic set; the residual masks themselves are actual regular open sets. D3 gives the common free region

    F=R intersect gR = W intersect gW.                 (1.2)

It is nonempty in the hypothetical two-wild witness. D1 gives a common interior fixed point O of g: for a half-turn use its center, for a reflection use the midpoint of a free point and its image. Thus O belongs to the interiors of S,gS,T,gT.

### 1.1 EXPOSED-TIP-RIM

At least one of x,y is outside gS. If both belonged to gS, they would be two of its vertices, since |x-y|=1=diam(gS). There are only two unit equilateral triangles with that side. If gS is the other one across line xy, its interior is disjoint from int S, contrary to the interior fixed point. Thus gS=S. This is impossible by D6 CYCLIC-TIP-EXCLUSION: the two respective tip images x,gy are distinct vertices of S at distance 1>D, or they coincide with identical full local sectors; neither is allowed.

Take an exposed bad tip v in {x,y} minus gS. Near v the closure of R equals S, by unique C-tip ownership; gR is absent by positive clearance from gS. Thus

    K=cl(R union gR)

has precisely the full local 60-degree cone at v. Equation (1.1) implies

    K=cl(W union gW).                                  (1.3)

Indeed on the dense generic set the two open unions have the same membership (the two nonnegative sums are equal), and a dense set determines the closure of any open set. We do NOT assume that a union of regular open sets is regular open.

Write Fill(K) for K together with all bounded components of its open complement. The closed union S union gS has connected exterior: both convex sets contain O, and every point outside their union can move radially away from O to a sufficiently large circle without entering either. Consequently every exterior point near v which lies outside S union gS is in the unbounded complement of K. In a small ball about v, gS is absent and K is exactly S there. It follows that Fill(K) has the same local 60-degree cone at v.

Suppose hC met the square rim in at most one point. Then frontier T is contained in cl W. For every rim point outside hC this follows from local clearance and regularity of T; the possible one remaining point follows by closure along the square rim. Similarly frontier(gT) subset cl(gW). In view of (1.3), K contains both complete square rims and is contained in T union gT. The latter union has connected exterior by the same common-center radial argument. Therefore

    Fill(K)=T union gT.

For inclusion of each whole square, any missing interior point must be in a bounded complementary component of K since its complete square rim is in K. Conversely the exterior of the union is connected unbounded and disjoint K. At v, which belongs to K, at least one square in the union contains v and supplies its entire local sector of opening >=90 degrees (or a half-plane/full neighborhood). This is impossible inside the local 60-degree cone of Fill(K). Contradiction.

Thus hC has at least two distinct square-rim points. The target version of D6 ONE-CROSSCUT applies: each component of its internal boundary parameter intervals gives a simple crosscut, any two such crosscuts would divide the host into at least three Jordan cells occupied by the three connected cores, making all cores Jordan. This contradicts the assumed wild pair (also CORE-J3). Hence exactly one internal crosscut occurs, the complementary rim arc is connected and nondegenerate, and W is the other Jordan domain.

This proves EXPOSED-TIP-RIM. It is important that the exposed tip has a full actual sector, not a putative angle fraction at a point; the argument uses the unique tip ownership and the two-slot cyclic identity. No assertion about target contact for rotation orders >=3 follows from the exposed-tip proof: the two bad tips could belong to DIFFERENT other rotated host images.

## 2. A topology lemma for two Jordan masks and an involution

For this section suppose R,W are bounded Jordan domains, g is a nonidentity involutory Euclidean isometry, and (1.1)–(1.2) hold for an actual two-color allocation A,B with motions id,g and with C fixed. The relevant free interiors of A and B are g-invariant, and the forced faces outside F have the unique cyclic labels, as in D1/D3. No finite overlay assumption is made. We show the existence of a connected-interior replacement with a finite-arc seam in every free face, preserving all forced labels.

### 2.1 Every free face is a Jordan domain

Set L_R=frontier R union g(frontier R). It is a finite union of Jordan curves. Every component U of F=R intersect gR is a complementary face of L_R and has frontier contained in L_R. Use the full overlay L of D3 (parent/third boundaries and their images) for all actual regular ports and forced faces; a component of F is also a face of that overlay, since all defining inequalities are strict throughout F and no constraint carrier passes through it.

F is regular open, and its component U is regular open: int cl U is contained in int cl F=F, and any point of int cl U lies in the same open component of F as U, by density of U in its closure. Let

    E0=(plane minus cl R) union (plane minus g cl R).

E0 is open connected unbounded (both exterior domains share the region sufficiently far away), and cl E0=plane minus F, by the Jordan property of R. We show plane minus cl U is connected. Any open component of that complement meeting plane minus F must meet E0, hence belongs to its unbounded component. Thus any other component V would lie entirely in F, and equal some different free component U'. Indeed components of F distinct from U are disjoint from cl U (each point has an open neighborhood in its own F component), so a component meeting U' contains U'.

The boundary of such U' is compact and not totally disconnected: otherwise its removal would not disconnect the plane, by the elementary compact totally disconnected detour lemma of D3 §5.2, whereas U' is a bounded nonempty open complementary domain of its own boundary. Thus its boundary contains a nondegenerate compact continuum in L_R. The local-arc lemma of D2 supplies a point of that continuum where L_R is locally one Jordan arc, with a small split-chart disk. One side belongs to U' (it approaches that boundary point and is disjoint from L_R); at most one side can be in F, since crossing the single constraint arc violates at least one of the two Jordan-domain conditions. The other side is in E0. The whole small chart is disjoint from cl U: no points of U can lie in either local open side, and U itself misses L_R. Hence U' connects to E0 through the chart in plane minus cl U, a contradiction.

Now U and plane minus cl U are both connected open, with common compact nowhere dense frontier frontier U, by regular openness. The finite union L_R is a compact locally connected set disjoint from U and containing frontier U. For clarity, a finite union of compact LC sets is LC: at a point ignore the finitely many sets not containing it by positive distance, take small relatively open connected neighborhoods in each of the sets containing it, and unite them at the point to obtain an arbitrarily small connected relative neighborhood. DG's elementary two-domain recovery applies. Thus frontier U is a Jordan curve, and U is its bounded Jordan domain.

This proof handles infinitely many components and does not equate simple connectivity alone with Jordan boundary. D2 also gives the null-family property for these bounded faces, which will be used after replacement.

### 2.2 The actual admissible domains and disjoint saturated rim sets

For color A and B respectively define the open availability domains

    P_A=R intersect W,        P_B=R intersect gW.

The actual source interiors U_A,U_B are contained respectively in P_A,P_B, since their images are in W. Both P_i contain F; they need not be connected. Every Jordan loop contained in either P_i bounds a whole disk in P_i: the complement is a union of two connected closed exteriors of Jordan domains, which share infinity and are therefore connected unbounded. It cannot meet the bounded side of a loop contained in P_i. The same property holds for gP_i.

Fix a free face U. Let the larger admissible rim sets be

    H_A=frontier U intersect (P_A union gP_A),
    H_B=frontier U intersect (P_B union gP_B).

Then

    H_A intersect H_B = empty.                         (2.1)

Indeed the four possible cross-color intersections before restricting to the rim all lie in F:

    P_A intersect P_B       subset W intersect gW=F,
    P_A intersect gP_B      subset R intersect gR=F,
    gP_A intersect P_B      subset R intersect gR=F,
    gP_A intersect gP_B     subset W intersect gW=F.

Since frontier U is disjoint F, (2.1) follows. This is the crucial stronger separation on the rim. For an arbitrary finite group, disjoint original free-side colors alone does NOT imply this. In the involution case it is exactly the actual two-slot vacancy structure: outside F the source orbit cannot have both slots available, and neither can the target orbit. In particular we did not assume that a forced exterior component is a polygon or that it has finitely many attachments.

### 2.3 PORT-SHORTCUT lemma

Let U be a Jordan domain contained in an open set P such that every Jordan loop in P has its bounded side in P. Let a continuous path gamma with compact image in P start and end in cl U. It can be replaced by a continuous path in cl U with the same endpoints, whose portions in U lie in the original path image and whose portions on frontier U lie in P intersect frontier U.

Proof. Decompose the open set of parameters for which gamma lies outside cl U into its disjoint open interval excursions. Each such interval has endpoints mapping to frontier U; if the endpoints coincide, replace the excursion by that point. Otherwise extract a simple arc from the excursion path with just its endpoints on frontier U (DG path-to-arc lemma, or elementary arc extraction in a metric path image). Its open interior lies outside cl U and the whole arc is in P. Join the same two endpoints by any Jordan crosscut in U, which lies in P including endpoints. Together the two arcs form a Jordan curve in P.

The crosscut divides U into two Jordan domains. Its two local sides at an interior point are in opposite global sides of the new curve (the exterior arc is absent in a sufficiently small chart). Hence those two domains are on opposite sides of the new curve. Each of the two open original rim arcs between endpoints belongs to the corresponding side, by taking closure and noting that it misses the curve. One of the two rim arcs is therefore in the bounded side. By the loop-filling property that entire rim arc, with its endpoints, is in P. Use it as the replacement for this excursion.

For infinitely many excursions choose the replacement arcs so their diameters tend to zero as the excursion parameter lengths tend to zero. Indeed gamma is uniformly continuous and its compact image has positive clearance from P^c. Since frontier U is a Jordan circle, sufficiently close endpoints can be joined by one of its two subarcs of arbitrarily small diameter (uniform continuity of the circle parametrization and inverse). For small excursions choose this small subarc, which is in P by the clearance. There are only finitely many excursions of parameter length above any fixed positive threshold; for the others the preceding small-arc choice is possible. For the remaining finite large excursions use the loop-filling construction. Parametrize each replacement continuously on its own interval, preserving endpoints. The resulting path is continuous: away from accumulations of replaced intervals this follows by construction; at an accumulation the original path and the replacement arcs have diameters tending to zero, and their endpoints approach the same limit. This proves the lemma, including paths with infinitely many contacts with the Jordan rim.

No finite transverse crossing hypothesis or local smoothness of U was used.

### 2.4 Nonalternation of all actual saturated attachment ports

Use D3's actual regular-arc component graph M_i. An actual port of color i on frontier U is a regular split-arc point of the full overlay L witnessing an adjacency of an original free component to a forced face of that color: a small full chart is in U_i and its free side belongs to the indicated component. In particular the port point itself lies in the open U_i. Let E_i(U) consist of these actual ports together with the g-images of all actual ports of the same color on frontier(gU). Thus it is the full orbit-saturated port set expressed on this one rim. Each E_i is relatively open in the Jordan rim (the split chart gives an open boundary subarc of ports), and E_i subset H_i. Opposite sets are disjoint by (2.1). We use ACTUAL ports rather than all possible boundary contacts or all points in H_i.

Claim: no four distinct points of frontier U in cyclic order can belong alternately to E_A,E_B,E_A,E_B.

If both sets are nonempty, both original free colors occur in U (by the original g-invariance of free interiors). For each i choose a basepoint z_i in U_i intersect U. Given an actual port p in E_i, it lies either in U_i or gU_i. In the former case join p to z_i by a path in the connected open U_i subset P_i. In the latter case join them in gU_i subset gP_i; the basepoint belongs to that set also, by invariance inside F. Apply PORT-SHORTCUT with P_i or gP_i. The result lies in cl U, its interior portions in U_i intersect U, and its rim portions in H_i. For any two saturated actual ports of the same color concatenate their paths through z_i.

The paths thus obtained for the two colors are disjoint: their parts in U lie in the disjoint original free interiors, and their parts on the rim lie in H_A,H_B, which are disjoint by (2.1). If their four endpoints alternate around the Jordan rim, disjointness is impossible. Here is a precise reduction to the ordinary crosscut theorem, even though the paths may run along the rim. Their compact images are positively separated. In closed-disk coordinates for cl U, push the first path a sufficiently small distance radially toward the disk center, then join its two new endpoints back to the old endpoints by short radial arcs. This stays away from the other compact path by uniform continuity and separation; its interior lies in U. Extract a simple crosscut with these endpoints. Its two complementary cells in U have the other two boundary endpoints on opposite rim arcs. A path in cl U between these endpoints avoiding the crosscut is impossible, since the closures of the two cells cover cl U and meet precisely on the closed crosscut. This contradicts the second path. Hence nonalternation holds.

Note the proof did not require U_i intersect U to be connected. In fact there may be infinitely many components of both free colors, with arbitrarily long connections in the original coloring. The shortcuts may leave those original interiors ON THE RIM ONLY, and (2.1) guarantees that this does not create an opposite-color collision. This is what bypasses the double-infinite incidence problem rather than assuming it away.

## 3. INVARIANT-CROSSCUT-REPLACEMENT and contradiction

### 3.1 Separate all ports by a single crosscut in each relevant free face

If both E_A(U),E_B(U) are nonempty, their nonalternation implies that there exist two distinct rim points a,b outside both sets, such that one of the two open boundary arcs between a,b contains ALL E_A and the other ALL E_B.

To see this, choose a0 in E_A and b0 in E_B. On each of the two rim intervals from a0 to b0, all A ports must precede all B ports, for a B followed by an A would give the forbidden alternating four endpoints with a0,b0. Choose a separating threshold point on each interval. Because the port sets are relatively open and disjoint, the thresholds can be taken outside their union; the two are distinct because a0,b0 have port neighborhoods of their own colors. This argument permits infinitely many ports and arbitrary gaps between them.

Choose a Jordan crosscut in U from a to b (Schoenflies for a Jordan disk). Color the two complementary open Jordan cells according to their respective port arcs. This new coloring has one connected open free region of each color. It preserves every original actual regular attachment: at each port the cut is absent in a sufficiently small chart, the new color on the free side is its assigned color, and the forced side has the unchanged same color.

The cut and coloring must be g-equivariant over the face orbit, not just correct in one face. There are three cases.

* If gU!=U, do the construction in U using the SATURATED port sets and transport the entire cut and coloring by g into gU. The saturation ensures all original ports in both faces are respected.
* If gU=U and g is a half-turn, both port sets cannot be nonempty. The action of g on the Jordan boundary is an orientation-preserving nonidentity involution of a circle, hence has no fixed points (a circle orientation-preserving finite-order homeomorphism fixing a point is identity, by monotonicity after cutting at the fixed point). For a in E_A its distinct image ga is also in E_A, and the two complementary arcs are interchanged by g. For b in E_B, b and gb therefore lie in opposite arcs, giving alternation. Contradiction. This case goes to the one-sided construction below.
* If gU=U and g is a reflection, its action on the Jordan boundary reverses orientation and has precisely two fixed points (for an orientation-reversing circle involution use a decreasing lift, or the two interval halves). The corresponding two open rim halves are exchanged. Each nonempty relatively open invariant port set meets both halves. In a single half, neither an A-B-A nor a B-A-B order is possible: reflect the middle opposite-color point into the other half to obtain alternation. Thus there is just one ordering of colors in that half, with a threshold c outside the port sets; gc is the threshold in the other half. The two arcs between c,gc are invariant and contain the respective complete color port sets.

  The reflection axis intersects frontier U exactly at the two fixed points and intersects U in the open segment between them. The two open halves of U are Jordan domains: their boundaries are the corresponding Jordan rim arcs plus that straight segment, by the Jordan crosscut theorem. Choose an arc in one half from c to a point in the interior of the axis segment, with open interior in that half (Schoenflies), and adjoin its reflected arc. This is an invariant Jordan crosscut of U with endpoints c,gc. Its two complementary cells are individually invariant, because their distinct rim arcs are individually invariant. Assign the colors as above.

This proves an equivariant one-crosscut replacement in every orbit with both colors' saturated ports nonempty. There is no need to match crosscut endpoints between different free-face orbits.

### 3.2 Combine with the one-sided construction; exact covers and connectivity

For any orbit of free faces where one color has no saturated actual ports, that color has no adjacent forced blocks in that orbit. Thus D3 COUNTABLE-ONE-SIDED applies to this orbit with that color as small-network color (its incident-block set is empty). If that color never occurs there, simply give the free face to the other color. If it occurs with no ports, the special seed case of the D3 graph construction handles it; in particular if the original color has forced blocks anywhere, every free vertex must have an attachment by the connectedness of M_i. Use D3's finite seed/patch and filling argument, equivariantly over such an orbit. Its seam is carried by finitely many Jordan arcs/circles in the closure of each free face. There is no requirement that a single common small-network color work for all orbits.

In orbits with both port colors, use §3.1's crosscuts. All original forced faces and their same-color block connections are retained everywhere. To see that both new interiors are connected, use the connected original graphs M_i from D3:
- in a two-port free face all its original free vertices of one color can be represented by the ONE new free cell of that color, with every original attachment preserved;
- in a one-sided orbit use the finite selected network of D3, which preserves the requisite connections between forced blocks and joins every retained or new free component to the original connectivity graph (including the special sole-seed case).

These operations can be combined since they are independent in separate free face orbits: any finite original path in the graph is converted to a finite new path, contracting the free vertices of the crosscut faces and replacing traversals of the other faces by the D3 selected connections. Forced-block crossings remain intact. Every new open region belongs to one of these connected color systems, by the D3 filling lemma or because it is a port-bearing crosscut cell. Thus closing the assigned open sets gives nonempty compact regular closed A',B' with connected interiors. Their interiors cannot acquire any additional component disjoint from the assigned open sets, because those are dense in their respective closures.

The exact binary cyclic equations still hold on a dense set avoiding old and new boundaries. Outside F all labels remain forced and unchanged. Inside F both source and target slots are available, and a g-invariant free coloring solves the recurrence. The new arc carriers, together with L, form a compact nowhere dense set by D2 null-face gluing; a dense invariant generic set can equally be obtained by avoiding the countable group translates of the finite core and host frontiers. Thus the generic exact equations give the full closed covers

    S=A' union B' union C,
    T=A' union gB' union hC,

with pairwise disjoint interiors in both placements, by regular closure and density as in R1/D3. For example every missing point of an exact host would have an open relative neighborhood missing the finite union of closed cores, contradicting density; an open overlap of two interiors would contain a generic point, contradicting the binary equations. The closures remain in their respective original host constraints because the assigned open free and forced regions do so. No sum of piece areas or null-boundary hypothesis was used.

Finally every new seam inside a free face has a finite Jordan-arc carrier; outside the free faces all seams are carried by L. D2 FACEWISE-RECOVERY implies the new cores are Jordan in the distinct regular-host setting, using hole exclusion for the actual replacement, compact finitely Suslinian carrier and two-domain recovery. Alternatively use the explicit common-frontier LC argument there. The third C is unchanged Jordan. CORE-J3 contradicts this exact all-Jordan three-core dissection.

This completes INVOLUTION-DUDENEY, with no restriction to finite intersection counts or one-sided finite incidence. It is precisely the case in which the actual two-slot vacancy law makes all saturated shortcut port sets disjoint. For q>=3 one can have multiple simultaneously available positions on a nonfree orbit; the four intersections in (2.1) then need not lie in F. The original actual ports remain opposite-color disjoint inside the free side, but that is NOT enough to justify the boundary shortcuts used here. No general finite-order exclusion is inferred.

## 4. ONE-SIDE-SEPARATION: an exact compact partial-map theorem

### 4.1 A covering local-isometry map cannot have escapes or folds

Let K be a nonempty compact subset of a metric space (here the plane). Suppose

    K=K_1 disjoint_union ... disjoint_union K_m

is a finite partition into nonempty compact sets, and M:K->ambient is an isometry on each K_j (the restriction of an ambient isometry suffices). Suppose only that

    K subset M(K),                                     (4.1)

not that M(K) subset K. Then M is actually a bijection K->K, with a finite clopen partition into complete forward itinerary classes, on which some periodic iterate is a fixed composition of the branch isometries mapping the class onto itself.

Proof. M is continuous on K since the partition pieces are clopen there. Choose a>0 less than the minimum distance between distinct partition pieces, or any positive a if there is only one. Define K_infty as the compact subset of K whose forward trajectory remains in K for all nonnegative times. It is closed by induction using continuity on K: the finite-survival sets are nested compact sets.

Fix x in K. By (4.1) for each n choose a prehistory y_n in K with M^n(y_n)=x and with all its intervening states in K (successive choices of preimages in K). A subsequence with n->infinity has y_n->y in K. For each fixed j, by induction the j-th iterates along this subsequence converge to M^j(y) in K; hence y in K_infty. For sufficiently large n along it, |y_n-y|<a. Both trajectories lie in K through time n, and two points at distance less than a are in the same branch. Inductively their distance is preserved at every step through time n, giving

    dist(x,M^n(y))=dist(y_n,y) -> 0.

The points M^n(y) belong to K_infty, which is closed. Therefore x in K_infty. As x was arbitrary, K_infty=K. In particular M(K) subset K, and (4.1) makes M onto K.

For two points of K at distance less than a, the same induction now shows identical entire forward branch itineraries. Compactness gives finitely many distinct complete itineraries by choosing one representative from each (they are a-separated). Each class is open by the a-ball property and closed because the other finitely many classes are open. M sends a class into the class of the shifted sequence. Since M is onto K, the induced map on the finite class set is onto, hence a permutation. It maps each class ONTO the next: any point of the next has a preimage, necessarily from the unique predecessor class. M is injective within a class, because all its points are in one first branch and that restriction is an isometry. Together with the permutation of classes, this proves global injectivity. A periodic class of length k is mapped onto itself by the fixed k-fold composition of its branch maps, proving the assertion.

This is a compactness argument about actual sets and trajectories. No measure-preservation, nonwandering hypothesis, finite total length, or finite cardinality of K is assumed. The key distinction from a general piecewise isometry with discontinuities is the disjoint COMPACT branch partition.

### 4.2 Apply to actual closed bad loci

Let B_i be R2's closed non-LC locus of each core. In both placements every bad point belongs to at least two labels, in the precise inclusion form

    B_i subset union_(j!=i) B_j,
    f_i B_i subset union_(j!=i) f_j B_j.                (4.2)

At least one B_i is nonempty (CORE-J3 excludes all Jordan), so at least two are nonempty. If B_i is nonempty it is contained in the frontier of a non-Jordan hole-free core and contains no Jordan circle (R2 cycle certificate). It is not a finite set; see §6 for a stronger perfectness statement.

Assume the TARGET bad loci of labels 1,2 are disjoint. By (4.2),

    f_3 B_3 = f_1 B_1 disjoint_union f_2 B_2,
    B_3 subset B_1 union B_2.

Thus K=B_3 is nonempty, with a disjoint compact branch partition K_i=f_3^-1 f_i B_i, i=1,2 (omit an empty branch). Define M on K_i by

    M(p)=f_i^-1 f_3(p).

Its image is exactly B_1 union B_2, which covers K. Apply §4.1. It follows that B_1 union B_2=K, and the two images of the disjoint branches are disjoint by injectivity. Therefore B_1 intersect B_2=empty in the SOURCE as well.

Conversely assume the source pair is disjoint. Then K=B_3=B_1 disjoint_union B_2, and the branch maps M(p)=f_3^-1 f_i(p) have image covering K by the target inclusion (4.2). The same argument makes them bijective onto K and shows f_1 B_1 and f_2 B_2 disjoint. Relabeling proves ONE-SIDE-SEPARATION for every pair.

Moreover in the separated situation the periodic itinerary classes of §4.1 are precisely the actual classes needed in D6 §3.2, in either time direction. On a nondegenerate compact class a nonzero translation or glide cannot act invariantly; an irrational rotation would imply a full circle by taking the orbit closure of any noncenter point. A nonempty bad locus has a nondegenerate class among its finitely many classes. Thus at least one genuine finite-order return is necessary, exactly as in D6, now under separation in ONLY ONE placement.

In particular if the two third-normalized direct branch rotations have angles theta_1,theta_2 such that every nonempty positive integer combination of them is irrational modulo 2pi, neither source nor target separation of labels 1,2 is possible in any witness. We do not assume that all such positive-combination conditions hold for a general dense relative group.

## 5. ANISOTROPIC-LONG-TRANSLATION: actual geometric expansion of D6

Normalize motions to f_1=id, f_2=tau_t (translation), f_3=h a direct irrational-angle rotation. Let D_* be the largest actual core diameter. D6 OPPOSITE-CORNER gives

    1/sqrt(3) <= D_* < D < 1,

so e=1-D_* is in (0,1/2). By the forced tip caps all B_i lie in

    K_trim=S minus union_(j=1)^3 B(v_j,e).

D6 computed its convex hull to be the truncated hexagon H_e with vertices

    (1-e)v_i+e v_j, i!=j.

We need its exact difference body rather than only its diameter. For any unit vector n order the projections of the three original vertices as a<=b<=c. Because e<1/2, the maximum projection among the six truncated vertices is (1-e)c+e b, and the minimum is (1-e)a+e b. Thus its width in that direction is exactly (1-e)(c-a). The support function of a convex difference body H_e-H_e is this width. Equality of all support functions (or elementary separation of convex polygons) gives

    H_e-H_e = (1-e)(S-S)=D_* (S-S).                    (5.1)

In particular the allowed difference hexagon is the regular hexagon whose six vertices are the vectors +/-D_*(v_i-v_j) for the three triangle side directions. It has circumradius D_* and apothem sqrt(3)D_*/2.

If

    t notin D_*(S-S),                                  (5.2)

the two TARGET bad loci B_1 and B_2+t are disjoint: a point of their intersection would be a difference of two points of K_trim, contrary to (5.1)–(5.2). By ONE-SIDE-SEPARATION the source bad sets are also disjoint. In the resulting finite itinerary map on B_3 (take source branches as in D6), both branch maps h^-1 and h^-1 tau_t have the same linear angle -theta, where theta is the irrational rotation angle of h modulo 2pi. A return of any positive length k has irrational linear angle -k theta, hence cannot preserve a nondegenerate compact bad class. Contradiction.

Thus (5.2) completely excludes the specified motions for all placements and all compact pieces in the reduced model. Consequences:
- |t|>D_* suffices, WITHOUT the separately known source disjointness required in D6. In particular |t|>=D is now excluded, including its equality case since D_*<D.
- D6 ROBUST-TIP-GAP gives a uniform geometric upper bound D_0<D on actual core diameter (compactness of the anchored moved triangle and square overlap). Hence t outside D_0(S-S), in particular |t|>D_0, is sufficient independent of the unknown pieces. No numerical value for D_0 is asserted here.
- With the explicit uniform outer hexagon D(S-S), any t on OR outside its boundary is excluded, since D_*<D. In the normal direction to a triangle side its radial bound is sqrt(3)D/2; every such translation of length at least that value is excluded. This is strictly below the square diagonal D.

The group in this motion class has full-plane translation closure for any nonzero t, as D6 proved via conjugate translations by the irrational rotation. We are not importing a discrete or proper-nondiscrete contradiction. The previous D6 failed inference that source separation follows DIRECTLY from the trimmed-source diameter bound was indeed invalid; it is repaired here by the independent compact covering-map theorem. The new strict bound |t|>D_* is valid, not a claim that |t|>=D_* always suffices.

### 5.1 Extreme translations and finite overlap

If t equals a vertex of D_*(S-S), choose a direction exposing that vertex strictly in this convex hexagon. In a generic such direction the maxima and minima of H_e are unique vertices. Any p,q in H_e with p-q=t must be these two extreme vertices. Therefore the possible target intersection B_1 intersect (B_2+t) contains at most one point.

By the perfectness argument in §6, a finite pair intersection in one placement must be contained in the triple bad intersection. Hence in this extreme case either target pair separation already gives the exclusion, or there is one specific triple-bad point at the truncated extreme contact. If the length equals D_* but t is not one of the six vertex directions, t is outside the difference hexagon and already excluded. We do not prove absence of that possible extreme triple point in general, nor do we use the unproved equality |t|>=D_*.

For t on the interior of a difference-hexagon edge, an intersection of the corresponding exposed faces can be a segment; the one-point conclusion does not apply there. For t inside the hexagon there can be genuine continuum intersections. These are the remaining geometric overlap cases of this method.

## 6. NO-TRIPLE-ITINERARIES: pairwise overlap dynamics without triple points

We can handle many overlapping cases, including nonempty intersections of every pair, as long as there is no simultaneous three-label bad point in either placement.

First recall a useful strengthening of R2's non-singleton conclusion. Every nonempty relatively open portion of B_i contains a nondegenerate continuum. Indeed actual non-LC points are dense in B_i by its definition. At such a point choose an arbitrarily small closed ball as in R2's boundary-bumping proof: components of its core intersection accumulating at the point have a Hausdorff limit continuum containing the point and reaching the small ball perimeter; the interior points of this limit are actual non-LC points. Taking the component of the limit in a still smaller closed ball at that point yields a nondegenerate continuum (boundary bumping again), wholly in the prescribed small neighborhood. In particular B_i is perfect if nonempty.

If a pair intersection B_i intersect B_j is finite, each point p of it belongs also to B_k: by perfectness of B_i, take other B_i points tending to p and avoiding the finite intersection. Equation (4.2) places those points in B_k, which is closed. The same argument in the target proves the finite-pair-intersection assertion used in §5.1. Note that an individual triple bad point is not excluded by this argument.

Assume now

    B_1 intersect B_2 intersect B_3=empty,
    f_1 B_1 intersect f_2 B_2 intersect f_3 B_3=empty.   (6.1)

Define the compact disjoint union of intrinsic tagged bad points

    X=disjoint_union_i ({i} x B_i),

omitting empty sets. At every source bad point there is exactly one other bad owner by (4.2),(6.1). This defines an involution sigma on X:

    sigma(i,p)=(j,p).

Likewise the target partner involution pulled back to intrinsic coordinates is

    tau(i,p)=(j,f_j^-1 f_i(p)),

with the unique other target bad owner j at f_i p. Each is continuous: within each tag its two possible partner subsets are disjoint compact sets, hence clopen; on each it is a fixed isometry of physical coordinates with a specified new tag. Both are bijective involutions. Set M=tau sigma. Its branch partition, specifying the source tag and the two successive partner tags, is finite and clopen; it is a fixed physical isometry on each branch with fixed resulting tag. There is no assumption that the three bad loci are pairwise disjoint. For example all three pair intersections may be nonempty at different physical sites.

Use the finite-itinerary argument of §4.1 on this tagged space: in each tag choose a common positive separation a smaller than the distances of its distinct nonempty compact branch pieces (a tag with one branch imposes no bound). Two points in the same tag with physical distance <a follow the same complete sequence of tags and branches, with distance preserved. Finitely many itineraries follow by compactness in each of the finitely many tags. The induced map is a permutation because M is bijective. Each itinerary class is clopen in its starting B_i tag, nonempty compact, and nondegenerate by perfectness. A periodic return of length k acts on the physical class by a fixed actual isometry, mapping the class onto itself.

Such a return must have finite order: nonzero translations and glides escape, and an irrational rotation would force a whole circle in B_i, impossible for its non-Jordan core by R2. Thus for each of the finitely many itinerary classes, some positive multiple of its itinerary period is the identity on it. Taking a common multiple gives

    M^N=id on X for some finite N.                      (6.2)

This proves NO-TRIPLE-ITINERARIES, an exact periodicity statement for the actual bad partner dynamics, including genuine pairwise overlaps. It is stronger than a statement about a finite number of local labels or about cancellation of total measured mass.

For id,translation,irrational direct rotation, every actual group element has linear angle an integer multiple of the fixed irrational angle. A finite-order actual group element must then have trivial linear part, and being a finite-order translation must be the identity. Thus every class return in (6.2) is represented by an actual identity isometry word. The existence of such words is not contradicted by full-plane density: the Euclidean group has relations, and longer alternating words can have zero net rotation and translation. We do not claim that every admissible word is nontrivial merely because the pairwise motions have infinite order.

In a general all-direct group whose actual branch return words can independently be shown to have no finite order, (6.2) gives an exclusion. Otherwise it supplies a finite class decomposition to analyze. In the presence of triple bad points, the partner relation is not single-valued and need not have separated branch sets; the proof of (6.2) does not apply. ONE-SIDE-SEPARATION remains applicable if any pair is separated in one placement, even without a prior no-triple hypothesis.

## 7. What is solved, and what remains

For Dudeney with arbitrary compact pieces and connected nonempty interiors, exactly two non-Jordan cores force a finite-order relative pair by R2. This round COMPLETELY excludes the involutory pair, by an actual connected-interior replacement that resolves BOTH-infinite attachment families. Together with D6 and prior rounds it removes many other subclasses, but it does not yet exclude finite rotations of order q>=3. In that case the crucial disjoint saturated shortcut sets of §2.2 fail as a general logical inference: a nonfree cyclic orbit can have several source and target positions available. Actual free-side attachment colors still cannot overlap, but a boundary shortcut through the larger availability domains may pass an opposite-color port in another slot. Extending the proof requires a new multi-slot separation argument that uses the forced cyclic interval matching, or a separate geometric contradiction. Merely repeating the two-slot argument with more copies is invalid.

In the all-three-wild regime, the equality of separated-pair status across the placements is now proved, and the directionally improved long-translation exclusion is unconditional in its stated motion class. Pairwise overlapping bad loci with no triple contact have exactly periodic tagged partner dynamics, but identity returns are not generally excluded. Triple bad intersections may cause branching with no uniform branch separation; their dynamics is still unresolved. We did not prove that a triple overlap must be finite or impossible, or that all overlap points lie in a finite graph.

The proof priorities for the next round are therefore (i) generalize the involutory shortcut separation to actual multi-vacancy cyclic ownership, using both Jordan residual domains wherever the exposed-tip method can be extended; and (ii) analyze identity return words and branching at triple bad loci, especially in the remaining translation difference hexagon. Neither is asserted solved here. No full dense triangle–square theorem or genuine counterexample is claimed.

## Source and dependency ledger

* [R1] [Wild-boundary ROUND-01.md, 0df4e47baa567ccbaa30d21eb673a4b9ef44b59b](https://github.com/tara-sooo/math/blob/0df4e47baa567ccbaa30d21eb673a4b9ef44b59b/research/regular-polygon-dissection-wild-boundary/ROUND-01.md), regularization, dense invariant generic set and hole exclusion.
* [R2] [Wild-boundary ROUND-02.md, 9f3f27edeb8765ec788c3fc2e4b232b32f3c6526](https://github.com/tara-sooo/math/blob/9f3f27edeb8765ec788c3fc2e4b232b32f3c6526/research/regular-polygon-dissection-wild-boundary/ROUND-02.md), §4 WILD-LOCUS, boundary-bumping and finite bad pair.
* [R3] [Wild-boundary ROUND-03.md, 4930f4eca545ecfac044546ed38f7e59182600f7](https://github.com/tara-sooo/math/blob/4930f4eca545ecfac044546ed38f7e59182600f7/research/regular-polygon-dissection-wild-boundary/ROUND-03.md), full-density classification and congruent-host regression examples.
* [R7] [Wild-boundary ROUND-07.md, 96ecb0dfcb9ec6be69c463ee3c145fb0beebbb51](https://github.com/tara-sooo/math/blob/96ecb0dfcb9ec6be69c463ee3c145fb0beebbb51/research/regular-polygon-dissection-wild-boundary/ROUND-07.md), proper nondiscrete triangle–square exclusion only.
* [R9] [Wild-boundary ROUND-09.md, aeef49275ff4846901eee1ba2d16e558520f3fa9](https://github.com/tara-sooo/math/blob/aeef49275ff4846901eee1ba2d16e558520f3fa9/research/regular-polygon-dissection-wild-boundary/ROUND-09.md), latest parallel head checked; proper square–hexagon horizontal-phase pruning. Not used in the dense proof.
* [D1] [Dense ROUND-01.md, 4e4a57c7c73bf58ec1f22f7e57e0edb5a659fb90](https://github.com/tara-sooo/math/blob/4e4a57c7c73bf58ec1f22f7e57e0edb5a659fb90/research/regular-polygon-dissection-wild-dense/ROUND-01.md), actual cyclic equations, free invariance and common interior fixed point.
* [D2] [Dense ROUND-02.md, c9383877bee6818808c2f5c2bdf9967a6163822d](https://github.com/tara-sooo/math/blob/c9383877bee6818808c2f5c2bdf9967a6163822d/research/regular-polygon-dissection-wild-dense/ROUND-02.md), §1 local-arc lemma, null overlay faces, §3 FACEWISE-RECOVERY. Used with all hypotheses.
* [D3] [Dense ROUND-03.md, 903ef5121fd4139eb580d7a162275bf2ae0381b7](https://github.com/tara-sooo/math/blob/903ef5121fd4139eb580d7a162275bf2ae0381b7/research/regular-polygon-dissection-wild-dense/ROUND-03.md), §5 exact free equality, compact totally disconnected detours, actual regular port graph, countable one-sided replacement and connectivity. No use of its global measured coupling to infer pointwise balance.
* [D4] [Dense ROUND-04.md, e2be5da15af05c4403beda1f0c59b0608f64897b](https://github.com/tara-sooo/math/blob/e2be5da15af05c4403beda1f0c59b0608f64897b/research/regular-polygon-dissection-wild-dense/ROUND-04.md), symmetric abstract obstruction and actual vacancy constraint.
* [D5] [Dense ROUND-05.md, 8358e7690be05653b52bf1ece6db5997a7c02023](https://github.com/tara-sooo/math/blob/8358e7690be05653b52bf1ece6db5997a7c02023/research/regular-polygon-dissection-wild-dense/ROUND-05.md), full tip ownership and angular methods.
* [D6] [Dense ROUND-06.md, af4ec89eb3154a551e5202f3b5c997a7eef77177](https://github.com/tara-sooo/math/blob/af4ec89eb3154a551e5202f3b5c997a7eef77177/research/regular-polygon-dissection-wild-dense/ROUND-06.md), blob 1807f32c6ce3f786486b44884f17acbfd31c57df, exact dense head. §§2–6 opposite-corner, trimmed hexagon, separated itineraries, strict prior translation threshold, compact uniform diameter gap, triangle symmetry exclusion and ONE-CROSSCUT.
* [DG] [ROUND-02-ELEMENTARY.md, f7e66a300a38ffb1a2acf980a3a45d7296ab4325](https://github.com/tara-sooo/math/blob/f7e66a300a38ffb1a2acf980a3a45d7296ab4325/research/dudeney-curved/generalization/ROUND-02-ELEMENTARY.md), §§2,3,5 two-domain/cycle, crosscut completion, elementary arc extraction and recovery. Head unchanged.
* [CORE] [ROUND-02-AUDITED-PROOF.md, 7c81e7f8259201c8be2b99eb5747b91df483d434](https://github.com/tara-sooo/math/blob/7c81e7f8259201c8be2b99eb5747b91df483d434/research/regular-polygon-dissection-core/ROUND-02-AUDITED-PROOF.md), §8 CORE-J3, head unchanged.

Proof dependencies: §§1–3 rely on D6 ONE-CROSSCUT and actual unique tip ownership, D1/D3 two-slot equations and actual graph, DG elementary Jordan tools and D2 final recovery; the new boundary-excursion shortcut and saturated-domain separation are proved directly. §§4–6 use R2's actual bad-locus inclusion, compactness and finite clopen dynamics; the difference body identity is proved directly from the truncated vertex projections. There is no appeal to a general piecewise-isometry theorem, a null-boundary assumption, a finite graph of arbitrary original seams, or a whole-plane measured cancellation. No new Lean verification, independent audit, numerical feasibility search or literature-priority claim.

Research base af4ec89eb3154a551e5202f3b5c997a7eef77177. Add only ROUND-07.md to research/regular-polygon-dissection-wild-dense; do not change parallel branches or ChatGPT-Context.
