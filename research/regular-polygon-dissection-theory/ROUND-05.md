# Round 05 — Local holonomy polygonalization and bounded endpoint-word skeletons

2026-12-12 JST. Independent paper research, same arbitrary closed Jordan-disk model as Theory R1–R4. Exact covers, disjoint ambient interiors in both placements, arbitrary individual plane isometries including reflections, possibly positive-area piece boundaries. No general finite synchronization or polygonalization assumption.

## 0. Results

The new principal result is **LHP (local-holonomy polygonalization)**: in the finite exterior-return setting, a Jordan dissection admits a polygonal replacement preserving every actual owner isometry and the physical contact graphs whenever each complementary surface either has complete exterior-record coverage or has discrete affine holonomy. More generally, finite bounded orbit intersections for its finitely many residual synchronization seeds suffice. This is a LOCAL condition; the entire actual relative motion group may be dense.

**LOW-POLY.** If every complementary surface is a disk, annulus or Möbius band, the dissection admits such a fixed-motion polygonal replacement, for ANY piece count. The original pieces themselves need not be polygonal. This follows by combining LHP with the local version of the independent classification's Theorem 2 and the fact that the remaining annular/Möbius affine holonomies are finite. In particular an actual counterexample to fixed-motion polygonalization must have a negative-Euler complementary surface with nondiscrete affine holonomy and an infinite residual seed saturation there.

**GAP:** an exact mod-two chain in the affine action graph measures the failure of complete exterior-record coverage, separately for each complement. It generalizes Theorem 2 to suitable higher-rank complements with a compatible common affine fixed point, to identity annuli with matching lifted walks, and to Möbius bands when the reduced core lift closes at the actual boundary starting point. Nonpolygonal original boundaries require a nonzero gap chain somewhere. A zero gap chain is stronger than original polygonality. Gap cycles cannot consist solely of ordinary interior points; their cycle-decomposition count is uniformly bounded by physical branch resource.

**MACRO:** for any actual Jordan dissection, the exterior endpoint graph admits a uniformly bounded skeleton of reduced owner-word chains. For distinct regular polygons and k>=2, at most 14(k-1) such chains are required. Raw word lengths are NOT thereby bounded. In the complete-record-coverage case the skeleton encodes the original polygons, not merely a necessary exterior pattern. For fixed chain words the physical feasibility problem is finite real algebraic, with a uniformly bounded number of continuous geometric parameters. The actual exterior interval length alphabet also gives a finite alphabet of maximal carrier lengths, and a uniform bound on how many records can be collinear in a single carrier.

**Applications.**
- (3,9): the entire four-piece residual is already covered by independent Theorem 2. At most 20 macro-word chains (18 in the split-tip types of Theory R4), and at most five possible maximal carrier lengths. Four-piece Jordan existence is equivalent to four-piece polygonal existence for this pair; indeed any actual four-piece Jordan solution is itself polygonal.
- (4,8), connected W=2 residual: at most 21 macro-word chains and five possible maximal carrier lengths; original polygonality from Theorem 2. This statement does not cover the other octagon W regimes.
- (6,8): using independent Theorem 1, plus new elementary cross-endpoint length arguments, close all remaining no-cross W=4,6 profiles and the entire W=6, one four-flat tip-free complement profile, including crosses. W=0,2 were closed by the pinned bounds and independent proof. All surviving profiles have only nonnegative-Euler complements. Thus four-piece Jordan existence is equivalent to four-piece polygonal existence, preserving actual motions when converting a witness. Three crossed inventory classes remain; the pair is NOT completely excluded.

C12 is unchanged: eleven non-Dudeney four-piece candidates remain. No new unrestricted minimum or numerical lower bound is proved here. These results establish an all-k fixed-motion polygonalization theorem in a substantial topology class and a finite combinatorial reduction with unbounded word variables, not a completed finite decision algorithm for all four-piece candidates.

Paper proofs relative to the pinned finite exterior interface; no Lean run, independent referee audit or claim of literature priority.

## 1. Fixed inputs and notation

- [Independent four-piece classification, PROOF.md](https://github.com/tara-sooo/math/blob/dd41af06f2272c5a594d47b7d56f4ff2092e84be/research/regular-polygon-four-piece-classification/PROOF.md), blob 144ec1f0f543d4ab7405c570b653b85304e31779. Theorem 1 (joint transport of the long hexagon arc), Theorem 2 (original polygonality via free reduction and a unique affine fixed point), read in full. Its actual conclusions are used, not a purported complete classification.
- [Theory R1–R4](https://github.com/tara-sooo/math/tree/7c98e144a843d9eccc3dbd31ac65919fdf4adb1d/research/regular-polygon-dissection-theory). R4 blob 7f5476a336e1d81351d8cd420c193b3df814373e; R1 0a009124a338fd5713dfaeb65f543f3b8befc6ab; R2 7dbb9ba026aa6f8541039bec8b32b44e246d373b; R3 f603f2b2d59b5495463007218baa54bbaddc7a52. REL, CF, LSD, AHR, exact (3,9) orders and physical resources, PD10.
- [Bounds R1–R9](https://github.com/tara-sooo/math/tree/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds). In particular B1 §§1.1–1.4 (blob 85bd240ee4f5c56719d464688692c0a9168596c6), B7 §§1,3,8, B9 §§3,7,12 (blob 19b6ece6036eee42c310271e043b4d0d9eba17cb); B8 §7 for the connected octagon W=2 residual. Use these paper results selectively, without a comprehensive audit.
- [Curved/polygonal equivalence](https://github.com/tara-sooo/math/tree/ef369e075b06c29bd6dd6d85f8bf5deb18d1d974/research/curved-polygonal-dissection-equivalence). [Finite synchronization theorem B](https://github.com/tara-sooo/math/blob/ef369e075b06c29bd6dd6d85f8bf5deb18d1d974/research/curved-polygonal-dissection-equivalence/FINITE-SYNCHRONIZATION-AND-TWO-PIECES.md), blob 59ec1ad5136bcc08f596040688187aa6e1fd7817, §§2–4,6; [fixed-motion counterexample](https://github.com/tara-sooo/math/blob/ef369e075b06c29bd6dd6d85f8bf5deb18d1d974/research/curved-polygonal-dissection-equivalence/FIXED-MOTION-COUNTEREXAMPLE.md), blob 218a1425c329d73a1a396ca38a1918c36d364d3c.

The source files were retrieved at the stated immutable pins. The theory branch head before the round was exactly 7c98e144a843d9eccc3dbd31ac65919fdf4adb1d. Context and all other math branches are read-only.

The two polygon parents are S,T. There are k>=2 owners and actual isometries f_i:S-frame -> T-frame. The owner graph Gamma has two vertices S,T and k directed edges from S to T, labeled f_i. Reverse edges evaluate to f_i^(-1). The owner-cylinder surface X maps continuously to Gamma by collapsing each physical level graph and cap to its vertex and using the height coordinate on every owner cylinder. Denote this map q. The determinant character of the evaluated isometries equals the orientation character of X (Theory R1). N is the finite exterior neighborhood obtained using middle subintervals of the paired actual exterior returns; P denotes a connected complementary surface. All P have nonempty boundary, and each boundary circuit contains a refined exterior vertex (B1).

For each actual paired exterior return, record every intrinsic owner interval traversed, counting the itinerary only once (not again in reverse). Let n_b be the number of congruence steps of band b, ell_b its positive interval length, and

    Q_rec = sum_b n_b

the total record count. The closed record intervals are genuine straight segments with pairwise disjoint relative interiors on each intrinsic owner circle. Their endpoints cannot lie in the relative interior of another recorded interval on the same circle. This follows from the uniqueness of regular point paths and the argument of independent Theorem 2. In particular Q_rec is finite for each actual dissection; no uniform upper bound is assumed.

At each physical placement, merge equal actual endpoint positions of these records to form vertices of a finite graph D. For each distinct intrinsic recorded endpoint on an owner circle, take one vertical edge between its two physical positions. Multiple incidences at the same intrinsic endpoint of the same owner give ONE D edge. Thus D is the physical endpoint graph of Theorem 2. Its natural map to Gamma is an immersion: different edge germs at a D vertex cannot use the same owner label, by injectivity of an individual owner isometry and the unique intrinsic point at that physical site.

The boundary walk of each P gives a closed walk in D, using the actual regular band's endpoint trace and collapsing exterior gaps to their actual vertices. Each D edge belongs to one P (the vertical point is outside all middle strips), and its total use by those walks is exactly the number of adjacent record intervals on that intrinsic endpoint, 1 or 2. This includes repeated endpoints, through states, and the possibility of a complement with several boundary circuits.

Use R_tot=4(k-1) for the combined physical resource of the two placements. Each level has resource 2(k-1). Let M=m+n+W be the total number of refined exterior vertices for regular parents, or the analogous total for general polygons. Let I be the number of actual strictly internal multi-sites over both placements (not the sum of their degree resources). These are all finite by B1.

## 2. GAP: local exterior-record coverage

### 2.1 The affine action graph and gap chain

Define a covering graph A of Gamma. Its vertices are the two tagged copies of the plane, and for each x at level S its i-edge joins x to f_i(x) at level T. Take this as a combinatorial graph, with discrete vertices for the covering-space topology, not as a graph topologized by Euclidean accumulation of point coordinates. Each connected component is countable and the projection to Gamma is a covering. D embeds in A, since its edges have precisely these endpoints and owner labels. It is not asserted that the other edges of A are legal owner transitions; A is only a bookkeeping device for evaluated words.

For a complement P define

    omega(P) = sum_(boundary circuits B of P) [D-walk of B]
                  in C_1(A; F_2).

Here the bracket means the mod-two edge-incidence chain, forgetting orientation. This is a cycle, and its support is exactly the D edges in P used ONCE rather than twice. Since A is a graph, its cycle class in H_1(A;F_2) vanishes iff this chain is zero. The same holds in D. Thus no cancellation in the abstract Gamma is sufficient by itself: one needs cancellation of the actual point-labeled lifts.

**Local coverage lemma.** omega(P)=0 iff no intrinsic open unrecorded gap is adjacent to a recorded endpoint in P. If omega(P)=0, in fact the whole of P is filled by the exterior-record collars and the endpoint graph (plus the exterior gap collars); no unrecorded owner material occurs in P. The original dissection is completely covered by the exterior records if omega(P)=0 for every P.

Proof of the local-to-global step. Let K_P be the finite union, in P, of the closed portions of the regular return-band rectangles between each chosen middle strip and its two actual endpoint walks, together with their endpoint vertical edges and the corresponding cap-gap collars. Include only the portions belonging to P. This is nonempty because every P boundary contains a cap gap. At the interior of an endpoint vertical edge, usage two gives a collar rectangle on each side of that edge in the intrinsic owner cylinder. At a physical vertex reached by a record endpoint, one adjacent recorded ray forces its neighboring owner's endpoint occurrence, since the regular open interval along that ray shares that physical seam and is matched to the neighbor. If that occurrence has usage two, its other ray is recorded as well. Iterate around the finite cyclic physical star, or along the chain of real sectors at an exterior site. This covers the entire star, including the exterior sector when present. The argument uses topological local links from B1, not tangents of unrecorded arcs.

All occurrences at a reached physical site belong to the same P when reached through these collars: they meet at the very same vertex of X, outside the middle strips. Therefore zero gap chain implies K_P is relatively open in P at all such vertices and endpoint edges; the remaining points are interior collar points or lie on the actual boundary of P, where the required relative neighborhoods are already present. K_P is also closed, a finite union of closed rectangles/collars/edges, so connectedness gives K_P=P. In particular any point outside the union of the closed intrinsic records would yield an uncovered vertical edge/point in its complement and is impossible there. Conversely a singly used edge has an adjacent nonempty unrecorded open interval on its intrinsic circle (there are finitely many closed records). This proves the lemma.

In the zero-gap case P is a thickening of its D endpoint subgraph; one may collapse the record-end rectangles along their interval coordinate to the endpoint edges and the corresponding level/cap-gap collars to their physical endpoint sites. The collapse is compatible with the regular-band gluing. Thus D in this P is a spine up to the inessential cap collars. No spine assertion is made for a complement with residual unrecorded material.

Consequences:
- Nonpolygonality of an original piece implies omega(P)!=0 for some P.
- The converse is NOT asserted: a gap might itself be straight, or polygonal but unrecorded.
- Zero omega for all complements implies original polygonality, without a replacement operation or a null-boundary-area assumption.

### 2.2 Free reduction, higher-rank complements, and common fixed points

The cancellation of adjacent inverse letters of a boundary word in Gamma is cancellation of the very same physical edge in D, by immersion. This includes cyclic free reduction after choosing a starting point. It leaves omega unchanged. Consequently every disk complement has zero gap chain, and any boundary circuit whose word is freely trivial contributes zero separately.

For an annulus the two cyclically reduced boundary words agree after a cyclic shift and, if necessary, reversal. If the common reduced word is empty both contributions vanish. If its actual affine evaluation is a nonidentity rotation, the two starting physical positions are both fixed by this same isometry, hence coincide. Path lifting in A gives identical walks; their mod-two sum vanishes. This is independent Theorem 2, now localized to that P even if other complements have gaps. If the affine evaluation is identity but the two actual reduced lifts agree as edge chains mod two (in particular if their aligned starting positions coincide), the same conclusion follows. Identity evaluation ALONE does not establish it.

Here is the higher-rank extension. Choose a basepoint of P mapping to one of the vertices of Gamma, with paths sigma_j in P to the starting points of all its boundary circuits. Let

    H_P = evaluation(q_*(pi_1(P))) <= E(2)

in the corresponding base frame. Suppose H_P fixes a point z of that plane. The map q|P lifts to the component of A based at the tagged point z, by the ordinary covering-space lifting criterion, because all its loop words fix z. For a boundary circuit j, the starting point of this lift is z_j=eval(sigma_j)(z) (the projected path is used in the evaluation). Its boundary holonomy fixes z_j.

If the reduced boundary word is nonempty and its affine evaluation has a unique fixed point, this z_j equals the actual physical starting position of the D walk. More generally one may require that equality explicitly for boundary words without a unique fixed point. Freely trivial boundary words need no such requirement: their physical and lifted edge chains are both zero mod two, regardless of starts.

Under these hypotheses the actual mod-two sum of boundary chains is the image of the boundary of the mod-two fundamental class of P under the lifted map. It is zero in H_1(A;F_2), hence zero as an edge chain. This proves original record coverage in P. In particular it applies to negative-Euler complements whose actual affine holonomy has a common fixed point and whose boundary words are all either freely trivial or evaluated as nonidentity rotations. It also allows identity boundary words with a compatible specified lift. No orientability assumption is needed for mod-two homology. Merely having all boundary rotations nonidentity, but with unrelated centers, is NOT the common-fixed-point hypothesis.

### 2.3 Möbius bands

The core of a Möbius complement is orientation reversing in X, and hence its actual affine evaluation h is orientation reversing. The boundary word is the square of the core up to conjugacy and inversion. The actual boundary walk fixes its physical start. Thus h^2 has a fixed point, so it is the identity: the square of a plane reversing isometry is a translation. Therefore h is a genuine reflection, not a glide reflection.

For a freely trivial core word the boundary contributes zero. Otherwise reduce the core cyclically, and align the boundary to the square of that reduced word (all basing changes conjugate the affine evaluation consistently). If the actual starting point is on the fixed line of h, the first traversal of the core is already closed in A, so the second traversal is the identical walk. Its mod-two chain vanishes. Thus this on-axis condition suffices for original record coverage in a Möbius complement.

Without it the two core traversals need not coincide; the boundary can have a nonzero gap chain even though h^2=identity. Section 4 gives an actual convex-parent example, not just an abstract word countermodel.

### 2.4 Uniform gap-cycle budget

The support of omega(P) has even degree at every vertex. At an ordinary interior physical endpoint the D degree is two: the other owner of a recorded ray has the matching endpoint, and a record cannot contain that point in its open interior in only one of the two owners. If both edges have odd usage, continuing through this vertex follows the SAME side of the actual regular return band. An exterior vertex which is not a true multi-site has two adjacent exterior records on its sole owner, hence no odd edge.

Every simple cycle in the odd-edge graph must meet a true physical multi-site. Otherwise, through ordinary interior vertices it would follow one actual finite regular-band endpoint path forever in a cycle. Such a path cannot repeat an odd D edge: odd usage means that edge is incident to only one recorded interval and its one endpoint incidence, and the regular itinerary cannot repeat the same interval occurrence. It also cannot terminate at an exterior non-multi-site with odd usage. This is a contradiction.

Decompose the finite even-degree odd-edge graph into edge-disjoint simple cycles. Each cycle consumes at least two D edge incidences at true multi-sites. At an interior physical multi-site of degree d>=3 there are at most d<=3(d-2) D incidences. At a true exterior root with inward valence r>=1 the real-owner count is r+1<=2r. Summing over both placements, the total at all true multi-sites is at most 3 R_tot. Therefore the number of cycles in any such edge-disjoint decomposition is at most

    floor(3 R_tot / 2) = 6(k-1).                    (GAP-BUDGET)

This is a bound on the count in a cycle decomposition, NOT on raw cycle lengths or on the cycle-space rank if cycles have multiple intersections. It identifies a bounded number of nonlinear gap ports in the physical sense even when their transported endpoint paths are long.

## 3. LHP: local finite synchronization, and LOW-POLY

### 3.1 Finite residual saturation through complementary holonomy

Use the finite straight skeleton F on the intrinsic owner circles from the equivalence branch's finite-synchronization theorem B. It consists of ALL maximal straight carriers having lengths of carriers containing original marked occurrences in either placement. The marks are all original multi-sites and parent vertices on each incident real owner. F is a finite closed union and is invariant under ordinary local real-owner matches. It includes every closed exterior-return record by the B1 finite-return construction. The seed set M_bad consists of original marked occurrences outside F, and its saturation under actual contacts outside F is the residual saturation R_bad of theorem B. Both owner tags and placements are retained in the following argument. No contacts through the interior of a piece are used.

If omega(P)=0, P contains no such residual point by §2.1. Otherwise each outside-F transition path stays in a single P. In fact its congruence steps run on vertical owner fibers outside all recorded strips, and its contact steps identify actual physical level points. Even at a marked multi-site the path remains in the same complement, because no outside-F point is a point of a middle strip or its boundary. Hence the whole actual contact path projects by q to a path in Gamma lying over P.

Cut each owner cylinder at the finitely many chosen middle strips as in B1. Within P, its residual rectangles (or retained whole cylinders) give finitely many horizontal interval/circle slots at the two placement levels. Every outside-F point on a tagged owner at a level belongs to one of these slots, and can be joined within that slot to a chosen reference point. Such a horizontal path maps constantly to the level vertex of Gamma. It is not asserted that traversing the horizontal path is itself a legal point transport; it is only a homotopy/basing path.

Fix a seed x in P, take its physical point as basepoint for q, and let H_P be the affine image of the based pi_1(P) at this frame. Fix a path sigma from the seed site to the chosen reference point of a particular slot at the other or same level. If an actual legal residual path tau transports x to a physical point y in that slot, concatenate tau with the horizontal path from y to the reference point. Comparison with sigma gives a loop based at x in P. Its image in Gamma evaluates to an element h of H_P, and the horizontal path has constant image. Thus

    y = eval(q(sigma)) h(x)                        (LOCAL-ORBIT)

with the composition convention from source to destination. In particular the possible y in this slot belong to an affine image of a single H_P orbit. There are finitely many slots, and all positions y lie in a compact parent. Different placements or choices of basepoint conjugate H_P by a fixed isometry. The criterion below is invariant under that change.

**LHP theorem.** If for every P with omega(P)!=0 each of its finitely many original residual seeds has an H_P orbit meeting every compact set in finitely many points, R_bad is finite. It suffices in particular that each such H_P is a discrete subgroup of E(2).

Proof. Use LOCAL-ORBIT for every seed and slot. Each possible physical coordinate in a slot determines at most one intrinsic point on that tagged owner. A discrete subgroup of E(2) has finite intersection with each compact subset of E(2): otherwise two distinct elements of a convergent subsequence have quotient arbitrarily close to identity. For a fixed x the set of isometries sending x into a specified compact set is compact, because the orthogonal matrix lies in compact O(2) and the translation is the bounded closed quantity y-Ax. Thus a discrete subgroup's bounded point orbits are finite. This includes finite groups, trivial holonomies, and discrete crystallographic groups. The finite sum over slots and seeds proves finite residual saturation. By the pinned equivalence theorem B, the same actual f_i give a polygonal Jordan partition, retaining the original physical contact graphs up to finite subdivision and fixing exterior ownership intervals and original junctions. All hypotheses of that theorem are met: finite physical topology, finite selected straight skeleton, and finite residual saturation. No synchronization of all straight internal subdivisions is necessary.

This is strictly more local than requiring the whole relative motion group to be discrete. In particular the proof works even when global translations are dense. The action graph A was used to compare actual words, not to assert that every point of an unrestricted group orbit is an allowed residual transition.

A quantitative version for a fixed witness: let s_P be the number of bad seeds in P (count both placement occurrences if needed), h_P=|H_P| when finite, and u_P the number of horizontal slots there. The number of reached tagged states is at most sum s_P h_P u_P over finite-holonomy bad complements, with zero contribution from zero-gap complements. Across all P the slot count is at most 2(Q_rec+k): removing r>0 disjoint middle strips from an owner circle leaves r residual arcs, and an owner with no strip retains its circle. The number of original marked owner occurrences is at most m+n+3 R_tot (each split tip is counted as a multi-site, each unsplit tip once). This bounds finite-holonomy synchronization in terms of Q_rec, but is not yet uniform in k alone.

### 3.2 All nonnegative-Euler complements

**LOW-POLY theorem.** In the arbitrary-Jordan finite exterior-return model, if every complement has chi>=0, there is a polygonal Jordan replacement with the same piece count, actual individual isometries, and physical contact topology up to finite subdivision.

Proof. Each compact connected surface with nonempty boundary and chi>=0 is a disk, annulus, or Möbius band.
- Disk: zero gap by free reduction (also H_P trivial).
- Annulus: its core is orientation preserving; a boundary word is conjugate to the core or its inverse, and fixes an actual point by the endpoint equations. Its affine image is identity or a nonidentity rotation. In the latter case §2.2 gives omega(P)=0, even for an irrational rotation and even in the presence of other bad complements. In the former case H_P is trivial, so LHP applies even if omega(P)!=0.
- Möbius band: §2.3 shows H_P is generated by a genuine reflection, so finite of order at most two. LHP applies with or without the on-axis original-polygonality condition.
This exhausts every complement and proves the result.

The result includes any number of these complements, disconnected N, invisible owner angles, and arbitrary reflections. It does not require a bound on their total Betti number. It also extends to mixtures with higher-rank complements satisfying the local GAP or LHP criteria.

**Necessary condition for a fixed-motion counterexample.** Failure of fixed-motion polygonalization implies the presence of a negative-Euler complement P with omega(P)!=0, nondiscrete H_P, and at least one residual synchronization seed there whose actual allowed contact saturation is infinite. Indeed if all actual residual seed saturations were finite, theorem B would apply; if all such P were low-topology or discrete, the preceding proof would make them finite. The stronger claim that every nondiscrete H_P forces an infinite legal saturation is false as an inference and is NOT used.

In particular the irrational rotating central-disk example of the equivalence branch must contain such a negative-Euler complement. This follows from the already-proved impossibility of *any* polygonal replacement with its fixed list of motions. We do not need to infer the complement's full topology from a picture of that example.

## 4. Negative controls: why the three notions of polygonality differ

Take both parents [-1,1]^2. Let a simple curved seam be the graph y=(1-x^2)/4, -1<=x<=1, joining the two side midpoints. The closed upper and lower parts are Jordan disks, cover the square, and have disjoint interiors.

First take f_1=f_2=identity. Every exterior return is direct. The four pairs of corresponding unsplit corners give disk complements by B1's local ledger (no branch resource, two vertices). The remaining complement is connected: the single shared seam joins its two root sites at each level, with the residual owner cylinders joining the levels. It has two boundary circuits, one at each root, and chi=0 by the ledger (four flats, two simple root units at each level). Thus it is an annulus. Both core boundary words use the two owner labels, one forward and one reverse; this is nontrivial in the rank-one free owner graph but evaluates to identity. The actual root positions are distinct, so the two boundary lifts are distinct. Neither original piece is polygonal, even though the complement is low-topology and fixed-motion polygonalization is possible.

Now take f_1 to be the reflection (x,y)->(-x,y) on the upper owner, f_2=identity on the lower. Both pieces are invariant under that reflection individually; the second placement is unchanged. Again every exterior return is direct and the four corner-pair complements are disks. The remaining connected chi-zero complement has ONE boundary circuit: follow the upper owner edge from the left root to the right root at the other level, then the lower inverse to the right root at the original level, then the upper edge to the left at the other level and the lower inverse back. Thus it is a Möbius band. Its reduced core evaluates to the reflection, with the boundary start off its fixed axis. The gap chain is nonzero, and the actual seam is curved. Replacing it by the horizontal segment y=0 preserves both motions, root sites and contact graph.

For either motion list, instead use a symmetric piecewise-linear graph joining the same endpoints, with arbitrarily many alternating bends of heights between 0 and 1/4. This gives original polygonal dissections of the SAME parents, with the SAME k=2, exterior data and low complement topology, with unbounded original boundary segment counts. The exterior-record count stays fixed here; the extra material is unrecorded. Therefore LOW-POLY alone cannot bound the complexity of the original polygons. This example does NOT refute a uniform bound on a smallest polygonal replacement, on raw exterior word lengths, or on original polygonal complexity under the stronger zero-gap hypothesis.

This also explains why the fixed-motion counterexample at k=3 from the equivalence branch is not contradicted: it has a different residual topology/holonomy. Unrestricted equality of minima with freedom to change motions remains open in general.

## 5. MACRO: uniform finite word skeletons

### 5.1 Endpoint-chain count

In D call a vertex special if it is a refined exterior vertex or a strictly internal true multi-site. Every other vertex has degree exactly two. Indeed a record endpoint at an ordinary interior seam forces the corresponding endpoint of the unique other owner, as in §2.4. All D vertices are actual physical endpoint locations. Every connected component of D contains some refined exterior vertex: every D edge is used by an actual band-side path from one exterior vertex to another, so belongs to the same graph component as its ends.

Suppress all nonspecial degree-two vertices. This gives a finite multigraph D_bar, allowing loops and multiple edges, with every edge corresponding to a nonempty chain of actual D edges. Each chain is assigned its reduced owner word in Gamma, or the inverse for traversal in the opposite direction. Local injectivity makes this word reduced; there is no adjacent immediate inverse in the interior of a chain. In general its length is not uniformly bounded.

If E_bar is the number of these chains, the sum of special degrees bounds it:

    2 E_bar <= M + R_tot + 2 I.                    (MACRO-COUNT)

Proof. At a refined exterior vertex with inward root valence r (r=0 if no true root), at most r+1 real owner occurrences can be D edges. An interior true multi-site of degree d contributes at most d=(d-2)+2. Summing gives M plus the combined branch resource plus twice the number of interior multi-sites. Suppressing degree-two vertices preserves special degrees. There is no component consisting solely of ordinary cycles. In the full-record-coverage case all these incidences are present, so equality holds.

Since every exterior-return side path is reduced and begins and ends at special vertices, it traverses an entire chain whenever it enters its nonspecial interior. Each D edge has use count at most two, hence the sum of all macro-chain traversals of ALL band-side paths is at most 2 E_bar (equality in the full-coverage case). This bound is independent of raw return word lengths. Each paired band's two side paths, when both are directed along the same actual return, must have the SAME concatenated signed owner-letter sequence; this is an exact word equation, not just equality of their affine evaluations.

For regular polygons with m<n, inherited GEN gives m+n<=R_tot+2G, G=max(gcd(m,n),gcd(m,2)+gcd(n,2)). If G<=4 then m+n<=R_tot+8<=3 R_tot for k>=2. If G=gcd(m,n)>4, write m=ga,n=gb, a+b>=3; m+n-2g>= (m+n)/3, so again m+n<=3 R_tot. B1 also gives W<=R_tot because the true open roots consume boundary resources and every added cut consumes an internal resource. Therefore M<=4 R_tot and I<=R_tot. MACRO-COUNT yields

    E_bar <= (4 R_tot+R_tot+2R_tot)/2
          = 14(k-1).                               (UNIFORM-MACRO)

The constant could be reduced using the lower bound of two true roots per placement, but this simple bound is enough. Thus for a fixed k there are finitely many distinct regular parent pairs, refined exterior incidence patterns and macro-skeletons with side paths; only a bounded number of word variables is needed. This is a finite collection of word-constrained problems, NOT a finite enumeration of all return words. In particular it is not a claim of decidability of the unrestricted Jordan problem or of a uniform upper bound on Q_rec.

### 5.2 Uniform length-color and angle alphabets on chains

At an ordinary interior endpoint, if its two incident records are both present, they are shared with the corresponding other-owner records. Along a vertical D edge the two adjacent intrinsic intervals are transported by the same actual isometry. Hence throughout a double-used chain the two band-side labels are transported, possibly exchanged, but the unordered pair of their lengths remains constant. In full coverage every chain is double-used. The unsigned bend magnitude |pi-theta| of its owner sector is constant along the chain as well: congruence preserves the angle and an ordinary seam switch replaces theta by 2pi-theta. Actual sector angles in the full-coverage case exist because the boundaries are polygonal; no angle of an arbitrary unrecorded curve is invoked.

Consequently there are at most E_bar distinct unsigned bend magnitudes and at most E_bar chain length-color pairs. Unknown angle values can be placed at the special sites alone. A true exterior root of inward valence r has r+1 real sectors with fixed total parent angle, giving at most r free sector angles. An interior degree-d branch has d sectors with sum 2pi, giving at most d-1=(d-2)+1 free angles. Unsplit tips and added flats have prescribed angles. Summation gives at most R_tot+I branch-sector angle parameters, determining all ordinary recorded turn magnitudes through the chains. This is a finite parameter count, not a lower bound away from zero for the angles or a bound on how often a given turn occurs.

### 5.3 Carrier alphabet and conditional word-length bounds

Assume full record coverage. Put delta=min_b ell_b>0 and let U be any common upper bound on the diameter of an owner, e.g. min(diam S,diam T). A maximal straight carrier on an intrinsic circle is a union of consecutive collinear record intervals (it cannot end inside a record interval). Its length is a sum of the corresponding positive ell_b, and at most U. Therefore

    number of records in a single maximal carrier <= floor(U/delta);
    carrier lengths in {sum_j c_j ell_j : c_j nonnegative integers,
                         1<=sum c_j<=floor(U/delta)}. (CARRIER)

Here ell_j ranges over the distinct exterior length values. This is a uniform finite alphabet for each fixed length vector. It does NOT bound the number of different carriers of one length. In particular if ell_max+delta>U, a carrier containing a longest record consists solely of that record. No endpoint of such a record can be an ordinary collinear subdivision vertex or a through-sector between two recorded intervals.

Also the exact perimeter identity holds:

    sum_i perimeter(P_i) = sum_b ell_b n_b
                           >= delta Q_rec.         (PER-REC)

Thus a uniform perimeter bound gives a uniform bound on raw return word lengths. For example if all actual polygons are convex, monotonicity of convex perimeter under inclusion gives

    Q_rec <= k min(perim S,perim T)/delta.

More generally if their total number of reflex corners is bounded by r, split each polygon into at most one plus its reflex count convex polygons. One elementary proof is to cut from a reflex vertex along a ray strictly splitting its angle into two angles less than pi, choosing the direction to hit an open edge first rather than a vertex; this reduces total reflex count by one and creates no new reflex vertex. Iterate. The sum of perimeters of the resulting convex subpieces dominates that of the original owners, and each subpiece fits both parents. Thus

    Q_rec <= (k+r) min(perim S,perim T)/delta.        (REFLEX-BOUND)

The convex perimeter monotonicity follows, for example, by the Cauchy projection-width formula, or its elementary polygonal proof. This supplies a finite decision bound for such subclasses of the original rigidity setting. We have not bounded r for the actual general residuals; arbitrary ordinary bends are not physical multi-sites.

### 5.4 Exact word-to-geometry reduction; connection to LSD and AHR

For a fixed exterior interval order/pairing and macro-skeleton, use one reduced nonempty signed owner word per oriented chain (inverse on reversal). The two side paths of each band impose their literal sequence equality when directed together, and the special vertex level labels impose word parity. All actual dissection words satisfy these finite word constraints. For a FIXED word tuple, the following is a finite real-algebraic feasibility problem.

Choose unknown actual owner matrices A_i in O(2) and translations t_i, and physical coordinates of the special interior vertices. External refined positions come from the fixed parent shapes and lengths. For regular parents these are algebraic reference vectors times scalar lengths and their partial sums. LSD supplies an affine length space of dimension at most W-C before imposing all the same-cap matches; it is over the field generated by the two actual scales. For any chosen words, evaluate prefixes on the special vertex positions to get the intermediate endpoint coordinates. Composition and inversion of orthogonal affine matrices are polynomial in their matrix entries, translations and coordinates. This uses no actual finite-linear-group assumption.

In the full-record-coverage case each congruence step of each band determines one actual segment on its owner from its two endpoint traces. The endpoint identifications give the adjacency of these segment occurrences on the intrinsic owner circles. Require that each owner have one simple closed polygonal boundary with nonempty interior, and that the two placements exactly cover their respective parents with disjoint interiors. These are finite semialgebraic conditions: segment incidence/intersection and order can be tested exactly; alternatively enumerate a triangulation of each finite simple polygon and express exact cover and disjoint interiors by first-order real formulas for membership in the closed triangles. Collinear record subdivisions can be retained as marks or suppressed for the triangulations. One can additionally check the prescribed exterior ownership and ordinary switches on the open intervals, if the exact profile rather than just existence of a valid polygon dissection is wanted.

All actual zero-gap solutions are represented by this reduction. Conversely a tuple passing the polygon simplicity and two exact cover tests is an actual solution, irrespective of whether one wishes to certify the profile labels further. A false solution of exterior endpoint equations alone is not accepted. For algebraic parent data, real quantifier elimination decides each FIXED word tuple. A priori complexity may be large; no such exhaustive computation is claimed here.

The number of continuous variables, as a parameter-dimension bound for each word tuple, is at most

    3k + (W-C) + 2I

after fixing parent frames (each Euclidean owner has three continuous parameters, determinant is discrete). One may use additional finite angle variables from §5.2, constrained by the actual matrices and sector equations, but need not introduce one variable for every ordinary bend. In particular the dimension bound is independent of the raw word lengths. On the connected exterior frames, AHR gives its signed integer angular equations from these actual concatenated chain words. If their angular matrix has full rank, the previous negative-conjugate DFA exclusion applies under the stated topology hypotheses. If raw word lengths are bounded by B, there are finitely many word tuples, and each full-rank angular determinant is bounded by k^(k/2) B^k via Hadamard (entries are signed occurrence counts). This yields a finite rational-angle denominator bound after including the rational cap direction denominators. With rank deficiency the remaining continuous angle dimension is at most k-rank as in AHR. No bound on the integer entries is obtained from MACRO-COUNT alone.

Thus this is a genuine finite skeleton with a bounded number of noncommutative word variables and continuous geometric variables. The missing step for a terminating nonexistence decision is a uniform bound on the relevant word lengths (or another theorem resolving the word-constrained geometric problem directly). A minimal solution of the abstract word equations need not preserve the actual affine geometry, so one cannot silently shorten all words to a minimal combinatorial solution. Enumerating word lengths or polygon vertex counts in increasing order is only a semidecision of existence for the profiles known polygonalizable; it is not a terminating test of nonexistence.

## 6. Exact applications of the rigidity and skeleton bounds

### 6.1 Triangle/nonagon

The entire residual at k=4 is that of Theory R2–R4: W=4, three cross pairs, two disks and an annulus whose pure two-tip nonagon circuit has rotation of order9. Independent Theorem 2 therefore gives complete record coverage of the original pieces. All record lengths are

    1, s=(L-1)/2, l=L-1,  L^2=9 cot(pi/9)/sqrt(3).

There are M=16 refined vertices in the two placements. Theory R4 forces four true triangle roots in either split or nonsplit case; the nonagon has at least two true roots. Thus I<=12-6=6, and MACRO-COUNT gives E_bar<=20. In the split-tip types A and B1 the nonagon has all four boundary owners and hence at least four true roots, so I<=4 and E_bar<=18. The raw return words can be long, but the word-variable counts are uniform, and the scalar length dimension after same-cap matching is zero. The continuous parameter-dimension bounds in §5.4 are respectively 24 and 20 (k=4, fixed length vector).

Let U=1/sin(pi/9), the nonagon circumdiameter, an upper bound for every owner diameter. The exact inequalities of §8 give 2.92380<U<2.92382 and 3.7784<L<3.77841. In particular delta=1 and U<3. By CARRIER the only possible maximal carrier lengths are

    1, s, 2, 1+s, l=2s.                             (N9-ALPHABET)

No three record intervals can be collinear in one carrier; no longest record of length l can share its carrier with another record. The convex-owner subclass has Q_rec<=36 by PER-REC, or <=9(4+r) if a total reflex bound r is established. No such convexity/reflex assumption is made for the actual residual.

Hence all possible four-piece Jordan solutions are polygonal, with a uniform finite macro-skeleton and exact finite length alphabet. Conversely polygonal solutions are Jordan solutions by definition. Since CLASS3 excludes <=3, the threshold statement is

    d_Jordan(3,9)<=4 iff d_poly(3,9)<=4.

This does not establish that either side holds, or equality of the actual minima if both exceed 4. The prescribed word tuple and its finite algebraic system still have to be ruled out in all cases. Theory R4's actual owner-anchor, branch and angle restrictions remain applicable.

### 6.2 Square/octagon, connected W=2

Use B8 §7 and B9 §3: the surviving connected W=2 profile has one disk, one annulus with nonidentity boundary rotation, reflecting exterior returns, and infinite actual relative linear group. Independent Theorem 2 applies to the original pieces. The record lengths are

    1, r=a-1, a=sqrt(2(1+sqrt(2))).

Here M=14, at least two true roots in each placement, I<=8, and E_bar<=21. The scalar lengths are fixed; the parameter-dimension bound is 28. With U=1/sin(pi/8)=sqrt(4+2sqrt(2)), we have 2.61312<U<2.61313, 2.19736<a<2.19737. Therefore the carrier alphabet is

    1, r, 2, a=1+r, 2r.                            (O8-ALPHABET)

Again at most two records per maximal carrier, and any a-record is an entire maximal carrier. The convex-owner subclass has Q_rec<=32, since the short parent perimeter is 8 and the square perimeter is 4a>8. AHR still forces the actual signed angular matrix to be rank deficient. No consequence of the already-split full exterior Witt form is used.

The result is only for connected W=2. The other octagon regimes have not all been proved low-topology or polygonal here; no global four-piece threshold equivalence for (4,8), and no d(4,8)=5 theorem, is announced.

## 7. Hexagon/octagon: further complete profile exclusions

We now use independent Theorem 1 on the exact B7 §8 residuals and prove an additional crossed-case exclusion. The argument works with the actual exterior pairings and not a search over owner motions or matching permutations.

Use H for the long hexagon, O for the short octagon. Normalize O side to 1, H side L in (1,2); L^2=4(1+sqrt(2))/(3sqrt(3)). Equivalently, in unit-H-side normalization the O circumradius satisfies R_O^2=3sqrt(6)/8<1. These comparisons are exact (§8). Let h denote the number of tip-free complements. Tip units are t=3i,v=4j, totals i=j=2, delta=i-j, and the parity of a tip group's flat count w is j mod2 (B7 §8). The combined ledger at k=4 gives sum chi=1+W/2 and W in {0,2,4,6}.

Independent Theorem 1 excludes the entire B7 §8.2 W=2 residual and B7 §8.3's W=4 pure H3,H3,O8 disk partition with one four-flat mixed annulus. Its joint transport argument uses two half-H disks with w=0, exactly two opposite H roots in one other boundary circuit, and no cross on H. We use this precise condition below. W=0 was already closed in B7.

### 7.1 All no-cross W=4 and W=6 residuals are impossible

In no-cross the exterior neighborhood has one component for each cap. Every disk complement is pure in CAP (not just pure in tips). Connectivity of X requires at least one complementary component meeting both caps. If it is the unique chi-zero mixed component, it must be an annulus with one boundary circuit on each cap (a Möbius band has only one circuit). Whole/refined interval parity requires W_H even because the hexagon has six sides.

For W=4, the remaining g0=3,h=1 partition involving a mixed-tip disk requires a cross and cannot be no-cross. The pure partition with four-flat tip-free annulus is already excluded by Theorem 1, and all other relevant h>=1 cases by B7 §8.3. It remains g0=4,h=0: all four pure half-tip groups, O groups odd w and H groups even w, two extra flats beyond the mandatory one in each O group. Three groups are disks, one is chi-zero.

If the chi-zero group is H-tip-bearing, it must have short flats to meet both caps. It then has w=2, so W_H can only be zero or one (the other H group has w=0, O disks' flats are short). Even parity forces zero. The other pure H3 disk w=0 has all its H incident intervals whole, impossible by HSTAR (B7 §1.2).

If the chi-zero group is O-tip-bearing with w=1, it must have one H flat. The H disks have zero or two H flats in total, giving W_H odd, impossible. If it has w=3, both H groups are disks w=0 and W_H is positive even and <=3, hence two. They must be true roots (the H disks have zero H resource, and at least two open roots are needed); as the H tips are unsplit these two roots lie on opposite sides by B7 §1.3. They belong to the H boundary circuit of the unique mixed annulus. Independent Theorem 1 applies and excludes. This closes all remaining W=4 no-cross cases.

For W=6, all four pure half-tip groups are disks, all tip-free complements chi-zero. B7 already closed h=0 and h>=2. For h=1, let A be the sole tip-free complement. If w(A)=2, it is mixed in no-cross by connectivity and has one H and one O flat. Each H disk has an even number of H flats and O disks have none. W_H is odd, impossible. If w(A)=4, the O disks each have w=1 and the H disks w=0. A is mixed with two flats on each cap by even parity. Its H resource is 2; the two H flats are necessarily genuine roots, opposite sides. They lie in the same H annular circuit of A. Independent Theorem 1 excludes. This closes all W=6 no-cross cases.

### 7.2 New complete crossed exclusion at W=6, h=1, w(A)=4

Keep the four disk groups H1,H2 with three H tips each and w=0, O1,O2 with four O tips each and w=1. A is the sole chi-zero tip-free component, with w(A)=4. The H tips are all unsplit, because the H disks have p_H=0. All their groups are pure in cap. No crossing interval may touch any H tip (ETB: no corresponding O vertex in either H group). Thus every cross on a full H side is between distinct H flats in that side's interior. A disk O_i with its unique flat on H must have BOTH incident intervals crossing, since that is its sole H vertex (SCV from B2/B7, a single mixed boundary circuit). There must be at least two occupied H sides: if all refined flats were on one side and no tips split, the exterior ownership arc outside that side would contain opposite H tips, impossible in the smaller-diameter octagon. If exactly two sides are occupied they are opposite, by the same physical arc argument (B7 §1.3). Added cuts do not invalidate this necessary condition: all actual roots lie among the refined flats.

Separate three possibilities.

**Both O disk flats on H.** A must have a short flat if there is a cross, since otherwise the only eligible crossing endpoints on H would be the two O flats and there is at most one interval joining them. That cannot supply two crosses incident to each. Thus A has at most three H flats. Each of the two O flats is strictly between two other flat neighbors on its full side, because both incident intervals cross and H tips cannot cross. If on different full sides, at least six H flats are required, exceeding the maximum five. On the same full side at least four are required, and another H side must be occupied. Therefore exactly five H flats occur, with four on one side in order A,O1,O2,A (or reversal) and one on the opposite side; A has three long and one short flat. All three inner intervals of the four-flat side cross, and no other H cross is possible.

The O1--O2 interval pairs to a whole O side of length 1: both endpoint groups contain only O tips on that cap. Each of the other two cross intervals pairs to one of the two intervals incident to A's sole O flat, with other endpoint respectively in O1 and O2. These two O intervals have total length 1 (there are no other short flats). Thus the three cross lengths sum to 2, but lie on a single full H side of length L<2. Contradiction.

**Exactly one O disk flat on H**, say O1's. Both its neighbors must be H flats of A, since O2 has no H vertices and H tips cannot cross. A must have a short vertex to receive these endpoints. Hence A has two or three H flats. If two, all three H flats are on the same side, forbidden. If three, there are exactly four H flats, three on one side in order A,O1,A and one on the opposite side. The two intervals adjacent to O1 are exactly the two crosses; the other two short flats are A's unique short flat and O2's own flat. Both crossed O intervals must be incident to A's short flat with other endpoints O1 tips, so O2's short flat cannot be on that same side. Their total length is 1.

The four remaining proper H intervals consist of the two outer residuals on the crossed side (sum L-1) and the two intervals on the opposite singly split side (sum L). They must pair to one another within H; whole H sides cannot be partners by length. If any pairing connects the two sides, both do, forcing equality of these sums. Thus each side's two residual intervals self-pair. On either side the non-tip endpoints belong to A; ETB forces the two H tips of EACH split side into one H tip group. The H groups are distinct disks with one actual circuit each, three tips apiece. The two opposite split sides therefore satisfy HPAIR (B7 §1.3), which says the four remaining whole sides cannot pair by endpoint circuit type. Contradiction.

**Both O disk flats on O.** Then crossing endpoints on H can only be A flats, and corresponding O endpoints must also be A flats. Existence of a cross forces at least two distinct flats of A on each cap, hence exactly two each. All H open roots are in A, both are genuine roots (there must be at least two, no other supply), and they lie on opposite sides. Thus there is no H interval between them that could cross. Contradiction.

All possibilities with a cross are impossible; the no-cross alternative was closed in §7.1. This proves the complete W=6,h=1,w(A)=4 subclass exclusion. Only endpoint-component types, length sums, simple-cap cyclic order, HPAIR and the inherited H root geometry were used. The argument does not depend on reflection signs or interior regularity.

### 7.3 Precisely what remains, and four-piece polygonal equivalence

Combining B7 §8, independent Theorem 1, and §§7.1–7.2, the remaining (6,8) inventory classes are contained in the following three crossed families:

| W | Tip groups and extra complement | Further requirement |
|---|---|---|
| 4 | g0=3, h=1: mixed H3/O4 disk (w=1), H3 disk (w=0), O4 disk (w=1), tip-free chi-zero A (w=2) | actual crosses |
| 4 | g0=4, h=0: H3,H3,O4,O4, three disks and one chi-zero; extra two flats beyond O parity minima in one group | actual crosses |
| 6 | g0=4, h=1: four pure half-tip disks, A tip-free chi-zero (w=2); extra two flats beyond O parity minima in one tip group | actual crosses |

These are necessary inventory classes, not claimed realizable or individually fully enumerated. In the first, B7 §8.3 already excludes some subcases; we do not erase those exclusions or claim a larger feasible set. Every remaining class has only disks and chi-zero complements (annuli or Möbius bands). Hence LOW-POLY applies to every hypothetical four-piece Jordan solution of (6,8), preserving the actual motions and contact topology. CLASS3 excludes <=3. We obtain the new unrestricted threshold equivalence

    d_Jordan(6,8)<=4 iff d_poly(6,8)<=4.

This is not a numerical lower-bound improvement: both sides might be false or both true. No exact new minimum is announced. We have reduced the question to the existence of four polygonal pieces, not yet to a finite complexity bound for those polygonal replacements. In particular LOW-POLY does not assert all original pieces in these three residual classes already have complete record coverage.

## 8. Verification of numerical comparisons and scope

The few required length/radius enclosures were checked independently with exact Fraction arithmetic. The following is a reproducible small script; decimals in quotes are rational endpoints, not floating point estimates. It also verifies the simple alphabet inequalities.

```python
from fractions import Fraction as F
from math import factorial

def atan_bounds(x,N):
    a=sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(N))
    b=a+(-1)**N*x**(2*N+1)/(2*N+1)
    return min(a,b),max(a,b)
a,b=atan_bounds(F(1,5),16)
c,d=atan_bounds(F(1,239),5)
pi0,pi1=16*a-4*d,16*b-4*c

def trig_bounds(x,cos=False,N=8):
    s=sum((-1)**j*x**(2*j+(not cos))/factorial(2*j+(not cos))
          for j in range(N))
    t=s+(-1)**N*x**(2*N+(not cos))/factorial(2*N+(not cos))
    return min(s,t),max(s,t)
x0,x1=pi0/9,pi1/9
s0,s1=trig_bounds(x0)[0],trig_bounds(x1)[1]
c0,c1=trig_bounds(x1,True)[0],trig_bounds(x0,True)[1]
g0,g1=F('1.7320508'),F('1.7320509')
assert g0*g0<3<g1*g1
L0,L1=F('3.7784'),F('3.77841')
D0,D1=F('2.92380'),F('2.92382')
assert D0<1/s1<1/s0<D1
assert L0**2<9*c0/(g1*s1)<9*c1/(g0*s0)<L1**2
r0,r1=F('1.4142135'),F('1.4142136')
assert r0*r0<2<r1*r1
a0,a1=F('2.19736'),F('2.19737')
d0,d1=F('2.61312'),F('2.61313')
assert a0*a0<2*(1+r0)<2*(1+r1)<a1*a1
assert d0*d0<4+2*r0<4+2*r1<d1*d1
assert 2<D0 and 1+(L1-1)/2<D0 and L1-1<D0 and 3>D1 and L0>D1
assert 2<d0 and a1<d0 and 2*(a1-1)<d0 and 3>d1 and a0+1>d1
q0,q1=F('2.4494897'),F('2.4494898')
assert q0*q0<6<q1*q1
assert 3*q1/8<1
assert 1<4*(1+r0)/(3*g1)<4*(1+r1)/(3*g0)<4
print('All rational enclosures and length-alphabet inequalities passed.')
```

The script was executed successfully. The monotone sine/cosine interval bounds use the displayed positive arguments below pi/2, Machin's identity and alternating Taylor series. All other new proofs are paper arguments; no large matching enumeration, numerical packing search, quantifier-elimination run, Lean run or independent external audit was performed.

## 9. Current classification and the next obstruction

The candidate set is still

    C12 = {(3,4),(3,5),(3,6),(3,8),(3,9),
           (4,5),(4,6),(4,7),(4,8),(4,10),
           (5,6),(6,8)}.

Dudeney's (3,4) is the known exact minimum 4. Eleven others remain unresolved. In particular:

| Pair | Existing interval | Round 05 result |
|---|---|---|
| (3,9) | [4,8] | every 4-piece solution originally polygonal (independent theorem); uniform 20-chain skeleton, five carrier lengths, conditional finite algebraic decision |
| (4,8) | [4,5] | connected W=2 originally polygonal (independent theorem); uniform 21-chain skeleton, five carrier lengths |
| (6,8) | [4,7] | new W4/W6 subclass exclusions; all surviving 4-piece solutions fixed-motion polygonalizable; three crossed inventory classes |
| (3,6),(4,6) | [4,5] | GAP/LHP/MACRO available; no new complete pair exclusion |
| other six unresolved | unchanged | general results apply subject to their explicit hypotheses |

The most useful new structural distinction is between the finite original physical graph, the bounded macro-word graph, and the raw expanded return words. The first two are now controlled uniformly in k for distinct regular parents. The third remains unbounded by the arguments of this round. Even a finite carrier alphabet and a bounded number of independent angle variables do not bound perimeter or the number of repeated ordinary bends. The negative controls of §4 also separate original polygonality, same-motion polygonalization, and unrestricted minimum equality. A promising subsequent proof must bound expanded words/perimeters in the strict zero-gap residuals, or eliminate their word-constrained geometric systems without such a bound; alternatively it may find new direct physical contradictions as in §7. No assertion of unrestricted curve/polygon equality is made beyond the proven topology and threshold classes.

Only ROUND-05.md is added on the existing theory branch. No changes to the independent classification, bounds, construction, equivalence, formalization, main, earlier theory rounds, or Context.
