# Dense wild-boundary Round 06 — triangle–square: opposite-corner exclusion, exact local sectors, and long-translation rigidity

2026-12-15 JST. Paper proofs, continuing only the full-plane-dense lane. At the user's request specialize to the equilateral triangle versus the equal-area square. Seek an actual contradiction rather than an ever larger list of necessary invariants. The full dense triangle–square theorem remains OPEN, and no genuine counterexample has been constructed. No Lean verification or independent referee certification.

## 0. Main results and scope

Normalize the triangle side to 1, square side s=3^(1/4)/2, square diameter D=sqrt(2)s=3^(1/4)/sqrt(2)<1. Use the regularized exact compact-cover model of [R1,D1–D5,DG]. A hypothetical <=3 interior-component witness has three regular closed cores A_i, each with connected nonempty interior and connected complement, three distinct motions f_i, and one unique triangle tip v_i in each core. At least two cores are non-Jordan. The source and target cores may have positive boundary area. The new exclusions below hold for arbitrary wild cores unless otherwise specified.

The main progress is an actual dynamical contradiction, not an unproved capacity upper bound:

* **OPPOSITE-CORNER.** No one core can own two opposite vertices of the square. This uses the actual full 60-degree tip sector, the altitude of the moved host triangle, and the square circumcircle. In particular all core diameters are STRICTLY less than D. Every square corner has at most two owners; there are at least two unique corners, and if there are two shared corners they are adjacent. Three triangle tips cannot all land at square corners; nor can two land at opposite corners. A tip landing at a square corner must have one of its two local rays exactly along a square side, by the two-domain local-sector lemma. These are complete contradictions for the specified placement classes, not just fractional corner counts.
* **LONG-TRANSLATION-EXCLUDED.** Normalize two actual relative motions to id and translation by t, and the remaining motion to a direct irrational-angle rotation h (after normalizing the first motion). If |t| > D, no witness exists, even with three arbitrary non-Jordan cores. If source bad-locus disjointness is independently known, |t| > D_* suffices, where D_* is the maximum of the three actual core diameters. The proof uses the forced tip neighborhoods to place ALL non-LC points inside a truncated triangle of diameter at most D_*. The first two bad loci are then disjoint in BOTH placements. WILD-LOCUS produces a continuous two-branch piecewise isometry on the third bad locus. Positive separation of the branches gives finitely many complete forward itineraries. Periodic itineraries return by an irrational rotation, impossible on a nondegenerate bad continuum. This is a Jordan-independent elimination of an open family of full-plane-dense groups/motions. It bypasses LINE-FLUX-GROWTH and NEUTRAL-VERTEX capacity growth entirely.
* **DIRECT-NOFINITE-TIP-SEPARATION.** In the full-plane-dense case with all relative motions direct and no finite-order relative pair, all three moved triangle tips are distinct. More generally no same-orientation pair can have coincident moved tips in ANY full-plane-dense no-finite-pair witness, even if the third motion has the opposite orientation. At a double tip collision the actual local sectors must tile the host cone, using hole-freeness to exclude a disconnected angular germ of the remaining owner. For direct maps, their relative linear angle is a multiple of 60 degrees. In the no-finite-pair regime the relative motion must then be a translation of length 1, which is excluded by LONG-TRANSLATION-EXCLUDED when the third is direct; when the third is reversing, the relative group cannot have full translation closure. Three coincident tips are impossible in all cases (they force a discrete triangular-lattice group).
* **ROBUST-TIP-GAP.** There is a uniform positive lower bound on the maximum pairwise separation of the three moved tips over all hypothetical triangle–square witnesses, including the dense regime. There are also uniform neighborhoods of the all-three-corner and opposite-corner configurations that contain no witness. Prove this by compactness of an actual-tip-supported fractional area relaxation, not by assuming a compact space of connected/wild partitions. The forbidden limiting triple collision implies a discrete group; the old discrete orbit-sum proof applies to the relaxed fractional weights. A uniform strict diameter bound D_0<D follows already from the compact set of moved triangles containing the forced tip caps. No numerical values of these compactness gaps are claimed.
* **SEPARATED-BAD-ITINERARIES.** General version of the dynamical proof: if two bad loci are disjoint in both placements, their union is exactly the third bad locus, with a finite clopen itinerary partition. Every nondegenerate itinerary class requires a finite-order actual return isometry (identity allowed). For direct normalized maps, if no positive word in the two third-normalized branch rotations has finite-order linear part, this is impossible. The irrational common-angle case used for long translations is a particularly clean application. This is a genuine same-physical-set result; no global measured cancellation is substituted for point-orbit cancellation.
* **CYCLIC-TIP-EXCLUSION.** For exactly two wild cores, their finite relative pair cannot identify their two moved tips, since its common interior fixed point supplies a shared strict interior direction to the two full cones. Any relative pair carrying the entire triangle to itself is also impossible (independent of wildness). The invariant bad locus and actual cyclic free colors are further constrained by the forced tip caps and their finite orbit images. For order-two finite pair, all four square vertices lie in distinct H-orbits, and the third Jordan disk must have at least THREE distinct nonneutral test points of D4, not just two. This uses the unique third tip vacancy and the actual finite radial ledger of D5.
* **ONE-CROSSCUT / CORNER-ARMS.** For exactly two wild cores, the third Jordan disk cuts the source triangle by precisely one internal Jordan crosscut; its remaining boundary is a single rim arc through its unique triangle tip. Its image has connected rim contact with the square (possibly empty or one point); whenever it has >=2 rim points, there is just one internal crosscut in the square as well. If its tip lands at a square corner and it owns another corner, the corresponding source rim arm has length exactly s. If two moved tips are at adjacent square corners, all three pieces own exactly two adjacent square vertices and both anchored pieces have exact locally accessible rim ports at distance s from their source tips. Their long arms cannot point toward one another along their common source triangle side, by a Jordan crosscut separation. These are additional actual-owner exclusions.

The complete full-density triangle–square problem is not resolved. In particular generic distinct tip images and relative rotations about different centers, multiple third defects in the finite pair case, and possible triple/overlapping bad loci in both placements are not eliminated. No genuine noncongruent-host dissection counterexample is produced. No assertion about all relative groups follows from the above subclasses.

Parallel [R8] has retained the complete proper-nondiscrete triangle–square exclusion of R7 and further pruned square–hexagon in that OTHER lane. Nothing from its finite transverse enumeration is assumed here.

## 1. Actual triangle-tip ownership and forced cap geometry

Let v_1,v_2,v_3 be the triangle tips. Since every core's image lies in the square of diameter D<1, no core can contain two tips. Exact closed cover by three cores makes each tip uniquely owned, after relabeling. Compactness and exact cover give a full 60-degree local source cone at each tip (D5 TIP-VACANCY). There is a uniform geometric version independent of the unknown owner boundary.

Put delta=1-D>0. If x in S and |x-v_i|<delta, then for j!=i,

    |x-v_j| >= 1-|x-v_i| > D.

So x cannot belong to A_j, since v_j in A_j and diam(A_j)<=D. Consequently A_i agrees exactly with S in the open ball B(v_i,delta), and all other cores are absent there. The image of this FULL cap under f_i lies in T. All three closed bad loci of R2 avoid every such open ball. This remains true for the closure of the non-LC set: the core is locally a convex polygon throughout the ball (or absent), not merely at its tip. We will sharpen delta after proving strict diameter.

Write t_i=f_i(v_i) in T. Each moved core is contained in the entire moved host triangle f_i S, which is contained in its 60-degree cone at t_i and in the half-plane at altitude H_0=sqrt(3)/2 perpendicular to the inward cone bisector. No convexity of the core itself is assumed.

## 2. Exact square-corner ownership and local sector exclusions

### 2.1 OPPOSITE-CORNER

Let P,Q be opposite square vertices and c its center. Suppose both belong to one moved core f_i A_i. If t_i differs from P,Q, then

    (P-t_i) dot (Q-t_i)=|t_i-c|^2-|P-c|^2 <=0,

because the whole square lies in its circumdisk. Thus the nonzero rays to P,Q make an angle >=90 degrees, incompatible with the 60-degree cone of f_i S at t_i.

If t_i=P (the case Q is symmetric), the full local triangle cone is contained in the square's 90-degree cone, by the forced cap. Hence its inward bisector differs from the square diagonal direction by at most 15 degrees. The projection of Q-P on that bisector is at least

    sqrt(2) s cos(pi/12)
      = 3^(1/4)(sqrt(3)+1)/4
      > sqrt(3)/2.

The last strict inequality follows by squaring: its square is (4sqrt(3)+6)/16>12/16. This exceeds the altitude of the whole moved unit triangle. Thus Q is not even in f_i S. Contradiction.

In fact the proof shows that no moved triangle with anchor in T and its full local anchor cone contained in T can contain both opposite corners. It is not a statement that arbitrary translated triangles without an anchor constraint fail to contain opposite vertices.

Each core therefore owns at most two square corners, and if two, they are adjacent. Compactness gives

    D_* := max_i diam(A_i) < D,                         (2.1)

because equality of a square's maximum distance is attained only by opposite corners, which cannot both occur in one core image.

The resulting incidence graph has the following exact properties.
* A square corner cannot belong to all three moved cores: its opposite corner would have no possible owner.
* Since total corner incidences are <=6 and all four corners are covered, at most two corners can be shared and at least two are uniquely owned.
* If two corners are shared, they must be adjacent. Otherwise total incidence is exactly six (all three cores own adjacent pairs); each such pair contains exactly one of the two opposite shared corners, so their total incidence would be 3 instead of the required 4.
* If a moved triangle tip lies at a square corner, its 60-degree full cone cannot fill the 90-degree corner alone. Therefore the corner is shared. Two different tips cannot land at the same square corner, since their full 60-degree cones would overlap in a 90-degree cone. This latter argument is also the tight local ANGLE-HALL bound of D5.
Consequently three moved tips all at square corners is impossible, as is a pair at opposite square corners. These are exact contradictions even in the fully wild regime.

At a uniquely owned square corner the corresponding source core has the whole pulled-back 90-degree cone locally, by the compactness argument of D5. It cannot be at a source triangle tip (the available cone there has opening 60 degrees). At a shared corner containing a moved triangle tip, exactly two owners occur; the other owner has exactly the residual local 30-degree angular set (possibly split into two sectors before the next lemma). These are actual full local sets, not just fractional allocation limits.

### 2.2 LOCAL-SECTOR: no disconnected finite angular germ

Let A be a compact regular closed core with nonempty connected interior U and connected complement V. Suppose at a point p in its frontier the local germ in some disk is a finite union of closed angular sectors with apex p, positive openings and positive gaps, and has >=2 separate occupied angular intervals on the circle of directions. This is impossible.

Choose two short radial segments from p into distinct occupied sectors, with open portions in U. Their outer endpoints can be joined by a simple polygonal path in the connected open set U. The path is compact and avoids p; trim it at intersections with the two radial segments to make a simple Jordan loop consisting of portions of the two segments and a subpath in U. To be precise, traverse a simple path from one segment to the other, take its first hit of the second and last preceding hit of the first; the intermediate path meets neither segment. Near p the loop is exactly the two radial pieces, since the compact middle path has positive distance from p. The loop lies in A. Each of the two angular intervals between the rays contains a positive gap of A, since the rays are in distinct occupied components. Hence V meets both Jordan sides of the loop near p. A connected V disjoint from the loop cannot do so. Contradiction.

We do not assume this local finite-sector model at arbitrary wild points. We apply it only where exact full-cone owners and absence of other labels FORCE such a finite sector model. If a closed set is the residual owner locally, regular closedness forces it to be the closure of the available open sectors, with no extraneous isolated radial pieces.

At a square corner with one moved tip, the other owner is the only possible remaining label locally (third absent by compactness). If the 60-degree cone were strictly between the two square rays, the residual would consist of two disjoint positive angular intervals. LOCAL-SECTOR forbids this. Thus the tip cone aligns one of its rays with one of the square rays. The other owner has a single full 30-degree sector. This is stronger than the scalar angle Hall condition.

### 2.3 Two or three coincident moved tips

If exactly two moved tips coincide at a point z in T, both corresponding owners have their complete 60-degree local cones, with disjoint angular interiors. They cannot be at a square corner. The third owner must fill the residual angular set because the first two do not exhaust the host cone; its local shape is exactly the residual closed sectors. At an interior z, LOCAL-SECTOR forces the first two cones to be contiguous (share a ray), leaving a single 240-degree reflex sector of the third owner. The latter's source preimage is strictly inside S, since such a sector cannot fit at the rim of a convex triangle. At an open square side z the residual is a single 60-degree sector, and all three cones tile the half-plane. Thus all rays of the two moved tip cones differ by integer multiples of pi/3 (modulo 2pi).

If their relative map is direct, its linear angle is a multiple of pi/3, since all source tip-ray directions are multiples of pi/3 in axes aligned to a triangle side. For a direct relative map with linear part id, the two original tip cones have bisectors 120 degrees apart, and their two 60-degree cones cannot be contiguous in the interior case. Thus a direct interior collision forces a nonidentity finite-order rotation as relative map. In the side case, if no relative pair has finite order the direct relative map must instead be a translation (nontrivial, since the source tips are distinct); its vector sends one original tip to the other, and has length exactly 1.

If all three moved tips coincide, all owners have their full 60-degree cones there. The host angle must equal 180 degrees, so the common image is an open side point and the three cones tile a half-plane. Normalize the first motion to id, and origin to its source tip v_1, which is now also the common image. All cone rays then belong to the six directions separated by pi/3 of the original triangle. Each relative orthogonal part maps one source pair of side rays onto a pair of these rays, so belongs to the dihedral symmetry group of the standard triangular lattice (rotations by multiples of pi/3 and reflections with axes at multiples of pi/6). All source vertices belong to this unit-side triangular lattice, and since f_i(v_i)=v_1, each offset lies in the same lattice. The generated group is discrete, contained in the lattice semidirect its finite symmetry group. R2 WILD-DISCRETE excludes this actual dissection. In particular there is no triple collision in the dense lane.

The argument for a double collision does not exclude every opposite-orientation relative map: a glide reflection can have a finite-order linear part but infinite order as an affine map. We do not mistake the former for the latter.

### 2.4 Another open geometric exclusion

If all three t_i lie in the open central square defined by their distances to EACH of the four side lines being < s/sqrt(3), no piece can own even two adjacent square corners. Indeed for an anchor at perpendicular distance a>0 from an edge with length s, and orthogonal projection at coordinate b in [0,s], the angle subtended by its two ends is

    arctan(b/a)+arctan((s-b)/a)
       >= arctan(s/a) > pi/3

when a<s/sqrt(3). The inequality follows from concavity of arctan on nonnegative arguments, with the minimum of the symmetric concave sum at an endpoint. Opposite pairs have already been excluded. Thus each of the three cores could cover at most one corner, contradicting four corners. This explicitly excludes an open set of anchor configurations, without capacity assumptions.

## 3. The main dynamical exclusion: long translation and irrational rotation

### 3.1 Truncated triangle of diameter at most the largest core diameter

Use D_* of (2.1) instead of D. Since the centroid of S is in some core and is distance 1/sqrt(3) from each tip, D_*>=1/sqrt(3)>1/2. Put delta_*=1-D_* in (0,1/2). The same triangle inequality as §1 shows that B(v_i,delta_*) intersect S is uniquely occupied by core i, with a full local polygonal germ. All closed bad loci are contained in

    K = S minus union_i B(v_i,delta_*).

For 0<e<1/2, the convex hull of S minus union of the open tip disks of radius e is exactly the truncated hexagon with vertices

    p_ij=(1-e)v_i+e v_j,  i!=j.

To prove inclusion, at each tip the inward bisector projection of any point of S at distance >=e from that tip is at least e cos(pi/6). This is precisely the half-plane constraint cutting off the corner at the two edge points p_ij. Conversely each p_ij is in the disk-trimmed set: its distances to v_i,v_j are e,1-e, and to the remaining tip at least 1-e by triangle inequality. The six points span the truncated hexagon. Hence the convex hull equality.

Its diameter is 1-e. A convex polygon's diameter is attained at vertices (maximize the convex norm over one variable at a time). Pairs of the six vertices near the same tip have distance e. Near distinct tips, the possible distances are 1-2e, 1-e, or sqrt(1-3e+3e^2); these follow immediately by writing the two side vectors at a common triangle tip with scalar product 1/2. The last is <=1-e since e(2e-1)<=0. Thus

    diam(K) <= 1-delta_* = D_*.                         (3.1)

The important improvement over using two small tip balls independently is that the entire possible bad-locus region has the SAME upper diameter as the largest actual core. This bound applies to bad points of different labels as well.

### 3.2 SEPARATED-BAD-ITINERARIES

Here is an abstract consequence of actual WILD-LOCUS, valid for any regular-host pair in the reduced three-core model. Denote the closed bad loci of the three cores by B_1,B_2,B_3. Assume

    B_1 intersect B_2 = empty,
    f_1 B_1 intersect f_2 B_2 = empty.                  (3.2)

These are actual bad sets, not hypothetical pair contact capacities. The R2 inclusion of each bad locus in the other two gives

    B_3 = B_1 disjoint_union B_2,
    f_3 B_3 = f_1 B_1 disjoint_union f_2 B_2.          (3.3)

At least one bad set is nonempty (otherwise CORE-J3 excludes). Hence B_3 is nonempty and the third core is non-Jordan. On B_3 define

    M(p)=f_3^-1 f_i(p) for p in B_i, i=1,2.            (3.4)

The two partitions in (3.3) show that this is a bijection of the compact set B_3 to itself, and it is continuous with continuous inverse because each piece of either partition is compact and relatively clopen. If one branch is empty, there is simply a single isometry of B_3.

We prove a finite complete-itinerary theorem, not just finite-word compactness. If both branches are nonempty, let a=dist(B_1,B_2)>0. Two points of B_3 at distance <a have the same branch. Their images have the same distance by the isometry on that branch, and inductively their entire forward branch sequences coincide. Points with distinct infinite forward itineraries must therefore be at distance >=a. Compactness permits only finitely many such itineraries (take one representative from each class; a bounded set is totally bounded). Each itinerary class is clopen, nonempty compact: around each of its points an a-ball in B_3 stays in the class, and finitely many other open classes give closedness. The one-branch case has one class.

The map M sends each class into the class of the shifted sequence. Its bijectivity implies the induced map of the finite class set is surjective, hence a permutation. A class of period k is mapped ONTO itself by M^k: the finite predecessor class is unique and M is onto. Moreover on that class M^k is one fixed actual isometry, the composition of the branch maps in its length-k itinerary.

If this return is a nonzero translation or a nontrivial glide, no nonempty compact invariant set is possible (iterates escape). If it is an infinite-order rotation, a compact invariant set either consists of its center or contains a nondegenerate full circle (take a noncenter point and the closure of its irrational circular orbit). R2 WILD-LOCUS / DG cycle certificate prohibits a Jordan curve in B_3 of a non-Jordan hole-free core. Thus an infinite-order rotation can preserve only a singleton class here. Every NONDEGENERATE class must have a finite-order return, including the possibility of identity. At least one such class exists: B_3 has a nondegenerate continuum by R2, and cannot be a finite union of singleton classes. This establishes SEPARATED-BAD-ITINERARIES without any finite-measure or rectifiable-boundary premise.

In particular if both branch maps are direct rotations with angles theta_1,theta_2 and every nonempty positive combination k_1 theta_1+k_2 theta_2 (k_i nonnegative integers, not both zero) is irrational modulo 2pi, every return is an infinite-order rotation, contradiction. One sufficient condition is Q-linear independence of 1,theta_1/(2pi),theta_2/(2pi); another is equality of the two angles to the same irrational angle modulo 2pi. This is an actual topological obstruction, not a claim that independence alone makes the bad sets disjoint.

### 3.3 LONG-TRANSLATION-EXCLUDED

Normalize f_1=id, f_2(x)=x+t, and f_3=h direct with irrational rotation angle theta. We first examine the tempting threshold |t|>D_* and then prove the strict unconditional threshold |t|>D.

The first two actual source cores are disjoint if |t|>D, since a common point p would have p,p+t in T. If |t|=D these would be opposite square corners. For the proof with general |t|>D_* we need a different argument for source bad sets: if p is common to B_1,B_2, then p,p+t belong to the common target bad set union, but their distance is >D_*. Does this by itself contradict a bound on that union? No; (3.1) is a SOURCE bound. Therefore use the following sharper, valid uniform threshold for the source: |t|>D ensures disjoint cores; at |t|=D, p and p+t could be opposite corners of T in DIFFERENT cores, which is NOT excluded by §2.1. A separate argument is needed at equality, and no source disjointness follows just from |t|>D_*.

We give that separate argument and state the corrected exact threshold. For every source p common to the two closed cores, both p and p+t lie in T, so if |t|=D the set of such p is contained in the finite square corner set. The source intersection is therefore finite. If p is common to their CLOSED BAD LOCI, does finiteness of their core intersection force absence of shared bad points? It need not automatically do so; WILD-LOCUS only says a bad point belongs to another bad set. We can avoid this issue entirely by using the strict uniform threshold |t|>D, which is sufficient for the main collision application (|t|=1>D). In that strict range B_1,B_2 are disjoint. Also the two target bad sets are disjoint: if p in B_1 and q in B_2 and p=q+t, (3.1) gives |t|=|p-q|<=D_*<D, contradiction.

For completeness the equality case |t|=D can also be excluded for the specific opposite-corner geometry by actual ownership of tips: if p belongs to A_1 intersect A_2, then p and p+t are opposite corners in T. Each of these corners cannot have the same owner as its opposite, but each can in principle have different owners, so this gives no contradiction alone. We do NOT claim that this equality case is eliminated by the preceding observation. The theorem proved in this round is the strict inequality

    |t| > D.                                           (3.5)

It is this strict threshold that is used everywhere below. The initial broader threshold suggested by the truncated-diameter bound is not justified for the source intersection and must not be carried forward.

Under (3.5), (3.2) holds. Both branch maps h^-1 and h^-1 o tau_t have the SAME linear angle -theta. Every finite return of length k>=1 has angle -k theta and is an infinite-order rotation. SEPARATED-BAD-ITINERARIES therefore makes every class a singleton, contradicting the nondegenerate bad continuum. This is a complete exclusion for every |t|>D and irrational direct third rotation, all placements and all compact boundaries in the model. The group in this motion class has full-plane translation closure: conjugates of the nonzero translation by powers of the irrational rotation supply translations of directions dense on its radius circle; the closure of their additive subgroup contains all differences of those circle vectors, hence a disk around 0 and all plane translations. The result is thus a genuine full-density subcase, not an exclusion already inherited from the proper regime.

A useful general threshold variant is: if the two source bad loci are independently known disjoint, then |t|>D_* is enough to make their target bad loci disjoint by (3.1), and the same proof applies. No unconditional <=D threshold is claimed.

### 3.4 DIRECT-NOFINITE-TIP-SEPARATION

Suppose full-plane translation closure, and no finite-order relative pair. If two tip images of a same-orientation pair coincide, §2.3 excludes a square corner and excludes an interior collision (it would force a finite rotation). At a side collision their relative map, after normalization, is a translation of length 1>D. If the third normalized motion is direct, it cannot be a translation (two translation vectors generate either a discrete lattice or a subgroup of one line, not full-plane dense). A direct finite-angle rational rotation would be a forbidden finite pair with id. Thus the third motion is an irrational direct rotation, and §3.3 is a contradiction.

If the third normalized motion is reversing, its linear part is a reflection R and the translations of the generated group are generated by t,Rt, and the translation vector of h^2 (reduce words by the normal abelian subgroup and the order-two quotient). In coordinates parallel/perpendicular to the reflection axis the perpendicular projections are integer multiples of the perpendicular component of t, since h^2 has zero perpendicular drift. This subgroup cannot be dense in the plane, even if the parallel projection is dense. Contradiction.

Therefore SAME-ORIENTATION tip collisions are impossible in the full-density no-finite-pair regime. If all motions have the same orientation sign, all three moved tips must be distinct. Opposite-orientation collisions in the mixed regime remain possible at the level of these arguments.

## 4. Compactness and robust forbidden placement classes

This section gives actual positive-gap exclusions, without a compactness assumption for connected partitions. The relaxed set used is not asserted sufficient for the original dissection.

Fix the source triangle and the target square in fixed Cartesian positions. Parameterize each motion by (Q_i,t_i) in O(2) x T, with f_i(x)=Q_i(x-v_i)+t_i. This is a compact parameter space. Every actual dissection yields D2's supported fractional weights rho_i with 0<=rho_i<=1, sum_i rho_i=1_S, sum_i rho_i o f_i^-1=1_T a.e., and supports in

    S intersect cl B(v_i,D) intersect f_i^-1 T.

In addition the forced cap B(v_i,delta) intersect S has rho_i=1 a.e., because all other supported weights vanish there. These same restrictions can define the relaxed feasible parameter set P.

P is compact. For a sequence of feasible parameters tending to a limit, take a common weak-* subsequence of the three bounded weights on the fixed bounded S (L1 separable). The source equality, nonnegativity and fixed disk support pass to the limit. The target equality passes by testing against each compactly supported continuous function phi on the plane: integral rho_i(x) phi(f_i(x)) dx converges to the corresponding limit, since phi o f_i converges uniformly on S. The target support follows from nonnegativity of the target weights and the target equality, or from the closed supports and positive clearance outside the limiting inverse T. Fixed cap saturation persists by the fixed disk support and source sum. This proves closedness and hence compactness, permitting even disconnected or fractional limit weights.

At any feasible relaxed parameter, the CLOSED supports of the measures rho_i dx cover S, and their images cover T exactly, by the a.e. sums and positivity and regular closedness of the hosts. The forced caps are wholly contained in the corresponding supports. A full local triangle sector is forced at each image tip in the sense that its weight equals 1 inside the sector locally and vanishes outside the moved triangle. This follows by the same uniform cap size delta. Thus the geometric opposite-corner proof of §2.1 and the counting contradictions for all three tip images at corners, or two at opposite corners, apply to these closed supports too. At a tip image square corner, if no other support contains the point, local clearance would force the single 60-degree cone to fill a 90-degree sector a.e., impossible. No hole-free/local-sector lemma is invoked for the fractional supports.

A triple collision also contradicts feasibility of these weights: the three forced local sectors must tile the target cone a.e., so are a half-plane tiling as in §2.3, and the relative group is discrete in the triangular-lattice symmetry group. For clarity, the discrete host obstruction of R2 works directly for fractional weights: after normalization, sum the two exact indicator equalities over the discrete group. For a.e. x (avoid the countably many transformed null exceptional sets) the sums are locally finite in x because source and target support are compact and the group proper. Reindex the individual label sums by the actual f_i. Thus the two parent orbit sums are equal a.e. The host-only DISCRETE-CYCLO argument in R2 §2.2 applies: in the source side axes the orthogonal matrices and parent side unit directions lie in Q(sqrt(3)) (the square side direction is one of the partition rays, and its perpendicular is a rational multiple of pi/6). The side ratio 3^(1/4)/2 is outside this real field; the projected polygonal host-face area invariant contradicts equality. This uses no assumption of actual discrete pieces surviving the limit. Equivalently one can apply the full host-only R2 discrete exclusion for this nonexceptional pair.

Consequently the compact feasible parameter set P (if nonempty) is disjoint from the closed sets of triple collision, all three tip images square vertices, and some two tip images opposite square vertices. Their distances in the finite-dimensional parameter space are positive by compactness. In particular the continuous function

    max_(i,j) |t_i-t_j|

has a positive minimum on P. If P is empty the entire original theorem is already true, but we do not prove emptiness. These are robust exclusions; no numerical gap estimates or claim of their sufficiency for a genuine dissection.

There is even a uniform diameter gap from the local geometry alone. For each label consider the compact set of parameter pairs (Q,t) for which the fixed closed source cap of radius delta is mapped into T. Inclusion is closed by continuity (the open forced cap has the same closed cap closure relative to S). The compact overlap T intersect f S is a candidate superset for the moved core. Consider all pairs of points in this overlap for these parameters; their distances attain a maximum D_0 by compactness. Section 2.1, which used only the anchored host triangle and forced local cone fit, shows that opposite corners cannot both occur. Therefore D_0<D. Every genuine core satisfies D_*<=D_0. This strengthens the potential bad-locus diameter (3.1), but, as explained in §3.3, by itself does NOT improve the source disjointness threshold in LONG-TRANSLATION-EXCLUDED.

## 5. Finite-order pair and actual cyclic vacancies (exactly two wild)

Suppose A,B are the two non-Jordan cores and C is Jordan. Normalize motions to id,g,h, H=<g> finite of order q>=2, and denote their source tips by x,y,p respectively. D1 gives a common interior fixed point O of g in int S intersect int T, from the nonempty H-invariant free region. Retain the actual binary vacancy recurrence and free region of D1/D3/D5.

### 5.1 The two bad tips cannot collide; triangle symmetry excluded

If gy=x, the full cone of A at x and moved full cone of B at gy both contain the direction toward O STRICTLY in their angular interiors: the segment to the same interior fixed point lies inside each source cone, and g transports y->x and O->O. Hence they have a positive open angular overlap in a sufficiently small common cap, contradicting disjoint target interiors. Thus the finite bad pair cannot identify its two moved tips (indeed this proof needs only an interior fixed point).

More generally no two relative images of the whole source triangle may coincide, regardless of wildness or order. Normalize one of the pair to id; then the other g is a symmetry of S. Their two moved unique tips are source vertices. If distinct, their distance is 1>D while both lie in T. If equal, their full local cone germs coincide because gS=S, which is impossible. This excludes e.g. every finite relative pair equal to a nontrivial triangle rotation or a triangle reflection. It also excludes any reflection that maps one original triangle tip to another, since their perpendicular-bisector reflection is a symmetry of the equilateral triangle.

The D5 strict gap |c_T-O|>=1/2-R_T>0 holds for any common fixed point here, where R_T=D/2; in the reflection case the fixed axis is positively separated from c_T.

### 5.2 Actual free-color and bad-support localization

Let U_i^cap=int S intersect B(v_i,delta_*). In the cyclic free region F, the owner A/B is H-invariant on generic points and on each actual free interior (D1). Therefore

    F intersect (union_(k) g^k U_C^cap) = empty,

and if a free orbit meets U_A^cap its generic color is A throughout the orbit; similarly for B. In particular

    F intersect (union_k g^k U_A^cap)
      intersect (union_k g^k U_B^cap) = empty.           (5.1)

Indeed a nonempty open intersection would contain a generic point whose actual orbit has two incompatible forced owners. This explicitly incorporates the real tip vacancy masks, not a generic two-color overlay rule. It is a geometric screening condition on the whole orbit, not a general replacement theorem.

The common bad locus B_bad=B_A=B_B is H-invariant by R2 WILD-LOCUS, and lies in cl F by D1. All its points are in both closed A,B; by their unique tips and actual diameters, every orbit point lies in both disks cl B(x,D_*), cl B(y,D_*). Hence

    B_bad subset cl F intersect K
                 intersect intersection_(k) g^k
                       [cl B(x,D_*) intersect cl B(y,D_*)]. (5.2)

The analogous restriction holds using moved bad loci and the moved tip caps. If the explicit compact allowed set on the right contains no nondegenerate continuum, this eliminates the exactly-two-wild witness, because a nonempty closed bad locus contains one. If g is a nontrivial rotation, averaging any orbit of a nonfixed bad point shows |O-x|,|O-y|<D_*: strict convexity of each disk and nonconstant orbit give the strict interior average. A nonfixed bad point exists because the bad locus is not a singleton. This gives an additional explicit exclusion of finite bad rotations whose center is too close to an opposite triangle tip (in particular if distance to x or y >=D). These are actual support restrictions; no claim that (5.1)–(5.2) alone exclude all remaining centers or compress both infinite attachment families is made.

### 5.3 ORDER-TWO-DEFECT-THREE

Assume q=2. If g is a half-turn, no two source triangle vertices share an H-orbit: their midpoint is on frontier S, but the rotation center O is in int S. For two square vertices, an adjacent pair has midpoint on frontier T, and an opposite pair has midpoint c_T, which D5's strict fixed-point gap excludes. Thus all four square vertices have distinct H-orbits. If g is a reflection, a reflection interchanging any two triangle tips is a triangle symmetry, already excluded; a reflection interchanging any two square vertices is their perpendicular-bisector reflection, whose axis contains c_T, contrary to D5's gap for the entire fixed axis. Again all four square vertices have distinct H-orbits.

For ANY finite H for which all four square vertex orbits are distinct, the following defect count holds. Put V=Vert(S) union Vert(T), and test set T_C=HV union h^-1 HV (D4). Each vertex-bearing orbit W has counts r(W)<=3, s(W)<=1. The fraction equality r/3=s/4 is impossible unless both zero. By the orbit-wise proof of CYCLIC-RADIAL-VERTEX, every vertex-bearing orbit must have at least one defective incidence from C (at a point of W or h^-1W). A distinct defective C point supplies at most two such node incidences, one source, one moved.

Suppose there are at most two defective test points. One is necessarily p, its unique 60-degree full tip germ. Four distinct target vertex nodes already require at least four incidences, so there are exactly two defects, with their four endpoint incidences in four distinct vertex-bearing nodes, each containing exactly one square vertex. In particular W_p=Hp contains a square vertex, has p as its ONLY defective incidence (not even hp can belong to W_p), and contains r>=1 triangle tips. At W_p apply D5's radial-near antipodal value minus angular average, dividing by the finite orbit stabilizer as in D5. The unique p cone contributes exactly 2/3; every other third term is neutral. Thus

    2(r/3-1/4)=2/3,

which would give r=7/4, impossible. This proves at least THREE distinct defective test points. More generally a vertex orbit with its sole defective incidence the source p must satisfy (r-1)/3=s/4. With r<=3 and s<=4, coprimality implies r=1,s=0. This is a specific actual third-tip vacancy restriction.

The result is a complete exclusion under the at-most-two-defect hypothesis for q=2 or the stated more general orbit separation, not the full arbitrary-Jordan theorem. We do not assume that a Jordan disk cannot have three or more such defects.

## 6. ONE-CROSSCUT and actual long arms

This section uses connected interiors and Jordan separation, not a generic finite symmetric overlay. Exactly two non-Jordan cores A,B and a Jordan third core C are assumed.

In S the Jordan boundary of C meets the outer triangle rim in at least two distinct points, since p is its unique tip and C contains the full local triangle cone. Each complementary open interval of the closed rim-contact set in C's boundary-circle parameter has closure a simple crosscut with distinct endpoints on the rim and interior in int S. (There are at least two distinct rim contact points.) Insert any finite collection of such crosscuts into S; interiors avoid other crosscuts and the original piece interiors. Each insertion splits one Jordan cell into two by the ordinary crosscut theorem. Each open cell meets an original owner interior, and each connected original interior lies wholly in one cell, so there can be at most three cells. Consequently there are at most two such crosscuts, and all can be inserted, exactly as DG §3. If there are two, three Jordan cells result and the three cores are their closures, all Jordan, contradiction to CORE-J3. There must be at least one crosscut (C is a proper nonempty disk distinct from S, so its boundary cannot be entirely contained in frontier S, by Jordan separation). Thus there is exactly one. Its complementary closed boundary arc is contained in frontier S and connected. It contains p, and neither x nor y by unique tip ownership. Therefore it consists of precisely two straight arms from p along its incident triangle sides, of positive lengths <1, ending at the two crosscut endpoints. The remaining open region int S minus C is a Jordan domain.

Apply the same crosscut counting in T to hC if it has at least two distinct rim contacts. Two crosscuts again make all three cores Jordan, impossible, so just one. Its rim-contact arc is connected. If the rim contact has zero or one point it is trivially empty/connected; no Jordan-domain assertion about the remaining target region is made in those cases. We use only the connected rim-contact statement and make no additional assertion about the complement in the single-contact case.

If hp is at the target rim and the rim-contact arc is nondegenerate, hp is an endpoint of that arc: at an interior point of the rim-contact arc, the boundary of hC coincides locally with the square rim (use the Jordan parametrization and compactness of the complementary boundary portion); hC must then contain the entire local square cone. The full source p cone is only 60 degrees, incompatible with a square side (180 degrees) or corner (90 degrees). In particular hp cannot be in the relative interior of a square side that hC owns in full.

If hp is a square corner and hC owns another corner, §2.1 makes them adjacent. The connected rim arc of hC contains their entire common edge (the other route around the rim would contain opposite corners). At hp the cone ray along that edge is one of the two p arms by LOCAL-SECTOR. Let its source arm length be a. Necessarily a<=s, since if a>s the moved straight arm protrudes past the square corner on that side. Conversely a>=s: if a<s, the entire common side belongs to hC's boundary, and at the image arm endpoint the boundary continues straight along that side. Pulling back yields continuation along the corresponding triangle side, contradicting the definition of the rim arm endpoint. Hence a=s exactly. This is an actual forced length, not an arbitrary finite-carrier assumption on the crosscut.

A further exclusion applies to any two moved tips at adjacent square corners, even all-three-wild. Their corners are shared, so total incidence is six and every piece owns exactly two adjacent corners, with all other corner incidences determined by §2.1. Each of the two anchored owners contains a second adjacent square corner; its preimage is at distance s along one of its source triangle tip rays (since the 60-degree cone at a square corner can contain an adjacent corner only along the aligned square ray). At that second corner it has a full 90-degree local sector if unique, or the residual 30-degree sector if it is the other anchored tip. In either case the source preimage has an accessible open interior radial segment, not just a closed contact. If the two source arms extend toward one another on their common triangle edge, their four accessible boundary endpoints alternate: in unit edge coordinates the order is 0 (first tip), 1-s (second arm endpoint), s (first arm endpoint), 1 (second tip), because s>1/2. Connected disjoint interiors cannot realize these alternating accesses: join the first pair by a Jordan crosscut with interior in the first owner's open interior (polygonal path plus short access segments, trim intersections); it separates the other two ports on opposite rim arcs, making their joining path in the other interior impossible. Thus those motion configurations are excluded. No claim that the two arms must point along their common edge is made.

The one-crosscut result reduces the arbitrary-Jordan third mask to a single internal crosscut in the triangle, but its isometric copies can still cross infinitely often. It does not prove finite overlay or eliminate the actual multiple-vacancy double-infinite connection problem.

## 7. Status, proof boundaries, and next step

The priority in this round was actual contradictions for triangle-square rather than a general capacity hypothesis. The main new mechanism is the compact finite-itinerary dynamics on separated actual bad loci, applied to long translations and irrational rotations. It also gives genuine no-finite-pair same-orientation tip-collision exclusion. Square-corner ownership and LOCAL-SECTOR are useful finite geometric/topological contradictions independently of the dense group closure.

Important limits:
* The proved unconditional long-translation threshold is STRICT |t|>D, not |t|>=D or |t|>D_*. The latter bounds on the target bad sets are valid but do not force disjoint source bad sets. Section 3.3 records the failed broader inference so that it is not used later. The collision application has length 1>D and is unaffected. The summary in §0 uses the strict threshold; in particular no equality-case claim is made. 
* The finite-itinerary theorem requires disjoint bad loci in both placements. With triple bad contacts or other overlapping bad sets, the clopen branch separation argument does not apply. Nor do finite-order return words necessarily contradict a nondegenerate bad locus; identity returns are possible. A general capacity upper bound or cancellation for overlapping bad sets is not proved.
* Generic distinct tip positions, actual finite bad-pair groups with arbitrarily complicated Jordan C, and multiple simultaneous cyclic vacancies remain open. The full dense triangle-square exclusion is NOT established. No genuine noncongruent-host counterexample exists in this record. The exactly-two-wild order-two defect bound and one-crosscut structure do not by themselves rule out an arbitrary Jordan C.
* No whole-plane measured balance is substituted for individual actual set/point-orbit conservation. All new conclusions use actual closed ownership, actual group maps, and finite local sectors where they are forced, or the explicitly indicated supported fractional relaxation ONLY for compactness and host-only discrete obstruction.
* No new Lean execution, independent referee audit, or literature-priority claim.

Next useful route: classify the genuine bad-locus transition graph when all three pair contacts occur, including possible triple bad sets; where they are separated into finitely many clopen itinerary classes, study finite actual return words and simultaneous local repair. For the finite pair use the single source crosscut and exact tip/corner arms to constrain the actual multiple-vacancy ports, rather than a general overlay-topological replacement lemma. A direct quantitative geometric certification of additional compact motion subregions using the uniform tip cap and corner exclusion is also possible. These are future targets, not asserted results.

## Source and persistence ledger

* [R1] [Wild-boundary ROUND-01.md, 0df4e47baa567ccbaa30d21eb673a4b9ef44b59b](https://github.com/tara-sooo/math/blob/0df4e47baa567ccbaa30d21eb673a4b9ef44b59b/research/regular-polygon-dissection-wild-boundary/ROUND-01.md), exact regularization and hole exclusion.
* [R2] [Wild-boundary ROUND-02.md, 9f3f27edeb8765ec788c3fc2e4b232b32f3c6526](https://github.com/tara-sooo/math/blob/9f3f27edeb8765ec788c3fc2e4b232b32f3c6526/research/regular-polygon-dissection-wild-boundary/ROUND-02.md), WILD-LOCUS, finite pair, no-Jordan-curve and nondegenerate bad-locus certificates; §2.2 host-only discrete projected area.
* [R3] [Wild-boundary ROUND-03.md, 4930f4eca545ecfac044546ed38f7e59182600f7](https://github.com/tara-sooo/math/blob/4930f4eca545ecfac044546ed38f7e59182600f7/research/regular-polygon-dissection-wild-boundary/ROUND-03.md), actual group classification and congruent dense examples.
* [R7] [Wild-boundary ROUND-07.md, 96ecb0dfcb9ec6be69c463ee3c145fb0beebbb51](https://github.com/tara-sooo/math/blob/96ecb0dfcb9ec6be69c463ee3c145fb0beebbb51/research/regular-polygon-dissection-wild-boundary/ROUND-07.md), proper nondiscrete triangle-square complete exclusion.
* [R8] [Wild-boundary ROUND-08.md, 68eca8866e6dea2fc70afd487df9fec2c04f933b](https://github.com/tara-sooo/math/blob/68eca8866e6dea2fc70afd487df9fec2c04f933b/research/regular-polygon-dissection-wild-boundary/ROUND-08.md), latest parallel head checked; further proper square-hexagon pruning.
* [D1] [Dense ROUND-01.md, 4e4a57c7c73bf58ec1f22f7e57e0edb5a659fb90](https://github.com/tara-sooo/math/blob/4e4a57c7c73bf58ec1f22f7e57e0edb5a659fb90/research/regular-polygon-dissection-wild-dense/ROUND-01.md), cyclic actual owner equations, free region, interior fixed point and bad-locus localization.
* [D2] [Dense ROUND-02.md, c9383877bee6818808c2f5c2bdf9967a6163822d](https://github.com/tara-sooo/math/blob/c9383877bee6818808c2f5c2bdf9967a6163822d/research/regular-polygon-dissection-wild-dense/ROUND-02.md), actual-support fractional weights §5.1; no full-measure generic-set assumption.
* [D3] [Dense ROUND-03.md, 903ef5121fd4139eb580d7a162275bf2ae0381b7](https://github.com/tara-sooo/math/blob/903ef5121fd4139eb580d7a162275bf2ae0381b7/research/regular-polygon-dissection-wild-dense/ROUND-03.md), actual line/vertex cuts, CYCLIC-FREE-EQUALITY and forced blocks.
* [D4] [Dense ROUND-04.md, e2be5da15af05c4403beda1f0c59b0608f64897b](https://github.com/tara-sooo/math/blob/e2be5da15af05c4403beda1f0c59b0608f64897b/research/regular-polygon-dissection-wild-dense/ROUND-04.md), antipodal neutrality and CYCLIC-RADIAL-VERTEX.
* [D5] [Dense ROUND-05.md, 8358e7690be05653b52bf1ece6db5997a7c02023](https://github.com/tara-sooo/math/blob/8358e7690be05653b52bf1ece6db5997a7c02023/research/regular-polygon-dissection-wild-dense/ROUND-05.md), blob d3cd9ba83e9a81bfe69c5cc8ccef79eb30a0554e, tip ownership, ANGLE-HALL, simple vacancy germs, fixed point gap, single-defect exclusion and weighted capacity. Exact dense head at start.
* [CORE] [ROUND-02-AUDITED-PROOF.md, 7c81e7f8259201c8be2b99eb5747b91df483d434](https://github.com/tara-sooo/math/blob/7c81e7f8259201c8be2b99eb5747b91df483d434/research/regular-polygon-dissection-core/ROUND-02-AUDITED-PROOF.md), CORE-J3; head unchanged.
* [DG] [ROUND-02-ELEMENTARY.md, f7e66a300a38ffb1a2acf980a3a45d7296ab4325](https://github.com/tara-sooo/math/blob/f7e66a300a38ffb1a2acf980a3a45d7296ab4325/research/dudeney-curved/generalization/ROUND-02-ELEMENTARY.md), §2 unique tip, no holes and cycle certificate, §3 exact crosscut completion; head unchanged.

All new proofs use only elementary geometry, connected planar domains/Jordan separation, compactness and the cited project reductions. Section 3 is a new actual bad-set dynamical argument; it does not import a general piecewise-isometry theorem. Section 4 uses the existing area relaxation but proves its relevant compactness and local support persistence directly. Research base 8358e7690be05653b52bf1ece6db5997a7c02023. Add only ROUND-06.md on research/regular-polygon-dissection-wild-dense; no changes to other branches or ChatGPT-Context.
