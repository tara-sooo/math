# Independent construction research — Round 02
## Nonfan graphs and exact inverse construction

Date: 2026-12-11 JST. Continue only the independent construction branch from the pinned Round 01 head. Model: equal-area regular polygons; pieces are closed Jordan disks, with exact covers and pairwise disjoint interiors; arbitrary Euclidean isometries including reflections. Polygonal constructions below are certified without any lower-bound theorem.

## 0. Results and status

**The primary goal of an improved upper bound has not been achieved.** The principal constructive result is a new independent exact coordinate witness of the known six-piece upper bound for hexagon/dodecagon. It derives directly from the Round 01 phase experiment rather than trusting a published diagram. Its mathematical correctness is independent of the prior lower bounds. The identity with Freese's particular drawing has not been verified and no novelty/priority claim for six pieces is made.

New precise restricted results:
- Exact six-piece witness (6,12) at half-period, including both completed periodic tilings, unit triangular gaps, four explicit overlap polygons, two triangle isometries, exact boundary chains, and Jordan verification.
- Continuous whole-gap theorem: for these fixed two periodic tilings, even the one-sided whole-gap condition forces at least four positive-area polygon overlaps. Thus the ordinary two-whole-gap exchange construction has at least six pieces for **every real phase**, including boundary/degenerate phases. No phase sampling is used in this theorem.
- Two whole gaps cannot be sent simultaneously to two whole opposite-system gaps by one isometry, even with a connecting region, for any phase. This does not forbid routing parts of gaps to other material.
- Forced-region propagation theorem for four lattice translations plus one new isometry, allowing arbitrary redesigned Jordan cuts. Fourteen specific centered fifth motions are excluded by exact strict point witnesses. A further numerical search of 3,240 fifth motions, including translations and reflections, produced no survivor among the 3,143 evaluated successfully; 97 had geometry-library errors. No numerical rejection is treated as a proof.
- Nonfan graph classification for simple-root forests, together with an actual partial search of mixed graph pairs including two trivalent centers, one-sided fans, Y+chord and independent chords. The exact angular and length filters of Round 01 are extended to these graphs. 706 numerical least-squares starts were performed; none reached residual 1e-8. This is not an exhaustive nonfan search or nonexistence theorem.
- All 121 eligible single-pair merge combinations of the new six-piece witness fail exact congruence-multiset comparison, even with rematching and reflection.

| Pair | Pinned paper interval | Round 02 interval | Delta |
|---|---|---|---|
|3,6|4–5|4–5|nonfan search|
|4,6|4–5|4–5|nonfan search|
|4,8|4–5|4–5|no new dedicated search|
|4,12|5–6|5–6|no new dedicated search|
|6,12|5–6|5–6|six-piece upper endpoint now independently certified; continuous and inverse obstructions|

No new minimum is claimed. No Lean or independent referee verification has been done. The uniqueness conjecture for four pieces is not used.

## 1. Fixed inputs and boundary of this round

All five specified files retrieved at their fixed commits:
- [Construction R01](https://github.com/tara-sooo/math/blob/243e16892cafe718b020e0137c25a8ab66d861fe/research/regular-polygon-dissection-constructions/ROUND-01.md), blob 21f0e078c5efc05f915e520191a32f6d8cc3a266.
- [R01 exact verifier](https://github.com/tara-sooo/math/blob/243e16892cafe718b020e0137c25a8ab66d861fe/research/regular-polygon-dissection-constructions/verify-round01.mjs), blob 3ac1fb9b4833a3c7699bba86d0c05e8246b1ed79.
- [R01 results](https://github.com/tara-sooo/math/blob/243e16892cafe718b020e0137c25a8ab66d861fe/research/regular-polygon-dissection-constructions/verification-results.json), blob b54f36537625903f1f8f103e98e61daea3386444.
- [Bounds R06](https://github.com/tara-sooo/math/blob/6d00444a1a3aa0c7e34cccbf0986f82b4d549372/research/regular-polygon-dissection-bounds/ROUND-06.md), blob 8e8618cad8f4a1be60433e372690871c06f4aa2f.
- [Bounds R07](https://github.com/tara-sooo/math/blob/8769867cb1daee4105460faa9affc63826b51d0f/research/regular-polygon-dissection-bounds/ROUND-07.md), blob ad680a35bdc5583e046f34f97131885b039707bf.

R07 gives C16=C17 minus (3,10), conditional on the fixed paper results. Its W=2 octagon residual includes an adjacent-split-side disk/annulus all-preserving profile, not a full exclusion. This round does not assert that the graph search reaches that profile; a dedicated return-band-to-graph realization of it is deferred. The (3,6)/(4,6) searches use independent elementary physical necessary conditions, not unverified lower-bound pruning.

Reuse R01 oriented boundary-chain proof, exact geometry routines, fan-model angle matching and rational rank routines, analytic squared-distance Jacobian, and numerical LP screening. The old four-fan-vs-four-fan search is not repeated. Original R01 files and lower-bound branches are unchanged. No new external literature search in this round; the source distinction regarding Freese/Busschop remains unresolved as in R01. The Busschop alternate five-piece layout is not reconstructed.

## 2. Exact six-piece hexagon/dodecagon witness (UP612)

### 2.1 Coordinate field and parents

Use h=√3/2, b=1+h, d=2b=2+√3, L=√(2+4/√3), and t=L/d.
Then

    t² = -2+4√3/3,   3t⁴+12t²−4=0,   0<t<1,
    √3 = 3(t²+2)/4.

The field K=Q(t) has degree four: t² is irrational in Q(√3) and its quadratic norm is -4/3, so it cannot be a square in that real quadratic field. The positive t is uniquely isolated by the increasing quartic on (0,1). All coordinates, matrix entries and convex clipping intersections below are in K.

Let u=(0,d), v=(hd,b), s=−(u+v)/2, Λ=Zu+Zv.
The counterclockwise hexagon H has vertices

    H0=(2,t)
    H1=(1−ht,2h+t/2)
    H2=(−1−ht,2h−t/2)
    H3=−H0, H4=−H1, H5=−H2.

These are the usual regular hexagon of side L rotated by
(1/d)[[√3 L,−1],[1,√3 L]]. This is orthogonal because d²=3L²+1, and √3 L²/d=2. The regular dodecagon D has the following clockwise vertices, where e=h+1/2:

    (−1/2,b),(1/2,b),(e,e),(b,1/2),(b,−1/2),(e,−e),
    (1/2,−b),(−1/2,−b),(−e,−e),(−b,−1/2),(−b,1/2),(−e,e).

The target is T=D+s, not the centered D. Common area is 6+3√3. The exact verifier checks regularity, side squares and area.

### 2.2 Both periodic completed tilings

Let C=triangle(0,u,v). Define the gap triangles, taking the closed convex hull of the three displayed vertices:

    G_H = [ H1, u+H5, v+H3 ]
    G_D = [ (1/2,b), (e,b+1/2), (e,b−1/2) ].
    G'_H = u+v−G_H,   G'_D = u+v−G_D.

All four triangles are unit equilateral. For P=H or D, the exact verifier checks the following identity with disjoint interiors, using the oriented polygon boundary sum:

    C = (P ∩ C) ∪ ((P+u) ∩ C) ∪ ((P+v) ∩ C) ∪ G_P.

Each intersection is computed by exact convex half-plane clipping in K. The three sides of G_P are certified to lie respectively on edges of the three distinct neighboring polygons P, P+u, P+v. G_P lies in C. Both parent circumradii are strictly smaller than hd, the altitude of the lattice triangle. Any other lattice center λ=i u+j v has distance ≥hd from C: writing x=αu+βv, C is defined by α≥0, β≥0, α+β≤1. For any integer pair (i,j) not in {(0,0),(1,0),(0,1)}, at least one of the coordinate functions α,β,α+β differs by ≥1 from its range on C, and the corresponding perpendicular separation is at least hd. Thus no other copy of P meets C.

Central symmetry of P, and reflection of C through (u+v)/2 by a half-turn, give the complementary triangle cell with gap G'_P. Translations by Λ tile the plane with these two closed center cells, with disjoint interiors. The exact finite cell identities therefore give the entire completed periodic tilings; in particular all polygon copies and all gap triangles have disjoint interiors. No numerical area equality is needed for the periodic argument. Gap interiors are the connected open regions outside all closed polygon tiles: the boundary of every gap is contained in adjacent closed tiles.

### 2.3 Explicit six pieces and motions

Let λ_0=0, λ_1=v, λ_2=u, λ_3=u+v. For i=0,1,2,3 set

    P_i = H ∩ (D+s+λ_i),     f_i(x)=x−λ_i.

The P_i are convex nondegenerate polygons with respectively 5,8,8,5 true vertices. Their complete algebraic coordinates are in [6-12-data.json](6-12-data.json); the half-plane intersection expression above uniquely specifies them without rounded coordinates. For orientation, write A=hd/2 and B=b/2. Two explicit polygons, up to cyclic ordering and reversal, are

    P0 = [−H1, (−A,−B), (−A+1/2,−B),
          (−1/4,−B−1/2), (0,−b)]
    P3 = −P0.

P1 and P2 are central inverses and the exact clipping data specifies both. The approximate areas, in index order, are 0.7165063509461097, 4.448557158514987, 4.448557158514987, 0.7165063509461097. The remaining source pieces are

    P4=G_D+s,    P5=G'_D+s.

Their images are respectively

    Q4=G_H−u−v,    Q5=G'_H−u−v.

For each triangle, order both triples counterclockwise. If p and q are the first vertices and a,c their first unit edge vectors, put J(x,y)=(-y,x) and

    M = [c,Jc] [a,Ja]^T,     g(x)=Mx+q−Mp.

Then M^T M=I exactly; it sends all three vertices of the source triangle to the corresponding target vertices. (The formula uses only arithmetic in K.) Both triangle areas equal √3/4. All six images Q_i are defined by these isometries, Q_i=f_i(P_i) for the overlaps.

See [6-12.svg](6-12.svg), [6-12-data.json](6-12-data.json), [verify-round02.mjs](verify-round02.mjs) and [6-12-results.json](6-12-results.json). The full data stores each field element as four integer coefficients and one denominator, i.e. (c0+c1 t+c2 t²+c3 t³)/den, and records both parents, all pieces and both motion matrices and translations.

### 2.4 Exact proof of both covers

The exact verifier was actually executed during this round. It checks every piece boundary is simple with nonzero signed area, all motions orthogonal, and both boundary sums zero after collinear subdivision into elementary edges. Winding number of the oriented simple polygon equals the indicator of its interior off its boundary. The zero chain thus proves pointwise equality of the interior counts away from all finitely many edges. Open overlapping interiors or an interior outside the parent would contain a point off this edge set, a contradiction. Closure then gives exact closed covers. All six pieces are nondegenerate convex polygons, hence closed Jordan disks. The test also independently proves the two periodic triangle-cell identities in §2.2 in the same way. Thus d(6,12)≤6 with no reliance on the paper lower bound.

Arithmetic reuses R01's rational polynomial reduction and dyadic 64-bit root isolation; division for clipping is new. For a nonzero a(t), first form a(t)a(−t)=x+y t²; conjugating t²→−4−t² gives a rational nonzero norm. The inverse is a(−t)(x+y(−4−t²))/norm. All signs must be separated by the exact dyadic bracket (otherwise the program fails rather than using a float); exact zeros are coefficientwise. Floats are used only for approximate area reporting and SVG display.

The exact code additionally verifies no H edge direction is parallel to a D edge direction. This also follows from the displayed coordinates: each H edge direction has both quadratic and t-dependent parts; the nonparallel test checks every pair using the exact determinant.

### 2.5 One-merge screen

For the six-piece arrangement just proved, both source and target have 11 eligible one-pair Jordan unions. Apply the R01 cyclic/reversed-cyclic complete squared-vertex-distance multiset test after each independent pair of coarsenings. All 11×11=121 possibilities fail. Thus no one-pair coarsening of these two *fixed* arrangements yields five congruent pieces, even with arbitrary rematching. This is not a prohibition of different seams or piece motions.

## 3. Continuous phase theorem: whole-gap construction cannot shorten

This result goes beyond the discrete phase sampling of R01. It uses the fixed two periodic tilings of §2, but no particular phase.

**Theorem WG4.** Let s be an arbitrary real translation, and suppose every D-system gap triangle has either empty interior intersection with H or is wholly contained in H. Equivalently by Λ periodicity the same condition holds for every H tile and every shifted D-system gap. Then H has positive-area overlaps with at least four distinct D tiles. Under the analogous reciprocal condition the standard overlap-plus-whole-gap-exchange recipe needs at least six pieces. This includes all boundary phases and does not require any strict generic-position hypothesis.

Proof. Every D gap lies wholly in some H tile. Indeed, if its open interior meets the interior of any H tile, the hypothesis forces containment. If not, its open interior must be contained in the complement of the union of the closed H tiles: an interior point of the gap cannot belong even to a boundary point of an H tile, since that boundary is the closure of the tile interior. This complement is the disjoint union of open H gaps, by §2.2. Connectedness of the open D triangle puts it in one open H gap. Equality of triangle areas would then force equality of the two closed triangles, which is impossible since the two families of edge directions are nonparallel (verified exactly). This proves the claim. The H tile containing a D gap is unique since each gap has positive area and tile interiors are disjoint. The two orbits of D gap triangles under Λ consequently give exactly two distinct D gaps wholly inside a fixed H tile.

Every such D gap is bounded by three edges, each belonging to one of three distinct D tiles, at lattice centers of the corresponding elementary triangle. Since no H boundary line is parallel to any D gap edge, each of these three unit edges has a relative-interior point in int(H): the contained edge can meet finitely many H boundary lines only at finitely many points. The adjacent D tile has interior arbitrarily near that point. Hence all three neighboring D tiles overlap H in positive area.

Two distinct elementary lattice triangles do not have identical vertex triples. Thus the union of their two three-element neighbor sets has size at least four. H overlaps at least four D tiles, proving WG4. With reciprocal whole-gap containment the standard recipe assigns one piece per positive polygon overlap and one per each of the two gap triangles, hence at least 6. The half-period exact witness attains the bound. QED.

This is a continuous argument, not a finite grid or an approximation, and it does not rely on calculating a phase-cell decomposition. It resolves the requested question about three overlaps **in the whole-gap class** even on phase walls. It does not assert that three overlaps are impossible for arbitrary phases when gaps may be cut; at zero phase, for example, the aligned systems have radically different overlap counts and partial gaps. It does not prove that an arbitrary reassignment of material from different overlap cells cannot use five pieces.

### 3.1 Whole-gap double exchange obstruction

There is another phase-independent restriction on a particular five-piece idea. The centroids of G_D and G_H are both (u+v)/3, as follows immediately by summing the three coordinates. The complementary gaps have centroid 2(u+v)/3. Thus the difference of the centroids of any two distinct gaps within either system has coordinates in K0=Q(√3), independent of phase. It is nonzero.

Suppose one isometry sends two distinct complete D gaps respectively onto two complete H gaps, with an arbitrary connector allowed. Its orthogonal linear part M takes the nonzero centroid-difference vector w∈K0² to z∈K0². Because M is orthogonal, M Jw=±Jz; the basis [w,Jw] is invertible over K0, so M has entries in K0. All D gap edge vectors belong to K0². But one H gap edge vector, from H1 to u+H5, has first coordinate 2ht not in K0 (t has degree two over K0). Hence the inverse of M cannot send all H gap edge vectors to D gap edges, contradiction.

The hypothesis is whole-gap-to-whole-gap mapping of both gaps, not merely their inclusion in one moving piece. In particular a piece containing two gap fragments and some other material need not satisfy the hypothesis. The next section genuinely allows such rerouting.

## 4. Forced-region inverse design with four fixed translations and one free motion

### 4.1 General necessary condition (FPROP)

Consider two finite closed Jordan regions S,T. Suppose k−1 prescribed isometries f_i are such that the closed sets

    A_i=S∩f_i^−1(T),    B_i=f_i(A_i)

have pairwise disjoint interiors in each arrangement, and in the particular polygonal overlap model considered here each interior A_i is disjoint from all other A_j, and likewise B_i. Let U be the open part of S covered by none of the A_i, V the open part of T covered by none of the B_i. Any dissection using only those f_i and an additional isometry g has a fifth (more generally kth) moving piece E. Since U and g^−1(V) are open and cannot be supplied by the old motions,

    X0 = U ∪ g^−1(V) ⊂ int E.

A necessary containment is E⊂S∩g^−1(T). The following recursion uses *open* sets and strict overlap interiors:

    X_(j+1) = X_j
             ∪ ⋃_i g^−1 f_i(X_j∩int A_i)
             ∪ ⋃_i f_i^−1(g(X_j)∩int B_i).

Every X_j lies in int E. Proof: if x∈X_j∩int A_i, the point f_i(x) lies in int B_i and cannot be supplied by old motion f_i, because x∈int E. No other old motion can supply it since the B_j are disjoint from int B_i. Thus f_i(x)∈g(E), and by openness the indicated preimage lies in int E. Conversely y∈g(X_j)∩int B_i is in int g(E), so f_i^−1(y) cannot be in the old piece with motion f_i; no other old motion can take that point into T, because it lies in int A_i. Hence f_i^−1(y) belongs to E and openness again gives int E. The induction follows.

If a point in any X_j is strictly outside S or its g-image is strictly outside T, the tuple is impossible, independently of whether the unknown cuts are straight, curved, disconnected in preliminary cells, or of positive boundary area. We only need a finite forcing chain, not finite termination of the entire iterative refinement. The strict inequalities can be certified with algebraic arithmetic. This generalizes R01's exclusive-point screen from a single coverage obstruction to propagation of material that must be assigned to one particular motion.

In applying this to our half-period witness, the four A_i=P_i and B_i=Q_i have the required strict disjointness; the open triangles of P4,P5 and Q4,Q5 provide U,V, up to irrelevant boundary points. All points used in exact certificates start strictly inside one of these gaps. The propagation allows additional overlap material to be removed from all old translation pieces, and permits it to be incorporated into the fifth piece. It does not suppose the original six pieces are retained.

### 4.2 Fourteen exact exclusions

Use S=H, T=D+s as in §2; leave f_i=x−λ_i unchanged. Test g(x)=Mx+s, with the center of H mapped to the center of D+s. Let F=diag(−1,1). For each of the following seven rotation matrices R, test both R and RF:

    R0, R90, R180, R270, R60,
    [[4/5,−3/5],[3/5,4/5]],
    [[3/5,−4/5],[4/5,3/5]].

All 14 fail the exact FPROP test. The code uses initial gap points with strictly positive barycentric coefficients with denominator 20, then searches at most five forcing steps with exact strict half-plane membership. The actual witness lengths (R, RF) are respectively (1,3), (3,1), (1,3), (3,1), (2,3), (1,3), (2,3). The complete algebraic seeds, indices of all propagation steps and final escaping points are recorded in 6-12-data.json; the exact verifier reconstructs them and checks every step. These are proof certificates, not optimization residuals. Each excluded tuple has an open neighborhood of excluded fifth motions, since the forcing membership and terminal leakage tests are strict and involve finitely many continuous maps. No explicit radius is claimed.

This proves impossibility of those fourteen **specified** fifth motions together with the four fixed translations, even if all five piece shapes are redesigned arbitrarily. It leaves all other motion tuples open. There is no claim of general five-piece impossibility.

### 4.3 Numerical expansion of the fifth-motion search

Normalize the target center back to zero, so the four retained translation vectors are −s−λ_i and the candidate is g(x)=Mx+z. Sample 180 directions (2° spacing), both determinant signs, and nine translation vectors z∈{−0.3,0,0.3}². This gives 3,240 tuples. Implement the area version of the forced-region closure with polygon operations, maximum five steps, a 1e-9 coordinate precision grid for transformed sets and an area leakage tolerance of 1e-7. GEOS exceptions are explicitly classified as unknown, not rejected. The actual observed histogram:

| First detected positive leakage | Count |
|---|---:|
|initial forced region|744|
|one propagation step|1729|
|two steps|603|
|three steps|67|
|unresolved geometry-library errors|97|
|survived without detected leakage|0|

Thus 3,143 candidates had a numerical leakage and 97 were not evaluated successfully. These approximate numbers are not a theorem about any continuous parameter region, nor are numerical individual rejections exact certificates. The exact tests of §4.2 are separate. In particular the method did not produce a five-piece candidate. The computations provide a concrete first attempt to remove the whole-gap condition while retaining lattice translations. The nonlattice motions may have arbitrary orientation in the continuous problem; the finite sampled angles do not constrain it.

## 5. Nonfan cutting graph classification and actual search

### 5.1 Resource inventory

For a finite straight or piecewise-linear cut graph, include all distinct roots at the parent boundary, regard an internal degree-2 bend as a vertex if desired, and let E_c be the number of cut edges and I the number of internal vertices. Assuming the graph attached to the boundary gives a cellular partition into k disk faces (no extraneous graph components), Euler gives k−1=E_c−I. Hence

    2(k−1)=sum_root degree_cut(root)+sum_internal (degree_cut−2).

A degree-2 bend contributes zero; its number is not bounded by the resource. An original polygon tip split by a cut counts as a root, not an unsplit tip. Multiple cut edges ending at one root contribute their full degree. For k=4 the resource is 6.

For a forest of cut components with only simple boundary roots (each has one cut edge), no internal endpoints and degree-2 bends suppressed, let r be the number of roots and c the number of components. The tree identity yields r=2c+sum_internal(deg−2), so r=3+c and sum_internal(deg−2)=3−c. Consequently exactly four forest types:

| Symbol | c | r | internal branch inventory | cut edges without bends |
|---|---:|---:|---|---:|
| F |1|4|one degree-4 vertex|4|
| T |1|4|two degree-3 vertices joined by an edge|5|
| M |2|5|one degree-3 vertex and one separate chord|4|
| C |3|6|three noncrossing independent chords|3|

This classification includes arbitrary nonlinear geometry along each abstract edge, but the computation below uses straight edges and all incidence angles nonflat. It is **not** a classification of all possible 4-piece cut graphs. Cycles (e.g. three internal trivalent vertices joined in a triangle with three spokes), higher-degree coincident boundary roots, and other nonforest arrangements are not excluded. The general resource identity remains useful for planning these next cases.

For T, the four roots divide into two adjacent cyclic pairs (two pairings); for M the chord separates off an adjacent cyclic pair among the five roots (five choices); for C there are five noncrossing perfect matchings of the six cyclic roots (Catalan number). These are elementary combinatorial consequences of disjoint embedding of a forest in a disk. In the straight search a same-side chord is discarded as degenerate. For each endpoint pattern modulo parent rotations, insert chords and then the appropriate tree, generating four face boundary cycles. Root slots alternate between exact original vertices and open sides, with repeated open-side slots allowed. A given original tip can be a root at most once in this simple-root class.

If there are r simple roots of which t are polygon tips, the sum of piece true vertex counts in the nonflat model is n−t+2r+sum_internal(deg). Thus F,T,M,C give n+12−t, n+14−t, n+13−t, n+12−t respectively. This permits different graph types and different root counts across placements. The enumeration matches the entire per-piece counts, not just the global sum.

### 5.2 Strict necessary filters and realization

Hexagon side is 1. For a source triangle every side needs an open root since its side √6 exceeds the diameter 2 of the hexagon. For a source square no one piece contains opposite tips since the square diagonal exceeds 2. Every triangle squared tip chord is 6, and square squared tip chords are irrational (a² or 2a² with a²=3√3/2); the hexagon's squared tip chords are 1,3,4. Therefore a congruence of corresponding pieces cannot simultaneously match two distinct source tips to two distinct target tips. This exact chord filter is applied locally before global correspondence enumeration. Unsplit corner angles must match exactly; a matched split corner incidence must be strictly less than its total available physical angle if the other side is an unsplit angle.

Enumerate all bijections of the four pieces and all cyclic/reversed cyclic vertex correspondences of matching sizes after these filters. For each candidate:
- Each matched angle incidence is a bipartite edge between actual vertices on the two placements. Component demand sums must match; exact integral maximum flow with positive angle lower bounds and upper bound strictly below 360 degrees enforces positive angles and allows reflex incidences. (Degree-2 straight-angle degeneracies are deliberately not modeled.)
- Identify equal edge-length variables along cyclic/reversed matching, including shared internal edges in each placement. Side sums have rational coefficient matrix with RHS a on source rows and 1 on target rows. Since a is irrational, solve the two rational consistency systems by exact Fraction row reduction, using the R01 rank routine. This is the outer boundary length-compatibility screen; it is not a construction certificate.
- Float LP tests positive edge lengths, each at most 2 by target diameter. No conclusion depends on the numerical LP's rejection.
- In affine coordinate variables for all independent interior centers and ordered side fractions, equate every pairwise squared distance of corresponding vertices. The analytic quadratic Jacobian is used. Two random starts per model, seed 20261211, at most 60 evaluations, normalized by 4. This is unconstrained least squares followed by post-validation, not a globally feasible parameterization.
- Numerical post-validation checks all interior centers strictly inside the parent, boundary fractions in strict side order, all true turns nonzero, each piece simple with positive area and CCW order, both unions and sum of piece areas. Reflex/nonconvex pieces are allowed. A true candidate would need exact certification, not this floating test.

The angle-flow code reuses R01; length classes are extended from N+4 edges to arbitrary graph edge counts. This search uses physical boundary ownership and matching of exact polygon incidences; it does not explicitly realize the more general R06/R07 return-band holonomy or all added-cut types. The directed graph class is only a search restriction.

### 5.3 Measured partial search

Actual run commands (Python 3 with NumPy, SciPy, Shapely 2.x; use the pinned R01 fan modules in the same directory):

    OPENBLAS_NUM_THREADS=1 python nonfan.py 3 TT 80
    OPENBLAS_NUM_THREADS=1 python nonfan.py 3 TF 80
    OPENBLAS_NUM_THREADS=1 python nonfan.py 4 TT 80
    OPENBLAS_NUM_THREADS=1 python nonfan.py 4 FT 80
    OPENBLAS_NUM_THREADS=1 python nonfan.py 3 MC 80
    OPENBLAS_NUM_THREADS=1 python nonfan.py 4 CM 80

The first letter is the source graph, second the hexagon graph. The search deliberately stops after 80 models pass all filters (or, for MC/CM, before processing the 200001st locally admitted vertex correspondence). These caps bound exploratory computation, not mathematics. All six runs are partial; no exhaustive conclusion is drawn from them. Counts of the generated graph models retain rotationally equivalent template duplicates in symmetric cases and are not claimed to count inequivalent dissections.

| pair/type | generated graph models S,T | local candidates counted | angle component balance | exact length rank | angle flow | floating length LP | starts | valid geometries | best attained normalized max residual (valid) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|3,6 TT|4,310|203860|78888|4962|441|80|160|64|0.1013049440|
|3,6 TF|4,155|140956|37935|4134|1396|80|160|6|0.1167276338|
|4,6 TT|54,310|310686|88793|5508|238|80|160|70|0.0880820223|
|4,6 FT|27,310|74593|13026|1948|80|80|160|160|0.2110809538|
|3,6 MC|13,568|200001|37176|5629|253|33|66|0|—|
|4,6 CM|31,998|200001|9901|763|150|0|0|0|—|

Total 706 starts, 300 geometrically valid fits, zero residuals below 1e-8 even before geometric post-validation. The best residual is an attained value, **not** a global lower bound. The reported local counter includes the single unprocessed cap-triggering item in MC/CM. The exact filters are necessary for this nonflat straight graph class; the optimization has no completeness guarantee. No promising near-zero candidate was obtained; no algebraic recovery was attempted.

The 4,8 and 4,12 problems, other C16 pairs, graphs with bends, shared roots and cycles, and most graph pair combinations are not searched this round. No R07 residual is claimed eliminated by these partial calculations.

## 6. Artifacts and next directions

Reproducible files:
- [verify-round02.mjs](verify-round02.mjs), [6-12-data.json](6-12-data.json), [6-12-results.json](6-12-results.json), [6-12.svg](6-12.svg). Run `node verify-round02.mjs`; add `--write` to regenerate output data, results and drawing. The exact core was executed in the session, not merely drafted. It includes the exact fourteen forced-point certificates and merge test.
- [nonfan.py](nonfan.py), [inverse.py](inverse.py), [round02-search-results.json](round02-search-results.json). Run the commands in §5.3 and `python inverse.py`. Floating computations were executed with the R01 modules and local path adaptation; library versions and optimization numerics can change results. These scripts are not independent proof checkers.

The strongest remaining constructive routes are not higher-resolution whole-gap sampling: WG4 already rules that out completely. Instead:
1. Change the lattice direction/period or use multiple nonlattice motions in the 6,12 problem; the fixed four-translation plus one-motion route is substantially constrained, but not globally eliminated. FPROP can be generalized to forced ownership subsets when more than one free motion is allowed. For each candidate, derive actual inverse cells and verify Jordan covers. Never assume infinite orbit refinement terminates.
2. Expand the actual T/M/C graph pair search beyond capped traversal, prioritizing sparse external constraints with a feasible coordinate parameterization, then include at least one bend and cyclic central-cell graphs. This round's near-zero search did not reach a promising candidate; different motion sets and topology, not merely additional starts at the same fits, deserve priority.
3. Use the pinned R07 octagon adjacent-split-side W=2 profile to generate physical cuts and actual isometries, with reflections also considered. This link to the return-band structure is still a task, not an achieved result.

All outputs committed only to the construction branch; remote exact artifact readback compared with intended content. No branch merging, no modifications to lower-bound, Dudeney, equivalence or Lean branches, and no ChatGPT-Context writeback.
