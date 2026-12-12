# Curved versus polygonal dissections — independent research, Round 06

2026-12-12 JST. Forcing motions by the parents and separating the unrestricted minima.

## 0. Main result: the original conjecture is false

**THEOREM (TAG-FORCE + IET).** There exist two equal-area simple orthogonal polygons S*,T* with

    d_J(S*,T*) = 5,
    6 <= d_poly(S*,T*) <= 27.

The minima here are UNRESTRICTED: every individual Euclidean isometry, including arbitrary rotations and reflections, is allowed. Pieces in d_J are arbitrary closed Jordan disks; both placements are exact closed covers with pairwise disjoint ambient interiors. No boundary-area or regularity assumption is placed on alternative Jordan witnesses.

The construction begins with the exact line-simple IET example of Equivalence R5, then modifies BOTH parents by attaching fifteen small square markers on thin polygonal stems, three markers to each of the five original owners. An anisotropic scaling of the translation witness makes the total area away from the markers arbitrarily small. Generic positions distinguish all inter-marker distances except the corresponding pairs within a single original owner. Five or fewer arbitrary isometries must then account for three corresponding markers each. This forces their linear parts close to identity and their actions close to the prescribed translations. Position gaps exclude every wrong owner from each marker in both placements. The width of a full square forces the linear part to be exactly identity; its two-way extreme coordinate condition forces the translation to be exactly the prescribed one. The orthogonal tensor discrepancy is unchanged by the added translated stems and markers. Line-simple synchronization excludes every polygonal witness with those motions.

Thus the motion-group restriction in R5 is no longer an external restriction. It is forced by the modified parents and the piece-count budget. This is an actual strict inequality of the original minima, not merely a counterexample to preserving a chosen motion list.

The exact polygonal minimum of the modified parents is not determined (the stated upper bound is constructive). The original, undecorated R5 staircase pair is different: we do not establish its unrestricted minimum or a <=5 polygonal witness. We obtain a new lower bound of five for its relative-diagonal motion class via the independent FLAG/line-support invariant. For a further arithmetic specialization of the undecorated family, we also exclude five polygonal pieces when the actual linear parts preserve each of the two fixed coordinate axes as an unoriented direction. The latter includes translations, half-turns and reflections in axes parallel to the parent axes; it does not include arbitrary common rotations of the source or axis-swapping relative parts.

The arbitrary three-piece minimum equivalence remains open; the construction establishes a gap at Jordan minimum five, not three. Together with R1 the smallest possible Jordan minimum of an unrestricted counterexample is now in {3,4,5}.

Status: new paper proofs relative to the pinned IET existence and synchronization theorems. No Lean formalization or independent referee review. In particular this is a claimed counterexample with an explicit proof, not a claim of publication, literature priority or independent certification.

## 1. Fixed input and exact prerequisites

- [Equivalence R5](https://github.com/tara-sooo/math/blob/bb0237cf90f0851e7f57819173e2981d4b353743/research/curved-polygonal-dissection-equivalence/ROUND-05.md), blob c4790b4aa18fd58e2ddd0ebc26bf31498c85fc50, §§5–7: TENSOR-SYNC, LINE-SIMPLE, exact recursively selected IET-GROUP-OBSTRUCTION, STAIR-12. We use its actual special parameter instance, not a genericity assumption about arbitrary four-interval exchanges.
- [Equivalence R4](https://github.com/tara-sooo/math/blob/9d270cfc3f8321799c6e8c54b9d2ae79b5a7d592/research/curved-polygonal-dissection-equivalence/ROUND-04.md), §§2–5: three-reflection and three-translation results, SECTOR-EXCHANGE, IET-REALIZATION.
- [Independent classification R1](https://github.com/tara-sooo/math/blob/f14b2ae5295f915b4f29c973644774e912ccdb9a/research/regular-polygon-dissection-independent/ROUND-01.md), §§1.1–1.2,5: finite straight-carrier selection, signed direction-endpoint FLAG, signed line-support length measure. We adapt the last measure to diagonal signs in §5; no regular-polygon or original-polygonality hypothesis is used there.
- [Equivalence R1](https://github.com/tara-sooo/math/blob/ef369e075b06c29bd6dd6d85f8bf5deb18d1d974/research/curved-polygonal-dissection-equivalence/FINITE-SYNCHRONIZATION-AND-TWO-PIECES.md), Theorem A (two-piece equality), finite graph topology and synchronization. [Equivalence R3](https://github.com/tara-sooo/math/blob/2da30c520d956e31d411f758fd6ab38996644b2c/research/curved-polygonal-dissection-equivalence/ROUND-03.md), DISK-3 and TWO-MOTION.

These are pinned paper premises, not a new comprehensive audit. No new external literature theorem is invoked. For the main theorem the R5 input can equivalently be stated in the following short form, so the new geometric proof is completely separate from its dynamical construction.

There exist positive length vectors w,b in R^4 with sums 1, each having four rationally independent entries, and an increasing homeomorphism h of [0,1] such that:

    Omega = [ 0  1  0  1
             -1  0  0  1
              0  0  0  1
             -1 -1 -1  0 ],
    d = Omega w, e = Omega b.

The intervals of widths w_1,...,w_4 in order 1,2,3,4 are translated by d_j to intervals of the same widths in order 4,2,1,3, and the function Y(x)=1+h(x) satisfies Y(x+d_j)=Y(x)+e_j on the jth interval (with the corresponding one-sided closed-arc extension at endpoints). Also

    w^T Omega b=0,
    det[(q^T w,q^T b),(q'^T w,q'^T b)] != 0

for every pair of rationally independent q,q' in Q^4. The last condition is R5 AVOID(ii); its exact recursively chosen limiting vectors are supplied by R5 §6.2, with the homeomorphism in §6.1. The matrix Omega is unimodular and skew, and its rows are nonzero and distinct. Hence d_1,...,d_4 are all nonzero and pairwise distinct (by rational independence of w). Write d_0=e_0=0.

The parent S=[0,1] x [0,4] and T=the closed histogram with column widths w_j in target order and heights 4+e_j have the five Jordan owners A_0 (below Y), A_j (cap above Y in source interval j) and motions by v_j=(d_j,e_j), j=0,...,4. Heights are in [3,5]. Both covers are exact closed covers with disjoint ambient interiors, each cap and A_0 a Jordan disk. The group Lambda generated by v_1,...,v_4 is line-simple: Lambda intersect any one-dimensional real linear subspace is discrete. The tensor discrepancy is nonzero:

    D(T)-D(S)=sum_j w_j tensor e_j != 0 in R tensor_Q R.

The tensor formula follows by orthogonal additivity; its nonzero property uses the rational independence of w_j and e!=0. The line-simple property follows since Lambda is the image of Z^4 by q -> (q^T w,q^T b) (Omega unimodular) and AVOID(ii) prohibits two rationally independent lattice vectors from having collinear images. A subgroup of Z^4 on any such line has rank at most one and hence is cyclic or zero. These are the only arithmetic properties needed for the main construction.

The branch head at start was exactly bb0237cf90f0851e7f57819173e2981d4b353743.

## 2. Orthogonal tensor obstruction under decoration

We recall the precise finite-synchronization argument to ensure that it remains applicable after changing the parents.

For a finite oriented closed polygonal vertex list p_i=(x_i,y_i), including subdivisions, put

    D#(p) = (1/2) sum_i (x_i tensor y_(i+1) - x_(i+1) tensor y_i).

This belongs to R tensor_Q R. It is invariant under any common translation (the extra terms telescope); reversing the list negates it. Subdividing a horizontal or vertical edge leaves it unchanged, by bilinearity and telescoping. It need NOT be invariant under oblique subdivision. For an orthogonal simple polygon P define D(P) using its counterclockwise boundary; this is unambiguous. In particular a rectangle of width a and height b has D=a tensor b. When finitely many orthogonal polygons exactly partition another orthogonal polygon, the D values add: refine all straight contacts at their finitely many endpoints and cancel opposite orientations along internal edges. This does not require the pieces to have any specific number of sides.

Let Lambda be a finitely generated translation subgroup line-simple in every oblique direction. Suppose two orthogonal parents have an arbitrary finite polygonal translation witness with all relative translations in Lambda. For each oblique edge direction, collect its finitely many maximal straight carriers in the intrinsic polygons and seed them with their endpoints and physical junction/vertex marks from both placements. Propagate marked occurrences through both placements on carriers of the same direction. Each reached point in intrinsic coordinates is in one of finitely many seed cosets modulo Lambda. On a bounded carrier, points in one such coset differ by a vector in Lambda intersect the carrier's direction line. Thus there are finitely many (line-discreteness is a property of the actual finitely generated subgroup, not its rational span). Refine all carriers at the propagated points. All overlapping oblique segments now match as whole subsegments in both placements. Refine horizontal and vertical segments separately at either placement as needed, without changing D#. The sum of intrinsic D# values is invariant under translation, and in either placement the interior subsegments cancel. Hence D of the two orthogonal parents must be equal. This is R5's TENSOR-SYNC and LINE-SIMPLE argument; it works for arbitrary finite polygonal pieces, including nonconvex ones.

A nonsingular real diagonal scaling (x,y)->(x,epsilon*y), epsilon>0, of the R5 witness still gives a Jordan translation witness. The translation group becomes

    Lambda_epsilon = diag(1,epsilon) Lambda,

which remains line-simple since inverse linear images of real lines are lines and the scaling is a homeomorphism. The scaled parents S_epsilon,T_epsilon remain orthogonal. Their area is 4 epsilon and their tensor discrepancy is

    Delta_epsilon = sum_j w_j tensor (epsilon e_j) != 0.

Multiplication by epsilon in the second real factor is an invertible Q-linear map, so the nonzero property is preserved. In particular the anisotropic scaling need not be a Euclidean similarity; we are applying it to a translation dissection and conjugating translations, not claiming it preserves general isometries.

We will add to each scaled parent the same finite collection of orthogonal polygons up to the five prescribed translations. They will meet the base parent only in boundary attachment segments and one another not at all. Consequently by orthogonal additivity their contributions to D cancel between the two parents. The final parents will still have tensor discrepancy Delta_epsilon and therefore no finite polygonal translation witness with all relative motions in Lambda_epsilon. The essential new work is to force ALL motions of a small arbitrary-isometry witness to be those translations.

## 3. TAG-FORCE: exact geometric forcing of the five motions

### 3.1 Construction of distinct center configurations

Let the set of marker labels be

    M = {(i,a): i=0,...,4, a=1,2,3}.

The group label i is the original owner; the three labels a will be used to control arbitrary isometries. Let p_alpha=(X_alpha,Y_alpha), alpha=(i,a), be fifteen centers, chosen in the following nonempty open rectangles:

- For i=1,...,4, X_alpha is strictly inside the original source interval of cap i and 2<Y_alpha<3.
- For i=0, 0<X_alpha<1 and -3<Y_alpha<-2.

At vertical scale epsilon=0, an auxiliary limiting configuration of target centers is

    q_alpha^0 = p_alpha+(d_i,0).

The limit is only used to choose strict margins; no degenerate parent is a witness. At positive scale put

    v_i^epsilon=(d_i,epsilon e_i),
    q_alpha^epsilon = p_alpha+v_i^epsilon.

Both center x-coordinates are strictly inside the appropriate source and target strip (for i=0 they are in (0,1)). Choose the centers to satisfy the following finite genericity conditions.

(G1) All fifteen source x-coordinates are distinct, and all fifteen target x-coordinates X_alpha+d_i are distinct. Within each group its three source centers are noncollinear.

(G2) For every pair of distinct source labels alpha,beta and distinct target labels gamma,delta, equality

    |p_alpha-p_beta| = |q_gamma^0-q_delta^0|

is permitted only if {alpha,beta}={gamma,delta} and the two labels belong to the SAME group. Those permitted equalities indeed hold.

(G3) For every label alpha in group i, every group j!=i, and every label beta in group l,

    X_alpha+d_j != X_beta+d_l,
    X_alpha+d_i-d_j != X_beta.

These are wrong-motion horizontal exclusion conditions, in the forward and inverse directions respectively.

**Existence of all conditions simultaneously.** Work on the open product of the fifteen rectangles, with thirty independent real variables. Every forbidden equality is the zero set of a nonzero polynomial. The x-coordinate and noncollinearity requirements are immediate. For the squared-distance comparison in G2 with different unordered pairs, some variable occurs quadratically on only one side; with the same unordered pair in different groups, its difference is a nonconstant affine polynomial because the horizontal displacements of those groups differ. For G3 with distinct labels alpha,beta there are independent x variables; with the same label, the forbidden equality would say d_j=d_i, which is false. A nonzero real polynomial has zero set of empty interior (e.g. induct on the number of variables using the univariate root property). Finitely many such zero sets cannot cover a nonempty open product. This proves existence, and rational center coordinates can be chosen because the simultaneous strict inequalities define a nonempty open subset. All conditions concern finitely many actual distances, not an orbit approximation.

There is consequently a positive margin for every forbidden comparison in G2 and every x-gap in G1/G3, and for the distance from every center x-coordinate to the endpoints of its permitted interval. The three-center affine frames in G1 are nonsingular. Fix one such center tuple once and for all.

### 3.2 Uniform control from three markers

For r>0 let K_alpha be the closed axis-aligned square with center p_alpha and side 2r, and K'_alpha=K_alpha+v_i^epsilon. Thus K'_alpha has center q_alpha^epsilon. We will choose r small before choosing epsilon.

The following elementary bound will be used for all fifteen markers and all arbitrary plane isometries. If a plane isometry g(x)=Ax+t geometrically matches the three corresponding squares of group i, meaning

    g(K_(i,a)) intersect K'_(i,a) != empty for a=1,2,3,

then

    |g(p_(i,a))-q_(i,a)^epsilon| <= 2 sqrt(2) r.

Indeed a point in either square is at distance at most sqrt(2)r from its center, and g preserves distances. Subtract the estimate for a=1 from the other two to obtain

    |(A-I)(p_(i,a)-p_(i,1))| <= 4 sqrt(2)r, a=2,3.

The two fixed difference vectors form a basis. Hence for a finite constant C, depending only on the center tuple and a fixed large bounded disk containing the construction and its translates by all v_i^epsilon for 0<=epsilon<=1/10, we have

    ||A-I|| <= C r,
    |g(x)-(x+v_i^epsilon)| <= C r,
    |g^(-1)(y)-(y-v_i^epsilon)| <= C r                 (NEAR)

for x,y in that disk. The inverse bound follows from applying the forward bound to y-v_i^epsilon and preserving distance; use a sufficiently large fixed disk for the forward estimates. Increase C if needed to cover all five groups. Crucially C is independent of r, epsilon, and g. This holds for all plane isometries, not just rotations or translations.

### 3.3 Attach squares on thin vertical stems

Choose r>0 sufficiently small that the following strict properties hold; the availability is guaranteed by the positive margins in §3.1 and finite C in §3.2.

- The horizontal footprints [X_alpha-r,X_alpha+r] of all source markers are disjoint, and their target footprints are disjoint; each lies strictly in its required strip.
- Both center configurations at epsilon=0 have pairwise center distances much greater than the diameter 2 sqrt(2)r. Every forbidden distance comparison in G2 has absolute difference greater than 8 sqrt(2)r.
- Cr<1/4. The neighborhoods of radius (C+3)r about the correctly translated centers and their source inverses miss all other horizontal footprints. For every wrong motion j!=i the neighborhoods of that radius about p_alpha+(d_j,0) and p_alpha+(d_i-d_j,0) miss ALL target and source horizontal footprints respectively. All these neighborhoods are away from the base line y=0. The x-claims follow from G1/G3; the y-claims follow from |Y_alpha|>2 and choosing r small.

Then choose epsilon>0 sufficiently small, in particular below 1/10, so all the preceding distance margins needed below persist with q_alpha^epsilon instead of q_alpha^0: forbidden distance differences remain strictly greater than 4 sqrt(2)r, and distinct-center separation on both sides is greater than 4 sqrt(2)r. The x-gaps are unchanged. All center neighborhoods and wrong-motion neighborhoods remain vertically separated from the base parents, whose heights are at most 5 epsilon. Require also

    4 epsilon < (4r^2)/10.

After fixing epsilon, choose a common stem half-width a with 0<a<r, small enough that the sum of the areas of the fifteen source stems is less than (4r^2)/10. Their lengths are bounded by a fixed constant, e.g. 4, and their widths are 2a, so this is possible.

For group i>=1 attach to K_alpha the closed vertical rectangular stem of half-width a, centered at X_alpha, from the top line y=4 epsilon of the source cap i up to the bottom edge y=Y_alpha-r of the square. For group i=0 attach the stem from the square's top edge y=Y_alpha+r up to the source bottom line y=0. Both kinds have positive lengths. Let E_alpha be the union of the square and its stem. It is a nondegenerate closed orthogonal Jordan polygon, meeting the base parent along a single segment of length 2a, and otherwise outside it. The target attachment is E'_alpha=E_alpha+v_i^epsilon. For i>=1 its stem begins on the top of the corresponding target cap at height epsilon(4+e_i), with x in the interior of its translated interval; for i=0 it is unchanged and extends below the bottom line. The entire stem stays in the same horizontal footprint as its square. Distinct attachments are disjoint in EACH placement by G1 and the footprint choices.

Define

    S* = S_epsilon union all E_alpha,
    T* = T_epsilon union all E'_alpha.

These are simple orthogonal polygons: replace each disjoint base attachment segment by the outer boundary arc of its attached orthogonal polygon. The new arcs are simple, mutually disjoint, and meet the retained boundary only at their endpoints. The same argument shows that adding the three attachments of group i to the corresponding scaled Jordan owner yields another closed Jordan disk. The motions v_i^epsilon send these five augmented owners to the five augmented target owners. Hence exact closed covers with disjoint interiors hold in both placements. Their parent areas are equal (the base areas agree and all attachments occur in translated pairs), and

    d_J(S*,T*) <= 5.

This is an explicit finite construction using the fixed IET parameters. Center positions and all three small positive dimensions r,epsilon,a can be chosen rational by the strict inequalities. If a single computable specification rather than existential choices is desired, enumerate rational center tuples and certify the finitely many strict comparisons by increasing precision using the computable R5 length-vector approximation; the genericity proof guarantees termination of dovetailed search. Then choose rational r,epsilon,a by successive strict-margin tests. No exact decimal approximation to the limiting IET parameters is needed. The proof holds for every tuple meeting the indicated conditions.

Let K be the union of the fifteen source squares and K' the union of the fifteen target squares. They are disjoint squares of equal area 4r^2. The area away from them, in either parent, satisfies

    |S* minus K| = |T* minus K'| = E < (4r^2)/5.        (SMALL)

The equality and strict bound follow from area of the base 4 epsilon, the sum of stem areas, and their intersections only along straight boundaries. All sets in this area calculation are measurable. This small-area condition can be achieved despite the line-simple group obstruction because the IET base was vertically scaled BEFORE attaching the markers. The independent horizontal displacements d_i and the chosen center positions remain unchanged by that scaling.

### 3.4 No motion can geometrically match more than three markers

Let g be ANY plane isometry. Say it matches source label alpha to target label beta if

    g(K_alpha) intersect K'_beta != empty.

This is only a geometric intersection criterion; it does not require g to be used on all of K_alpha or even on its intersecting point. It is intentionally weaker than actual piece ownership.

One source square cannot match two distinct target squares under g: their centers are separated by more than 4 sqrt(2)r, whereas points of intersection would give a center distance at most 4 sqrt(2)r (two distances at most sqrt(2)r to target centers, plus the source diameter 2 sqrt(2)r). The same applies to two source squares and one target square by using g^(-1). Thus the match relation for one g is a partial injection.

If two distinct source labels alpha,beta are matched to gamma,delta, their center distances differ by at most 4 sqrt(2)r, since each transformed source center is within 2 sqrt(2)r of the corresponding target center. All forbidden comparisons have strictly larger difference by the scale choice. Thus G2 forces {alpha,beta}={gamma,delta} and alpha,beta in one group. In particular all source labels matched by g belong to a single group as soon as there are at least two, and there are at most three. If there are three, they are all three labels of a group, and each is matched to its identical target label: the unordered-pair condition for all three pairs makes the injection the identity (intersect the two pairs sharing a specified label). This is why three, rather than two, markers per group are used.

### 3.5 Five pieces force one motion per group

**Lemma 3.1.** In ANY Jordan witness of S*,T* with k<=5 pieces, one has k=5, and after relabeling the five actual motions g_i each matches all three corresponding squares of group i.

Proof. Fix a source square K_alpha. If none of the k actual motions geometrically matches it to any target square, then every point of K_alpha belongs to some source owner whose image lies in T* minus K'. Therefore

    K_alpha subset union_(j=1)^k g_j^(-1)(T* minus K').

By measure subadditivity and isometry invariance, |K_alpha|<=kE<=5E<4r^2, contradiction. This argument does NOT require piece boundaries to be null or piece areas to add; it uses an ordinary finite union bound on measurable ambient sets. Hence each of the fifteen source labels has at least one match by the actual motions.

By §3.4, each of the k motions matches at most three source labels. Covering fifteen labels with k<=5 forces k=5, every motion matches exactly three, and their matched label sets are disjoint. Each such set is a full group and each match corresponding. Relabel owners by that group. QED.

Consequently (NEAR) holds for every actual motion of any witness with at most five pieces, including orientation-reversing candidates. No assumption of translation-only motions or of the original contact graph has been made.

### 3.6 All of each marker is forced to its intended owner

Let such a witness have closed source owners P_i and actual motions g_i, now labeled as in Lemma 3.1.

**Lemma 3.2.** For every label alpha in group i,

    K_alpha subset P_i,    K'_alpha subset g_i(P_i).

Proof. For j!=i, the whole square g_j(K_alpha) is contained in a neighborhood of radius (C+sqrt(2))r about p_alpha+v_j^epsilon by (NEAR). The wrong-motion exclusions G3 and the scale choice make this neighborhood miss every target attachment's horizontal footprint, and it is vertically away from the base T_epsilon. Hence g_j(K_alpha) is disjoint from T*. Since g_j(P_j) is a subset of T*, no point of K_alpha can belong to P_j. Exact cover forces K_alpha subset P_i.

Similarly g_j^(-1)(K'_alpha) lies within (C+sqrt(2))r of p_alpha+v_i^epsilon-v_j^epsilon, whose horizontal coordinate is X_alpha+d_i-d_j. The inverse exclusions in G3 and vertical separation make this neighborhood disjoint from S*. Thus K'_alpha has no point in g_j(P_j) for j!=i. Exact target cover forces K'_alpha subset g_i(P_i). QED.

The proof covers the FULL closed squares, not just large fractions or interior points. This removes a potentially fatal gap in an area-only forcing argument: area could give approximate alignment, but would not alone make a real-valued tensor obstruction survive an arbitrary small perturbation of motions.

### 3.7 Full square width and extreme coordinates give exact translations

**Theorem 3.3 (TAG-FORCE).** Every witness of S*,T* with at most five Jordan pieces uses exactly five pieces and, after relabeling, the actual motions are precisely the translations by v_0^epsilon,...,v_4^epsilon.

Proof. Lemma 3.1 supplies the count and (NEAR). Fix one square K_alpha of group i. By Lemma 3.2 its entire g_i-image is in T*. By (NEAR) this image lies near q_alpha^epsilon, misses all other attachment footprints and is vertically away from the base. Thus it is contained in its own attachment E'_alpha, which is contained in the vertical strip of width 2r centered at X_alpha+d_i. Likewise g_i^(-1)(K'_alpha) is contained in E_alpha. These containments use only isolation in the fixed parent, not the unknown shape of P_i.

Write g_i(x)=A_i x+t_i. The bound ||A_i-I||<1/4 excludes orientation-reversing matrices (a plane orthogonal matrix of determinant -1 has eigenvalue -1), and excludes a non-small rotation. Thus A_i is rotation by angle phi with |phi|<pi/2. The horizontal width of the rotated square of side 2r is

    2r (|cos(phi)|+|sin(phi)|).

For 0<|phi|<pi/2 this exceeds 2r. Since g_i(K_alpha) fits in the strip of width 2r, phi=0 and A_i=I. Its horizontal width is now exactly 2r and it fits the strip, so t_(i,x)=d_i.

For i>=1, the maximum y-coordinate of E_alpha is Y_alpha+r, exactly the square's maximum; that of E'_alpha is Y_alpha+r+epsilon e_i. The containment g_i(K_alpha) subset E'_alpha gives t_(i,y)<=epsilon e_i. The containment g_i^(-1)(K'_alpha) subset E_alpha gives the reverse inequality. Thus t_(i,y)=epsilon e_i.

For i=0 use the MINIMUM y-coordinate instead: it is Y_alpha-r both for the square and its downward attachment. The same two containments give t_(0,y)>=0 and <=0. The x component is already d_0=0. Hence all g_i are exactly the prescribed translations. QED.

No small perturbation of these translations, no rotation through a nonzero arbitrarily small angle, and no reflection is permitted in a witness of count <=5. Notice the exactness of the argument: approximate congruence from three landmarks was only used to isolate their ownership and support strips; full square width and two-way containment are exact real inequalities.

## 4. Separation of the unrestricted minima

**Theorem 4.1.** The two simple orthogonal polygons S*,T* constructed in §3 satisfy

    d_J(S*,T*)=5 < d_poly(S*,T*),    d_poly(S*,T*)<=27.

Proof. The five augmented IET owners give d_J<=5. Lemma 3.1 excludes every witness with fewer than five pieces, with arbitrary motions and arbitrary Jordan boundaries. Hence d_J=5.

If a polygonal witness with at most five pieces existed, it would also be a Jordan witness, so Theorem 3.3 would force the five actual translations to be v_i^epsilon. Their group is Lambda_epsilon, line-simple by §2. The new parents' tensor difference is

    D(T*)-D(S*)
      = D(T_epsilon)-D(S_epsilon)
        + sum_alpha (D(E'_alpha)-D(E_alpha))
      = Delta_epsilon != 0.

The attachment terms vanish by translation invariance and orthogonal additivity. In contrast, §2's finite synchronization and cancellation argument would give D(T*)=D(S*) for any polygonal witness using that group. This is a contradiction, so d_poly>=6. This reasoning excludes arbitrary new piece shapes, different contact structures, changed piece areas, and all arbitrary individual Euclidean isometries at that count: they were included in the geometric forcing theorem. It is not necessary to preserve the old curved interfaces.

For finiteness and an explicit upper bound, R5 STAIR-12 gives a polygonal translation witness between the scaled base parents with at most 12 pieces: their column heights are epsilon(4+e_j) in [3epsilon,5epsilon], their width sum is 1, and their areas agree. The height ratio conditions of that theorem remain valid at scale epsilon. Treat each entire attachment E_alpha (square AND stem) as a separate polygonal Jordan piece, translated by its old v_i^epsilon to E'_alpha. The base and attachments meet only in their boundaries, so these 15 additional pieces give exact closed covers with disjoint interiors, of count at most 12+15=27. QED.

**Scope and novelty relative to the pins.** The strict gap is in the original unrestricted model. The fixed-group counterexample alone in R5 did not prove it: motions outside Lambda were not excluded there. The new forcing is what closes that gap for the MODIFIED parents. This theorem does not say the undecorated staircase has different unrestricted minima, nor that a prescribed group can be forced for arbitrary parent geometry. The ability to thin the IET translation witness anisotropically and attach stems along the outer top/bottom of its five owners is used essentially in the construction.

The fifteen attachments may be made very thin at the stems, but they are genuine positive-width Jordan polygons. Every marker is a full square of positive area. There are no zero-area connecting paths, pinches, holes, overlaps of piece interiors, or disconnected owners in the constructed five-piece witness. The small-area argument for arbitrary competing Jordan witnesses deliberately avoids any null-boundary-area hypothesis.

The same forcing pattern is an all-count construction principle for a translation witness with N distinct horizontal displacements and N owners having separate accessible vertical stems in both placements: take three markers per owner, make the base and stems have total area less than one marker area divided by N, impose G1–G3 for those N groups, and use the same count and exactness proof. If its orthogonal tensor discrepancy and line-simple group are nonzero/incompatible, this produces d_J=N<d_poly. The present theorem supplies a proved base at N=5, so no separate existence hypothesis remains for the counterexample. We make no claim that an arbitrary Jordan translation witness can be thinned and decorated in this way.

## 5. The original undecorated IET pair: FLAG and dimension forcing

This section is independent of the geometric forcing just proved. It answers part of the user's question about the ORIGINAL R5 pair and explains how FLAG and TENSOR-SYNC are complementary.

### 5.1 A support-line invariant for diagonal signs

Let one motion be used to normalize the SOURCE by applying that motion to all its pieces and parent, leaving the target unchanged. Write the normalized motions as

    g_i(x,y) = (s_i x+t_(i,x), r_i y+t_(i,y)),
    s_i,r_i in {+1,-1},  g_1=id.

We consider this class only when the relative linear parts in the target's fixed coordinate axes are diagonal signs (no axis swapping). The normalized source parent may be arbitrarily rotated relative to the target. Define rational projection spaces

    U_x = span_Q{t_(i,x): i>=2},
    U_y = span_Q{t_(i,y): i>=2}.

Both dimensions are at most k-1. For a real rational subspace U, use the formal vector space over R on cosets R/U with relation [-z]=-[z]. Equality of two individual symbols [z]=[w] holds iff z-w in U: a nonzero orbit of the involution has a basis representative with two distinct signs, and the zero coset alone gives symbol zero since U is a rational subspace.

For a positively oriented parent boundary assign a vertical directed segment of signed y-length ell at x coordinate x the value ell [x] in this quotient for U_x. Similarly for a horizontal directed segment of signed x-length at y use its length times [y] for U_y. These signed support measures, separately for the two directions, agree between the parents in any such Jordan witness. Proof: select the finite straight carriers of Independent R1 §1.1, including every exterior segment. In each placement refine at the finite physical endpoints and junction marks. Shared selected straight segments cancel with opposite orientations. Under a normalized g_i the vertical signed length is multiplied by r_i det(A_i)=s_i (the determinant factor accounts for reorienting the piece boundary counterclockwise). Its support symbol is multiplied by s_i because x maps to s_i x+t_(i,x). Hence their product is invariant. Horizontal case is the same with r_i. The proof works also for just translations or relative half-turns; adjoining the sign relation only weakens the invariant in those subclasses. Arbitrary nonstraight boundaries do not need to be integrated.

### 5.2 Four-dimensional projection requirement for the old R5 pair

**Theorem 5.1.** For the original undecorated R5 histogram T and rectangle S, any Jordan witness with relative linear parts as in §5.1 satisfies

    span_Q{w_j} subset U_x,   span_Q{b_j} subset U_y.

Thus at least five pieces are necessary in that class. In particular its translation-only Jordan minimum is exactly five. The bound also applies if all relative linear parts are ±I after normalization, regardless of whether the normalized rectangle shares the target axes.

Proof. Put W=span_Q{w_1,...,w_4}, B=span_Q{b_1,...,b_4}. Both have dimension 4. The target column heights h_j=4+e_j have rational coefficient matrix Omega+4 J in the b basis, where J is the all-ones matrix. Its determinant is 1, so the four h_j are a Q basis of B. Also

    h_3-h_4=e_3-e_4=1.

The latter follows immediately from the third and fourth rows of Omega and sum b_j=1. This identity is special to the fixed target order and is useful here.

Let x_j^L,x_j^R be the target left/right coordinates of column j, with adjacent columns in order 4,2,1,3. Its signed vertical line measure is

    sum_j h_j ([x_j^R]-[x_j^L])                       (V).

This follows by cancellation of the column interfaces; it does not depend on grouping equal step heights. The normalized source is congruent to the 1-by-4 rectangle. If its axes are not parallel to the target axes, it has no vertical or horizontal segments, so the corresponding measure is zero. If its axes are shared, it is an axis-aligned rectangle, of rational width p and height q with {p,q}={1,4}; its vertical measure is q([x_s^R]-[x_s^L]). Express q=q(h_3-h_4). Compare coefficients of the rationally independent h_j in the equality of the two finite formal measures (each basis symbol coefficient is a rational combination of h_j). Summing the four resulting symbol equalities telescopes the target side to [1]-[0] and the source side to zero (q and -q cancel). This is also true in the nonparallel case. Therefore 1 in U_x. In the shared-axis case p is rational, so [x_s^R]=[x_s^L], and the source vertical measure is now zero in either case. Each coefficient equality in (V) now gives [x_j^R]=[x_j^L], so every w_j in U_x.

For the horizontal support measure the target is

    sum_j w_j ([0]-[h_j]).                            (H)

The source measure is zero in the nonparallel case; in the shared-axis case it is p([y_s^bottom]-[y_s^top]) with p=p sum_j w_j. Independence of w_j and comparison of coefficients in (H) makes all [h_j] equal, regardless of the source symbol. In particular h_3-h_4=1 in U_y. In the shared-axis case q rational, hence the source symbol difference vanishes. It is already zero in the nonparallel case. Comparing coefficients again gives [h_j]=[0] for every j, so all h_j in U_y. They span B. This proves the assertion and the count. QED.

At count exactly five, both projection spaces MUST equal W and B respectively. This is a restriction on every admissible motion tuple in the specified class, not just the original four IET translations. For translation/half-turn-only relative parts the rational span of the two-dimensional translation vectors has dimension at most 4, so both projections are injective and that span is a graph of a rational-linear isomorphism between W and B. For general diagonal signs the additive group needed for the actual affine words can be larger (it is contained in the product of the two integer projection modules); do not incorrectly assume its rank is four.

### 5.3 A new arithmetic specialization: separation even without tags in the axis-aligned diagonal class

The fixed R5 pair satisfies AVOID(ii) for the SAME two rational vectors q,q' in its two coordinate factors. To rule out arbitrary new motion graphs in §5.2, a stronger avoidance is useful. We prove a new specialization of the SAME IET family, not an assertion that the exact R5 recursive choice automatically has this additional property:

    w^T C b != 0 for every C in Mat_4(Q) not in Q Omega,
    w^T Omega b=0.                                     (FULL-AVOID)

This implies rational independence of both length vectors (use rank-one C), and R5 AVOID (the relevant nonzero rank-two alternating C is not proportional to rank-four Omega). It also implies the following stronger direction property:

    If v,v' are rationally independent vectors in W x B
    on the SAME oblique real line, then det(v,v') != 0.

Equivalently no such independent collinear pair exists. Indeed write v=(q^T w,r^T b), v'=(q'^T w,r'^T b). On an oblique line nonzero vectors have both coordinates nonzero. If their x coefficients q,q' are rationally dependent, then by collinearity their full vectors are rationally dependent. Otherwise q,q' are independent, as are r,r'. Their determinant has coefficient C=q r'^T-q' r^T, a nonzero matrix of rank two. This violates FULL-AVOID if the determinant vanishes. Horizontal and vertical lines, by contrast, can contain nondiscrete modules; we only need oblique synchronization.

**Proof of existence of FULL-AVOID.** Use exactly the induction matrices and convergence construction in R5 §§6.1–6.2, with three matrices per avoidance step instead of two. Write

    A(m,n) = [ 0   0   1   1
               m-1 m   0   0
               n   n   n-1 n
               1   1   1   1 ].

They have determinant one and A^T Omega A=-Omega. R5's induction and nested tower argument applies to any sequence of its stated positive large parameters with the two tracked normalized columns converging to distinct positive limits. Track w from column e_3 and b from column e_2. To justify each new avoidance, consider all products Q=A(m,n)A(m',n')A(m'',n''). The outer products (Q e_3)(Q e_2)^T lie in the fifteen-dimensional rational hyperplane orthogonal to Omega under entrywise pairing. They span the whole hyperplane: the following certificate uses the triples of pairs in the listed order. For each triple flatten that outer product in row-major order, delete coordinate 14 (zero-based indexing), and make it a row of a 15x15 matrix. Its determinant is 4053888, as checked by exact integer arithmetic below.

    22 22 22
    22 22 23
    22 22 32
    22 22 33
    22 23 22
    22 23 23
    22 23 32
    22 23 33
    22 32 22
    22 32 23
    22 32 32
    22 32 33
    22 33 22
    23 22 22
    23 22 23

Here 23 means (m,n)=(2,3), etc. Thus for any previous prefix P, the avoidance polynomial

    (P Q e_3)^T C (P Q e_2)

is nonzero as a polynomial in the six parameters if C not in Q Omega. Otherwise P^T C P would annihilate the whole hyperplane and belong to Q Omega; P invertible and P^T Omega P=±Omega would imply C in Q Omega, contradiction.

Enumerate all integer matrices not proportional to Omega (rational matrices reduce to them by clearing denominators). At each step require this polynomial nonzero and preserve the prior tested nonvanishings by the rational shrinking error budgets of R5. The integer choices of the three consecutive matrices, with arbitrarily small change of the two normalized tracked columns and with the same growth inequalities as R5, are Zariski dense: for each fixed previous prefix choose n sufficiently large, then m sufficiently large depending on n, so both tracked columns move as little as required; repeat for the next two pairs. The nested univariate infinite-root argument of R5 works in six variables. Thus the nonzero polynomial can be avoided at arbitrarily small cost in column distance. Use the same summable budgets (divide a step budget among the three matrices) and rational continuity radii as in R5 §6.2. They keep the limits distinct and preserve every tested nonvanishing. Positivity and the exact IET conjugacy follow from the same nested cone and tower argument of R5 §6.1. The identity w^T Omega b=0 holds at each prefix by P^T Omega P=±Omega and e_3^T Omega e_2=0, and passes to the limit. This proves FULL-AVOID by an exact recursive choice, not a probabilistic assertion. The resulting positive w,b give the same five-piece IET geometry. QED.

**Theorem 5.2.** For this new undecorated specialization, no polygonal dissection with at most five pieces is possible if all actual linear parts preserve BOTH fixed coordinate-axis directions individually (diagonal signs in the common parent axes). In this class the Jordan minimum is five and the polygonal minimum at least six.

Proof. Normalize the source by one motion; the source is still an axis-aligned rectangle and the relative parts diagonal signs. Theorem 5.1 excludes fewer than five and at count five forces U_x=W,U_y=B. Let Lambda_box be the product of the integer spans of the finitely many x and y translation components of the normalized motions. It is a finitely generated subgroup of W x B, invariant under all diagonal signs. By FULL-AVOID, its intersection with every oblique line has rational rank at most one and hence is discrete. The group of actual relative isometries acts with linear parts in the four-element diagonal sign group and translation parts in Lambda_box.

The proof of finite synchronization in §2 extends to this group for oblique directions: propagate each seed only on carriers whose directions belong to its finite orbit under the sign group. Each reached point lies in one of finitely many cosets A x+Lambda_box (one for each seed and each diagonal sign A). On any bounded oblique carrier each such coset is finite, by its line-discrete intersection property. Thus all oblique subdivisions can be synchronized; axis subdivisions need not be synchronized. For each piece the D# of its counterclockwise list is invariant under diagonal signs and translation: the sign product is det(A), canceled by the reversal of orientation when det(A)=-1. Therefore the same finite segment cancellation gives D(S_normalized)=D(T). The original source is axis-aligned and its normalizing motion is diagonal signs plus translation, so D(S_normalized)=D(S). But the tensor discrepancy sum w_j tensor e_j is nonzero by FULL-AVOID's rational independence. Contradiction. The five Jordan pieces use translations and are allowed. QED.

The axis-alignment qualification in this theorem matters. A merely relative-diagonal motion family with an arbitrary common rotation of the source still has the lower bound of Theorem 5.1, but if the normalized source is oblique its exterior subdivisions can change D#, so the last tensor cancellation does not by itself prove Theorem 5.2 there. Nor is an axis-swapping linear group covered by this proof. Neither qualification is imposed on the unrestricted decorated counterexample of Theorem 4.1.

### 5.4 Relation among the invariants

- Independent FLAG compares endpoints tagged by direction, in an orbit quotient; it survives arbitrary Jordan boundaries through a finite selection of straight carriers and is additive under any subdivision. Its signed support-line length companion used in Theorem 5.1 forces rational projection dimensions without assuming polygonal pieces.
- D# is a two-coordinate tensor quantity of a chosen polygonal boundary subdivision. It is NOT a valuation on arbitrary unsynchronized polygon cuts. The additional finite straight synchronization (or just oblique synchronization) makes it an invariant between orthogonal parents. It is stronger than ordinary area here and is broken by the IET Jordan witness.
- For the original R5 family the projection invariant alone gives a five-piece lower bound for the relative-diagonal class. FULL-AVOID, group oblique-discreteness and D# combine to give the restricted strict gap in a new specialization.
- For the main theorem the marker construction supplies what neither invariant alone previously supplied: absolute motions of every small-count witness are forced, even when those witnesses may use arbitrary reflections or rotations. This is a geometric, not an algebraic-dimension, mechanism. It works with the ORIGINAL R5 parameter instance, without FULL-AVOID.

## 6. Three pieces and remaining tasks

The general three-piece threshold remains open. The present counterexample does not use, and does not contradict, DISK-3, TWO-MOTION, THREE-REFLECT or THREE-TRANSLATE. It has five distinct translations. R1 proves equality through two pieces. Thus there is now a definite finite target for the least counterexample count: it is 3,4 or 5.

CONE-REMOVE, RADIUS-BUDGET and MATERIAL-IET of R5 remain useful for arbitrary three-piece Jordan witnesses; no new universal classification of their legal partial isometries is proved here. The marker proof uses only the actual count and the parent area away from markers, so it does not bound the number of residual components or interval-exchange branches in general. In particular the existence of a rectifiable non-uniquely ergodic material exchange is not ruled out for all three-owner systems with rotations by this proof.

One natural next question is whether the R4 three-rotation SECTOR-EXCHANGE can be modified so that geometric motion forcing is compatible with an obstruction surviving the parent modification. The present argument is NOT automatically applicable to it: an anisotropic thinning need not preserve rotational motions, and attaching external markers may break the fixed-motion angular support and irrational exchange identity used in its no-polygon proof. No claim of a three-piece gap is made on that basis. A valid promotion would need a new robust invariant or a geometric construction in which the old obstruction survives the attachments. Likewise four-piece noncircular realizability with an obstruction robust to decorations is a distinct target.

For the original undecorated R5 staircase, the new rigorous results are Theorem 5.1 and the conditional arithmetic specialization of Theorem 5.2; the unrestricted d_J and d_poly of that undecorated pair are still unknown (the inherited bounds 2<=d_J<=5 and d_J<=d_poly<=12 hold). We did not find a <=5 polygonal construction or an all-motion exclusion for those unchanged parents. For the modified parents the unrestricted separation itself IS settled, although the exact polygonal count 6,...,27 is not.

The main construction imposes no external restriction on isometries, so proving the gap does not depend on the regular-polygon four-piece classification, on a finite-linear-part assumption, or on any specific local holonomy graph. The parents are general orthogonal simple polygons with narrow polygonal appendages. The more restrictive question for convex parents or for distinct regular polygons is not resolved by this construction.

## 7. Reproducible algebra checks and proof status

The following exact symbolic arithmetic checks were executed during this round (SymPy; zero-based matrix indexing). They verify the small matrix identities used above and the fifteen-dimensional certificate; no sampling of limiting IET parameters or numerical evidence for the marker inequalities substitutes for their analytic existence proof.

    import sympy as s
    O=s.Matrix([[0,1,0,1],[-1,0,0,1],[0,0,0,1],[-1,-1,-1,0]])
    def A(m,n):
        return s.Matrix([[0,0,1,1],[m-1,m,0,0],
                         [n,n,n-1,n],[1,1,1,1]])
    m,n=s.symbols('m n')
    assert O.det()==1
    assert s.simplify(A(m,n).det())==1
    assert s.simplify(A(m,n).T*O*A(m,n))==-O
    M=O+4*s.ones(4)
    assert M.det()==1
    assert list(M[2,:]-M[3,:])==[1,1,1,1]
    assert list(4*s.ones(1,4)*M.inv())==[0,0,4,-4]
    triples=[
      (22,22,22),(22,22,23),(22,22,32),(22,22,33),
      (22,23,22),(22,23,23),(22,23,32),(22,23,33),
      (22,32,22),(22,32,23),(22,32,32),(22,32,33),
      (22,33,22),(23,22,22),(23,22,23)]
    rows=[]
    for triple in triples:
        Q=s.eye(4)
        for z in triple: Q=Q*A(z//10,z%10)
        row=[Q[i,2]*Q[j,1] for i in range(4) for j in range(4)]
        assert sum(row[4*i+j]*O[i,j]
                   for i in range(4) for j in range(4))==0
        rows.append([row[j] for j in range(16) if j!=14])
    assert s.Matrix(rows).det()==4053888

All main geometric claims are proved by strict finite margins, elementary distance and area bounds, exact closed-cover arguments, and the square width identity. The tensor obstruction is exact, not a continuity argument. Arbitrary competing Jordan pieces need not be rectifiable and their boundaries need not have zero area. The group forcing proof uses only subadditivity, so even positive-area boundaries cause no exception.

The counterexample depends on the R5 IET existence and line-simple arithmetic avoidance results as pinned. Their stated properties were re-read and their relevant finite matrix identities checked; no independent reconstruction of the entire prior tower proof, Lean certification, external referee audit or exhaustive literature-priority search is claimed. The strongest new conclusion is an unrestricted minimum separation, not just an improvement in a fixed-motion criterion. The only branch modification is addition of ROUND-06.md; previous rounds, other research branches and Context remain read-only.
