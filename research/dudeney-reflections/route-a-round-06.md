# Route A — round 6: short tree obstruction and regular-polygon generalizations

2026-12-03 JST. Continue research/dudeney-reflections-a from bf157035bd7d183e99c4a660e52381512dbefe93. Independent mathematical proofs and exact arithmetic reductions; not Lean checked. The external complete triangle-square lower bound is a benchmark, not a premise of any result below.

## Inputs, scope, and independence

Assignment: round-06-synthesis.md at 5f72b14d6830a9c74d3da456682cc034fbe5871b, tara-sooo/math. Actual read of the pinned A19–A22 note (route-a-round-05.md at bf157035bd7d183e99c4a660e52381512dbefe93), first-round F1–F4 (F-round1.md at c1234a36aac1367c8f3e234751876c47e3e0ea09), and D22 (D-round-05.md at 57b92d2e3cd348c8bba54a49c2a448c307f6075d). Relevant prior internal results: A1/A4 (route-a-round-01.md at d630d12c32388abfd3f3ff0b891ece289ca64f68); B2 (B/round-01-finite-graphs.md at 79f966fe42acc91be7f24c758d918c9e95c4931f); D1 (D-independent-audit.md at 9310bab4f3ea60180c29f91ab98ece187c6e5096); C13/F10 (C-round-03.md at 7786ee14dcf4a598bfa995a4220368495cd82260 and F-round3.md at 274266c3acd8eb6dd58926305d5ace66a6a92439); F13 audit (F-round4.md at 63af48a684d28c4c6b332dddded2ff400a95c8d2). All paths relative to research/dudeney-reflections/. The field theorem C13/F10 is an independent INTERNAL dependency for A23's finite nonidentity rotation case; no reliance on external forcing search or theorem. We do not rely on C28/D25 (half-turn) or F14 (identity) as premises, although the synthesis reports those independent branch results.

The assignment reports external release v1.0.0, https://github.com/kanicoro0/triangle-square-dissection/releases/tag/v1.0.0, theorem InteriorConnectedTheorem.equalArea. No independent source inspection, replay, import or external-lemma verification in this round. The external report motivates shorter proof and generalization only. No external-informed mathematical result is claimed here. No novelty/priority claim: independence from this particular external proof is not a literature novelty determination.

Model for all independent results: finite nonempty regular closed polygonal pieces covering each convex target, pairwise disjoint interiors, each piece with connected interior and connected complement, matched by arbitrary plane isometries, including reversing. This is the polygonal-disk scope derived by F2 (finite local sectors, Jordan separation, each material boundary a simple polygon). All proofs allow arbitrary finite ordinary bends and partial side overlaps unless a specific flat-free hypothesis is stated. F2's argument uses finite piece count, not three; repeat it for k pieces. In particular a piece has exactly one local sector at each of its boundary points, and its boundary is one simple cycle. Do not apply these resource bounds to pieces with holes, point pinches, or disconnected interiors without a replacement graph proof. Exact OMA/Lean target bridge remains E's task.

## A23. Main independent triangle result: close the flat-free q_S one-b residual by a tree cut

**Theorem.** In an actual common three-piece dissection of the side-2 triangle T and equal-area square S of side a=3^(1/4), suppose T has three noncorner roots, F_T=0, and a true-corner VD component Y is a tree with exactly the three uncut T corners as leaves, sole degree-three vertex q a nonflat interior triple in S, and no S target corner in Y. If Y contains a T boundary root, no such dissection exists. In particular this closes A22.1–2's flat-free mixed-length infinite-order residual, BOTH arm orders, without the parameter inequalities or a case search. The proof derives the local full-side length hypotheses, permits a split S corner OUTSIDE Y and permits a T boundary fork. No dependence on the external complete proof.

### A23.1. A reusable angle-tree cut lemma

Use pi units for true material angles (flat pi sectors omitted). Orient each VD link from placement P to placement S. A true material corner of angle alpha*pi, 0<alpha<2, alpha!=1, has flow f=1-alpha. At a physical vertex in P its divergence is d_true - sum(alpha); at a vertex in S the negative thereof. For a regular n-gon target corner with r inward cut rays the unsigned weight is r+2/n; for a noncorner boundary root it is r; for an interior vertex of d cut rays it is d-2, even with a flat sector omitted. Ordinary bends have zero weight. Every connected component sums to zero. A bridge flow equals, up to sign, the sum of the weights on one side of its deletion. In particular, if a component is a tree and contains no target corners other than square corners, all its weights are half-integers, and every bridge flow is a nonzero half-integer strictly between -1 and 1. Thus every true material angle in it is pi/2 or 3pi/2. A component tree with only square corners cannot contain a split square corner, a nonflat interior triple, or a boundary fork of three true sectors: their respective angle sums are pi/2, 2pi and pi, inconsistent with the indicated positive odd half-integer multiples of pi. More generally any interior nonflat vertex in such a tree has either two true sectors (ordinary) or four right sectors; at a flat only two right true sectors are possible; noncorner roots have exactly two true right sectors. In a three-owner dissection the degree-four possibility is absent. If a nontrivial tree has NO target corners, all weights are integers, and a bridge flow would have to be zero or have magnitude >=1, impossible. These are actual necessary angle conditions; no field theorem needed for this lemma.

### A23.2. Exact physical counts, not assumed local flag matching

Normalize as F1–F3: h=sqrt(3), D=sqrt(2)a<2, three T corners distinct owners, no piece contains opposite S corners. T B_T=3, one root per side, I_T<=1, no flat. F3 gives
    B_S+F_S=2+2(C_T-C_S).
The q angle parity along the Y arms (A4, angles only) forces q reflex, with angles 60,60,240. Thus I_S>=1+C_S+F_S and B_S+F_S<=3-C_S by Euler. If C_T=1 then C_S=1 (C_S=0 would give 4>3), and I_S=2 implies B_S=2, F_S=0 by F2. If C_T=0 and C_S=1, B_S+F_S=0 contradicts I_S=2 and B_S=2. If both C's zero, B_S+F_S=2 and F_S>=1 would again force I_S=2,B_S=2, impossible. Hence B_S=2, F_S=0 in all cases.

Weight balance on Y is 2-1+d_T-d_S=0, where d_X counts degree-two divides in Y. Since Y contains a T root, d_T>=1, and d_S<=2, we get d_T=1,d_S=2. Both S noncorner roots are simple and in Y. T's sole Y root is simple, called r0. The other two T roots are r1,r2, outside Y. The remaining T resource is either a nonflat interior triple p or one additional cut ray at one of r1,r2 (a boundary fork). The remaining S resource is either a second nonflat interior triple p' outside Y, with all S corners unsplit, or one valence-one cut at a square corner outside Y (the only S interior triple is then q). These are exact Euler possibilities; no reliance on whether p or p' is convex or reflex.

No flats on either placement means all maximal material sides match fully at interior shared sides, and the full ED has only exterior terminals. Both Y S roots cannot lie on the same square side: if they did, the middle terminal would have both endpoints in Y, giving precisely THREE YY terminals (the two T halves at r0 and that middle S segment). Every other T/S exterior terminal has an endpoint outside Y. Full ED pairs terminal occurrences with the same unordered pair of VD component colors, so the number of YY terminals is even. Contradiction. Thus the two S roots are on distinct sides, and each divides an entire side of length a. The T root divides a side of length b=2. This derives the actual A4 local flag and complement conditions in this family; no assumption of full exterior side sharing in the original problem. In particular this argument is shorter than the previous boundary-owner proof for distinct rooted S sides.

### A23.3. The remaining T roots must be joined by one actual paired endpoint trace

Precisely two YY terminals remain: the two T exterior segments adjacent to r0. They pair, of length 1 each. The common endpoint bijection cannot swap clockwise roles, because that would give a nonempty nonbacktracking r0-to-r0 walk in the tree Y (A1). Since the path is T-to-T, its material-link count is even, so its linear transport is reversing. Outward normal transport at the endpoints sends the same triangle-side normal n to -n; hence the ordered transport H_* is the reflection with axis parallel to that side. Same determinant signs for all pieces are impossible.

Normalize mixed signs to I,R,M. If R has finite nonidentity order then H_*=R^j M, forcing a rational-angle reflection axis for M. Thus K=Q(h, entries R,M) is a subfield of a finite real cyclotomic field. It admits an embedding sending h to -h. Audited internal C13/F10 implies h is a sum of two squares in K, contradiction. This use includes R=-I, without needing the separate fifth-round half-turn theorem. For R=I or R of infinite order, the preserving subgroup <R> does not contain -I.

Now use A4's three leaf-to-leaf flag tracks, obtained by pairing across actual shared rays, with one complement b at r0 and two complements a at the S roots. The two simultaneous endpoint traces of the length-1 paired path go from the adjacent T corner leaves X,Ycorner to r0, using its two distinct material corner occurrences there. They concatenate at its collinear b-complement into the unique path X to Ycorner in the tree. It is one doubled flag track, with sole complement b and all remaining operations full equal-side steps. Indeed at all other visited divides the ED crossing follows the full shared arm, not a collinear complement. No arbitrary independent choice of endpoint roles.

Let B pair the six T leaf flags across the triangle's three side sums b, and H be the flag-track matching. Since H contains the doubled pair for the side XYcorner, H union B is either three doubled pairs or a doubled pair plus a four-cycle. In the former case the other two tracks each have endpoint sum b. With just two a-complements available, a track with an odd number of them would have endpoint sum a!=b. Thus both complements lie on one track, and the other is an unbroken full T-to-T path between the two boundary segments of a single T side. Its opposite clockwise leaf roles force preserving transport and its normal relation forces -I. This is absent from <R>.

In the four-cycle case, if one a-complement occurs on each crossed track their two endpoint sums total 2a, whereas the two remaining T side sums total 2b. Impossible. Thus both a-complements are on one crossed track and the other crossed track is an unbroken full ED path between flags on the two distinct remaining T sides. The other simultaneous endpoint trace of this path necessarily joins r1 and r2, regardless of its length, signs, or owner word. This is the essential incidence, and no further scalar/angle-order constraints from A22.2 are needed.

### A23.4. Component weight + leaf/branch parity forces a forbidden tree

Let V be the VD component containing both r1 and r2 from A23.3. It is disjoint from Y. All exceptional vertices outside Y are exactly the two T roots, the extra T junction if interior, the S corners, and the second S interior triple if present. There are no other exceptional weights or degrees; ordinary-only cycles allowed.

Case S has second nonflat interior triple p' (all four S corners unsplit).
- If T has a boundary fork, that fork is one of r1,r2. Their combined weight is +3 (in pi units). Without p' in V, at least six S leaves would be required for balance, impossible. With p' the net positive weight is +2, forcing all four S leaves. V contains exactly two degree-three vertices (the fork and p') and four degree-one vertices. Its connected graph degree identity gives cycle rank zero, so it is a tree.
- If T has nonflat interior triple p, put x=1 if p in V, y=1 if p' in V, otherwise 0. The weight gives s=4+2x-2y, where s is the number of S corner leaves in V. The case (x,y)=(1,0) would give six leaves. The case (0,1) gives two leaves with exactly one degree-three vertex, impossible by parity of the number of odd-degree vertices in a finite multigraph. The case (0,0) gives four leaves with max degree two, impossible in a connected graph. Thus x=y=1, all four leaves, two degree-three vertices, cycle rank zero.

In either case V is a tree containing only square target corners, and contains a nonflat triple or fork. A23.1 excludes it.

Case S has exactly one split corner (two true sectors), other three unsplit; no second S interior triple. The split corner has weight -3/2, degree two; other three each weight -1/2, degree one.
- T fork case: V already contains all positive exceptional weights +3, so all S corners must be in V. It has one degree-three vertex and three leaves, hence is a tree.
- T interior triple case: if p were outside V, its component would have positive weight +1 and no other positive exceptional vertices. It cannot contain the split S corner (weight magnitude >1), so must contain exactly two unsplit S corners to balance. It would then have two leaves and just one degree-three vertex, violating odd-degree parity. Therefore p is in V. Again all S corners in V, one degree-three vertex, three leaves, tree.

These trees contain the split S corner and contradict A23.1. Every case is excluded. Arbitrarily many ordinary bends and ordinary-only cycles outside V do not affect the proof. We never assumed all angles throughout the dissection rational. We only forced a local tree, whose every angle is a right/reflex-right angle. This is why neither field computation for the infinite-order branch nor affine-word enumeration is necessary.

Corollary: with B_T=3 and F_T=0, the entire q_S tree family with exactly three T leaves and no S corner in Y is excluded. If there is no T root in Y, the count in A23.2 still gives B_S=2,F_S=0, and the weight gives one S divide in Y. Both S noncorner roots must be on distinct sides: if on the same side, the complementary long boundary arc contains all four S corners; at most one additional root is possible by I_S>=1 and Euler, and only if it is a corner or an extra ray at one of the two roots. With no additional corner root the long arc has one owner containing all corners; with one split corner it is two arcs containing together five corner incidences (split counted twice), exceeding the two-per-owner bound even allowing repeated owners. Thus local A4 applies (single a complement). Use A12.2+A18/F10 to exclude that all-a case. The new mixed-length proof above does not use A22's inequalities, square-side direction orbit, or the external release. This corollary does not cover a T flat, B_T=4, or a split S corner IN Y.

## A24. General corner charge, affine orbit and Euler resources for regular n-gons

**Theorem (arbitrary k polygonal disks).** Let P be a regular n-gon, S a square, with a finite common dissection of k pieces in the stated model. In the true-corner VD graph, for any connected component with t physical P target corners and s physical S target corners,
    2t/n-s/2 is integral,
    equivalently 4t+n s = 0 mod 2n.                          (A24.1)
In particular for odd n all n corners of P are in one component Y, and every component contains an even number of S corners. They are also in a single orbit of the actual relative affine group. This includes split corners, not only uncut material corners.

Proof: at a boundary vertex with r inward cut rays the true degree is r+1, and at a target corner the true angle sum is the entire target angle, independent of splitting; at interior graph vertices a flat pi sector is the only possible omitted sector, and changes the degree and angle sum by the same unit. The divergence formula A23.1 gives the unsigned weights r+2/n at P corners, r+1/2 at S corners, r at other boundary roots, d-2 at interior vertices with d incident cut rays, and zero at ordinary bends. Equal weight in the two placements in any component gives (A24.1). For odd n, n divides 4t, hence divides t; t is between 0 and n. Then s even. For even n keep the full congruence (not just n|4t). At every material corner link its two points differ by one actual piece isometry after normalizing one to identity; switching between incident material corners at a physical vertex changes no point. A VD walk is therefore a word in actual relative affine maps and their inverses. Thus connected P corners are in one orbit. No bounded word length or discrete translation lattice assumption.

Define resource R=2(k-1). In either placement X, let r_v be inward cut valence at any boundary root (including a target corner), and for interior nonordinary vertices let d_v>=3 be its cut degree. Euler on the finite connected full boundary arrangement with k bounded faces gives
    R = sum_boundary r_v + I_X,   I_X=sum_interior(d_v-2).
This is the correct general high-valence identity: I_X is excess, NOT number of junctions. F2 proof extends because each piece is a simple polygonal disk and the local sectors have distinct owners, so d_v<=k and r_v<=k-1. Write J_X=#all boundary roots, B_X=#noncorner roots, C_X=#interior vertices with every sector convex, F_X=#interior vertices with a flat sector. There is at most one flat sector or reflex sector at any d>=3 vertex. Consequently F_X<=I_X, and the total convex-minus-reflex true material corner count is
    cc_X = n_X + R + B_X + 2 C_X + F_X.                     (A24.2)
At an interior vertex the contribution is d if all convex, d-2 if one reflex, d-1 if one flat; at an ordinary bend zero; at a boundary root r+1 convex sectors. This proves (A24.2) for arbitrary k, including valence four or higher. The invariant cc_P=cc_S therefore gives
    B_P-B_S+2(C_P-C_S)+F_P-F_S = 4-n.
Do not replace I_X by C+R_reflex+F at high valence.

For each placement with k>=2, J_X>=2. Otherwise the connected open boundary (with at most one exceptional point removed) belongs to one piece, hence that closed piece contains the entire target boundary. Its connected complement then cannot contain an interior point of a different piece and the exterior of the target (Jordan separation). Thus I_X<=R-2 and F=F_P+F_S<=2R-4. This bound uses connected complement; without it a boundary-owning annulus would not be excluded.

### A24.1. Exact corner-component charge/cycle identity

For a connected component Z, let E_X(Z) be the sum of the INTEGER resources r_v at boundary roots and d_v-2 at interior nonordinary vertices of placement X lying in Z; omit the fractional target-corner charges. Then 0<=E_X(Z)<=R. Let B_Z,F_Z count noncorner roots and flat vertices in Z across both placements, and beta_Z be its ordinary finite multigraph cycle rank (loops and parallel edges count with multiplicity). At each physical vertex, d_true-2 equals its integer resource minus 1 if a boundary root or target corner, minus 1 if an interior flat; an unsplit target corner also contributes -1. More precisely subtract once for each physical target corner (including a corner root), once for each noncorner boundary root, and once for each flat. Sum degrees minus two:
    2 beta_Z-2=E_P(Z)+E_S(Z)-t-s-B_Z-F_Z.                 (A24.3)
Alongside the component balance
    E_P(Z)+2t/n=E_S(Z)+s/2,
this is a new exact resource constraint retaining cycles, not merely the modular congruence.

For odd n, t=n in the unique component Y, s in {0,2,4}. Put p=E_P(Y); then
    E_S(Y)=p+2-s/2,
    B_Y+F_Y+2 beta_Y=2p+4-n-3s/2,                         (A24.4)
    0<=p<=R-2+s/2.
Therefore
    n+s/2+B_Y+F_Y+2 beta_Y <= 4(k-1).                      (A24.5)
In particular EVERY such common dissection for odd n has
    k >= 1+ceil(n/4).
This is independent of reflection, equal-area side ratio, and material angle rationality. For n=5 it gives >=3 pieces; for n=9 >=4; for odd n>=17 no <=5-piece dissection. No claim of sharpness or known minimum for n=5. A24.3 is also useful for even n with the actual t,s congruence, but the all-n component step cannot be inferred.

### A24.2. Diameter ownership and finite exceptional budgets for n>=5

Scale square side to 1 (area 1). P circumradius satisfies rho²=2/(n sin(2pi/n)). For n>=5, n sin(2pi/n)>=5 sin(2pi/5)>4, by monotonicity of sin x/x on (0,pi) and sin72deg>sin60deg=sqrt(3)/2>4/5. Hence diam(P)<=2rho<sqrt(2). This excludes opposite S corners in any one piece, independent of its shape or orientation. A piece contains at most two S corners, which if two must be adjacent. Therefore the total S corner-sector incidence count obeys
    4+sum_{S corner roots} r_v <= 2k.
The two boundary arcs meeting a split S corner belong to distinct owners by the local one-sector property. For J_S>=2 there are J_S cyclic open arcs between boundary roots, each with one owner and at most two S corners in its closure. Summing over these arcs counts every unsplit S corner once and every split S corner twice. If c is the number of split S physical corners,
    4+c <= 2 J_S,
and in particular J_S=2 forces c=0, even if either root has more than one inward ray. These are actual necessary packing constraints. For n=5, diam(P)<sqrt2 is sufficient; it is NOT true that pentagon corners must have distinct owners, unlike the side-2 triangle case. No such restriction imposed.

The full ED construction (A1/F3) generalizes to the stated simple-polygon pieces: one link per intrinsic maximal material side, exterior terminals and virtual long-side terminals, elementary internal nodes of degree 1 or 2 depending on which incident material sides are full. Each elementary interval has at most two owners on its two sides, even at higher-valence endpoints. Each virtual terminal charged to some interior flat on its side; each internal degree-one terminal charged to one of the at most two elementary segments along the line of a flat; at most F virtual and 2F genuine partial terminals. Boundary elementary edges are maximal material sides after removing straight ordinary subdivisions. Therefore
    L_ED <= n+4+B_P+B_S+3F
         <= n+4+2R+2F.
L_ED is even by the path/cycle degree identity. For any fixed ell>diam(Piece)/2 where a common uniform piece diameter upper bound D_* is used (e.g. min of target diameters), A7.1/A19.1 also generalizes: at most F length-ell partial-sharing terminal occurrences, since two disjoint short intervals of this length cannot fit in one long maximal side, and if the long itself has this length all its shorts are smaller. This is a resource bound, not a length equality or actual mate existence theorem.

Suppress ordinary degree-two bends in VD, retaining all target corners, noncorner roots, interior vertices of d>=3, and any other marked nodes if a later proof needs them. With just the unmarked exceptional nodes, there are at most n+4+2R=n+4k retained vertices in both placements (B_X+number of interior junctions<=R). At a placement with n_X target corners the sum of retained true degrees is
    n_X+B_X+R+2(number of interior junctions)-F_X
    <= n_X+3R-2,
using B_X<=R-I_X, number of junctions<=I_X<=R-2. Thus there are at most floor((n+6R)/2) compressed paths incident to exceptional vertices, because the total retained degree is even, and loops count twice. Pure ordinary VD cycles can be unbounded and have not been erased from actual owner/angle equations. The same warning applies to pure ED cycles and actual ordered affine words. These are finite exceptional-data bounds, not a finite enumeration of all physical partitions.

### A24.3. Explicit n=5 and k<=5 count signatures

For pentagon-square let p=E_P(Y), q=E_S(Y), s=#S corners in Y, m=B_Y+F_Y+2 beta_Y. Equations A24.4 give q=p+2-s/2, m=2p-1-3s/2. The table below lists the complete integer possibilities for p from just these component identities, 0<=p,q<=R and m>=0. It is a NECESSARY COUNT RELAXATION, not a count of geometrically realizable dissections. No ordinary-word cutoff.

    k     s=0 (p values)   s=2 (p values)    s=4 (p values)   count
    2     none             none              none             0
    3     1..2             2..3              4                5
    4     1..4             2..5              4..6            11
    5     1..6             2..7              4..8            17

For instance k=3,s=4 forces p=q=4,m=1, hence beta_Y=0: Y is a tree and exactly one noncorner root or flat lies in Y. No assertion this record is feasible. For k=3,s=2,p=2, q=3,m=0: a tree with neither noncorner root nor flat in Y. These are useful exact constraints for a future generator.

The uniform resource bounds (using connected complement and k>=2) give
    k   F upper bound   full ED terminals upper   retained VD vertices   VD paths upper
    3       4                 24                         17                  14
    4       8                 36                         21                  20
    5      12                 48                         25                  26
Additionally the sum of S corner inward cut valences is <=2,4,6 respectively. This sum is not the number of split physical corners: a corner may have more than one cut ray. For k=5 the budget does NOT force trivalent junctions: degrees 4,5 must be retained. The bound on flat count and terminal budget is intentionally coarse and applies to arbitrary positive-area pieces satisfying the stated topology. E.g. a k=5 candidate with 48 terminals has not been shown to exist. Exact count/range arithmetic checked with local Python (see A27).

## A25. General independent rational-angle obstruction: all n except 4 and 12

**Theorem.** In the model above, for a regular n-gon (n>=3) and a square, if n is not 4 or 12, every common finite polygonal dissection (any number of pieces, arbitrary isometries) contains at least one material true corner angle which is NOT a rational multiple of pi. In particular full VD cannot be a forest. More strongly, the subgraph consisting of the irrational-angle links contains a cycle and has no bridges. This is an independent area/field obstruction, not a theorem that no dissection exists for such n. The cases n=4,12 are exceptions to THIS arithmetic obstruction only; no existence claim for rational-angle dissection of a dodecagon.

### A25.1. Direct linear coordinate proof of side-ratio total reality

Suppose all material true angles are rational multiples of pi. The side directions within each piece differ by rational multiples of pi, because oriented boundary turns are pi-alpha (including reflex). Within either placement, adjacency by positive-length shared intervals is connected: a path in the convex target interior joining piece interior points can be chosen to avoid the finitely many graph vertices and cross boundaries transversely, so successive owners share positive-length intervals. Thus all material side directions in one placement are rational-angle relative to a target side, even for pieces not touching the target boundary. Choose coordinates separately in the two placements to make a target side horizontal, with target corner origin at one end. All actual directed unit side vectors lie in a finite real cyclotomic field K: take a common root-of-unity order divisible by 4 and all angle denominators. Include the unit-side regular n-gon coordinates and square coordinates; these are sums of rational-angle unit side vectors. Every piece's orthogonal matrix L_i belongs to Mat_2(K): choose one directed unit side tangent u in P and its corresponding image v in S (orientation sign of cyclic boundary order known from actual matching), and use the ordered orthonormal bases (u,Ju),(v,det(L_i)Jv) with J the rational quarter turn. No assumption about the actual translations belonging to K.

Here is a direct linear alternative to a closure-rank or bilinear-image theorem for arbitrary k. In each placement take unknown coordinates of all actual overlay vertices (shared physical vertices use one variable), a variable b for the signed common side length of the regular n-gon, and unknown translations t_i for the material isometries with their actual L_i held fixed. Fix square side 1. Impose:
- regular polygon target corner coordinates equal b times their canonical unit-side coordinates; square target corners equal its fixed unit-square coordinates;
- each directed elementary overlay edge difference is a real scalar variable times its actual directed unit side vector (scalars signed, no positivity);
- for each true material corner occurrence of piece i impose the same correspondence as the original dissection, z_S=L_i z_P+t_i, at the original two physical marks.
All constraints are finite affine linear equations over K. The actual dissection solves them with b>0, hence Gaussian elimination gives a solution over K. We do NOT assert its deformed positions give a physical partition. Some edges may vanish or reverse, pieces may overlap, and boundary chains may self-intersect.

Compute signed shoelace areas on the original cyclic face boundaries at the new coordinates. Along each intrinsic maximal material side the elementary subdivisions remain collinear because the original directed vectors on it are the same up to sign. Inserting collinear points preserves the shoelace sum, even if the subsegments backtrack or endpoints coincide. (For any sequence along an affine line z=p+lambda u the cross products telescope as p cross u times successive differences of lambda.) True material corners of piece i are matched by the fixed orthogonal matrix plus new translation. Its oriented cyclic order reverses when det(L_i)=-1, so its signed face area is unchanged (the determinant sign cancels with reversal). Internal elementary directed edges occur in two opposite face cycles with the same new endpoint coordinates, hence cancel exactly in the sum of all shoelace areas. Exterior subdivisions are collinear along each target side and telescope. The total signed areas are therefore those of the regular n-gon scaled by b and the unit square, respectively. Thus
    (n/4) cot(pi/n) b² = 1,
    b²=(4/n) tan(pi/n).                                   (A25.1)
This proves that the positive equal-area side ratio l=|b| belongs to a totally real field. There is no field claim on the original lengths or translations. The proof uses actual incidence and side/vertex matching, not arbitrary lists of angles; no cycle-space integration needed because the linear equations retain all physical vertex coordinates. This short argument extends the rational-direction obstruction D7/F6 and signed area method C7 to arbitrary k without the dimension-two range argument of C12. It also works with all-angle rationality in only one placement because material angles are invariant.

### A25.2. Exact Galois sign classification for tan(pi/n)

Let zeta=exp(2pi i/n) and N=lcm(n,4). In the cyclotomic field Q(zeta_N),
    T_n=tan(pi/n)=-i*(zeta-1)/(zeta+1).
For an automorphism indexed by integer c coprime to N, zeta->zeta^c and i->i^c, the image is
    sigma_c(T_n)=(-1)^((c-1)/2) tan(c*pi/n).
In particular, if 4 does not divide n, choose c=-1 mod n and c=1 mod 4 by CRT (compatibility since gcd(n,4)<=2). It is coprime to N and gives sigma(T_n)=-T_n<0.

If n=4m, the automorphisms may be indexed by c coprime to 4m. It suffices to find c=3 mod 4 with 0<c<2m, because tan(c*pi/n)>0 then the sign multiplier is -1. Except m=1,3, the following explicit choices work:
- m even: c=2m-1, coprime to 4m, c=3 mod 4;
- m odd, m=1 mod 4, m>=5: c=m+2, coprime to 4m since m odd and gcd(m,2)=1, c=3 mod 4, c<2m;
- m odd, m=3 mod 4, m>=7: c=m-4, positive, coprime to 4m since gcd(m,4)=1, c=3 mod 4.
For n=4 tan(pi/4)=1. For n=12 tan(pi/12)=2-sqrt(3), whose conjugates 2±sqrt(3) are both positive. Equivalently all four automorphisms c=1,5,7,11 give positive images. Thus T_n has a negative real algebraic conjugate exactly when n>=3 and n not in {4,12}. This is a classification of sign of algebraic conjugates, not a classification of dissections.

Since T_n is in a real cyclotomic field, it is totally real. If (4/n)T_n=b² in any totally real number field K, then Q(T_n) embeds into K by this equation. A real embedding of Q(T_n) taking T_n negative extends to an embedding of K into C, necessarily real because K is totally real. The image of b² would then be a negative square of a real number, impossible. Combining with A25.1 proves the theorem for all n except 4,12. Explicitly:
    n=5: l²=(4/5)tan(pi/5), tan(pi/5)^2=5-2sqrt(5);
          tan(pi/5) has negative conjugate (CRT, or polynomial x^4-10x²+5).
    n=6: l²=2/(3sqrt(3)), conjugation sqrt(3)->-sqrt(3) negates l².
    n=12: l=(sqrt(6)-sqrt(2))/(2sqrt(3)) is totally real,
          so this particular obstruction does not apply.
For n=3 this recovers the independent rational-angle obstruction, but it does not force actual angles rational and is not a complete triangle lower bound by itself.

### A25.3. Irrational angles require an actual cycle of irrational material corners

All divergence weights in A23.1 are rational for regular polygons. A VD bridge therefore has rational flow and rational angle, so a full forest is impossible by A25. No assumptions on k or on the number of ordinary cycles. In fact, consider the subgraph retaining exactly links with f irrational (equivalently angle/pi irrational). It is nonempty by A25. If an edge were a bridge of that subgraph, take one side of its deletion within its irrational component, and sum full VD divergences over that vertex set. Exactly one irrational crossing edge would remain; all other crossing edges have rational flow. A rational sum cannot equal one irrational plus rational terms. Contradiction. Thus the irrational subgraph has no bridge, and in particular no nonisolated degree-one vertex. Every nonempty connected component contains a cycle made entirely of irrational-angle material links. This is stronger than merely requiring an unmarked cycle somewhere, and gives a reusable constraint for structural forcing. Such a cycle may consist entirely of ordinary bends; it need not contain an exceptional vertex. Do not infer that a compressed forest with ignored pure cycles is sufficient for exclusion.

## A26. Split-square-corner-in-Y reduction for three pieces

This is a new exact reduction of a family not covered by A20/A23; not a complete elimination. Return to triangle-square side b=2,a=3^(1/4), three pieces. Suppose a true VD tree Y has exactly the three T corners as leaves and one degree-three nonflat interior q (either placement); all other internal vertices degree two. ALLOW S target corners in Y. F1 gives <=2 adjacent S corners per piece, so the total inward cut valence at S corners is <=2 (4 original corners plus cut rays <=6 incidence count). No unsplit S corner can be in Y, since it would be a fourth leaf. Congruence A24.1 for n=3 forces an even number of S corners in Y. If nonzero, it is exactly TWO split S corners, each with a single inward ray; other two S corners are unsplit outside Y. No other split corner exists anywhere. Both split vertices in Y have two true sectors summing 90deg, NOT a divide of sum180deg. Distinguish their contributions.

The square boundary must have >=3 roots: with two boundary arcs, their closures collectively contain 4+2=6 S corner incidences (split counted twice), exceeding 2 per arc. Thus B_S>=1. Square Euler with two split-corner rays gives B_S+I_S<=2. In particular I_S<=1. Write d_T,d_S for the ordinary degree-two divides in Y, excluding the two split corners.

### A26.1. q in T

T has I_T=1, B_T=3, F_T=0, one simple root per side. F3:
    B_S+F_S = 2+2(C_T-C_S).
If C_T=1, C_S=1 is forced by B_S+F_S<=2, but C_S=1 implies I_S=1,F_S=0,B_S<=1, impossible. Thus C_T=0. If C_S=1 then B_S+F_S=0, also impossible. Hence q is reflex, C_S=0,B_S+F_S=2,I_S=F_S, every S root simple, F_S=0 or1. The S topology is either four simple roots (two split corners and two noncorner roots, no interior junction), or three simple roots (two split corners, one noncorner root, one flat triple). The weight on Y reads 2+1-3+d_T-d_S=0, so d_T=d_S. The latter counts are bounded by 2.

Compute q angles on each arm modulo 360deg by successive complementary-angle transitions. Start at a T corner angle60; ordinary node complements sum360; divide sums180; split S corner sums90. If q in T, the number of material links from leaf to q is even; the internal transition count is odd, and every split S vertex is at an odd link distance from leaf, so its 90deg term enters with positive sign. Thus if an arm contains c split S vertices (c=0,1,2) and d ordinary divides, its q angle modulo360 is
    -60 + 180 d + 90 c.
If both split S corners lie on one arm, that arm's q angle is 120 or300, and each other arm also has 120 or300. Sum360 forces all120, contradicting q reflex. Therefore the two split corners lie on DIFFERENT arms. Their q angles are each 30 or210; the third q angle is120 or300. The sum is 360 with q reflex exactly in the two multisets
    (30,30,300), (30,120,210).
No enumeration of ordinary bends required. This excludes all same-arm configurations and specifies the exact remaining q angle patterns.

### A26.2. q in S

S has I_S=1,B_S=1,F_S=0; its three boundary roots all simple (two at S corners and one noncorner). F3 becomes
    B_T+F_T+2C_T-2C_S=2.
B_T>=3 forces C_S=1, hence q convex and B_T+F_T+2C_T=4. The only T possibilities are four simple roots/no interior junction (two arcs) or three simple roots and one flat junction. In particular T boundary-fork and nonflat triple branches cannot enter this tree topology. Weight on Y gives 2-1-3+d_T-d_S=0, hence d_T=d_S+2, d_S=0 or1 (d_T=2 or3).

If q in S, the material-link count from a T leaf is odd, internal transition count even; every split S vertex is at odd distance, so its 90deg term enters with negative sign. Its q angle is
    60 + 180 d - 90 c mod360.
If both split corners lie on one arm, all convex q angles must be 60, impossible sum360. Thus they lie on different arms. Convexity forces the unique multiset
    (150,150,60),
with odd divide count on each split arm and even on the nonsplit arm.

Additional actual layout constraint: in the S three-root topology the three arms from q reach distinct roots. Along ordinary bends the adjacent unordered owner pair is fixed, and at q the three pairs are distinct, so no return arc or disconnected two-root component (A11.3). The three boundary arcs have distinct owners. Each contains exactly two S corners in its closure (six total corner incidences, each arc at most two). Therefore the two split S corners must be adjacent and the remaining noncorner root is on the opposite side between the unsplit corners. For if split corners opposite, the third root splits one of their two connecting arcs, and one resulting arc has at most one corner; if split corners adjacent but third root not in the opposite side, at least one arc contains at most one corner (or the complementary arc contains three). This is a physical boundary-layout necessity, not a sufficient geometry. The unsplit-corner companion arguments A23 cannot be copied blindly: both split corners are in Y, their two convex sectors sum90, and endpoint angle parities differ. No claim of full closure of the remaining A26 patterns.

## A27. Validation, scope, and next tasks

Exact arithmetic regressions actually run in the local Python runtime (standard library only). Checked all Galois automorphism sign indices c coprime to lcm(n,4) for 3<=n<=2000 using integer modular sign comparisons (no trigonometric floating point), with negative conjugate iff n not 4,12; checked the explicit c choices for 4|n. Checked A24.3's exact relaxed integer p,q,m enumeration for k=2,3,4,5, giving counts 0,5,11,17; F/terminal/path bound arithmetic as printed above. Output:
    Galois sign arithmetic check n=3..2000: PASS
    k=2 count=0
    k=3 count=5, F<=4, L<=24, paths<=14
    k=4 count=11, F<=8, L<=36, paths<=20
    k=5 count=17, F<=12, L<=48, paths<=26
These are arithmetic cross-checks only; the proofs for unbounded n and all actual geometry are in A23–26. No new exhaustive physical enumeration, Lean source, CI run, or independent external theorem replay. For reproduction use integer loops: N=lcm(n,4), test gcd(c,N)=1 and ((c%4==1 and 2*(c%n)>n) or (c%4==3 and 0<2*(c%n)<n)); for each k and s in {0,2,4}, loop p=0..2(k-1), keep q=p+2-s//2 in 0..2(k-1) and m=2p-1-3*s//2>=0. These simple checks do not need separate executable artifact.

Independent results in this round:
- A23 closes the flat-free q_S, B_T=3, no S corner in Y residual with one b-divide, including both A22 infinite-order arm orders and possible split S corner outside Y. With A12/A18 the entire stated q_S tree family in this flat-free scope is excluded. Its main advance is the actual companion path forcing both remaining T roots into a tree with only square corners, which is locally impossible by half-integer angle weights. No external forcing theorem used. F should audit the new tree counts and paired full-path coverage; earlier A20 local-flat proof audit remains a separate task.
- A24 gives general corner congruence and exact degree/charge/cycle identity; odd n lower bound 1+ceil(n/4), pentagon diameter ownership, flat/terminal/exceptional path budgets and exact count signatures. This is usable for B/E generalization; no minimum claim for pentagon.
- A25 gives all-n rational-angle obstruction outside n=4,12, using signed linear vertex coordinates (avoids higher-dimensional bilinear range assumption), exact negative Galois conjugate, and an irrational-only cycle condition. It is an actual necessary condition for arbitrary k, not a claim rational-angle forcing. E can formalize congruence/resource integer arithmetic and Galois sign proof separately from actual geometric bridge.
- A26 removes same-arm split-corner configurations in Y and reduces others to exact q-angle and topology patterns; no claim of complete split-corner elimination.

Remaining independent triangle obligations include T-flat q_S residuals (A22.3 and two-b variants), A26 distinct-arm split corners, other VD topologies/forests, nonidentity even rotations and infinite favorable fields outside solved families, actual target/formal bridge and same-sign general branch. A23 does not depend on the external complete proof, and no new external-derived result has been produced. General pentagon bound remains >=3 in this note; target k<=5 not fully rejected. Do not infer all actual pieces have rational angles, all cycles bounded, or general field descent for k>3 from C13/F10. Preserve previous independent chronology and no source import/merge/CI root edits/public submission.
