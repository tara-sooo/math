# Round 07 — Angular flows, congruent-block packing, and algebraic closure rigidity

2026-12-12 JST. Independent paper mathematics, same model as Theory R1–R6: arbitrary closed Jordan disks, exact closed covers with disjoint ambient interiors in both placements, arbitrary individual plane isometries including reflections, possibly positive-area boundaries. The results about polygonal boundary vectors below explicitly require complete exterior-record coverage, obtained in the applicable residuals from the independent Theorem 2. No general polygonalization or internal-orbit finiteness is assumed.

## 0. Results and limits

The main result is a positive quantitative finiteization theorem, overcoming the specific obstruction of R6 LONGWORD on angularly nondegenerate families.

**BLOCK-PACK.** Simple polygonal paths in a bounded region have a uniform bound on their number of edges if the edge lengths have a positive common lower bound, the numbers of distinct edge lengths and signed turns are bounded, and the turns stay uniformly away from immediate reversal (interior sectors stay away from 0 and 2pi). The actual values of the lengths and turns may vary between witnesses, and there need not be a finite set of absolute directions. The proof uses near-congruent blocks, infinitesimal Euclidean motions, and local noncrossing, not an area bound on thin pieces. A computable, albeit extremely large, upper bound is supplied for algebraic threshold data.

Consequences:
- **DISK-FIN:** for fixed algebraic convex parents and fixed k, full-record solutions with all disk complements and a uniform positive record-length lower bound have a finite real-algebraic decision procedure. This includes fixed nonregular parents. The angle bound follows from ANG-FLOW, not an added convexity hypothesis on pieces.
- **CORE-FIN:** for fixed regular parents and a full-record unique-annulus profile with a positive length lower bound, every angle-separated subclass is finitely decidable. In the negative-conjugate regime the possible actual core turns form a locally finite set away from the rational angular grid. Any unbounded-complexity sequence must approach that finite grid and have unboundedly many sharp core corners. In fact some diverging macro-chain has a sector tending to 0 or 2pi at a special physical site. This substantially reduces the remaining finiteization problem. It does NOT prove the sharp limits impossible.
- A uniform bound on the number of core corners alone suffices for finiteization, with no lower bound on the irrational core angle. All bridge runs have uniformly bounded complexity. Thus all bounded-core-word subclasses of the fixed-length (3,9), connected W=2 (4,8), and specified (6,8) residuals are genuine finite algebraic problems.

**HEIGHT-LIFT:** the signed angular-flow cycle cancels not just owner by owner, but separately at each half-integer direction height. The actual core word is null-homologous in a lifted owner graph, and lies in the commutator subgroup of the support of its lifted path. A nonidentity core rotation requires an orientation-reversing loop in that support fixing the relevant half-height. In particular the core uses at least three owners, each an even number of times, and has length at least six. In the six-step case all three owner labels map a common source half-height to a common target half-height. These results reject entire word families, not just one choice of motion angles.

**LAURENT-CLOSE and TWO-ARC:** each owner's boundary closure is a Laurent polynomial in the single invisible unit complex parameter, with coefficients in the scale field. At least two of the owner polynomials are nonzero (in the negative-conjugate fixed affine-length setting). Their exponent spans are bounded by half the owner's core-corner counts. An owner with exactly two core corners forces the invisible field to be exactly the quadratic scale extension, and imposes an exact norm equality on the two intervening bridge arcs. In particular two nonzero pure-scale arc displacements with a negative-conjugate squared ratio, or squared ratio outside the reference field, are impossible. This applies to arbitrarily long arcs. It is a stronger algebraic test than merely requiring the angle to be irrational.

**Concrete applications:** in (3,9) the zero-flat disk X has a completely specified pair of terminal angle inventories. Its middle pure nonagon tip must trace to the triangle trivalent branch, cannot itself be split, and cannot supply the same-level 220-degree sector. If the nonagon resource is an internal branch, BOTH X crosses are indirect. These exclude actual branch and direct-word subclasses. Together with R4 this forces the sole three-side owner in the indicated split-B1 subcase to be one of the split-Y owners. The scale-separated arc tests apply to all three priority problems, and the new finiteization bounds apply to their fixed-length full-record regimes. For (6,8), further necessary incidence bounds on the two-flat core and pure-scale bridge balance are recorded, but no new entire W class is closed.

No new unrestricted pair exclusion or exact numerical minimum is proved. C12 is unchanged, with eleven non-Dudeney candidates. In particular the full sharp-limit cases, and the other (4,8)/(6,8) profiles, remain unresolved. No Lean or independent referee certification, no complete quantifier-elimination run on the main residuals, and no literature-priority claim.

## 1. Inputs and notation

The following immutable inputs were retrieved; the theory branch head before this round was exactly 4284d1baaeccf61e52ca2c048b3146464cd2f39a.

- [Theory R6](https://github.com/tara-sooo/math/blob/4284d1baaeccf61e52ca2c048b3146464cd2f39a/research/regular-polygon-dissection-theory/ROUND-06.md), blob df6fcf32e10397b0ae13ade29774910dddd075a3. LONGWORD, ANG-FLOW, IRR-CORE, §§5–7 exact residuals.
- [Theory R5](https://github.com/tara-sooo/math/blob/1a7f53792378c8e7d7e5e19cc852b230c1cb6570/research/regular-polygon-dissection-theory/ROUND-05.md), blob 52a5e9247a04805a5f437c5ba93147d2304701f6. GAP, spine, MACRO, finite word-to-geometry system, LOW-POLY.
- [Independent classification PROOF.md](https://github.com/tara-sooo/math/blob/dd41af06f2272c5a594d47b7d56f4ff2092e84be/research/regular-polygon-four-piece-classification/PROOF.md), blob 144ec1f0f543d4ab7405c570b653b85304e31779. Theorems 1 and 2. The second proves original polygonality with complete record coverage in the specified low-topology regimes, not a uniform segment count.
- [Bounds R1–R9](https://github.com/tara-sooo/math/tree/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds). B1 finite exterior interface and ledger, B2 DFA_ext, B7 residuals and HSTAR/HPAIR, B8 §7 octagon profile, B9 §3 CORE-AB/CIRANGLE and §7 nonagon residual.
- [Theory R1–R4 at the R6 pin](https://github.com/tara-sooo/math/tree/4284d1baaeccf61e52ca2c048b3146464cd2f39a/research/regular-polygon-dissection-theory). In particular R2 §4.2 and R4 §§3–6 for nonagon A/B1/B2, exact lengths and physical CORN, COLOR, THREE-SIDE. These are pinned paper premises, not a new comprehensive audit.

Use S,T for the parents, f_i for actual owner isometries, D for the physical endpoint graph and D_P for its component in complement P. In full coverage D_P is a spine of P (R5). Every intrinsic recorded corner is one D edge oriented S to T, and its signed turn beta_e=pi-theta_e belongs to (-pi,pi). On D, ANG-FLOW gives exact divergence b_v, with one sign at S and the opposite sign at T. Its solutions are a particular bridge/cut solution plus graph cycle flows. In the unique-annulus-plus-disks case, write C for the unique simple cycle of D in the annulus, c=|E(C)|, and orient C arbitrarily. Let epsilon_e=+1 or -1 according to that orientation relative to S->T on C, and 0 on all other edges. Then for regular parents

    beta_e = (pi/d_ang) j_e + epsilon_e x,
    d_ang = lcm(m/gcd(m,2), n/gcd(n,2)).

Here j_e are integers, and the cotree flow x can be chosen as a signed actual core turn in (-pi,pi). All other choices differ by a sign and a grid angle. IRR-CORE of R6 gives x/pi irrational when N is connected, the scale square has a negative real conjugate, and the actual full-record unique-annulus configuration exists. The nonidentity affine rotation hypothesis for original coverage is furnished separately in each trial residual.

Write Q_rec for the total number of intrinsic records over all owners, equivalently the total number of congruence steps in the paired exterior itineraries taken once each. In full coverage, the records form each owner polygon's full finite boundary subdivision; collinear subdivision vertices are retained, and their beta is zero. The count of intrinsic corners equals Q_rec. These are not merely the number of physical branches or exterior endpoints.

## 2. BLOCK-PACK: uniform complexity from bounded length and turn alphabets

### 2.1 A uniform no-near-copy lemma

Let D0,delta>0, 0<eta<=pi/2. Consider open polygonal paths with B directed edges, length at least delta for every edge, diameter at most D0, and angle between successive FORWARD unit directions at most pi-eta. In particular no immediate reversal is permitted, and collinear forward continuation is allowed. We first prove that for a sufficiently large B depending only on D0,delta,eta there exists epsilon>0, also depending only on them, with the following property:

    If g is an orientation-preserving plane isometry and
    max_(vertices p) |g(p)-p| < epsilon,
    the path and its g-image cannot be disjoint as closed sets. (NC)

The path is assumed simple in the application. The local argument below only needs the consecutive-edge angle and length constraints, so possible limiting self-contacts of a convergent sequence cause no difficulty. A reflection is unnecessary in NC: in the subsequent packing two blocks with the same signed turn list are directly congruent.

Here is a proof by compactness, with explicit choice of B in §2.3 and an effective epsilon in §2.4.

Suppose instead for a fixed B that arbitrarily near directly congruent disjoint pairs exist. Translate the initial vertex of each original path to the origin. Write g_j(p)=R(phi_j)p+t_j, using the near-zero rotation representative. All vertices belong to the closed disk of radius D0, and lengths are at least delta. From the assumed closeness on the initial vertex and the first edge endpoints, t_j->0 and phi_j->0. Indeed a rotation moving a vector of length at least delta by arbitrarily little has angle tending to zero modulo 2pi. Pass to a subsequence so that the paths converge vertexwise to a path with the same length and adjacent angle constraints. The limiting path need not itself be simple.

Normalize the small motions by

    r_j=max(|t_j|, |phi_j|)>0.

The motion is not identity because its copy is disjoint. On a further subsequence, t_j/r_j -> a, phi_j/r_j -> omega, with max(|a|,|omega|)=1. Uniformly on the bounded disk,

    (g_j(p)-p)/r_j -> V(p)=a+omega Jp,

where J denotes positive quarter-turn. Thus V is a nonzero infinitesimal Euclidean motion (a Killing field).

We claim that for one common sign s in {+1,-1}, on every limiting forward edge of unit direction u and every point p on that edge,

    s det(u,V(p)) >= 0.                            (SIDE)

The sign is the SAME on all edges of the path. This is the essential use of actual nonintersection.

### 2.2 Proof of common-side coherence, including vanishing limits

For an original edge of a j-th path, let its sign be the sign of det(u_j,g_j(p_mid)-p_mid) at its midpoint. For large j the orthogonal projection of the copied midpoint onto the original line lies in the relative interior of that original segment, because the segment length is at least delta and the copy is uniformly close. Its determinant is nonzero, since otherwise the copied midpoint belongs to the original segment, contrary to disjointness.

On every fixed positive-distance-from-endpoints subsegment the same sign holds for all sufficiently large j. Indeed if the sign changed, some intermediate copied point would lie on the original line with projection still inside the original segment. This would be an actual intersection. This observation applies even when the corresponding limiting normalized determinant is zero.

At a common vertex of two successive original segments, take a disk of radius delta/3 about the vertex. The two incident original rays meet its circle in distinct points; the angular separation of the away-rays is at least eta. These two endpoints have chord separation at least 2(delta/3)sin(eta/2). For sufficiently near copies the copied joint lies inside the disk and the two incident copied segments cross the circle near the respective original endpoints. Their crossing parameters measured from the copied joint are bounded away from zero and from the far endpoints, uniformly, because the ray lengths are at least delta. The original two-arm path is a simple crosscut of the disk, even in the collinear-forward case, and the copied two-arm path is another crosscut. If the two incident midpoint signs were different, the copied endpoints would lie on different components of the circle minus the original endpoints: the oriented left side of the original crosscut meets the same boundary arc at entry and exit. The copied crosscut would then intersect the original crosscut. This is impossible. Thus the signs on successive forward edges agree, and by induction all B signs agree. Other parts of either path in this disk do not affect this two-crosscut argument.

Choose a subsequence with the common sign fixed. For each point in the relative interior of any limiting edge, take the corresponding fractional parameter points on the approximating edges. Their determinant signs are eventually the midpoint sign as proved above. Divide by r_j and take the limit; continuity extends the weak inequality to both endpoints. This proves SIDE without presuming a nonzero limiting transverse displacement on any edge, or a positive separation between unrelated parts of the limiting path.

### 2.3 A quantitative bound for paths obeying SIDE

We show that a sufficiently long bounded path with the stated length and adjacent angle constraints cannot obey SIDE for ANY nonzero infinitesimal Euclidean motion.

Choose 0<b<sin(eta/4), e.g. a rational b in that interval, and put

    Rstar = D0 + 4D0/b,
    H = ceil(4D0/(delta*b)),
    J0 = ceil(2D0/(delta*sqrt(1-b^2))),
    B = 1 + ceil(max( ((Rstar+D0)/delta)^2,
                        H+(H+1)*J0 )).

These are deliberately generous constants, not optimized estimates.

**Translation case (omega=0).** There is a fixed unit normal n such that n dot u >=0 on every forward edge, by SIDE. The projection along n is nondecreasing, with total increase at most 2D0. Call an edge high if n dot u>=b. There are at most H such edges, since each contributes at least delta*b. Between high edges, every low edge has 0<=n dot u<b. Its projection onto a fixed perpendicular unit direction has absolute value at least sqrt(1-b^2). Two consecutive low edges cannot have opposite tangential signs: their directional angle would be at least pi-2arcsin(b)>pi-eta, forbidden by hypothesis. Hence the tangential projection moves monotonically through each consecutive low run, and that run has at most J0 edges. With at most H+1 low runs, the total number is at most H+(H+1)J0, less than B.

**Rotation case (omega!=0).** Express V(p)=omega J(p-c0) for a fixed center c0. Since det(u,J(p-c0))=u dot (p-c0), SIDE implies radial monotonicity with one common sign. Reverse the path if necessary to make it outward:

    u dot (p-c0) >=0

at every point of every edge. Reversal preserves the adjacent angle and length constraints. At the start p of an edge of length ell, the squared radial increase is

    |p+ell*u-c0|^2-|p-c0|^2
      = 2ell*u dot (p-c0)+ell^2 >= delta^2.

If |c0|<=Rstar, the final radius is at most Rstar+D0, giving at most ((Rstar+D0)/delta)^2 edges.

If |c0|>Rstar, use the fixed unit direction n=-c0/|c0| and the radial unit vector n(p)=(p-c0)/|p-c0|. For every p in the disk,

    |n(p)-n| <= 2D0/(|c0|-D0) < b/2.

All forward u satisfy n dot u>=-b/2. A high edge with n dot u>=b has radial derivative n(p) dot u>=b/2 all along the edge. It increases radius by at least delta*b/2. The total radial increase is at most 2D0 by the reverse triangle inequality applied to the path's initial and final points, hence there are at most H high edges. A low edge has |n dot u|<b or <=b, so as in the translation case adjacent low edges cannot have opposite tangential signs, and each low run has at most J0 edges. Again the total is less than B.

These exhaust nonzero Killing fields. They contradict the B-edge limiting path of §2.1 satisfying SIDE. This proves NC.

The proof does not infer a positive area for the triangle at a polygon vertex inside the piece; such a triangle might contain other boundary arcs. It uses only the exact local disjointness of copies, the uniform nonreversal angle, and bounded geometric progress.

### 2.4 From NC to a computable uniform segment bound

If D0,delta and a cosine threshold for eta are algebraic, B can be chosen by the displayed inequalities with rational safe bounds. The existence of epsilon from NC is also effective. For a rational candidate epsilon, ask whether there exist a B-edge polygonal path of diameter at most D0, the stated length and angle constraints, and a directly congruent disjoint copy with all corresponding vertex distances less than epsilon. This is a finite first-order real-algebraic formula: use vertex coordinates, lengths, orthogonal matrices with determinant+1, translation, squared distances, dot-product inequalities, and segment disjointness. Simplicity may also be imposed, but is not needed for the local NC contradiction. Real quantifier elimination decides this formula. Trying successively smaller positive rational epsilon must eventually produce a negative answer by NC. Thus epsilon can be chosen effectively; no such very large QE run was performed in this round.

Now let a simple polygonal path or closed polygon boundary lie in a region of diameter at most D0. Suppose it has at most s distinct edge lengths, at most t distinct signed turns, and the above delta and eta bounds. The actual values of those lengths and turns may vary from witness to witness. Choose disjoint consecutive B-edge blocks separated by at least one unused edge. For a closed polygon start at an arbitrary marked vertex; taking floor(Q/(B+1)) blocks leaves a gap also across the final wrap, where Q is the number of edges. The chosen closed block sets are disjoint, because the whole polygon boundary is simple and their parameter intervals do not share endpoints. The open-path version is the same without a wrap.

Each block is specified up to direct congruence by its ordered list of B lengths and B-1 signed turns, giving at most

    K_types = s^B t^(B-1)

block types within the particular witness. This does NOT require a fixed absolute direction alphabet, nor fixed values of the alphabets across witnesses.

For each block its pose is its initial point and first-edge unit direction. Cover the possible initial points in a disk of radius D0 by finitely many cells of diameter <epsilon/2, and the direction circle by finitely many angular cells of diameter <epsilon/(2D0). Denote the product number of cells by K_pose. Two blocks of the same type with poses in the same cell are directly congruent by a motion moving every corresponding vertex less than epsilon: the displacement is bounded by the initial-point difference plus D0 times the relative angle, since all vertices are within D0 of the initial vertex. By NC they cannot be disjoint.

It follows that at most K_pose K_types blocks can occur, hence

    Q < (B+1)(K_pose s^B t^(B-1)+1).              (BLOCK-PACK)

For definiteness take the ceiling of the right-hand side as a bound F(D0,delta,s,t,eta). The same conclusion holds for an open path with the angular constraint only at its internal vertices. All parameters of this F have been made uniform, and for algebraic threshold data it is computable. This is an existence proof of a quantitative decision bound, not a practical complexity estimate or a claim that the QE needed to compute it is small.

It also recovers a simpler special case: fixed finite vector alphabets with no immediate reversal have a uniform turn gap automatically. Finite directions alone with arbitrarily small edge lengths are not enough; finite lengths alone with turns approaching reversal are not enough. R6 LONGWORD exploits exactly the latter mechanism. In that example the small sector is 2 arcsin(1/(2N)), so no uniform eta>0 exists as N grows. The theorem therefore does not contradict that exact counterexample.

### 2.5 Sharp-corner counting

A useful corollary does not require every corner to be nonsharp. For a fixed eta>0 call a corner sharp if its owner sector belongs to (0,eta) or (2pi-eta,2pi). Cut each polygon boundary at all its sharp corners. If it has r_i sharp corners, it is divided into max(1,r_i) paths (when r_i=0 choose any cut). All internal turns of each path meet the eta condition. If the common diameter, delta, s,t bounds hold, then

    Q_rec <= F(D0,delta,s,t,eta) * (k+sum_i r_i).   (SHARP-COUNT)

Thus unbounded boundary complexity forces unboundedly many sharp corners for every fixed positive eta, not merely one isolated arbitrarily small angle.

## 3. Finiteization consequences for ANG-FLOW

### 3.1 Fixed parents, disk complements

In a full-record disk complement every corner flow is a cut sum of the vertex demands. For fixed convex polygon parents, even nonregular ones, these demands are signed integral multiples of pi plus signed genuine exterior defects of the individual parent tips. A tip is counted once at its actual physical vertex, whether or not it is split. Interior branch contributions and true exterior root contributions are integer multiples of pi, with total resource 4(k-1) across both placements. The total positive source demands and total absolute target demands are 2k*pi each, as in R6. Consequently there is a finite set of possible cut sums, independent of expanded word length, obtained from the finitely many subsets of the parent tip defects and bounded integer multiples of pi.

Among values in the strict allowable interval (-pi,pi), the corresponding sector angles have a positive minimum distance from 0 and 2pi. This gives a uniform eta for all full-record solutions with disk complements of these fixed parents and piece count. For algebraic parent coordinates this gap can be made effective: the cosines and sines of sums of the finitely many fixed corner defects are algebraic, and reversal corresponds to cosine -1; discard reversal values and choose a rational positive cosine-margin bound. There is no assumption that nonregular parent angles themselves are rational numbers or rational multiples of pi.

The number of record length values is at most the exterior band count, bounded by (m+n+4(k-1))/2 by the pinned B1 flat-resource inequality. Therefore:

**DISK-FIN.** For fixed algebraic convex parents, fixed k, full-record coverage and all disk complements, a uniform positive lower bound delta on the record lengths gives a terminating finite real-algebraic decision procedure for this restricted class.

Proof: apply BLOCK-PACK to each owner, using the finite turn alphabet just derived and the number of bands as s. This bounds Q_rec. Enumerate the bounded record-word and endpoint data, and impose the exact polygon simplicity, two cover, isometry, and profile-certification constraints from R5 §5.4. Membership and exact coverage can be expressed using finite polygon triangulations or first-order real formulas. To decide the restricted class rather than a larger polygon existence class, retain the actual record itineraries and check their ordinary switches, outer endpoints, and complete coverage, together with the disk complement inventory. All are finite combinatorial data and semialgebraic tests once the record count is bounded. Real quantifier elimination terminates on this finite collection.

If delta is not uniform, the theorem does not give a uniform record count. If a fixed exterior length vector is forced by CF/LSD, its positive minimum supplies delta; no additional convexity hypothesis on pieces is needed. This is a genuine improvement over R5's conditional convex-owner/reflex-count bound. It is not a theorem for all fixed-pair dissections with unknown subdivision lengths. R6's all-disk counterexample varies parent angles and hence evades the finite turn-gap argument.

### 3.2 Unique annulus: only the core can cause unbounded complexity

In regular parents, let g=d_ang. Every bridge turn is in (pi/g)Z, so a bridge sector is separated from both extremes by at least pi/g. In the unique-annulus case every core turn is of the form j*pi/g +/- x. Since the allowable turns lie in (-pi,pi), the number of distinct turn values in any witness is at most

    (2g-1)+2*(2g)=6g-1

if x/pi is irrational (the rational cases are no larger).

**BRIDGE-RUN.** Cut every owner boundary at its core corners. Each of the resulting paths has only grid turns at its interior vertices. With the same delta, s and diameter bounds, apply BLOCK-PACK with eta=min(pi/g,pi/2) and t<=2g-1 (or the whole alphabet bound). There is a uniform constant F0 such that each such path has at most F0 records, regardless of x or the expanded owner words. The number of cut locations over all owners is c, the number of intrinsic core corners. Hence

    Q_rec <= F0 (c+k).                            (CORE-SIZE)

In particular any uniform bound on c suffices for a uniform record count; no lower bound on x's distance to the grid is needed for this implication. Every core-free owner has a uniformly bounded number of records and, for a fixed length vector, only finitely many possible polygon shapes up to congruence. The latter follows because its turns are grid turns, so a bounded list of lengths and turns fixes the polygon up to isometry.

This controls all noncore boundary complexity in terms of the actual core length. It does not assert that the length of an arbitrary individual bridge MACRO chain is bounded independently of c; such a chain consists of vertical occurrences on many different owner boundaries, rather than a single contiguous polygonal run.

**CORE-FIN.** For any fixed-length regular full-record unique-annulus profile and any fixed positive angular grid distance eta, the subclass with dist(x,(pi/g)Z)>=eta has a uniform Q_rec bound. Indeed every core sector then stays at least eta away from 0 and 2pi, and every bridge sector stays at least pi/g away. BLOCK-PACK applies with t<=6g-1. Combined with the finite exact realization system of R5, this gives a terminating semialgebraic decision for this angle-separated subclass. The separation constraint can be imposed via algebraic sine/cosine comparisons or equivalently by excluding a finite set of angular neighborhoods with algebraic boundary directions. Choose algebraic cosine thresholds for effective statements. More generally any verified uniform positive lower bound on the individual sector angles and their complements suffices, even if x itself can approach a grid value that does not cause any actual sector to degenerate.

### 3.3 Sharp-limit reduction for possible failure of finiteization

Suppose a sequence of full-record unique-annulus solutions of fixed regular parents and fixed positive length alphabet has Q_rec->infinity. Then:

1. c->infinity by CORE-SIZE.
2. By SHARP-COUNT, for every fixed sufficiently small eta>0, the number of sharp corners tends to infinity along the sequence. No bridge corner is sharp when eta<pi/g.
3. The distance of x to the angular grid tends to zero. Otherwise a subsequence separated from the grid would have bounded Q_rec by CORE-FIN. After extracting a subsequence, x tends to one of the finitely many grid values in [-pi,pi].

There is also a finite special-site form of this reduction. The MACRO skeletons, exterior length and incidence data, and the finite list of angular expressions can be fixed on a subsequence, since their counts and integer coefficient ranges are uniformly bounded (R5/R6). For each macro chain, further extract a subsequence so that its expanded length is bounded or tends to infinity. Along a chain the absolute bend magnitude is constant, including its intrinsic endpoint sectors, by the actual ordinary-switch transport. If every diverging chain had a limiting sector strictly between 0 and 2pi (equivalently its absolute bend magnitude had limit strictly less than pi), choose eta smaller than the finitely many positive limiting margins. Then only bounded chains could supply sharp corners eventually, contradicting SHARP-COUNT. Thus at least one diverging chain has limiting absolute bend pi; at one or both of its special endpoint owner sectors the angle tends to 0 or 2pi.

This is a useful finite obstruction target: rule out the corresponding degenerate SPECIAL angle and length configurations, or prove their associated words cannot diverge. Merely excluding exact rational x by IRR-CORE does not exclude convergence to rational grid points. Nor may one take a limit of actual owner motions and assert that their angles become rational: their integer direction exponents may grow unboundedly. We have not proved a compactness theorem closing that gap.

## 4. HEIGHT-LIFT: stronger cycle cancellation from owner total turning

Assume the connected negative-conjugate full-record unique-annulus case, so x/pi irrational. Put z=exp(i x), g=d_ang, and choose the aligned parent frames of B2. All directed parent side angles and reference grid angles belong to one finite rational angular group, whose roots of unity lie in a complex reference field C0=K0(i), K0 a totally real cyclotomic field. Enlarge the grid group by the finitely many reference rational phases if needed. Every directed physical record segment has a direction of the form

    z^h * xi,   h in Z,  xi a reference root of unity.

This follows by propagating directions through the connected finite physical graph and its owner sectors, using ANG-FLOW. The exponent h is UNIQUE: if z^h/z^h' is a root of unity, irrationality of x/pi forces h=h'. Reversing a ray adds the rational angle pi and does not change its height h. Consequently each physical seam segment has one height independent of which owner or traversal direction is used.

Along an owner's positively oriented source boundary, heights change by

    h_next-h_prev = epsilon_e

at intrinsic corner e (the rational part of beta contributes only xi). A noncore corner preserves height. The total turning is 2pi, so summing gives sum_(e on owner i) epsilon_e=0. This directly proves the ordinary per-owner cycle cancellation, independent of the earlier cup-product proof CORE-AB. There is a stronger levelwise cancellation.

For each actual owner isometry write its linear part as z-complex phase with height lambda_i and determinant delta_i:

    A_i(w)=xi_i z^(lambda_i) w             if delta_i=+1,
    A_i(w)=xi_i z^(lambda_i) conjugate(w)  if delta_i=-1.

These are actual equalities, because an owner maps at least one directed recorded ray to its image, and the irrational height decomposition is unique. Thus on ray heights the map is h -> delta_i h + lambda_i. The same relation holds if target positive traversal reverses the directed ray.

### 4.1 Half-height cover

At a physical vertex on C there are exactly two incident core edges. Their sector height jumps are opposite signs when traversing the local star, and all other sector jumps are zero. At an exterior vertex the two boundary rays have height zero; at an interior vertex the full cyclic traversal returns to its initial height. Hence the two core corners at that physical vertex have the same unordered pair of adjacent heights {h,h+1}, and define the same half-height H_v=h+1/2. This also works at a higher-valence branch with bridge sectors between the two core sectors. No assumption of degree two at every physical vertex is made.

Define a covering graph G_half of the two-vertex owner graph Gamma with vertices

    (S,H), (T,H),  H in Z+1/2.

For each owner i there is one i-edge from (S,H) to (T,delta_i H+lambda_i). It is a graph covering since each label gives a bijection of half-integers. The actual core C lifts to a closed reduced walk in this graph, by the preceding physical half-height consistency. This cover is a bookkeeping device; arbitrary paths in it are not assumed to be legal physical transitions.

**HEIGHT-LIFT theorem.** This lifted closed walk has zero integral edge-incidence chain. In fact its chain vanishes separately on every lifted owner edge.

Proof. Fix i and half-height H=h+1/2 at S. During one traversal of the positively oriented source boundary of owner i, every upward crossing from h to h+1 is paired in number with a downward crossing from h+1 to h: the integer height sequence is closed. Only core corners can cross such a threshold, and each such crossing contributes exactly +1 or -1 according to epsilon_e, the orientation sign of that actual edge of C relative to S->T. Those are exactly the signed occurrences of the lifted i-edge at (S,H). Their sum is zero. This holds for every i,H, proving the result.

In particular the core word lies in the commutator subgroup of the fundamental group of the finite connected SUPPORT GRAPH of its lifted walk. We use here the elementary fact that the integral edge-cycle chain of a loop in a graph is its abelianization; no 2-cells can hide a nonzero edge chain. The support graph is finite for each actual core, even though the whole cover is infinite.

### 4.2 Consequences for word families and reflections

Every lifted edge used by the core must occur in both directions equally often. This yields:
- Every owner used on the core is used a positive EVEN number of times.
- Every visited lifted vertex has repeated visits. A proposed core that uses some owner at a given half-height only once is impossible, regardless of its affine translation parameters.
- The lifted support has free rank at least two: otherwise a reduced nonempty closed word with zero abelianization is impossible in its trivial or cyclic group.
- Hence at least three actual owner labels occur on C, and c>=6. For the label statement, a reduced closed walk using only two owner labels in Gamma must alternate those labels, giving nonzero signed count for each; using one label is not reduced. This is also an immediate consequence of the per-owner cancellation.

There is a new reflecting-stabilizer obstruction. Base the support at one of its half-height vertices (in either level frame). Each loop in the support evaluates to an actual linear orthogonal isometry whose height action fixes that half-height. A preserving such loop has height exponent zero, so its linear image is a rotation in the finite reference rotation group. A reversing such loop must have exponent 2H, an odd integer, because its height action is H -> -H+lambda. If the support has NO determinant-reversing closed loop, all loop linear images are rotations and commute. The commutator property then forces the actual core linear holonomy to be identity, contradicting the nonidentity rotation premise.

Thus the support must contain a reversing loop fixing its relevant half-height, and its exponent is odd. This is stronger than just requiring both types of actual owner maps somewhere in the system. It excludes any lifted support on which the determinant sign is a coboundary (all loop products of edge signs are +1). It also excludes any core using a set of labels whose based height stabilizer has no such odd-exponent reflection. The assertion is about the actual support, not all words in the unrestricted relative group. It does not require the latter group to be discrete.

### 4.3 Minimal six-step core

If c=6, the support has at most three edges because every used lifted edge has both directions present. A connected bipartite graph of rank at least two with at most three edges must have exactly two vertices and three parallel edges. Thus the actual core uses three distinct owner labels, twice each, and their three linear height maps send a common source half-height H_S to a common target half-height H_T:

    lambda_i = H_T-delta_i H_S   for the three core owners.

In Gamma the reduced cyclic label sequence, after relabeling and reversal, is 1,2,3,1,2,3 with alternating traversal directions. To see this, the three labels at the positive positions are distinct, as are the three at the negative positions, and each negative label must differ from its two cyclic neighbors. This forces the indicated pattern.

In addition, the three physical source vertices and the three physical target vertices of such a six-edge simple cycle form congruent point triples. For example write the path p1--1-->q1--2^-1-->p2--3-->q2--1^-1-->p3--2-->q3--3^-1-->p1. Distances between each pair of p's equal the distances of the corresponding q's under the pairing p1->q2,p2->q3,p3->q1. A plane isometry g realizes this pairing (even for collinear triples). Each of g^-1 f_1,g^-1 f_2,g^-1 f_3 swaps its own pair of distinct p points, so is either their midpoint half-turn or their perpendicular-bisector reflection. This is an exact geometric description of the minimal core, not proof that it cannot be embedded in the trial parents.

In the split A/B1 nonagon cases, all four owners have exterior arcs in both placements (R4). Each of the three minimal-core owners has exactly two core corners, so its source heights take just two adjacent values, one zero because of its exterior arc, and likewise in the target. Thus H_S,H_T are each +1/2 or -1/2. The noncore owner's phase has exponent zero since all its turns are grid turns and it has exterior arcs in both placements. The three core lambda_i are in {-1,0,1} as prescribed by the displayed relation. Any direct-cross anchor has lambda_i=0 in the aligned frame, which tests its compatibility with this determinant/half-height configuration. A six-step core is not ruled out in general; these are concrete restrictions on all its possible longer attached trees.

## 5. LAURENT-CLOSE: actual boundary closure and scale separation

### 5.1 One-variable owner polynomials

Continue in the connected unique-annulus full-record negative-conjugate setting. Assume the exact exterior length vector is affine in the two scales, normalized with short scale 1 and long scale L, namely every record length has the form

    ell_b = a_b + L b_b,    a_b,b_b in K0,

with the actual side-subdivision sums equal to the corresponding parent scale. The priority fixed vectors have rational a_b,b_b. The reference field K0 contains L^2 and all rational directions, is totally real, and L notin K0 by the negative real conjugate. Thus L notin C0=K0(i) either (its real elements are exactly K0), and [C0(L):C0]=2.

For each owner i traverse its source boundary positively. Factor out the first unit direction, and set its initial relative direction height zero. The direction of the j-th record relative to the first is xi_ij z^(h_ij), xi_ij a reference root of unity. The turns determining these relative directions are the actual ANG-FLOW expressions. Define

    F_i(Z) = sum_j (a_b(j)+L b_b(j)) xi_ij Z^(h_ij)
         = A_i(Z)+L B_i(Z)
                in C0(L)[Z,Z^-1],

where A_i,B_i have coefficients in C0. (The letters A_i,B_i in this subsection denote closure polynomials, not the isometry matrices.) Actual vector closure is the equation F_i(z)=0. Multiplication by a monomial or a nonzero reference phase does not affect whether the Laurent polynomial is identically zero.

Let c_i count the actual core corners on owner i. The integer height changes along its boundary are +/-1 at those c_i corners and zero elsewhere, and their sum is zero. The height range therefore satisfies

    max_j h_ij - min_j h_ij <= c_i/2.

Thus after removing an overall Laurent monomial, the degree of F_i is at most c_i/2. This is a bound in terms of actual core incidence, not total word length. A core-free owner has a constant polynomial, which is identically zero from actual closure. In that case the separate coefficient equations are

    A_i=0, B_i=0,

because L notin C0. This gives exact vector balance of the two scale contributions on every core-free owner, even if the global owner motion group is infinite.

### 5.2 Not all closure polynomials can vanish identically

**Nonzero-closure theorem.** At least two owner closure polynomials F_i are nonzero as Laurent polynomials.

Proof. Suppose first all F_i vanish identically. Since L notin C0, their coefficient decomposition implies A_i and B_i both identically zero. Use absolute direction heights in each placement, instead of the relative ones (multiplying each polynomial by the corresponding reference phase and monomial); they are still zero identically.

We now construct a purely formal vector assignment, not a physical dissection. Replace z by 1 in every absolute direction expression. Replace every length a_b+L b_b by a_b X+b_b Y, for arbitrary real X,Y. For the actual reference frames, exterior directions have height zero and are unchanged. All closed owner boundary vector sums at S vanish by the coefficient equalities. They also vanish at T: the actual owner isometry linear parts have phases xi_i z^(lambda_i), with the determinant sign. Because x/pi is irrational, the corresponding identities of directions are identities of height and root-of-unity labels (including the reversal of positive boundary direction for reflecting owners). They remain identities after z=1. The target boundary sum is therefore the appropriate orthogonal transform, with orientation correction, of the source boundary sum.

At each physical shared record segment, the two positively oriented incident boundary vectors cancel, also identically under these substitutions. The lengths and the absolute height are the same, and the phases opposite. In each placement the finite embedded physical graph with record subdivision and parent exterior is a planar cell decomposition of the parent disk into the actual polygonal owners. All its cycle sums are generated by the oriented face boundaries. Since the assigned vector sums on the face boundaries vanish, the vector assignment is exact: choose one vertex coordinate and integrate along graph paths to give formal coordinates to all physical vertices. This uses the topology of the original cell decomposition, not an assertion that the formal coordinates still embed it.

For each owner the two formal coordinate chains are related by one orthogonal map (the evaluated reference linear part at z=1), plus a translation determined by any one corresponding vertex; this follows by integrating the corresponding edge-vector identities around its circle. Their signed areas in positive owner order are equal, with reflections reversing both determinant and traversal. The sum of signed double areas of these formal owner chains equals the formal parent boundary double area, since every internal oriented edge cancels with the reverse edge at the same formal coordinates. This shoelace cancellation remains valid for self-intersecting, degenerate or negatively assigned formal chains.

The parent vector chains are precisely the reference regular polygon boundaries scaled by Y and X respectively: the exterior subdivisions sum to the corresponding full-side scales and all their directions are unchanged. Their signed double areas are thus nonzero reference constants times Y^2 and X^2. Area equality for arbitrary X,Y is impossible, for instance X=1,Y=0. Contradiction.

Therefore at least one F_i is nonzero. With absolute height/direction conventions, the sum of all positive source boundary closure polynomials is identically zero, because internal seam vectors cancel and the actual exterior direction chain closes coefficientwise for the two scales. A single nonzero owner polynomial cannot sum to zero with all others identically zero. Thus at least two are nonzero. Multiplication by the relative direction monomials does not change their nonzero status. QED.

This proof neither applies a real embedding to an unknown nonorthogonal formal motion nor assumes the formal polygons are Jordan. The formal area identity is legitimate precisely because the full physical graph is available and the coefficientwise closure is hypothesized.

Consequences:
- z is a root of a nonzero polynomial over C0(L) of degree at most min(c_i/2) over the nonzero owners.
- If the degree of z over C0(L) is d_z, each nonzero owner polynomial requires c_i>=2d_z, and at least two owners do. Together with HEIGHT-LIFT requiring at least three core owners, this gives c>=4d_z+2.
- If any owner has exactly two core corners then §5.3 below gives d_z=1. In particular a degree greater than one over C0(L) requires every core owner to have at least four core corners, hence c>=12.

These are degree/cycle-complexity relations, not an upper degree bound without a bound on c.

### 5.3 TWO-ARC: exactly two core corners on one owner

Let an owner have exactly two actual core corners. Their epsilon signs are opposite, and its boundary consists of two nonempty polygonal arcs between those distinct intrinsic points, with only grid turns in the interiors of the arcs. Its two direction heights differ by one. After factoring the initial unit direction and a monomial, its closure has the form

    P + z^s Q = 0,   s in {+1,-1},

where P,Q in C0(L) are the net vectors of the two arcs in their respective reference directions. Both are nonzero: a zero vector would make an arc have coincident endpoints, impossible for the two distinct points of a simple owner polygon. Hence its closure polynomial is nonzero of degree one, and

    z^s = -P/Q in C0(L),   |P|^2=|Q|^2.

As z=cos x+i sin x, complex conjugation in C0(L) fixes K0(L), so cos x,sin x and u=tan(x/2) belong to K0(L). IRR-CORE/R6 DFA_ext already gives L in K0(u), whence

    K0(u)=K0(L),   [K0(u):K0]=2.                    (TWO-FIELD)

This does not assert x itself is algebraic as a real radian value; it concerns z or the tangent-half-angle parameter.

There is an exact useful norm obstruction. Write

    P=P0+L P1, Q=Q0+L Q1,   Pj,Qj in C0.

Using the genuine real embedding of K0(L) and |P|^2=P conjugate(P), split the norm equality in the K0 basis 1,L:

    |P0|^2-|Q0|^2 + L^2 (|P1|^2-|Q1|^2) = 0,
    Re(P0 conjugate(P1)-Q0 conjugate(Q1)) = 0.

These equations are over K0. In particular if P=alpha p, Q=gamma q, with p,q nonzero in C0 and alpha,gamma nonzero real scale factors in K0(L), then

    (alpha/gamma)^2 = |q|^2 / |p|^2.

The right side belongs to K0 and is totally positive under every real embedding of K0. To justify strict positivity, write p=a+i b with a,b in K0; its squared norm is a^2+b^2, and each embedding is injective so the two coordinates cannot both vanish. The same applies to q. We obtain:

**TWO-SCALE ARC obstruction.** If the two actual bridge arcs between an owner's two core corners have net displacement in distinct pure-scale lines alpha*C0 and gamma*C0, respectively, and the square of their scale ratio is outside K0 or has a negative real conjugate in K0, the configuration is impossible, irrespective of arc lengths and owner words.

A sufficient way to obtain these scale lines is for all record lengths in one arc to belong to alpha K0 and all in the other to gamma K0; each interior turn is a grid turn, so the net reference vectors do belong to those lines. More general mixed-length arcs can satisfy a pure-line condition by cancellation of one coefficient. One must check that cancellation, not assume it from the endpoints of the arc alone.

### 5.4 Locally finite invisible-angle set

Combine the nonzero-closure theorem with BLOCK-PACK. Fix regular parents, k, a fixed positive affine-length vector as above (or a finite set of such vectors), connected full-record unique-annulus profiles, and consider all their actual x choices as a signed cotree flow in (-pi,pi). For every epsilon>0, the possible x at grid distance >=epsilon form a FINITE set.

Indeed CORE-FIN bounds Q_rec uniformly on that set. For each owner take relative heights with initial height zero. Its rational direction phases range over a fixed finite group, its lengths over the fixed finite alphabet, and its turn coefficients over the finite ANG-FLOW alphabet. With bounded Q_rec, only finitely many relative Laurent polynomials can arise: even the crude bound |h_ij|<=Q_rec suffices. At least one is nonzero for each solution, so all possible z lie among the finitely many roots of finitely many nonzero polynomials. Since x is in (-pi,pi), z determines x uniquely there.

Thus every actual irrational core angle is isolated in the set of possible angles, and the only possible accumulation points of that set are the finitely many rational grid values. The same conclusion holds for the corresponding tangent-half-angle parameters on bounded subintervals. It is stronger than mere algebraicity or countability of the parameter. It still allows a sequence of algebraic angles approaching a forbidden rational grid value, and does not establish that the total possible-angle set is finite.

## 6. Application to triangle/nonagon

Use the pinned R2/R4/R5/R6 residual: W=4, three tip groups X,Y,Z with one triangle tip and three nonagon tips each, flats (0,2,2), all long; two disks and one annulus with pure two-nonagon-tip circuit of order-nine rotation. Nonagon side 1, triangle side L, l=L-1, s=l/2. The record alphabet is {1,s,l}. Independent Theorem 2 gives original full coverage. The grid is pi/9=20 degrees. The reference field has the negative conjugate of L^2 established in B7/B9. We retain the exact R4 A/B1/B2 reaches and R6 branch/core restrictions.

### 6.1 Uniform nonsharp and bounded-core finiteization

The diameter bound D0=2.924 and delta=1 work (R5 exact enclosures give 2.92380<D_true_upper<2.92382 and 3.7784<L<3.77841). In BLOCK-PACK take s_count=3, t<=53. On bridge runs t<=17 and eta=20 degrees. Thus:
- all full-record witnesses with bounded actual c are subject to one computable finite record-count bound;
- all angle-separated subclasses are finite algebraic decision problems;
- every unbounded-complexity sequence must have x tending to a multiple of20 degrees, with a diverging sharp macro chain;
- all possible actual irrational x values are isolated away from the 20-degree grid.

This uses exact fixed exterior lengths, not a numerical grid approximation of an unknown motion angle. It does not resolve the grid-limit degenerations.

### 6.2 Scale tests on actual owner boundaries

Every core-free owner has coefficientwise vector closure. Since the two nonunit lengths are proportional to L-1, this gives separately

    sum_(unit records) xi = 0,
    sum_(nonunit records) w_j xi = 0,
    w_j=1 for l, 1/2 for s,

where xi are its relative directed rational-grid phases. These are exact vector equations in C0. In particular a core-free owner cannot have exactly one unit record, or exactly one nonunit record. If there are exactly two of one scale group they must be equal length with opposite directions. Three consecutive exterior nonagon sides of one owner have a nonzero directed unit-vector sum, so a core-free owner containing that exterior path requires additional unit records beyond those three. This last consequence is about all intrinsic boundary records, not just exterior ownership.

For an owner with exactly two core corners, the two arcs cannot be purely unit versus purely nonunit (arbitrary l,s mixtures in the latter). Indeed (L-1)^2=L^2+1-2L is notin K0, since L^2 in K0 and L notin K0. TWO-SCALE ARC excludes the configuration. The stronger norm test also applies if their scale purity is obtained by cancellation rather than by the literal length lists. Every actual core edge has at least one unit adjacency by the R6 pure-circuit argument, so this test is relevant to the core incidence labels; one may not infer the entire bridge arc's scale from that local adjacency.

If any core owner has exactly two such corners, TWO-FIELD gives K0(tan(x/2))=K0(L). If c=6, the minimal-core geometry of §4.3 applies; in split A/B1 both placements' exterior anchoring fixes the half-height options to +/-1/2. No elimination of all higher core words or all quadratic parameters is asserted.

### 6.3 New exact terminal restrictions in the zero-flat disk X

This is a branch-class exclusion independent of all word lengths. Suppose the group X with zero refined flats is one of the two disks, as in A/B1 and in B2 when the annulus is Y or Z. Its local resources are p=q=1 by ANGLE/EULER; its triangle tip X is unsplit (R4 and R6 split-tip forcing). Therefore its sole source resource is one internal trivalent branch U. Its three nonagon tips form an actual open endpoint path with the two ends attached to X via its two crossing flags, by R2 §4.2. Call those endpoint tips A,C and the middle tip B. These letters denote the order of the endpoint links, not necessarily consecutive polygon vertices. The middle tip B has two same-cap flags, while A,C each have one crossing flag. All flags in this group have record length 1.

The nonagon resource q=1 has just two possibilities: one trivalent internal branch V and no split tip, or one simple split nonagon tip and no internal branch. All other tips are unsplit. Follow actual corners with their two regular collars until the first special physical stop, as in R4 CORN. Their first-stop traces are finite, and distinct terminal sectors follow from reversal of their ordinary paths. A same-level trace complements the sector angle, an opposite-level trace preserves it. An unsplit nonagon corner has angle140, triangle X angle60.

**Case V internal.** All three nonagon tips are unsplit. None can stop at the unsplit triangle tip (140 cannot fit 60), nor at a convex same-level exterior tip (its sector would be 220). Thus each terminates either at U as a 140 sector or at V as a 220 sector. At most two 140 sectors fit U and at most one 220 sector fits V, so precisely two reach U and one reaches V. The X corner cannot reach U (a 300 sector would not fit with the two 140 sectors), and cannot stop at any unsplit nonagon tip with a different exact angle. Hence it reaches V as a 60 sector. The remaining sectors at U,V are both 80 degrees. The terminal inventories are exactly

    U (triangle): 140, 140, 80;
    V (nonagon): 220, 60, 80.

The pure middle tip B CANNOT be the one terminating at V. At the trivalent V the 220 and 60 sectors share an actual adjacent band ray. The 60 sector came from X, whose two flags are crossing bands. The 220 sector thus must have one of these same crossing band IDs. B has neither. (R4 COLOR actually proves equality of band IDs, stronger than numerical length equality.) Therefore B traces to U; the other sector there is one of A,C. The remaining endpoint tip reaches V.

Also neither X cross can be a direct congruence: the X-owner would then map X itself to the endpoint of the whole nonagon exterior side, where its local sector is exactly 60. In this internal-branch case that nonagon tip is unsplit and has exact sector 140, impossible. Thus BOTH crossings require at least three congruence steps, not merely one of them as in the earlier general direct-cross obstruction.

**Case split nonagon tip.** The two unsplit nonagon tips cannot stop at the same level (no internal branch and a convex exterior cannot receive 220). They both trace to U as 140 sectors, leaving its third sector 80. X cannot trace to U as 300, hence reaches the sole split nonagon tip as 60. Its other sector has angle 140-60=80. A simple split exterior root has two real sectors, each touching an exterior ray. The X trace has two crossing band flags, so at the split tip one of its incident exterior flags must cross. B has no cross flags. Thus B cannot be the split tip; it is unsplit and traces to U. The split tip is A or C. Its two sectors are 60 and80, and its first inward ray has unit length. The 80-sector trace between U and the split root is the remaining edge-chain of the disk spine after its three leaf arms; this also follows by reversing the already occupied terminal traces. No other physical resource remains.

This proves the following uniform exclusion: **the middle pure nonagon tip of X's disk is never split, never terminates on the nonagon branch, and every profile assigning it either role is impossible.** It also closes all profiles combining an internal nonagon branch in X with a direct X crossing.

In the split B1 case of R4, the annulus is split Y, X and Z are disks, all four owners have exterior arcs in both placements, and unsplit Z has no unit reach, so cannot be a three-whole-nonagon-side owner. If X has the internal nonagon branch case just analyzed, X has no direct cross, so by R4 THREE-SIDE it cannot be a three-side owner either. At most one split-Y owner has three sides (R4). Since nine sides distributed among the four owners require at least one three-side owner, it is exactly one of the split-Y owners, and the sorted side-count distribution is forced to be (3,2,2,2), eliminating (3,3,2,1) in this subclass. This is a physical anchor restriction, not a deduction that the remaining split-owner placement is impossible.

The annular X case in B2 has p=q=2 and is not covered by this disk proof. Nor does this proof exclude the remaining two terminal cases themselves.

## 7. Application to square/octagon, connected W=2

Use B8 §7.5, B9 §3 and R5/R6: one disk and one nonidentity-rotation annulus, complete original coverage, reflecting exterior and infinite actual relative linear image. The fixed record alphabet is {1,r,a}, a^2=2(1+sqrt(2)), r=a-1, grid pi/4. The actual upper diameter is less than 2.614, delta=1, and the negative real conjugate is 2(1-sqrt(2)).

The finiteization statements use s_count=3, t<=23, bridge t<=7 and eta=45 degrees. They give exact finite decision for angle-separated or bounded-c subclasses. An unbounded sequence must tend to the 45-degree grid with a sharp diverging chain at some special physical site. The nonidentity core requirement still has the B9 torsion restrictions (visible rotation order4 or8 and core order2 or4). HEIGHT-LIFT additionally requires the reflecting half-height stabilizer in the core support itself. No appeal is made to the full exterior Witt form, which was already known split.

A core-free owner has the exact two coefficient closures obtained by substituting record lengths 1, a-1, a into its rational-grid direction sums. An owner with exactly two core corners cannot have the two bridge arcs separated into two different monochromatic length types among 1,r,a, or more generally displacements in the corresponding distinct pure-scale lines. Check the three ratios:
- a^2 has a negative conjugate;
- r^2=a^2+1-2a is outside K0;
- r^2/a^2=(1-1/a)^2=1+1/a^2-2/a is outside K0 (since a^2 in K0 and a notin K0, 1/a notin K0).

Hence all these scale-separated two-arc profiles are completely excluded, for arbitrary bridge arc word lengths. This is an exact algebraic test of a proposed owner-boundary color organization, not an assertion that all admissible W=2 profiles have that organization.

One can also apply BLOCK-PACK whenever a finite special-angle feasibility analysis of a chosen macro skeleton gives positive margins for all core sectors. We have not derived those margins for all remaining skeletons. In particular neither the sharp limit nor every actual mixed-scale closure is excluded. The other W regimes remain outside the present original-coverage application, and no d(4,8)=5 claim is made.

## 8. Application to hexagon/octagon

Use the R6 §7 ledger. W=0,2 closed; surviving profiles have one annulus and disks, N connected. Write long hexagon side L and short octagon side1, L^2=4(1+sqrt(2))/(3sqrt(3)), with negative real conjugate. The grid is pi/12 (15 degrees).

The two-flat tip-free annular regimes of R6 §7.1 have singleton half-turn circuits and hence original full coverage. In particular the W=6 extra-O residual of R6 §7.4 has the exact four-split-side inventory, and the W=4 extra-O H-annulus residual of §7.3 has its exact one-split-side-each inventory. Their lengths belong to the fixed finite set

    {1, 1/2, L, L/2, (L-1)/2}

(with only the values actually present retained). All are positive, so a common positive delta is obtained from this fixed vector. In either inventory we can use s_count<=5, t<=71, bridge t<=23 and eta=15 degrees. CORE-SIZE, CORE-FIN and the sharp-grid limit reduction apply, with a diameter upper bound given by the octagon circumdiameter. The invisible-angle set is locally finite away from the 15-degree grid. Some other R6 surviving inventories do not yet have a fixed length vector; a uniform delta would be needed there. Original coverage from a nonidentity half-turn is not a claim that such a length lower bound always holds.

The length types fall into three scale classes: {1,1/2}, {L,L/2}, and {(L-1)/2}. The squared ratios between different classes are, up to nonzero K0 squares, L^2, (L-1)^2 and (1-1/L)^2. The first has a negative conjugate, and the others are outside K0 by the same field argument as for square/octagon. TWO-SCALE ARC therefore excludes any exactly-two-core-corner owner whose two arc displacements belong to different such pure-scale lines. Core-free owners instead satisfy separate vector closure for the two coefficient scales of all these record types.

There is an additional simple incidence constraint on the specific W=6 extra-O inventory. Both annular singleton flats are on H and each splits a full side into two equal L/2 records that pair. There are two distinct such bands, one per singleton boundary circuit. At every actual intrinsic core corner one adjacent record is from the first singleton band and one from the second: the two sides of the annular spine core are the two distinct boundary walks. The other endpoint of each occurrence of either band belongs to one of the pure H disk groups (the tips of that split side), not to the annular core. Consequently no such record has two core endpoints. Each core owner with c_i corners therefore has at least c_i DISTINCT intrinsic records from EACH of the two singleton bands, and at least 2c_i total records of length L/2. Since c_i is even and c>=6 by HEIGHT-LIFT, every core owner has at least four such records and the system has at least twelve such distinct occurrences. This tests any proposed short core or owner incidence profile and excludes those failing the band count. It is not a uniform bound on the number of these occurrences.

In the W=4 extra-O H-annulus residual, the singleton B circuit contributes a whole L-band on one side of every core edge. The other side is in the two-tip circuit with long and proper residual flags. The same scale and height tests apply with the actual labels. We do not replace the proper residual lengths by L to repeat R6's already-proved all-long two-branch contradiction.

No remaining (6,8) inventory is claimed fully closed here. The new finiteization and algebraic restrictions identify finite subclasses and the exact kind of sharp core degeneration still to control. The prior four-piece Jordan/polygon threshold equivalence from R5 is unchanged.

## 9. Verification and classification ledger

The analytic proof of BLOCK-PACK uses only elementary compactness, local crosscut separation, Euclidean infinitesimal motions and explicit monotone-projection/radial estimates. The effective epsilon argument is a termination proof via real quantifier elimination, not an executed large instance. In particular no approximate numerical experiment is used as a proof of the packing lemma or of nonexistence of a regular dissection.

The field calculations in §§5–8 use L^2 in the totally real reference field and L outside it; every norm equality is an actual two-arc closure identity before coefficient splitting. The nonzero-polynomial proof uses only formal signed areas after explicitly reconstructing the shared vertex coordinates. It is not an assumption of physical feasibility of the formal substitutions. The small terminal-case proof in §6.3 uses actual band-ID adjacency and the pinned finite corner tracing, not equality of numerical lengths alone. The macro-chain sharp-limit result retains the distinction between an intrinsic owner boundary run and a vertical endpoint-graph chain.

The candidate set remains

    C12 = {(3,4),(3,5),(3,6),(3,8),(3,9),
           (4,5),(4,6),(4,7),(4,8),(4,10),
           (5,6),(6,8)}.

Dudeney (3,4) is the inherited exact minimum4; the other eleven are not completely classified.

| Priority | Current range | New R7 scope |
|---|---|---|
| (3,9) | [4,8] | bounded-core/nonsharp finite decision; isolated possible angles away from grid; pure-scale arc exclusions; X-disk terminal and direct-cross exclusions, B1 side-count reduction |
| (4,8) | [4,5] | connected W=2 bounded-core/nonsharp finite decision, isolated angles, lifted reflection and all differing pure-scale two-arc exclusions |
| (6,8) | [4,7] | exact fixed-length full-record subclasses finitely decidable with core count or sector margin; pure-scale tests and two-flat core incidence restrictions |
| Other eight unresolved | unchanged | general theorems conditional on the stated coverage/topology/length hypotheses |

The main new positive result is a uniform bound with a finite length/turn alphabet and a positive nonreversal margin. It directly answers one portion of the previous round's open finiteization question and does not require all directions to be finite. In the unique-annulus regular residuals the only remaining mechanism for unbounded complexity is now a diverging sharp core chain at a finite special-site pattern, with its angle approaching the rational grid. To complete the finiteization one must rule out these sharp-limit families, find a realization-preserving shortening there, or prove that every surviving sharp limit is algebraically incompatible with the actual closure/area conditions. The finite angle-separated decision and locally finite algebraic parameter result do not by themselves settle the global nonexistence problem.

No new complete pair-level exclusion, new unrestricted numerical lower bound, Lean run, independent referee audit, or completed QE census is reported. Only ROUND-07.md is added to the existing theory branch. All earlier theory rounds, other math research branches, main and Context remain read-only.
