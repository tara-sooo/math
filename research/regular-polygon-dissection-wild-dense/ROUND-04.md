# Dense wild-boundary Round 04 — rank-two line capacity, radial vertex charges, and the limits of countable replacement

2026-12-15 JST. Ordinary paper proofs, including explicit obstruction examples to proposed intermediate lemmas. No Lean verification or independent referee certification. Continue only the full-plane translation-closure lane.

## 0. Results and scope

Retain the exact compact-cover model and reductions of [R1–R3, D1–D3]. A hypothetical counterexample with distinct equal-area regular hosts S,T and total interior-component count <=3 has exactly three regular closed, hole-free cores with connected nonempty interiors, three distinct motions, and at least two non-Jordan cores. Reflections and positive-area boundaries are permitted. The main dense-regime theorem, including the general exactly-two-wild case, remains OPEN.

New results:

* **RANK-TWO-FLUX.** Suppose the actual group has finite orthogonal-part group and the normal projection of its translation subgroup for a chosen actual line orbit has Z-rank two. If the relevant boundary union is compact of zero planar area, its boundary-slice capacity on that actual line orbit is o(N). More generally rank r gives o(N^(r-1)) for zero-area compact sets and an explicit area-dependent upper bound. Combine rank two with D3 LINE-FLUX-GROWTH to get exact same-orbit signed cancellation and zero infinite-ray mass, not a Haar/whole-plane cancellation. With a finite-order pair it suffices that the THIRD boundary have zero area, even if it has infinite length and the other boundaries have positive area. A nonzero signed imbalance in rank two forces a quantitative positive boundary area. No rank-two projection hypothesis is silently deduced from full-plane density.
* **APOTHEM-PROJECTION.** For an even-sided regular parent, exact signed line cancellation on all actual affine-line orbits of ONE linear direction orbit forces 2d times its apothem into the actual normal-shift subgroup, where d is the number of its outward normals in that direction orbit. The parent center cancels. A normal-fixing reflection can at most introduce a factor of two. For odd parents whose outward and inward direction counts differ in that orbit, cancellation is impossible. This sharpens D3 LINE-SCALE, which used all direction orbits and the total field span.
* **ALIGNED-EXCLUSION.** Apply these results to all-direct finite rotation group of order Q in {5,8,10,12}, in the normalized axes with the second offset t on the real axis. If both parents have a side normal parallel to that axis and both have even side count, then a rank-two zero-boundary-area hypothesis gives a contradiction for EVERY distinct pair, including the cyclotomic exception (4,12). More generally for even Q an odd parent with gcd(j,Q)>1 also has apothem in the same quadratic-field scale, and the (3,6) exception is excluded when both qualify. For Q=5 an aligned odd parent alone is impossible under the same boundary-area hypothesis. In the exactly-two-wild case the hypothesis is just area(frontier C)=0; without it the indicated configurations force positive-area third boundary. For the mixed crystallographic full-density cases q=3,4,6, normals along or perpendicular to the reflection direction have rank two; the mixed q=3 aligned odd-parent obstruction is also explicit.
* **NEUTRAL-VERTEX.** Four-probe vertex capacity need count only non-antipodally-neutral boundary germs, not all contacts. A half-plane germ is neutral; even an ordinary cusp may be neutral if its antipodal occupancy is direction-independent. Sublinear defective-contact capacity restores D3's finite-stabilizer angle congruence and the exact angular jump ledger on that individual point orbit. If the two parent side-direction families have disjoint actual linear orbits, each parent's congruence holds separately. Finite-order-pair contraction restricts the capacity to the third core's nonneutral contacts alone.
* **CYCLIC-RADIAL-VERTEX.** This is an independent complete exclusion for an additional exactly-two-wild subclass, with NO boundary-length or boundary-area hypothesis and NO finite-linear-group hypothesis. Let H=<g> be the finite relative pair, and C the Jordan third disk. If C is antipodally neutral at all points of its frontier lying in the finite set H Vert(S,T) union h^-1 H Vert(S,T), there is no witness. In fact each H-orbit of parent vertices would satisfy r/m=s/n exactly, not just an integer congruence. Choose a common interior fixed point O of g (D1), and compare the radial antipodal direction with arbitrary directions in the cyclic four-probe equation. The normalized vertex squared-radius distributions about O would agree. Their first two moments recover the circumradius because O is interior to both parents. Distinct equal-area regular polygons have unequal circumradii. This is a new finite-orbit geometric contradiction. Any remaining exactly-two-wild witness has nonneutral C germs at specific transformed parent vertices, and at least two distinct unbalanced radial levels. Ordinary half-plane regularity at the finite test set is sufficient for exclusion, even if C is wild elsewhere in its metric geometry.
* **RANK-THREE-CAPACITY-EXAMPLE.** There is a zero-area Jordan curve and an actual full-plane-dense group generated by a seventh-turn and a translation, for which the raw boundary-slice capacity of one actual line orbit has unbounded limsup B_N/N. Thus Jordanity, null area, finite pair order, finite Suslinianity, and full density alone do NOT imply the desired sublinear capacity when the projection rank is higher. For rank two, positive-area compact sets can likewise have linear raw capacity for a suitable initial line phase. These are boundary-capacity counterexamples, NOT three-piece dissections. The actual cover constraints are indispensable for any general improvement.
* **RELATIVE-BLOCK-COMPRESSION.** D3 COUNTABLE-ONE-SIDED extends by contracting all connections already achievable through retained faces, rather than merely contracting forced blocks. This covers some double-infinite-incidence configurations: only finitely many distinct retained-graph components need be incident in the selected color per orbit, even when infinitely many individual forced blocks are incident. A relative version leaves selected difficult orbits unchanged.
* **SYMMETRIC-DOUBLE-INFINITE-OBSTRUCTION.** An explicit finite Jordan overlay with a reflection-invariant free rectangle, two connected regular closed hole-free colors, null forced blocks of both colors, and port accumulation at two exceptional points admits NO connected Jordan replacement preserving forced labels and reflection invariance in the free rectangle, even by simultaneous rerouting. This refutes the proposed purely topological double-infinite replacement lemma under those overlay hypotheses. It is NOT a cyclic dissection counterexample: it violates the actual cyclic vacancy condition, which is made explicit in §6. The remaining problem must use that extra condition (or other actual source/target geometry), rather than just D3's overlay topology and finite symmetry.

The all-three-wild no-finite-order-pair full-density regime has infinite linear rotation group (§2.5), so RANK-TWO-FLUX with finite linear group does not solve that regime. NEUTRAL-VERTEX applies there, but defective-contact capacity is not known to be sublinear. Neither whole-plane measured cancellation nor the examples here are used to infer cancellation on an arbitrary singular actual orbit. No unconditional dense-regime side-count bound, no general exactly-two-wild exclusion, and no noncongruent regular-host dissection counterexample are claimed.

Parallel branch [R6] has further advanced the proper nondiscrete regime, including certified period bounds, finite unsigned vertical-geometry enumeration, and a remaining word-length/denominator bottleneck. It is not imported as a full-density theorem.

## 1. Rank of actual normal projection and slice counting

### 1.1 Actual translations and finite direction classes

Normalize the first motion to id. Let G be generated by the other actual motions, and let Q(G) be its orthogonal-part group. In this section assume Q(G)=Q is finite. Write Lambda for the subgroup of translation vectors of actual elements of G. It is a finitely generated torsion-free abelian group: choose one representative r_A for each A in Q, including r_I=id. On reading a word in the finite generators and inverses, write the current map as tau_lambda r_A. Each additional generator updates the translation by an element of a fixed finite set of translation increments (using the finitely many pairs of representatives and generators; equivalently the elementary finite-index Schreier argument). Thus the translations are generated by a finite set. The normality of the translations gives A Lambda=Lambda for each A in Q.

Fix one oriented affine line (ell,n), with unit normal n, and support coordinate s=n dot x for x in ell. Its actual orbit is the set of distinct oriented lines k(ell,n), not a set of formal word occurrences. Define

    P_n = {n dot lambda : lambda in Lambda}.

It is a finitely generated additive subgroup of R; choose a Z-basis u_1,...,u_r. These reals are Q-linearly independent, and signs can be chosen so u_1>0. The projection for any normal A n has the same subgroup, because A^-1 Lambda=Lambda. Full-plane translation closure implies the closure of P_n is R, so r>=2. There is no general upper bound r<=2 from density.

For fixed A in Q, the oriented lines reached by a word of length at most N, with linear part A, have support coordinates in

    s_A + sum_(j=1)^r k_j u_j,
    |k_j| <= M_N = c N+c_0,                              (1.1)

where s_A is the support of r_A ell, c>=1 and c_0 are fixed nonnegative integer constants. Indeed decompose the map into a translation and r_A as above; the finite increment set, projected on any of the finitely many normals, has uniformly bounded integer coordinates in this basis. This applies as well to the sets O_N of D3 §3: they start from finitely many original rim line states in the same actual orbit. Choose a fixed finite word to each starting state and increase c_0 to cover their lengths. Duplicates of physical oriented lines are removed in O_N; (1.1) is only an upper cover and may overcount.

### 1.2 A compact-set slice lemma

Let K be any bounded compact set of the plane (not necessarily a curve). For each normal A n put

    f_A(s) = H^1(K intersect {x : (A n) dot x = s}).

Using a fixed unit tangent coordinate, f_A is a bounded nonnegative function supported in a bounded interval. It is upper semicontinuous: if s_j->s, the pointwise limsup of the indicators of the corresponding slices is bounded by the indicator of the limiting slice, by closedness of K; integration over a common bounded tangent interval and the reverse Fatou inequality give the assertion. Fubini gives

    integral_R f_A(s) ds = area(K).

Periodize with period u=u_1:

    F_A(t) = sum_(m in Z) f_A(t+m u).

This is bounded upper semicontinuous on the circle of circumference u, since only finitely many terms matter on any compact fundamental interval enlarged slightly. Its integral over one period is area(K).

For v=u_2, the ratio v/u is irrational. For any continuous u-periodic function F,

    (1/(2M+1)) sum_(k=-M)^M F(t+k v)
       -> (1/u) integral_0^u F                         (1.2)

uniformly in t. For completeness, a nonconstant Fourier monomial has average bounded by 2/[(2M+1)|1-exp(2pi i l v/u)|], and trigonometric polynomials approximate continuous circle functions uniformly. For a bounded upper semicontinuous F, take continuous majorants with integrals decreasing to its integral: for instance F_j(t)=sup_s(F(s)-j dist(t,s)) is continuous Lipschitz, decreases pointwise to F by compactness and upper semicontinuity, and bounded convergence applies. Hence the uniform upper limit in (1.2) is at most the stated integral average for F_A. No lower uniform bound for an arbitrary upper semicontinuous function is asserted.

Sum the line-slice capacities for the states in (1.1). First extend the k_1 sum to all integers, which increases the nonnegative sum and gives F_A. Then use (1.2) in k_2, uniformly in the other shifts. Summing over the remaining r-2 integer coefficients and over the finite representatives gives

    limsup_(N->infinity)
       [sum_((ell',n') in O_N) H^1(K intersect ell')]
          /(2 M_N+1)^(r-1)
       <= |Q| area(K)/u.                               (1.3)

Distinct oriented normals or lines may have been overcounted, which is harmless for this inequality. In particular for area(K)=0 the slice sum is o(N^(r-1)). For r=2 the upper bound becomes

    limsup_(N->infinity)
       (1/N) sum_((ell',n') in O_N) H^1(K intersect ell')
       <= (2 c |Q|/u) area(K).                          (1.4)

This proves the compact-set capacity lemma. Only compactness, null planar area when invoked, actual finite projection rank, and elementary equidistribution were used. It permits line intersections of positive one-dimensional measure with no intervals and does not replace meagerness by a measure-zero assertion.

### 1.3 RANK-TWO-FLUX: same-orbit consequences

Let B_N be D3 §3's total boundary-slice capacity in the two tagged placements for the chosen actual oriented line orbit O, and let

    Delta(O)=L_S c_S(O)-L_T c_T(O).

The stationary germ law on the counting-times-arclength measure of THIS orbit has infinite-ray masses m_+,m_- with

    m_+-m_-=Delta(O),
    B_N >= (N+1)(m_++m_-).                             (1.5)

Use (1.4) on K_S=union_i frontier A_i and K_T=union_i frontier(f_i A_i). If r=2 and both boundary unions have zero area, B_N=o(N). Hence m_+=m_-=0 and Delta(O)=0. This is complete almost-everywhere finite return in the chosen stationary law on this actual orbit, not just global measured balance.

More generally let Z be the common area of these two boundary unions. They have equal area: within a host the union of the regular closed cores' frontiers is precisely the host minus the disjoint union of their interiors (a core frontier cannot meet another core's interior), and the sums of the three interior areas agree by isometry. Thus (1.4)–(1.5) imply

    |Delta(O)| <= m_++m_- <= (4 c |Q|/u) Z.             (1.6)

In particular a nonzero signed line imbalance forces Z>0 and the explicit lower bound Z >= u |Delta(O)|/(4 c |Q|).

If two motions have a finite relative order q, normalize them to id,g, with third motion h and third core C. D3 §3.3 counts only C and hC boundary contacts:

    B_N(C) >= floor(N/(2q+1))(m_++m_-).

Both third frontiers have the same planar area Z_C. Hence at rank two,

    m_++m_- <= (4 c |Q|(2q+1)/u) Z_C,
    Z_C >= u |Delta(O)|/[4 c |Q|(2q+1)].                (1.7)

In particular area(frontier C)=0 gives zero infinite-ray mass and exact signed line balance, even if H^1(frontier C)=infinity and even if the other two boundaries have positive area. By R2 WILD-LOCUS this applies to the finite-order pair of the exactly-two-wild setting.

The constants c,c_0 are constructive from actual words/representatives/basis in (1.1), and no claim of optimality is made. The same proof applies to every actual affine-line orbit with the same linear direction orbit as n; its finite starting-line choices only change c_0. The Haar-normalized line-strip coupling of D3 §2 is NOT used in (1.5)–(1.7).

## 2. Regular polygon consequences of actual line balance

### 2.1 APOTHEM-PROJECTION: one direction orbit suffices for even parents

Fix the finite linear direction orbit D=Q n of an outward unit normal n of a parent P, and suppose Delta(O)=0 for every actual oriented affine-line orbit whose normals belong to D. CORE §6's irrationality of the side ratio of the distinct regular parents gives separately

    c_S(O)=c_T(O)=0.                                   (2.1)

Let P have even side count j and apothem rho, with center c_P. Its outward normal set is centrally symmetric. Put d=|D intersect N_P|>=1, where N_P is the set of its outward normals.

Define the actual additive normal-shift subgroup

    P_n^* = {n dot t_k : k(x)=A_k x+t_k in G, A_k n=n}.

Composition/inversion of normal-fixing maps proves it is additive. P_n subset P_n^*. A plane orthogonal map fixing the oriented unit vector n is either id or a reflection across its span. In the latter case k^2 is a translation with normal shift 2 n dot t_k. Therefore

    P_n^* subset (1/2) P_n,

and P_n^*=P_n if all motions are direct. Two oriented lines with normal n belong to the same actual affine-line orbit exactly when their signed supports differ by an element of P_n^*.

For each n' in D choose an actual map k_(n') with A_k n=n'. Pull an oriented line of normal n' back to normal n by this map. Its new support is its old support minus n' dot t_k. For each n' in D intersect N_P there are exactly two signed parent side-line occurrences with normal n': the outward orientation of the side with outward normal n' and the inward orientation of the opposite side. Their pulled-back supports are

    s_(n')^+ = n' dot c_P + rho - n' dot t_k,
    s_(n')^- = n' dot c_P - rho - n' dot t_k.

They have opposite charges. There are no other parent occurrences in D because j is even. By (2.1) the two finite multisets of support classes in the additive quotient R/P_n^* agree, counting multiplicities. Sum their classes. All center and representative-offset terms cancel, so

    2 d rho in P_n^*,   hence 4 d rho in P_n.           (2.2)

For direct motions the sharper 2 d rho in P_n holds. This is actual subgroup membership with a bounded integer factor, not just membership in the closure, and it holds for a SINGLE balanced linear direction orbit. In particular rho belongs to the Q-linear span of P_n, independently of the center location. Rank-two-flux supplies the required balance if the relevant boundary area vanishes.

For an odd parent, a simpler necessary condition is

    |D intersect N_P| = |D intersect (-N_P)|.            (2.3)

It follows by summing that parent's individual signed counts over the finitely many parent side-line orbits in D. If these counts differ, at least one actual line orbit has nonzero c_P, and by the irrational side ratio its Delta is nonzero. Thus rank-two-flux gives a contradiction under the relevant null-boundary-area hypothesis, or the positive-area bound (1.6)/(1.7) otherwise.

In particular for an all-direct rotation group of odd order Q and an odd j, no rotation in this group sends an outward normal n of the j-gon to a negative of another outward normal: the needed multiplier -exp(2pi i k/j) has even order. Consequently (2.3) fails for D=Q n. This uses the actual linear orbit, not all directions in its closure.

### 2.2 Aligned all-direct groups of quadratic real rotation field

Suppose all motions are direct with finite linear rotation group of order Q0. In the full-density setting Q0 is noncrystallographic by R3. At least one normalized generator is a nonidentity rotation; choose it as g, put its center at the origin, and rotate axes so the nonzero offset t of the other generator h is positive real. If that offset were zero both generators would fix the origin, impossible for full translation closure. Every group offset belongs to

    t Z[zeta_(Q0)],   zeta_(Q0)=exp(2pi i/Q0),

by elementary composition and inversion. In particular for a unit normal parallel to t the normal translation projection belongs to t K, where

    K=Q(zeta_(Q0)+zeta_(Q0)^-1).

For Q0=5,8,10,12 this is respectively the real quadratic field Q(sqrt(5)), Q(sqrt(2)), Q(sqrt(5)), Q(sqrt(3)). The finitely generated projection has rank <=2 and, by full density, rank exactly 2. The same rank applies to its entire linear direction orbit.

Assume each parent has at least one outward normal parallel to t (either sign). If the relevant boundary-area hypothesis of §1.3 holds, all line orbits in those chosen direction families balance. For an even parent (2.2) gives rho/t in K. This already has a strong consequence for two even parents:

    L_S/L_T = (rho_S/rho_T) tan(pi/m)/tan(pi/n).

The tangent factors lie in finite real cyclotomic fields; hence the side ratio would be in a finite real cyclotomic field. By CORE §6 only the possible exceptional pairs (3,6),(4,12) remain. For two even parents the only one is (4,12). But the equal-area apothem ratio of square to dodecagon obeys

    (rho_4/rho_12)^2 = 3 tan(pi/12) = 3(2-sqrt(3)),
    rho_4/rho_12 = (3-sqrt(3))/sqrt(2).

It belongs to none of the four K listed above. For K=Q(sqrt(2)) or Q(sqrt(5)) its square is already outside K; for K=Q(sqrt(3)) the displayed ratio would put sqrt(2) in K. Thus even (4,12) is impossible.

There is a useful extension to odd parents when Q0 is even and d=gcd(j,Q0)>1. The orbit D of an aligned outward normal is invariant under negation. The outward and inward direction occurrences each have cardinality d; the outward subset consists of a coset of the cyclic subgroup of order d of unit rotations, and its vector sum is zero since d>1. The inward subset has zero sum as well. Pull all signed side-line supports back as in §2.1 and sum their classes. The center terms therefore cancel even though the outward and inward direction subsets need not coincide. The remaining representative-offset terms are in t K, since the actual offsets are in t Z[zeta_(Q0)] and the normals are rotations of the aligned axis. Also P_n^*=P_n subset t K. Thus 2d rho is in t K and again rho/t in K.

It follows that if BOTH parents are even or are odd with d>1 in this even-Q0 case, all distinct pairs are excluded by the same cyclotomic argument: (4,12) was handled above, and the remaining possible (3,6) can qualify only at Q0=12 among the even listed Q0 (the triangle needs d>1). Its apothem ratio satisfies

    (rho_3/rho_6)^2 = 2/3,

whose square root is not in Q(sqrt(3)) (otherwise sqrt(2) would be in that field). Thus the exceptional pair is excluded also.

For Q0=5 an aligned odd parent alone contradicts (2.3); with two aligned parents, the even-even argument covers all remaining cases. These are exact exclusions. In the exactly-two-wild case the required boundary-area hypothesis is ONLY area(frontier C)=0, since its finite-order pair is known. Without this null-area hypothesis the same arithmetic shows that at least one of the rank-two line orbits tested above has nonzero Delta, so (1.7) forces the third Jordan boundary to have strictly positive planar area. This is stronger than merely requiring infinite arclength. In the all-three-wild case with finite linear group one may instead assume zero area of the entire boundary union, or infer its positive area via (1.6).

No inference that arbitrary parent orientations align with t is made. For the even Q0 values, an odd j with gcd(j,Q0)=1 is not covered by the apothem argument for odd j. No other Q0 or projection-rank case is discarded.

### 2.3 Mixed crystallographic cases

In the mixed normal form of R3/D1 let g(z)=alpha z, h(z)=conjugate(z)+a+i b, with alpha of finite order q=3,4,6. Coordinates are along/perpendicular to the reflection direction. For q=4, all real and imaginary parts of word offsets lie in Qa+Qb, because rotation and reflection only change signs or interchange coordinates. For q=3 or 6, real parts lie in Qa+Q(sqrt(3)b), imaginary parts in Qb+Q(sqrt(3)a), since the respective cosine entries are rational and sine entries rational multiples of sqrt(3); these two coordinate subspaces are preserved together by the orthogonal matrices. These statements follow by composition and inverse, without requiring the translation subgroup to equal the full indicated vector space.

Thus the actual normal projections along either coordinate axis have rank <=2, and full-plane density makes each rank exactly 2. In the exactly-two-wild case in these crystallographic mixed configurations, the finite pair is the same-orientation pair by R3, so the third-null-area line cancellation applies to any parent side whose normal lies along either axis, and to its whole linear direction orbit.

For even parents (2.2) gives the corresponding apothem-span constraint, with the possible factor two from a normal-fixing reflection. For q=3 and an odd parent having a side normal along the reflection axis (or its image under the finite linear group), its direction orbit consists of the three rotations of that normal: reflection fixes the aligned normal. No negative of an outward normal of an odd polygon can be one of these three rotations relative to the chosen outward normal, by the same odd-order argument. Therefore (2.3) fails. Such a configuration with exactly two wild cores is impossible if the third boundary has zero area, and otherwise forces positive area by (1.7). The perpendicular normal orbit need not have this odd-order property. No complete mixed-group exclusion is inferred from these constraints.

### 2.4 A useful limit of the capacity method in the all-wild case

The finite-linear-group hypothesis in §1 is material. Here is a quick classification check for the full-density no-finite-pair target of D3:

If all three motions are direct and the linear group is finite, any nontranslation direct motion is a finite-order rotation. If no pair has finite order, after normalization both other motions must be translations. Their two generated translation vectors cannot have full-plane dense closure: independent vectors generate a lattice, dependent ones generate at most a line.

If orientations are mixed, normalize by one member of the same-orientation pair. Its relative direct motion must be a translation g=(a,d) if the linear group is finite and no pair has finite order. The third motion must be a glide h(x,y)=(x+b,-y) after choosing the mirror-height origin and axes; an ordinary reflection would be finite order. The translation subgroup is generated by g, hgh^-1=(a,-d), and h^2=(2b,0) (reduce words by the normal abelian subgroup and the order-two reflection quotient). Its vertical projection is contained in dZ and its closure is not all plane translations.

Therefore a no-finite-pair full-density witness necessarily has INFINITE orthogonal-part group. In particular the rank-two finite-linear-group proof and ALIGNED-EXCLUSION do not solve the requested general all-three-wild no-finite-pair case. The vertex refinement in §4 below does not require a finite linear group. The actual line/point escape problem in the infinite-linear regime remains open.

## 3. Counterexamples to general raw capacity upper bounds

### 3.1 Rank two and positive boundary area

Even at rank two, compactness and finite linear group cannot force o(N) of raw slice capacities for a positive-area compact set, uniformly over initial line phases. To see this fix translations realizing a basis of P_n=uZ+vZ (u>0, v/u irrational); they have fixed finite word lengths. For base lines of support t in [0,u), every line of support t+k v+m u meeting a fixed bounded compact K, with |k|<=M, has |m|<=c_1 M+c_2 uniformly in t. Hence all such lines occur within actual word radius c_3 M+c_4, with fixed constants, and are distinct for distinct pairs (k,m). Their slice sum is

    sum_(k=-M)^M F(t+k v),

where F is the periodicized slice length of K. Integrating in t over one period yields (2M+1) area(K). The normalized average is bounded by the boundedness of F. If area(K)>0, reverse Fatou gives some t for which limsup of the normalized sum is at least area(K)/u (or directly use convergence in L1 of irrational rotation averages). For that base line the raw capacity has strictly positive limsup B_N(K)/N. This is a statement about some phases and an arbitrary compact set, not about the particular rim phases of a dissection. In particular a positive-area Jordan boundary, allowed in this project, cannot be handled just by a general zero-capacity assertion independent of the cover.

### 3.2 RANK-THREE-CAPACITY-EXAMPLE, even with zero-area Jordan curve

Take actual motions id, g(z)=zeta z with zeta=exp(2pi i/7), and h(z)=z+1. Their actual group contains translations by zeta^j for every integer j, via conjugation. It contains real translations 1 and 2cos(2pi/7)=zeta+zeta^-1. The latter is irrational: it satisfies X^3+X^2-2X-1=0, with no rational root. Thus it contains a dense additive subgroup of the real axis. Conjugate by g to get a dense subgroup along a nonparallel axis; the closure contains all plane translations. The relative pair id,g has finite order seven.

Consider the orbit of the oriented vertical line x=0, normal (1,0). Put alpha=cos(2pi/7), beta=cos(4pi/7)=2alpha^2-1. The reals 1,alpha,beta are Q-linearly independent by the cubic minimal polynomial above. All real parts of powers of zeta belong to the three-dimensional real field Q(alpha), hence the projection rank is exactly three.

For integers 1<=k,l<=M and integer m, the line x=m+k alpha+l beta belongs to this actual orbit, using the translation

    h^m (g h^k g^-1) (g^2 h^l g^-2).

If its support lies in [0,1], the word length is at most 4M+10 (use |alpha|,|beta|<=1 and |m|<=2M+2). Distinct (m,k,l) give distinct lines. For any fixed open interval J subset (0,1), uniform equidistribution of k alpha mod 1 (irrational alpha, approximate an interval from below by a continuous periodic function) implies, for all sufficiently large M uniformly over l, at least (|J|/2) M values of k in 1,...,M for which k alpha+l beta has fractional part in J. Select the appropriate m. Thus at least (|J|/2) M^2 distinct actual line states within that radius have supports in J.

Now construct a single Jordan boundary Gamma as follows. Take pairwise disjoint x-interval boxes

    D_j=[2^(-j),2^(-j)+delta_j] x [0,delta_j],
    delta_j=2^(-j-3), j>=1.

They converge in diameter and position to the origin. In the middle half of each box's x interval choose an even number M'_j of distinct support coordinates of the above orbit at word length <=4M_j+10, with

    M'_j >= delta_j M_j^2/8,

choosing M_j sufficiently large by the counting result (round down to an even integer and enlarge M_j). Also choose M_j increasing so delta_j^2 M_j -> infinity.

Inside D_j draw a simple polygonal serpentine from its bottom left corner to its bottom right corner: in increasing order of the chosen x coordinates, traverse the full vertical segment of length delta_j alternately upward and downward, joining consecutive ends along the top or bottom edges. The even count makes the final vertical traversal downward. Include bottom-edge portions to/from the corners; they have disjoint x ranges from all other segments except shared consecutive endpoints. Thus the path is simple, nondecreasing in x, contained in the box, with no unwanted intersections. Join these paths along the x-axis gaps. The resulting arc starts at the origin (limit of the boxes) and ends at the rightmost box corner. It is a Jordan arc: assign the countably many boxes/gaps successive parameter intervals in their x order with lengths tending to zero and summing finitely near the origin, use an injective continuous polygonal parametrization on each, and extend continuously at the origin because the box sizes and positions shrink. Distinct nonconsecutive pieces have disjoint x intervals; consecutive ones share only the intended endpoint. Close this arc by a simple polygonal arc strictly below the x-axis except its two endpoints. The result Gamma is a compact Jordan curve. It has planar area zero since it consists of countably many line segments and one limit point.

Every selected vertical segment lies in Gamma. Consequently the raw slice capacity of this actual oriented line orbit at radius N_j=4M_j+10 satisfies

    B_(N_j)(Gamma) >= delta_j M'_j
                  >= delta_j^2 M_j^2/8.

It follows that limsup B_N(Gamma)/N=infinity. This construction uses an actual finitely generated full-plane-dense group with a finite pair order, and Gamma is even a zero-area Jordan curve. It disproves a hoped-for raw sublinear bound from those properties alone for projection rank three. It is consistent with (1.3), which gives o(N^2), not o(N), at rank three.

Gamma has NOT been made the third core of an exact regular-host dissection. No contradiction to the desired main theorem is shown by this example. It isolates why the exact owner equations, not just the individual curve's topology and the abstract group, are needed to strengthen (1.5) generally. An analogous warning for raw point-contact counts is that this group has infinitely many actual real translations into a bounded interval; even a straight boundary segment can have infinitely many actual orbit points. Counting all of them as potential four-probe curvature contributions wastes important geometric information. The next section removes that waste.

## 4. NEUTRAL-VERTEX — refine the vertex charge and its capacity

### 4.1 Antipodally neutral boundary germs

For a regular closed core A call a point p ANTIPODALLY NEUTRAL if there is an integer k(p) in {0,1,2} and a full-circle-measure set of unit directions v for which the following holds: for any pairs of generic probes approaching p+eps v and p-eps v with errors o(eps), as eps->0, the sum of the two interior indicators tends to k(p). The same integer must work for all these directions. Interior/exterior points are automatically neutral with k=2/0. At a half-plane regular boundary germ k=1: for some unit normal n, for each direction not parallel to the tangent, sufficiently small directional probes of either sign are on the appropriate interior/exterior side, and opposite directions occupy exactly one interior. An ordinary C^1 boundary point of a Jordan disk is a half-plane regular point. A cusp can also be neutral with k=0 or 2 if all nontangent directional probes have the same membership. We do not infer half-plane regularity from an unoriented tangent line at a cusp. The definition is isometry-invariant. Define the defective set

    E_A^ang = frontier A minus {antipodally neutral points}.

This set need not be closed; in the following only counts on actual frames are used, so no measurability or compactness of it is assumed. The definition with full-measure direction sets is stronger than the existence of a single favorable sequence of probes, and prevents an unjustified choice of consistent limits.

Fix a base point z with finite stabilizer cardinality kappa in the actual group G. There are countably many actual frames g. At every neutral contact point of every label, pull its full-measure set of good directions back by the relevant orthogonal part. Their countable intersection, together with avoidance of all parent-side tangencies, is still of full circle measure. Choose v,w therein, and use the four generic probes of D3 VERTEX-TRANSPORT, with weights +1,+1,-1,-1 on v,-v,w,-w. The diagonal limit of the four individual label indicators exists along a subsequence, as in D3. At a neutral point the two antipodal sums agree, so that label edge has charge ZERO. This remains true on nonrectifiable boundary portions that satisfy the stated local germ condition.

Let V_N^ang be D3's frame-graph cut capacity with capacity 2 only on actual edges whose source core contact is in its defective set, zero otherwise. The capacity bounds the absolute four-probe flow for the chosen full-measure direction set. Repeat D3 §4's finite cut argument without any other change. If r,s count the parent vertices on the actual orbit of z and m,n are the side counts, then

    V_N^ang >= N |D(v,w)|,

where D(v,w)=[J_S(v)-J_T(v)]-[J_S(w)-J_T(w)] is the finite vertex divergence. Thus V_N^ang=o(N) makes J_S(v)-J_T(v) a constant integer for almost every v. Its angular average yields

    2 kappa (r/m-s/n) in Z.                             (4.1)

If (4.1) fails then V_N^ang>=N, NOT merely the raw capacity of all boundary contacts. In particular an actual point orbit containing a single parent vertex and no other parent vertex, with trivial stabilizer, forces infinitely many genuine nonneutral contacts. This conclusion holds even when the raw boundary orbit is dense or has infinitely many flat contact points.

If the A,B relative map has finite order q, contract their finite 2q-frame components exactly as in D3 §4.3. The same proof uses ONLY defective C edges for the cut capacities; neutrality of A,B is irrelevant. Finite intersection of the actual base-point orbit with E_C^ang, when the stabilizer is finite, gives bounded total defective C capacity and hence (4.1). The result also holds for any infinite defective-contact set of sublinear contracted capacity. No conclusion of finite intersection is inferred from C being Jordan or from a zero-area hypothesis. Infinite stabilizers are not covered by this finite vertex-divergence averaging; §4.3 below uses only a finite H and so avoids that difficulty.

### 4.2 Angular jump ledger and separate-parent congruences

The preceding conclusion is stronger than (4.1). With finite stabilizer, J_P(v) is a finite sum, one term per actual vertex frame, of antipodal occupancy in a polygon tangent cone. On the projective circle of unoriented directions, each term is an interval indicator of length equal to the interior angle (strictly between 0 and pi); its two endpoint jumps have opposite signs. Thus J_P is a finite integer step function. If J_S-J_T is constant almost everywhere, their signed jump multisets agree as measures of jumps at directions (cancellations of coincident endpoints counted with multiplicity). This is an actual angular ledger at this particular point orbit, derived without a physical Jordan boundary graph.

Suppose the sets of all unoriented parent side directions, enlarged by the actual linear group Q(G), are disjoint for S and T. Every jump of J_S lies in the first direction set and every jump of J_T in the second: pulling a tangent cone back by the frame pulls its boundary side directions back by its orthogonal part. The sets may individually be dense; their set-theoretic disjointness still separates these FINITE jump supports. Hence each step function is itself constant almost everywhere, and averaging gives separately

    2 kappa r/m in Z,    2 kappa s/n in Z.              (4.2)

With trivial stabilizer, a nonzero same-parent vertex count is at least j/gcd(j,2); for odd j all j vertices must belong to that actual point orbit. This is conditional on sublinear defective-contact capacity and the actual direction-family disjointness, not on disjointness of their topological closures. It supplies additional exact vertex obstructions in the infinite-linear-group/no-finite-pair case, but does not prove the needed capacity bound there.

### 4.3 CYCLIC-RADIAL-VERTEX — finite-orbit cancellation implies geometric contradiction

Now specialize to exactly two non-Jordan cores A,B, with Jordan C. By R2 WILD-LOCUS normalize motions to id,g,h where H=<g> is finite of order q. By D1 DENSE-FREE-LOCUS and DENSE-ROTATION-CENTER, there is a point O fixed by g in int S intersect int T: for a rotation this is its center, for reflection take the midpoint of a free point and its image. The common fixed point is of H only, not of all three motions.

Let V=Vert(S) union Vert(T). Define the finite test set in the SOURCE C coordinates

    T_C = H V union h^-1 H V.                          (4.3)

Assume every point in frontier C intersect T_C is antipodally neutral. Off the frontier it is neutral automatically. No global regularity of C outside T_C is assumed.

Fix any actual H-point orbit W=Hz containing a parent vertex. Let r(W),s(W) count the vertices of S,T in it. Let kappa_H=q/|W| be the multiplicity with which each point of W appears when summing over k=0,...,q-1. For a unit direction v avoiding the finitely many pulled-back host-side tangencies, let J_S^H(v), J_T^H(v) be the sums of antipodal cone occupancies at the vertex frames of this finite orbit, as in D3 but restricted to H. A generic probe pair contributes 2 in a host interior, 0 outside, and 1 on a straight side, so differences between two antipodal pairs cancel at every nonvertex host frame.

Use the exact cyclic identity of D1, on the dense invariant good set:

    sum_(k=0)^(q-1) [1_int(S)(g^k x)-1_int(T)(g^k x)]
      = sum_(k=0)^(q-1) [1_UC(g^k x)-1_UC(h^-1 g^k x)].

Take four generic probes at z in directions v,-v,w,-w with errors o(eps), and sum with weights +1,+1,-1,-1. Choose both directions from the full-measure intersection of the finitely many pulled-back neutral direction sets for the C test points and the parent tangent exclusions. Since all relevant C points belong to T_C, every C term of the four-probe difference tends to zero. All nonvertex host terms do likewise. Hence for almost every admissible v,w,

    J_S^H(v)-J_T^H(v) = J_S^H(w)-J_T^H(w).             (4.4)

This is EXACT cancellation on the finite actual H orbit, without a capacity hypothesis or passage from whole-plane Haar measure. The antipodal directions can be chosen individually as above by density; a single subsequence for an uncountable set of directions is not needed.

There is a distinguished direction in (4.4). Since O is interior to both hosts, z!=O whenever W contains a vertex. Choose v close to the unit vector from z toward O. At every vertex g^k z of either parent its transported direction Q_g^k v is strictly inside that polygon's tangent cone: the exact radial direction points toward the same interior O, and there are only finitely many strict inequalities to preserve. Its antipode is outside. A sufficiently small open angular neighborhood has this property, so it contains an admissible full-measure direction v. Consequently the constant in (4.4) is

    kappa_H [r(W)-s(W)].

Average over w on the circle. A regular j-gon cone of angle pi(1-2/j) has antipodal occupancy expectation 1-2/j. Therefore

    kappa_H [r(W)(1-2/m)-s(W)(1-2/n)]
      = kappa_H [r(W)-s(W)],

and hence

    r(W)/m = s(W)/n.                                   (4.5)

This removes even the integer ambiguity of the general vertex congruence, using the common interior fixed point. It applies also to H-orbits on a reflection axis with nontrivial finite stabilizer, because the multiplicity cancels.

Since H fixes O, all points of W have the same squared radius about O. Sum (4.5) over the finite vertex-containing H-orbits: the normalized empirical distributions of squared vertex radii about O of the two parents are identical, with weights 1/m and 1/n respectively.

For a regular j-gon P let R_P be its circumradius, c_P its center, d_P=|c_P-O|. Its squared vertex radii have the form

    X_k = R_P^2+d_P^2+2 R_P d_P cos(theta+2pi k/j).

For j>=3, the mean cosine is zero and the mean squared cosine is 1/2, by summing the nontrivial root-of-unity powers of exponents 1 and 2. Thus

    mean(X)=R_P^2+d_P^2,
    Var(X)=2 R_P^2 d_P^2.                              (4.6)

Equality of the two empirical distributions gives equality of the sum and product of R_P^2,d_P^2. Hence their unordered pairs coincide. O lies strictly inside each convex regular polygon and thus strictly inside its circumdisk, so d_P<R_P. The larger member of each pair is its circumradius squared; therefore R_S=R_T.

This contradicts distinct equal-area regular side counts: for common area A,

    R_j^2=2A/[j sin(2pi/j)],

strictly decreasing for j>=3 because sin(x)/x is strictly decreasing on 0<x<pi. This proves the exclusion under the finite-test-set neutrality condition.

In particular every exactly-two-wild witness must have at least one genuinely nonneutral boundary germ of C at a point of (4.3). More precisely there must be at least two different squared radial levels of parent vertices at which the normalized vertex masses differ (otherwise equal total mass 1 would force all masses equal). For each such radial level, at least one H-orbit of vertices at that level has unequal fractions r/m,s/n. Repeating the proof restricted to that orbit shows it must encounter a defective C point either in W or h^-1 W. Thus the defective contacts must cover at least two unbalanced vertex levels through their source and moved radial positions. A single defective C point can contribute to both levels, so no claim of two distinct defective C points follows without additional geometry.

This is a complete contradiction for the stated subclass even when frontier C has infinite length or positive area outside (4.3), the full linear group is infinite, or both original A,B are extremely wild. It includes ordinary C^1 Jordan disks and much more: one needs half-plane regularity, or the weaker antipodal neutrality, only at the finitely many forced test points. It is not an exclusion of every Jordan C, since Jordanity alone does not imply this germ property at a prescribed corner or oscillatory point.

## 5. Double-infinite connectivity: relative quotient compression

Retain D3 §5's precise cyclic setting, the finite H-invariant Jordan overlay L, its free faces F, the exceptional totally disconnected compact E, and the connected graphs M_i of actual regular-arc adjacencies for colors i=A,B. In particular distinct free faces have no regular-arc adjacency, so after contracting forced blocks a free vertex (an open component of U_i in a free face) is incident only to forced blocks. If forced blocks exist it has at least one such neighbor; if there are none, the whole connected graph consists of a single free vertex. Use the exact statements proved in D3, rather than assuming arbitrary abstract graph incidences are physically realizable.

### 5.1 RELATIVE-BLOCK-COMPRESSION theorem

For each finite H-orbit O of free faces choose a small-network color i(O) in {A,B}. A relative version allows no selection in some orbits, meaning both old colors there are retained.

For each color i form R_i from its graph with forced blocks contracted, by deleting all free vertices in those face orbits selected for color i. Keep every forced block and every other free vertex, and their remaining edges. Let C_i be the connected components of R_i (the word component here denotes a graph component, not a piece component). For each selected orbit O for i let

    J_i(O)={components of R_i incident to an original
             free vertex in a face of O}.

Assume J_i(O) is finite for every selected orbit. Unlike D3 condition (C), this does not require finitely many incident individual forced blocks. They can be infinite for BOTH colors, if other retained faces already connect them into finitely many graph components.

Then an exact connected-interior replacement exists, retaining C and all three motions, unchanged on unselected orbits, with finite-arc seam carriers in every selected free face. If every orbit has a selected color, FACEWISE-RECOVERY and CORE-J3 give a contradiction for distinct regular parents.

Proof. Suppose color i has forced blocks. All free vertices removed from R_i have actual attachments to forced blocks in R_i. Contract the components of R_i. In each selected orbit O, for each pair of distinct components of R_i that are both adjacent to some one removed free vertex in O, choose one such actual free vertex and one real attachment edge to each component (its endpoint is a forced block of that component). There are finitely many choices per orbit by the assumption on J_i(O). Also choose at least one original free vertex/seed and attachment in any selected orbit where U_i occurs, if none has yet been chosen there. This last provision ensures that the small-network color's network is nonempty whenever that color originally occurs there; if it does not occur, the other color occupies the face generically. H-saturate the chosen free vertices, finitely many per orbit. For every added vertex choose an actual attachment to some forced block, not an unchecked H-image of an attachment. Keep the finite list of chosen attachment edges in each orbit.

In the reduced graph, all R_i components are connected to one another by these selected vertices/attachments. Indeed an original finite path between R_i vertices can be read in the quotient; each two-component traversal through an omitted free vertex has a selected witness for those two components in that orbit. Replace it by the witness and use a finite path inside the relevant R_i component to its next attachment. A traversal returning to the same R_i component can be omitted. This yields a finite path in the reduced graph. Each selected/added free vertex attaches to some retained R_i component. All retained R_i vertices remain, so the reduced graph is connected. If there are no forced blocks of color i, its one free vertex is seeded if selected, otherwise retained; the special case in D3 applies.

Realize the finitely many selected vertices/attachments per orbit by the same finite connected networks and small crossing patches of D3 §5.4, Step 2. Saturate only the free-side patches and networks, not the forced attachments; anchor overlap in each selected free component preserves network connectivity. In a selected face, keep the other color's entire old free interior. Fill the components of the relative complement of the closed small network exactly as in D3 Step 3: give a component the retained color if it meets that old interior, otherwise the small-network color. The finite arc carrier and the split-chart crossing argument in D3 show that every added small-color component joins a selected network, while every added retained-color component meets the old retained interior. If the network is empty, the seed provision ensures the original small color was absent, so the whole face can be given to the other color. The operation is invariant under H in each selected face orbit, and unselected orbits keep both old free interiors. Forced labels are unchanged. Thus all edges of the reduced graph are realized by open connectivity in the new interiors, and the D3 regular-closure argument gives two nonempty connected interiors. The cyclic binary equation holds on a dense set (avoid the old and new countable closed arc carriers where used, and the original nowhere dense frontiers in unselected faces), and regular closedness and compactness give exact covers in both placements. This uses the actual equation, not area relaxation.

If every orbit is selected, there are finite-arc carriers in every free face and D2's null-face gluing gives a compact finitely Suslinian frontier carrier. Apply R1 WILD-HOLES and D2 FACEWISE-RECOVERY to recover Jordan cores and then CORE-J3. For a relative selection only the stated connectivity and local regularization are asserted; unselected faces can remain wild.

This condition extends D3's one-sided incidence condition: finiteness of the old I_i(O) of incident forced blocks implies finiteness of J_i(O), while the converse need not hold for abstract connected graphs. In particular if a single double-infinite orbit is to be compressed in a color for which deleting its free vertices leaves only finitely many connected graph components, the relative theorem handles it, with all other orbits retained. One can subsequently apply D3 to other orbits satisfying the one-sided condition: their compression preserves all forced-block connectivity and the already retained selected networks as connections in the new graph, or choose the relative quotient certificate simultaneously. This is not a claim that any such finite quotient is automatic in the cyclic geometry.

### 5.2 Why a purely topological double-infinite theorem is false

We now give a counterexample to the hoped-for stronger abstract statement that the Jordan-overlay, finite symmetry, null block and port-localization properties alone suffice for simultaneous Jordan replacement. It is deliberately a one-placement forced/free allocation model, NOT an actual dissection satisfying the cyclic equation. Section 6 identifies exactly one extra cyclic condition it violates.

Let the host rectangle be P=[-1,2] x [0,1], the one free face D=(0,1) x (0,1), and H={id,R}, R(x,y)=(1-x,y), the reflection in x=1/2. Put

    I_j=(2^(-j-1),2^(-j)), j=0,1,2,...

the consecutive shrinking horizontal bands. Let u_A,u_B be continuous nonnegative functions on [0,1], zero at all band endpoints and at 0, with the following properties. On even I_j, u_A is a triangular bump positive throughout I_j and height <=2^(-j-4), and u_B=0. On odd I_j the roles reverse. The functions are continuous at 0 by the height bound.

Outside D prescribe forced labels:
* In the left strip -1<x<0, the pocket -u_A(y)<x<0 at each even band has color A; all points x<-u_A(y) have color B.
* In the right strip 1<x<2, the pocket 1<x<1+u_B(y) at each odd band has color B; all points x>1+u_B(y) have color A.

All formulas are for 0<y<1 and exclude the indicated graph boundaries. The left B remainder and right A remainder are open connected spines, connected by a vertical corridor x=-1/2 or x=3/2 respectively. Inside D originally give even bands color A and odd bands color B. This assignment is R-invariant on D.

Take a finite Jordan overlay L consisting of the boundary of P, the boundary of the closed free rectangle, the Jordan boundary of the left spine (its right boundary is the continuous graph x=-u_A(y), and the other three sides close it), the Jordan boundary of the right spine (left graph x=1+u_B(y)), and all their R-images. This is a finite H-invariant union of Jordan curves. D is still one complementary face. The extra R-images only subdivide the forced strips; keep the labels on their off-overlay faces as prescribed. The left A pockets and right B pockets are distinct forced blocks of their respective colors; none can connect to another same-color pocket outside D because the opposite-color forced spine separates them. Their diameters tend to zero. The two spines are connected same-color forced blocks (a path avoiding the totally disconnected overlay exceptional set, as in D3, crosses only same-color forced faces there). Regular attachment arcs exist in the interior of each I_j on the free rim; distinct pocket ports accumulate only at (0,0) and (1,0), which are exceptional points of L. The interior of the bottom segment of D is a regular single-arc locus of L.

The original assignment extends to exact regular closed colors A_0,B_0 covering P by taking the closures of the unions of the assigned open regions, with same-color rim crossings in their interiors by density. The interiors are nonempty and connected: each A band inside D connects its left A pocket to the right A spine, which is connected, and each B band connects its right B pocket to the left B spine. All assigned open regions connect in this way; any further interior component would have to meet the dense assigned open union. Pairwise disjoint interiors and exact cover follow from dense disjoint assignments and closure, as in R1. Both complements are connected: the other color's connected interior has a relative host neighborhood on the opposite outer vertical rim missing this closed core (left for B, right for A), and hence connects through the rim to the exterior; every open complementary component must meet either that interior or the exterior by density. Thus the two original cores are hole-free. The alternating long bands also give non-LC boundaries along the limiting bottom segment, though the impossibility argument below establishes that no Jordan replacement of the required type exists.

### 5.3 No simultaneous reflection-invariant Jordan replacement

Suppose A',B' are any exact compact regular closed two-color cover of P with connected nonempty interiors, keeping all forced off-overlay labels outside D and with each color interior R-invariant within D. No requirement to stay inside its old color interior within D is imposed. We prove A' and B' cannot both be Jordan; in fact each fails.

Set u=u_A+u_B and form the open left extended half-domain

    J={ (x,y): 0<y<1, -u(y)<x<1/2 }.

It is a Jordan domain, with the continuous left graph and straight top, bottom, and midline sides (a direct graph-coordinate homeomorphism from an open rectangle also proves this). Define two disjoint open subsets of J:

    V_A = int A' intersect {x<1/2},
    V_B = R(int B' intersect {x>1/2}).

They are contained in J. Indeed on the left outside D, A' has interior only in its prescribed even pockets, and on the right outside D, B' has interior only in its odd pockets; closure cannot create an open path through an opposite-color forced open region. Inside D_L=(0,1/2)x(0,1), reflection invariance makes V_B agree with int B' there, so the two subsets are disjoint. Outside D_L in J they lie in disjoint even/odd pockets, respectively (the B pockets have been reflected to the left). At x=0 any possible open overlap would give an overlap in one of those open sides, impossible.

Every even left pocket belongs to V_A, and its component has a path approaching the midline x=1/2. Choose a point in that pocket and a point in the right A spine; a path in connected int A' joins them. Its portion before first reaching the midline is in V_A, so the component has closure meeting the midline. Every odd reflected pocket likewise belongs to V_B and its component approaches the midline, by a path from the original right B pocket to the left B spine and reflection.

We claim that distinct even pockets lie in distinct components of V_A. Between any two even bands lies an odd band with its reflected B pocket. If the two even pockets belonged to one connected open component of V_A, choose one point on the outer left graph of J in the interior of each of their bands. Each is accessible along a short horizontal segment into its forced even pocket. Join the two access segments by a simple arc in the connected open component, with only the two chosen endpoints on frontier J. Existence follows by polygonal path connectivity inside the open component and trimming the initial/final access segments at their first intersections with the path (or simplifying the finite polygonal union); the endpoints themselves lie on the graph, and the short horizontal portions approach from the open domain. This is a Jordan crosscut of J with its interior in V_A, not touching the midline. By the Jordan crosscut theorem (join it with the left boundary arc between endpoints), it separates the boundary cap containing the intervening odd pocket's outer graph point from the entire midline. The intervening reflected B pocket is in this cap: a small neighborhood of its outer graph point lies on the cap side, and its connected open pocket cannot cross the A crosscut, since the colors are disjoint. Its component's path to the midline is impossible without crossing that crosscut or leaving J. Contradiction. The same argument interchanging even and odd proves distinct odd reflected pockets belong to distinct components of V_B.

Thus V_A has infinitely many distinct open components of diameter at least 1/2: each contains a point of its pocket with x<0 and approaches x=1/2. V_B has the same property. If A' were a Jordan disk, V_A=int A' intersect J would be a union of complementary faces of the finite union of Jordan curves frontier A' union frontier J, with each of its open components one such face. D2 OVERLAY-NULL says that infinitely many distinct bounded complementary faces of such a union cannot have diameters bounded below. Contradiction. The same applies to R B' and V_B. Hence neither A' nor B' can be Jordan under these prescribed labels and symmetry. This proves the claimed simultaneous-replacement obstruction. In particular a countable seam carrier locally finite off E sufficient for FACEWISE-RECOVERY cannot always be constructed from these topological hypotheses.

The obstruction relies on actual two-color connectedness plus the finite symmetry, not on imposing the original alternating bands as the only admissible network. If the symmetry is dropped, this particular crosscut proof no longer gives the conclusion. Nor is the example a statement about every possible cyclic free overlay.

## 6. The additional cyclic constraint and what is still open

The symmetric double-infinite model is NOT an admissible exact cyclic source/target realization. This matters, and provides a useful sharper target for future connectivity work.

In the actual finite-pair setting define, on a whole good H-orbit,

    r_k=1_int(S)(g^k x)-1_UC(g^k x),
    w_k=1_int(T)(g^k x)-1_int(hC)(g^k x).

These are binary, with equal sum, by D1. The free case is exactly r_k=w_k=1 for all k, by D3 CYCLIC-FREE-EQUALITY. Thus every forced face orbit outside F has a SOURCE VACANCY r_k=0 at at least one cyclic position, and a target vacancy as well. This is the actual unavailability of an A/B source label there (outside the host or in C), not an arbitrary restriction on chosen colors. In the reflection case q=2, a forced orbit has at most one A/B-available source position. In particular both colors cannot require forced A/B attachments at opposite H-images of the same regular free-rim port orbit if both corresponding forced sides would be A/B-available.

There is a more explicit rule when exactly one source position a and one target position b are vacant. The recurrence is

    b_k-b_(k-1)=r_k-w_k,   0<=b_k<=r_k,
    a_k=r_k-b_k,

where b_k here is the B-label indicator, not the target vacancy index. If a=b the B-indicator is identically zero and A occupies all nonvacant positions. Otherwise at index a its decrement forces b_a=0, at the target vacancy index b its increment forces b_b=1, and the other increments are zero. In cyclic order starting just after a, A occupies a+1,...,b-1, B occupies b,...,a-1, and a is vacant. The two nonvacant color blocks are cyclic intervals, either possibly empty. At regular free-rim ports with this vacancy pattern the forced colors are therefore not arbitrary.

In §5.2's abstract model, for example at a left even A-pocket point and its reflection in the right strip, both positions are occupied by an A/B color (the right A spine); the same happens for the mirrored odd pockets. If interpreted as r=1 whenever an A/B color is prescribed, both r values are 1 even outside the designated free rectangle. The actual cyclic equation would make both w values 1 and those orbits free, contradicting that prescription. Thus the example violates the source vacancy condition and is NOT a counterexample to the desired exact cyclic replacement theorem. It does prove that an extension of D3 based ONLY on the finite Jordan overlay, null blocks, exceptional-port localization and H-invariant free assignment is false, even for reflection H. A valid general replacement proof must use the actual vacancy constraints and source/target carrier equalities, or a different geometric invariant that excludes such double-infinite patterns.

Remaining objectives:

1. For the infinite-linear no-finite-pair regime, prove a stronger actual-orbit escape cancellation or a defective-contact capacity upper bound using genuine three-owner geometry. The RANK-TWO-FLUX estimate is sharp as a general type of raw slice argument: rank three and zero-area Jordanity alone do not force o(N), as §3 shows. The no-finite-pair regime cannot simply be assumed finite-linear. NEUTRAL-VERTEX and its angular ledger remove flat contacts but do not automatically make defective ones sublinear.
2. For exactly two wild, the third core must now satisfy D1's genuine straight-interval requirement, fail D2/D3's finite/one-sided replacements, fail the relative quotient criterion where applicable, and have nonneutral germs at the precise finite transformed-vertex test set (4.3) in the way §4.3 requires. In the aligned finite-linear classes of §2 it must also have positive boundary area. These are simultaneous necessary conditions; none by itself eliminates an arbitrary Jordan curve.
3. To close the double-infinite case, exploit the actual cyclic vacancies and contiguous-color rule just proved, and the fact that the third source and target masks are actual congruent Jordan disks within regular convex parents. The purely overlay-topological route is blocked by the explicit symmetric example. No proof that the vacancy rule alone suffices, no construction of a full two-placement counterexample respecting it, and no complete exclusion are supplied here.
4. The finite H radial-vertex contradiction is independent of global measured escape: it is exact cancellation on each finite H orbit when the third germ contributions vanish. In contrast §1 obtains exact cancellation on infinite actual line orbits only with its rank/capacity hypothesis. The general D3 same-orbit residual equation remains in force. No global Haar balance is substituted for an individual affine or point orbit balance.
5. All new claims are ordinary proofs; no numerical geometry, formal Lean execution, independent audit, literature novelty claim, or exhaustive search is asserted. The two counterexample constructions test intermediate assertions, not the target distinct-regular-host theorem.

## Source and dependency ledger

* [D1] [Dense ROUND-01.md, 4e4a57c7c73bf58ec1f22f7e57e0edb5a659fb90](https://github.com/tara-sooo/math/blob/4e4a57c7c73bf58ec1f22f7e57e0edb5a659fb90/research/regular-polygon-dissection-wild-dense/ROUND-01.md), §§1,3–6 cyclic actual-point equation, free region and interior fixed point, regular circumradii, straight intervals, group classification.
* [D2] [Dense ROUND-02.md, c9383877bee6818808c2f5c2bdf9967a6163822d](https://github.com/tara-sooo/math/blob/c9383877bee6818808c2f5c2bdf9967a6163822d/research/regular-polygon-dissection-wild-dense/ROUND-02.md), §§1–4, OVERLAY-NULL, FACEWISE-RECOVERY, generic framed contacts and finite-pair runs.
* [D3] [Dense ROUND-03.md, 903ef5121fd4139eb580d7a162275bf2ae0381b7](https://github.com/tara-sooo/math/blob/903ef5121fd4139eb580d7a162275bf2ae0381b7/research/regular-polygon-dissection-wild-dense/ROUND-03.md), blob a90e1d5ac73fee40803d7a6aabae630b07c5e8a6, §§1–5 stationary laws, actual line residual/capacity (3.2)–(3.4), four-probe vertex cuts, CYCLIC-FREE-EQUALITY and actual forced-block graph/network construction. Exact dense head at start of this round.
* [R1] [Wild-boundary ROUND-01.md, 0df4e47baa567ccbaa30d21eb673a4b9ef44b59b](https://github.com/tara-sooo/math/blob/0df4e47baa567ccbaa30d21eb673a4b9ef44b59b/research/regular-polygon-dissection-wild-boundary/ROUND-01.md), regularization, dense invariant generic set, hole exclusion.
* [R2] [Wild-boundary ROUND-02.md, 9f3f27edeb8765ec788c3fc2e4b232b32f3c6526](https://github.com/tara-sooo/math/blob/9f3f27edeb8765ec788c3fc2e4b232b32f3c6526/research/regular-polygon-dissection-wild-boundary/ROUND-02.md), WILD-LOCUS/finite pair for exactly two wild; cyclotomic scale.
* [R3] [Wild-boundary ROUND-03.md, 4930f4eca545ecfac044546ed38f7e59182600f7](https://github.com/tara-sooo/math/blob/4930f4eca545ecfac044546ed38f7e59182600f7/research/regular-polygon-dissection-wild-boundary/ROUND-03.md), DENSE-MOTION and congruent-host regression examples.
* [R6] [Wild-boundary ROUND-06.md, a222b4d8c6a8508e14c9d02973d211365a3a9a67](https://github.com/tara-sooo/math/blob/a222b4d8c6a8508e14c9d02973d211365a3a9a67/research/regular-polygon-dissection-wild-boundary/ROUND-06.md), latest parallel branch checked; certified proper-regime period bounds and enumeration, return-map rigidity versus word bound. No R6 proper-regime restriction used here as a dense theorem.
* [CORE] [ROUND-02-AUDITED-PROOF.md, 7c81e7f8259201c8be2b99eb5747b91df483d434](https://github.com/tara-sooo/math/blob/7c81e7f8259201c8be2b99eb5747b91df483d434/research/regular-polygon-dissection-core/ROUND-02-AUDITED-PROOF.md), §6 irrational side ratio, real cyclotomic separation with exceptions (3,6),(4,12), §§8–9 CORE-J3/FILL. Head unchanged at check.
* [DG] [ROUND-02-ELEMENTARY.md, f7e66a300a38ffb1a2acf980a3a45d7296ab4325](https://github.com/tara-sooo/math/blob/f7e66a300a38ffb1a2acf980a3a45d7296ab4325/research/dudeney-curved/generalization/ROUND-02-ELEMENTARY.md), two-domain recovery, head unchanged.

Dependency boundaries: §1 proves the compact-slice counting estimate directly, using elementary Fourier equidistribution and upper semicontinuity, and imports ONLY D3's actual-line capacity inequality for its transport consequences. §2 uses actual normal-support classes and CORE scale separation (handles its two exceptions separately). §3 is an explicit geometric construction, not a search over witnesses. §4.1–4.2 refine the original four-probe cuts; §4.3 uses the finite cyclic identity directly plus D1's interior fixed point and elementary regular vertex moments, not D3's global measured balance or a general angle congruence. §5.1 uses D3's real graph/finite patch proof and D2 recovery; §5.2–5.3 are a counterexample to a topology-only generalization using only the ordinary Jordan crosscut theorem and D2 null-face lemma. §6 distinguishes its violated vacancy assumption from the actual cyclic model. No new external specialized theorem beyond these standard elementary mathematical facts is invoked.

Research base 903ef5121fd4139eb580d7a162275bf2ae0381b7. Add only ROUND-04.md to research/regular-polygon-dissection-wild-dense. No change to any parallel branch or ChatGPT-Context. Preserve the prior results with their explicit hypotheses and the unresolved main theorem.
