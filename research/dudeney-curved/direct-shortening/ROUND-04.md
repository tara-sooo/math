# Round 04 — Endpoint incidence, ordered kernel gaps, and a unified terminal obstruction

2026-12-11 JST. Independent paper research on curved Dudeney.

Immutable inputs:
- [Round 03](https://github.com/tara-sooo/math/blob/d5cba342160bcb4c99c2c5a91f04765462ae7020/research/dudeney-curved/direct-shortening/ROUND-03.md), R3, blob 4827d94fb8a34d2ee26020e70de127c5e9d451af, retrieved at the fixed commit.
- [Round 02](https://github.com/tara-sooo/math/blob/4f208a4b4c8c48df7510809e44715b2149efee79/research/dudeney-curved/direct-shortening/ROUND-02.md), R2.
- [Round 01](https://github.com/tara-sooo/math/blob/c9c5efc202b89eca611cceeb29e460fa24442ef7/research/dudeney-curved/direct-shortening/ROUND-01.md), R1.
- [COMPRESSED-PROOF.md](https://github.com/tara-sooo/math/blob/6fb9fd39fa5b4b1c6ee1a0bc3e0b80bfd7c8121f/research/dudeney-curved/enumeration-free-independent/COMPRESSED-PROOF.md), CP.

## 0. Results and scope

This round obtains a complete replacement of the *remaining c=m-2 terminal elimination*, conditional on the previously derived exterior interface. It does not assume full side-matrix rank and does not classify all admissible exterior matchings.

The key new result is an endpoint incidence inequality. The signed side rows are paths in the quotient graph of exterior endpoint classes. Their boundaries occupy a space of dimension at most one in the Dudeney terminal regime. The quotient graph has cycle rank three. Thus the seven-vertex side graph has at least three connected components. This is information that the unsigned length matrix, scalar norm and abstract four-scale Hermitian conditions do not contain.

Together with R3's integer norm lower bound |D|>=8, this excludes the entire full-rank seven-pair regime by one component-size/leaf argument. All other ranks reduce to one common positive support: a pure S-S edge, a pure T loop, and a mixed path S-T-S-T(loop). That support and any one additional pair are excluded using actual endpoint types and a new order constraint from KR. In particular the formerly remaining rank-six pure-S-tree regime is closed. The old independent six/seven-pair terminal pipelines (CP §§8–9 or R2 §4 after the short tip-inventory lemma) and R3 §6's separate partial endgames are not needed.

Other proved results:
- KR implies an ordered gap balance on every even side-graph circuit. Parallel pairs on two distinct sides must occur in opposite orders, with exactly equal intervening lengths. It is an order-sensitive consequence of the area quotient, not merely the norm condition.
- The endpoint potential lattice over Z[zeta_12] is saturated in the half-turn regime; integral kernel variations have integral potentials and zero twisted path sums between exceptional classes. This supplies an actual integral structure behind the Hermitian plane.
- General signed side/endpoint rank and Hermitian dimension bounds are formulated with their explicit hypotheses, without Dudeney-specific vertex counts.
- A new unconditional application of the R1/R2 local ledger: an equilateral triangle cannot be dissected into at most three closed Jordan pieces to form a regular n-gon for any n>=7 with gcd(n,6)=1, even with reflections, positive-area boundaries and arbitrary positive target scale. In particular triangle-to-regular-heptagon needs at least four pieces. This is a lower bound, not a claim that four pieces suffice or that the result is new in the literature.

This is a paper proof route using R1–R3 and CP's retained word/geometry results, not a new independent verification of all inherited arguments. It is not literally case-free: a few elementary positive-support shapes and the endpoint of one extra pair are distinguished. No bulk enumeration is used as a proof premise. No residual orbit finiteness or simultaneous internal boundary subdivision is reinstated. No Lean changes/build, independent referee verification, or priority claim.

## 1. Interface and notation

Normalize triangle side 2, h=sqrt(3), a=3^(1/4), so 1<a<4/3. Keep the R1 finite physical two-cut graphs, half-weight area proof, selected straight carriers and finite exterior returns only; keep the R2 local incidence ledger, height-defect/area-quotient identities and their motion-group exclusions.

By R3 the preserving-return regimes have complex Hermitian quotient dimension two (HP), kernel radical (KR), D integral (INT), and norm lower bound (MIN):

    |D| >= 8.

The c=m-4 regime is excluded by the earlier word-generation argument; c=m is excluded by R3 §5 (planar localization and one-T support inequality). For the remainder c=m-2 retain CP §7.5: precisely two nonidentity endpoint classes, both half-turns, on one complementary annulus. Other exterior classes are separate disk components. The original mixed finite motion conclusion is not needed in the new terminal proof except insofar as it supplied the half-turn condition.

Here m is the number of exterior matched interval pairs, 6<=m<=7. All pairings reverse the directed cap orders T positive, S negative. Each of the three T sides has at least two intervals, and L_T<=8 (L_T<=7 when m=6, since L_S>=5). All three T tips are in one endpoint class Y. Every class has an even number of S tips, and a singleton polygon tip is impossible by its angle holonomy.

The following short inventory conclusions are retained, not the subsequent terminal cases:
- For m=6, there is a disk class other than Y containing at least two S tips. In particular not all four S tips lie in Y. Indeed Y union the exceptional annulus cannot contain all four: the leaf/branch equation (E) would require at least 5-s branches there, where s is the number of split S tips, at most two. The total branch count is at most three, and equality three forces j_S=2 and no split S tips. See R2 §4.1.
- For m=7 all S tips are unsplit; Y contains none; the two other disks U,V each contain two S tips; the exceptional annulus has none. The five exterior classes Y,U,V,H1,H2 each have an odd positive number of flats. Their total is seven, so exactly one has three flats and all others one. This is the short ledger consequence in R2 §4.1 / R3 §5.2, independent of any side-graph terminal elimination.

Two useful consequences for m=7: every full S side that crosses to T must pair to an inner T interval (one touching no T tip), since its tips cannot be in Y. No two full S sides can be adjacent: their common tip is unsplit, so the same owner contains both complete sides, including their opposite endpoints, contrary to the opposite-square-tip exclusion of R1. Hence at most two full S sides exist. In fact at most **one full S side crosses to T**. Otherwise the two full S sides are opposite and supply four distinct S tips; their length-a T partners are on distinct T sides by 2a>2, and are inner intervals with four distinct T flat endpoints. Both U,V would contain at least two flats, contradicting the unique triple-flat class.

The unsigned side incidence matrix M has seven rows (the full sides), one column per pair, with entries 1 at its two side incidences (2 for a loop). The actual strictly positive length vector l satisfies

    M l=b_T+a b_S,
    b_T=(2,2,2,0,0,0,0), b_S=(0,0,0,1,1,1,1).

R3 KR says that the integral ordered skew form

    Omega(p,q)=sum_sides sum_(i<j)
                    (p_(pair i) q_(pair j)-q_(pair i) p_(pair j))

vanishes on ker M times M^-1(span{b_T,b_S}); rational statements extend by scalars to R or L. Thus D=Omega(u,v), with M u=b_T, M v=b_S, is independent of the solutions. By R3, |D|>=8. No new proof of these inherited algebraic facts is assumed to be kernel-verified.

## 2. Endpoint incidence inequality (new)

This theorem applies to arbitrary finite paired polygon boundary intervals with reversing directed endpoint bits; it does not need the physical angles, metric lengths, or affine words.

Let Gamma be the endpoint quotient multigraph: its vertices are the actual endpoint classes, and its edges are the matched pairs, with loops and parallel edges retained. Fix one orientation per edge. Each cap boundary traverses a matched edge in one of its two directions, and the other paired occurrence traverses the opposite direction. Suppose the quotient graph is connected. Let c be its vertex count, m its edge count, n the total number of full polygon sides.

For each full side let w_s in Q^m be the signed edge-chain obtained by traversing its intervals in the cap order. Repeated edges contribute with their signed multiplicities. Put these rows in the matrix B. It is exactly an oriented incidence matrix of the side multigraph, transposed in the convention where rows are side vertices and columns are pair edges: each pair contributes +1 and -1 to its two side rows, or a zero column if both occurrences are on the same side. If d is the number of connected components of the side graph, including loop-only vertices, then

    rank_Q B = n-d.

Proof: the left-null vectors are precisely scalar functions constant on each connected component, because a column says equality at its two sides. This includes loops.

Let partial:Q^m -> Q^c be the ordinary endpoint boundary map of Gamma. For every side walk,

    partial w_s = e_(end tip class) - e_(start tip class).

Let q_j denote the number of distinct endpoint classes containing tips of cap j, and b the dimension of the span of these tip differences across all full sides. Thus b<=sum_j(q_j-1); overlapping class sets can reduce it further. Since Gamma is connected, dim ker partial=m-c+1. The span of the rows of B maps into the b-dimensional space. Therefore

    n-d <= m-c+1+b,
    d >= n-m+c-1-b.                                   (EI)

This is a rank inequality between two different incidence graphs. It uses the actual endpoint correspondences through partial w_s; it is not a consequence of the unsigned length equations.

In the Dudeney terminal regime the exterior graph is connected (two connected cap walks with a cross pair, and every quotient edge/vertex lies on a cap). The three T tips all belong to Y; the S tips belong to at most two classes, by even tip parity. Hence b<=1. Here n=7 and c=m-2, so

    d >= 3.                                            (COMP)

If all S tips happen to lie in one class, the stronger d>=4 holds, but it is not needed.

The same proof works over F_2: the side rows become the unsigned incidence modulo 2 and tip differences become sums. In particular rank_(F_2) M<=4. This is a useful integral shadow of the actual endpoint structure, though the signed rational version suffices below.

Every support subgraph of the side graph that still uses all seven vertices has at least d connected components. In particular every positive basic support used in R3 has at least three components and thus every component has at most five vertices.

## 3. Ordered gap invariants and the integral potential lattice

### 3.1 Kernel gap balance (new)

Consider an even simple cycle in the side multigraph, including the two-edge cycle of parallel pairs joining two distinct sides. Give its consecutive edges alternating coefficients +1,-1, and put zero on other pairs. The resulting integer vector k lies in ker M. At each side vertex on the cycle exactly one of its two cycle occurrences has coefficient +1 and the other -1. If the + occurrence precedes the - occurrence in that full side's directed order, let eps_s=+1, otherwise -1. For any z, the contribution of this side to Omega(k,z) is

    eps_s ( z_e+z_f+2 sum_(occurrences strictly between e,f) z_occ ).

To see this, expand the definition of Omega. An occurrence outside the two selected positions contributes zero (the two coefficients cancel); one strictly between them contributes twice its coefficient z_occ; the selected positions contribute z_e+z_f with the same sign. Loop occurrences of other pairs count separately as always.

Consequently KR gives the exact ordered gap identity

    sum_(cycle sides) eps_s
         ( z_e+z_f+2 sum_between z_occ )=0               (GAP)

for every z with side rows in the two-scale space. In particular this applies separately to the rational u,v and to the strictly positive actual length vector l.

For two parallel pairs e,f between distinct sides X,Z, (GAP) has just two terms. Their quantities in parentheses for z=l are strictly positive. Thus the signs must be opposite, and their equality then gives

    the two pairs occur in opposite orders on X and Z,
    sum_between_on_X l_occ = sum_between_on_Z l_occ.    (PAR)

In particular adjacency on one side implies adjacency on the other. This is the desired common *order* obstruction; a parallel length redistribution is not merely an unconstrained one-dimensional ambiguity. We will use PAR to close the final residual support case.

PAR is limited here to distinct full sides with the two pair columns equal and each occurring once per side. A loop pair has two occurrences on one side and needs the corresponding multi-occurrence version of Omega; we do not apply the two-position proof to such a loop.

### 3.2 Integral potential saturation (new)

Use the aligned complex frame, L=Q(i,h) and O=Z[zeta_12] (all the exterior unit directions and transport rotations are twelfth roots of unity, hence units of O). We do not need a proof that O is a PID or an assertion of a particular discriminant of the full exterior lattice.

Let Z_O be the O-module of compatible closed paired vector assignments with entries in O. Let P_O be the image of the O-valued coherent endpoint potentials, where potentials at nonidentity classes are zero, as in R3. The field-space version is P_L.

Claim, whenever the connected endpoint graph has a nonidentity class:

    Z_O intersect P_L = P_O.                            (SAT)

Indeed a field-valued coherent potential is zero at every nonidentity class. Start at one such class and propagate along a path in the connected endpoint graph. The difference across an oriented edge is its vector assignment in the occurrence's cap frame. Changing from one representative flag to another at a vertex uses a product of paired rotations, a unit of O. Since all edge differences are in O and the starting value is zero, the potentials in every frame along the path are in O. Consistency is already supplied by the field-valued potential. Thus every class potential belongs to O, proving SAT. This includes the half-turn classes, whose value is zero; no division by 2 is needed.

It follows that Z_O/P_O is torsion-free over O: if a nonzero scalar of O times an integral assignment is in P_O, the assignment is in P_L, hence in P_O. After extension to L the quotient is the exterior Hermitian plane H of R3. A nonzero isotropic vector of R3's simple-curve construction can be represented integrally by taking the initial transported vector 1; each crossing is a signed root of unity, all sums are in O, and the class remains nonzero by the R3 argument. We do not assert that an arbitrary such class is primitive or that its integral pairings are unimodular.

By R3 KR plus the potential-image conclusion, for every integer k in ker M, the direction-weighted vector assignment is in P_L, hence in P_O by SAT. Along any endpoint-graph path joining two exceptional classes, transport the consecutive edge differences to the initial frame using the chosen flag rotations. Their sum is zero because it is the telescoping difference of the zero endpoint potentials. Thus every integral kernel vector obeys an exact integer relation in O for each such path. This is additional structural information, not just the rational skew identity. The terminal proof below needs only PAR, not a separate lattice-index estimate.

In the side-scale lattice, the supported u integral and 2v integral from R3 INT yield classes [u],[2v] spanning a rank-two O-sublattice with Hermitian Gram matrix

    [[2h, -iD],
     [iD, -8]]

in the direction-weighted coordinates, of determinant -16h-D^2. It need not be the full lattice; we do not infer an unproved index bound from this matrix. The integral potential theorem and gap identity are the rigorous lattice/order constraints used here.

## 4. Positive support reductions with a single norm bound

We prove the small support facts explicitly, in order to replace the old endpoint-by-endpoint branching pipelines.

Choose a nonnegative solution of the actual side rows having minimum positive support. As in R3 §2.1, a supported kernel dependence would permit movement to delete a positive coordinate, so the support columns are independent. Each side remains present by positive row demand. The supported graph has e edges, each component a tree or an odd unicycle (loops are odd cycles of length one). This follows from the unsigned incidence left-null equation x_p+x_q=0 (and 2x_p=0 for a loop), which gives rank n_C-1 on a bipartite component and n_C otherwise. A connected independent component therefore has n_C-1 tree edges or n_C edges with its unique cycle odd. Rational separation on the support gives u,v supported there; its D is exactly the original D by KR. Drop only zero occurrences in the side orders when computing D. We do not treat a reduced support as a true endpoint diagram.

Write t,s for the number of T and S vertices in a side-graph component, and w_e=(u_e,v_e). Row sums are (2,0) at T and (0,1) at S. A leaf in a mixed positive component must be S adjacent to T: a T leaf of length 2 is too long for S, or exhausts a T neighbor; an S leaf adjacent to S likewise exhausts its neighbor. An exhausted neighbor would make the whole component an isolated pure edge. At most one S leaf can attach to a T, by 2a>2. A pure tree is an isolated same-type edge. Pure components contribute zero to D by taking the other scale identically zero there.

A mixed tree has even counts of each type, by bipartition row balance and irrationality of a. With at most three T vertices, it has two T and either two or four S vertices, and its leaves are exactly two S vertices (a tree has at least two leaves, at most one at each T). Hence it is one of the paths

    S-T-T-S,   S-T-S-S-T-S.

The latter has six vertices, impossible by COMP for any support. The former has local skew bound 4: its edge coefficients are (0,1),(2,-1),(0,1), so the two inner vertices each contribute magnitude 2.

We will use the one-T mixed unicycle bound |D_C|<=2s of R3 §5.1 (including arbitrary side order). The following few local estimates cover all larger mixed support shapes needed. They are not an enumeration of exterior matchings.

### 4.1 Mixed odd cycles (no leaves)

For a mixed odd cycle, solve the row sums for u+2v: it equals 1 on each edge, by uniqueness with row sum 2. Also u is integral, and all u have common parity t mod2, because consecutive values sum to 0 or 2, and the sum of all edge u's is t. Positivity of

    l_e=a/2+(1-a/2)u_e

gives u_e>=-1 using a<4/3. At an S-incident edge l_e<a, hence u_e<=1; at any edge u_e<=3 by the row sums and lower bound. The absolute local skew contribution of a degree-two vertex is |1-u_prev| at T and |u_prev| at S (substitute v=(1-u)/2 in the determinant).

If t=2, every u is even, all S-incident u are zero, and the T contributions are each at most one (u=0 or 2); hence |D_C|<=2. If t=1 or 3, the S contributions are one; T contributions are zero except at the ends of u=3 edges, where they are two. Those edges join T to T and cannot share a vertex, since two such u's cannot sum to 2. Thus |D_C|<=s+4 floor(t/2). In particular for a mixed odd cycle of at most five vertices with t=3, |D_C|<=6.

With all mixed components leaf-free, COMP and the three T/four S vertex budget imply total |D|<=6: a component with all three T has at most two S and contributes <=6; one with two T contributes <=2, with the remaining one T able to contribute at most the remaining S count <=3; and if all have one T, the S counts sum to at most four. No positivity/order assumption beyond the actual supported rows is needed.

### 4.2 Small mixed unicycles with leaves

For clarity the only additional numerical bounds needed for the support reduction are recorded here.

**Two T, one S (three vertices).** Either an odd triangle (bound 2 above), or a loop core and a path from the S leaf. The latter is S-T-T(loop): a T leaf is impossible. Its successive coefficient vectors, including the loop, are (0,1),(2,-1),(0,1/2). The middle T contributes at most 2, and the loop vertex at most 2 (two occurrences of the same loop vector). Bound 4.

**Three T, one S (four vertices).** The only possible leaf is the S, so there is exactly one leaf (an odd cycle alone cannot have four vertices). In an odd unicycle with one leaf, the degree-excess identity gives one degree-three vertex and all other nonleaf vertices degree two. It is a cycle with one path attached. Either it is the triangle of T vertices with one S leaf attached directly, or the path S-T-T-T(loop). For the triangle the residual demand at its attachment is (2,-1); the two incident core vectors equal (1,-1/2), the third core vector is (1,1/2). The attachment contributes <=2 and the two other T vertices each <=1, total <=4. For the loop path the successive vectors are (0,1),(2,-1),(0,1),(1,-1/2); each of the three T vertices contributes <=2, total <=6.

**Two T, two S (four vertices).** There must be one or two leaves. If two, they are the two S, attached to distinct T. The core must be a loop on one T with a connecting T-T edge; its nonloop T has residual length 2-a after its leaf, so the T-T edge exhausts exactly the same residual demand at the loop T, making the loop length zero. Impossible. If there is one leaf, it is a single path attached to an odd core. If the core is a triangle, the row demands on it after the S leaf are 2-a,2,a; the largest equals the sum of the other two, forcing one edge zero. If the core is a loop, its three-edge branch starts S-T. Continuing T-S(loop) gives successive lengths a,2-a,a, exhausting the S loop row. Thus the only positive support is

    S_leaf -- T -- S -- T(loop).                       (PATH)

Its successive coefficient vectors are (0,1),(2,-1),(-2,2),(2,-1), the last for the loop. Their actual lengths a,2-a,2a-2,2-a are all positive. The two internal nonloop vertices each contribute at most 2, the loop vertex at most 4; hence |D_C|<=8. No assertion about the endpoint classes of this support is made.

These cases follow from the one-leaf structure and row sums; the coefficient lists simply verify the claimed small skew bounds. A two-vertex mixed odd unicycle is necessarily a T loop with an S leaf and has bound 2 (also the one-T bound). An odd cycle of size three has the estimates of §4.1.

## 5. Full-rank seven-pair diagrams: common bound

Suppose the positive support has e=7. Then m=7 and no pair was deleted. All components are odd unicycles, and by COMP each has at most five vertices. In this paragraph the support is the original diagram, so the actual m=7 full-side/endpoint restrictions from §1 apply.

There is at most one S leaf in all mixed components: every such leaf is a full S cross, and §1 excluded two full S crosses. If no mixed leaf exists, §4.1 gives |D|<=6.

Otherwise there is a unique mixed leaf. In its component there is exactly one degree-three vertex, and the rest of the nonleaf vertices have degree two (sum of d-2 is zero in a unicycle). Its T neighbor must have degree at least three: its partner of the full S side is inner T, which requires at least three intervals on that T side. Thus the T neighbor is the branch on the core, and the leaf is attached directly to the odd core. The component size is even (odd core plus one leaf), and at most five, so it is two or four.

If size two, its contribution is <=2. At least two other components use the remaining five vertices, so every remaining mixed cycle has odd size at most three, and at most one such mixed cycle can occur. Its bound is at most 2. Total <=4.

If size four, the core is a triangle. With two T and two S, positivity fails as in §4.2. With three T and one S, the triangle-leaf bound is 4. With one T and three S, the same calculation gives 4: the attachment has two equal core vectors (1,-1/2), the remaining core vector (-1,3/2), so the attachment contributes <=2 and each other vertex <=1. In detail the remaining core S rows are (0,1), so the third core vector is (-1,3/2). At least two other components use the remaining three vertices, with no mixed leaf and no mixed cycle (a mixed odd cycle needs at least three vertices in one component). Total <=4.

In every case |D|<=6 contradicts MIN. This excludes all full-rank seven-pair diagrams, including branching ones, without distinguishing exterior flat arrangements or which side has degree three/four.

## 6. All smaller supports reduce to one common structure

In an independent support with e edges on seven vertices, the number of tree components is 7-e.

If e<=5 there are at least two trees. If one tree is mixed, it is the short mixed path (the long one was excluded by COMP), consuming four vertices, and any other tree is a pure edge on two vertices. No mixed unicycle can remain on the last vertex. Thus |D|<=4. If no mixed tree exists, two pure tree edges consume at least four vertices, leaving at most three vertices for mixed unicycles; §4's bounds give |D|<=4. Both contradict MIN. In particular every positive basic support has at least six edges. This re-establishes the necessary support-size statement independently of whether the full matrix has larger rank.

It remains e=6, so exactly one tree. There are at least three components. If the tree is mixed, the short path uses four vertices, and the other three vertices are divided between at least two components. At most one two-vertex mixed unicycle can contribute, at most 2; total |D|<=6. If the tree is pure T-T, only one T remains, in at most one mixed component. At least one other component is required in addition to the tree and that mixed component, so at most three S can be in the mixed component. The one-T bound gives |D|<=6.

Thus the sole tree is a pure S-S edge. The other five vertices (three T, two S) are divided between at least two odd-unicyclic components. If every mixed component has one T, the one-T bound gives total <=4. Otherwise a mixed component with at least two T has size three or four (at most four because of the additional component). Size three is two T and one S, bound <=4, with the remaining possible mixed component on one T and one S contributing <=2. Size four with three T and one S has bound <=6. Size four with two T and two S is necessarily PATH of §4.2, leaving one pure T loop.

We have proved, without using the actual number of intervals on any branching side, that a surviving e=6 support consists of exactly:

    (i)   a pure S-S edge (two S vertices),
    (ii)  a pure T loop (one T vertex),
    (iii) S_leaf -- T_B -- S_Q -- T_A(loop).

Name the S leaf F, the intermediate S side Q, and the third T side C. The loop on T_A is part of (iii), distinct from the pure loop on C. The mixed edges are F-B, B-Q, Q-A, and the loop A-A. The support has three connected components and degree profile T=(3,2,2), S=(1,2,1,1), up to labels. Its |D| is at most 8; MIN would force equality, but we do not even need its order-specific equality conditions.

This is a common support reduction for m=6 and rank-deficient m=7. It replaces the previous distinct terminal side-degree and full-side pipelines.

## 7. Close the common support by actual endpoint order

### 7.1 No extra pair

If m=6, e=6 is the actual diagram. The pure S-S edge is a pair of full sides. They must be opposite: adjacent full sides paired in reversed order would isolate their common tip in a singleton endpoint class, impossible (its holonomy is neither identity nor a half-turn).

The opposite pair identifies the two tips of F to one another and the two tips of Q to one another (read its reversed endpoint matching). The full F crosses to a two-interval T side B, so one endpoint is a T tip in Y. Both tips of F therefore lie in Y, and B's middle flat belongs to Y too. The tips of Q cannot be in Y because not all four S tips can be there (§1). The remaining B interval has both endpoints in Y; it pairs to an interval of Q, each of which touches a Q tip outside Y. A pair must have identical unordered endpoint-class pairs. Contradiction.

### 7.2 One extra pair

If m=7 and e=6, the original diagram adds exactly one pair to the support. Since the support has exactly three components, COMP for the original graph prohibits that pair from joining distinct support components. If the extra pair is outside the mixed component, F remains a full S side crossing to a two-interval T side B, impossible by §1. Hence it lies in the mixed component. The pure S-S pair remains full and opposite. If the extra pair does not touch F, three S sides would be full (F plus the pure S pair), impossible because m=7 has no adjacent full S sides. Thus its endpoints are F and one of F,Q,A,B.

The opposite pure full pair makes the two F tips one class U and the two Q tips another V; these are distinct by the seven-pair inventory. Both are different from Y.

If the extra pair is F-F or F-Q, use KR to change positive support, removing Q-A and keeping the extra pair. A becomes a pure loop of length 1; C and the pure S-S pair are unchanged. In the F-F case the remaining mixed component has Q-B length a, B-F length 2-a, F loop length a-1. In the F-Q case the remaining mixed component is the triangle B,F,Q with lengths 1,1,a-1 on B-F,B-Q,F-Q. These are strictly positive solutions with one mixed T and two S. The one-T bound gives |D|<=4 for this alternative support, whereas D is unchanged by KR. Contradiction. This is a common positive-support pivot, not a new endpoint inventory.

If the extra pair is F-A, both F and Q have two intervals and B still has two intervals, both crossing to F and Q. Every interval on B touches a T tip in Y. Its partner on the S side must therefore touch that S side's middle (no S tip is in Y). The other B endpoint is its single middle flat, which must match a tip of F for one interval, and a tip of Q for the other. Thus U=V, impossible.

If the extra pair is F-B, it is parallel to the supported F-B pair. The two F intervals are adjacent, so PAR forces their two B partners adjacent and in opposite order. With the reversed pair endpoint bits, the two outer endpoints of that adjacent two-interval block on B match the two F tips (the common endpoint matches the F middle). But B now has only three intervals, and every block of two consecutive intervals contains a T tip at one of its two outer endpoints. This would put an F tip in Y, impossible.

These exhaust the single extra pair by its other endpoint, not by a matching enumeration. The residual support is excluded. In particular this last case is where actual order, not merely the scalar norm, is essential; the parallel gap invariant gives the precise reason why the possible nonmonotone split is unavailable.

## 8. Assembled Dudeney lower-bound route

The following is the intended shortened paper proof, with exact inherited dependencies:
1. R1 §§1–3 and R2 §1: arbitrary Jordan geometry, half-weight area scale rigidity, exclusive triangle tips/opposite square-tip exclusion, finite straight exterior return bands, direct owner-cylinder surface and local ledger. Retain R1 §5's normal-crossing argument for complementary rank. No internal orbit finiteness or complete boundary synchronization.
2. R2 HD/AQ and §3.2: rational-angle motion exclusion and mixed infinite rotation exclusion. HC supplies the simultaneous preserving-return holonomy count.
3. R3 §§2–3: rank-free Hermitian plane, kernel radical, integer D and norm lower bound MIN. R3 §5 excludes c=m via planar localization and one-T support inequality; c=m-4 remains excluded by word generation.
4. CP §7.5 supplies the two half-turn classes for c=m-2. Retain only the short tip/flat inventories of R2 §4.1 (also in R3) and the original m bounds. Use this round EI, COMP, KR/PAR, MIN, and §§4–7 to exclude the entire remaining terminal regime.
5. The four-piece polygonal upper witness is independent and retained.

Removed by this round:
- CP §§8–9 / R2 §4's detailed six/seven-pair endgames after their short inventory statements.
- R3 §6's separate degree-two, low-rank and mixed-tree partial terminal routes; the new support argument covers their scopes as well as all branching full-rank and rank-six pure-S-tree cases.
- Any need to test the full endpoint/return-word matrix S of SG in the terminal proof. SG remains a valid additional necessary condition but is not needed by this new route.
- The need to bound D over all individual exterior pairing orders or assume a universal false |D|<8 for side graphs alone.

Retained: the earlier c=m planar-localization step and its R3 norm support proof, two-half-turn word argument, small complement topology, exterior surface isotropic-curve lemma, and the short tip inventories. The new terminal proof still distinguishes support sizes and a few forced local shapes; a literally case-free proof is not claimed. In particular the small estimates in §4 are explicit tree/odd-core arguments, not a bulk finite checker.

## 9. General principles and a concrete non-Dudeney lower bound

### 9.1 Exterior graph/Hermitian dimension (conditional general statement)

For any finite family of f oriented cap cycles, freely pair the intervals with orientation-preserving linear rotations and reversed directed endpoint bits. Suppose the finite face-pairing graph is connected and its rotation character has a nonidentity value on a loop. Use any conjugation-stable complex coefficient field containing the rotations. Let c be the number of endpoint cycles, m the number of interval pairs, r the number of endpoint cycles with nonidentity linear holonomy.

Define the complex vector space Z of compatible paired edge vectors closing on each cap, and the potential image P with zero at nonidentity classes. The closure map has rank f: a linear annihilator gives a covector in each cap satisfying the dual rotation relations across paired edges; connectivity and a nontrivial loop rotation force it zero (a nonidentity plane rotation has no nonzero fixed complex coordinate). Equivalently the same assertion follows directly from the complex coefficient equations. The potential map is injective: vanishing differences give one constant per cap, transported coherently, and the nontrivial loop forces zero. Thus

    dim H = m-f-c+r,    H=Z/P.                          (DIM)

AQ's determinant cancellation works for any number of cap cycles. In the connected closed orientable exterior polygon quotient, Euler gives c-m+f=2-2g, hence dim H=2g-2+r. This statement requires the connected/nontrivial rotation hypotheses; without them closure rank and potential injectivity need corrections. The area form may have further radical in general; no universal nondegeneracy is presumed.

For a two-polygon dissection into k Jordan disks suppose the physical graphs are finite connected cellular graphs with the actual cyclic/chain links, the owner-cylinder construction gives the closed surface X, and a finite exterior return neighborhood N (two disks and m bands) exists. Assume the preserving-return and nontrivial rotation hypotheses above. These are explicitly hypotheses of this general dimension bound, not assertions established for every arbitrary-k dissection in this round.

At each level the graph has k interior disk faces plus the exterior face; its Euler characteristic is 1-k. Attaching each cylinder along its two boundary circles changes Euler by zero, then attaching the two exterior disks adds two. Thus chi(X)=4-2k. Since chi(N)=2-m,

    sum_P chi(P)=m-2k+2,

where P ranges over complementary surfaces with nonempty boundary. If a complementary surface has chi=1 it is a disk, its one boundary word is trivial and contributes one to c-r. Every other complementary surface has chi<=0 and contributes a nonnegative amount to c-r. Hence c-r>=m-2k+2. By DIM with f=2,

    dim H <= 2k-4.                                     (PIECE)

No rank-zero/one classification of the non-disk complements is needed for this inequality. This isolates the connection between piece count and exterior Hermitian dimension. For k=3, the two-scale area Gram matrix in Dudeney forces equality, which is the underlying reason that KR becomes so strong.

More generally when the positive double-area coefficients of two reference polygons are A_0,B_0, the side skew form is integral as before, and the two-scale Hermitian matrix is [[A_0,-iD/2],[iD/2,-B_0]]. If dim H<=2, the kernel-minor identity is proportional to B_0 P^2-A_0 Q^2, yielding KR whenever A_0/B_0 is not a rational square. If H is split, A_0 B_0+D^2/4 is a norm from the chosen complex field to its fixed real subfield. These are the explicit hypotheses needed for the generalized arithmetic obstruction; splitness must be proved from actual geometry/topology, not assumed for arbitrary polygon pairs.

EI likewise applies to all such exterior graphs and is independent of the unitary field, piece count, area coefficients and norms. It needs only the orientation bit, the side-walk decomposition and connectedness. This may be useful even when there is no Hermitian reduction.

### 9.2 Angle/Euler lower bounds for regular polygons

The same local ledger yields a concrete result that does not assume preserving returns, a split Hermitian plane, or any finite internal synchronization.

**Theorem.** Let n>=7 be relatively prime to 6. An equilateral triangle and a regular n-gon cannot be two placements of at most three closed Jordan regions under arbitrary planar isometries, with exact covers and pairwise disjoint interiors. No boundary measure or length assumption is needed, and the target side is arbitrary positive. In particular at least four pieces are necessary for the triangle-to-regular-heptagon problem. No assertion is made about its exact minimum.

Proof.

Normalize the triangle side to 2. The R1 finite physical two-crosscut argument applies verbatim to convex polygon targets for k<=3: it concerns Jordan disks, not the numbers or angles of the outer vertices. The half-weight function 1_int+1_boundary/2 sums to 1 off the finite triple set and null outer polygon boundary, so integration forces the target area h=sqrt(3), even for positive-area piece boundaries.

The circumradius R of the regular n-gon satisfies

    (n/2) R^2 sin(2pi/n)=h.

Since n>=7, 0<2pi/n<pi/2. Concavity of sine gives sin x>=2x/pi on this interval, hence (n/2)sin(2pi/n)>=2>h. Thus R<1, target diameter <=2R<2. No piece can contain two T tips; at most two pieces are impossible, and with three pieces each exclusively owns one T tip. Consequently every T side has a true exterior junction, so j_T>=3, and every owner has an open exterior T arc. These are the only diameter/ownership constraints needed; no analogue of the square's opposite-tip exclusion is used.

Apply R1's finite selected straight carrier construction and exterior return proof. For this application one does not need the special f<=2 score, a cross pair, or any terminal pair-count bound. Finitely many original junctions give finitely many through states (at a convex exterior no owner can pass straight through a true junction). The degree-one point paths on finite-length carriers have finitely many singular exterior starts and paired regular return intervals, as in R1 §2. At least one regular strip is removed from each owner annulus because each owner has a T exterior arc. Glue the actual boundary cylinders and caps and take the finite exterior band neighborhood N. It may be disconnected: the local rectangle and ledger proofs do not require N connected. X is connected by its level graphs and owner cylinders, and N is nonempty, so every complementary component has nonempty boundary. In particular chi(P)<=1. The residual rectangles have independent upper and lower subdivisions, exactly as in R1; no curved boundary orbits are synchronized.

Use the R2 local ledger (L). It is valid for any polygon wedges. Let a complement component contain t triangle tips and v regular-n-gon tips. Equality of the two sums of positive owner secant turns implies

    2t/3 - 2v/n is an integer,

since all other degree-excess terms are integers, and the regular vertex deficits divided by pi are 2/3 and 2/n. Multiply by 3n; gcd(n,6)=1 gives 3 divides t and n divides v. Thus all three T tips occur in one component Y, and all n other tips occur in one component Z, possibly the same.

Let s be the total number of split regular-n-gon tips, j the true exterior junction count on that polygon. Then s<=j. There are no split T tips. Let D_b be the total branch budget, i.e. interior triples plus double exterior junctions in the two placements. The two-cut degree excess gives

    D_b=8-j_T-j <= 5-j <= 5-s.

On the other hand (E) holds unchanged: for each complement, 2 chi(P)=l_P-b_P, with l_P the number of unsplit tips plus added exterior cuts in that component. This follows from the same rectangle ledger: exterior true junctions and split-tip counts cancel exactly, irrespective of polygon angle sizes. Since chi(P)<=1, b_P>=l_P-2. Summing over the at most two components Y,Z, all 3+n-s unsplit polygon tips are included, while added cuts can only increase l. Thus

    D_b >= 3+n-s-4 = n-1-s.

If Y=Z the stronger bound n+1-s holds, but is not required. Combining inequalities gives n<=6, contrary to hypothesis. QED.

This theorem covers n=7,11,13,17,... and all composite n>=7 coprime to 6 as well. It uses the same arbitrary-Jordan local Euler/turn ledger that powered the Dudeney exterior theory, and demonstrates a nontrivial lower bound without its specific terminal analysis. The regular-n target scale was not assumed in advance; it was forced by the half-weight area proof.

A conditional more general angle-budget principle: if a k-piece polygon-pair model has finite connected physical cell graphs, actual exterior return bands leaving every owner annulus cut by at least one strip, and the local ledger, let p+q be the total polygon-tip count, s_P+s_Q the split-tip count, j_P+j_Q true exterior junction count. If all tips are confined by the curvature congruences to at most g_0 complementary components, then

    p+q-s_P-s_Q-2g_0 <= 4(k-1)-j_P-j_Q.

Here the generalized branch count is the sum of degree excess at internal sites plus degree excess beyond one at true exterior junctions. The proof is just 2 chi=l-b on those components and the planar Euler degree excess per level. This conditional form allows odd relatively prime regular polygon pairs (then g_0<=2) as one example. For arbitrary k the stated finite-graph/strip supply and local-link hypotheses must actually be established; this manuscript does not claim that they follow automatically from every arbitrary Jordan dissection. The preceding k<=3 triangle/regular-n theorem has all its required geometric supply from the two-cut argument.

## 10. Checks, limitations, and formalization

The main rank insight was discovered by inspecting small endpoint pairings and signed versus unsigned side matrices; exploratory code used floating Gaussian elimination only as a diagnostic and is not a certificate. No candidate enumeration count, LP result or numerical feasibility check appears in the proof. The exact SymPy checks performed separately evaluated the row solutions and local determinant maxima for the small two-/three-T support shapes in §4, including the three zero-length rejected configurations, and agreed with the explicit paper calculations. The proof uses those explicit coefficients and inequalities, not the computational output.

The new endgame uses EI (ordinary graph incidence rank), KR/PAR (integer skew expansion), MIN (inherited norm lower bound), small support counts, and actual endpoint types in one final support. These are more promising Lean targets than the old large family of terminal endpoint cases. SAT is a finite integral propagation lemma. The general triangle/regular-n result uses no new analytic regularity hypotheses, but formalization still requires the arbitrary-Jordan cut and ledger lemmas. We have not independently replayed all inherited R1/R2/R3 geometry, the genus/curve proof of NORM, CP's remaining word steps, or the upper witness. No kernel build was attempted.

No claim that this is the shortest possible proof, or that general dissection number bounds for all k have been established. The full proposed lower-bound route is now connected without the old terminal pipelines, conditional on the earlier paper lemmas. A future shortening might eliminate the remaining small support alternatives or derive MIN directly from an integral pairing without the exterior genus facts. These are optional further tasks, not missing premises of the replacement terminal proof.

Round 01–03 and all other research/formalization branches are to be preserved. Only ROUND-04.md is added to the independent direct-shortening branch.
