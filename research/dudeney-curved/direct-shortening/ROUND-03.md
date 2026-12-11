# Round 03 — Rank-free norm obstruction from the exterior Hermitian plane

2026-12-11 JST. Independent paper research, curved Dudeney lower bound.

Immutable inputs:
- [Round 02](https://github.com/tara-sooo/math/blob/4f208a4b4c8c48df7510809e44715b2149efee79/research/dudeney-curved/direct-shortening/ROUND-02.md), abbreviated R2. Remote blob 71bcad8327b0ed671676fcc43f7e559e18589244.
- [Round 01](https://github.com/tara-sooo/math/blob/c9c5efc202b89eca611cceeb29e460fa24442ef7/research/dudeney-curved/direct-shortening/ROUND-01.md), R1.
- [COMPRESSED-PROOF.md](https://github.com/tara-sooo/math/blob/6fb9fd39fa5b4b1c6ee1a0bc3e0b80bfd7c8121f/research/dudeney-curved/enumeration-free-independent/COMPRESSED-PROOF.md), CP.

## 0. Results and scope

The main discovery is that the exterior area quotient is a **split Hermitian plane**, and that the side-length kernel is invisible in that plane. In particular:

1. The full-column-rank hypothesis of R2 §5 is removed, not handled by separate enumeration. The ordered side form descends through the side-length map. The rational D of R2 is independent of the signed solutions used to define it, and is actually an integer.
2. The norm obstruction follows from a nonzero isotropic vector constructed by a single trivial-holonomy simple curve on the finite exterior polygon quotient. Neither the orientation double cover nor the unknown reflection coefficient is needed for the norm itself. It applies to ALL orientation-preserving exterior return regimes c=m-4,m-2,m, prior to the classification of the original relative motions or the terminal half-turn constraint.
3. The stronger consequence |D|>=8 holds, with explicit prime and parity tests. The cover's full endpoint linear system still yields the exact graph-matrix restriction of R2 §5, now without a rank assumption and with the kernel variables eliminated from the endpoint system itself.
4. The c=m exclusion is replaced by a common positive-support lemma and the norm bound: no detailed endpoint inventories or 6/7 terminal cases of CP §7.3 are needed. Only its earlier short planar localization and the already proved seven-pair tip rigidity are used.
5. In the remaining c=m-2, two-half-turn regime, a common norm argument eliminates all side degrees <=2 (both m=6 and m=7), all rank-deficient six-pair side matrices, all rank <=5, and the rank-deficient seven-pair case with a mixed tree in a minimal positive support. It also eliminates any support whose mixed components each contain at most one T side. The remaining branching terminal cases are not all eliminated by the new algebra alone.
6. An exact D=8 negative control satisfies the scalar norm and all abstract four-scale Hermitian/deck equations. It is not a complete endpoint diagram. Thus one cannot legitimately infer a universal contradiction merely from the rank-two Hermitian form and norm condition.

These are paper proofs using the pinned R1/R2 geometric and exterior-word interface, not an independent audit of all that interface or the inherited terminal proof. They preserve arbitrary closed Jordan domains, exact covers/disjoint interiors, reflections, positive-measure boundaries, and arbitrary positive square side. No residual finiteness, full internal synchronization, tangents, perimeter, or null-boundary assumption is reinstated. No large finite enumeration is a proof premise. The full case-free lower-bound proof remains open as a shortening goal; the older terminal proof is still needed for the remaining cases. No Lean implementation, independent referee verification, or literature-priority claim.

## 1. One exterior area algebra

Retain the R1 geometry and R2 §1 ledger. In particular normalize T side 2, h=sqrt(3), a=3^(1/4), and S side a, with 1<a<4/3. Retain the finite exterior returns, 6<=m<=7 pairs, at least one cross pair and at least one T-T pair (6>4a), L_T<=8, and the actual endpoint classes and complementary component words. The original curve boundaries are never synchronized.

For planar vectors let [p,q]=det(p,q). The central extension with multiplication

    (p,z)*(q,w)=(p+q,z+w+[p,q])

is the elementary Heisenberg area group. The central coordinate of the product of a closed list of edge vectors x_1,...,x_n, starting at height zero, is

    sum_(i<j) [x_i,x_j] = sum_i [p_i,p_(i+1)].

The equality follows by expanding the partial sums p_i, and the product closes in the vector coordinate. Thus this central coordinate is the directed double area, including for signed or complex-scaled steps, not just embedded polygons.

A unimodular affine map g(p)=A p+t, delta=det A in {+1,-1}, acts on the height extension by first the automorphism (p,z)->(A p,delta z) and then left multiplication by (t,c). It gives exactly R2's lift

    ghat(p,z)=(g(p),delta z+[t,A p]+c).

The endpoint defect formula (HD) is the telescoping formula for these lifts over the two flags of each paired edge. A coherent potential change of vertex coordinates is the additive version of the same determinant cancellation: its own area and its mixed area with any compatible closed assignment vanish in opposite pairs. This is (AQ), R2 §3.1. The Hermitian expression below is the complex-coordinate expression of that same central area; no new geometric area functional is introduced. We use the two proved cancellation identities with their actual endpoint/word hypotheses, not an assertion that every arbitrary affine boundary assignment is compatible.

From now until §4.3, assume all exterior returns preserve orientation. Work in the aligned complex plane. All exterior directions and paired rotations belong to L=Q(i,h), with conjugation fixing K=Q(h). This holds regardless of whether the original relative motion group is finite. Indeed exterior directions are multiples of pi/6 after the alignment by a cross pair, and each preserving pair sends its directed vector to the negative partner vector.

Let Z over L consist of the independent paired edge vectors closing on each of the two directed cap boundaries (T positive, S negative); a pair has vectors x and -A_e x, A_e a unit in L. Let P be the potential image: assign a vector in one reference frame to each identity-linear-holonomy endpoint class, transport it by the actual rotations to its vertices, assign zero at all nonidentity classes, and take directed differences. This is exactly im d0 of R2 §3.1. It is complex-linear. By AQ the directed double area descends to a Hermitian quadratic form on H=Z/P. It is Hermitian because each ordered determinant is Im(conj(x_i) x_j), with linear closure and transport equations over L.

Write c=#endpoint classes, r=#nonidentity linear holonomy classes, A=#annular and B=#Mobius complementary components. The R1/R2 word and topology conclusions give

    c=m-4+2A+B, r even, r<=2A, c congruent m mod 2.

For completeness, the cap closure map has complex rank 2: a T-T pair has nonidentity rotation (triangle positive tangents cannot be antipodal), hence spans the T closure coordinate, and a cross pair spans the S coordinate modulo it. The potential map is injective: zero edge differences give a constant on each cap, the T-T rotation forces the T constant zero, and a cross pair forces the other zero. Thus

    dim_L H = m-2-c+r.

It is positive, since otherwise AQ would give zero area for every signed side-length assignment; the rational side equations separate 1,a and supply a T-only assignment with double area 2h. This argument does not assume full column rank. By r<=2A and B even, positivity forces B=0, r=2A=c-m+4. Consequently

    dim_L H = 2.                                        (HP)

This is R2 (HC), now in complex dimension. It holds simultaneously for c=m-4,m-2,m (the upper bound c<=m is the transposition count of CP §7.1).

## 2. The side-length kernel is radical, and disappears from endpoint equations

Let M be the unsigned 7-by-m side incidence matrix: a column has a 1 at each of the two sides of a pair, or 2 in one row for a loop. Let b_T=(2,2,2,0,0,0,0), b_S=(0,0,0,1,1,1,1). Actual positive lengths solve M l=b_T+a b_S. Since a irrational, rational left-nullspace separation gives rational u,v with M u=b_T and M v=b_S. Let V_Q=M^-1(span_Q{b_T,b_S}), N_Q=ker_Q M. Thus V_Q=Q u+Q v+N_Q.

Define the integral skew matrix Omega by the ordered occurrences of pairs along each full side, in cap orders:

    Omega(p,q)=sum_sides sum_(i<j) (p_(pair i) q_(pair j)-q_(pair i) p_(pair j)).

Loop occurrences count separately. Write D=Omega(u,v), provisionally dependent on the choice of u,v.

For complex coefficients z in V_L=V_Q tensor L, with M z=x b_T+y b_S, put the vector on each occurrence equal to its actual unit tangent times its coefficient. The partner relation is correct because the actual positive lengths are equal in each pair. All full T side chords are those of a triangle scaled by x; full S chords are those of a square scaled by y. In particular the cap closures hold. Expanding partial sums on a full side gives the chord determinant plus its internal skew term. Hence the exterior double area on this subspace is the single Hermitian form

    Q(z)=2h |x|^2-2 |y|^2+(1/(2i)) z* Omega z.           (S)

Here z* is conjugate transpose, and Omega also denotes its skew matrix in pair coordinates. The first two terms are the chord polygons' directed double areas. The internal side determinant uses the same unit direction at every occurrence on that side, so its coefficient matrix is integral and independent of all directions.

By (HP) the Hermitian matrix of (S) on V_L has rank <=2. On u,v its matrix is

    G = [[2h, -i D/2],
         [i D/2, -2]],     det G = -4h-D^2/4 < 0.

Now take any k in N_Q. Put P_0=Omega(u,k), Q_0=Omega(v,k). The 3-by-3 principal matrix on u,v,k has diagonal (2h,-2,0) and all off-diagonals purely imaginary, with real skew coefficients. Its determinant is

    (P_0^2-h Q_0^2)/2.

(The three-off-diagonal product has zero real part.) Since the rank is at most two, P_0^2=h Q_0^2. The two coefficients are rational and h irrational, so both are zero. For k,k' in N_Q, the principal matrix on u,k,k' now has determinant

    -h Omega(k,k')^2/2.

It too vanishes. We have proved

    Omega(N_Q,V_Q)=0.                                  (KR)

Consequences, all exact:
- D is independent of the choice of rational u,v. In fact the restricted skew form factors through the two side scales.
- For arbitrary complex coefficients with the prescribed side rows, the full area formula is
      Q(z)=2h |x|^2-2|y|^2+D Im(conj(x)y).              (SQ)
  The kernel variables have disappeared, including all their Hermitian cross terms, without any positivity requirement on formal assignments.
- The images of u,v in H form a basis: G nondegenerate implies their independence and (HP) gives dimension two. Any k in ker_L M maps to zero in H because its pairing with both basis vectors vanishes. Equivalently its actual direction-weighted paired vectors are in the potential image P.

The last assertion is stronger than mere area invariance. In any compatible affine endpoint system with the actual fixed linear matrices, an arbitrary side-kernel variation can be removed by subtracting its transported potential at each vertex. Indeed across a pair u_(v')=A_e u_v; subtracting these potentials preserves both affine endpoint equations with the SAME translation variables. Side differences change by the kernel variation and side sums are unchanged. If cap origins are normalized, one may shift each entire cap and conjugate the translations by the corresponding chart translation. Thus the existential endpoint system with free cap origins is exactly equivalent to the one with z=xu+yv and no kernel variables. This applies on each sheet of the orientation cover as well (the other sheet uses conjugate directions and reversed orders).

This is a common kernel theorem, not a rank-deficient-case analysis. It also holds for other polygon pairs with Hermitian quotient dimension <=2 and two side scales, when the positive double-area coefficients A_0,B_0 have A_0/B_0 not a square in Q: the same minor is proportional to B_0 P_0^2-A_0 Q_0^2.

### 2.1 D is an integer; positive support reduction

Choose independent columns of M spanning its image. The associated unsigned side graph has components that are trees or odd unicyclic graphs (a loop is an odd cycle of length one). To see this, the left null equations for a connected unsigned incidence matrix are x_p+x_q=0 at edges and 2x_p=0 at loops. They have dimension one for a bipartite connected graph, zero otherwise. Independence of columns then forces a tree, or a unicycle with an odd cycle.

Solve the two side systems supported on these columns. Leaf elimination on a tree uses only integral subtraction; the initial T demands for u are even and the S demands for v integral. After pruning to an odd cycle the unique solution is half an alternating integer sum of the residual demands. Consequently u is integral and 2v is integral. Reduction modulo 2 at each side gives

    sum_(i<j) (u_i (2v_j)-(2v_i)u_j)
      = (sum u_i)(sum 2v_i)-sum_i u_i(2v_i)   mod 2.

The first product is even because the side sums are those of b_T and 2b_S. The remaining sum over all sides counts each occurrence pair twice, including loops. Therefore 2D is even, i.e.

    D is in Z.                                         (INT)

By KR this integer is independent of the chosen column basis.

We will use a positive basic support, not an arbitrary signed column basis. Among nonnegative solutions to the actual side sums choose one with minimum positive support (exists since the possible support cardinalities are finite and an actual solution exists). If its support columns are dependent, a real kernel vector supported there permits variation until one positive coordinate first vanishes, all others remaining nonnegative; a nonzero kernel vector must have both signs since every column has positive total. This contradicts minimality. Thus the support has independent columns; remove zero occurrences from the side orders. Rational separation on the support supplies u,v supported there, because its solution satisfies b_T+a b_S. They give the SAME D by KR. Positivity of the supported actual lengths is useful for estimates. No claim is made that the reduced support itself is a full exterior diagram or preserves endpoint classes. In particular endpoint arguments below are applied only to the original diagram, after checking exactly which occurrences can have been deleted.

Every side is still represented since its demand is positive. The total vertex count is seven. If the support has e edges, the number of tree components is 7-e. In a positive mixed tree any leaf of length 2 would exhaust its neighbor's capacity (or exceed it), yielding an isolated pure T-T edge; likewise a leaf S adjacent to S gives an isolated pure S-S edge. Thus all leaves of a mixed tree are S adjacent to T, with at most one per T because 2a>2. Bipartite balance forces even T and S counts in the component, by irrationality of a. There are at most three T sides in total, hence the mixed tree has exactly two T sides and exactly two leaves; it is a path. Its only possible sequences are

    S-T-T-S,      S-T-S-S-T-S.                           (MT)

Indeed both leaf neighbors must be T. Pure tree components are isolated equal-type edges. Pure components, whether trees or unicycles, contribute zero to D: choose v zero in pure T components and u zero in pure S components.

## 3. Intrinsic splitting of the exterior Hermitian plane

This removes the orientation double cover from the proof of the norm obstruction itself.

### 3.1 An isotropic-curve lemma

Glue the two abstract directed cap polygons along the paired intervals, reversing their boundary order. Denote the result by Sigma. It is a connected closed orientable polygon surface; at every endpoint class the link is its actual degree-two flag cycle. Its cell counts are (vertices,edges,faces)=(c,m,2). It has genus g=(m-c)/2. All of this concerns the finite exterior polygons only, NOT the full original owner-cylinder surface or its wild seams.

Remove the finitely many vertices from Sigma. The rotations A_e across paired edges define a flat complex line with unitary transports (one constant frame per cap, identified along each paired edge); a small loop around a vertex has its endpoint-class linear holonomy. This is just a finite collection of frames and rotations, not an affine bundle. If that holonomy is identity, the linear line extends across the vertex. Any parallel section on a connected region with nonidentity loop holonomy must be zero.

Lemma. Suppose there is an embedded simple closed curve gamma avoiding the vertices, with identity linear holonomy, such that each component of Sigma\gamma either contains a nonidentity vertex or contains a loop with nonidentity linear holonomy. Then H contains a nonzero isotropic vector over L.

Proof. Put gamma in transverse position to the finitely many edges, with finitely many crossings, no vertex intersections. This can be done with a piecewise-linear representative on the finite polygon surface, within its isotopy class. Choose a nonzero vector in L in one cap frame on gamma, and transport it along gamma; identity holonomy makes the vector single valued in transported frames. Each arc inside a cap carries a constant vector w.

At each crossing assign the signed vector w to the directed boundary edge, with sign according to the crossing orientation (one end of a cap arc has +w, the other -w). On the partner edge the contribution is the negative rotated vector, because paired directions reverse. Sum the contributions on each edge. This gives a member x of Z: at each cap, the two ends of every arc cancel.

Its total area is zero. First regard each crossing as a separate directed step in the cap boundary order. In a cap the two ends of an arc carry opposite vectors; endpoints of disjoint arcs in a disk cannot interleave. In the ordered determinant sum the terms between two noninterleaving pairs cancel (whether the pairs are disjoint or nested in the cyclic order), and the terms within a pair are zero. Hence each refined cap area is zero. Now collapse the several crossing steps on each edge to their vector sum. The change is the within-edge determinant sum of those steps. These sums cancel on paired edges because the order reverses and the same rotation preserves determinant. Thus the unrefined total area is zero too.

If x were in P, there would be vertex potentials u_v as in §1 with x_i=u_(end)-u_(start). On each cap minus the disjoint arcs of gamma, extend the boundary vertex values by constants in the cap frame, jumping by the prescribed vector across an oriented arc. This extension exists: the regions cut by disjoint properly embedded arcs in a disk have a tree adjacency graph, or one can cut along the arcs one at a time. Boundary values then agree by the given edge differences. Across paired edges the values agree under the rotation, since the initial vertex values agree and the subsequent crossing jumps agree in reverse order. Thus these constants form a parallel section on each complementary component of gamma with the polygon vertices removed. A nonidentity vertex has potential zero by definition of P, so it supplies a zero value in every adjacent cap sector. Alternatively a loop with nonidentity holonomy forces the section zero. Each punctured complementary component is connected (removing finitely many points from a surface does not disconnect it). By hypothesis the section is zero everywhere in each component. This is impossible because across gamma the jump is the transported nonzero vector. Therefore x is not in P, proving the lemma.

This proof uses only ordered determinants, the finite exterior surface, and parallel constants; it needs no triangulated intersection form, twisted Poincare duality, or classification of internal boundary orbits.

### 3.2 A suitable curve in every preserving-return regime

The elementary small-genus surface facts used here are explicit: a connected closed orientable polygon surface of Euler characteristic 2-2g has the sphere/torus/genus-two handle description for g=0,1,2; a primitive integral slope in a once-holed torus is realized by a nonseparating simple curve (e.g. the Euclidean algorithm by elementary twists of two handle curves). These standard finite surface facts are an additional topology input relative to the purely word-based R2. They involve only the exterior polygon quotient.

By HC, c=m-4,m-2,m have r=0,2,4 respectively.

- c=m-2: Sigma is a torus. Place the finitely many vertices in a disk (join them by a finite embedded tree and take its disk neighborhood). The remaining once-holed torus has two handle generators with rotations of exponents p,q in U12. A primitive integer slope with zero exponent is (q/gcd(p,q),-p/gcd(p,q)) if not both zero, or (1,0) otherwise. Here choose integer representatives of p,q. Its simple curve has identity holonomy by the abelian rotation character. It is nonseparating, and its complement contains the two nonidentity vertices. The lemma applies. No half-turn restriction is needed.
- c=m-4: all endpoint holonomies are identity, so the line extends across vertices. It is nontrivial on Sigma: a T-T pair with nonidentity rotation gives a loop crossing that identified edge and returning within the T cap, with that linear value. Sigma has genus two. Choose its two once-holed handle tori; at least one has nontrivial character since their handle generators generate the character. Choose a zero-exponent primitive slope in the other handle as above, perturbing away from vertices. The complement is connected and contains a nontrivial loop in the first handle. Again the lemma applies. This regime is already excluded by the previous motion-group argument, but the common area statement covers it too.
- c=m: Sigma is a sphere with four nonidentity vertices. Use only CP §7.1's short transposition localization: there is exactly one join in any ordering of the m pair transpositions on the two cap cycles. Since all T tips are in the one disk class Y, splitting off a cyclic T arc containing some but not all T tips is impossible. Hence every T-T pair lies within one side, and every cross pair meets a single T side. The other two T sides are entirely self-paired, with even interval counts. Since L_T<=8, at least one has exactly two intervals. Their reversed pair has a singleton middle flat with half-turn holonomy. Its complementary annulus supplies another half-turn class, by the same-order boundary rule of R1/R2. Choose a simple curve in the sphere enclosing exactly those two nonidentity vertices (connect them by an arc avoiding all other vertices and take the boundary of a small disk neighborhood). It has trivial monodromy, the product of the two half-turns, and both sides contain nonidentity vertices because r=4. The lemma applies. No detailed planar terminal inventories of CP §7.3 are used.

### 3.3 Norm theorem, independent of the original reflection coefficient

The Hermitian matrix G on the u,v basis of H is nonsingular. By §3.1–3.2 there is a nonzero isotropic vector p over L. Choose q with Hermitian pairing <p,q> nonzero; the pair is a basis. In that basis the determinant is -|<p,q>|^2, since the first diagonal is zero. Under a basis change of matrix C the determinant is multiplied by |det C|^2. Therefore

    -det G = |<p,q>/det C|^2.

With d=D/4 and det G=-4(h+d^2), we obtain

    d^2+h = z conjugate(z), z in L.                     (N)

Apply the embedding sigma of L fixing i and sending h to -h. It commutes with conjugation; hence d^2-h=|sigma(z)|^2>0. Also z sigma(z) lies in Q(i), and its squared complex norm is

    (d^2+h)(d^2-h)=d^4-3.

This proves the entire R2 NORM condition, now without a column-rank hypothesis, without original mixed signs or finite rotation order, and without the orientation double cover. The only regime hypothesis is the common preserving-return interface of §1. In particular NORM is an invariant of the split exterior Hermitian plane, not a special arithmetic identity of a reflection coefficient.

Together with INT this gives an effective uniform filter:

    D integer, |D|>4a,
    (D/4)^4-3 is a sum of two rational squares.

If d=p/q reduced, every prime congruent 3 mod 4 must have even valuation in p^4-3q^4 (because -1 is a nonsquare modulo such a prime). If 3 divides p, valuation at 3 is one. If p,q are odd, the numerator is 6 mod 8 and cannot be a rational sum of squares: clear denominators primitively; the denominator cannot be even by mod 4, and for odd denominator the squares mod 8 cannot sum to 6. In particular 3 does not divide D and v_2(D) cannot equal 2. Since D integer and 4a is between 5 and 6, |D|>=6; 6 is excluded by the prime 3, and 7 by 7^4-3*4^4=1633=23*71. Thus

    |D| >= 8.                                          (MIN)

The stronger prime and relative-norm tests remain available for larger values.

## 4. Full endpoint linear equations on the orientation cover, rank-free

This additional result is for the remaining mixed finite half-turn regime of CP §7.5 / R2 §5, with original relative rotations in U12 and all exterior returns preserving. It is not needed for the norm theorem of §3.

Use the orientation double cover, gauge the negative sheets by an actual reflection R(z)=eta conjugate(z), |eta|=1, and use lifted linear matrices over L exactly as in R2 §5.2. For each sheet impose the side rows x_+ b_T+y_+ b_S and x_- b_T+y_- b_S, the direction-weighted vertex differences, and both endpoint equations of every lifted return word, with arbitrary complex translation variables on the lifted owner graph. These are finite complex-linear equations over L. By §2 (KR plus the potential image assertion), we can impose z^+=x_+u+y_+v and z^-=x_-u+y_-v WITHOUT LOSS to their attainable scale subspace W in L^4: any discarded kernel part is removed by coherent vertex potentials preserving the affine endpoint equations. This is an actual reduction in the variables of the endpoint system, not merely a projected area equation.

HD on the orientation cover gives zero total directed area for every formal solution. By SQ, now rank-free, the exact Hermitian form on the four scales is

    Q = 2h(|x_+|^2+|x_-|^2)-2(|y_+|^2+|y_-|^2)
        +D Im(conj(x_+) y_+ - conj(x_-) y_-).             (HQ*)

The sign of the second skew term comes from reversing side order in the reflected sheet; the two chord area signs are unchanged. Thus W is totally isotropic for G direct sum conjugate(G). Its signature is (2,2), so dimension <=2. The actual solution has scale tuple (1,a,eta,a eta). Since a notin L (it is real and not in K), the plus-scale projection has rank two over L. Hence W is the graph of a unique matrix S over L. Actual scale relations and independence of 1,a force

    S = [[alpha,beta],[h beta,alpha]], eta=alpha+a beta,
    |alpha|^2+h|beta|^2=1, Re(conj(alpha) beta)=0.

The first identity of norms implies alpha nonzero: otherwise apply sigma fixing i and sending h to -h. Substitution of (1,0,alpha,h beta) into HQ* gives 4h |alpha|^2-D h Im(conj(alpha) beta)=0. Therefore D nonzero and

    beta/alpha = 4i/D = i/d,
    S=alpha [[1,i/d],[h i/d,1]],
    |alpha|^2=d^2/(d^2+h).                              (SG)

This is an explicit necessary condition for the complete word/endpoint linear system, not just the side graph. It supplies a direct exact algebraic filter: compute the attainable W by row reduction (translations appear linearly in word evaluations); its plus projection must be an isomorphism and its graph entries must satisfy SG. One can test S22=S11, S21=h S12, D S12=4i S11, and the displayed norm, without approximating the unknown eta or adding side-kernel variables. We do not assert that every actual diagram satisfying this necessary condition is realizable.

### 4.1 Sharp negative control for the scalar equations

The R2 D=12 example fails NORM. A new example shows that NORM, even together with the full abstract four-scale Hermitian and deck symmetry equations, cannot by itself reject every side graph.

Let the side graph be the path S1-T1-S2-S3-T2-S4, with consecutive edges e1,...,e5, and a loop e6 on T3. Give the edges the rational coefficient pairs

    (u,v)=(0,1),(2,-1),(-2,2),(2,-1),(0,1),(1,0).

The actual lengths u+a v are a,2-a,2a-2,2-a,a,1, all positive. The side sums are correct, and M has rank six (tree plus loop). Choose side orders T1:(e2,e1), T2:(e4,e5), T3:(e6,e6), S2:(e2,e3), S3:(e4,e3), with the leaf S orders automatic. The four nonzero side skew determinants are each +2, so D=8.

For d=2 put z0=1+h/2+3i/2. Then |z0|^2=4+h. Set alpha=2/z0 and S as in SG. Direct multiplication gives

    G+S* conjugate(G) S=0,    S conjugate(S)=I.

Moreover eta=alpha(1+i a/2) has modulus one. These are all the abstract four-scale Hermitian graph conditions and the natural antilinear sheet-swap symmetry. The D=8 side graph is NOT a full admissible endpoint diagram; the specific terminal endpoint obstruction for this path is given in §6. Thus an argument claiming that the scalar norm or all the abstract HQ* coefficients alone universally contradict the side equations would be false. Actual endpoint information or another invariant is essential.

## 5. A common positive-support bound and a new exclusion of c=m

We now give a genuinely new terminal replacement, using (MIN) and the positive-support reduction of §2.1. No exhaustive generation of side graphs is used.

### 5.1 One-T mixed components

For a mixed component in an independent positive support with exactly one T side and s_0 S sides, we claim

    |D_component| <= 2 s_0,

with equality possible only in one of these two structures:
(i) a loop on T with one S leaf (s_0=1);
(ii) a path starting at an S leaf, then its T neighbor, followed by zero or more internal S vertices, ending at an S loop core (s_0>=2).

Proof. A mixed tree requires even T count, so this component is odd unicyclic. A leaf must be S adjacent to T, and at most one leaf is possible. Thus it is an odd cycle alone or an odd cycle with a single path attached (the degree-excess identity for a unicycle gives one degree-three attachment if there is one leaf).

For an odd cycle alone, u+2v=1 on every edge, by uniqueness of the odd-cycle solution with all row sums 2. The integers u have common parity equal to the number of T vertices modulo 2 (sum u over edges equals that number). Here they are odd. For a mixed odd cycle, positivity of l=a/2+(1-a/2)u gives u>=-1; on an edge incident to S its length is <a, giving u<=1 (use a<4/3). With only one T every edge is S-incident, so u=+/-1. At the T vertex both incident u's sum 2, hence both are 1; its local determinant is zero. At any S vertex the absolute local determinant is |u|=1. Thus the bound is s_0, strictly less than 2s_0.

If the T is on the odd core, the single leaf attaches directly to it. Let ell be the odd core size. The other core vertices all have S rows, and the two core edge coefficient vectors incident to T are equal, by alternation around the odd cycle. They equal half the residual T row (2,-1), i.e. (1,-1/2). The leaf coefficient is (0,1). The determinant between the two equal core vectors is zero, and the other two determinants are +/-1, so local absolute contribution <=2. At each of the ell-1 S core vertices, |u|=1. Total <=ell+1=s_0+1, since s_0=ell. Equality with 2s_0 requires ell=1, giving (i).

If the T is off the core, the branch from the leaf starts with (0,1), then (2,-1), then alternates (-2,2),(2,-1) along subsequent S vertices. The T and each internal S on the branch contribute at most 2 in absolute value. Let t_0 count these internal S vertices; let ell be the odd S core size. At the attachment the two core vectors are again equal, now half the residual S row. Their determinant with the incoming branch vector has magnitude |u_branch|/2=1. The attachment contributes at most 2, the other ell-1 core S vertices at most 1 each. Thus

    |D_component| <= 2+2t_0+2+(ell-1)
                    =3+2t_0+ell
                    =2s_0+1-ell,

where s_0=1+t_0+ell. Equality with 2s_0 requires ell=1, giving (ii). This proves the claim. These bounds do not assume any interval endpoint pattern on the support.

### 5.2 Common one-T-support exclusion

Suppose an admissible preserving-return diagram has a positive basic support in which EVERY mixed component has at most one T side. Pure components contribute zero. Since the four S sides give sum s_0<=4, §5.1 gives |D|<=8. By MIN equality holds; all four S sides must belong to mixed components, and every mixed component must attain its upper bound. With only three T sides, at least one such component has s_0>=2, hence is of type (ii): its S leaf crosses to a T side of degree two in the support.

Every mixed component is unicyclic, so its edge count equals its vertex count. The only possible deficit e<7 in this support comes from a pure tree on the remaining T sides. Such a tree, if present, must be an isolated T-T edge, using two T sides and reducing e to six; no pure S side remains. If e=7 then m=7 and no pair was deleted. If e=6 with this pure T-T edge, m=6 is impossible since those two T sides would have degree one. For m=7 the one extra pair in the original diagram must give one extra occurrence on each of those degree-one T sides, by the true minimum two intervals per T side. It is a parallel T-T edge, leaving the mixed component unchanged.

In either possibility the original diagram has m=7 and still contains the full S leaf paired to a T interval on a degree-two T side. The latter interval touches a T tip. This contradicts the seven-pair tip rigidity: Y, the class of the three T tips, has no S tip.

For clarity this part of tip rigidity follows directly from the ledger, independent of c and half-turn classification. Write D_b for the total branch budget (to distinguish it from our integer D), s for the split S-tip count, k for the added cuts. With m=7, k=D_b+s-1, k<=D_b, and the tight k=2 profile forces s=0. If s=1 then D_b=k=1, the sole branch and cut must be in Y, contradicting l-b=2 there. Thus s=0,k=D_b-1. If Y contains S tips their count is at least two by Q; Y would need at least three branches, exhausting D_b=3, and both added cuts would have to be in that same component, requiring still more branches. Contradiction.

We have proved the exclusion for all one-T mixed supports, without splitting the argument into m=6 and m=7 or requiring full column rank.

### 5.3 Replace the full c=m terminal proof

In c=m, the planar transposition localization of CP §7.1, already used in §3.2, puts all cross pairs on one T side and confines all T-T pairs within their own sides. Hence every mixed component of the original side graph contains just that one T side; the same is true after passing to a positive basic support. Apply §5.2. This excludes c=m for every preserving-return regime.

This replaces the detailed six/seven-pair terminal cases in CP §7.3. It uses only planar localization, the common norm/minimum, and one-T positive-support inequality. It does NOT use CP §7.3's later endpoint inventories, exceptional flat-count alternatives, or S loop barrier. The short planar localization remains; no assertion that genus zero is excluded by HC alone is made.

## 6. Further terminal reductions in c=m-2, two-half-turn regime

Now use the inherited remaining terminal interface (CP §7.5 / R2 §4): one annulus with H1,H2 half-turn endpoint classes, Y a disk class of all T tips, other disk classes, and m in {6,7}. All classes have even S-tip counts; ordinary/exceptional flat parity is Hangle. For m=6 there are two disks Y,U, U has at least two S tips (Y union H cannot hold all four by the branch budget). For m=7 all S tips unsplit, Y has no S tip, U,V each have two, H tip-free; the five classes Y,U,V,H1,H2 have odd positive flat counts totaling seven, so precisely one has three flats. These are the short tip rigidity conclusions of R2 §4.1; we do not use its terminal eliminations below.

### 6.1 All side degrees at most two: one common norm estimate

Consider the actual side graph, not a reduced support. Each T vertex has degree two. For m=6 there are two degree-one S vertices and hence one path between them, with the other components cycles; for m=7 there are only cycles. A loop counts as a cycle of size one. Pure components contribute zero to D.

We first bound mixed cycles without needing column rank.

Even cycle: the bipartite balance gives two T and an even number (2 or 4) of S. The two T vertices are in opposite bipartition parts, so each arc between them contains an even number of S vertices. Choose u,v zero on the edge immediately before one T, and follow the recurrence w_next=row-w_prev with w=(u,v). Choose the shorter S arc between the two T vertices as the arc on which u alternates +2,-2; elsewhere u is zero. At the T vertices v is zero on both incident edges, since the intervening number of S vertices is even. At an S vertex the absolute local determinant is |u_prev|, at most 2, and only on the chosen arc. There are at most two S vertices there, so |D_cycle|<=4 and it is even. If there are only two S vertices, the shorter arc has zero S vertices and D_cycle=0. This choice is legitimate even for a rank-deficient even cycle because KR makes D independent of the choice.

Odd mixed cycle: use the same formula u+2v=1 and parity of u as in §5.1. All edge u>=-1; at S incidence u<=1; at T incidence u<=3 from the row sum and the lower bound. A T vertex contributes |1-u_prev|, an S vertex |u_prev|, independently of the local order's sign.
- If its T count is two, u even, S incident u=0, T contributions at most 1 each, so |D_cycle|<=2, even.
- If its T count is one or three, u odd; S contributions have magnitude one, T contributions are zero except at ends of a u=3 edge (then magnitude 2). Such edges join two T vertices and cannot share a vertex. Thus |D_cycle|<=s_0+4 floor(t_0/2), and this is an even contribution because s_0 is even for an odd T count in an odd cycle. Here t_0,s_0 count the two types in that cycle.

In m=7 a singleton exceptional flat exists by the five odd positive flat counts, and its adjacent intervals pair, giving a loop in the side graph. Hence the graph cannot be a single seven-cycle. In m=6 a path already uses at least two S vertices, so a seven-cycle is also impossible. Combining the cycle bounds with the three T/four S vertex budget gives an even total of absolute size <=6 whenever there is no mixed path. Explicitly a mixed even cycle uses two T and either two S (zero contribution, leaving at most a mixed triangle of bound 2) or four S (bound 4, leaving pure T). If all mixed cycles are odd, one with all three T has at most two S, bound 6; one with two T contributes <=2 and leaves at most a one-T cycle with at most two S, bound 2; if all have one T, their combined S count bounds the sum by 4. A pure S path, if present, can only be an isolated S-S edge by positivity and contributes zero.

The only mixed path possibilities are MT. The short path S-T-T-S contributes at most 4 (each T local determinant magnitude 2); remaining vertices are one T and two S, with cycle contribution <=2. Again total |D|<=6, even. All these cases contradict MIN.

The sole remaining mixed path is S-T-S-S-T-S. It uses all four S sides, leaving the third T vertex as a loop; it can occur only in m=6. Its four interior vertices have local determinant magnitude 2, so D=+/-8 is possible at the side level (as in §4.1). The actual endpoint condition excludes it as follows. The two full S leaf crosses touch T tips, hence put S tips in Y; parity and the presence of S tips in U imply H is tip-free. The two T middles of the crossed sides also belong to tip classes. The remaining T loop supplies one exceptional singleton. The other H class has odd positive flat count and can use only the two S flats, hence is a singleton on S. But the path contains all S vertices and no S loop. Contradiction.

This proves both six- and seven-pair degree-at-most-two cases by a common arithmetic estimate and one short endpoint exception. It is not a proof for arbitrary branching side graphs.

### 6.2 Rank-deficient supports: all rank <=5 excluded

If the side matrix has rank <=5, a positive basic support has e<=5, so at least two tree components. If one tree is mixed, it cannot use all six vertices of the long mixed path, since the other tree uses at least two. Thus it is S-T-T-S (bound 4); the remaining at most three vertices include another tree with at least two vertices, leaving no mixed cycle, and the other tree is pure. If no mixed tree, at least two pure equal-type tree edges consume four vertices, leaving at most three vertices for mixed odd unicycles.

A one-T mixed unicycle on at most three vertices has |D_component|<=4 by §5.1. The only other possible mixed unicycle has two T and one S. If it is a triangle, bound 2 as above. If it has a leaf, that S leaf is adjacent to T; the odd core must be a loop on the other T, giving S-T-T(loop). The leaf and branch vectors are (0,1),(2,-1), and the loop vector is (0,1/2); the middle contribution has magnitude 2, and the attachment contribution is at most 2 (two identical loop occurrences each have determinant magnitude 1 with the branch). So the bound is 4. These estimates include all mixed contributions since at most three vertices remain. Thus |D|<=4, contrary to MIN.

In particular all rank-deficient m=6 side matrices are excluded by a single support-count argument. No case distinction on which kernel basis occurs is required.

### 6.3 Rank-deficient seven pairs with a mixed tree

Only rank six need be considered by §6.2. A positive basic support then has six edges, exactly one tree, and the original diagram has one extra pair. Suppose the tree is mixed.

For the short MT path S-T-T-S, bound 4; the remaining one T and two S are in odd unicyclic components. By §5.1 the additional bound is 4, and attaining MIN requires both S in the one-T mixed component of equality type (ii), namely S-T-S(loop). The support therefore has three full S leaves crossing to three T sides of degree two. Let e_T be the number of T occurrences of the one extra pair. In the actual diagram the number of inner T intervals is e_T, because each supported T side had degree two. At least 3-(2-e_T)=1+e_T of the three full S leaves remain full. Every actual full S cross in m=7 must be inner T (Y has no S tip), but this exceeds the number of inner T intervals. Contradiction.

For the long MT path S1-T_A-S2-S3-T_B-S4 the remaining T_C is a loop. The extra column must lie in the span of the support columns, since rank is six. The support's only left-null condition is the alternating +/- coloring of its tree vertices, zero on T_C. Hence an extra edge involving the tree must have both endpoints in it and opposite tree bipartition signs. An extra loop on T_C cannot help the two full S leaf crosses, which still meet degree-two T sides. If the extra edge is in the tree, then in the actual m=7 diagram each leaf-neighbor pair {S1,T_A}, {S4,T_B} must be hit by one of its two endpoints: otherwise that leaf remains full and its T partner still has degree two. Opposite tree coloring rules out S1-T_B and T_A-S4. The two remaining possibilities have short common obstructions:
- S1-S4 closes the even cycle and all actual side degrees are at most two, excluded by §6.1.
- T_A-T_B makes both T_A,T_B degree three, while S1,S4 remain full. Their two crosses must be the inner intervals on those distinct T sides, supplying four distinct T flats at four distinct S tips (the two full S sides cannot be adjacent, since unsplit tips would then give one owner opposite square tips). The two S-tip classes U,V each acquire at least two flats. But just one of the five endpoint classes can have three flats, all others one. Contradiction.

This excludes rank-deficient m=7 with a mixed tree in any positive basic support. Together with §5.2 and §6.2, the rank-deficient terminal regime that is not yet covered by the new argument is narrowed to rank-six seven-pair supports with a single pure S-S tree, and odd unicyclic remaining components including a mixed component with at least two T sides. Indeed a pure T-T tree leaves at most one T for mixed components, already excluded by §5.2. We do not claim that this last scope is eliminated by KR/NORM alone.

## 7. Revised proof route, limits and verification

A shortened assembled route can use:
- R1 §§1–3 and R2 §1 (arbitrary Jordan geometry, weighted area, finite exterior returns only, local ledger, complement rank bound and orientation words).
- R2 HD and AQ for finite cap area, fully rational-angle motion exclusion and mixed infinite factorization. No previous residual finite or internal synchronization theorem.
- HC, then this round §§2–3 (rank-free split-plane theorem). c=m-4 already excluded by the earlier group-generation argument; c=m now excluded by §5, replacing CP §7.3's detailed planar terminal proof.
- For c=m-2, retain CP §7.5 for the original-sign/half-turn conclusion. This round §§5–6 give the common partial terminal reductions, with R2 §4 or CP §§8–9 retained for the remaining branching diagrams. The new results do not by themselves remove all of those old terminal lemmas.
- The four-piece upper witness remains separate and unchanged.

Mathematical dependency changes:
- NORM no longer depends on full column rank, original finite relative rotations, mixed signs, the orientation double cover, or the reflection coefficient. It depends on the exterior Hermitian dimension and the trivial-holonomy-curve lemma on a finite small-genus polygon surface.
- The original internal geometry need not produce any additional endpoint subdivisions. All curve arguments in R1/R2 remain untouched.
- The full cover endpoint system (when used for its stronger SG restriction) needs only four scale variables plus affine word translations; side-kernel coordinates can be eliminated exactly by potentials.
- CP §7.3 is replaced by the one-T support estimate and seven-pair Y rigidity. The short planar localization of CP §7.1 is retained.
- The final 6/7 case analysis is partially replaced, not wholly abolished. In particular the remaining branching c=m-2 diagrams, including the stated residual rank-deficient scope, require further work for a unified proof. D=8 passes all scalar and abstract HQ* tests, so a universal contradiction from those alone would be invalid.

For Lean: the minor argument KR, integer support argument, determinant norm, and SG matrix are finite algebra and should be separable from geometry. The isotropic-curve lemma introduces only finite oriented polygon-surface topology and disjoint arc cuts, but its formal proof and the small-genus handle/slope facts are genuine new obligations. One may instead retain the R2 cover derivation of the rank-free norm in the mixed finite regime; the intrinsic version is needed for the stronger pre-classification c=m application. No existing Lean providers are modified.

Checks in this round: exact symbolic calculations independently evaluated the two KR minors, the D=8 incidence rows/rank/skew value, its norm |z0|^2=4+h, and the two SG Hermitian/deck matrix identities. Exploratory finite endpoint/side-matrix checks were used only to look for ideas; they are not a certificate, coverage proof, or premise of any result above. All conclusions claimed as proved have the paper derivations here. No full independent referee audit of inherited geometry or terminal proof, no Lean build, no new witness verification. No claim of literature priority. Round 01 and Round 02 are retained unchanged; only this manuscript is added on the independent direct-shortening branch.
