# Round 02 — Local turning, affine height defects, and exterior area reduction

2026-12-11 JST. Independent paper research on the arbitrary-Jordan curved Dudeney lower bound.

Sources (immutable):
- [Round 01](https://github.com/tara-sooo/math/blob/c9c5efc202b89eca611cceeb29e460fa24442ef7/research/dudeney-curved/direct-shortening/ROUND-01.md), abbreviated R1, blob c4c35014611ec42378e972566fc91ce29179f97f. The branch copy was re-read and matched that blob.
- [COMPRESSED-PROOF.md](https://github.com/tara-sooo/math/blob/6fb9fd39fa5b4b1c6ee1a0bc3e0b80bfd7c8121f/research/dudeney-curved/enumeration-free-independent/COMPRESSED-PROOF.md), abbreviated CP, with AUDIT.md and LEAN-PLAN.md at the same pin.
- The original statement and four-piece upper witness remain the pinned ones cited in CP/R1.

## 0. Results and exact scope

This round proves the following replacements at the paper level:

1. R1's turning charge needs no global polygonal approximation, only local straightening of finitely many physical vertices. Euler and turning are a single two-coordinate incidence ledger.
2. The affine area lemma (A) has a purely finite algebraic proof by a central height extension of unimodular affine maps. No affine bundle construction, triangulation area, or extension of boundary sections over complementary surfaces is needed. It is valid for arbitrary finite cap/word systems with the indicated disk, annulus and reversing-square relations, including more than two polygons and general area-preserving/reversing affine maps.
3. A new exterior area-quotient lemma excludes the entire mixed-sign infinite-rotation regime without CP §6.1's fixed-side localization, three inventories, or side-length chain cases. It also unifies the trivial-holonomy exactness obstruction with a count of *all* nontrivial endpoint classes for orientation-preserving returns.
4. A new terminal proof for the c=m-2, two-half-turn regime replaces CP §§8–9. It begins with a common lemma for the T-tip component Y with one flat and no S tips, covering both m=6 and m=7. It then uses the small remaining Y inventories. It is not case-free; it avoids the old separate general singleton-existence argument and uses positive lengths, flags and charge rather than a large enumeration. The earlier c=m planar-localization exclusion (CP §7.3) is retained.
5. Independently, a new conditional orientation-double-cover norm obstruction applies to the remaining mixed finite-rotation regime when the unsigned side-length matrix has full column rank. It gives a scalar order-sensitive invariant and an arithmetic necessary condition. It is **not** a premise of the proof in items 1–4, and does not yet eliminate all remaining cases.

Together with the retained R1/CP lemmas these give a further shortened paper route to the full lower bound. No residual finiteness or complete internal synchronization is reinstated. All original hypotheses remain: arbitrary closed Jordan domains, arbitrary planar isometries including reflections, exact covers and disjoint interiors, positive-measure boundaries permitted, arbitrary positive square side. No finite perimeter/tangent assumption. The four-piece upper witness is inherited, not re-executed. New arguments have not been independently refereed or Lean checked. This is mathematical derivation, not a claim of literature priority.

## 1. One incidence ledger, with local rather than global straightening

Retain R1 §§1–3: side 2 triangle, h=sqrt(3), a=3^(1/4), finite physical two-cut graphs, selected finite straight carriers, exterior returns, k<=f<=2, the tight f=2 profile, at least one cross pair, and the directly glued owner annuli X. The chosen closed middle strips of regular exterior returns define N. Each remaining owner rectangle in a complementary surface P has one horizontal residual arc in each placement. Each owner has a removed strip, so no residual whole-circle boundary is required.

### 1.1 Secant turn needs only local endpoint collars

For a simple parametrized arc gamma with straight initial and final collars, use R1's continuous lift of

    (u,v) -> (gamma(v)-gamma(u))/|gamma(v)-gamma(u)|,  u<v.

The parameter triangle is convex. The difference of lifted angles at pairs in the two straight collars defines a real turn T(gamma); it is independent of the lift and the pairs. Reversal negates it; an isometry multiplies it by its determinant.

Two useful elementary facts:

- Stability: fix one compact path in the parameter triangle between the two collar pairs. Chord lengths on this path have a positive minimum. A sufficiently uniformly close parametrized simple arc, with the same collars, gives a chord-direction homotopy on the path with fixed endpoint directions. Thus the real turn is unchanged.
- Additivity with a corner: if two simple arcs concatenate simply, each straight near their common endpoint, the turn of their concatenation is the sum of their turns plus the principal angle from the incoming to the outgoing directed collar. To prove this, join the two parameter-triangle paths by a short path of pairs straddling the join. The chord there is a nonnegative linear combination of the incoming and outgoing forward vectors, not both coefficients zero. The two directions cannot be antipodal because the initial/final straight germs would overlap, contradicting simplicity. The directions therefore stay in the sector of angle less than pi between the two vectors, giving exactly the principal angle. Iteration proves the same formula for finitely many concatenated arcs.

No derivative, arc length, total variation, or limit of tangent direction is involved.

### 1.2 Local radial replacement at physical vertices

At one physical level independently, keep the straight collars at all strip-cut endpoints. Subdivide a loop edge if necessary so that every graph edge is a simple arc with distinct endpoints. At every other vertex choose a sufficiently small round disk, disjoint from the other vertex disks, avoiding nonincident edges and the compact middle portions of the incident edges. At an exterior vertex use its polygon wedge inside that disk. This is possible by compactness of finitely many arcs. In addition, choose small initial parameter neighborhoods so that the original portions to be modified lie in any prescribed small neighborhood of the vertex.

For each incident edge, replace the initial portion through its **last exit** from the disk (before the chosen middle portion) by the radius to that exit point. The remaining middle lies outside the open disk. Distinct exit points give disjoint radial germs. At a polygon side the radius is already the original side germ; at a fixed straight collar nothing is changed. Perform this at both ends of each edge, using disjoint disks and disjoint parameter neighborhoods. The retained middle portions are the actual original curves, not polygonal approximations.

This gives an embedded graph with the same incidence, arbitrarily uniformly close in the edge parameters. Every owner boundary remains a simple circle. Its positive orientation is retained, by winding about a fixed interior point at positive distance from the original boundary. More explicitly the sum of the oriented new owner boundary chains is the unchanged outer polygon chain: shared seams cancel with opposite traversal. At every point off the new graph their winding numbers therefore sum to the outer winding number. Each positive simple circle contributes 0 or 1. Consequently the new Jordan interiors form the same type of partition, with actual local owner sectors summing to the full interior angle or the polygon wedge. Radial germs are straight, so these sectors are ordinary angles.

Choose the disks small enough for the finitely many residual owner arcs' turns to be unchanged by the stability lemma (their strip-cut collars are untouched). This is the only approximation step. It changes only vertex neighborhoods; it never polygonalizes an entire edge or synchronizes two placements.

### 1.3 A common local ledger

Fix P and one level X0 (T or S). Write:
- r = number of residual owner rectangles in P (the same at both levels);
- G = remaining physical level graph in P;
- i,e = number of degree-one strip endpoints on internal seams and exterior sides;
- V = number of refined physical exterior vertices in P;
- J = sum of degree excess d(v)-2 at all vertices other than strip endpoints;
- kappa = sum over exterior vertices of 1-theta(v)/pi, where theta is the polygon wedge (zero contribution at a flat);
- tau = sum of secant turns of the residual owner arcs at this level, traversed in their positive owner orders, divided by pi.

The endpoint counts are 2r=2i+e and e=2V. The first counts the two ends of each horizontal rectangle arc, with internal endpoints counted twice and exterior endpoints once. The second counts the gaps between consecutive exterior return middles, exactly one physical exterior vertex per gap. Graph Euler counting gives 2 chi(G)=i+e-J.

After the local radial replacement, the turn of each residual owner arc is the sum of its edge turns and principal corner turns, by §1.1. Shared internal edge turns cancel in opposite owner orders; outer polygon edges are straight after subdivision at polygon vertices. At an internal degree d site the owner sectors sum to 2pi, hence the corner sum is (d-2)pi. At an exterior degree d site there are d-1 owner sectors, summing to theta; the corner sum is (d-2)pi+(pi-theta). At a strip-cut endpoint there is no corner contribution. Thus tau=J+kappa.

These are the two coordinates of one local conservation ledger:

    ( 2 chi(G)-r, tau ) = ( V, kappa ) + J (-1,1).        (L)

In the three-piece geometry J=j+b, where j counts true exterior junctions and b counts the internal triples and double exterior junctions. This formula is also valid with higher vertex degrees by using the degree excess definition.

The two horizontal arcs of each residual rectangle are the same intrinsic interval in the two placements. Their positive owner turns agree: a reflection reverses both the direction of traversal and the signed turn. Hence tau_T=tau_S. Cap gaps attach along one arc (Euler contribution zero) and rectangles along two arcs (contribution -1), so chi(P)=chi(G_T)+chi(G_S)-r. Summing/subtracting the coordinates of (L) gives the two R1 identities immediately:

    2 chi(P) = l-b,                                      (E)
    2t/3+F_T-K_T+b_T = s/2+F_S-K_S+sigma+b_S.             (Q)

Here t,s are tip counts in P; F_X flat counts; K_X added cuts; b_X branches; sigma split S tips; l=t+s-sigma+K_T+K_S; b=b_T+b_S. No split T tip. In particular, with z=b_T-K_T,

    F_T-F_S+2z = t/3+3s/2-2 chi(P),  z<=1.                (C*)

The ledger also gives 2 tau=V_T+V_S+kappa_T+kappa_S-2 chi(P). It is not necessary to prove E and Q by independent global constructions. Reduction of Q modulo integers gives 4t-3s=0 mod6: all T tips in one P=Y, even S-tip counts in every P.

### 1.4 How much topology remains

The finite residual rectangle description itself gives a graph spine at the homotopy level: collapse cap gap disks onto their attaching arcs; collapse each rectangle onto its two horizontal edges joined by a single vertical segment (fixing both horizontal edges). These collapses descend through the level identifications. The resulting finite graph has rank 1-chi(P). This makes the Euler and free-rank assertions entirely finite.

Retain R1 §5's short two-normal crossing argument to prove chi(Y)=1 and chi(P)>=0. One still needs the elementary rank-zero/rank-one **surface-with-boundary** fact: a connected compact surface with boundary and graph spine of rank 0 or 1 is a disk, or a disk with one untwisted/twisted band, respectively. For example use a triangulated interior spine and contract a spanning tree in its regular neighborhood. This is only the disk/annulus/Mobius classification, not classification of general closed surfaces. We have not proved the needed boundary-word relations from an arbitrary graph without its surface link/thickening information.

The same proof then gives

    #disks=m-4,   c=m-4+2A+B,                            (R)

where A,B count annular and Mobius complements. A disk boundary word is trivial in the owner graph; an annulus has its two oriented boundaries inverse-conjugate via a bridge; a Mobius boundary is the square of its reversing core, up to inversion/conjugation. A nonidentity linear endpoint holonomy occurs only at the two boundaries of an annulus, both of equal order. The relative orientation character is still the determinant character, from the actual owner-cylinder collars. These are the only complementary-surface properties used below.

## 2. Affine height-defect identity: a finite replacement for (A)

This is an independent finite algebraic theorem. It removes R1 §6.1's triangulated affine bundle and all complementary section extensions.

### 2.1 Height extension of unimodular affine maps

Write [x,y]=det(x,y). For an affine plane map g(x)=A x+t with det A=delta in {+1,-1}, choose a lift acting on (x,z) in R^2 x R by

    ghat(x,z) = (g(x), delta z + f_g(x)),
    f_g(x) = [t,A x]+c_g,

where c_g is an arbitrary real constant. Such maps form a group: composition has the same form, since the cross term from the two translations is a constant. Equivalently, for g then h the new height increment is delta_h f_g(x)+f_h(gx). The inverse has the same form. Assign any lifts to the directed generator edges of the owner graph and inverse lifts to their inverses. Every path word then has a canonical lift by composition; free cancellation and conjugacy of words hold exactly for the lifts. This needs a free graph/groupoid, not a representation of a surface group with additional relations.

The elementary determinant identity is

    [g(p),g(q)] = delta [p,q] + f_g(q)-f_g(p).            (1)

For a determinant-one word w fixing p, let D_w(p)=f_w(p), its vertical displacement on the fiber at p. This is independent of the fixed point: if q=p+v is another fixed point, A v=v and t=p-Ap, so

    f_w(q)-f_w(p)=[p-Ap,v]=[p,v]-[Ap,Av]=0.

Write this value D_w. For any conjugating word b with determinant delta_b, D_(b w b^-1)=delta_b D_w, and D_(w^-1)=-D_w. These follow by evaluating the height lifts on the fixed fiber. If a reversing word g has g^2 fixing a point, then D_(g^2)=0: g^2 commutes with g, conjugation changes the sign of the displacement, and fixed-point independence applies. This includes affine reversing maps not necessarily Euclidean reflections. The only required affine assumption is determinant +/-1.

### 2.2 Exact exterior identity

Consider finitely many directed cap cycles with formal vertex coordinates in plane charts. Their intervals are freely paired, each pair carrying a graph word g taking the two endpoints to the partner endpoints. Let delta=det g. Suppose the endpoint order of the partner is reversed if delta=+1 and the same if delta=-1 (the actual cap convention of R1: T positive and S negative). Give a start flag sign +1 and an end flag sign -1.

For a pair of directed intervals i,j with i from p to q, write d_i=[p,q]. By (1),

    d_i+d_j = delta (f_g(p)-f_g(q)).                     (2)

Interpret the two terms as weights delta s f_g(x) on the two endpoint links, with s the source flag sign. Reversing a link changes g to g^-1 and s to -delta s; since f_(g^-1)(gx)=-delta f_g(x), its weight is unchanged.

Traverse an endpoint class circuit, alternating a paired link and the switch to the other flag at its physical vertex. The next outgoing sign is s_(j+1)=delta_j s_j. Thus the circuit word w has determinant +1, and the formal endpoint equations imply that it fixes the starting coordinate. The lift composition formula gives the sum of link weights on this circuit as s_0 D_w: the suffix product of the determinants equals the prefix product through that link, i.e. s_(j+1)/s_0. Consequently,

    sum of directed cap double areas
        = sum over endpoint circuits C of s_C D_(w_C).   (HD)

The right side is independent of the arbitrary circuit directions, starting flags and generator height constants as a total. Reversing traversal changes both s_C and D_w by a sign. Changing start frame transports them by the same determinant. Formula (HD) is valid without any surface, metric positivity, or collinearity assumption on the formal vertex data. It is an explicit affine-area defect formula in finite words and determinants.

### 2.3 Cancellation from boundary-word relations

Apply (HD) to R1's N. Disk boundaries have freely trivial words, hence zero displacement. Mobius boundaries are reversing squares (up to inversion/conjugation), hence zero by §2.1. For an annulus choose the two boundary directions induced by one orientation of the annulus. If b is a bridge from the first base gap to the second, its words satisfy w_2=b w_1^-1 b^-1. The base flag signs obey s_2=delta_b s_1: at a cap gap s=+ means traversal in the cap's reference order; the oriented complement boundary traverses opposite to the cap-neighborhood boundary with the same local surface orientation. The relative signs at the two gaps are transported by the determinant along the bridge. Therefore

    s_2 D_(w_2) = -s_1 D_(w_1).

The two contributions cancel even if N is nonorientable. This sign argument uses only the actual orientation character and the annulus relation, not an extension of any coordinates into P.

Thus the cap area sum is zero. In the Dudeney model this is exactly A(T)-A(S)=0 for all formal data satisfying the finite exterior endpoint equations. More generally this proves the same result for any finite family of polygon cycles and free graph words with such endpoint bits and a partition of circuits into trivial words, reversing squares, and inverse-conjugate pairs with the indicated sign transport. It gives a genuinely standalone finite invariant.

The algebraic field separation of R1 §6.2 is now unchanged except that this identity replaces its surface-area proof. Keep actual linear matrices in a finite totally real field K, prescribe T tips and a-scaled S tips, impose only exterior endpoint and side equations, split 1,a by left-nullspace over K, and use (HD) with S collapsed. The T double area 2h cannot equal zero. No internal endpoint variables are needed.

## 3. Exterior area modulo endpoint potentials

This is the second new area mechanism. It does not require a representation on the whole owner graph, just the linear exterior transports.

### 3.1 General quadratic quotient

For each matched interval pair choose one independent vector x_e in R^2. If its linear transport is A_e with delta_e=det A_e, the directed vector of the partner in the cap orders is -delta_e A_e x_e. Let d1 sum directed vectors in the two cap orders. Its kernel Z consists of compatible closed vector assignments. For x in Z follow the vectors to get formal vertex positions in each cap; the origin in each is arbitrary. Their directed determinant sum, denoted mathcal A(x), is a homogeneous quadratic form on Z, independent of the origins.

In an identity-linear-holonomy endpoint class choose a reference vector frame and transport it to the physical vertices v by B_v. A potential w_C defines u_v=B_v w_C there. Put u_v=0 in every nonidentity class. Then paired endpoints satisfy u_v'=A_e u_v. Let d0(w) be the directed differences of these potentials, one per pair. They are compatible and close, so im d0 is contained in Z.

The crucial strengthening of CP §7.4 is that the **whole quadratic form**, not just its value on im d0, descends to Z/im d0. For a paired potential, its own determinant sum cancels pairwise. Its cross term with an arbitrary closed assignment x is

    mathcal A(x+d0 w)-mathcal A(x)-mathcal A(d0 w)
          = sum_i [u_(start i)+u_(end i), x_i].

Indeed expanding the determinant sums gives this equality after telescoping the terms [u_v,p_v] on each cap. For a partner interval the first argument transforms by A_e, and the second by -delta_e A_e; the determinant changes by -delta_e det A_e=-1. The pair contributions cancel. Thus

    mathcal A(x+d0 w)=mathcal A(x).                        (AQ)

This lemma is valid for preserving or reversing pairs, and over any real subfield containing the matrices. In particular it is a finite determinant identity with no affine bundle or cohomology premise.

### 3.2 Mixed signs and infinite rotation order: a new short contradiction

Work in the aligned frame of R1. In the mixed infinite regime Hlin is infinite dihedral, generated by one infinite-order rotation lambda and a reflection. Every exterior transport has a rational-angle linear part because it sends exterior side directions to one another with the actual endpoint bit. Its preserving linear part is therefore I: a nonzero power of lambda cannot be a root of unity. Any two rational-angle reversing parts must be the same reflection R, since their quotient would be a rational-angle rotation. There exists a T-T pair because 6>4a; its preserving transport cannot be I (positive triangle tangents are not antipodal). Thus a reversing T-T pair exists. All exterior matrices are I or R. Every endpoint circuit has determinant +, hence identity linear holonomy.

The following short count is retained from CP §6.1. All T tips are together in Y; every class has even S-tip count; singleton classes are impossible by Hangle. For the identity classes the flat parity is s/2-t/3 mod2. If Y has 0,2,4 S tips, its contribution to sum(|C|-2) is at least 2,3,6 respectively, and the remaining S tips contribute at least 2,1,0 respectively. Thus 2m-2c>=4, so c<=m-2. By (R), c>=m-4. The character on Hlin to Z/2 taking lambda to 1 and R to 0 vanishes on L0, the image of N loops in F. If c=m-4 all complements are disks, so L0 generates F, contradiction. If c=m-3 there is one Mobius complement. In the torsion-free abelianization F^ab, the sum of arbitrarily directed N boundary words is an even integral combination of L0 images (each band has two sides); the disk words vanish and the remaining boundary contributes +/-2t for the added core. Cancel 2: t lies in the abelianized subgroup generated by L0. The character must vanish on t as well, contradicting generation. Hence c=m-2.

Now choose axes parallel and perpendicular to R's fixed line. Exterior directions in these axes belong to a finite totally real field K (the axis of a rational-angle reflection is a rational angle). Thus a notin K. Decompose the independent vectors into their two scalar coordinates.

For the parallel coordinate, an R pair has equal directed scalars and an I pair has opposite scalars. The T-T R pair contributes a nonzero T closure coordinate, and a cross pair adds an independent S contribution. Hence rank d1_parallel=2. The parallel d0 uses the same scalar frame at every vertex; its kernel consists exactly of one common constant, using the cross pair. Thus

    dim Z_parallel = m-2,
    dim im d0_parallel = c-1=m-3.

For the perpendicular coordinate both kinds of pair have opposite directed scalars. Same-face pairs cancel and a cross pair gives rank d1_perp=1. The perpendicular d0 is injective: if all differences vanish the values are constant on each cap; the T-T R pair forces the T constant to equal its negative, hence zero, and a cross pair forces the S constant zero. Therefore

    dim Z_perp = m-1,
    dim im d0_perp = c=m-2.

Each quotient is one-dimensional over K. By (AQ), mathcal A descends to their two-dimensional direct sum. It vanishes identically on either coordinate axis, because the corresponding cap vector assignments are collinear. Choose K-linear quotient coordinates U,V. Necessarily

    mathcal A = kappa U V                                (F)

for a scalar kappa in K (including the possibility zero).

The actual exterior assignment is obtained by multiplying each fixed exterior unit direction by its positive pair length; its mathcal A is zero by the original area equality. If kappa is nonzero, either U or V vanishes on this actual assignment. Append that homogeneous linear equation, over K, to the ordinary integer side-length equations M l=(2,2,2,a,a,a,a). The functions are initially defined on closed assignments; extend a K-linear functional from that subspace to the ambient finite space, or include the closure equations. On every side-length solution closure follows by the side directions. The actual solution satisfies the appended system. By independence of 1,a over K, the separated system with S side sums zero and T side sums 2 has a solution over K. It still satisfies the appended equation. If kappa=0, simply separate without an appended equation.

The separated signed steps close, are collinear along each full side, and have directed double area 2h on T and zero on S. But (F) forces mathcal A=0. Contradiction.

This replaces **all of the final three-inventory/fixed-side chain argument of CP §6.1**. In particular we do not need to identify the R-fixed triangle side, localize its partners, or analyze jumps among parallel square sides. Only the short c count/character argument and the common quadratic quotient remain.

### 3.3 All preserving pairs: simultaneous holonomy count

Now suppose all exterior transports preserve. Keep the cross pair and a T-T pair with nonidentity rotation (T positive tangents cannot be antipodal). Let r be the number of endpoint classes with nonidentity linear holonomy.

The same argument gives rank d1=4: the T-T contribution (I-A)x spans the T plane, and a cross pair spans the S plane modulo it. The map d0 on identity classes is injective: if differences vanish, the constant in the T cap is fixed by a nonidentity rotation, hence zero, and the cross pair makes the S constant zero. Therefore

    dim(Z/im d0)=2(m-2-c+r).

This dimension must be positive. Otherwise (AQ) would make every compatible closed assignment have zero area; separate the rational side-length equations into T-only and S-only using a irrational, and the T-only signed assignment gives 2h, contradiction. No field of direction entries is needed for this dimension-zero argument.

By the annular boundary rule r is even and r<=2A. The transposition count (CP §7.1) gives c congruent m mod2, and (R) gives c=m-4+2A+B. Positivity of the dimension says

    r>c-m+2=2A+B-2.

As B is even, this forces

    B=0,  r=2A=c-m+4.                                    (HC)

In particular every available complementary annulus is active (both endpoint classes have nonidentity holonomy), and there is no Mobius complement. This applies simultaneously to c=m-4,m-2,m. In the first case N generates F and the relative rotation group is finite preserving, excluded in the remaining regimes. In the c=m case it already supplies exactly four nontrivial endpoint classes, so the retained planar-localization contradiction of CP §7.3 may use that fact directly. In the c=m-2 case it supplies one annulus and exactly two nonidentity classes; CP §7.5's short word/Heisenberg argument then excludes uniform infinite signs and forces the mixed finite half-turn situation. Thus CP §7.4 is subsumed by (AQ),(HC); the orientation-preserving count need not be proved separately for c=m-2.

## 4. New terminal proof: organize by the T-tip class Y

This section is a self-contained replacement of CP §§8–9 under the preceding terminal interface. It retains some small structural cases but removes the old independent six-pair and seven-pair pipelines. The common one-flat lemma is used for both. No finite enumeration or computation is a proof premise.

We have c=m-2, two exceptional half-turn endpoint classes H1,H2 in the annular complement H, all other classes in distinct disk complements. Y is the disk class of the three T tips. All pairs reverse the global directed endpoint order. Every endpoint class has even S-tip count. For an ordinary class the flat parity is s/2-t/3 mod2; for H1,H2 it is the opposite (Hangle). The total flat count is 2m-7. Set p=L_T-3, the number of T flats. Thus 3<=p<=5, p<=4 if m=6. Each T side has at least two intervals; there are p-3 inner intervals (touching no T tip). There is at most one T branch, b_T<=1. All middle flats of a two-interval T side are original.

Use the following elementary rules throughout:

- A singleton flat pairs its two adjacent intervals in reverse order; their other endpoints are in the same class. Adjacent singleton flats cannot share an interval. A singleton tip is forbidden (its angle holonomy is neither identity nor a half-turn).
- A pair has the same unordered endpoint-class pair on both intervals. After removing whole pairs, each such type must occur an even number of times in the remaining inventory if those intervals all pair internally.
- A full S side has length a and cannot pair to a proper S interval; paired adjacent full S sides would make their common tip singleton, so full S sides paired together are opposite. Such an opposite pair identifies the two tips of each remaining S side separately. Two length-a crosses cannot lie on one T side, because 2a>2.
- An ordinary disk class with two S tips and exactly one flat on T ("single-T") has a three-vertex endpoint cycle. Both T flags pair to distinct S tips, so both incident T intervals cross. If its flat is on S ("single-S"), (C*) gives z=1 and (E) requires an added S cut there: b_T=1,K_T=0 and b=K_total, since both S tips are unsplit in the seven-pair use. In particular at most one such single-S class exists. A single-T flat on a two-interval T side cannot have its two partners in intervals of a single S side (sum<=a<2).
- Two singleton H classes on original T flats are impossible: H has no S tips in that situation, and (C*) with chi=0 gives z=-1, requiring an added T cut. The analogous same-polygon original-S statement follows from (E),(Q). We only need the original-T version below.
- Cross pair count has parity L_T, since all other T intervals occur in pairs.

### 4.1 Tip inventories and a common Y lemma

Y union H cannot contain all four S tips. Indeed (E) would require at least 3+4-s-2=5-s branches in these components (s here the number of split S tips, at most 2). Since D<=3 this forces D=3 and s=2, whereas D=3 forces j_T=3,j_S=2 and no split S tips. Consequently some other disk contains S tips.

For m=6 there are just two disks Y,U. U has either four S tips (Y,H none), or two S tips and the remaining two in Y or H. If the remaining two are in H they lie in one exceptional class, by endpoint parity. For m=7, 14=15-D-s+k gives k=D+s-1. Since k<=D and k=2 implies the tight f=2 profile s=0, s=1 would force D=k=1. The sole branch is in Y and the added cut must be there, violating (E). Thus s=0,k=D-1. Y cannot have two S tips: its required three branches would exhaust D=3 and both added cuts would also have to be there. H cannot have two S tips either: its two branches plus Y's one would similarly exhaust the budget before the cuts. The other two disks U,V therefore have two S tips each (putting all four in one exhausts the branches in it and Y, while the third tip-free disk needs two added cuts, which must lie in branch components). Thus in m=7 all five endpoint classes Y,U,V,H1,H2 have odd positive flat counts, exactly one has three flats and the others one.

**Common Y lemma.** Suppose Y has no S tips and exactly one flat. This configuration is impossible for either m.

First that flat cannot lie on T: (C*) gives z=-1 in Y, so it is an added T cut. Its side has at least one original junction, hence it touches an inner T interval. Every interval touching Y has no S partner if Y has no S occurrence. All tip intervals and at least one of the p-3 inner intervals are then unavailable. For p=4 no possible cross remains; for p=5 at most one remains but the cross count is positive even; p=3 has no added T flat. Contradiction.

Thus the flat is on S. Both S intervals touching it must cross: the only possible S-S partner of either with a Y endpoint is the other, and that reversed pair would isolate this flat as a singleton rather than in Y. These are exactly the two tip-incident T crosses. Their total length is <=a because they lie on the same S side. Other crosses, if any, are inner T intervals.

**p=3, common start.** All T sides have two intervals. There are exactly two crosses, on distinct T sides (total<=a<2). Of the four remaining T intervals, either the unused intervals on those two sides pair to each other, or they pair to the two intervals on the third side. In the latter case their total is 2, forcing cross length 4-2=2, impossible. Thus the unused two pair, the third side self-pairs, and the two cross lengths are equal. The third middle is a singleton H_T. The two other T middles belong to the same class C; both neighbors of the S Y flat are in C.

Full S sides cannot cross here, so they pair oppositely if present. If m=6, S has two flats, hence exactly two full sides (three cannot pair). Its two remaining sides have degree two. The Y side entirely crosses, the other self-pairs. This makes its middle a singleton H_S and its two tips a tip-only class (their other flags were paired by the full-side pair). A tip-only two-S-tip class is a half-turn. This gives three exceptional classes H_T,H_S and the tip-only class, contradiction.

For m=7, C cannot be Y or H_T. If C is H2, it is the triple-flat class; U,V are then both single-S because no T flat is available for either, impossible. Thus C=U after relabeling, with two T flats and its third flat on S. V is single-S and H2 a singleton on S. The four S flats are precisely Y,U,V,H_S, one each. The Y flat has both neighbors U, and the H_S flat has two neighbors in one class.

If there are no full S sides, all four S sides have two intervals. The Y side has both tips U. The H_S side must be opposite it and have both tips V: adjacency would identify a third tip with U. The two remaining sides connect U to V, with middles U,V. Their four unpaired intervals have types UU once, VV once, UV twice, impossible.

If there are full sides they are exactly two opposite paired full sides. The remaining sides have tip pairs U,U and V,V. The Y flat is on the U side (it has two U neighbors and only one other U flat exists). Delete the two Y cross intervals and the two H_S intervals paired to each other; also delete the full pair. Two S intervals remain. If Y,H_S are on the same side, they cannot be adjacent, so that U side has all three of its flats Y,U,H_S and the other side just V. The two remaining intervals then self-pair at V, making V singleton. If Y,H_S are on different sides and both remaining intervals are on one side, it has three flats; the removed adjacent pair there cannot be centered between the two other flats (those have distinct classes), so the remaining two intervals are adjacent and their pairing isolates another non-singleton flat. If one interval remains on each side, the two sides have degree three; their types are UU and VV respectively (the other flat neighboring Y must be U, and the other flat neighboring H_S on the V side must be V). They cannot pair. This finishes p=3 for both m.

**p=4.** There is one three-interval T side A and two two-interval sides B,C. In addition to the two tip crosses, the unique inner T interval crosses, by odd cross parity. Thus there are exactly three crosses.

For m=6, S has one flat, Y, and three full sides. At most one full side crosses (the inner T interval); exactly one F must do so, and the other full sides pair oppositely. The two-interval remaining side Q has the Y flat and crosses entirely. The tips of F are in a class C, those of Q in a class D. If C=D then U contains all four S tips; the two A flats are U, leaving the H singletons on B,C, both original T, impossible. If C!=D, one is U and the other the exceptional two-tip class. If C=U, its two A flats force at least three flats by odd parity; together with the tip-free exceptional class's one flat this leaves no flat in D, so the Q crosses have no D endpoint in T. If C is the exceptional two-tip class, its two A flats, one flat of U and one flat of the other exceptional exhaust the four T flats. D=U is single-T on B or C, and crosses entirely to Q of length a<2. Contradiction.

For m=7, S has three flats and at most two full sides (two adjacent full sides with unsplit common tip would belong to one owner containing opposite tips, forbidden). If exactly two full sides, they must pair oppositely because just one inner T cross exists. The remaining sides have tip pairs U,U and V,V and degrees two and three. Let E contain Y, whose two incident intervals cross. If E has degree two, label its tips U. The other side Q has three intervals with tips V. One crosses and two pair. Pairing its two nonadjacent outer intervals would close the two V tips into a tip-only class (their other flags already paired). Therefore the pair is adjacent, isolating a singleton flat H and identifying the other flat W of Q with V. The remaining cross has type VV. Both A flats are V, so V is triple-flat (including W), and U is single-T on B or C because the three S flats are Y,W,H. Its two partners at Y have total a<2. If E has degree three, label its tips U and its other flat W; Q degree two has tips V and middle Z. After the two Y crosses one E interval of type WU remains. If it crosses, Q self-pairs, giving the forbidden tip-only V class. Otherwise one Q interval crosses and the other pairs to WU, forcing W=V,Z=U. The inner T cross then has type UV; both U,V have at least two flats (one T and one S), contrary to the unique triple-flat class.

If exactly one full S side F, it crosses to A's inner interval. All other S sides have degree two; E centered at Y supplies the other two crosses, of total a. If F's two tips are in V, both A flats V, so V is triple-flat and U single-flat. U cannot be single-T on B or C (both partners at Y of length a<2), so it is single-S. No cross can touch its tips (no T occurrence of U), hence E would have the same two V tips as F, impossible for distinct sides. Otherwise F has one U and one V tip, A one U and one V flat. If both U,V are single-T, both outer A intervals cross, length 2a>2. Hence one, say U, is single-T and V triple-flat. U's outer A interval crosses to E. Both outer A intervals cannot cross (2a>2). The other cross is on B, after relabeling. Its middle is V: E has one U tip, distinct from F's U tip because the U three-cycle links the two T flags to distinct tips; the other E tip cannot be U as there is no further T U flag. The C middle is either V or a singleton H. If C is singleton, its intervals pair, and the remaining noncross A and B intervals pair with length t. Let x>0 be A's outer cross and y>0 B's cross. The side rows give a+x+t=2=y+t, so y=a+x>a, impossible. If C is V, all V flats are T; the S flats are Y,H1,H2. Both H sides self-pair. In H the charge -2+2z=0 forces b_T=1, and (E) forces at least one added S cut. Since p=4,j_T=3 there is also an added T cut; k<=2 and f=2 give j_S=2 and exactly one added S cut. One H flat is added and the other H flat and Y are the two original S junctions. If the H sides are adjacent they identify three tips in one class; if opposite, Y's side is adjacent to the original H side, contradicting opposite original S junctions. This completes p=4.

**p=5 (only m=7).** S has two flats and exactly two opposite full sides. If both full sides cross, they occupy the two inner T intervals on distinct T sides (2a>2), so four distinct T flats receive four S tips, giving both U,V at least two flats. Impossible. Thus the full sides pair. Both remaining S sides have degree two, one centered at Y, with tips U, the other centered at W, with tips V. The Y intervals cross; the W intervals cannot self-pair (tip-only V), so both cross to the two inner T intervals. If those inner intervals are on distinct sides, their four distinct flat endpoints, with types WV, give at least two T flats in each class if W!=V, and four if W=V; impossible. If they are on one four-interval T side, its three flats have order W,V,W or V,W,V (or all V if W=V). All V would give at least four V flats including W on S; V,W,V would make both classes triple-flat because W also has its S flat. Thus W,V,W, and W is triple-flat, V single-T. If W=U, the two outer intervals of this T side are the only possible partners of the Y-side intervals of type YU, so all four intervals of the T side cross, length 2a>2. If W is exceptional, U is single-T outside this four-interval side, on a two-interval side whose partners at Y total a<2. These are the only remaining classes for W. Contradiction. The common Y lemma is proved.

### 4.2 The remaining seven-pair inventory: Y is triple-flat

Now m=7 and the common lemma leaves Y with three flats, U,V and H1,H2 single-flat. Since Y has t=3,s=0, (C*) gives F_T(Y)+z(Y)=1. At most one single-S tip class exists.

If two full S sides both cross, the two inner T intervals would be on distinct T sides, giving four distinct T flats at S tips, impossible for U,V single-flat. If two full S sides pair oppositely, a single-T tip class must lie on a branching T side: its partners are the two outer intervals of the remaining S side between its two tips (the other flags of those tips are already linked by the full pair). Their total<=a. Two such T flats of distinct tip classes cannot be adjacent, as the common interval cannot be partnered to both distinct S sides.

- p=3: there cannot be a full pair, since at least one single-T class would be on a two-interval T side. Hence all S sides have degree two. Since K_T=0, F_T(Y)<=1. If one Y flat is on T, the two YY intervals on its side cannot pair to S (each S interval touches an S tip) or to any other T interval (no other Y flat); self-pair would isolate it. Thus all three Y flats are S and z(Y)=1 uses the T branch. Both U,V are single-T; their two T sides fully cross, length 4. H has one T and one S singleton, the latter's side self-pairs, leaving cross length<=3a<4.
- p=4, two full S sides paired: both U,V single-T is impossible since the only branching side has two adjacent flats. If one is single-S, its two incident intervals must pair to the two outer intervals of the nonfull side S_U between its own tips. It cannot touch its own tip: that interval would have to pair to an interval joining the single-S flat to the other tip (the two remaining flag links), which either does not exist or is the adjacent reversed pair fixing the flat as singleton. With nonfull side degrees two and three, it must therefore lie on the other nonfull side S_V. But the outer-interval sum on S_U is a for degree two and <a for degree three; the two adjacent intervals on S_V have the opposite strict/equal relation. They cannot match.
- p=4, one full side: it crosses to the unique inner T interval of A. Its two tips must be one of each U,V (single-flat), so both A flats single-T and both outer A intervals cross. If Y has fewer than two S flats, these partners either do not exist or fill one degree-two S side, giving length 2a>2 on A. Hence Y has at least two S flats. H cannot have both singletons on T (the B,C middles would both be original). Of the three S flats exactly two are Y and one H. B,C middles are Y and H_T; the latter self-pairs. The YY side cannot cross (all S intervals touch tips) or pair to A already crossed; self-pair would isolate Y's T flat.
- p=5: no added S flat, since there are two S flats and at least two original S junctions. Thus both U,V are single-T. Two full sides paired is the only remaining situation. For T degrees (4,2,2), the single-T flats must be the two nonadjacent flats on the four-interval side, whose four intervals cross to the two remaining S sides of combined length 2a>2. For degrees (3,3,2), they are on the two branching sides. Each touches a T tip in Y, and its two S partners meet the middle of a degree-two S side. Thus both that S middle and the other T flat on its branching side are Y. This requires four Y flats, impossible.

All seven-pair cases are now closed, using the common lemma and this short inventory.

### 4.3 Six pairs, Y has no S tips but more than one flat

If U has four S tips, its charge requires at least two flats (F_T-F_S+2z=4); together with the two exceptional odd flat minima this forces Y single-flat, already excluded.

Otherwise U has two S tips and one H class has the other two. Y odd and not single-flat forces exactly the inventory Y three flats, U one flat, the exceptional two-tip class no flat, the other exceptional class one flat. In H the charge is F_T-F_S+2z=3. Its one flat must be T, z=1, consuming the T branch. U's sole flat must then be T (a single-S would also require z=1). The exceptional tip-only class has no T occurrence. All S flats are Y.

If p=3, the T middles are H_T,U_T,Y_T. The two YY intervals on the Y side cannot pair to one another (singleton) or to another T interval, while S has at most one YY interval (only two S flats, both Y). Impossible.

If p=4, S has one flat and three full sides. With Y no S tips, only the inner T interval can receive a full S side. Thus exactly one full side crosses, the others pair oppositely, identifying both tips of the crossing full side in one class. That class cannot be the tip-only exceptional (no T occurrence), so it is U. But both A flats would then be U, which has only one flat. Impossible.

### 4.4 Six pairs, Y contains two S tips

This is the only six-pair inventory not shared with the common Y lemma. U has the other two S tips and H is tip-free. Thus both H classes need odd flats; at least one singleton exists (two triples would exceed the five flats). Y has zero or two flats. If it has two, U and both H classes have one flat each, and (C*) gives F_T(Y)+z(Y)=2. In particular Y must have a T flat. The following analysis uses the full-side rule, not the old branching-side enumeration.

**A full S pair is present.** It is opposite; the tips of the remaining two S sides are separately identified, one pair Y and the other U. A remaining degree-two S side cannot self-pair: its two tips would form a tip-only class through the full pair and its self-pair, contrary to either Y (also T tips) or U (identity two-S-tip class needs an odd flat).

If p=3 and exactly two full sides, both remaining sides have degree two. Denote their middles W_Y,W_U. Either all four intervals cross, or exactly two cross (positive even count). In the latter case the remaining S pair must connect the two sides (no self-pair), forcing W_Y=U,W_U=Y. In the former case W_U=Y is needed since every T interval touches Y. In either case Y has an S flat, hence two flats total; U,H1,H2 are single-flat. If all four cross, W_Y cannot be a singleton H, nor Y (both Y flats on S would give z=2). Thus also W_Y=U. So U is single-S, has no T occurrence, and the proposed crosses of type YU are impossible.

If p=3 and three full sides, the unpaired full side F must cross and have tips Y (no inner T interval). The remaining degree-three side Q has tips U. A YY T interval requires a Y flat on T, hence Y has two flats. If both are T and U also T, the two H singletons would be adjacent on Q. If both Y flats are T and U is S, Q's flats are U and H; the H self-pair leaves a UU interval with no possible partner (no T U and all other S pairs used). If Y has one T and one S flat, its z=1 consumes the T branch so U is single-T; Q's flats are Y and H, but the H singleton would have neighbors U and Y, impossible.

If p=4, S has three full sides and one degree-two side Q. Its two intervals cross (no self-pair and the other full side F must cross). If F has tips U, it crosses the inner T interval, making both A flats U. Thus U triple-flat, Y has no flat, H1,H2 singleton. The Q middle (the only S flat) cannot be H singleton since it crosses, nor Y with no flat, so it is U. Both H singletons are then the original T middles of B,C, impossible. If F has tips Y, a YY T interval requires a T Y flat, so Y has two flats. The Q middle cannot be H singleton; if it is U then U single-S and the UU crosses have no T endpoints. Hence it is Y, with Y one T and one S flat, U single-T. U must lie on A (otherwise both its crosses to Q total a<2 on a degree-two T side). Its inner cross forces the other A flat to be Y. The F cross of type YY must use the other outer A interval (the only T Y flat is on A), so all of A crosses length 2a>2.

**No full S pair is present.** Every full S side crosses to T; distinct full sides cross to distinct T sides since 2a>2.

If p=3 and two full sides, all side degrees are <=2. Consider the side multigraph of matched intervals, with loops counted twice and row demands 2 and a. The path joining the two degree-one S vertices contains exactly two T vertices: bipartite row balance in any path requires equal T counts and equal S counts across its parts by irrationality of a. Its S count is two or four. There is a T loop. Indeed a singleton H gives a loop; if the path uses four S vertices only the last T vertex remains, and if it uses two S vertices a loop on one remaining S vertex leaves one T and one S cycle vertex, which cannot form a mixed double cycle (unequal row demands), forcing the T loop as well. The two T middles incident to the full crosses belong to tip classes, not H. The T loop is one exceptional singleton; the other H class must be odd and tip-free, using only the two S flats, so it too is singleton, on S. This is impossible: if the path uses all S vertices none can loop; otherwise the remaining two S vertices must form a double cycle or two loops (the latter would give three exceptional singletons).

If p=3 and three full sides, each T middle touches an S tip, so H can occupy only the two S flats, both singleton and adjacent on Q. Impossible.

If p=4 and three full sides, B,C middles touch S tips. If A's full cross is inner, both A flats also touch tips and only the one S flat remains for two tip-free H classes. If it is outer, the other A flat and the Q middle must be the two exceptional singletons. The A singleton's two unused intervals pair, making A's first flat Y. The remaining B,C intervals pair, identifying their middles in one class W. If W=Y, all three full S crosses have endpoints in Y, which would contain all four S tips; hence W=U. Now Y has two S tips and exactly one flat (A first flat), contradicting its required even flat parity.

This finishes every six-pair inventory. The common lemma plus §§4.2–4.4 replace CP §§8–9. The proof is organized around Y and shared endpoint/length rules; it still uses a small number of side-degree and full-side alternatives, rather than a single case-free inequality.

## 5. Independent further obstruction: orientation cover and a norm condition

This section is not used in §§1–4. It is a concrete new lead for removing even the remaining terminal cases by arithmetic. The theorem below is proved, but its full-rank hypothesis and resulting numerical condition do not cover every possible side graph.

### 5.1 Setup and precise conditional theorem

In the mixed finite half-turn regime, CP §7.5 gives relative rotations in U12 (the image generated by N rotations and the one reversing bridge). Exterior transports all preserve. Work in the aligned complex plane with directions in L=Q(i,h), h=sqrt(3); K=Q(h) is its real subfield. Choose one actual reversing linear map R(z)=eta conjugate(z), |eta|=1. Every original aligned owner linear map is either a U12 rotation or such a rotation times R: after alignment compare it with the chosen cross return to get a relative loop.

Take the orientation double cover of X, equivalently pull back the double cover of the owner graph defined by the determinant character. Gauge its plus-level charts by identity and its minus-level charts by R. All lifted owner linear maps are now U12 rotations (R conjugates rotations to their inverses, and R^2=I). The two copies of N have separately preserving band words. The complementary pieces lift to disks or annuli, so the finite height-defect area theorem applies on the cover, for arbitrary formal affine translations of the lifted graph edges with these fixed matrices.

Let M be the ordinary unsigned side incidence matrix (7 rows, m pair columns, loops count twice). Assume M has full column rank. Since actual side demands are 2 on T and a on S, independence of 1,a gives unique rational vectors u,v with

    M u=(2,2,2,0,0,0,0),    M v=(0,0,0,1,1,1,1).

Define a rational number D from the **actual order of intervals along each full side**, in the directed cap orders T positive, S negative:

    D = sum over sides, sum over i<j on that side
                    (u_(pair i) v_(pair j)-v_(pair i) u_(pair j)).   (D)

Repeated interval occurrences count separately, including loop pairs.

Conditional theorem: a dissection in this regime with full column rank necessarily satisfies

    |D| > 4 a,
    (D/4)^2+h is a norm from L to K,
    (D/4)^4-3 is a sum of two rational squares.             (NORM)

No enumeration is involved in this statement. It is a stronger obstruction than merely requiring a nonzero half-turn holonomy.

### 5.2 Proof by a four-variable Hermitian form

In the cover allow each pair to carry an arbitrary **complex scalar** z_e^+ on the plus N copy, z_e^- on the minus copy (not assumed a real length). For the plus copy multiply the actual aligned directed unit tangent d_i in L by z_e^+. In the minus gauge the corresponding interval is traversed in the reversed cap order, with reference direction -conjugate(d_i) in L, multiplied by z_e^-. The actual scalars are l_e and eta l_e. Impose side equations

    M z^+ = x_+ M u+y_+ M v,
    M z^- = x_- M u+y_- M v.

Also impose vertex differences along these directions and both endpoint equations for each lifted return word, with arbitrary complex translation variables on lifted owner edges. These are homogeneous complex-linear equations over L: all lifted linear maps are rotations in L, so no conjugate of an unknown coordinate occurs. Actual data solve them with (x_+,y_+,x_-,y_-)=(1,a,eta,a eta).

For every formal solution, interpret complex coordinates as real plane vectors. The paired endpoint equations and the cover boundary words permit the general height-defect lemma of §2, so the sum of directed cap double areas is zero. No collinearity of the complex steps is assumed. Because M is injective, z^+=x_+ u+y_+ v and z^-=x_- u+y_- v. A sequence of steps along one reference unit direction d with complex coefficients z_i has determinant sum equal to that of its total chord plus sum_(i<j) Im(conjugate(z_i) z_j); this follows by expanding partial sums, since |d|=1. Thus the four-cap total area is exactly

    Q = 2h(|x_+|^2+|x_-|^2)-2(|y_+|^2+|y_-|^2)
          +D Im(conjugate(x_+) y_+ - conjugate(x_-) y_-).   (HQ)

The minus copy has the opposite order within every side, hence the negative sign on its D term; its reference polygons still have T positive and S negative (reflection and order reversal cancel). The side-chord areas are therefore the same signs for both copies.

The attainable four scale coordinates form a complex linear subspace W defined over L. The form (HQ) vanishes identically on W; by polarization its Hermitian pairing vanishes on W x W. Each of its two 2x2 blocks has determinant -4h-D^2/4<0, so the whole Hermitian signature is (2,2) and dim_C W<=2. The projection onto the first two coordinates has rank two over L, since the actual pair (1,a) has a notin L. Consequently dim W=2 and W is the graph of an L-linear map from the first two coordinates to the last two.

Write eta=alpha+beta a, alpha,beta in L. Since a^2=h, the graph contains (1,0,alpha,h beta) and (0,1,beta,alpha). The actual |eta|=1 and independence of 1,a over K imply

    |alpha|^2+h |beta|^2=1,    Re(conjugate(alpha) beta)=0.

If alpha=0, h|beta|^2=1 contradicts the real embedding h->-h of K extended to L by fixing i (it commutes with conjugation). Hence alpha!=0. Evaluate (HQ) on (1,0,alpha,h beta); after the norm relation it gives

    4h |alpha|^2 - D h Im(conjugate(alpha) beta)=0.

In particular D!=0. The zero real part now implies beta/alpha=4i/D. Put d=D/4. The norm relation becomes

    |d/alpha|^2=d^2+h.

This is the asserted relative norm. Its conjugate real embedding gives d^2-h>0 (a nonzero complex squared norm), or |D|>4a. Finally take the norm from K to Q: if z=d/alpha in L and sigma is h->-h fixing i, then z sigma(z) is in Q(i) and its complex norm is (d^2+h)(d^2-h)=d^4-3. Hence the last expression is a sum of two rational squares. QED.

### 5.3 Limitation and concrete negative control

The small-|D| condition is not automatic from side degree and positive length alone. For example let T side names A,B,C and S side names Q1,Q2,Q3,Q4. Take pairs A-Q3 of length a, A-Q4 of length 2-a, B-C of length 4-2a, B-Q4 of length 2a-2, a loop on C of length a-1, and Q1-Q2 of length a. All lengths are positive, side demands are satisfied, m=6, and the matrix has full column rank (one isolated edge component, the other a tree attached to a loop). The rational (u,v) coefficients in this order are (0,1),(2,-1),(4,-2),(-2,2),(-1,1),(0,1). Choose the local order on A as its second edge then first, on B as B-C then B-Q4, on C as B-C followed by its two loop occurrences, and on Q4 as A-Q4 then B-Q4. The four side determinants in (D) are 2,4,4,2, hence D=12. This is a side-matrix negative control, **not** an admissible full endpoint diagram. It violates the naive |D|<=4a bound; the stronger norm condition rejects D=12 because d^4-3=78 has prime 3 to odd exponent, impossible for a rational sum of two squares.

Exploratory small side-multigraph calculations were used to test the idea (not a premise of any proof). They also show the need to account for rank-deficient side matrices. We have not proved that the norm condition rejects every full-rank diagram under all endpoint constraints, or an analogue sufficient in the rank-deficient case. In particular a direct universal small-D estimate would be unjustified. These are specific open tasks, not assumed lemmas in the lower-bound route.

## 6. Revised proof chain and dependency boundary

Use the following assembled route:
1. R1 §§1–3: original two-cut geometry, weighted area (including positive-area boundaries), diameter/tips, selected straight skeleton, exterior returns, direct annulus surface. No curve residual finite or complete synchronization theorem.
2. This round §1: ledger and local turning. R1 §5's branch budget and two-normal contradiction; only rank-zero/one complementary surfaces and their boundary words.
3. This round §2 and R1 §6.2's finite field separation exclude rational-angle full motion regimes. This round §3.2 excludes mixed infinite rotation order. In the remaining regime all returns preserve, as in CP §6.2.
4. This round §3.3 supplies the holonomy count simultaneously. Use CP §§7.1–7.3 for c=m planar localization/exclusion (its small 6/7 alternatives are retained), and CP §7.5 for the remaining two half-turns in c=m-2.
5. This round §4 replaces CP §§8–9 by the common Y lemma and remaining inventories. This completes the paper lower-bound route with the stated inherited results. The explicit four-piece upper witness remains separate.

Removed this round:
- global polygonal approximation of the entire level graph to obtain Q;
- separate global derivations of Euler and turning charge (one local ledger);
- the flat affine bundle, triangle-area assignment/extension proof, and section extension over disk/annulus/Mobius in R1 (A);
- CP §6.1's mixed-infinite fixed-side interval localization/chain argument;
- CP §7.4 as a separate trivial-holonomy proof;
- the independent general singleton-existence proof and old separate terminal pipelines of CP §§8–9 (replaced by §4, still using small structural alternatives).

Retained: finite physical graphs and selected straight carriers, exterior-return path proof, local surface orientation/links and the elementary rank-zero/one surface fact, normal crossing, rational-field separation for fully rational-angle motions, the short free-word generation/Heisenberg steps, c=m planar exclusion, and the upper witness. None of CP §§2.1–2.2's residual closure/gap/periodicity/BadTriple or the complete internal synchronization proof is reinstated.

For Lean, §2 is particularly attractive: it is a small algebraic extension group, telescoping identity and fixed-point lemma, with no triangulated-bundle formalization. §3 is finite-dimensional linear algebra and determinant cancellation. §1 still needs arbitrary Jordan local straightening/winding and orientation; the complementary surface boundary-word supply remains genuine topology. The §4 proof uses finite flags and exact positive lengths, not a checker over a bulk model enumeration. §5 is an optional arithmetic research theorem only; do not substitute it for the remaining proved terminal route without closing its scope.

Verification status: proofs are supplied above at paper level, with actual calculations and a negative control for the conditional arithmetic direction. No Lean source modified, no kernel build, no independent replay of all R1/CP inherited geometry and c=m lemmas, no external referee claim. Only ROUND-02.md is added on the existing direct-shortening branch; Round 01 and all other research/formalization branches are to remain unchanged.
