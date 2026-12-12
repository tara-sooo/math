# Curved versus polygonal dissections — independent research, Round 07

2026-12-12 JST. Least counterexample count, rotational motion forcing, and the limits of marker amplification.

## 0. Main results

**THREE-GAP.** There exist two equal-area simple polygons P,Q such that

    d_J(P,Q)=3,   d_poly(P,Q)=4.

These are the UNRESTRICTED minima in the original model: arbitrary individual plane isometries including reflections, arbitrary closed Jordan-disk pieces for d_J, exact closed covers and pairwise disjoint ambient interiors at both levels. The lower bound excludes ALL polygonal three-piece witnesses, not only witnesses with the original motions, contact graph, or piece areas. There is no boundary regularity or null-boundary-area hypothesis on competing Jordan witnesses.

Together with the pinned R1 two-piece theorem, this determines the least possible Jordan minimum of any strict counterexample:

    k_* = min {d_J(P,Q): d_J(P,Q)<d_poly(P,Q)} = 3.

The new construction does not need the IET existence, nonunique ergodicity, LINE-SIMPLE, or tensor area of R5–R6. It uses the elementary R4 sector exchange with two rotations, eight square markers with thin positive-width polygonal stems, a finite angular folding, and connectedness of a polygonal piece. The exact four-piece upper bound is explicit. The parents are nonconvex simple polygons (not claimed orthogonal).

**ROTATIONAL TAG-FORCE.** We extend R6's forcing method to the three prescribed rotations of R4, despite the fact that anisotropic compression would not preserve these motions. We instead take marker centers very far from a bounded base, and keep stem areas small. Two unequal squares suffice for the stationary owner, and three equal squares for each moving owner. The two-square argument excludes the reflection and transposition alternatives exactly. This proves a useful motion-forcing construction beyond translations.

**POLY-FOLD.** For finite angular folding, a compactly supported polygonal step function invariant under an infinite-order rotation is identically zero almost everywhere. In the sector-exchange parents with corresponding attachments, this forces the folded support of all stationary polygonal pieces to equal precisely that of the stationary attachments. Since these attachments have mutually separated folded copies, each stationary polygonal piece can cover at most one of them. The proof survives arbitrary changes of the internal polygonal contacts and does not require the angular support of the decorated parents to stay in the original wedge.

**MARKER-FAMILY.** The construction extends to M>=2 stationary markers, with three markers for each of the other two owners. For every such M the unrestricted minima are still exactly 3 and 4. In contrast, if the admissible motions are restricted to the ORIGINAL three rotations (repetitions allowed), the polygonal minimum is exactly M+2 and the Jordan minimum is three. Thus both difference and ratio are unbounded in this prescribed-motion model, but NOT in the unrestricted minima of this family. A direct four-piece repair uses a fourth rotation and retains all M stationary attachments in one connected polygonal piece.

We do not prove that unrestricted d_poly-d_J or d_poly/d_J is unbounded, or that d_poly can be arbitrarily large with fixed d_J. The uniform four-piece repair explains why simply adding more markers to this example cannot prove such statements. Convex-parent and regular-polygon-parent equivalence remain separate open questions in this research. The parents constructed here have thin stems and reentrant corners. We do not assert that such nonconvexity is necessary for a gap.

The new proofs are elementary paper mathematics; no Lean formalization, independent refereeing, or new literature-priority claim. The value k_*=3 uses the pinned R1 lower bound, not a fresh audit of its entire proof.

## 1. Fixed inputs and notation

- [Equivalence R6](https://github.com/tara-sooo/math/blob/38f93b2540ac334384f882e7e9c942b98c1ce25c/research/curved-polygonal-dissection-equivalence/ROUND-06.md), §§3–4: TAG-FORCE and the five-piece unrestricted gap using the IET group obstruction. We use its finite match-count and two-way full-square containment ideas, not the earlier IET arithmetic.
- [Equivalence R5](https://github.com/tara-sooo/math/blob/bb0237cf90f0851e7f57819173e2981d4b353743/research/curved-polygonal-dissection-equivalence/ROUND-05.md), §§2,3,5–7: CONE-REMOVE, RADIUS-BUDGET, MATERIAL-IET, TENSOR-SYNC, LINE-SIMPLE, IET-GROUP-OBSTRUCTION. These give background on the previous unresolved three-rotation class. None of the dynamical or tensor results is a premise of THREE-GAP.
- [Equivalence R4](https://github.com/tara-sooo/math/blob/9d270cfc3f8321799c6e8c54b9d2ae79b5a7d592/research/curved-polygonal-dissection-equivalence/ROUND-04.md), §3: SECTOR-EXCHANGE. We rederive its elementary geometry below, and replace the wedge-support obstruction by an angular folding that works after decoration. THREE-REFLECT and THREE-TRANSLATE are not contradicted by the three distinct direct rotations in our example.
- [Equivalence R1, Theorem A](https://github.com/tara-sooo/math/blob/ef369e075b06c29bd6dd6d85f8bf5deb18d1d974/research/curved-polygonal-dissection-equivalence/FINITE-SYNCHRONIZATION-AND-TWO-PIECES.md): for arbitrary simple polygon parents, any two-piece Jordan witness has a two-piece polygonal replacement, even preserving its original motions. This is the only prior theorem needed to turn the explicit gap into the universal least count k_*=3.

Branch head at start: 38f93b2540ac334384f882e7e9c942b98c1ce25c. The user requested no comprehensive R6 re-audit; we checked the relevant hypotheses and conclusions at the fixed inputs. In fact the proof below is independent of the R6 IET-based gap.

Write R_theta for rotation about O=(0,0) by theta, e(theta)=(cos theta,sin theta), and |X| for ordinary planar Lebesgue area of a measurable set X. A Jordan disk is regular closed: it equals the closure of its nonempty bounded open interior. We use only this elementary property and connectedness for arbitrary competitors, together with finite subadditivity of area.

## 2. The sector-exchange base and the new folding invariant

### 2.1 Exact base geometry

Set

    L=pi/2,   a=(sqrt(2)-1)L,   b=L-a,
    p=1,      q=11/10,          rho=1/2.

Thus a,b are in (pi/6,pi/3), and b/pi is irrational. Define

    B0 = conv{O, p e(0), q e(a)},
    C0 = conv{O, q e(a), p e(L)},
    S  = B0 union C0,
    T  = R_b B0 union R_(-a) C0.

B0 and C0 are nondegenerate triangles meeting exactly along the radial segment [O,q e(a)]. Their images meet along [O,p e(b)] and have disjoint interiors. Hence S,T are simple quadrilaterals, contained in the first closed quadrant. They are even strictly convex: the middle outer vertex lies outside the chord between the axis vertices (in S the chord is x+y=p, in T it is x+y=q); q(cos a+sin a)>p and p(cos b+sin b)>q since a,b are in (pi/6,pi/3). The other three turns are strictly convex by the positive middle coordinates and positive axis lengths. For our proof only simplicity and the stated triangle geometry are needed. Their equal area is

    |S|=|T|=(p q/2)(sin a+sin b) <= 11/10.

The nonradial edge of either source triangle lies at distance greater than rho from O: project its points onto the unit bisector of its angular interval, obtaining a projection at least p cos(max(a,b)/2)>rho. This also holds for each rotated triangle. The entire radius-rho sector in the quadrant is therefore present in both parents.

Let A0 be that closed sector, and let B1=B0 intersect {|x|>=rho}, C1=C0 intersect {|x|>=rho}. Each is a closed Jordan disk: B1 and C1 have a circular inner edge, two radial sides and an outer straight edge, and A0 has two radial sides and a circular edge. The exact three-piece witness is

    A0, B1, C1;
    g_A^0=id, g_B^0=R_b, g_C^0=R_(-a).

The angular intervals [0,a],[a,L] exchange to [b,L],[0,b]; the sector A0 is fixed and the outer caps move as prescribed. This verifies both covers and pairwise disjoint interiors. The baseline two-piece polygonal witness B0,C0 will also be used.

### 2.2 Folded polygonal functions

Let H={R_(jL): j=0,1,2,3}, the order-four rotation group. For a bounded measurable set X write

    F(X)(x) = sum_(h in H) 1_(hX)(x).

We regard indicators as functions modulo equality almost everywhere with respect to planar area in this section. For a finite family of polygons with disjoint interiors covering a polygon, the F values add, since all polygon boundaries have zero area. No such area-additivity assumption is made on arbitrary Jordan witnesses elsewhere.

Let U act on functions by U f(x)=f(R_(-b)x). Since -a=b-L, both nonstationary prescribed rotations induce exactly U on folded functions:

    F(R_b X) = U F(X) = F(R_(-a) X).

Consequently the baseline two triangles give

    F(T)=U F(S).                                      (BASE)

This identity is global in the plane. It does not require additional parts of a later decorated parent to lie in the first quadrant. The folding is crucial: the ordinary unfurled indicator equation of R4 §3.3 could fail after adding protrusions that cross its wedge.

**Lemma 2.1 (POLY-FOLD vanishing).** Let f be a finite real linear combination of indicators of bounded polygonal regions. Suppose f=U f almost everywhere, with b/pi irrational. Then f=0 almost everywhere.

Proof. The essential discontinuity set Z of f consists of points at which no open neighborhood has f almost everywhere equal to one constant. This definition depends only on the almost-everywhere class and is preserved by isometries. Thus Z is invariant under R_b. Also Z is contained in the union of the finitely many boundary segments of the constituent polygons: off those segments every indicator is locally constant.

If f is nonzero on a set of positive area, the arrangement of the finitely many supporting lines has an open cell on which f is a nonzero constant. A sufficiently distant open cell has value zero, by bounded support. Join an interior point of the former to an interior point of the latter by a polygonal path crossing the arrangement lines transversely and avoiding all their intersections; such a path exists by a finite generic perturbation. At some line crossing the constants on the two adjacent open cells differ. A nondegenerate open line segment at that crossing lies in Z. Its images by powers of R_b also lie in Z. Their unoriented line directions are infinitely many because b/pi is irrational. A finite union of straight segments cannot contain a nondegenerate segment in each of infinitely many different directions (a line of a new direction meets each old segment in at most one point). Contradiction. QED.

This argument avoids invoking ergodic theory. It applies to signed differences of polygonal regions, not just a single Jordan disk, and is insensitive to arbitrary finite polygonal subdivisions.

### 2.3 Robust support theorem for decorated parents

Suppose finite polygonal attachments E_alpha are added to S along its boundary, and each is added to T as g_i^0 E_alpha, where group i=A,B,C specifies which of the three original owners carries it. Require that the attachments have disjoint interiors, meet the corresponding base parent only in its boundary, and produce simple polygon parents P,Q. We will give exact such attachments in §3.

Write E_A for the union of the stationary attachments. By (BASE) and folded additivity,

    F(Q)-U F(P) = (I-U) F(E_A).                         (DEC)

Consider ANY finite polygonal witness of P,Q using only the original list {id,R_b,R_(-a)}, with repetitions permitted. Let X_A be the union of all its stationary pieces; it need not be connected. The same cancellation for the actual witness yields

    F(Q)-U F(P) = (I-U) F(X_A).

Subtracting (DEC) and applying Lemma 2.1 to the signed polygonal function F(X_A)-F(E_A) gives

    F(X_A)=F(E_A) almost everywhere.                    (FOLD-SUPPORT)

In particular every stationary polygonal piece X is contained in

    K_A = union_(h in H) h E_A.                        (SUPPORT)

Indeed K_A is closed and F(E_A)=0 outside it. If any point of X lay outside K_A, regular closedness of X would give a nonempty open subset of X outside K_A. There F(X_A)>=1, contradicting the almost-everywhere equality. The conclusion includes boundary points. This last argument does not require a measure-zero boundary for E_A beyond polygonality already used in (DEC).

When all rotated copies of the separate stationary attachments are mutually disjoint compact sets, every connected stationary polygonal piece lies in just one of these copies. This supplies a connectedness obstruction, not a tensor obstruction. It still works if arbitrary angles outside the base wedge are occupied by the decorations. It does NOT say stationary Jordan pieces have the same support: Lemma 2.1 is specifically about finite polygonal functions. For example the folded sector A0 is a nonzero rotation-invariant function supported on a disk up to boundaries.

## 3. Constructing the eight forcing markers

We give an exact existence construction by finitely many strict inequalities, followed by explicit polygonal stems. All rotations are the actual rotations about O from §2.1. The radius parameters of the squares are half side lengths, not distances to O.

### 3.1 Directions, genericity, and distinct distance patterns

Use label sets

    A={A1,A2},   B={B1,B2,B3},   C={C1,C2,C3}.

Here marker labels B1,C1 are understood as labels, not the base cap sets of §2.1. Write i(alpha) for the group of a label and V_i for the matrix of g_i^0 (V_A=I). Let u_alpha be a nonzero center vector in the following open regions.

- For the two A labels take u_A1 near (1,-3) and u_A2 near (3,-2), in the open fourth quadrant. Choose the neighborhoods small enough that the ratios u_x/(-u_y) are strictly increasing in the label order. Also the angle between u_A2-u_A1 and u_A1 is NOT an integer multiple of pi/4. The latter holds at the displayed pair: their dot product is -1 and the absolute determinant is 7, so neither perpendicularity, parallelism, nor equality of the absolute dot and cross products occurs. It persists in a sufficiently small open product neighborhood.
- For B choose three vectors with angles strictly inside (0,a), and for C three with angles strictly inside (a,L). Their norms may, for example, range over (1,2). The regions are open and bounded.

Choose the vectors simultaneously to meet the following additional finite conditions.

(G1) The source rays through u_alpha have pairwise nonparallel directions, and so do the target rays through V_i(alpha) u_alpha. The three B centers are noncollinear; likewise the three C centers.

(G2) For distinct source labels alpha,beta and distinct target labels gamma,delta,

    |u_alpha-u_beta| = |V_i(gamma)u_gamma - V_i(delta)u_delta|

is allowed ONLY when the unordered pairs coincide and their two labels belong to the same group. These allowed equalities indeed hold.

(G3) For every label alpha in group i, wrong group j!=i, and every label beta in group l,

    det(V_j u_alpha, V_l u_beta) != 0,
    det(V_j^(-1) V_i u_alpha, u_beta) != 0.

The first condition keeps the image of the wrong marker center away from all target ray supports; the second does the analogous job for the inverse.

Existence: each forbidden equality is the zero set of a nonzero real polynomial in the independent two-dimensional center variables. Nonparallelism and noncollinearity are plainly nonzero polynomials on the full variable space. For squared distances with different unordered pairs, some label occurs on just one side and its squared norm has coefficient 1 or -1. For the same unordered pair in different groups the difference is a nonzero bilinear polynomial, since V_i^T V_l != I. For (G3), distinct labels give independent vector variables and a nonzero determinant polynomial; identical labels give a nonzero scalar times |u_alpha|^2, since all differences of the three actual rotation angles 0,b,-a are nonzero modulo pi. A nonzero polynomial cannot vanish on an open set (by induction on variables from the one-variable root property). A finite union of these closed zero sets has empty interior. Thus some tuple in the specified open product satisfies every strict condition. One may choose rational vector coordinates by density, since the simultaneous conditions define an open nonempty set. Fix such a tuple.

### 3.2 Scale and stems

Choose a positive scale R, to be made sufficiently large. Set the source and target marker centers

    p_alpha=R u_alpha,    q_alpha=V_i(alpha) p_alpha.

Use half side length r_A1=2, r_A2=3; use r_alpha=2 for the six other markers. The two unequal sizes will exclude the transposition of the stationary pair. Put r_max=3.

Each marker is an actual closed square K_alpha centered at p_alpha, to be oriented along its own stem. The target marker is K'_alpha=V_i(alpha) K_alpha, with its axes also rotated by the intended motion. Attach as follows.

For the A labels choose two distinct mouth centers m_A1=(1/6,0), m_A2=(1/3,0) on the bottom radial edge of A0. Join each to its center p_alpha by the straight segment directed outward into the fourth quadrant. For sufficiently large R these two center segments are disjoint: at a common value of -y>=0 their x-coordinates are x_m+(-y)(p_x-x_m)/(-p_y), in strictly increasing order by the chosen limiting slope ordering. Their mouths lie strictly between O and rho e(0), hence strictly in the corresponding original A exterior edge.

For each B or C label choose the mouth center m_alpha as the intersection of the ray through u_alpha with the corresponding nonradial exterior edge of B0 or C0. The angles are strictly inside the triangular sectors, so these intersections are strictly inside their exterior edges, and have radius >rho. The center segment extends outward along that ray. It lies strictly outside the parent except at the mouth. The same holds for the rotated target triangle and rotated mouth: the ray and its exterior edge are both carried by V_i. The center segments of B and C lie in distinct open angular rays, hence are disjoint. They are disjoint from the A segments, which are in the open fourth quadrant except at their mouths. In the target the B and C sectors are permuted, still strictly within the first quadrant, while A is unchanged. Thus the same disjointness holds in the target. There are positive distances between each pair of the finitely many compact center segments for any fixed sufficiently large R.

Let ell_alpha=(p_alpha-m_alpha)/|p_alpha-m_alpha| be the outward unit stem vector and n_alpha its perpendicular. Use square

    K_alpha = {p_alpha+s ell_alpha+t n_alpha:
                           |s|<=r_alpha, |t|<=r_alpha}.

For large R it is well outside the parent and within the same open quadrant/sector as its center. It misses every other center segment and marker: away from the corresponding ray, center-to-ray distances grow linearly with R, by (G1). More precisely every center segment lies within a bounded distance (at most the bounded mouth norm) of the corresponding ray segment from O to p_alpha. Similarly for its target image. The bounded square radii do not affect a linearly growing separation.

Let the outward halfplane H_alpha of the chosen base exterior edge be the closed halfplane on the side containing the outgoing stem segment. Choose a positive transverse half-width s_alpha<r_alpha. Use the stem quadrilateral

    W_alpha = H_alpha intersect
              {|(x-p_alpha) dot n_alpha|<=s_alpha} intersect
              {(x-p_alpha) dot ell_alpha<=-r_alpha}.

This is a bounded quadrilateral for sufficiently large R and sufficiently small s_alpha: the outward direction ell_alpha has strictly positive dot product with the outward normal of the base edge, so the base line gives a lower bound in the ell_alpha coordinate at every allowed transverse coordinate. Its lower edge is a nondegenerate segment on the chosen base edge centered at the mouth, and its upper edge is centered on the inward side of K_alpha, of length 2s_alpha. The two other edges are straight and parallel to ell_alpha. In particular it is a positive-area polygon, not a zero-width path.

Put E_alpha=K_alpha union W_alpha. It is a simple polygon obtained by gluing a square and a quadrilateral along one proper side segment. It has the support constraints

    |(x-p_alpha) dot n_alpha|<=r_alpha,
    (x-p_alpha) dot ell_alpha<=r_alpha  for all x in E_alpha.    (STRIP)

The square attains both transverse extremes and the forward axial extreme. Define E'_alpha=V_i(alpha) E_alpha.

After R is fixed sufficiently large we can choose every s_alpha sufficiently small so that all source and target attachments are disjoint, meet their base parent only at their respective mouth segments, and satisfy the following exact conditions. For A, each E_alpha lies in x>0,y<=0, and meets y=0 only in its mouth. It avoids the other bounding axis x=0. For B,C the entire E_alpha stays within the open angular sector of the original cap (apart from its own mouth, which is also strictly in that sector); the outward halfplane of its exterior edge ensures that it lies outside S except for its mouth. The same statements hold after its rotation in T. These follow from positive angular margins, compact center segments disjoint from the other pieces' boundary portions, and the strictly transverse outward intersection with the base edge. Near the mouth a sufficiently small width meets the edge in its strict interior; away from the mouth compact separation from the base and other attachments gives a positive allowable width. The squares, far from the mouths, already have positive separation as just proved. For each fixed R the stem areas tend to zero with s_alpha, so require their total area <1.

Define the two decorated parents

    P=S union all E_alpha,
    Q=T union all E'_alpha.

They are simple polygons. Indeed replace the disjoint mouth subsegments on the simple parent boundary by the other boundary arcs of the corresponding attached polygons. These arcs are simple, mutually disjoint and meet the retained boundary only at their endpoints. There is no hole, pinch, or point-only attachment. The same gluing argument for Jordan curves shows that adding the two A attachments to A0, the three B attachments to the B cap, and the three C attachments to the C cap gives three closed Jordan disks. The three original motions send them to the corresponding decorated target owners, so both covers are exact with pairwise disjoint interiors. In particular

    d_J(P,Q)<=3.

Area equality follows from the equal base areas and pairwise congruent attached polygons meeting only along boundary segments.

Write K=union of source squares and K'=union of target squares. Their interiors are pairwise disjoint in the respective parents. The area away from them is equal at both levels and satisfies

    E=|P minus K|=|Q minus K'|
      =|S|+sum_alpha |W_alpha| < 21/10,
    3E < 16 = min_alpha |K_alpha|.                     (SMALL)

All area estimates concern the fixed parent geometry, not the areas of unknown competing pieces.

### 3.3 Precise large-scale requirements and why they are compatible

For clarity about the order of choices, all needed large-R inequalities are stated here and in §4. Choose R after the generic u tuple and fixed square sizes, before the small positive stem widths.

By (G1),(G2), distinct center separations and forbidden differences of pair distances in the source/target configurations are fixed positive constants times R. Require them all to be strictly greater than 4 sqrt(2) r_max. This ensures the matching argument below.

By (G1),(G3), every wrong prescribed image p_alpha under V_j (j!=i(alpha)) has distance at least cR from all target supporting ray lines, for one c>0 depending on the finite tuple; likewise every wrong inverse center V_j^(-1)q_alpha from all source supporting ray lines. The same is true for the correctly transformed center relative to every OTHER target ray, and for its inverse relative to every OTHER source ray. These statements follow from the distance formula |det(u,v)|/|v| for a point u and the line spanned by v. All such centers have norm bounded below by a positive multiple of R, so their distance from the bounded base grows linearly too.

Every actual attachment lies within a fixed bounded distance of its own supporting ray line: its center segment has this property with the bound given by the fixed mouth norm, its width can be restricted to <=1, and its square has radius <=sqrt(2) r_max. This bound is independent of R. Thus for any FIXED constant C0, by increasing R all the wrong-center neighborhoods of radius C0 miss the entire opposite parent, and all correct-center neighborhoods of that radius miss the opposite base and every other attachment. The constants needed for the approximate motion estimates in §4 depend on the fixed u tuple and r_max but not on R or stem widths. Hence all these requirements can be imposed together before choosing positive widths. No circular dependency of smallness conditions occurs.

Finally, ell_A1 tends to u_A1/|u_A1| as R tends to infinity. The non-special angle condition of §3.1 permits the strict reflected-square width inequality used in §4.3 for all sufficiently large R. All conditions are finite strict inequalities or consequences of explicit asymptotic bounds; choosing one sufficiently large R and then sufficiently small positive widths realizes them simultaneously.

This specifies actual simple polygons by a finite exact construction. An entirely numeric tuple is not necessary for the existence theorem; the proof gives open nonempty choices and explicit formulas for every edge once chosen. The constants a,b,p,q,rho, mouths, and marker half-sides are fixed above. The remaining generic tuple, R and widths can also be found by enumerating rational choices satisfying the strict margins, with increasing precision for the computable rotation parameters. No limiting degenerate parent or limiting witness is used.

## 4. Forcing ALL motions with at most three pieces

### 4.1 Counting geometric matches (arbitrary Jordan competitors)

Let g be any plane isometry and say it matches source label alpha to target label beta if g(K_alpha) intersects K'_beta, whether or not that intersection is actually used by a piece of a dissection. A match implies

    |g(p_alpha)-q_beta| <= 2 sqrt(2) r_max.             (MATCH)

By the center separation >4 sqrt(2) r_max, one source square cannot match two target squares under g, and conversely by g^(-1). Thus the match relation for one motion is a partial injection. If two different source labels alpha,beta match gamma,delta, (MATCH) and isometry of g give a difference of their center distances at most 4 sqrt(2) r_max. The forbidden difference margin and (G2) imply that the unordered pairs coincide and are in one group. Therefore any motion matching at least two labels matches source labels in a SINGLE group. A motion matching only one label is associated to its one source group. A motion matching all three labels of B or C must match each to its identical target label: apply the unordered-pair identity to all three pairs, or intersect the two pairs containing a specified label.

**Lemma 4.1.** Every Jordan witness of P,Q with k<=3 pieces has exactly three motions, each associated with one of the three groups, and each matches all the markers of that group. The B and C matches are label-by-label. The A pair matches either in order or transposed.

Proof. If some source square K_alpha had no geometric match by any actual motion g_j, then every point in it is in some owner whose image lies in Q minus K'. Exact closed coverage gives

    K_alpha subset union_(j=1)^k g_j^(-1)(Q minus K').

By finite area subadditivity and (SMALL) this would imply |K_alpha|<=kE<=3E<|K_alpha|, impossible. Thus every source label is matched. No motion can match source labels of different groups. Each of the three groups needs at least one motion, so k=3 and there is exactly one for each; that motion must match all labels of its group. The previous pair argument gives the asserted label matching. QED.

This proof applies even to Jordan boundaries of positive planar area. It never sums the areas of competing pieces. In particular no two-piece (or one-piece) witness is possible for these parents.

### 4.2 Approximate control of the two moving motions

Write the actual motions given by Lemma 4.1 as g_A,g_B,g_C and their closed source owners as X_A,X_B,X_C. For i=B,C the three corresponding centers form a noncollinear frame. If g_i(x)=Q_i x+t_i with Q_i orthogonal, subtract (MATCH) at a fixed center from its estimates at the other two. This gives, for two independent fixed vectors v_1,v_2 of center differences in the u scale,

    |(Q_i-V_i)v_j| <= 4 sqrt(2) r_max/R,   j=1,2.

Inverting this fixed basis gives ||Q_i-V_i||<=C/R for a finite constant C. Then (MATCH) at the first center bounds |t_i| by another constant independent of R. On any disk of radius c_1 R with fixed c_1 containing all parents and their prescribed images/inverses, we obtain

    |g_i(x)-V_i x| <= C1,
    |g_i^(-1)(y)-V_i^(-1)y| <= C1.                    (NEAR)

The inverse estimate follows by applying the forward estimate at V_i^(-1)y and using isometry. The fixed C1 may be increased to cover both moving groups and their squares. It depends only on the chosen center vectors, sizes and the disk scale, and not on R or the stem widths. All neighborhood exclusions of §3.3 can therefore use C0=C1+sqrt(2)r_max (and the finite match bounds). At this point the stationary motion need not yet be controlled.

### 4.3 Two unequal markers force the stationary motion

For each A source square, (NEAR) for B and C and the wrong-center exclusions of §3.3 imply that its image under either wrong actual motion is disjoint from Q. Thus no point of either square can belong to the wrong owner. Similarly the inverses of the two A target squares under those motions miss P, so the target squares cannot belong to the wrong moved owners. Exact coverage forces

    K_A1 union K_A2 subset X_A,
    K'_A1 union K'_A2 subset g_A X_A.

Here K'_Aalpha=K_Aalpha because the prescribed A motion is identity. By (MATCH), the full image of either source A square is within a bounded distance (<=3 sqrt(2)r_max) of the center of its matched target square. Since it lies in Q, the correct-neighborhood isolation of §3.3, applied to that matched label, puts the full image in the corresponding attachment. The full inverse of either target square similarly lies in the attachment of its matched source label. This uses no closeness assumption on the stationary linear part beyond the center match.

The pair cannot be transposed. The larger square (half side 3) would have to fit in the strip of transverse width 4 of the smaller attachment. In ANY direction the width of a square of side 6 is at least 6. This contradicts (STRIP). Thus g_A matches both corresponding centers.

Let v=(u_A2-u_A1)/|u_A2-u_A1|. Writing the linear part as Q_A, subtraction of (MATCH) gives

    |Q_A v-v| <= 4 sqrt(2)r_max/(R |u_A2-u_A1|).

For orthogonal Q_A of determinant +1 this implies Q_A tends uniformly to I as R increases. For determinant -1 it implies Q_A tends uniformly to the reflection M_v in the line spanned by v: Q_A M_v has determinant +1 and sends v to Q_A v, so is a rotation tending to I. This is a direct estimate in the plane, not an appeal to actual convergence of a sequence of witnesses.

Suppose the determinant is -1. At the limiting stem direction ell=u_A1/|u_A1|, the angle between M_v ell and ell is twice the angle between v and ell modulo 2pi. By the non-special angle condition in §3.1 this is NOT a multiple of pi/2. The transverse width of the reflected square in direction perpendicular to ell is therefore strictly greater than its original side 2r_A1, by the square width formula

    width = 2r_A1 (|cos phi|+|sin phi|).

By continuity in the linear matrix and stem direction, the same strict inequality holds for all sufficiently large R for every determinant -1 candidate satisfying the preceding estimate. But g_A K_A1 must fit inside its own attachment, whose strip has width exactly 2r_A1. Contradiction.

The determinant is therefore +1, and Q_A is a rotation with angle near zero; take R large so its absolute angle is less than pi/2. If that angle is nonzero, the same width formula makes the width exceed the original side, impossible. Thus Q_A=I exactly.

Write g_A(x)=x+t_A. Since the full square and its image fit the same transverse strip of exactly their width, t_A dot n_A1=0. The forward containment g_A K_A1 subset E_A1, compared with the axial maximum of the square in (STRIP), gives t_A dot ell_A1<=0. The inverse containment g_A^(-1) K_A1 subset E_A1 gives the opposite inequality. Hence t_A=0. We have proved g_A=id.

This two-marker step is why the new construction can use eight rather than nine markers. Two unordered centers alone would not force a motion; the unequal sizes exclude swapping, the generic stem angle excludes reflection, and exact support constraints exclude even arbitrarily small nonzero perturbations.

### 4.4 Exactness of the two moving rotations

Now the stationary motion is precisely its prescribed one. For each B or C square, the wrong two actual motions (one stationary, one satisfying (NEAR)) miss the entire opposite parent in the forward and inverse directions, by (G3) and §3.3. Hence the full source and target squares belong to their intended owners. By (NEAR) their images/inverse images lie inside their corresponding isolated attachments.

For a fixed group i=B or C and any one of its labels alpha, let h=V_i^(-1) g_i. The two containments give

    h(K_alpha) subset E_alpha,
    h^(-1)(K_alpha) subset E_alpha.

The linear part of h is near I by §4.2. For large R it cannot be orientation reversing (an orthogonal reflection has a -1 eigenvalue and is at operator distance at least 2 from I); it is a rotation of absolute angle less than pi/2. The strip width (STRIP) forces the angle to be exactly zero. The transverse translation is zero by the two equal widths; the forward and inverse axial bounds force the axial translation to be zero. Thus h=id, and g_i=V_i exactly.

**Theorem 4.2 (ROTATIONAL TAG-FORCE).** Every Jordan witness of P,Q with at most three pieces has exactly three and, after relabeling, uses precisely id,R_b,R_(-a). Every full marker belongs to its intended owner in both placements.

The proof includes arbitrary individual isometries, even reflections and glides, in its initial matching and orthogonal-matrix estimates. The eventual rotations are a CONCLUSION of the parent construction and piece count, not a restriction imposed on competing witnesses.

### 4.5 General forcing principle and its scope

The counting and full-square proof have a form independent of these particular rotations. Suppose a witness with N intended isometries f_i is augmented by three markers per owner (noncollinear triples), each in an attachment with one strip and one forward extreme as in (STRIP), the target attachments being f_i images. If (i) the area away from all squares is less than the smallest marker area divided by N, (ii) distinct centers and all forbidden pair-distance comparisons have the match-separation margins of §4.1, with only corresponding within-group unordered pairs permitted, and (iii) the finite near-motion estimates from the triples isolate the intended forward/inverse marker attachments and exclude every wrong image/inverse from the opposite parent, then any witness with <=N arbitrary isometries uses exactly the N intended ones.

Indeed the same finite subadditivity proves coverage of every group, the triples give closeness after composing by f_i inverse, the exclusion condition gives full squares, and the local width and axial arguments force f_i^(-1) g_i=id. This works even when f_i reverses orientation: the composed map is near identity, and its determinant must be +1. The hypotheses are geometric isolation and access hypotheses, not automatic for arbitrary witnesses. R6 realized them for translations via anisotropic thinning; here we realize them for three direct rotations by remote centers and thin stems. We have not proved that they can be realized for every arbitrary mixture of motions and every base geometry. In particular an interior owner with no accessible boundary arc may not admit such attachments.

## 5. Exact unrestricted minimum separation

### 5.1 Folded connectedness excludes every three-piece polygonal witness

**Theorem 5.1 (THREE-GAP).** For the parents P,Q of §3,

    d_J(P,Q)=3,   d_poly(P,Q)=4.

Proof of lower bounds. The three decorated sector owners give d_J<=3, while Lemma 4.1 excludes k<=2, so d_J=3.

Suppose a polygonal witness of count <=3 existed. By Theorem 4.2 its three motions are exactly the original ones. Its single stationary polygonal Jordan piece X_A contains both full A squares. The global folded identity (FOLD-SUPPORT) in §2.3 now gives

    X_A subset union_(j=0)^3 (R_(jL) E_A1 union R_(jL) E_A2).

All eight compact sets on the right are pairwise disjoint. Within each quadrant the two attachments are disjoint by construction. Across quadrants their interiors cannot meet; even on the axes there is no intersection: each original stationary attachment is entirely in x>0,y<=0, meets the positive x axis only in its mouth, and never meets the negative y axis or O. Rotating by multiples of L preserves this one-sided axis property. At a shared quadrant axis only ONE adjacent rotated quadrant's attachments can meet that axis. Hence no two differently rotated copies touch.

A connected subset of a finite union of mutually disjoint compact sets is contained in one of them (each is separated from the others by a positive distance, hence relatively open and closed). But the two squares lie in two distinct original attachments, so X_A meets two such components. This contradicts connectedness. Therefore d_poly>=4.

Upper bound: keep the two baseline triangles B0 and C0, augment each with its own three attachments, and take the two stationary attachments as two separate polygonal pieces. The augmented triangles are simple polygons by the same boundary-gluing argument. These four polygonal pieces exactly cover P and, under the two original rotations and two identities, Q. Their interiors are disjoint because the attachments meet the base only at mouth boundaries and B0,C0 have disjoint interiors. Thus d_poly<=4, proving the result. QED.

The decisive obstruction is connectedness of the stationary polygon after folding, not a requirement that it retain its original circular boundary. The lower bound allows arbitrary changes in its area or contact structure and all arbitrary isometries until the forcing theorem rules out the alternatives. The construction is independent of the IET-related assumptions in R5–R6; it in particular supplies a strict gap with just one circular interface in each base placement.

### 5.2 Least possible counterexample

R1 Theorem A gives equality of the minima whenever d_J<=2. Theorem 5.1 supplies a counterexample with d_J=3. Consequently

    k_* = 3.

In particular an arbitrary three-piece equality theorem, one of the earlier project targets, is false. There is no need to resolve the general three-motion residual classification to determine the least gap count. The prior positive subclasses (two pieces, two motions, three translations, three-reflection-normalizable motions, round-disk cases and the stated cone-removal subclasses) are not contradicted. Here the three original motions are distinct direct rotations about a common center, the inner owner is a sector with appendages rather than a round disk, and the decorated parents no longer satisfy the hypotheses for removing that owner by the R5 conical cutoff.

## 6. More markers: unbounded restricted gaps and an explicit universal four-piece repair

### 6.1 Arbitrarily many stationary attachments

For every integer M>=3 replace the two stationary labels by M labels. Keep the three B and three C labels. Choose distinct mouth centers in increasing x order strictly inside the interval (0,rho). Choose the stationary center vectors in the open fourth quadrant with strictly increasing ratios u_x/(-u_y), and select them generically subject to (G1)–(G3), now for the larger finite tuple, and noncollinearity of at least three A centers. This is possible by the same nonzero-polynomial argument on a nonempty open product (one can choose initial ordered slopes in disjoint small angle intervals). Use square half side 2 for every marker, and choose R sufficiently large for all margins; choose the finitely many stem widths sufficiently small that their total area <1. The same disjointness proof works for M ordered straight stationary center segments at every common -y. Each stationary attachment is in x>0,y<=0 and meets only the positive x bounding axis.

Call the new parents P_M,Q_M; take P_2=P,Q of the earlier construction. They all have three Jordan pieces by the original augmented-sector construction. Lemma 4.1 is unchanged: every label must be matched, no motion matches source labels in different groups, so k<=3 forces one per group with all its labels. Now the A group has at least three centers; unordered pairs force individual matching, a noncollinear triple gives (NEAR), and the common width/exactness proof applies directly to all three groups. No unequal-size step is required for M>=3. Thus d_J=3 and the three motions are forced at count three for every M.

The folded support is the union of 4M mutually disjoint compact copies of the stationary attachments. A single stationary polygonal piece cannot contain two original stationary markers. Theorem 5.1's lower-bound argument therefore gives d_poly(P_M,Q_M)>=4 for every M>=2.

### 6.2 Restricted motion minima: exact growth

Let d_poly^old denote the minimum allowing arbitrary finite lists of motions chosen ONLY from {id,R_b,R_(-a)}, with repetitions. Similarly let d_J^old use Jordan disks and the same allowed list. These are not the unrestricted minima.

**Theorem 6.1.** For every M>=2,

    d_J^old(P_M,Q_M)=3,
    d_poly^old(P_M,Q_M)=M+2.

Proof. The upper bound for polygons is to take the two augmented baseline triangles and the M separate stationary attachments, exactly as in §5.1. The Jordan count is three by the original witness and the unrestricted lower bound.

For any competing polygonal witness using only the old motions, (FOLD-SUPPORT) applies to the union of ALL stationary pieces irrespective of their count. In addition each full original A marker is covered only by stationary pieces, because (G3) and the large-R exclusions show that its image under either of the other two exact motions misses Q. (There is no small-count assumption for this exact wrong-motion exclusion.) Every connected stationary polygonal piece lies in one of the 4M disjoint folded attachment components; to cover the M distinct original A markers requires at least M stationary pieces. The B and C markers similarly cannot be assigned to the wrong prescribed motion, so there must be at least one piece using each of R_b and R_(-a). Hence at least M+2 pieces in total. QED.

Thus the old-motion difference M-1 and ratio (M+2)/3 tend to infinity while the restricted Jordan count is fixed. This answers an explicitly restricted amplification question, not the requested unrestricted one. It is consistent with the R6 fixed-group obstruction (which is stronger in its translation setting, ruling out any finite polygonal count inside its specified group).

### 6.3 A fourth rotation reconnects ALL stationary attachments

The preceding growth cannot be used as an unrestricted lower bound. In fact an exact four-piece construction works uniformly for all M, not merely for M=2. This repair illustrates why motion changes matter beyond the count at which tags force motions.

Choose a short positive-height rectangle

    D=[s,t] x [0,h]

such that 0<s<t<rho, every stationary mouth lies strictly inside its bottom segment, sqrt(t^2+h^2)<rho, and arctan(h/s)<min(a,b). We can do this by choosing s,t strictly between 0 and rho enclosing the finitely many mouth intervals, and then choosing sufficiently small h>0. Widths in §3 and §6.1 can always be chosen with mouths strictly in (0,rho), so this choice is available for the constructed family.

Then D lies in B0, touching its bottom radial edge in a proper segment and otherwise strictly inside B0. Also D_a=R_a D lies in C0, touching its lower radial edge at angle a in one proper segment and otherwise strictly inside C0. Both lie at radii <rho. The angular bound ensures D_a stays below angle L, while D stays below angle a. In particular the rectangles (one rotated) have disjoint interiors.

Define four source pieces:

    X = D union all M stationary attachments;
    Y = closure(B0 minus D) union all B attachments;
    Z = closure(C0 minus D_a) union all C attachments;
    W = D_a.

X is a simple polygon: D is a rectangle and all stationary attachments are glued to distinct proper bottom subsegments, otherwise outside D. Y and Z are simple polygons: deleting a small rectangle attached along just one proper boundary segment of a triangle replaces that boundary segment by its other three sides, with no other boundary contacts. All B,C attachments are on the original outer edges at radii >rho, so this deletion does not affect them. W is a nondegenerate polygonal disk. These four pieces exactly cover P_M, with disjoint interiors.

Use the motions

    X : id,
    Y : R_b,
    Z : R_(-a),
    W : R_(b-a).

To verify the target, begin with the two baseline target triangles R_b B0 and R_(-a) C0 and their moving attachments. The first triangle is missing exactly the interior of R_b D after Y is placed; W is sent to R_(b-a) R_a D=R_b D, filling that missing rectangle. The second triangle is missing exactly the interior of R_(-a) D_a=D after Z is placed; stationary X supplies precisely D together with its stationary attachments. The rectangles fit by the same identities, the original triangles have disjoint interiors, and all attached decorations agree with Q_M. Closed boundaries are retained in the closure operations, so the covers are exact. This is a four-piece polygonal dissection with a new actual rotation R_(b-a), distinct from the original three.

Combining with the lower bound in §6.1 gives

    d_J(P_M,Q_M)=3,   d_poly(P_M,Q_M)=4  for every M>=2.

Consequently increasing M alone, even though it produces arbitrarily many separated folded components and arbitrarily high old-motion minima, leaves the unrestricted difference identically 1 and the ratio identically 4/3. The fourth motion is not compelled to match any marker: the additional small rectangle W lies wholly in the base. It repairs the cyclic transport of the stationary region. This gives a concrete limitation on trying to prove unbounded unrestricted gaps by the R6/R7 marker-count method alone. At count N+1 there can be an extra motion not constrained by the saturated match count.

## 7. What is settled and what remains

The least unrestricted counterexample count is now exactly three, with an explicit family having d_J=3 and d_poly=4. This is stronger than the R6 five-piece gap and does not depend on any nonunique-ergodic IET or tensor obstruction. In particular, a fixed stationary support plus a two-interval angular exchange already suffices; a four-interval exchange and five pieces are not intrinsically necessary for a strict unrestricted gap.

The new rotational forcing lemma uses accessible exterior arcs, exact full markers, distance/area margins, and a strip with a full square at its extremity. The abstract lemma in §4.5 applies to arbitrary intended isometries including reflections when those geometric hypotheses are realized. No theorem here asserts that arbitrary pieces can always be decorated in that way. A piece entirely hidden in the interior, or a shape with no suitable access in the two placements, is an important obstacle.

The amplification problem for unrestricted minima is open here. A proof of unbounded difference, ratio, or polygonal minimum at fixed Jordan minimum would need a lower bound that also controls the spare motions above the saturated marker count. One cannot assume independent copies of the counterexample have additive minimum counts: an unrestricted competing piece can interact with several copies and a new motion can alter their internal assignments. Our uniform four-piece repair is an explicit negative control against the simpler idea of increasing the number of stationary appendages. We do not assert boundedness in the general problem.

The constructed parents are nonconvex because of their narrow external stems and reentrant vertices. We have no convex or regular-polygon strict counterexample. This construction does not imply equality for convex parents either. In the undecorated R4 base, both minima equal two; the new folded obstruction only becomes an unrestricted lower bound when the decorations force the motion budget and stationary connectedness. Making the parents convex while preserving those two forcing effects is an unresolved geometric problem.

Proof status: the three-piece gap and the marker family are paper proofs based on explicit rotations, elementary linear algebra and distance bounds, exact Jordan gluing, finite polygonal indicator cancellation and connectedness. All arbitrary competing Jordan covers are handled without a boundary-area assumption in the motion-count step. The polygonal indicator step is used only for polygonal competitors. The R1 two-piece theorem is taken from the fixed earlier paper to obtain the universal lower bound on k_*; it is not independently re-audited in this round. No numerical search, Lean verification, external referee, or literature priority assertion is made. No existing files, other research branches, or Context are modified; only ROUND-07.md is added to the specified branch.
