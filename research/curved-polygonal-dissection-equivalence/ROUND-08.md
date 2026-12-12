# Curved versus polygonal dissection minima — Round 08

2026-12-12 JST. Quantitative separation, exact connected amplification, and a conditional repair theorem.

## 0. Results

All minima in this paper are UNRESTRICTED, unless explicitly noted. Parents are equal-area simple polygons. Jordan pieces are arbitrary closed Jordan disks, with exact closed covers and pairwise disjoint ambient interiors in both placements. Each piece may use any Euclidean isometry, including reflections. We do not assume that competing Jordan boundaries are rectifiable or have zero planar area.

**EXACT-AMPLIFICATION (main theorem).** For every pair of integers n>=1 and s>=0 there exist simple polygon parents P,Q with

    d_J(P,Q) = 3n+s,
    d_poly(P,Q) = 4n+s.

In particular, for every integer k>=3,

    G(k) >= k+floor(k/3) = floor(4k/3).

There are connected simple polygon pairs with d_J=3n and d_poly=4n for every n>=1. Thus the unrestricted difference d_poly-d_J is unbounded, even with only elementary circular-boundary Jordan witnesses. There is no universal additive-constant bound d_poly<=d_J+C. Any universal bound of the form d_poly<=c*d_J+C with finite constant C must have c>=4/3. The examples attain ratio 4/3 when s=0. They do not prove that the unrestricted ratio is unbounded.

The amplification is NOT based on assuming that disjoint examples or thinly connected examples have additive minima. We give a geometric separation lemma for every connected competing piece, including pieces using arbitrary new motions and crossing the common connector. Source and target module spacings are chosen so that no connected piece can meet two of the designated module disks in either placement. A global area-and-distance tag count then assigns at least three actual pieces to each gap module, and a new ONE-SIDED-FORCE lemma shows that if a gap module has exactly three source pieces, their local motions are forced even if there are additional pieces at its target. Equal local parent areas and a localized angular-folding invariant rule this out for polygonal pieces. The connector is absorbed by one existing piece without any increase of the Jordan or polygonal upper counts. These facts give exact lower and upper bounds.

**LOCAL-FOLD.** The R7 folding obstruction holds on an open disk, with no information about the witness beyond that disk. The invariant polygonal function is constant on the disk; one open angular gap near its boundary fixes the constant to zero. The stationary piece cannot connect its marked components even by excursions through the rest of the parent. This is the crucial local-to-global improvement.

**ONE-SIDED-FORCE.** A group of three noncollinear square tags with two nonparallel stem directions suffices for exact motion forcing from full source-square ownership and forward containment alone. There is no need for a saturated piece count or full square ownership at the target. This removes the spare-target-piece loophole in a naive amplification argument.

**SPLICE-4.** We state a more general four-piece polygonal repair for the two-moving-piece baseline plus stationary appendages construction. It uses one matched pair of boundary notches and applies to arbitrary intended Euclidean isometries. The R7 fourth rotation is a special case.

The main amplification theorem is independent of the R5 IET construction and tensor obstruction. It uses R7's elementary rotation/marker geometry, whose necessary statements are specified below. It does not determine G(3): we retain G(3)>=4 and no universal upper bound for it is proved here. Neither finiteness of all G(k) nor unboundedness of G(k) for a fixed k has been settled. The ratio problem is also unresolved. The new parents are nonconvex; no convex-parent or regular-polygon result is claimed.

## 1. Fixed inputs and conventions

- [R7, ROUND-07.md](https://github.com/tara-sooo/math/blob/32cf976a02aac9365e2e7fd4a04abc3ff759144e/research/curved-polygonal-dissection-equivalence/ROUND-07.md), blob 7cced75fa85213a91b4151459c096fc7ab10ce59, §§2–4,6: the sector exchange, angular folding, remote square-and-stem tags, and the explicit four-piece repair. We use the M=3 stationary marker version (three tags per group), not the two-unequal-marker variant.
- [R6, ROUND-06.md](https://github.com/tara-sooo/math/blob/38f93b2540ac334384f882e7e9c942b98c1ce25c/research/curved-polygonal-dissection-equivalence/ROUND-06.md), §§3–4: unrestricted orthogonal five-piece gap and general tag-forcing strategy. Its IET prerequisite is not used in the new proof.
- [Convex equivalence R1](https://github.com/tara-sooo/math/blob/eb2f0e213da71639371cd967a509946e061b3caf/research/convex-polygon-dissection-equivalence/ROUND-01.md), §§0–2: CENTER-FAN gives a finite parent-edge-dependent upper bound in the common-center convex class; it does not give an upper bound in terms of d_J alone. The convex hypotheses are not satisfied by our amplification.
- [R1 two-piece theorem](https://github.com/tara-sooo/math/blob/ef369e075b06c29bd6dd6d85f8bf5deb18d1d974/research/curved-polygonal-dissection-equivalence/FINITE-SYNCHRONIZATION-AND-TWO-PIECES.md): equality of minima when d_J<=2. Used only for the final G(1),G(2) statements.

The branch head before this round was exactly 32cf976a02aac9365e2e7fd4a04abc3ff759144e. We checked the relevant prior hypotheses and conclusions without undertaking an independent re-audit of those rounds. The proofs of the new quantitative statements below are paper proofs; no Lean, independent referee, or literature-priority claim.

Use |X| for planar area, ||x|| for Euclidean norm, and R_theta for the rotation through theta about zero. A simple polygon is the closed disk bounded by a simple polygonal Jordan curve. The union of two closed Jordan disks meeting exactly along a nondegenerate proper boundary subarc on each, with disjoint interiors, is again a closed Jordan disk: concatenate the two complementary boundary arcs, use their disjoint relative interiors, and apply the Jordan curve theorem. The same fact holds for polygons with straight attachment segments. We use it finitely many times. All actual pieces are nondegenerate.

## 2. A separation lemma for connected competitors

This lemma applies to any connected subset carried by an arbitrary isometry from one parent into the other. It does not use the marker positions, the original motion list, area additivity, or polygonality.

**Lemma 2.1 (COLUMN-EXCLUSION).** Fix an integer m>=1, a real r>0, H=4r and 0<delta<r/100. Let I=[A,B] be a closed horizontal interval. Let x_i and y_i, 0<=i<m, be two lists of real numbers, with their r-neighborhood intervals strictly inside I. Require:

    |x_i-x_j|, |y_i-y_j| > 2000 m r   (i!=j);
    ||x_i-x_j|-|y_u-y_v|| > 20r       (i!=j, u!=v).       (DIST)

Let P be contained in the union of the horizontal strip rectangle I x [0,delta] and the m vertical columns

    [x_i-r,x_i+r] x [delta,delta+H+r],

and Q be contained in the analogous union with centers y_i. Let the source core disks D_i be the closed radius-r disks centered at (x_i,delta+H), and target core disks D'_i the disks centered at (y_i,delta+H).

If X is connected, X subset P, and gX subset Q for a plane isometry g, then X meets at most one D_i, and gX meets at most one D'_i.

Proof. For m=1 the assertions are tautological. Otherwise suppose p,q in X belong to distinct D_i,D_j, with p_x<q_x. Write g(z)=M z+t, with matrix entries M=[[a,b],[c,d]]. Orthogonality gives |b|=|c| and |a|=|d|=sqrt(1-c^2). Put D=q_x-p_x>(2000m-2)r. Both image y coordinates are in [0,delta+5r] and the original y coordinates differ by at most 2r. Hence

    |c| D <= |(gq)_y-(gp)_y| + |d| |q_y-p_y| < 8r,
    |b|=|c| < 1/(200m),   |a|=|d|>0.99.              (ANGLE)

The horizontal projection of X is an interval by connectedness. For every u in [p_x+3r,p_x+20mr] it contains a point z with z_x=u. This interval is between p_x and q_x, and misses all source columns: its distance to the center of p's disk exceeds r, while all other centers are more than 2000mr from that center. Thus any such z in X has 0<=z_y<=delta.

The set of real u for which a u+t_x belongs to some [y_j-2r,y_j+2r] has total length at most 4mr/|a|<5mr. The candidate u interval has length (20m-3)r>5mr. Choose u outside the excluded set, and take its point z in X. Since |b z_y|<r, the horizontal coordinate of gz misses all target columns; gz in Q therefore implies 0<= (gz)_y<=delta. On the other hand,

    |(gp)_y-(gz)_y|
      = |c(p_x-z_x)+d(p_y-z_y)|
      >= |d|(H-r) - |c|20mr
      > 0.99*3r-r/10 > delta.

As both coordinates must be nonnegative and at most delta+5r, gp is outside the strip and in a target column. Apply exactly the same argument at q, now choosing u in [q_x-20mr,q_x-3r], to get that gq also lies above the strip in a target column.

Those two target columns are distinct, since a column has diameter less than 7r, whereas ||p-q||>=D>7r. Each point of a target column has distance at most sqrt(r^2+H^2)<5r from its target core center. Each of p,q has distance at most r from its source core center. The triangle inequality and preservation of ||p-q|| therefore give

    ||x_i-x_j|-|y_u-y_v|| < 2r+10r=12r,

contradicting (DIST). This proves the source assertion. Apply the same proof to the inverse isometry, interchanging the two parents and lists of centers, to prove the target assertion. QED.

The large spacing condition is compatible with one identical center in both lists. For example, take

    x_i=-L i,   y_i=L sqrt(2) i,    0<=i<m,             (SPACING)

where L is sufficiently large. The positive within-list distances are L times positive integers and L sqrt(2) times positive integers, respectively. The two finite sets of positive multiples (before scaling by L) are disjoint. Increase L until the within-list separations and all the cross-list distance differences satisfy (DIST). For m=1 no conditions are needed. The interval I can then be chosen with both endpoints beyond all columns.

Remark: a long connected piece may traverse the common strip, and may even enter another module's thin leg, without meeting its core disk. We do not prohibit these behaviors. The proof prohibits meeting two deep core disks, using the image of a point of the piece in a simultaneous source/target gap and the vertical excursion back to the core. Merely comparing distances between markers would not suffice for this assertion about an arbitrary spare piece.

## 3. One-sided square forcing and localized fold

### 3.1 Tag matching and one-sided exactness

We recall the geometric tag mechanism in a form that can be localized. A tag is a closed square K_alpha centered at p_alpha, with half side r_tag=1 in this paper. Its sides are parallel/perpendicular to its outward unit stem direction ell_alpha; n_alpha denotes the transverse unit vector. The whole attachment E_alpha consists of that square plus a thin polygonal stem and satisfies

    |(z-p_alpha) dot n_alpha| <= 1     for z in E_alpha.    (STRIP)

Its prescribed target square and attachment are f_i K_alpha and f_i E_alpha, with group i denoting an intended actual isometry. All squares in each parent are disjoint.

A geometric match under g is gK_alpha intersect K'_beta != empty. A used match in a competing partition means that some point of K_alpha belonging to the source piece of g is carried into K'_beta. Used matches are in particular geometric matches.

All center separations are chosen greater than 4 sqrt(2); all forbidden differences of source-pair and target-pair distances are strictly greater than 4 sqrt(2). The only permitted equalities are corresponding unordered label pairs within ONE intended group (we give the simultaneous realization in §4). A match implies ||g(p_alpha)-p'_beta||<=2 sqrt(2). Thus each isometry has a partial injection of geometric matches, and any two matched labels must be the same unordered pair at source and target and belong to one group. In particular an isometry can have matches from at most one group. If it matches all three labels of a three-tag group, it matches them individually to the corresponding labels, by applying the unordered-pair condition to all three pairs. This argument does not depend on the determinant of the competing isometry.

**Area count.** Suppose the total area E of each parent outside its squares is less than 4/K, where K is a positive integer. In any exact Jordan cover using at most K pieces, each source tag has at least one used match. Otherwise that full square would be contained in the union, over the actual motions, of inverse images of the target complement of its square union. Measure subadditivity would give 4<=K E<4. No area-additivity of the competing pieces is used. The same assertion for target tags follows by inversion. In this proof it is important to use USED matches, not just matches by a motion acting on an unrelated piece elsewhere in the parent.

Now consider a single module, with exactly N groups of three noncollinear tags each and a core disk containing all of them. Assume there are exactly N actual source pieces meeting this disk. Since each tag needs a used match, at least one of those pieces is associated to each group. The partial injection property forces exactly one such piece per group, matching all three of its tags individually. If source centers are p_alpha=R u_alpha in local coordinates, with a fixed noncollinear triple per group and large R, these three matches give a uniform estimate on the corresponding actual map g_i after comparison with f_i. Write h_i=f_i^{-1}g_i in the local source frame. Then

    ||linear(h_i)-I|| <= C/R,
    ||h_i(z)-z|| <= C'          for ||z||<=C'' R,       (NEAR)

with constants independent of R, provided C'' is fixed large enough for the finitely many center configurations and markers. Indeed subtract the two center-error estimates from the estimate at the first center; the two fixed difference vectors in u coordinates form a basis. Invert that basis and use the resulting linear estimate at the first center to bound the translation. The same estimate holds for the inverse on the corresponding fixed scale disk if needed. We can also compare g_i directly with f_i in the corresponding target frame.

Choose the attachments so that within the module the NEAR bounds imply both:
- for each tag and every wrong one of these N intended motions, its NEAR neighborhood misses the entire target parent;
- for its correct motion, the NEAR neighborhood of the full square image meets the target parent only in its own attachment.

These are finite strict geometric isolation margins, verified for our module realization in §4. Since all other actual source pieces miss the source core disk, none of them can own a point of these squares.

**Lemma 3.1 (ONE-SIDED-FORCE).** Under the preceding hypotheses, assume each group has at least two nonparallel stem directions. Then each of the N actual source pieces contains all its group's full closed squares and its motion is exactly f_i. No assumption is made on the number of target pieces meeting the corresponding target module or on full target-square ownership.

Proof. Wrong motion exclusion and exact source coverage give full source-square ownership. The correct-image isolation puts g_i K_alpha inside f_i E_alpha. Thus h_i K_alpha subset E_alpha for all three labels of that group. For R sufficiently large its linear part is within operator distance <1/2 of I by (NEAR), hence cannot be orientation reversing (a plane orthogonal reflection has eigenvalue -1), and is a rotation by an angle phi of absolute value <pi/2. In the transverse direction of any one tag its square image has width

    2 (|cos phi|+|sin phi|).

By (STRIP) this is <=2, so phi=0 exactly. The image is now a translate of the full square; containment in a strip of exactly the square's transverse width forces the translation's component in direction n_alpha to vanish. Two nonparallel stem directions have independent transverse normals. Thus the translation vector of h_i is zero. QED.

This is a forward-only replacement for R7/R6's two-way axial extreme argument. In particular an additional unknown piece in the target cannot circumvent it by taking a small portion of a target tag.

### 3.2 Polygonal functions on a disk

Let L0=pi/2 and H0={R_(j L0):j=0,1,2,3}. For a measurable set X let

    F(X)=sum_(h in H0) 1_(hX)

as a planar function modulo almost-everywhere equality. Put a0=(sqrt(2)-1)L0, b0=L0-a0, and U f(z)=f(R_(-b0)z). The number b0/pi is irrational. For a disk centered at zero, folding commutes with restriction to the disk.

**Lemma 3.2 (LOCAL-FOLD).** On an open disk D centered at zero, let f be a finite real linear combination of restrictions of indicators of polygonal regions (or their rotated copies). If f=U f almost everywhere on D, then f is constant almost everywhere on D. If f vanishes on one nonempty open subset of D, that constant is zero.

Proof. In the disk the essential discontinuity set Z (points having no neighborhood relative to D on which f is a.e. constant) is contained in the finitely many supporting line segments of the polygons, restricted to D, and is invariant under R_b0. If f is not a.e. constant, two open cells of the line arrangement in D have different values. Join points of these cells by a path in the disk that crosses the finitely many lines transversely and avoids their pairwise intersections (combine or delete coincident lines first). The disk is convex and such a path exists by a finite perturbation. At some crossing the adjacent open cell values differ, producing a nondegenerate segment in Z entirely inside D. Its iterated rotated images remain inside D and Z and have infinitely many unoriented line directions. This is impossible in a finite union of lines. QED.

For example, a clipping of a polygon by the closed disk has a circular clipping boundary, but its indicator restricted to the open disk satisfies precisely the hypothesis of this lemma. We must not use a global compact-support polygonal vanishing assertion on a clipped set as if its circle were polygonal.

### 3.3 Local contradiction with exactly three source pieces

Use the scaled R7 sector-exchange base in local coordinates. Let B0 and C0 denote its two triangles (including their boundaries); let S0=B0 union C0 and T0=R_b0 B0 union R_(-a0) C0. The original three Jordan owners are the fixed inner sector A0, and outer caps B1 and C1 cut by the circle of radius rho. We attach three tags to each of the groups A,B,C as in R7. Denote by E_A the union of the three stationary attachments, and by E_B,E_C the unions of the two moving groups' attachments. Additionally, one thin leg J is attached to a free part of the outer edge of B0, lies entirely outside S0 apart from its mouth, and is carried by R_b0 in the normalized target. It will connect the module to a common strip far below. All tags and the base lie strictly inside a closed core disk of radius r; the leg extends beyond it. No other part of either full parent lies in these core disks. The source and target are expressed here in their separate local frames, so both core centers are zero. These properties will be realized in §4.

Inside the open disk D of radius r, the baseline triangles and all attachments have corresponding folded contributions. In particular

    F(T0)=U F(S0),    F(R_b0 X)=F(R_(-a0) X)=U F(X).

The clipped leg is a corresponding moving attachment, because rotation commutes with clipping at the core disk. Thus with P_D,Q_D the restrictions of the actual parents to their respective cores, in local coordinates,

    F(Q_D)-U F(P_D) = (I-U)F(E_A)    a.e. on D.       (DEC)

The source and target core portions have exactly equal areas: the base triangles have the same total area, all tags are corresponding isometric attachments wholly within the cores, and the clipped leg is correspondingly congruent. This is equality of actual known regions, with no assertion about arbitrary Jordan piece boundary areas.

Suppose a polygonal witness has exactly three source pieces meeting this core and the hypotheses of ONE-SIDED-FORCE hold. Their normalized motions are precisely id,R_b0,R_(-a0). Denote their restrictions to the source core in local coordinates by X_A,X_B,X_C (they need not be Jordan disks when clipped). The three source restrictions exactly cover P_D with disjoint interiors up to boundaries of measure zero. Their three images stay inside Q_D because the now-exact motions preserve the local core radius. They have pairwise disjoint interiors and total area |P_D|=|Q_D|; hence they cover Q_D almost everywhere. This conclusion holds even if other actual pieces meet the target core. It is here that polygonality of the competing pieces is used for ordinary area additivity, together with the null clipping circle. No such assumption was needed in the forcing/counting lemma.

Subtract the cover identity for these three images from (DEC), or equivalently compute it using the same two moving operators U. It gives

    (I-U)(F(X_A)-F(E_A))=0   a.e. on D.               (BAL)

In the annulus near the core boundary all module material except the thin leg is absent. The four folded copies of the leg leave a nonempty open angular gap in this annulus. There F(X_A)=F(E_A)=0. Thus LOCAL-FOLD applies to (BAL) and yields F(X_A)=F(E_A) almost everywhere on D.

The whole stationary polygonal piece, expressed in the source frame, is denoted by X (so X_A=X intersect the core, modulo the boundary circle). It follows that

    X intersect D subset K_A = union_(h in H0) h E_A.  (SUPPORT)

Indeed a point of X in the open complement of K_A in D would, by regular closedness, give a positive-area open subset of X there, contradicting the folded indicator equality. All twelve compact components of K_A are mutually disjoint and strictly inside D. The disjointness is the one-sided quadrant property of the R7 stationary attachments: each lies in x>0,y<=0, meets only the positive x axis, and distinct attachments in that quadrant are disjoint including their boundaries. Across adjacent rotated quadrants only one side can meet a shared axis. The disjoint compact components are positively separated.

A connected global piece X that meets one such component cannot escape it by going outside D: choose a small open neighborhood of that component with closure strictly inside D, avoiding every other component. Its intersection with X is exactly the part of X in that component, by (SUPPORT). This part is both relatively open and relatively closed in X, so connectedness confines X to that component. But ONE-SIDED-FORCE assigns to X all three stationary squares in three different components. Contradiction.

**Proposition 3.3 (LOCAL-FOUR).** In the situation above, provided the global tag area count applies, at least four actual source polygonal pieces must meet the core disk. The lower bound of three for arbitrary Jordan pieces follows from the three group matches. The target may have any number of pieces, and neither their contacts nor their additional motions are prescribed.

The circle clipping and the possibility of leaving the core were explicit in this proof. This is why the conclusion can be summed over well-separated cores by Lemma 2.1.

## 4. Simultaneous geometric realization of finitely many modules

Fix n>=1 and s>=0; put m=n+s, K=4n+s. We construct n gap modules (the R7 three-owner type) and s congruent single-owner modules, all eventually attached to a common horizontal strip. They have altogether 3n+s intended groups. All parameters below are finite choices for each fixed n,s, not a limit of degenerate parents.

### 4.1 Local bases, markers and leg directions

For each gap module use the following scaled R7 base:

    L0=pi/2, a0=(sqrt(2)-1)L0, b0=L0-a0,
    p=lambda, q=(11/10)lambda, rho=lambda/2,
    B0=conv{0,p e(0),q e(a0)},
    C0=conv{0,q e(a0),p e(L0)}, e(theta)=(cos theta,sin theta).
    S0=B0 union C0, T0=R_b0 B0 union R_(-a0) C0.

Its three-owner Jordan witness fixes the radius-rho quadrant sector A0, and moves the two portions of B0,C0 outside the open radius-rho disk by R_b0,R_(-a0) respectively. Both base parents are simple convex quadrilaterals, their nonradial edges lie strictly beyond rho, and their two angular intervals exchange exactly; these elementary facts are R7 §2.1 (or use the bisector projection bound p*cos(max(a0,b0)/2)>rho). The area is <=1.1 lambda^2. There is also the two-triangle polygonal baseline with just the two moving rotations.

For each single-owner module take the single triangle B0 as both its source and target base in local coordinates, with intended identity motion. Its area also satisfies the bound. Choose a common positive lambda small enough that the sum of all m base areas is <1/K. This is a uniform Euclidean scaling of the bases and does not change the rotation angles. We are NOT performing an anisotropic scaling of a rotation witness.

For each intended group take three distinct marker labels. For a gap module's stationary group A choose three center vectors u_alpha in the fourth quadrant with strictly increasing positive ratios u_x/(-u_y) in their label order. For B,C choose the centers strictly inside their respective open angular intervals (0,a0),(a0,L0), with norms in a fixed bounded positive interval, say (1,2). For a single-owner module choose centers strictly inside (0,a0). Use independent center variables across ALL modules. For the A group choose fixed ordered, distinct mouth centers strictly between 0 and rho on the positive x axis. Its marker stems will join these mouths to the remote centers. For every other group the mouth is the ray intersection with its nonradial triangle edge.

Choose the center vectors to have the following generic properties, simultaneously:

1. In each module, all source supporting rays through the centers are pairwise nonparallel, as are the target rays after their intended local rotations. Every group triple is noncollinear.
2. For any distinct pair of source marker labels lying in ONE module and any distinct pair of target labels lying in ONE module (not necessarily the same module), equality of their pair distances in the u scale is permitted only for the corresponding unordered label pair within one group. Here target u coordinates are obtained by the intended local rotations, id for a single-owner module.
3. Within a gap module, a wrong local prescribed image of a source marker center is not parallel to ANY target marker ray, and a wrong inverse image of a target marker center is not parallel to ANY source marker ray.

Existence follows by the same elementary polynomial avoidance as R7 §3.1, now using all independent vectors. Nonparallelism and noncollinearity are nonzero determinant polynomials. For the squared-distance difference of different unordered pairs, a label occurring on just one side contributes its squared norm with coefficient +1 or -1. For identical unordered labels in different groups of one gap module the difference is a nonzero bilinear polynomial, since the two rotation matrices are distinct. For the wrong-image determinant conditions with different labels, the two vector variables are independent; with identical labels, the angle difference of id,R_b0,R_(-a0) is nonzero modulo pi, so its determinant coefficient is nonzero. The restrictions on quadrant and slope form a nonempty open product or an open subset of it. A finite union of zero sets of nonzero real polynomials has empty interior (the elementary induction from the one-variable polynomial root property suffices). Thus all conditions can be met with rational center coordinates in that open set. This includes pair comparisons BETWEEN different local modules: we do not take identical marker configurations whose same pair distances could allow swapping whole groups.

For each module also choose an extra ray of direction ell in the open interval (0,a0), distinct from the marker rays. This is the long-leg ray. It can avoid the supporting line of every source center and every wrong inverse center, and its intended target rotation (R_b0 for a gap module, id for a single-owner module) can avoid every target center and every wrong forward center. These exclude only finitely many angles in an open interval; choose a remaining angle. The mouth for this leg is its intersection with the free nonradial edge of B0, hence strictly inside that edge and at radius >rho. In particular the leg belongs to the B group in a gap module.

### 4.2 Large scale and small widths

Put all source marker centers at p_alpha=R u_alpha in their respective local source coordinates, and target centers at the intended local rotations of these vectors. Use squares of half side 1, with one axis along their stem direction and the other perpendicular.

For a gap module's A tag, the stem direction is the normalized vector from its chosen mouth to p_alpha. For every other tag it is the ray direction. As R becomes large the former directions converge to their center-ray directions. In the A group the center-segment slopes in coordinates (x,-y) are strictly increasing for sufficiently large R, and the mouths have increasing x coordinates. Therefore their center segments are disjoint: compare their x coordinates at a common -y value. The other marker segments run on distinct rays in disjoint or identical open angular sectors and are disjoint by their distinct directions. The target rotations reorder B and C into disjoint open sectors of the first quadrant and leave A unchanged, so the target segments are disjoint too. The same argument applies to the single-owner module. The additional leg's ray lies strictly within B's sector and differs from all relevant marker rays. Its mouth is distinct from all their mouths.

Take R large enough for all local pair-distance margins of §3.1 to exceed 4 sqrt(2) (the distance differences scale linearly with R) and all local center separations to exceed that threshold. Take it also large enough for the NEAR estimates from each triple to have linear error <1/2, and to yield the correct/wrong square isolation of §3.1 in the local module. Here is the quantitative reason these last choices are compatible. The constants in (NEAR) for all finitely many triples, evaluated near their markers, depend only on their fixed u basis, the tag size and bounded mouth positions, not on R. Each attachment lies in a bounded-width neighborhood of its own supporting ray line, with bound independent of R if its stem width is <=1. For A the line from the mouth to its center differs from the origin ray by a bounded mouth displacement; the square has radius sqrt(2). All wrong prescribed centers and all correct prescribed centers relative to other ray lines are separated from those lines by positive constants times R, by the determinant conditions and the choice of leg rays. The bounded base is also avoided by these remote neighborhoods. Thus all required finite isolation margins follow by taking R large, before choosing any actual stem widths. Every group then has two nonparallel stem directions: for A this follows from convergence to the distinct ordered rays, and for other groups it holds exactly.

For precision, a tag stem is a quadrilateral cut out by the outward halfplane of its chosen base edge, a narrow strip about its center segment of transverse half-width eta_alpha>0, and the halfplane ending at the square's inward side. The center segment meets the base edge transversely. For eta_alpha sufficiently small this meets the base exactly in a nondegenerate proper mouth segment and the square exactly in its inward subsegment. Its union with the square is a simple polygon satisfying (STRIP). For A the outgoing segments lie in x>0,y<0; their attachments meet y=0 only in their mouth segments and miss x=0, for sufficiently small widths and large R. For all other tags the entire attachment remains within its proper angular sector and outside the base apart from its mouth. Their target images have the same properties in their rotated sectors. Square-to-other-ray distances grow linearly with R; after R is fixed the finitely many center segments are positively separated except for their intended contacts (mouths are distinct). Hence there are positive widths for which all attachments are disjoint in each local placement, including the additional leg. The gluing description verifies polygonality of the resulting parent and Jordan-disk property of each decorated original owner. This is R7's remote-marker geometry with arbitrary fixed small lambda and unit tag half-sides. We use positive widths throughout.

Choose a common radius r, larger than 10 and large enough that all base regions, tags, and tag stems lie within radius r/2, for every one of the finitely many local source and target frames. We can make this choice before choosing the very small widths, using the center segments and any sufficiently small preliminary width bound. Also ensure the bounded correct-image and wrong-image neighborhoods of all marker squares are strictly inside radius r/2, by increasing r. Choose H=4r. The long leg is a narrow strip about its radial segment from its nonradial base-edge mouth to axial coordinate H along ell. Its lower/inner edge lies on that base line and its outer end is a straight segment perpendicular to ell at axial coordinate H. More explicitly it is the intersection of the outward halfplane of the chosen base edge, |z dot n_ell|<=eta_leg, and z dot ell<=H. For small positive eta_leg this is a simple quadrilateral. Its length is finite for fixed r; the area tends to zero as eta_leg tends to zero. It lies outside the base except its mouth, avoids all other attachments, and occupies a narrow angular neighborhood of its ray in the annulus r/2<||z||<r. In particular the four folded leg copies leave an open angular gap in that annulus. It attaches to B and its local target image is R_b0 of it, or id for a singleton.

Choose all tag and leg widths sufficiently small that the sum of ALL their stem areas (excluding the squares) is <1/K, while preserving the stated separation, containment and proper-mouth conditions. This is possible because the number and lengths of stems are finite after R,r,H have been fixed, and each area tends to zero with its width. For the subsequent R7 repair choose the A mouth segments to stay strictly in (0,rho); already ensured by taking their widths small. The stationary attachments and their folded copies remain separated compact sets strictly inside the core radius r.

### 4.3 Local frames and the common strip

For each module choose a source rotation U_i taking its long-leg outward direction ell_i to vertically downward. In a gap module choose target rotation V_i=U_i R_(-b0). For a singleton take V_i=U_i. In particular the prescribed B motion of a gap module, conjugated between these frames, has linear part I, and both long legs become vertical downwards with outer ends at the same relative horizontal line of height -H. The singleton's intended motion has the same property.

Choose x_i,y_i by (SPACING) in §2, with L sufficiently large to satisfy (DIST); reserve index 0 for a gap module. Use the common strip I x [0,delta], with interval I=[A,B] containing the r-neighborhoods of ALL source and target x centers strictly in its interior. Choose a positive delta<r/100 so small that the strip area (B-A)delta<1/K. Its small height does not affect the previous local constructions: the core centers are translated to

    c_i=(x_i,delta+H),    c'_i=(y_i,delta+H).

Place each full source local module using z -> c_i+U_i z, and each full target local module using z -> c'_i+V_i z. The ends of their vertical legs now coincide with proper subsegments on the top edge y=delta of the common strip. Every module lies strictly above the strip except for that attachment segment, and every module is contained in its vertical column [x_i-r,x_i+r] x [delta,delta+H+r], or the corresponding target column. Indeed all material but the leg is in the radius-r/2 core, and the vertical leg has transverse half-width <=1 and extends to the strip. Its inner end is above the strip. All columns of each placement are separated by positive distances. The source and target core disks are as in Lemma 2.1. Each contains its own base and all tag attachments and the initial part of its leg, no other module and no part of the strip.

The global parents P,Q are the common strip together with their respective full modules. They are simple polygons: glue each full simple polygon module along its single outer-leg end segment to a proper, disjoint subsegment of the top boundary of the strip. The boundary replacement arcs are mutually disjoint and have no other contacts with the strip or other modules. Thus the concatenated boundary is simple and the union is its closed bounded region. There is no disconnected parent, zero-width connector, hole, or point-only attachment. Their areas agree by the original congruent pieces and attachments (or by summing the base, square, stem and strip areas). More specifically, the area E outside all squares in each parent satisfies

    E < 1/K + 1/K + 1/K = 3/K < 4/K.                  (GLOBAL-SMALL)

The first term bounds all base areas, the second all stem areas including legs, and the last the common strip. Areas of boundary overlaps of these polygonal regions vanish. In each placement the markers remain disjoint.

The actual intended motions from each module are the local prescribed motions composed with the source and target placement frames, e.g. in a gap module

    g_A^i(z)=c'_i+V_i U_i^{-1}(z-c_i),
    g_B^i(z)=c'_i+V_i R_b0 U_i^{-1}(z-c_i)
            =z+c'_i-c_i,
    g_C^i(z)=c'_i+V_i R_(-a0) U_i^{-1}(z-c_i).

The singleton uses its center-to-center translation. In the anchor gap module i=0, c_0=c'_0 by (SPACING), so g_B^0=id. This anchor is essential to getting the exact counts without adding one connector piece.

### 4.4 Global matching margins and local isolation after placement

All pair-distance comparisons WITHIN a module and between two within-module pairs at different placements were already made generic in §4.1. Whole-module source/target frame rotations and center translations preserve those within-module distances. For a source pair from different modules, its distance differs from the source center distance by at most 2r; similarly for a target pair from different modules. The (DIST) difference >20r ensures their pair distances differ by >16r>4 sqrt(2), even if their module indices agree. If just one pair uses two modules, its distance is >2000mr-2r and the other distance is <=2r. Distinct global centers of marker squares in different modules are also separated by much more than 4 sqrt(2). Hence ALL global geometric matches satisfy the pair exclusion of §3.1, with only corresponding within-one-group unordered pairs permitted. This controls arbitrary rotations, reflections, translations and inter-module permutations; no relative-motion group is assumed for the competing witness.

The local NEAR and isolation arguments also apply unchanged. If three matching centers from one group force approximation in their local source/target frames, their correct/wrong square-image neighborhoods lie strictly in the target core (by the choice of r), and the local determinant margins exclude every wrong attachment and the local leg as required. No other global parent material occurs there. Thus the hypotheses of ONE-SIDED-FORCE really hold for a gap module whenever exactly three source pieces meet its disk; the presence of other pieces elsewhere in the parent, or at the target core, is immaterial. The same estimates are available in a singleton if its count is one, although its lower bound of one needs only the used-match count.

For completeness, the order of choices is: n,s and the finite count budget K; small positive base scale lambda; generic center vectors, mouths and leg rays; large R for all local margins and linear estimates; common large r and H; sufficiently small positive stem widths; center spacing L and strip interval; small positive strip height delta. Subsequent rigid placements do not change any prior local margin. The final near-neighborhood exclusions are within cores, so they do not depend on delta or on strip length. The choices are noncircular. All genericity and smallness requirements have been justified by finite strict inequalities and elementary bounds; no approximate limiting witness is used. This specifies actual polygons by a finite construction, and rational choices of the adjustable positive widths and scales are possible by density. The fixed angles have explicit values, so the inequalities can also be checked with increasing precision if one wants numerical coordinates.

## 5. Exact counts of the connected parents

**Theorem 5.1 (EXACT-AMPLIFICATION).** For the parents constructed in §4,

    d_J(P,Q)=3n+s,
    d_poly(P,Q)=4n+s.

Proof of Jordan upper bound. In each gap module use the original three augmented Jordan owners: stationary sector and two moving caps, each with its own tag attachments, and the long leg included in B. In each single-owner module take the entire tagged polygon with its leg as one piece. The common strip could be taken as a separate stationary piece, but instead glue it to the anchor module's B owner at the outer-leg end segment. That B owner is stationary as an ACTUAL global piece because c_0=c'_0 and its normalized linear part is I. Thus the strip together with the B owner is carried by the same identity map in both placements. Their intersection is exactly the leg end boundary segment, so their union is a closed Jordan disk. Other modules attach to the strip along different mouth segments and hence do not cause interior overlap. All original pieces after this merge still give exact closed covers in both placements. This uses 3n+s pieces, no extra connector piece.

Jordan lower bound. Assume a witness of count j<3n+s. Then j<=K and (GLOBAL-SMALL) gives a used match for every source tag by §3.1. Each actual piece's motion can match labels from at most one group, irrespective of whether two pieces use the same motion. There are 3n+s groups, each with three tags, and each must be represented by at least one actual piece. Thus j>=3n+s, contradiction. This uses only finite area subadditivity and geometric matching, so it remains valid for all allowed Jordan boundaries. Therefore d_J=3n+s.

Polygonal lower bound. Consider ANY polygonal witness of count j<=K (if j>K the desired lower bound is immediate). Every used match exists by (GLOBAL-SMALL). In a gap module there must be at least three actual source pieces meeting its core: each of its three groups requires a used match by a piece containing some point of its tag square. If exactly three pieces meet that core, §4.4 and ONE-SIDED-FORCE show that those actual motions are precisely its three local prescribed motions in the corresponding frames, without assuming anything about the other actual motions. The local area and folding proof of Proposition 3.3 then gives a contradiction to connectedness of the stationary polygonal piece. Therefore at least FOUR source pieces meet every gap core. Each singleton core must meet at least one actual source piece, since it contains full positive-area markers (or by its one-group match count).

Lemma 2.1 applies to every actual source polygonal piece and its image, regardless of its motion, shape, area, or its traversal of the common strip or other legs. It meets at most one source core. Summing the just-proved local lower counts therefore counts distinct actual pieces and yields j>=4n+s. This is the rigorous additivity step: it does not follow merely from connecting copies by narrow bridges.

Polygonal upper bound. The R7 repair works for each of our gap modules independently, including the long leg. In local source coordinates choose a rectangle D=[u,v] x [0,h] inside the radius-rho quadrant sector with 0<u<v<rho, containing all three stationary attachment mouth segments in the relative interior of its bottom side. Choose positive h so small that sqrt(v^2+h^2)<rho and arctan(h/u)<min(a0,b0). This puts D in B0, touching only a proper subsegment of its bottom radial edge. Put D_a=R_a0 D; it lies in C0 and touches only its lower radial edge in a proper subsegment. They have disjoint interiors and all B,C markers and the long leg are attached outside radius rho. Form the four polygonal pieces

    D union E_A,
    closure(B0 minus D) union E_B union leg,
    closure(C0 minus D_a) union E_C,
    D_a.

The first is a simple polygon by boundary gluing; the next two are simple polygons by cutting a boundary notch and adding their original attachments; the last is a nondegenerate rectangle. Use respectively id,R_b0,R_(-a0),R_(b0-a0) in the local frames. The target missing rectangle in the second baseline triangle R_(-a0) C0 is R_(-a0)D_a=D, filled by the first piece. The missing rectangle in the first target triangle R_b0 B0 is R_b0 D, filled by R_(b0-a0)D_a. All corresponding attachments and the leg are in their intended places. Exact closed covers follow by retaining cut boundaries, and interiors are disjoint. This is R7 §6.3, checked here with the leg: it is on the outer edge of the B piece and does not meet the new notch.

Apply the module placement frames to these local pieces and motions; each gap module uses four polygons. Each singleton uses one. As in the Jordan upper construction, glue the common strip to the anchor's second polygon (the B notch piece with its leg). Its actual global motion is still identity, and the union is a simple polygon. All exact covers and disjointness conditions hold. The count is 4n+s, proving the upper bound and hence equality. QED.

No stage requires that a competing polygonal piece stay wholly within one module or that its motion preserve the common strip. A competing piece can connect into the strip. The combination of COLUMN-EXCLUSION, forward-only forcing and LOCAL-FOLD is what suffices to prove the sum lower bound.

### 5.2 Consequences for G(k) and quantitative growth

For k>=3 take n=floor(k/3) and s=k-3n in {0,1,2}. The theorem gives actual pairs with

    d_J=k,
    d_poly=k+floor(k/3).

Thus G(k)>=floor(4k/3) for every k>=3. By the pinned R1 theorem G(1)=1 and G(2)=2 (both levels are attained; the noncongruent baseline quadrilateral pair of R7 has both minima two). For k=3 the new theorem gives the already known lower bound four and an alternative connected construction, not an upper bound.

For k=3n the difference is exactly n and the ratio exactly 4/3. In particular

    sup_(P,Q) (d_poly-d_J)=infinity.

No constant C can satisfy d_poly<=d_J+C universally, and no constants c<4/3,C can satisfy d_poly<=c*d_J+C universally. The general upper question is still open: we have not proved G(k) finite for any new fixed k>=3. The construction has a bounded ratio, so neither an unbounded ratio nor fixed-k unbounded polygonal count follows from it. The spacing and number of modules increase with n; the Jordan count increases in exact proportion to n, rather than staying fixed.

## 6. A more general one-extra-piece repair

The following independent lemma gives a constructive sufficient condition for a four-piece repair, beyond angular wedges and rotations. It is not a theorem for arbitrary three-piece Jordan witnesses.

**Lemma 6.1 (SPLICE-4).** Let S0=P1 union P2 and T0=g1 P1 union g2 P2 be a two-piece polygonal dissection, with arbitrary isometries g1,g2. Attach a finite family of polygonal appendages E_alpha to S0 along distinct proper boundary segments, and their f-images to T0, for a third isometry f. Require the resulting parents to be simple polygons, with attachments disjoint except for the intended boundary contacts (in particular no interior overlap with the bases). Let E be their union in source coordinates. Suppose there is a nondegenerate simple polygon D such that:

1. D subset P1, D'=g2^{-1} f D subset P2, and D,D' have disjoint interiors.
2. D contains all the source mouths of E along its boundary, and D union E is a simple polygon, meeting the remainder of the base only on its boundary.
3. The closed remainders closure(P1 minus D), closure(P2 minus D') are nondegenerate simple polygonal disks and exactly partition their respective old pieces together with the deleted notches, with pairwise disjoint interiors.

Then the enlarged parents have a four-piece polygonal dissection.

Proof. Use

    X=D union E,    Y=closure(P1 minus D),
    Z=closure(P2 minus D'),    W=D',

with respective motions f, g1, g2, and g1 f^{-1} g2. In the source the four pieces give the stipulated cover and interior disjointness. In the target the first missing notch of g1P1 is g1D; the fourth piece maps to it by g1 f^{-1} g2 D'=g1D. The second missing notch of g2P2 is g2D'=fD; the first piece supplies that region together with fE. The other pieces cover the unchanged parts. Exact closed covers and disjointness of interiors are preserved, since the notch partitions have those properties. QED.

The Jordan versions of the source and target appendages need not be present in a given witness; this lemma is a repair from an independently known two-piece polygonal baseline. The sufficient notch hypothesis is particularly simple if D touches P1 along a single proper boundary segment and nowhere else and D' has the same property in P2: their complementary boundary arcs replace those segments, producing the required Jordan polygon remainders. One may include additional appendages already attached to P1 or P2 in those polygons, provided the two notches do not interfere with them.

For R7's arbitrary number of stationary markers, the thin D rectangle along the source lower ray and its inverse under the target-moving piece satisfy these hypotheses. The lemma also explains the composition of motions in the fourth piece; it is not necessary for that motion to be a rotation or for any of the three original maps to commute. The lemma does NOT prove that a suitable polygonal D or a two-piece baseline exists for an arbitrary three-Jordan-piece witness. In particular arbitrary parent topology, multiple separated required source and target mouths, or three distinct motions without such a two-piece baseline can defeat the stated construction hypotheses. We do not infer G(3)<=4.

## 7. Remaining questions and scope of the results

- G(3) remains undetermined: the known lower bound is 4. A proof that every three-piece Jordan witness can be repaired with one extra polygonal piece would need to go beyond SPLICE-4; conversely a counterexample would need to defeat every possible fourth motion and reallocation, not just the original three rotations.
- The main quantitative result gives exact examples at every k>=3 with polygonal count floor(4k/3), hence unbounded unrestricted additive gaps. No general upper f(d_J) is proved. It remains possible that G(k) is finite with linear or nonlinear growth, or infinite for some fixed k. No universal ratio upper or unbounded-ratio construction is established.
- Our exact connected amplification uses independently located modules, a common strip, and a core-exclusion lemma for arbitrary connected pieces. It increases Jordan count by three per gap module. It does not amplify the ratio of a single module or provide a way to keep the Jordan count fixed while introducing many independent gap cores.
- The convex R1 CENTER-FAN result is compatible with these conclusions: its bound depends on the number and orbit structure of the parent edges and its hypotheses are convexity and a common fixed point in the specified position. Our simple polygon parents are nonconvex, with many narrow appendages, and the global relative motions generally have different centers. Neither the convex nor regular-polygon minimum equivalence is addressed here.
- The orthogonal R6 counterexample and the IET tensor obstruction remain separate results. Our new family uses elementary rotations and is generally not orthogonal. We do not assert the same quantitative gap for orthogonal parents, though adapting the core isolation mechanism to an orthogonal local obstruction is a potential separate direction.

Proof status: explicit finite geometric constructions, elementary area subadditivity and finite generic distance avoidance, the new connected-piece separation lemma, one-sided width forcing, local polygonal folding and a direct polygonal repair. The proof uses no estimates of a fractal boundary, no new IET existence statement, and no numerical search. Competing Jordan boundaries of positive area are explicitly permitted; ordinary indicator/area additivity is used only for polygonal competitors or the known polygonal parent regions. No independent refereeing or Lean formalization has been performed. Only ROUND-08.md is added to the specified equivalence branch. Other rounds, other research branches and Context are read-only.
