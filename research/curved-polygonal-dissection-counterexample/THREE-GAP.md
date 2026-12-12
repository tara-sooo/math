# The first strict gap and an unbounded gap with prescribed motions

## Abstract

For each integer $M\ge2$ we construct equal-area simple polygons $P_M,Q_M$ whose unrestricted Jordan and polygonal dissection numbers are respectively three and four. With the allowable motions restricted to three specified rotations, the respective numbers are three and $M+2$. We also prove that a two-piece Jordan dissection between simple polygons admits a polygonal replacement with the same motions, even for arbitrary Jordan boundaries. Thus three is the least possible Jordan minimum of a strict gap. The construction uses a circular sector exchange, polygonal appendages with remote square markers, and a finite rotational folding of polygonal indicator functions.

## 1. Definitions and statements

A Jordan disk is the closed bounded region enclosed by a Jordan curve. A polygon is a Jordan disk with finite polygonal boundary. All interiors are ambient planar interiors. A dissection of $P$ into $Q$ consists of finitely many Jordan disks $X_i$ and Euclidean isometries $g_i$ with
$$
 P=\bigcup_i X_i,\qquad Q=\bigcup_i g_iX_i,
$$
and pairwise disjoint interiors in each placement. Isometries may reverse orientation. The minimum count is $d_J(P,Q)$, or $d_{\rm poly}(P,Q)$ when the pieces are polygons. With a prescribed finite list $G$ of motions, use $d_J^G,d_{\rm poly}^G$, allowing repetitions and assigning infinity if there is no finite witness. Always $d_J\le d_{\rm poly}$, and the unrestricted minima are no greater than their respective restricted minima. Jordan boundaries need not have zero area, finite length, or any differentiability.

**Theorem A.** There exist equal-area simple polygons $P,Q$ with $d_J(P,Q)=3$ and $d_{\rm poly}(P,Q)=4$. For every pair of simple polygons with $d_J\le2$, the minima agree. Thus the least Jordan minimum of a strict gap is three.

**Theorem C.** There is a fixed set $G$ of three rotations (including the identity) such that for every integer $M\ge2$ some equal-area simple polygons $P_M,Q_M$ satisfy
$$
 (d_J^G,d_{\rm poly}^G)=(3,M+2),\qquad (d_J,d_{\rm poly})=(3,4).
$$
In particular the unbounded difference and ratio asserted here concern the prescribed-motion model only.

We prove the construction and the minima first, then establish the universal two-piece assertion. We use the Jordan–Schoenflies theorem in its usual planar form: every Jordan curve is carried to a circle by a plane homeomorphism; on the sphere both complementary closed regions are disks. In particular Jordan disks are regular closed, and their boundaries are closed nowhere dense. We also use elementary planar graph counting and the topological winding number (not an integral over a rectifiable curve).

A useful gluing observation is that two embedded closed disks meeting exactly along a nondegenerate proper boundary arc of each have union a disk. Parameterize the two halves of a standard disk onto them, taking the diameter to the same parametrization of the joining arc. Such parametrizations exist by extending prescribed boundary homeomorphisms radially in disk coordinates. The glued map is a continuous bijection from a compact disk to a Hausdorff space, hence a homeomorphism. The new boundary consists of the other two arcs. For polygonal disks it is polygonal. Whenever finitely many constituent disks with disjoint interiors are grouped by such gluings, distinct groups still have disjoint interiors: an open overlap would contain a point off the finitely many original nowhere-dense boundaries.

## 2. Sector exchange and a polygonal folding obstruction

Write $R_\theta$ for rotation about $O=(0,0)$ by $\theta$, and $e(\theta)=(\cos\theta,\sin\theta)$. Fix
$$
 L=\pi/2,\quad a=(\sqrt2-1)L,\quad b=L-a,\quad
 p=1,\quad q=11/10,\quad \rho=1/2.
$$
Both $a,b$ lie strictly between $\pi/6$ and $\pi/3$, and $b/\pi$ is irrational. Let
$$
 B=\operatorname{conv}\{O,p e(0),q e(a)\},\qquad
 C=\operatorname{conv}\{O,q e(a),p e(L)\},\qquad
 S=B\cup C,\quad T=R_b B\cup R_{-a} C.
$$
The source triangles occupy the angular intervals $[0,a]$ and $[a,L]$, and intersect exactly in their common radial edge. The target triangles occupy $[b,L]$ and $[0,b]$ and intersect exactly in $[O,p e(b)]$. Both unions are simple quadrilaterals by gluing, and both have area $pq(\sin a+\sin b)/2\le11/10$. The nonradial side of each triangle has distance from $O$ at least $p\cos(\max(a,b)/2)>\rho$: its projection on the unit bisector of its angular interval is at least that quantity. The same holds for the rotated triangles. In particular the whole quadrant sector
$$
 A=\{r e(\theta):0\le r\le \rho,\ 0\le\theta\le L\}
$$
lies in both parents. Put $B^+=B\cap\{|x|\ge\rho\}$ and $C^+=C\cap\{|x|\ge\rho\}$. These are disks bounded by an inner circular arc, two radial sides and an outer straight side; equivalently, in polar coordinates they are regions between continuous radial graphs with positive gap. The three disks $A,B^+,C^+$ exactly cover $S$, and their respective images under
$$
 V_A=I,\qquad V_B=R_b,\qquad V_C=R_{-a}                       \tag{1}
$$
exactly cover $T$, with disjoint interiors. The inner sector is unchanged and the two outer sectors exchange angular order. Write $G=\{V_A,V_B,V_C\}$.

For a bounded measurable set $D$ define
$$
 F(D)=\sum_{j=0}^3 1_{R_{jL}D},\qquad
 Uf(x)=f(R_{-b}x).
$$
Here functions are identified almost everywhere for planar Lebesgue measure. For polygonal dissections $F$ is additive, because the finitely many polygonal boundaries are null. Since $-a=b-L$,
$$
 F(V_B D)=F(V_C D)=UF(D).
$$
The two base triangles give $F(T)=UF(S)$.

**Lemma 1 (folding).** A finite real linear combination $f$ of indicators of bounded polygons satisfying $Uf=f$ almost everywhere is zero almost everywhere.

*Proof.* Let $Z$ be the set of points having no open neighborhood on which $f$ is almost everywhere constant. This definition is independent of the representative of $f$ and implies $R_bZ=Z$. Also $Z$ lies in the finite union of the constituent polygon boundaries. If $f$ is nonzero almost everywhere on some set of positive measure, the arrangement of all supporting lines of those boundaries has an open cell on which $f$ is a nonzero constant. There is a distant open cell where the constant is zero. Join points of these cells by a path crossing the finitely many distinct lines transversely and avoiding their finitely many intersection points (choose the endpoints generically, for instance). At one crossing the constants on the two sides differ, so a nondegenerate open line segment belongs to $Z$. Its images under all powers of $R_b$ have infinitely many distinct unoriented line directions since $b/\pi$ is irrational. A finite union of segments cannot contain these: a line of a new direction meets each old segment in at most one point. Contradiction. $\square$

Suppose we attach finitely many polygons $E_\alpha$ to $S$, and their images $V_{i(\alpha)}E_\alpha$ to $T$, where each label $\alpha$ is assigned a group $i(\alpha)\in\{A,B,C\}$. Assume the appendages in each placement have disjoint interiors, meet the base only on its boundary, and make simple polygon parents $P,Q$. Write $E_A$ for the union of the stationary appendages. Additivity and the preceding base equation give
$$
 F(Q)-UF(P)=(I-U)F(E_A).
$$
For *any* finite polygonal witness using only $G$, let $X_A$ be the union of its stationary pieces, possibly empty or disconnected. The same equation computed with that witness gives $(I-U)F(X_A)$ on the right. Lemma 1 therefore implies
$$
 F(X_A)=F(E_A)\quad\text{almost everywhere}.                  \tag{2}
$$
In particular each stationary polygonal piece $X$ satisfies
$$
 X\subseteq \bigcup_{j=0}^3 R_{jL}E_A.                         \tag{3}
$$
Indeed the right side is closed, and any point of the regular closed $X$ outside it would yield a nonempty open subset of $X$ outside it, where $F(X_A)\ge1$ and $F(E_A)=0$. This would violate (2). If the folded copies of the separate stationary appendages are pairwise disjoint, each connected stationary piece lies in one copy. Neither (2) nor (3) is asserted for arbitrary Jordan witnesses.

## 3. Simultaneously realizable markers and stems

Fix $M\ge2$. Use $M$ stationary labels $A_1,\ldots,A_M$ and three labels each in groups $B,C$. The notation for labels is distinct from the notation for the sector disks. Let $u_\alpha$ denote a vector to be chosen in a bounded open region. For stationary labels choose vectors in the fourth open quadrant, with the ratios $u_x/(-u_y)$ strictly increasing in label order. For $B,C$ choose vectors of norms between 1 and 2 with angles strictly between $0,a$ and $a,L$, respectively. If $M=2$, choose $u_{A_1},u_{A_2}$ near $(1,-3),(3,-2)$ respectively, so that the angle between $u_{A_2}-u_{A_1}$ and $u_{A_1}$ is not a multiple of $\pi/4$. At the displayed pair the dot product is $-1$ and the absolute determinant is $7$, which verifies the open angle condition. For $M\ge3$ require the first three stationary centers noncollinear.

Write $i=i(\alpha)$ for the group of $\alpha$. Choose all vectors so that:
 
(i) All source vectors $u_\alpha$ have pairwise nonparallel lines through $O$, as do all target vectors $V_i u_\alpha$. The three vectors of each moving group, and the specified stationary triple when $M\ge3$, are noncollinear as points.

(ii) For distinct labels $\alpha,\beta$ and distinct labels $\gamma,\delta$, an equality
$$
 |u_\alpha-u_\beta|=|V_{i(\gamma)}u_\gamma-V_{i(\delta)}u_\delta|
$$
is allowed only for identical unordered pairs within a single group. Such equalities indeed hold.

(iii) For every label $\alpha$ of group $i$, every $j\ne i$, and every label $\beta$ of group $l$,
$$
 \det(V_j u_\alpha,V_l u_\beta)\ne0,\qquad
 \det(V_j^{-1}V_i u_\alpha,u_\beta)\ne0.                       \tag{4}
$$

To prove existence, start with the nonempty open product of small vector neighborhoods satisfying the initial strict angular/slope restrictions. Every forbidden equality is the zero set of a nonzero real polynomial in the independent vector coordinates. For (ii) use squared distances: a label appearing in only one pair has a nonzero squared-norm coefficient, and for the same pair in distinct groups the cross term is a nonzero bilinear polynomial because the two rotation matrices differ. For (4) distinct labels give independent variables, while identical labels give a nonzero constant times $|u_\alpha|^2$, since differences of the angles $0,b,-a$ are nonzero modulo $\pi$. Nonparallelism and noncollinearity in (i) likewise give nonzero polynomials. A nonzero polynomial cannot vanish on a nonempty open box by the univariate root property and induction on variables. The product of finitely many such polynomials is nonzero, so all requirements hold simultaneously on a nonempty open subset. Fix one tuple there.

### 3.1. Center segments and squares

Take a large positive $R$, to be chosen below. Define centers $p_\alpha=R u_\alpha$ and $q_\alpha=V_i p_\alpha$. For the stationary pair when $M=2$ use half-sides $r_{A_1}=2,r_{A_2}=3$; in every other case all half-sides are 2. Let $r_* =3$ be a common upper bound.

For the stationary labels choose distinct mouth centers $m_{A_j}$ on the positive $x$ axis, in increasing order strictly between $O$ and $\rho e(0)$; for $M=2$ take $(1/6,0),(1/3,0)$. Join these to their respective $p_\alpha$ by straight segments. The segments lie in $x>0,y\le0$, with $y=0$ only at their mouths. For sufficiently large $R$, their slopes expressed as $dx/d(-y)=(p_x-m_x)/(-p_y)$ are strictly increasing with the mouth order, by the strict limiting ratio ordering. At every common height $-y\ge0$ the $x$ coordinates are therefore distinct and in the same order. Hence these segments are disjoint. For a moving label use as mouth $m_\alpha$ the unique intersection of the ray of $u_\alpha$ with the nonradial side of its source triangle. This lies in the strict interior of that edge, at radius greater than $\rho$. The segment from the mouth to $p_\alpha$ runs outward along the ray. Distinct moving segments lie on distinct rays; stationary and moving segments are in different open quadrants except for stationary mouths. In the target the moving segments rotate with their triangles, remain strictly inside their respective angular sectors, and remain mutually disjoint by (i). Their mouths are still in the strict interiors of the corresponding exterior edges. The stationary segments are unchanged.

Let $\ell_\alpha=(p_\alpha-m_\alpha)/|p_\alpha-m_\alpha|$ and $n_\alpha$ its perpendicular unit vector. Define the closed square
$$
 K_\alpha=\{p_\alpha+s\ell_\alpha+t n_\alpha: |s|,|t|\le r_\alpha\},
 \qquad K'_\alpha=V_i K_\alpha.
$$
The entire center segment of a stationary label is within distance $|m_\alpha|$ of its source ray line (by convex interpolation), and the moving segments lie on their ray lines. The same bounds hold in the target. At a center $R u_\alpha$, the distance to any other source ray line is a fixed positive constant times $R$, by (i); this is true for target centers as well. Thus for all sufficiently large $R$ each square is disjoint from every other center segment and square in both placements. Each square is wholly within its required open quadrant or moving sector and strictly outside the bounded base. These conclusions follow from fixed positive angular margins and bounded square radii.

### 3.2. The positive-width polygonal stems

Let $H_\alpha$ be the closed outward halfplane of the line of the selected exterior edge (for a stationary label, $y\le0$). The direction $\ell_\alpha$ has strictly positive component along the outward normal: the stationary segment goes below the axis, and a moving ray crosses the exterior side of its triangle transversely from the interior to the exterior. For a transverse half-width $0<s_\alpha<r_\alpha$, use the closed stem
$$
 W_\alpha=H_\alpha\cap
 \{|(x-p_\alpha)\cdot n_\alpha|\le s_\alpha\}\cap
 \{(x-p_\alpha)\cdot\ell_\alpha\le-r_\alpha\}.
$$
For fixed sufficiently large $R$ and sufficiently small positive $s_\alpha$, this is a nondegenerate quadrilateral: in $(\ell_\alpha,n_\alpha)$ coordinates the base line supplies an affine lower bound on the axial coordinate, strictly below the inward square side on the entire transverse interval. Its mouth is a segment on the selected exterior edge with $m_\alpha$ in its relative interior; its other end is a proper subsegment of the inward square side. Let $E_\alpha=K_\alpha\cup W_\alpha$, and $E'_\alpha=V_iE_\alpha$. These are simple polygons by the gluing observation. They satisfy the exact bounds
$$
 |(x-p_\alpha)\cdot n_\alpha|\le r_\alpha,\qquad
 (x-p_\alpha)\cdot\ell_\alpha\le r_\alpha\quad(x\in E_\alpha). \tag{5}
$$
The square realizes both transverse extremes and the forward axial extreme.

For each fixed $R$, as $s_\alpha$ decreases to zero the stem lies in an arbitrarily small neighborhood of the compact segment from the mouth to the inward square side center. This follows directly from its affine lower axial bound and fixed upper axial bound. Its area tends to zero. All center segments for different labels, together with their own squares, are pairwise disjoint compact sets in each placement. Hence they have positive pairwise distances. Taking sufficiently small widths simultaneously gives disjoint appendages in both placements. For stationary labels, the whole appendage is in $x>0,y\le0$, meeting the axis only in its mouth. This follows from the halfplane inequality and the positive minimum $x$ coordinate of its segment and square. For moving labels each segment and square is a compact subset of the strict angular sector of its own triangle; sufficiently small widths preserve this, also after rotation. Within that sector the outward halfplane excludes the triangle's interior and meets the triangle only on the exterior edge. Near the mouth the intersection with the base line stays in the relative interior of the chosen edge, by transversality and small width. Thus in both placements each appendage meets the entire base exactly in its mouth segment, with no other contacts. All these assertions are simultaneous, because the number of source and target constraints is finite.

The widths can also ensure the total stem area is less than 1. Define
$$
 P_M=S\cup\bigcup_\alpha E_\alpha,\qquad
 Q_M=T\cup\bigcup_\alpha E'_\alpha .
$$
These are simple polygons by repeated gluing. Their areas agree by the congruence of corresponding appendages and equality of base areas (all intersections are along straight segments). Gluing the stationary appendages to $A$, and the moving appendages to $B^+,C^+$ in their respective groups gives three Jordan disks with exactly the motions (1). The mouths are proper segments of the intended exterior arcs: the stationary ones are at radii less than $\rho$, the moving ones at radii greater than $\rho$. The gluing observation verifies both closed covers and disjoint interiors. Thus $d_J^G\le3$.

Put $K=\bigcup_\alpha K_\alpha$, $K'=\bigcup_\alpha K'_\alpha$, and let $E$ denote the area outside the squares in either parent. The bounds above yield
$$
 E=|P_M\setminus K|=|Q_M\setminus K'|<21/10,\qquad
 3E<16\le |K_\alpha|\quad\text{for every }\alpha.              \tag{6}
$$

### 3.3. Quantitative isolation and the order of choices

For precision, all requirements on large $R$ can be imposed *before* any stem width is chosen. The forbidden distance differences in (ii) and distinct-center distances in both configurations are fixed positive constants multiplied by $R$; require them all to exceed $4\sqrt2\,r_*$. The determinant distance formula and (4) imply that each wrong forward center $V_j p_\alpha$ has distance at least $cR$ from every target ray line, and each wrong inverse center $V_j^{-1}q_\alpha$ has distance at least $cR$ from every source ray line, for a common $c>0$ over the finite comparisons. The correct centers have the same bound relative to all other ray lines by (i). All these centers also have distance from the bounded bases tending to infinity.

Each appendage is within a bounded distance of its own ray line, uniformly in large $R$ and in sufficiently small widths: for example its stem can be required within distance 1 of its center segment, whose distance to the line is at most $|m_\alpha|$, and its square has circumradius at most $\sqrt2\,r_*$. This extra width condition is available for every fixed $R$. Consequently for any fixed radius $H_0$, by taking $R$ large enough:
 
- the $H_0$ neighborhoods of the wrong forward and inverse centers miss the entire opposite parent;
- the $H_0$ neighborhoods of correct centers miss the opposite base and every appendage other than their own.

The constants $H_0$ needed in Section 4 are functions of the fixed vector tuple and square sizes alone, not of $R$ or widths; the estimates below explicitly establish this. We choose $R$ large enough for all of them, the slope order and square separation, and the angle conditions in Section 4, and only then take small positive widths. In particular no compatibility is assumed between independent source and target perturbations: the target stems are exactly the rotated source stems, and the finite width constraints are imposed on the same parameters.

The folded copies of the $M$ stationary appendages are pairwise disjoint. Within one quadrant this follows from disjointness; across quadrants they can meet only on a bounding axis. Every original stationary appendage touches only the positive $x$ axis, never the negative $y$ axis or $O$, and the four rotated quadrants have the same one-sided axis rule. Thus two adjacent rotated copies cannot meet on their common axis, and opposite quadrants cannot meet at $O$. There are $4M$ pairwise disjoint compact sets in (3).

## 4. Exact motion forcing at count three

We now permit arbitrary Euclidean isometries in competing witnesses, not merely $G$.

A motion $g$ matches a source label $\alpha$ to a target label $\beta$ if $gK_\alpha\cap K'_\beta\ne\varnothing$. A match implies
$$
 |g(p_\alpha)-q_\beta|\le2\sqrt2\,r_*=:D_*.                  \tag{7}
$$
The distinct-center separation makes the relation a partial injection: two targets of one source would have center distance at most $2D_*$, and the inverse gives the other direction. Two distinct matches imply the corresponding pair-distance difference is at most $2D_*$. By (ii) their unordered label pairs must coincide, and must belong to one group. Hence no motion matches source labels from different groups. Whenever a motion matches at least three labels, those matches must be individually corresponding, since the image of each pair is the same pair and intersecting two such pairs recovers a single label.

In any witness with $k\le3$ pieces, every source square must have some match by an actual motion. Otherwise the exact covers imply
$$
 K_\alpha\subseteq\bigcup_{j=1}^k g_j^{-1}(Q_M\setminus K'),
$$
which would give $|K_\alpha|\le kE\le3E<|K_\alpha|$ by finite measure subadditivity and isometry invariance. This does not add the areas of competing pieces and needs no assumption about their boundaries. All three groups therefore need a motion, each motion matches only one group, and there are exactly three motions, one matching every label of each group. For $B,C$ and for $A$ if $M\ge3$, matches are individually corresponding. For $M=2$ the stationary pair might provisionally be swapped. Relabel the actual motions and owners $g_i,X_i$ by these groups. Already this proves $d_J\ge3$.

### 4.1. Uniform estimates from a noncollinear triple

For a group with three individually matched noncollinear centers write $g_i(x)=Q_i x+t_i$ with $Q_i$ orthogonal. Subtract (7) for a first center from the estimates for the other two. On the two independent fixed differences $u_j-u_1$ this bounds $(Q_i-V_i)(u_j-u_1)$ in norm by $2D_*/R$. Inverting this fixed basis gives $\|Q_i-V_i\|\le C/R$ for a constant $C$ independent of $R$. Applying (7) at the first center then gives $|t_i|\le D_*+C|u_1|$. Thus on a disk of radius $c_0R$ with fixed $c_0$ large enough to contain all the parents and their images/inverses under $G$ (for $R\ge1$),
$$
 |g_i(x)-V_i x|\le C_1,\qquad
 |g_i^{-1}(y)-V_i^{-1}y|\le C_1.                             \tag{8}
$$
For the inverse apply the forward bound to $V_i^{-1}y$ and use isometry. Take the constants uniformly over the finitely many selected triples. In Section 3.3 use $H_0$ at least $\max(C_1+\sqrt2 r_*,D_*+\sqrt2 r_*)$. These are indeed constants of the fixed tuple, not of the subsequent widths. The operator distance of the linear part of $V_i^{-1}g_i$ from the identity tends uniformly to zero; by increasing $R$ it is less than $1/4$.

### 4.2. Two unequal squares suffice for the stationary pair

This paragraph concerns $M=2$. Both moving groups satisfy (8). Wrong-motion exclusions of Section 3.3 imply that the image of either entire stationary square under either moving motion misses $Q_M$, and the inverse image of either stationary target square under those motions misses $P_M$. Thus exact covers force both full source squares into $X_A$ and both full target squares into $g_AX_A$. For a match, (7) puts the full image square in the neighborhood of its matched target center of radius $D_*+\sqrt2 r_*$, and its inverse counterpart in the analogous source neighborhood. These neighborhoods miss all but the matched appendage. Consequently the full image and inverse image lie in the appropriate appendages. A transposition is impossible: a square of side 6 has width at least 6 in every direction, but the smaller appendage lies in a strip of width 4 by (5). Therefore both matches are individually corresponding.

Set $v=(u_{A_2}-u_{A_1})/|u_{A_2}-u_{A_1}|$. From (7),
$$
 |Q_Av-v|\le \frac{2D_*}{R|u_{A_2}-u_{A_1}|}.
$$
If $\det Q_A=1$, its rotation angle is uniformly near zero for large $R$. If $\det Q_A=-1$, it is uniformly near the reflection $M_v$ in the line $\mathbb R v$: the matrix $Q_AM_v$ is a rotation carrying $v$ to $Q_Av$. The stem direction $\ell_{A_1}$ tends to $u_{A_1}/|u_{A_1}|$ as $R$ tends to infinity. The angle between that limit and its reflected vector under $M_v$ is not a multiple of $\pi/2$, by the chosen non-special angle. Thus the transverse width of the limiting reflected square in the original square's transverse direction, given by $2r_{A_1}(|\cos\theta|+|\sin\theta|)$, is strictly greater than $2r_{A_1}$. Width is continuous in the orthogonal matrix and the unit direction (indeed it is the sum of absolute projections of the two side vectors). The strict inequality persists uniformly for all sufficiently large $R$ and every orientation-reversing candidate with the preceding norm estimate. This contradicts containment in the strip (5). Hence $\det Q_A=1$, and the rotation angle may be taken of absolute value less than $\pi/2$. If it is nonzero its transverse width is again strictly larger than $2r_{A_1}$, impossible. Therefore $Q_A=I$ exactly.

With linear part identity, containment of the full image square in its own strip gives $t_A\cdot n_{A_1}=0$. Its forward axial extreme gives $t_A\cdot\ell_{A_1}\le0$, and containment of the full inverse image in the same appendage gives $-t_A\cdot\ell_{A_1}\le0$. Both components vanish, proving $g_A=I$.

### 4.3. Full ownership and exactness for the remaining groups

For $M\ge3$, (8) holds for all three groups. For $M=2$, it holds for the two moving groups and the stationary motion has already been proved to be the identity. Now for any label of group $i$ and any wrong $j$, the uniform forward/inverse bounds and Section 3.3 exclude $g_j K_\alpha$ from $Q_M$ and $g_j^{-1}K'_\alpha$ from $P_M$. Exact coverage forces $K_\alpha\subseteq X_i$ and $K'_\alpha\subseteq g_i X_i$, including their entire closed boundaries. Correct-center isolation gives
$$
 g_i K_\alpha\subseteq V_iE_\alpha,\qquad
 g_i^{-1}K'_\alpha\subseteq E_\alpha.
$$
Set $h=V_i^{-1}g_i$. Then $hK_\alpha,h^{-1}K_\alpha\subseteq E_\alpha$. For any group governed by (8), the linear part of $h$ is within $1/4$ of identity in operator norm, excluding reflections (a planar orthogonal reflection has eigenvalue $-1$) and giving a rotation of absolute angle less than $\pi/2$. The strip width formula just used forces this angle to be zero. The transverse translation is zero by equal widths, and the forward and inverse axial extremes force its axial translation to be zero. Thus $h=I$ and $g_i=V_i$ exactly.

We have proved: every witness with at most three arbitrary Jordan pieces has precisely three and precisely the motions (1), and all full markers belong to their intended source and target owners. Approximate frame estimates were used only for isolation and excluding the wrong linear alternatives; the final equality of motions follows from exact support inequalities.

## 5. The minima and the fourth motion

By Section 3 and the match count, $d_J=d_J^G=3$. A polygonal witness with at most three pieces would be forced to use (1), with one stationary piece containing all $M$ stationary squares. But (3) puts this connected piece in a union of $4M$ mutually disjoint compact appendages. Each is relatively open as well as closed in the union, by their positive pairwise distances. A connected subset can meet only one. Since $M\ge2$, this contradicts full stationary ownership. Therefore $d_{\rm poly}\ge4$.

For a polygonal witness of *any* count restricted to $G$, every stationary square can be covered only by stationary pieces, because its image under either wrong exact motion misses $Q_M$ by (4) and Section 3.3. The folding argument still applies to their union; each connected stationary piece lies in only one folded copy, so at least $M$ stationary pieces are needed. At least one piece with each moving motion is also needed, by the same exact wrong-motion exclusions for their respective squares. Conversely two pieces consisting of the baseline triangles $B,C$ augmented by their respective moving appendages, together with $M$ separate stationary appendages, give a polygonal dissection with motions in $G$. Each is a disk by gluing, the mouths are on its boundary, and both covers and disjoint interiors follow from the base triangle exchange. Hence $d_{\rm poly}^G=M+2$.

To obtain a uniform unrestricted upper bound, choose $0<s<t<\rho$ so that all stationary mouth segments are contained in the relative interior of $[s,t]\times\{0\}$. Choose $h_0>0$ so small that $\sqrt{t^2+h_0^2}<\rho$ and $\arctan(h_0/s)<\min(a,b)$. Let $D=[s,t]\times[0,h_0]$ and $D_a=R_a D$. The first rectangle is in $B$, touching its bottom radial edge in a proper segment and otherwise strictly interior; the second is in $C$, similarly touching its lower radial edge. Both are at radii below $\rho$ by the first inequality, and within their triangular angular sectors by the second. The following four closed polygonal disks dissect $P_M$:
$$
 \begin{array}{ll}
 X=D\cup E_A,&
 Y=\overline{B\setminus D}\ \cup\displaystyle\bigcup_{i(\alpha)=B}E_\alpha,\\
 Z=\overline{C\setminus D_a}\ \cup\displaystyle\bigcup_{i(\alpha)=C}E_\alpha,&
 W=D_a .
 \end{array}
$$
For $X$ use gluing along its bottom edge. For $Y,Z$ the removed rectangle meets the triangle boundary in exactly one proper side, so the remaining closed region is a polygonal disk: replace that segment of the triangle boundary by the other three rectangle edges. The removed side's relative interior need not belong to the remainder; it belongs to the removed rectangle, and the union is exact. The outer moving mouths are at radii greater than $\rho$ and are unaffected, so appendage gluing still applies. The source interiors are disjoint. Use the motions
$$
 X:I,\qquad Y:R_b,\qquad Z:R_{-a},\qquad W:R_{b-a}.
$$
The first rotated target triangle lacks $R_bD$ except for the retained notch edges, and $R_{b-a}D_a=R_bD$ fills it. The second lacks $R_{-a}D_a=D$ except for retained edges, and $X$ fills this and supplies exactly the stationary appendages. The moving appendages are exactly their prescribed rotations. These identities prove the target closed cover and disjoint interiors. The fourth rotation is distinct from the three in $G$ since $a,b$ are positive and unequal and their sum is $\pi/2$. Thus $d_{\rm poly}=4$ for all $M\ge2$, establishing the examples of Theorem A and all of Theorem C.

The restricted difference is $M-1$ and the restricted ratio $(M+2)/3$, both unbounded. The unrestricted difference and ratio for these same parents are respectively 1 and $4/3$. The construction says nothing about unboundedness for unrestricted dissection numbers in other families.

## 6. Two-piece Jordan dissections can be polygonalized

**Lemma 2.** Given two simple polygon parents and an exact two-piece Jordan dissection with arbitrary Euclidean isometries $g_1,g_2$, there exists an exact two-piece polygonal dissection with these very same motions.

*Proof.* We give a finite-arc replacement proof, including the details necessary for arbitrary Jordan curves. In each placement consider the sphere and the three closed Jordan disks consisting of the two pieces and the exterior (the sphere minus the interior of the parent). All three have disjoint interiors and cover the sphere. Work with the two intrinsic piece boundary circles in source coordinates; target occurrences are their $g_i$ images.

**(a) Exactly two junctions in each placement.** A point belonging to all three disks is a junction. For any finite selection of $s$ such points draw the bipartite incidence graph with three disk vertices and the selected junction vertices. Inside each disk draw a star from its center in disk coordinates to the junctions on its boundary, using Schoenflies to identify the disk with the standard disk. Its edges have disjoint interiors, and stars in different disks meet only at their shared junctions. Thus the graph is an embedded $K_{3,s}$; the planar bipartite bound $3s\le 2(3+s)-4$ gives $s\le2$ (or use nonplanarity of $K_{3,3}$ directly). This works for every finite selection, so there are at most two junctions.

Every boundary point belongs to at least one other disk, by approaching it through the complement and using the finite closed cover; no point of one disk boundary is interior to another disk, because every neighborhood meets the first disk's interior. At a point which is not a junction, exactly two disks meet, the third is locally absent by closedness, and the two boundaries coincide locally and their interiors occupy opposite sides. The neighbor along each junction-free boundary arc is therefore locally constant. If a disk had fewer than two junctions, its boundary with them removed would be connected, with a single neighbor throughout; the full boundary would be contained in that neighbor's boundary by closure. A Jordan curve contained in another Jordan curve equals it (a proper subset of a circle embeds in an interval and cannot itself be a circle). Two disks with equal boundary and disjoint interiors on the sphere occupy both complementary regions and leave no open region for the third. This is impossible. Hence there are precisely two junctions, common to the three disks, in each placement. Deleting them from a piece boundary gives two open arcs, one with exterior neighbor and one with the other real piece; if the neighbors were the same the identical-boundary contradiction would recur. In particular both junctions of each piece have a straight one-sided exterior germ, because the parent is polygonal. The internal shared arc is a crosscut with endpoints on the outer boundary.

**(b) Freeze a finite straight skeleton.** Mark the two junctions and all parent vertices on every incident real piece in both placements; pull target marks back by the appropriate $g_i$. Let $\mathcal M$ be the resulting finite set of intrinsically tagged marks. Every mark has a nondegenerate straight one-sided germ on its own intrinsic curve: this holds at junctions by (a), and at any other marked exterior vertex because the parent is polygonal.

A maximal straight carrier means a maximal nondegenerate compact subarc of a boundary circle which is a straight segment. Such a carrier exists for any straight germ by compactness of the circle parametrization; one may extend a straight interval in its line up to its two maximal endpoints. Distinct carriers have disjoint relative interiors in the circle, and a point belongs to at most two of them. To see this, overlapping relative interiors force the same line and allow the union to extend as one interval; at an endpoint there are only two directions of the circle parameter. A finite length threshold $\delta>0$ permits only finitely many distinct carriers of length at least $\delta$: uniform continuity of a parametrization of the compact circle bounds below the parameter length of each interval of diameter at least $\delta$.

Form the finite list of lengths of all carriers on either intrinsic curve which contain a mark of $\mathcal M$. Select *every* maximal carrier on both curves whose length is on the list, and let $F_i$ be the resulting union on piece $i$. These are finite unions by the threshold observation. They contain every mark, as well as the entire exterior boundary portion of either piece in either placement: each exterior portion splits into straight intervals between parent vertices and junctions, hence belongs to carriers containing marks.

We need the following local compatibility. At a nonjunction internal shared point, the local two-piece boundaries are identical in physical coordinates. Suppose a selected straight germ on one boundary has a corresponding maximal straight carrier on the other with nondegenerate overlap. If the two physical segments are identical, their lengths agree, so both are selected. If unequal, some endpoint of one carrier is strictly interior to the other. At that endpoint the physical boundaries must still coincide locally unless the point is a junction; if they coincide locally then the smaller-ending carrier could be extended in that line, contradicting maximality. Thus the endpoint is a junction, marked on both curves in that placement. Both carriers contain that mark, so both are selected. This proves that membership in the selected unions at an ordinary internal shared point is equivalent on the two occurrences: a short one-sided straight germ in a selected carrier overlaps the corresponding carrier; the same argument works in either direction. At junctions both occurrences are selected already. This compatibility applies equally after the isometries in the target placement.

The closures of the components of each boundary circle minus $F_i$ give finitely many proper arcs with distinct endpoints (each $F_i$ is nonempty and contains its two source junctions). Each open complementary arc is entirely internal and ordinary in both placements. Under the physical contact it is matched by an isometry to a whole complementary arc on the other piece, not merely part of one. Indeed both open arcs lie outside their selected unions; continuity and compatibility at ordinary points, together with marked junctions belonging to both unions, put the matched endpoints in the selected union. Thus the open image cannot extend within a larger complementary component, and it cannot cross a selected point. We have a finite set of intrinsically tagged arcs with exact whole-arc matches in each placement. The frozen straight segments may overlap only partially; no finite simultaneous synchronization of all straight subdivisions is assumed or needed. Split their physical unions independently in each placement at all segment endpoints, original marks and complementary-arc endpoints. This produces a finite embedded graph in each placement: distinct open complementary arcs either are the very same shared edge or are disjoint, and no such open arc meets the frozen graph. All parent edges are frozen. If some complementary arcs happen to be straight, freeze their entire matching classes too; they already match as whole arcs. The remaining arcs are nonlinear.

**(c) Remove ambiguity of arc transport.** In the finite system of complementary arcs, join occurrences by their whole-arc matching isometries in either placement (identity in physical source coordinates and $g_j^{-1}g_i$ in intrinsic target coordinates). For each connected class choose a representative arc. A loop of transports maps this arc onto itself and therefore permutes its two distinct endpoints. At most two isometries fix two distinct points (identity and reflection in their line). A reflection fixing both endpoints and preserving a Jordan arc must fix every point of it: on an interval it induces an increasing involution, which must be the identity. Its fixed locus is a line, impossible for a nonlinear arc. Thus for a nonlinear representative the group of loop transports is either trivial or consists of identity and one endpoint-exchanging involution. In the latter case its restriction to the arc is a decreasing involution of an interval, with a unique fixed point in the relative interior. Split at this point and transport that split to all occurrences; loop maps preserve the split, so it is well-defined. The two endpoints of every half are distinguished as an old endpoint and a new one, ruling out endpoint exchange by a loop in the subdivided system. Any straight half class may be frozen; for every remaining class all loop transports are identity. These operations are finite, and preserve the physical matching and graph incidences. There is now a unique isometry transporting a chosen nonlinear representative to each occurrence in its class, including the physical target coordinates after the placement motion.

**(d) Replace arcs simultaneously.** Choose in each original physical piece one witness point in its interior. They are off the whole graph, since no boundary of another piece meets a piece interior. In each physical graph choose disjoint closed disks of one common radius $r>0$ about all its distinct vertices. By finiteness, compactness and injectivity of edge parametrizations, $r$ may be chosen so these disks miss all nonincident edges and witnesses and meet incident edges only in short initial or final parameter neighborhoods. For each physical edge from $p$ to $q$, truncate its initial tail at the *last* point in the closed disk about $p$ and its final tail at the *first* point in the closed disk about $q$. These points are distinct and on the circles, since the disks meet only separated endpoint parameter neighborhoods. The middle arc's open part avoids both closed endpoint disks and all other vertex disks. These cuts are equivariant under the whole-arc transports, including reversed traversal, since $r$ is the same throughout. Although a wild tail may leave and reenter its vertex disk before the last exit, as $r\to0$ the whole truncated tail is confined to an arbitrarily small neighborhood of its endpoint: the inverse parametrization is continuous on the compact edge, and then the direct parametrization is continuous. Take $r$ small enough that these entire tails and the corresponding radial segments lie in small witness-free balls about the respective vertices.

Replace the two removed tails by the segments joining their vertices to their cut points. At a vertex the cut points of distinct incident physical edges are distinct points on its circle, because the original edge interiors are disjoint. Hence the radial segments meet only at the vertex. This operation makes no change to straight edges.

The compact middle arcs of different physical edges in one graph are pairwise disjoint, including their cut endpoints. Choose pairwise disjoint small open neighborhoods of them in each graph, avoiding nonincident vertex disks and all witnesses. For a nonlinear representative middle arc take the intersection of the inverse images of its occurrence neighborhoods under all its finitely many transports. It is open and contains the entire representative middle arc. It has a smaller simply connected open neighborhood of that arc: by Schoenflies a proper compact subarc of a Jordan boundary is carried to a circular subarc, and a sufficiently thin open strip in polar arc coordinates, extending slightly beyond its endpoints, pulls back to the required neighborhood. In particular all the occurrence images of this neighborhood are witness-free.

In this neighborhood replace the representative middle arc by a simple polygonal path joining the same cut points and with open part outside both closed endpoint disks. Existence follows without any regularity of the original curve: its open middle arc is in one connected component of the open neighborhood with the two disks removed. A sufficiently small ball about a cut point is in the neighborhood, misses the other disk, and its portion outside the cut point's disk is connected and intersects the middle arc arbitrarily near that point. A short outward radial segment thus reaches this same component. Do this at both ends and join the two resulting interior points by a polygonal path in the component (connected open planar sets are polygonally path connected, by the usual open-and-closed reachability argument). Erase loops by splitting the finitely many segments at their crossings and overlap endpoints and taking a simple path in the resulting finite graph. The resulting path obeys the required open-part restriction. Transport it to every occurrence, and attach the two radial tails. The vertex-disk restrictions are preserved by isometries. Different middle arcs, even distinct transports of a common representative, stay in their disjoint physical neighborhoods. They cannot cross radial tails inside vertex disks. Straight edges remain unchanged. Thus in each placement the resulting finite polygonal graph has the same edges and incidences after subdivision, with the exterior boundary fixed. Each intrinsic piece boundary is replaced by one simple polygonal Jordan curve in its original cyclic order, and the corresponding curve in the target is exactly its image under $g_i$.

**(e) Exact coverage.** Define the new piece to be the closed bounded region of its new intrinsic polygonal curve. Its image under the prescribed motion is precisely the corresponding target region. Orient each original piece boundary positively in its own physical placement and keep that traversal on the replacement. Its winding number at the chosen original interior witness remains $+1$: the radial replacement tails are homotopic rel endpoints to the old tails in witness-free balls, and each middle arc is homotopic rel endpoints to its polygonal replacement in the simply connected witness-free neighborhood constructed above, transported to the occurrence. Thus each new curve is positively oriented in that physical placement, even if an individual placement motion reverses orientation.

The internal physical edges have opposite traversals on the two original positive boundary cycles (locally the interiors lie on opposite sides); the same traversal cancellation holds on their replacements. Frozen straight edges can be split independently in each graph to give the same cancellation. The exterior traverses the parent once positively. Additivity and reversal of the topological winding number therefore give, for each $z$ off the finite new graph in either placement,
$$
 \sum_{i=1}^2 1_{\operatorname{int} X'_i}(z)
       =\operatorname{wind}(\partial P_{\rm parent},z)
       =1_{\operatorname{int} P_{\rm parent}}(z),
$$
where $X'_i$ are the new physical pieces and $P_{\rm parent}$ denotes the parent in that placement. Off-graph points are dense; an overlap of interiors or an interior point outside the closed parent would yield an open set of counterexamples. Thus interiors are disjoint and all pieces are contained in the parent by regular closedness. The finite closed union contains every off-graph interior point of the parent and hence, by density and regular closedness of the parent, the whole parent. This proves exact closed coverage in both placements. No measure assumption on any original curve was used. $\square$

For a one-piece Jordan dissection the parents are congruent, hence already give a one-piece polygonal dissection. Lemma 2 handles two pieces with the same isometries, so $d_J=d_{\rm poly}$ whenever $d_J\le2$. Together with Section 5, this proves the least-count assertion of Theorem A.

## 7. Scope

The examples have nonconvex simple polygon parents; they are not claimed orthogonal or convex. The obstruction at three pieces is not an assertion about an original curved interface being irreplaceable with all other data fixed: the motion forcing covers every possible three-piece witness, after which the folding identity and connectedness exclude polygons. The unbounded statement permits arbitrarily many pieces but only the three prescribed rotations, and the explicit fourth motion shows why that restriction is decisive. The independent orthogonal, pure-translation strengthening is proved separately in PROOF.md. The proofs here use no interval exchange existence theorem, tensor invariant, regular-polygon classification, or general finite-residual polygonalization theorem. Literature and standard topological references are in REFERENCES.md.
