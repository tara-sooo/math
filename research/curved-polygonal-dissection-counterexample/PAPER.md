# Jordan and polygonal dissection numbers: sharp first separation, prescribed-motion growth, and orthogonal examples

## Abstract

We compare minimum dissection counts for arbitrary closed Jordan disks and for polygonal Jordan disks, allowing independent Euclidean isometries including reflections, exact closed covers and pairwise disjoint interiors. We construct simple equal-area polygon pairs with respective minima three and four, and prove that the two counts agree whenever the Jordan minimum is at most two. Hence the least count at which a strict separation occurs is three. For each integer $M\ge2$ the same construction yields unrestricted minima three and four, but prescribed-motion minima three and $M+2$ with a fixed set of three rotations. Separately, we construct equal-area simple orthogonal polygons with respective minima five and between six and twenty-seven, also in the translation-only model. The first construction uses a circular sector exchange, exact forcing by remote square markers, and an angular folding invariant. The second uses an explicit arithmetic conjugacy of four-interval exchanges and finite synchronization of polygonal edges in a rational tensor invariant. Both obstructions allow arbitrary changes to the shapes and contacts of competing pieces. No rectifiability or null-boundary-area hypothesis on Jordan pieces is used.

## 1. Definitions and statements

A Jordan disk is the closed bounded region enclosed by a Jordan curve. A polygon is a Jordan disk with finite polygonal boundary. All interiors are ambient planar interiors. A dissection of $P$ into $Q$ consists of finitely many Jordan disks $X_i$ and Euclidean isometries $g_i$ with
$$
 P=\bigcup_i X_i,\qquad Q=\bigcup_i g_iX_i,
$$
and pairwise disjoint interiors in each placement. Isometries may reverse orientation. The minimum count is $d_J(P,Q)$, or $d_{\rm poly}(P,Q)$ when the pieces are polygons. With a prescribed finite list $G$ of motions, use $d_J^G,d_{\rm poly}^G$, allowing repetitions and assigning infinity if there is no finite witness. Always $d_J\le d_{\rm poly}$, and the unrestricted minima are no greater than their respective restricted minima. Jordan boundaries need not have zero area, finite length, or any differentiability.

**Theorem A.** There exist equal-area simple polygons $P,Q$ with $d_J(P,Q)=3$ and $d_{\rm poly}(P,Q)=4$. For every pair of simple polygons with $d_J\le2$, the minima agree. Thus the least Jordan minimum of a strict gap is three.

**Theorem B (orthogonal parents and translations).** There exist equal-area simple orthogonal polygons $S,T$ such that
$
 d_J(S,T)=5<d_{\rm poly}(S,T)\le27.
$
Moreover, with every individual motion restricted to a translation, the same parents have Jordan minimum five and polygonal minimum between six and twenty-seven.

**Theorem C.** There is a fixed set $G$ of three rotations (including the identity) such that for every integer $M\ge2$ some equal-area simple polygons $P_M,Q_M$ satisfy
$$
 (d_J^G,d_{\rm poly}^G)=(3,M+2),\qquad (d_J,d_{\rm poly})=(3,4).
$$
In particular the unbounded difference and ratio asserted here concern the prescribed-motion model only.

Theorem A and Theorem C are proved together in Sections 2–5; the universal two-piece assertion is proved in Section 6. Sections 7–11 prove Theorem B independently using a different construction, based on a conjugate pair of four-interval exchanges and a rational tensor obstruction. All special lemmas needed for these results are given here. In particular the proof of the least-count result does not rely on the IET construction.

The problem of whether polygonal cuts always attain the same minima as arbitrary simple cuts was explicitly raised by Sloane and Theobald (2023, Section 13); their Figure 57 is a candidate three-piece example attributed to David desJardins, not a proof of an unrestricted polygonal lower bound. Their examples involving holes or excluding turnovers concern different models. Demaine, Kamata and Uehara (ITCS 2026, Section 6) separately ask about allowing curved pieces and allowing turnovers for the equilateral triangle and square. Our nonconvex examples are different and do not settle that regular-polygon question. No priority claim beyond these inspected sources is needed for the mathematical results below. We use the Jordan–Schoenflies theorem in its usual planar form: every Jordan curve is carried to a circle by a plane homeomorphism; on the sphere both complementary closed regions are disks. In particular Jordan disks are regular closed, and their boundaries are closed nowhere dense. We also use elementary planar graph counting and the topological winding number (not an integral over a rectifiable curve).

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

## Orthogonal and translation-only strengthening

We now prove Theorem B by a separate construction. Notation in Sections 7–11 is local to this construction; the notation $F$ for the tensor expression below is distinct from the folding operator of Section 2. Neither Lemma 1 nor Lemma 2 is needed for this part. The dynamical existence needed here is proved from explicit first-return matrices rather than assumed from a generic non-unique-ergodicity theorem.

## 7. Arithmetic conjugacy of four-interval exchanges

For a positive column vector $l\in\mathbb R^4$, let $J_l$ be the exchange of the four consecutive half-open intervals of lengths $l_1,l_2,l_3,l_4$ in source order $1,2,3,4$ into target order $4,2,1,3$. Each branch is a translation, with displacement vector $\Omega l$, where
$$
 \Omega=\begin{pmatrix}
 0&1&0&1\\
 -1&0&0&1\\
 0&0&0&1\\
 -1&-1&-1&0
 \end{pmatrix}.
$$
In particular $\Omega$ is skew-symmetric and $\det\Omega=1$.

**Lemma 3 (arithmetic conjugacy).** There exist positive vectors $w,b\in\mathbb R^4$ of coordinate sum one and an increasing homeomorphism $h:[0,1]\to[0,1]$ with the following properties:
1. $h$ maps the four source intervals for $J_w$ onto their corresponding intervals for $J_b$ and conjugates $J_w$ to $J_b$ on $[0,1)$.
2. Each of the two lists of four coordinates is linearly independent over $\mathbb Q$.
3. If $q,q'\in\mathbb Q^4$ are linearly independent, then
$$
 (q^{\mathsf T}w)(q'^{\mathsf T}b)-(q'^{\mathsf T}w)(q^{\mathsf T}b)\ne0.
 \tag{9}
$$
4. $w^{\mathsf T}\Omega b=0$.

### 7.1. A finite first-return calculation

For integers $m,n\geq2$ put
$$
 A(m,n)=\begin{pmatrix}
 0&0&1&1\\
 m-1&m&0&0\\
 n&n&n-1&n\\
 1&1&1&1
 \end{pmatrix}.
 \tag{10}
$$
These are the Keane-type matrices. We establish the exact induction needed here rather than invoking an existence theorem for a generic non-uniquely ergodic exchange.

Let $u$ be any positive vector, $U=\sum_j u_j$, $p=u_1+u_2$, and $l=A(m,n)u$. Thus
$$
 l_1=u_3+u_4,\quad l_2=(m-1)p+u_2,\quad
 l_3=nU-u_3,\quad l_4=U.
$$
The first return of $J_l$ to its fourth source interval, written in the coordinate $z$ measured from that interval's left endpoint, is as follows. Work on the open branch intervals first. The initial visit to interval 4 sends $z$ to the point $z$ in the original global coordinate. The translations on labels 1, 2 and 3 are respectively $U+l_2$, $p$, and $U$.

If $0<z<l_1$, the next visit is to interval 1, and then to interval 3 at offset $z+p$ from its left endpoint. Repeatedly adding $U$ gives the first entry into interval 4 after $n$ visits to interval 3 for $z<u_4$, or $n-1$ visits for $z>u_4$. If $z=l_1+r$, $0<r<p$, the next visit is to interval 2. Repeatedly adding $p$ gives $m$ visits to interval 2 for $r<u_2$ and $m-1$ for $r>u_2$. The first offset in interval 3 is respectively $r+u_1$ or $r-u_2$, and there are $n$ visits to interval 3 in both cases. These offsets lie strictly between the required interval boundaries until the indicated return, as follows from $l_3=nU-u_3$ and $u_j>0$.

The resulting table records the open branch, its label, the chronological itinerary before return (exponents denote repetition), and the returned coordinate in interval 4:
 
| Branch | Label | Itinerary | Returned coordinate |
|---|---:|---|---|
| $0<z<u_4$ | 4 | $4,1,3^n$ | $z+U-u_4$ |
| $u_4<z<l_1$ | 3 | $4,1,3^{n-1}$ | $z-u_4$ |
| $0<r<u_2$ | 2 | $4,2^m,3^n$ | $r+u_1+u_3$ |
| $u_2<r<p$ | 1 | $4,2^{m-1},3^n$ | $r-u_2+u_3$ |

The source order of the four branches in the $z$ coordinate is $4,3,2,1$, and the target order is $3,1,2,4$. Reversing the coordinate on the return interval gives source order $1,2,3,4$ and target order $4,2,1,3$, with length vector $u$. The visit-count columns of this return are exactly (10). Reversal is only a change of coordinate on an induced interval; no reversal is introduced in the original exchange.

We use open intervals in this calculation and in the tower argument below. All branch identities needed at endpoints will be obtained by continuity on each closed branch, not by identifying the right-continuous convention with its reversed version.

Direct multiplication also gives
$$
 \det A(m,n)=1,\qquad A(m,n)^{\mathsf T}\Omega A(m,n)=-\Omega.
 \tag{11}
$$
Every column sum is at least two. Any product of two such matrices is strictly positive: rows 3 and 4 of each matrix are positive, row 1 uses rows 3 and 4 of the next matrix, and row 2 uses its rows 1 and 2 with positive coefficients, whose combined support is all four columns.

### 7.2. Selecting a sequence of matrices with simultaneous avoidance

Write $f_j$ for the $j$th coordinate unit column, $P_0=I$, and
$$
 P_k=A(m_1,n_1)\cdots A(m_k,n_k),\qquad
 x_{k,j}=\frac{P_kf_j}{\lVert P_kf_j\rVert_1}.
$$
We track the ordered pair $(x_{k,3},x_{k,2})$, with the sum of the two $\ell^1$ distances as its metric. Our aim is to obtain limits $(w,b)$ that avoid every nonzero rational linear functional in either coordinate and every determinant in (9).

First we give finite certificates that the requisite avoidance polynomials are nonzero after *any* prefix $P$. Let $Q=A(m,n)A(m',n')$. The evaluated columns $Qf_2$ at the tuples
$$
 (2,2,2,2),\ (2,2,2,3),\ (2,2,3,2),\ (3,2,2,2)
$$
are $(3,4,8,5)^{\mathsf T},(4,4,9,6)^{\mathsf T},(3,6,10,6)^{\mathsf T},(3,6,8,5)^{\mathsf T}$. Their determinant as columns is $-2$. The evaluated columns $Qf_3$ at
$$
 (2,2,2,2),\ (2,2,2,3),\ (2,3,2,2),\ (3,2,2,2)
$$
are $(2,1,5,3)^{\mathsf T},(3,1,6,4)^{\mathsf T},(2,1,8,3)^{\mathsf T},(2,2,5,3)^{\mathsf T}$, with determinant $3$. Hence both sets of evaluated columns span $\mathbb Q^4$.

Use wedge coordinates in order $12,13,14,23,24,34$, so $v\wedge v'$ has coordinates $v_i v'_j-v_j v'_i$. By (11) every $Qf_2\wedge Qf_3$ lies in the hyperplane
$$
 H_0:\quad X_{12}+X_{14}+X_{24}+X_{34}=0,
$$
since $f_2^{\mathsf T}\Omega f_3=0$. The following five evaluations span that hyperplane:
 
| $(m,n,m',n')$ | $12$ | $13$ | $14$ | $23$ | $24$ | $34$ |
|---|---:|---:|---:|---:|---:|---:|
| $(2,2,2,2)$ | -5 | -1 | -1 | 12 | 7 | -1 |
| $(2,2,2,3)$ | -8 | -3 | -2 | 15 | 10 | 0 |
| $(2,2,3,2)$ | -9 | -5 | -3 | 20 | 12 | 0 |
| $(2,2,3,3)$ | -14 | -9 | -5 | 25 | 17 | 2 |
| $(2,3,2,2)$ | -5 | -2 | -1 | 19 | 7 | -1 |

The determinant of the first five coordinates of these five rows is $-6$. All entries and determinants in the certificates follow by multiplying the displayed integer matrices; no limiting parameter is involved.

For a fixed prefix $P$, invertible by (11), the polynomial $q^{\mathsf T}PQf_j$ is therefore nonzero for $q\in\mathbb Q^4\setminus\{0\}$ and $j=2,3$. For independent $q,q'\in\mathbb Q^4$, the polynomial
$$
 (q^{\mathsf T}PQf_3)(q'^{\mathsf T}PQf_2)
 -(q'^{\mathsf T}PQf_3)(q^{\mathsf T}PQf_2)
 \tag{12}
$$
is also nonzero. Otherwise the alternating form
$$
 (v,v')\longmapsto
 (q^{\mathsf T}Pv)(q'^{\mathsf T}Pv')
 -(q'^{\mathsf T}Pv)(q^{\mathsf T}Pv')
$$
would annihilate all the displayed wedges, hence the whole hyperplane $H_0$. It would be a multiple of the alternating form with matrix $\Omega$. But it is a nonzero form of rank two (the two functionals are independent), whereas every nonzero multiple of $\Omega$ has rank four. This is impossible. Interchanging $f_2,f_3$ only changes the sign. Normalization multiplies these evaluated linear forms and determinants by nonzero scalar factors.

Next we show that the parameters realizing nonvanishing can be chosen with arbitrarily small motion of both tracked normalized columns. For a fixed prefix with nonnegative columns $c_j=Pf_j$ of positive norm,
$$
 PA(m,n)f_3=c_1+(n-1)c_3+c_4,\qquad
 PA(m,n)f_2=mc_2+nc_3+c_4.
$$
As $n$ increases, the first normalized column tends to the old normalized third column. For each sufficiently large fixed $n$, as $m$ increases, the second tends to the old normalized second column. Thus for any tolerance $\delta>0$, every sufficiently large integer $n$ admits every sufficiently large integer $m$ with joint movement less than $\delta$. We can additionally require $n\geq10$, $n\geq 2m_{\rm previous}$ if there is a previous matrix, and $m\geq 3(n+1)$; none obstructs these successive choices. Repeat after the first new matrix, using a tolerance half as large at each of the two steps.

The resulting allowed four-tuples (for a fixed prefix and fixed positive budget for the two steps) cannot all be zeros of a nonzero polynomial. Indeed, for every sufficiently large first $n$, every sufficiently large first $m$ is allowed; for each such pair, every sufficiently large second $n'$ and then every sufficiently large second $m'$ is allowed. A polynomial vanishing at every such tuple must first be identically zero in $m'$ for the fixed preceding variables, then identically zero in $n'$, then in $m$, then in $n$, by the univariate finite-root property. This proves the required polynomial avoidance with an arbitrary positive movement budget, even with the additional growth inequalities. The small evaluation tuples used for the certificates need not themselves satisfy those inequalities.

Enumerate the countable family consisting of
- $q^{\mathsf T}w\ne0$ and $q^{\mathsf T}b\ne0$ for all nonzero integer $q$;
- (9) for all independent integer pairs $q,q'$.

Clearing denominators suffices for rational vectors. At stage $s\geq1$, append two matrices, using the preceding polynomial argument to make the $s$th condition nonzero at the normalized pair at the end of the stage. Require the sum of joint movements at the two steps to be less than
$$
 \delta_s=2^{-s-3}\min(1,\eta_1,\ldots,\eta_{s-1}),
 \tag{13}
$$
where the minimum at $s=1$ is 1. After stage $s$, choose a positive $\eta_s\leq1$ such that all the first $s$ conditions stay nonzero in the closed joint ball of radius $\eta_s$ about the current pair. Such a radius exists: inductively the previously imposed conditions are still nonzero, since for each earlier stage $i$ the sum of subsequent movements up to this stage is bounded by $\sum_{t>i}\delta_t<\eta_i$; the new condition was made nonzero by construction. Continuity of finitely many polynomials then gives the radius.

The sum of (13) over all $s$ is at most $1/8$. Consequently both normalized column sequences, including odd prefixes, converge. The limit pair $(w,b)$ remains distinct, since at the start the distance between $f_3$ and $f_2$ is 2 and the sum of their movements is at most $1/8$. For every stage $i$, the limiting pair has distance less than $\eta_i$ from the pair at that stage, so every enumerated condition holds at the limit. In particular no conclusion is inferred merely from nonvanishing at finite prefixes.

For any fixed $k$, both limits lie in the closed normalized cone generated by the columns of $P_k$: all later normalized columns lie there. Using the cone for $P_{k+2}$ and the strict positivity of its last two factors shows that $P_k^{-1}w$ and $P_k^{-1}b$ have all coordinates strictly positive, not just nonnegative. To see this, write either limit as $P_{k+2}u$ with $u\geq0$, $u\ne0$; multiplication by the positive two-factor matrix gives the claim. With $k=0$ this proves positivity of $w,b$; their coordinate sums are one by normalization. Finally
$$
 (P_kf_3)^{\mathsf T}\Omega(P_kf_2)
 =(-1)^k f_3^{\mathsf T}\Omega f_2=0
$$
by (11), so $w^{\mathsf T}\Omega b=0$ by passage to the limit. This completes the arithmetic part of Lemma 3.

### 7.3. Realizing both limits and constructing the conjugacy

We justify the full interval geometry of the nested induction, including why the same matrix sequence gives a compatible increasing conjugacy. Let $l$ denote either $w$ or $b$. Set $u^{(k)}=P_k^{-1}l>0$. The relation $u^{(k)}=A(m_{k+1},n_{k+1})u^{(k+1)}$ permits the exact first-return calculation of Section 7.1 at every stage.

At stage zero the base is the whole interval, the four base branches are its source intervals, and the return time is one. Inductively select the fourth source interval of the induced exchange as the next base, reversing the induced coordinate as above. Denote the physical base interval by $B_k(l)$ (we use its closure when discussing endpoints). The first-return towers over the four open branches in $B_k(l)$ consist of the successive original-exchange images of each branch up to, but not including, its return. Each floor is an open interval, mapped by a translation along its specified original itinerary. This follows by induction: the next induced itinerary is the one in the table, and each visit to a stage-$k$ branch is replaced by its entire stage-$k$ itinerary. An original return to the smaller base must first be a return to the larger base. Thus the new return times and visits are exactly obtained by concatenation, with no hidden intervening visits. Statements here concern branch interiors; the finitely many cut endpoints at any stage need not obey a reflected half-open convention.

The original visit-count matrix at stage $k$ is $P_k$ by multiplication of the visit counts in (10); the height of tower $j$ is consequently $H_{k,j}=\lVert P_kf_j\rVert_1$. All its floors have length $u^{(k)}_j$. The open floors of all towers are pairwise disjoint: if two forward images of base branches before their first returns meet, invertibility of the original exchange either identifies the base point and time or produces an intervening return to the base. More explicitly, if $J_l^a(x)=J_l^{a'}(x')$ with both $x,x'$ in base branches, and $a>a'$, then $J_l^{a-a'}(x)=x'$ in the base before its prescribed return, a contradiction; if $a=a'$ the branch interiors are disjoint. The sum of their lengths is
$$
 \sum_j H_{k,j}u^{(k)}_j
 =\mathbf 1^{\mathsf T}P_k u^{(k)}=\mathbf 1^{\mathsf T}l=1.
$$
Hence their closures cover $[0,1]$ and the intervals form a finite partition up to endpoints. Each finer tower floor lies in a previous tower floor, by the itinerary concatenation above. The stage-zero partition is included in this refinement. The base is itself the union of the four bottom floor closures.

Each stage has the same ordered labelled floors for both length systems. To prove this, fix a finite prefix of length $k$ and allow the terminal positive vector $u$ to vary, using $l=P_ku$ (or its normalization). The itinerary concatenation and the reversals of the coordinate are independent of $u$. Every floor endpoint is continuous in $u$; for unnormalized $l$ it is a linear combination of entries of $u$, obtained from interval endpoints by the fixed translations and coordinate reversals. All floor lengths stay positive and the floors are disjoint as just shown. The order of their midpoints cannot change on the connected positive cone (nor on its normalized section): a change would force coincident midpoints of two disjoint open floors. This proves the order assertion. Refinement inclusions, which are specified by concatenation of itineraries, also agree. In particular the correspondences between old endpoints remain unchanged at each refinement.

Since every column sum of $A$ is at least two, $\min_j H_{k,j}\geq 2^k$. Each floor has length at most $2^{-k}$, and
$$
 |B_k(l)|=\sum_j u^{(k)}_j\leq 2^{-k}.
$$
Let $h_k$ be the increasing piecewise affine homeomorphism that matches the ordered floor endpoints for $w$ to those for $b$. For any $k'\geq k$, $h_{k'}$ and $h_k$ agree on the stage-$k$ endpoints and send each stage-$k$ floor closure into the corresponding floor closure. Hence $\lVert h_{k'}-h_k\rVert_\infty\leq2^{-k}$. Their uniform limit $h$ is continuous and increasing in the weak sense. It is strictly increasing: for $x<y$, choose two distinct stage-$k$ endpoints strictly between them (possible by the mesh bound); their distinct ordered images are fixed by all later maps. Since $h(0)=0$ and $h(1)=1$, $h$ is a homeomorphism. It matches the original source cuts because the partitions refine stage zero.

Take $x$ outside the countable union of all stage floor endpoints for $w$. It lies in an open original branch, and $h_k(x)$ and $h(x)$ are in its corresponding open branch for $b$. For each $k$, if the floor of $x$ is not its tower's top floor, both exchanges send the corresponding floors to their respective next floors by translations. The affine floor maps therefore give $h_k(J_w x)=J_b(h_k(x))$ exactly. If it is a top floor, both $h_k(J_w x)$ and $J_b(h_k(x))$ are in $B_k(b)$: the first returns to the base for $w$ and $h_k$ maps the base onto the corresponding base. Their distance is at most $2^{-k}$. Passing to the limit, using continuity of $J_b$ within the branch containing $h(x)$, proves the conjugacy on this dense set.

In particular, writing $d=\Omega w$ and $e=\Omega b$, for every closed source interval $I_j=[s_{j-1},s_j]$, where $s_j=\sum_{a\leq j}w_a$, continuity of $h$ and density give the branch identity
$$
 h(x+d_j)=h(x)+e_j\qquad (x\in I_j).
 \tag{14}
$$
Here $x+d_j$ at a right endpoint is the endpoint of that branch's target interval, not the next branch's image. Taking the right-continuous branch at each cut proves the asserted conjugacy on $[0,1)$. This proves Lemma 3. $\square$

In measure language, Lebesgue probability on $[0,1)$ and its pushforward by $h^{-1}$ are two distinct invariant probabilities for $J_w$, since $J_b$ is Lebesgue preserving. They are nonatomic and of full support; their masses on the four source intervals are $w$ and $b$. We do not need either measure to be ergodic, or an additional minimality theorem.

## 8. The five-piece realization

Use Lemma 3, and write $d_0=e_0=0$, $v_j=(d_j,e_j)$ for $0\leq j\leq4$, and $Y(x)=1+h(x)$. Put
$$
 S_0=[0,1]\times[0,4],\qquad
 T_0=\bigcup_{j=1}^4 (I_j+d_j)\times[0,4+e_j].
 \tag{15}
$$
Here the four closed target intervals $I_j+d_j$ have disjoint interiors and cover $[0,1]$. Their order is $4,2,1,3$. All $|e_j|<1$ by positivity and normalization of $b$, so the heights are strictly between 3 and 5. The positive-height histogram is a simple orthogonal polygon: successive columns meet along the nondegenerate common portion of a vertical side, and the outer boundary is the bottom segment, two outer sides and the horizontal top steps joined by the vertical height changes (omit zero-length changes).

Define the five source disks
$$
 \begin{aligned}
 C_0&=\{(x,y):0\leq x\leq1,\ 0\leq y\leq Y(x)\},\\
 C_j&=\{(x,y):x\in I_j,\ Y(x)\leq y\leq4\},
       \qquad 1\leq j\leq4.
 \end{aligned}
$$
They are Jordan disks: a region over a closed interval between continuous lower and upper graphs with strictly positive gap is homeomorphic to a rectangle by affine interpolation in the vertical coordinate. The graph $Y$ is continuous and $1\leq Y\leq2$. The five disks cover $S_0$ exactly, with disjoint interiors. By (14), the translate $C_j+v_j$ is precisely the region over $I_j+d_j$ between $Y(x)$ and $4+e_j$. Thus $C_0$ and the four translated caps cover $T_0$ exactly, including all the closed vertical edges at cuts, with disjoint interiors. The equal area is obtained directly from the polygonal parents:
$$
 |T_0|=4+\sum_j w_je_j
      =4+w^{\mathsf T}\Omega b=4=|S_0|.
 \tag{16}
$$
In particular no assertion about the areas of boundaries of arbitrary Jordan witnesses enters (16).

Let $\Lambda=\sum_{j=1}^4\mathbb Z v_j$. Unimodularity of $\Omega$ gives
$$
 \Lambda=\{(q^{\mathsf T}w,q^{\mathsf T}b):q\in\mathbb Z^4\}.
 \tag{17}
$$
The map in (17) is injective since the coordinates of $w$ are rationally independent. We call a subgroup of $\mathbb R^2$ line-simple if its intersection with each one-dimensional real linear subspace is discrete in that subspace. By (9), preimages of elements on any one such line have rational span of dimension at most one. If nonzero, that span is a rational line generated by a primitive integer vector, and its intersection with $\mathbb Z^4$ is cyclic (the primitive vector has relatively prime coordinates). Its image, and hence the actual intersection with the real line, is discrete. This proves that $\Lambda$ is line-simple; no claim that it is discrete in the plane is needed.

Also the five horizontal displacements $d_0,\ldots,d_4$ are distinct, since the four rows of $\Omega$ and the zero row are distinct integer vectors and $w$ is rationally independent.

## 9. Tensor area and finite straight-edge synchronization

All tensor products below are over $\mathbb Q$. For a finite oriented polygonal boundary list $p_i=(x_i,y_i)$, with indices cyclic, put
$$
 F(p)=\frac12\sum_i(x_i\otimes y_{i+1}-x_{i+1}\otimes y_i)
       \quad\in\mathbb R\otimes_{\mathbb Q}\mathbb R.
 \tag{18}
$$
Translation leaves (18) unchanged: all terms added by the translating coordinates telescope. Reversing the orientation negates it. Inserting a subdivision point on a horizontal or vertical edge does not change (18), by bilinearity and the common coordinate. Inserting an oblique subdivision point is not claimed to preserve it.

For a simple orthogonal polygon $R$ write $D(R)=F(\partial R)$ with counterclockwise orientation; the axis-edge subdivision property makes this unambiguous. For a rectangle of width $a$ and height $b$ it is $a\otimes b$ by (18) and translation. It is additive for finite orthogonal polygon dissections without moving the pieces: split all edges at physical intersection endpoints and cancel each oppositely oriented internal edge segment. Only parent boundary segments remain, and subdivisions on them do not change (18).

**Lemma 4 (synchronization).** Suppose $S,T$ are simple orthogonal polygons and $P_i$, $P_i+t_i$ form an exact finite polygonal Jordan dissection with disjoint interiors in each placement. If all $t_i$ belong to a line-simple subgroup $\Gamma$ of $\mathbb R^2$, then $D(S)=D(T)$.

*Proof.* Use source coordinates for every intrinsic polygon edge of the $P_i$. Keep the finitely many closed edge segments, with their labels; collinear consecutive edges may be kept separately. Consider both physical placements. Take as finite seeds the coordinates of all intrinsic vertices, all vertices of the two parents, all isolated edge intersection points and endpoints of overlapping edge intervals in the two placements, considering parent edges as well as piece edges. For intersection points it suffices to take their physical coordinates: pulling back a target point by $t_i$ changes it only by an element of $\Gamma$. Let $Z$ be the union of the translates of all these seeds by $\Gamma$.

On every intrinsic oblique edge $L$ mark all points of $L\cap Z$. There are finitely many: for any one seed coset, two intersection points on $L$ differ by an element of $\Gamma$ on the real direction line of $L$. The intersection of $\Gamma$ with that line is a discrete subgroup, so a bounded segment meets the coset only finitely often. There are only finitely many seeds and edges. The marked points include the endpoints. These marks give a single intrinsic subdivision for every oblique edge, used in both placements.

If two physical oblique edges overlap along an interval, its endpoints are marked. Any mark of one edge lying on the other edge is a mark of the other as well: in the source both intrinsic coordinates coincide, and in the target their difference is $t_i-t_{i'}\in\Gamma$; $Z$ is invariant under these translations. Thus on an overlap the two subdivisions agree exactly, including all inserted points, rather than merely the original intersection endpoints. In each placement separately refine the horizontal and vertical edges wherever needed at physical intersections and overlaps, with no requirement to synchronize their subdivisions. The oblique edges already include all intersection seeds, so no further oblique subdivision is required.

For clarity, the finite cancellation used here follows from the local structure of polygonal Jordan disks. Away from the finitely many vertices and subdivision endpoints, each physical open edge segment has a neighborhood in which each incident polygon lies on precisely one side of that edge, and no other edge crosses it. At most one incident polygon occupies each side, by disjoint interiors; if the segment lies inside the parent, the cover forces a polygon on both sides. If it is on the parent boundary, precisely the interior side is occupied. Consequently the boundary lists of the pieces, all counterclockwise, cancel along each interior elementary segment in opposite directions and give the subdivided counterclockwise parent boundary along exterior segments. All exterior segments are axis-parallel. This argument also covers nonconvex polygonal pieces and contacts consisting of isolated points, which contribute no edge.

Evaluate (18) on each piece with the common oblique subdivisions. Its value in the two placements is the same by translation and invariance under the separately chosen axis subdivisions. Adding the values gives $D(S)$ and $D(T)$ respectively by the preceding segment cancellation. This proves the lemma. $\square$

For (15), orthogonal additivity gives
$$
 D(T_0)-D(S_0)=\sum_{j=1}^4 w_j\otimes e_j\ne0.
 \tag{19}
$$
Indeed the $w_j$ are rationally independent, so each coordinate functional on their rational span extends to a rational-linear functional on $\mathbb R$ (extend a vector-space basis). Applying the $j$th such functional to the first tensor factor of a zero sum would give $e_j=0$ for all $j$. But $e=\Omega b\ne0$. This is a genuine tensor obstruction, despite the ordinary real area difference being zero.

For any $\varepsilon>0$, apply $(x,y)\mapsto(x,\varepsilon y)$ to the two parents and the five disks of Section 8. Denote the scaled parents by $S_\varepsilon,T_\varepsilon$, and the scaled motions by
$$
 t_j=(d_j,\varepsilon e_j),\qquad 0\leq j\leq4.
$$
This nonsingular linear map preserves the Jordan-disk and covering properties; it conjugates translations to translations. Their group $\Lambda_\varepsilon$ is line-simple since inverse images of direction lines under the scaling are direction lines, with discreteness preserved. The ordinary area of each scaled parent is $4\varepsilon$, and
$$
 D(T_\varepsilon)-D(S_\varepsilon)
 =\sum_j w_j\otimes(\varepsilon e_j)\ne0.
 \tag{20}
$$
Multiplication by $\varepsilon$ on the second factor is an invertible $\mathbb Q$-linear map, justifying the last inequality. This scaling is performed before the marker construction; no claim that anisotropic scaling preserves arbitrary isometries is required.

## 10. Forcing the motions by fifteen square appendages

We now modify the scaled parents so that any witness with at most five pieces must use precisely $t_0,\ldots,t_4$ as its translations, regardless of its initially allowed rotations or reflections.

### 10.1. Choice of centers and strict margins

There are fifteen labels $\alpha=(i,a)$, where $0\leq i\leq4$ and $1\leq a\leq3$. Write $i(\alpha)$ for the group of a label. Choose source centers $p_\alpha=(X_\alpha,Y_\alpha)$ in the following open rectangles: for $i\geq1$, $X_\alpha\in\operatorname{int} I_i$ and $2<Y_\alpha<3$; for $i=0$, $0<X_\alpha<1$ and $-3<Y_\alpha<-2$. Put
$$
 q_\alpha^0=p_\alpha+(d_i,0),\qquad
 q_\alpha^\varepsilon=p_\alpha+t_i.
$$
The superscript zero is only a limiting center configuration, not a dissection.

Require these finite conditions:
 
(G1) The $X_\alpha$ are pairwise distinct, as are the $X_\alpha+d_{i(\alpha)}$. The three $p_\alpha$ in each group are noncollinear.

(G2) For distinct $\alpha,\beta$ and distinct $\gamma,\delta$, the equality
$$
 |p_\alpha-p_\beta|=|q_\gamma^0-q_\delta^0|
$$
is permitted only when $\{\alpha,\beta\}=\{\gamma,\delta\}$ and the two labels belong to the same group.

(G3) For every $\alpha$ in group $i$, every $j\ne i$, and every $\beta$ in group $l$,
$$
 X_\alpha+d_j\ne X_\beta+d_l,\qquad
 X_\alpha+d_i-d_j\ne X_\beta.
$$

All conditions can be satisfied simultaneously. Regard the thirty center coordinates as independent variables in the nonempty product of the indicated open rectangles. Each forbidden equality, using squared distances in (G2), defines the zero set of a nonzero real polynomial. For different unordered pairs in (G2), a variable of a label present in only one pair has a nonzero quadratic coefficient in the difference. For the same unordered pair in distinct groups the squared-distance difference has a nonzero linear coefficient because their $d_i$ are distinct. The equalities in (G3) involve independent variables when the labels differ; when the labels coincide, their difference is the nonzero constant $\pm(d_j-d_i)$. The polynomials for (G1) are also nonzero, by independence of the center variables (the noncollinearity determinant is not identically zero). A nonzero real polynomial cannot vanish on an open box, by induction on the number of variables and the univariate finite-root property. A finite union of such zero sets has empty interior, for example by taking the product of their nonzero defining polynomials. Fix centers in the complement.

In particular all required horizontal gaps and forbidden distance differences have a positive minimum over their respective finite sets. The distances of each center's $x$ coordinate from the endpoints of its required source and target strips are positive. These facts allow the strict small-scale choices below.

### 10.2. Nearness of an isometry matching a triple

Let $r>0$ and let $K_\alpha$ be the closed axis-parallel square of half-side $r$ centered at $p_\alpha$, with corresponding target square $K'_\alpha=K_\alpha+t_i$. Say that an isometry $g$ matches $\alpha$ to $\beta$ when $g(K_\alpha)\cap K'_\beta\ne\varnothing$.

If $g(x)=Ax+c$ matches each of the three labels in group $i$ to its corresponding target label, then
$$
 |g(p_{i,a})-(p_{i,a}+t_i)|\leq 2\sqrt2\,r,\qquad a=1,2,3.
 \tag{21}
$$
This follows by taking an intersection point and using the circumradius $\sqrt2\,r$ of each square. Subtract (21) for $a=1$ from those for $a=2,3$. The norm of $(A-I)(p_{i,a}-p_{i,1})$ is at most $4\sqrt2\,r$. Since those two fixed difference vectors form a basis, $\lVert A-I\rVert\leq Cr$ for some constant independent of $r,\varepsilon,g$ (operator norm). From (21) at $a=1$ and this norm bound we also get
$$
 |g(x)-(x+t_i)|\leq Cr,\qquad
 |g^{-1}(y)-(y-t_i)|\leq Cr
 \tag{22}
$$
on a fixed bounded region containing all source and target squares, for $0<r\leq1/4$ and $0\leq\varepsilon\leq1/10$. To get the second inequality apply the first at $y-t_i$ and use that $g$ is an isometry. Choose the bounded region for the first estimate large enough to include those points, and increase $C$ to work for all five triples. This uses no restriction on the orthogonal matrix $A$.

### 10.3. Positive sizes and the augmented Jordan witnesses

Choose $r>0$ sufficiently small, independently of $\varepsilon$, to satisfy all of the following:
- $r<1/4$, $(C+\sqrt2)r<1/4$, and $Cr<1/4$;
- all source horizontal footprints $[X_\alpha-r,X_\alpha+r]$ are disjoint, and all target horizontal footprints $[X_\alpha+d_i-r,X_\alpha+d_i+r]$ are disjoint; each lies strictly inside its required strip;
- the distances between distinct centers in each configuration at $\varepsilon=0$ exceed $8\sqrt2\,r$, and the forbidden distance differences in (G2) exceed $8\sqrt2\,r$ in absolute value;
- a horizontal interval of radius $(C+\sqrt2)r$ about the correct target center coordinate $X_\alpha+d_i$ misses every other target footprint, and the corresponding interval about $X_\alpha$ misses every other source footprint;
- for $j\ne i$, horizontal intervals of radius $(C+\sqrt2)r$ about $X_\alpha+d_j$ and $X_\alpha+d_i-d_j$ miss all target footprints and all source footprints, respectively.

These are finitely many strict inequalities with positive limiting gaps by (G1)–(G3); their existence follows by decreasing $r$. Next take $0<\varepsilon<1/10$ sufficiently small that the distinct-center distances in the target and the forbidden source/target distance differences still exceed $4\sqrt2\,r$ (continuity of the finite comparisons). In addition take $4\varepsilon<4r^2/10$. All horizontal conditions are independent of $\varepsilon$. The two base polygons lie in $0\leq y\leq5\varepsilon$. Every ball of radius $(C+\sqrt2)r$ centered at any of
$$
 p_\alpha+t_i,\quad p_\alpha,\quad
 p_\alpha+t_j,\quad p_\alpha+t_i-t_j
$$
lies outside this height range, since $|Y_\alpha|>2$, $|e_j|\leq1$, $2\varepsilon<1/5$, and the radius is less than $1/4$. These are exactly the neighborhoods needed for correct- and wrong-motion exclusions.

Let $a_0$ be a positive common stem half-width smaller than $r$. For a label of group $i\geq1$, attach a vertical closed rectangle centered horizontally at $X_\alpha$, from $y=4\varepsilon$ to $y=Y_\alpha-r$, of width $2a_0$. For group 0 attach the analogous rectangle from $y=Y_\alpha+r$ to $y=0$. Denote by $E_\alpha$ the union of that stem and its square, and by $E'_\alpha=E_\alpha+t_i$ the translated appendage. All stems have strictly positive length, bounded by 4, so take $a_0$ sufficiently small that their total area is less than $4r^2/10$.

The entire appendage lies in the horizontal footprint of its square. In the source it meets the base only in the width-$2a_0$ attachment segment on its original owner's top edge (or bottom edge for group 0). In the target it meets the base at the corresponding translated segment: for $i\geq1$ the segment lies on the top edge of the target cap of height $\varepsilon(4+e_i)$, at $x$ strictly inside its column; for group 0 the lower edge is unchanged. Distinct appendages are disjoint in each placement by their disjoint footprints.

We recall a simple gluing fact: two embedded closed disks meeting exactly in a nondegenerate proper closed boundary arc of each, and nowhere else, have union an embedded closed disk. Indeed parameterize each by a closed half-disk with the common diameter mapping homeomorphically onto the identified arc by the same parametrization. Such parameterizations exist by mapping their boundary circles first (a prescribed boundary homeomorphism of a disk extends radially after identifying it with the unit disk). The two maps glue to a continuous bijection from the closed unit disk to the union; compactness and the Hausdorff property make it a homeomorphism. Their other boundary arcs form the new Jordan boundary. In the polygonal situation the new boundary is polygonal, and orthogonal if the original boundaries were orthogonal. This also proves the fact when the joining arc is a proper subsegment of an edge.

In particular each square plus its positive-width stem is a simple orthogonal polygon by gluing. Define
$$
 S=S_\varepsilon\cup\bigcup_\alpha E_\alpha,\qquad
 T=T_\varepsilon\cup\bigcup_\alpha E'_\alpha.
 \tag{23}
$$
Repeated gluing along the disjoint attachment segments shows that both are simple orthogonal polygons. Similarly glue the three corresponding appendages to each scaled original owner of Section 8; the result is a Jordan disk. The five new disks are sent by $t_i$ to the five corresponding augmented target disks. Both covers are exact, as the added sets occur precisely in their indicated groups. Their interiors are disjoint: the constituent disks and appendages have disjoint interiors except for the same-owner gluing, and any open overlap of two augmented owners would contain a point away from all finitely many constituent boundaries (closed sets with nowhere dense boundaries), hence a point in two distinct constituent interiors. Thus $d_J(S,T)\leq5$.

The two parent areas agree because their polygonal bases have equal area and their appendages occur in translated pairs with intersections only along straight joining segments. Write $K=\bigcup_\alpha K_\alpha$, $K'=\bigcup_\alpha K'_\alpha$ and $M=4r^2$. All squares are disjoint within each parent and have area $M$. By the base and stem area bounds,
$$
 |S\setminus K|=|T\setminus K'|=E<M/5.
 \tag{24}
$$

### 10.4. The area and distance count

Consider an arbitrary isometry $g$. It cannot match one source square to two target squares, since in that case their centers would be at distance at most $4\sqrt2\,r$ by (21) applied to the two matches. The same argument with the inverse excludes two source squares matching one target square. Thus its geometric match relation is a partial injection of labels.

If $\alpha,\beta$ are distinct matched source labels with images $\gamma,\delta$, the triangle inequality and the circumradius estimate give
$$
 \big|\,|p_\alpha-p_\beta|-|q_\gamma^\varepsilon-q_\delta^\varepsilon|\,\big|
 \leq4\sqrt2\,r.
$$
By the strict forbidden-distance margin this is possible only if $\{\alpha,\beta\}=\{\gamma,\delta\}$ and the two labels belong to the same group. It follows that $g$ matches at most three source labels: once it matches two, every other matched source label must belong to their group. If it matches three, it matches the entire group to itself label by label, since the images of every unordered pair must be that pair and the intersection of the two pairs containing a specified label is that single label.

Now take *any* dissection of (23) with $k\leq5$ pieces $P_j$ and isometries $g_j$. Fix a source square $K_\alpha$. If none of these motions matches it to any target square, then the exact source cover and target containment imply
$$
 K_\alpha\subseteq\bigcup_{j=1}^k g_j^{-1}(T\setminus K').
$$
By measure subadditivity and isometry invariance, $M\leq kE\leq5E<M$, a contradiction. This uses only the measure of measurable ambient sets in (24), not additivity of piece areas, and is valid even for Jordan boundaries of positive area.

Consequently every one of the fifteen source labels is matched by at least one actual motion. Each motion matches at most three. This forces $k=5$, with five disjoint full triples of matched labels; every such triple is matched identically. Relabel the actual motions and source pieces as $g_0,\ldots,g_4$ and $P_0,\ldots,P_4$ by their respective groups. In particular (21)–(22) now hold for every actual motion, and the lower bound $d_J(S,T)\geq5$ is already proved.

### 10.5. Entire-marker ownership and exactness

Let $\alpha$ be in group $i$. For $j\ne i$, (22) and the circumradius bound put $g_j(K_\alpha)$ in the ball of radius $(C+\sqrt2)r$ about $p_\alpha+t_j$. By the wrong-motion horizontal and vertical exclusions in Section 10.3 this ball misses all target appendages and the target base, hence all of $T$. Since $g_j(P_j)\subseteq T$, we have $K_\alpha\cap P_j=\varnothing$. Likewise $g_j^{-1}(K'_\alpha)$ lies in the ball about $p_\alpha+t_i-t_j$ of the same radius, which misses all of $S$. Thus $K'_\alpha\cap g_j(P_j)=\varnothing$ for $j\ne i$. Exact covers now give
$$
 K_\alpha\subseteq P_i,\qquad K'_\alpha\subseteq g_i(P_i).
 \tag{25}
$$
This forces ownership of each full *closed* square, rather than of merely a large fraction or its interior.

Write $g_i(x)=A_i x+c_i$. By (25), $g_i(K_\alpha)\subseteq T$ and $g_i^{-1}(K'_\alpha)\subseteq S$. The correct-motion exclusions in Section 10.3, again using (22), isolate these images within the corresponding appendages:
$$
 g_i(K_\alpha)\subseteq E'_\alpha,\qquad
 g_i^{-1}(K'_\alpha)\subseteq E_\alpha.
 \tag{26}
$$
In particular each containment is in a vertical strip of width $2r$.

Since $\lVert A_i-I\rVert\leq Cr<1/4$, $A_i$ cannot be orientation reversing (a real planar orthogonal matrix of determinant $-1$ has eigenvalue $-1$). Thus it is a rotation by an angle $\phi$ with representative $|\phi|<\pi/2$, again by the norm bound. The horizontal width of a square of side $2r$ after this rotation is $2r(|\cos\phi|+|\sin\phi|)$, strictly greater than $2r$ when $0<|\phi|<\pi/2$. The first containment of (26) forces $\phi=0$. Now $A_i=I$, and the unchanged width of the square and its containment in the target strip force $(c_i)_x=d_i$.

For $i\geq1$, the uppermost height of $E_\alpha$ equals $Y_\alpha+r$, and that of $E'_\alpha$ equals $Y_\alpha+r+\varepsilon e_i$. The two containments (26), applied to the uppermost square heights, imply respectively
$$
 (c_i)_y\leq\varepsilon e_i,\qquad
 (c_i)_y\geq\varepsilon e_i.
$$
For group 0 use the lowermost height $Y_\alpha-r$ of both appendages; the first containment gives $(c_0)_y\geq0$ and the second gives $(c_0)_y\leq0$. Thus in every group
$$
 g_i(x)=x+t_i.
 \tag{27}
$$
The near estimates were used only to isolate the whole squares and their strips. Equation (27) is exact and does not follow by a limiting approximation of isometries.

### 10.6. The tensor discrepancy after augmentation

By orthogonal additivity and translation invariance, the fifteen appendages contribute equally to both parents:
$$
 \begin{aligned}
 D(T)-D(S)
 &=D(T_\varepsilon)-D(S_\varepsilon)
     +\sum_\alpha\big(D(E'_\alpha)-D(E_\alpha)\big)\\
 &=\sum_{j=1}^4 w_j\otimes(\varepsilon e_j)\ne0 .
 \end{aligned}
 \tag{28}
$$
The joining segments are all straight, so the orthogonal additivity used here is precisely that established in Section 9.

If $S,T$ admitted any polygonal Jordan dissection with at most five pieces, the forcing proof would apply to it and (27) would put all motions in the line-simple group $\Lambda_\varepsilon$. Lemma 4 would contradict (28). Hence $d_{\rm poly}(S,T)\geq6$. This excludes arbitrary new polygonal piece shapes and contact arrangements, as well as new isometries; none was assumed to preserve the construction's original contact graph.

## 11. Explicit finite polygonal upper bound

We give a three-piece rectangle dissection directly. Suppose two equal-area rectangles have heights $a<b<2a$ and widths $p>q$ with $pa=qb$. Place the source at $[0,p]\times[0,a]$ and the target at $[p-q,p]\times[0,b]$. In auxiliary linear coordinates $(t,y)$ with $t=x-(q/a)y$, let $D_0=b-a$ and $s(t)=a(p-q-t)/q$. Directly imposing the rectangle inequalities gives the following vertical slices in these coordinates:
 
| $t$ range | Source $y$ interval | Target $y$ interval |
|---|---|---|
| $[-q,0]$ | $[-at/q,a]$ | $[D_0-at/q,b]$ |
| $[0,p-q]$ | $[0,a]$ | $[s(t),a+s(t)]$ |
| $[p-q,p]$ | $[0,a(p-t)/q]$ | $[0,a(p-t)/q]$ |

Cut out the closed left-range triangle and translate it by $(qD_0/a,D_0)$ in the original $(x,y)$ coordinates. This preserves $t$ and adds $D_0$ to $y$. Cut out the closed triangle $0\leq t\leq p-q,\ 0\leq y\leq s(t)$ and translate it by $(q,a)$, preserving $t$ and adding $a$ to $y$. Keep stationary the closed remaining polygon consisting of the middle range $s(t)\leq y\leq a$ and the entire right range. The two triangles are nondegenerate; the remainder is a simple polygon since its lower graph is $s(t)$ followed by zero and its upper graph is $a$ followed by the decreasing affine upper edge, with positive gap except at the terminal tip. In particular $s(0)=D_0<a$. An invertible linear coordinate change sends these simple polygons to simple polygons. The source pieces give precisely its three indicated slice portions; in the target, the stationary middle portion $[s(t),a]$ and translated triangle $[a,a+s(t)]$ cover the middle slice, the translated left triangle fills the left slice, and the right slice is unchanged. The closed slices agree at transition lines, and interior overlaps are impossible (the open slice intervals are disjoint away from those lines). This proves the three-piece polygonal translation dissection. Reverse the construction when the source is the taller rectangle; equal heights need only one piece.

For the scaled parents, cut $S_\varepsilon$ into four vertical slabs, in target column order, of height $H=4\varepsilon$ and widths
$$
 a_j=\frac{w_j\varepsilon(4+e_j)}{H}.
$$
These widths are positive and sum to one by (16). Each slab and its target column have equal area; both height ratios are strictly less than two since all column heights are between $3\varepsilon$ and $5\varepsilon$. Apply the rectangle construction to each pair, with independent initial and final translations to its actual position. This gives at most twelve polygonal Jordan pieces covering both scaled bases exactly with disjoint interiors. Add the fifteen whole appendages $E_\alpha$ as fifteen additional polygonal Jordan pieces, translated by their $t_i$ to $E'_\alpha$. They meet the bases only along joining segments, so these are exact closed covers with disjoint interiors of (23). It follows that
$$
 5=d_J(S,T)<d_{\rm poly}(S,T)\leq12+15=27.
$$
This proves the theorem. $\square$

Since the five-piece Jordan witness and the at-most-twenty-seven-piece polygonal witness in this proof use translations only, their counts are upper bounds in the translation-only model as well. Conversely the unrestricted lower bounds of five and six apply to any translation-only witness. Thus if $d_J^{\mathrm{tr}},d_{\rm poly}^{\mathrm{tr}}$ denote minima allowing arbitrary translations but no other motions, then
$$
 d_J^{\mathrm{tr}}(S,T)=5,\qquad 6\le d_{\rm poly}^{\mathrm{tr}}(S,T)\le27.
$$
This completes Theorem B, including its translation-only assertion.

## 12. Conclusions and scope

The smallest possible Jordan minimum of any strict gap between the unrestricted dissection counts of simple polygons is exactly three. A single fixed set of three rotations gives a family with unbounded prescribed-motion polygonal count and Jordan count three, while an explicit fourth rotation keeps the unrestricted polygonal count equal to four. The orthogonal example supplies a separate strengthening in a model in which rotations are forbidden entirely.

The results do not settle the exact orthogonal polygonal minimum between six and twenty-seven, existence of convex-parent or regular-polygon-parent examples, or unboundedness of the unrestricted difference or ratio. The example parameters are specified by exact inequalities and, in the IET part, a convergent infinite construction; finite numerical approximations are not claimed to be exact witnesses. All arguments are paper proofs; no formal certification or independent refereeing is asserted.

## References

- Michael Keane, "Non-ergodic interval exchange transformations", *Israel Journal of Mathematics* 26 (1977), 188–196, DOI [10.1007/BF03007668](https://doi.org/10.1007/BF03007668). Historical source for the IET mechanism; no external IET existence theorem is assumed.
- Jon Chaika, "Hausdorff dimension for ergodic measures of interval exchange transformations", *Journal of Modern Dynamics* 2 (2008), 457–464, DOI [10.3934/jmd.2008.2.457](https://doi.org/10.3934/jmd.2008.2.457), Section 2, [arXiv:0807.2231](https://arxiv.org/abs/0807.2231). Background for the first-return matrices, whose required identities and consequences are proved in Section 7.
- Edwin E. Moise, *Geometric Topology in Dimensions 2 and 3*, Springer, GTM 47, 1977, chapters 5 and 10, DOI [10.1007/978-1-4612-9906-6](https://doi.org/10.1007/978-1-4612-9906-6). Standard Jordan curve and planar Schönflies theorems.
- N. J. A. Sloane and Gavin A. Theobald, "On Dissecting Polygons into Rectangles", 2023, Section 13, especially Fig. 57, [arXiv:2309.14866](https://arxiv.org/abs/2309.14866).
- Greg N. Frederickson, "Hugo Hadwiger's influence on geometric dissections with special properties", *Elemente der Mathematik* 65 (2010), 154–164, DOI [10.4171/EM/155](https://doi.org/10.4171/EM/155).
- Erik D. Demaine, Tonan Kamata and Ryuhei Uehara, "Dudeney's Dissection Is Optimal", ITCS 2026, LIPIcs 362, article 47, DOI [10.4230/LIPIcs.ITCS.2026.47](https://doi.org/10.4230/LIPIcs.ITCS.2026.47), Section 6.

Further bibliographic context and source-verification limits are documented in the companion REFERENCES.md; none of the research-round files is a premise of this paper.
