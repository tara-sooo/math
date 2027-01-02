# 第109報　Boundary-attached mixed three-piece scale exchanger

**Scope.** For all sufficiently large $n=8m+5$, there are polygonal disks $D_H,D_S$ and an exact exchange between them by three Jordan pieces. Each disk touches a genuine side of its own parent (regular $H$ of side 1, square $S$ of side $L$) along a single positive boundary segment. In common coordinates the pieces move by a half-turn and two reflections whose product has order exactly $2n$. They have exactly six irrational interior angles altogether. The two disks have all boundary directions in $(\pi/n)\mathbb Z$ and
$$
D(D_S)-D(D_H)=L\odot L-c(1\odot1),\qquad c=L^2=(n/4)\cot(\pi/n).
$$
Thus the two notched, simply connected parent remainders have identical R97 rational-angle area tensor and can be dissected into finitely many rational-angle pieces. **No bound $2m+1$ on those pieces, or larger value improved over R90, has been obtained.**

## 1. Two Y diagrams

Take noncollinear marked points $P=0,Q,R$. Let $B,C$ reflect in the perpendicular bisectors of $PQ,PR$; let $A(x)=Q+R-x$. Fix $Y$, $Y'=A(Y)$. Choose three paths $G_P,G_Q,G_R$ from $Y$ to the indicated endpoint and a path $J$ from $Y'$ to $P$. Thus the target tree has branches to $P,Q,R$ given by $J,AG_R,AG_Q$. Choose another path $E:Q\to R$. The three source faces have the following outer paths:

* $H_B$, from $P$ to $Q$: reverse $AG_R$ and then follow $J$, applying $B$ to both; the intermediate point is $B(Y')$.
* $H_C$, from $R$ to $P$: reverse $J$ and then follow $AG_Q$, applying $C$ to both; the intermediate point is $C(Y')$.
* $H_A$, from $Q$ to $R$ along $E$.

Close each face along its return via $Y$. By construction the images $BH_B,CH_C,AH_A$ have the $Y'$ tree as their common inner edges. Their outer boundary now follows the reverse cyclic order $Q\to P\to R\to Q$. In each configuration one pair of its outside subarcs is matched in reverse by the direct rotation $CB$ or its inverse, while three other portions pass between the two configurations. This is a construction rule once the planar complexes are embedded. Here is an explicit open set of embeddings.

As exact template take $Q=(1,0),R=(-1,1),Y=(0,5/4),Z=(1/4,2)$, all four arms straight, $E=QZR$. The three source cycles, positively oriented, are
$$
(0,(1,-1/4),Q,Y),\quad (R,(-5/4,1),0,Y),\quad (Q,Z,R,Y).
$$
The source outer cycle is $0,(1,-1/4),Q,Z,R,(-5/4,1)$; the target outer cycle is $R,(-1/4,-1),Q,(1,5/4),0,(1/4,1)$. The three quadrilaterals and both outer cycles are simple. The doubled areas of the former are $3/2,3/2,7/4>0$. Reversing the boundary reading of reflected images gives the same positive areas. Internal paths cancel, so addition of winding numbers proves actual closed disk tilings, with no overlap of interiors. The displayed graphs have positive angular clearance between distinct incident rays and positive distance between disjoint edges; both are also direct rational segment tests. Truncate the apex $Z$ by a short horizontal segment, say at height $19/10$. Only a triangle of $H_A$ and its image are removed, strictly clear of all other faces. This segment supports the source from above and its half-turned image supports the target from below.

## 2. Arithmetic parameters and realization

Let $F=\bigcup_j\mathbb Q(\zeta_j)^+$. Choose $\psi=(3n-1)\pi/(4n)$. Rotation through $2\psi$ has order $2n$: $(3n-1)/2=12m+7$ is odd and coprime to $n$. Write $C_0=\cos\psi$. For positive $X,y\in F$ put
$$
Q=(X,yL),\quad \theta=\arg Q,\quad b=(2 C_0 X y)^{-1},\quad
\lambda=\lambda_0+bL,\quad R=\lambda\operatorname{Rot}_\psi Q,\qquad \lambda_0\in F.
$$
Take $X$ as small as desired; choose $y$ with $0<yL/X$ as small as desired, then $\lambda_0$ with $\lambda>0$ as close to $\sqrt2$ as desired. The adjustable quantities $X,y,\lambda_0$ may even be rational by density; $b$ is in $F$. Since $L\notin F$ by R96, $\tan\theta=yL/X\notin F$, hence $\theta\notin\pi\mathbb Q$. In the rotated basis with first unit vector $Q/|Q|$, put $Y,Z$ at the displayed template coordinates scaled by $|Q|$. Truncate at height $19|Q|/10$ in the **original horizontal frame**. Since $\psi\to3\pi/4$, these normalized coordinates converge as close as desired to the truncated template for large $n$.

Let $\alpha=0,\beta=2\theta$. Replace each segment of $G_P,G_Q,G_R,J$ by one or two links with directions in $\beta+(\pi/n)\mathbb Z$; replace each sloped segment of $E$ by one or two with directions in $(\pi/n)\mathbb Z$; keep its horizontal middle segment. A vector is a positive combination of the two bracketing unit directions (or one if the vector lies on a grid ray). The path is monotone in its original direction and lies within a cone of half-angle $\pi/n$ from each endpoint. Repeated occurrences of each arm are transported by the isometries, never independently approximated. The half-turn preserves each grid, and both reflections exchange the two grids because $2\psi\in(\pi/n)\mathbb Z$. Therefore all outer edges belong to the $\alpha$ grid. Each piece switches from $\alpha$ to $\beta$ exactly at its two marked points, so has exactly two irrational angles.

For sufficiently large $n$ the two normalized embedded complexes remain embedded: disjoint old edges have positive clearance and replaced edges converge uniformly; incident distinct old rays have disjoint narrow cones about the common endpoint; the same arm is used identically whenever shared. The winding argument still gives exact tilings, not approximate packings. The horizontal flat side and its image remain supporting sides by strict clearance and monotonicity of their adjacent sloped edges. By the free choice of $X$, each assembly fits in an arbitrarily small neighbourhood after scaling, so place the supporting segment in the relative interior of a horizontal side of the corresponding parent. In a sufficiently small such neighbourhood the parent agrees with its supporting half-plane. Thus incidence is exactly the one flat segment; the two remainders are notches, not holes. Separate translations of the source and target frames do not change the relative linear group. The number of true edges used by the three special pieces is uniformly bounded.

## 3. Exact scale transfer, independent of choice of arms

For an $F$-linear $f:\mathbb R\to\mathbb R$ measure a one-frame path by closing it with its endpoint chord and taking signed shoelace area after applying $f$ to each coordinate in that frame. Let $x_i$ denote this area for the source positive outer $\alpha$-path of face $i$, $y_i$ that for its positive inner $\beta$-return. Write $\Delta_\alpha,\Delta_\beta$ for the corresponding signed areas of the oriented triangle $PQR$ measured in each frame. Source exterior and source tree cancellation give
$$
D_f(D_H)=\sum_i x_i+\Delta_\alpha,\qquad \sum_i y_i=\Delta_\beta.
$$
Target exterior and tree cancellation give
$$
D_f(D_S)=x_A+y_B+y_C-\Delta_\alpha,\qquad y_A+x_B+x_C=-\Delta_\beta.
$$
Indeed the mirror reverses the sign of the closed shoelace and reverses the positive boundary reading. In the chosen source/target frames the remaining linear coefficient matrices have angles in $(\pi/n)\mathbb Z$ and coefficients in $F$. Translation disappears on a closed path. Subtraction yields $2(\Delta_\beta-\Delta_\alpha)$. In frame $\alpha$ the displacements are $(X,yL)$ and $\operatorname{Rot}_\psi(\lambda X,\lambda yL)$; in frame $\beta$ use $-yL$ in place of $yL$. Hence
$$
D_f(D_S)-D_f(D_H)=-2C_0\big(f(X)f(\lambda yL)-f(yL)f(\lambda X)\big)
=2C_0 Xyb\, \big(f(L)^2-cf(1)^2\big)= f(L)^2-cf(1)^2.
$$
Evaluations for all $f$ determine the symmetric tensor by polarization in the finite-dimensional space of the coordinates used. Both boundaries are rational-angle, so additivity on the notched parents and R97 prove the stated unrestricted finite completion.

## 4. A testable sufficient construction at the actual two-root boundary

The source residual after removing two $s=2m+1$ lenses and a further bow has two concave $s$-edge chains, one convex $s$-edge chain, one chord, and the leftover unit edge. One concave/one convex chain can give the reverse-matched source pair. For adjacent original blocks the direct rotation matching the two chains in opposite traversal has angle $\pi\pm2s\pi/n$ and order $2n$, as their side vector sequences show. This matches actual arcs, not just direction sets.

Explicitly decompose the residual exterior cyclically as $P\to X\to Q\to R\to Z'\to P$, with $X\to Q$ and $R\to Z'$ reverse-matched by a nontrivial rotation $g$ (i.e. $g(Q)=R,\ g(X)=Z'$). If $O$ is its center, a distinct $P$ with $|P-O|=|Q-O|$ gives $CB=g$. Form $Y'=B(X),Y=A(Y')$. The forced source inner arcs $Y\to R,Y\to Q$ must then be $AB(X\to P)$ and $AC(Z'\to P)$ using the respective given exterior portions. The inner path $Y\to P$ is free. These data are sufficient when the three source walks define positive Jordan faces, the target outer walk is Jordan, and, after adding the main pieces, the target is the exact square. The rotation identity alone proves none of these last requirements. The local construction in §§1–3 did not impose the full two-root boundary, and the count $a(8m+5)$ remains unknown.


独立監査：本文のJordan性・実配置・六角・tensor差・§4の限定条件を確認済み。