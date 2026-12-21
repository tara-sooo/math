# A triangle and every regular polygon with at least twenty sides

**Theorem.** Let $S$ be a closed equilateral triangle of circumradius $R$, and $T$ a compact convex set. In suitable common units suppose
\[
 1.5423\le R\le1.5553,\qquad B_{.9876}(0)\subset T\subset B_1(0).
\]
Here the balls are closed. For **any three isometries** $f_i$ (either sign independently), one of the following happens.

* The three geometric masks miss an open disk in at least one host.
* Two different slots force the same open disk to belong to both their interiors in one of the hosts, from the compulsory preimages or images in the other host.

In particular, even a fractional allocation with area marginals on both hosts is impossible. The argument below is a paper proof with a finite exact-arithmetic computation, not a Lean formalization.

**Corollary.** For the equal-area equilateral triangle and regular $m$-gon, $m\ge20$, the sum of the numbers of interior components in any compact dissection is at least four. This includes all of $20\le m<200$, beyond [the previous uniform result](../round-34/triangle_regular_explicit_rank_two.md). There is no claim that 20 is sharp. This theorem leaves, in particular, triangle–square and triangle–hexagon open in the unrestricted model.

Indeed set the circumradius of the regular polygon to one. Its apothem is $\cos(\pi/m)\ge1-(\pi/20)^2/2>.9876$. By equality of areas,
\[
 R^2=\frac{4\pi}{3\sqrt3}\frac{\sin(2\pi/m)}{2\pi/m}.
\]
The bounds in the theorem follow by monotonicity of the sinc factor and its alternating series through degree six at $\pi/10$. The rational checks in [the certificate](check_triangle_twenty.py) include these estimates.

For the application, if the total number is at most three, use [Round 1, §1](../ROUND-01.md). Replace each original compact piece by the closures of the components of its interior, carrying along its isometry. The resulting finite collection covers both hosts, since points away from the original finitely many boundaries are dense in each host. Each such closure has precisely the original component as interior. Repeated maps can be padded to three slots by empty pieces. Neither obstruction in the theorem is possible. In the second obstruction the two forced open disks in the other host actually have distinct centers, since each excludes the other's slot. Shrink the disks to be disjoint. For fractional allocations their combined demand would be twice the area available at their one image or preimage. This direct reasoning bypasses any boundary-measure assumption or general existence theorem for supported allocations.

## 1. Three forward arcs

Index the motions by the three different vertices $v_i$ of $S$. This is forced by the two geometric covers
\[
 S\subset\bigcup_i f_i^{-1}T,\qquad T\subset\bigcup_i f_iS
\]
since the side length exceeds $2.671$ and each inverse copy of $T$ has diameter at most 2. If either closed cover fails, a relatively open patch is missed, giving the first alternative. Write $y_i=f_i(v_i)\in T$. In $T$, each image triangle is exactly its apex cone intersected with $T$, since the opposite side is at distance $3R/2>2$. The cone has aperture $\alpha=\pi/3$.

Both extreme rays from $y_i$ are inside $T$ up to distance $d=.671$. Indeed all other masks miss the corresponding length-$d$ segments at $v_i$, by their distances from the other tips. By convexity every cone ray reaches at least $d\cos(\pi/6)>.58$. When a ray is tangent at its apex to $T$, the corresponding supporting line has distance at least $.9876$ from zero, so its chord in the unit disk is shorter than $.32$. Thus no such tangent is possible. Each ray has just one positive exit point on the rim. The cone meets the rim in this continuous arc of exits, with at most its own apex added. This follows by radial projection from an interior apex, or by the same projection on the strictly inward ray interval at a boundary apex. The exit follows the positive boundary order as the ray turns counterclockwise, by convexity. Since three isolated points cannot cover an open gap, the three closed exit arcs cover the rim. We use the full rim here, including points between vertices.

First take the exits from the **outer unit circle**. Their arguments for cone $i$ range from $b_i-h_i$ to $b_i+h_i$ with $0<h_i\le\alpha$. In fact as a point $X$ goes around the unit circle, the derivative of $\arg(X-y_i)$ with respect to $\arg X$ is $(1-y_i\cdot X)/|X-y_i|^2\ge1/2$ away from the apex. Write $q_i=\alpha-h_i$, $\psi_i$ for the direction of the cone bisector, and $x_i=\psi_i-b_i$. Use coherent real lifts on each arc. The angles from the upper ray to its exit radius, and from the lower exit radius to the lower ray, respectively, are
\[
 \beta_i^+=\pi/6-q_i-x_i,\qquad \beta_i^-=\pi/6-q_i+x_i .
\]
These are signed. Both have cosine at least $d/2=.3355$, since an outer exit $X=y_i+l u$ with $u$ unit has $X\cdot u=(1+l^2-|y_i|^2)/(2l)\ge l/2$. For all intermediate rays the same formula with their own positive lengths puts their signed differences in $(-\pi/2,\pi/2)$, justifying the lifts.

For the actual exit $Z=y_i+l' u$ on $\partial T$, the same dot product is positive since $l'>.58$ and $|Z|\ge.9876$. Thus in either outward sense the new endpoint difference is exactly $\arcsin(\sin\beta/|Z|)$ in the principal branch. This comparison on continuous lifts preserves the positive order through the arc. A negative $\beta$ needs no enlargement. For $r_*=.9876$, $\epsilon=1-r_*=.0124$ and $0\le w\le\arccos(.3355)$, put
\[
 H(w)=\frac{\sin w}{r_*\sqrt{r_*^2-\sin^2 w}} .
\]
Extend by zero for negative arguments. The positive enlargement is at most $\epsilon H(\beta)$ by the derivative in the radius. The square root is positive over this entire range. Write $D_i^\pm=\epsilon H(\beta_i^\pm)$ and $B_*=\sum_i(D_i^++D_i^-)$. Thus the three intervals
\[
 [b_i-h_i-D_i^-, b_i+h_i+D_i^+]
\]
cover the circle. The following uniform estimates use the variation in the two endpoints **together**.

## 2. Common phase with an individual allowance for arc shrinkage

The function $H$ is increasing and convex on its stated range. On the positive part its derivative is $r_*\cos w/(r_*^2-\sin^2 w)^{3/2}$, increasing there, and at zero the derivative jumps upwards. For $|x_i|\le X$ and $\pi/6+X\le\arccos(.3355)$,
\[
 (D_i^++D_i^-)/\epsilon
 \le H(\pi/6+X)+H(\pi/6-X).
\]
For unrestricted $x_i$ the rate is at most $3.26$. If both arguments are positive their sum is at most $\pi/3$, so the rate is at most $H(\pi/3)$ by convexity. Otherwise use $H(\arccos(.3355))$. These bounds give $B_*<.122$. The certificate checks the finer rates for $X=.25,.30,\ldots,.65,.68$ as well, by upper Taylor bounds on sine and rational square-root bounds. For the two-positive case one can also use the $.55$ row.

By adding lengths, $2\sum q_i\le B_*$. Order the $b_i$ cyclically. Each midpoint gap is at least $2\alpha-2B_*$: a smaller gap forces more than $B_*$ overlap of the unexpanded intervals since $q_i+q_j\le B_*/2$, whereas even the total excess of the enlarged lengths over $2\pi$ is at most $B_*$. In particular each gap exceeds the largest enlarged half-width $\alpha+B_*$. On the gap between two consecutive midpoints, the third interval cannot help. Thus for $j=i+1$ cyclically,
\[
 b_j-b_i-2\alpha \le D_i^++D_j^- -q_i-q_j .
\]
Sum the other two inequalities to obtain the reverse bound. With $a_i=2\pi i/3$ and consistent lifts of $b_i-a_i$ this yields
\[
 |(b_j-a_j)-(b_i-a_i)|\le B_*-q_i-q_j .
\]
The wraparound gap uses $b_0+2\pi$. All three pairs are adjacent. Hence the three intervals centered at $b_i-a_i$ with radii $B_*/2-q_i$ intersect. Rotate the target coordinates by a common phase from the intersection. We have obtained
\[
       \delta_i=b_i-a_i,\qquad |\delta_i|+q_i\le B_*/2<.061.       \tag{1}
\]
This simultaneous bound is the key to keeping just three large parameters.

Set $t_i=\psi_i-a_i=x_i+\delta_i$. From the two signed endpoint formulas,
\[
 |t_i|\le \arccos(.3355)-\pi/6+q_i+|\delta_i|<.768 .
\]
In particular $p_i=\tan(t_i/2)/\sqrt3$ belongs to $[-1/4,1/4]$. Independently put $v_i=R V_i$, $V_i=\exp(\mathrm i a_i)$ by the full symmetry of the source. Both coordinate choices preserve arbitrary orientations of the motions. Cyclic permutations reduce the eight determinant choices to four.

## 3. Displacement in the moving bisector coordinates

Drop the subscript on the angles. In complex notation the actual apex is
\[
 y=e^{\mathrm i b}(c-\rho e^{2\mathrm i x}),\quad
 c=2\sin q/\sqrt3,\qquad \rho=\cos q-\sin q/\sqrt3 .
\]
Indeed the chord endpoints in coordinates rotated by $-b$ are $e^{\pm\mathrm i h}$. The lines through them with directions $x\pm\pi/6$ intersect at the displayed point, by substitution ($c=\cos h-\sin h/\sqrt3,\ \rho=2\sin h/\sqrt3$). The lines are nonparallel. Equivalently,
\[
 y=V_i e^{\mathrm i t}(-e^{\mathrm i t}+w),\qquad
 w=2\mathrm i\sin(\delta/2)e^{\mathrm i(x+\delta/2)}
       +c e^{-\mathrm i x}+(1-\rho)e^{\mathrm i x}.                 \tag{2}
\]
For any $B\ge B_*$ the following two enclosures hold:
\[
 |w-.2B|\le .70B,\qquad
 -.4B\le\Re w\le .9B,\quad |\Im w|\le .5B .                        \tag{3}
\]
Here are details allowing either sign of the tilt. By (1), $w$ is $B/2$ times a convex combination of zero, the first term divided by $|\delta|$, and the last two terms together divided by $q$, omitting terms of zero weight. The first vector has norm at most 1 and absolute real part at most $.8$ since $|x+\delta/2|<.80$. The second vector has real part $P\cos x$ and imaginary part $L\sin x$ with
\[
 P=(1-\cos q+\sqrt3\sin q)/q\le1.765,\qquad
 |L|=|(1-\cos q-\sin q/\sqrt3)/q|\le .578.
\]
Both vectors are in $[-.8,1.8]\times[-1,1]$ and within $1.4$ of $.4$ on the real axis. For the first use $1+.16+.8\cdot.8<1.4^2$. For the second maximize $(Pz-.4)^2+.578^2(1-z^2)$ on $0\le P\le1.765$, $0\le z\le1$, first at the endpoints in $P$ and then directly in $z$. This proves both bounds.

The coarse computation uses center $.2B$. Only at the end, if needed, bisect both coordinate intervals of the rectangle separately. The four centers have real part $-.075B$ or $.575B$ and imaginary part $\pm.25B$. Their covering radius is less than $.42B$ since $\sqrt{.325^2+.25^2}<.411$. Using $\sqrt3\cdot.57735$ in place of one in the imaginary center still gives this bound.

## 4. Finite calculation and the error in each test

Run `python3 check_triangle_twenty.py` with NumPy. The source and the [full expected output](check_triangle_twenty.txt) are provided. The grid in the **plane** supplies witnesses only. It need not be dense enough to find every obstruction. The boxes in **motion space** exhaust every possible pose by the preceding argument.

For each index $k_i$ take $|p_i-k_i/Q|\le1/(2Q)$. The denominators are $48,144,432,1296$. Start at $-12\le k_i\le12$. When $Q$ triples use each of $3k_i-1,3k_i,3k_i+1$, retaining centers in the closed cube. Since the two outer endpoints are themselves grid centers at every stage, discarded children do not meet the cube. The change in angle is at most $\sqrt3/Q$. For the rate table use
\[
 |x_i|\le |t_i|+.061\le 1.733(2|k_i|+1)/Q+.061 .
\]
The code rounds this up to milliradians. The sum of the resulting three hundredth-rates times $124$ is an upper bound on $10^6 B_*$. Round it up to a multiple of 3000 to obtain $10^6 B$, for caching. Every stage is justified from (1) for that same actual pose, even when the bound changes between stages.

Let $R_0=1.5488$, $d_R=.0065$. The exact model uses the cell angle $t_0$ with
\[
 e^{\mathrm i t_0}=(1-3p_0^2+2\mathrm i\sqrt3 p_0)/(1+3p_0^2),\qquad p_0=k_i/Q
\]
and $w_0$ from the relevant center in §3. Write $L_i(t)$ for the linear isometry taking $-V_i$ to $V_i e^{\mathrm i t}$ with determinant $s_i$. Explicitly it multiplies by $-e^{\mathrm i t}$ in the direct case, and conjugates then multiplies by $-V_i^2e^{\mathrm i t}$ in the reversed case. The true motion is
\[
 f_i(z)=V_i e^{\mathrm i t}(-e^{\mathrm i t}+w)+L_i(t)(z-RV_i);
\]
the model $F_i$ uses $R_0,t_0,w_0$.

Two different error estimates are essential here. Write $D=10^6$, $J=\lceil 1740000/Q\rceil/D$, and $u=.70B$ or $.42B$.

1. **Disk center.** The inverse of zero is $RV_i+V_i(w-e^{\mathrm i t})^{[s_i]}$, where the bracket means leave unchanged or conjugate. Its displacement from the model is at most $J+u+d_R$. Hence this bound works for the difference between $|f_i z|$ and $|F_i z|$ for *any* $z$, without a diameter factor.
2. **Cone and inverse.** For $|y|\le1$, the inverse relative to its own source vertex has additional term $L_i(t)^{-1}y$. Its displacement from the corresponding model relative vector is at most $2J+u$. In particular the two incident-side signed distances change by at most this amount. For the absolute inverse position add $d_R$. Also, if $y=f_i z$ lies in the unit disk, then $|F_i z-y|=|z-F_i^{-1}y|\le 2J+u+d_R$. These estimates do not require assuming a near-unit derivative for the full forward map.

Use the signed margin in the model triangle, positive inside. The following thresholds include a numerical allowance $\eta=100/D$ per application. Upward rounding of the $u$ terms or their sums is understood. In a sum the code rounds the exact sum once. Set
\[
 A=J+u+d_R+\eta,\quad M=2J+u+\eta,\quad C=4J+2u+d_R+2\eta .
\]
The model source probes have margin $>.0034>d_R/2$, so they are in the true open triangle. Target probes have norm $<1-.0124$. For target probes and for model images tested inside the unit disk, a negative model triangle margin cannot be due to the opposite side: the model apex norm is below $1.1$ by (2) with the model center, and $2.1<3R_0/2$. The true opposite side is also irrelevant in $T$.

* A source cover miss occurs when all three forward norms exceed $1+A$. A target cover miss occurs when all three inverse margins are below $-M$.
* At a common source probe $z$, a slot $i$ demands its use when $|F_i z|<1-.0124-A$ and both competing inverse margins at $F_i z$ are below $-C$. Indeed $f_i z$ is in the open target by the disk-center bound. Thus its model image error is bounded by $2J+u+d_R$, and the competitor's relative inverse error at the true image by $2J+u$. Their sum, with allowances, gives $C$.
* At a common target probe $y$, a slot $i$ demands its use when the model inverse margin is above $M$ and for each competitor $j$ the norm of $F_j F_i^{-1}y$ exceeds $1+C+d_R-J$. The true inverse is in the open source by the cone test. Its absolute position error and the competing disk-center error sum to $3J+2u+2d_R$ before the allowances.

Two demanding slots at the same probe give the stated two-to-one obstruction by strictness and continuity. Each competitive test excludes a closed mask. The two images or preimages are distinct because each is excluded from the other's mask.

The arithmetic uses coordinates $x+\mathrm i\sqrt3 y$. After exact rational initialization, each of the two coordinates of an apex and multiplier is rounded down at scale $D$, with Euclidean error less than $2/D$ in each complex number. Model vertices are exactly representable. A forward or inverse evaluation rounds its product once, contributing at most $2/D$ further error. Even in both compositions every operand relative to an apex or vertex has norm less than 10: the first inputs have norm below 1.56, the first forward results have norm below 4.3, and the first inverse results below 3.7. Thus each evaluation costs less than $25/D$, and isometry propagation gives less than $50/D$ for a composition. Norms and signed margins are 1-Lipschitz. The allowances above suffice, including clearance of the opposite-side test. Products, differences, and squared norms in the array operations stay below $10^{15}$ in absolute value, inside signed 64-bit range. Initial rational calculations and bit sets use arbitrary-precision integers. The exact rational constant checks use $3.14159<\pi<3.14160$ and the alternating sine and cosine series.

The entries below count **survivors**. The last step covers the residual three-coordinate boxes by all $4^3$ independent choices of the rectangle centers of §3, with no further angular change.

| signs | 48 | 144 | 432 | 1296 | final boxes tested | final survivors |
|---|---:|---:|---:|---:|---:|---:|
| $+++$ | 2598 | 442 | 0 | — | 0 | 0 |
| $-++$ | 3800 | 4776 | 686 | 404 | 25856 | 0 |
| $--+$ | 4249 | 4281 | 577 | 113 | 7232 | 0 |
| $---$ | 4309 | 3586 | 1366 | 6 | 384 | 0 |

This exhausts the determinant and continuous parameters and proves the theorem. All inequalities concern geometric masks. In particular the proof applies even to convex targets without a specified finite number of sides under the stated radial and triangle-scale conditions.

## 5. Second implementation

[replay_triangle_twenty.js](replay_triangle_twenty.js) implements the complete cell enumeration separately, with a common BigInt denominator for each pose, integer coordinates, and 32-bit mask words. Run it with Node.js. Its first field is the number of leading minus signs. In a V8 replay the four cases were called separately with a substituted output sink. All **18** count vectors (908,201 tests, including intermediate refinements) reproduced [the Python output](check_triangle_twenty.txt) exactly. This checks the implementation of the grid tests and the subdivision, not the analytic reduction to those cells. Use the Python script for the rational rate and scale checks.
