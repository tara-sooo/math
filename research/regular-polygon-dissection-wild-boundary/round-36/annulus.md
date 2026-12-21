# A triangle and all regular polygons from seven sides on

**Theorem.** For the equilateral triangle versus every equal-area regular $n$-gon with $n\ge7$, every triple of isometries fails a strict open Hall test of rank at most two. Consequently a compact dissection needs at least four interior components. This strengthens the [twenty-side bound](../round-35/triangle_twenty.md). The proof includes a finite [integer calculation](check_annulus.cpp). No Lean check is claimed.

For the model, component reduction, and the meaning of the one- and two-site tests see [the triangle–hexagon proof](interior.md#1-the-shorter-dependency-chain). In short, three slots must geometrically cover both hosts. If two different slots at one root in one open host lead to interior points in the other host where all competing returns are strictly exterior, the two points are distinct. On sufficiently small disjoint disks both returns are compulsory and demand the same disk. This contradicts either a compact dissection or a fractional allocation. This argument works in both tag orders and for either orientation of every isometry.

## 1. Outer exits, actual exits and a bound on the loss

Normalize the polygon $T$ to circumradius one. Put $a=\sqrt3/2$, $\alpha=\pi/3$ and write $S$ for the triangle, with circumradius $R$. We use lower bounds $r$ on the inradius of $T$ and $d$ on $\sqrt3 R-2$. The exact scale satisfies
\[
             R^2=\frac{2n\sin(2\pi/n)}{3\sqrt3}.
\]
The following intervals suffice. The [rational checks](constants.py) use decreasing $\sin x/x$ on $(0,\pi)$, the limit at zero, $3.14159265358979<\pi<3.14159265358980$, and alternating Taylor bounds. The last line includes arbitrarily large $n$.

| $n$ | $r$ | center $R_0$ | radius $b_R$ | $d$ |
|---|---:|---:|---:|---:|
| 7 | .90096 | 1.451375 | .000001 | .513 |
| 8 | .92387 | 1.4755759 | .000001 | .555 |
| 9 | .9396 | 1.492207 | .000002 | .584 |
| 10 | .9510 | 1.5041232 | .000002 | .605 |
| 11–13 | .9590 | 1.5195 | .0066 | .620 |
| 14–17 | .9749 | 1.5365 | .0075 | .648 |
| 18 and above | .9848 | 1.5475 | .0085 | .665 |

As in [the six-side case](hexagon.md#1-forced-sectors), the side and altitude exceed two. Each triangle tip has its unique slot. Its image $y\in T$ is the apex of a cone of angle $\alpha$, which is the whole geometric image mask when clipped to $T$. Each extreme ray stays in $T$ up to distance $d$. By convexity every intermediate ray reaches at least $ad$. The cone meets the rim in a continuous forward arc of far exits plus possibly its own apex, including also the whole straight leg from apex to far exit for a tangent ray. See [the forward-arc argument](hexagon.md#2-counting-hexagon-corners). At most one extreme ray can be tangent at a given apex, since the polygon angles exceed $\alpha$. For $n\ge11$ even one is impossible because a side is shorter than $d$.

First take the forward arc on the **outer unit circle**. Give its endpoints lifted polar angles $b-h,b+h$. Then $0<h\le\alpha$. In fact the derivative of $\arg(X-y)$ with respect to $\arg X$ on the unit circle is $(1-y\cdot X)/|X-y|^2\ge1/2$ away from $y$. This applies even for $|y|=1$ since the forward rays have positive length. Put $q=\alpha-h$ and let the cone axis have angle $b+x$. Take the lift consistent with the signed differences between the endpoint radii and rays in $(-\pi/2,\pi/2)$. These differences are
\[
                 \beta_+=\pi/6-q-x,\qquad \beta_-=\pi/6-q+x,
\]
using the outward sense at each end. Such lifts exist continuously along the arc since for the outer exit $X=y+\ell u$ in direction $u$ one has $X\cdot u\ge\ell/2>0$. The actual far exit $Z=y+\ell' u$ satisfies $Z\cdot u>0$ too, since $(ad)^2+r^2>1$. Thus its angles can be compared in the same open half-plane.

In coordinates rotated by $-b$ the unit endpoints are $c+\rho e^{\pm\mathrm i\alpha}$ where
\[
 c=2\sin q/\sqrt3,\qquad \rho=\cos q-\sin q/\sqrt3=2\sin h/\sqrt3.
\]
Intersecting the two extreme rays gives
\[
      y=e^{\mathrm i b}(c-\rho e^{2\mathrm i x}),\qquad
      \ell_\pm=2\rho\cos(\pi/6\mp x).
\]
These equations also follow by subtracting the proposed apex from both endpoints. Since $\min\ell_\pm\ge d$, the bounds $\rho\le1$ and $\min\ell_\pm\le2\sin h$ give $|x|\le\arccos(d/2)-\pi/6<.76$ and $0\le q\le\alpha-d/2<.76$ for $n\ge9$. For $n=7,8$ both upper bounds are below $.80$.

For either extreme ray let $u_0=\ell-\ell'\ge0$. A nonpositive $\beta$ needs no outward enlargement because $Z$ is obtained by moving $X$ backwards along its ray and the radial dot product remains positive. For positive $\beta$, write $\Delta$ for the outward angular change. Both positions stay in the same quadrant relative to the ray, hence
\[
 \sin\Delta=\frac{u_0\sin\beta}{|Z|},\qquad
 u_0(2\cos\beta-u_0)=1-|Z|^2\le1-r^2,\qquad
 2\cos\beta-u_0\ge\ell'\ge d.
\]
The last inequality uses $\ell\le2\cos\beta$. Start with $U=(1-r^2)/d$ and replace it three times by
\[
               U\ \leftarrow\ (1-r^2)/\max(d,2\cos\beta-U).
\]
These are still upper bounds on $u_0$, monotone in positive $\beta$. We may take $D_\pm=1.012\,U\sin\beta/r$ on that side for $n\ge9$. Indeed $(1-r^2)/(dr)<.214$ and $\sin(1.012 z)\ge1.012 z-(1.012 z)^3/6\ge z$ for $0\le z\le.214$. For $n=7,8$ use the factor $1.036$ instead, since $(1-r^2)/(dr)<.409$ and $1.036-1.036^3(.409)^2/6>1$. This estimate uses the compulsory **length** to control the denominator, so it remains finite even close to tangency.

A supporting leg needs a different endpoint. If the lower extreme follows a side from $y$, the far exit is the next vertex of the unit polygon, the chord direction points to it, and $\beta_-=\pi/2-\pi/n$. Thus $x=\alpha-\pi/n+q$ and the lower end of the rim arc may be as far back as the apex. Use $D_-=2\pi/n$, the entire angular length of that side. At the upper end use the ordinary estimate (here $\beta_+<0$). Reflect this rule for upper tangency. In particular the lower bound $d$ was used for the **far** exit, never for the zero length at the apex.

## 2. Ordering the three arcs

For each cone take the enlarged interval
\[
                   [b-h-D_-,\ b+h+D_+].
\]
The three projected intervals cover the full circle by the actual rim cover, since isolated points cannot fill an open gap. For each interval the sum of its two enlargements is at most $.70$ when $n\ge9$, including a possible tangent. For $n=7,8$ it is at most $.90$, since $2(1.036)(.409)<.90$ and $2\pi/7<.90$. In particular the interval length is always at most $2\alpha+.90<\pi$. No two can cover. No interval is contained in another, so sorting by starting ends sorts the finishing ends in the same cyclic order. More explicitly, take consecutive lifts of the starts and extend the list periodically. The ends must strictly increase to avoid containment. The next start cannot exceed the current end since that would leave a gap.

In this order put $E_i=\exp(2\pi\mathrm i\,i/3)$ with $i=0,1,2$. Rotate coordinates by $-b_0$ and write $b_i=2\alpha i+\delta_i$ in the new coordinates, using the same cyclic lifts. Then $\delta_0=0$ and
\[
           \delta_{i+1}-\delta_i
            \le D_{i,+}+D_{i+1,-}-q_i-q_{i+1}.               \tag{1}
\]
Here $\delta_3=\delta_0$. Summing any one or two consecutive inequalities uses each side at most once, so $|\delta_i|\le2.10$ for $n\ge9$ and $|\delta_i|\le2.70$ otherwise. No radial position or phase of the polygon is imposed by this rotation. Only its inscribed and circumscribed disk bounds will be used from here on.

Permute the source tips by a symmetry to write them $R E_i$ in this same label order. The axis in label $i$ has multiplier $E_i e^{\mathrm i(\delta_i+x_i)}$. For positive determinant the reach to the next source tip is bounded by $\ell_-$ and the one to the preceding tip by $\ell_+$. For negative determinant exchange the choices. On every source side the two incident bounds must sum to at least $2+d$ because the opposite slot misses the side. These inequalities and (1) are the geometric pruning rules.

With no tangencies cyclic relabeling leaves four determinant patterns. With at least one, choose a tangent as slot zero and arrange it to be lower by reflecting the target if necessary before ordering the arcs. Both other slots can independently have lower, upper or no tangent. Test all eight determinant patterns. This procedure includes cases with several simultaneous supporting legs.

## 3. Motion bounds and the finite calculation

Let $C_s$ denote the identity for $s=+1$ and complex conjugation for $s=-1$. Write
\[
 B=c e^{-\mathrm i x}-\rho e^{\mathrm i x},\quad
 C=E_i(R+C_s(B)),\quad
 U=-E_i e^{\mathrm i(\delta_i+x)} C_s(\overline E_i).
\]
The motion $F(z)=U C_s(z-C)$ sends its own tip to $y$, with the required sign and cone axis, and $G(w)=C+C_s(\overline U w)$ is its inverse. Use subscript 0 for evaluation at the box center. With $w_x,w_q,w_\delta$ the radii of the three parameters use
\[
             e=b_R+1.16w_x+2w_q,\qquad M=e+w_x+w_\delta.
\]
Indeed $|B_x|\le c+\rho=\cos q+\sin q/\sqrt3<1.16$ and $|B_q|\le\sqrt3\cos q+\sin q\le2$. Thus $|C-C_0|\le e$, bounding the change in $|F(z)|$ at **any** fixed input. On the unit disk $|G(w)-G_0(w)|\le M$. If $F(z)\in T$, then $|F(z)-F_0(z)|=|z-G_0(F(z))|\le M$ as well. The minimum of the signed inward side distances in $S$ changes by at most $b_R/2$ at a fixed point and is 1-Lipschitz in that point.

For each source probe a possible slot is discarded if its model image radius exceeds $1+e_i$. It forces the probe when the radius is below $r-e_i$ and the model signed triangle margins on both competing returns are below $-M_i-M_j-b_R/2$. For each target probe interchange the roles. A possible inverse is discarded below signed triangle margin $-M_i-b_R/2$. It forces the probe above margin $M_i+b_R/2$ if both competing forward radii exceed $1+M_i+e_j$. An empty option set or two forcing slots give the indicated Hall contradiction. All thresholds include a further strict numerical allowance in the verifier. Source probes have positive margin even after the radius change, and target probes are inside the open inball.

### Implementation checks

* The integer scale is $10^7$. The three stored angle variables are $x,q,\delta$. Their initial ranges are $[-.76,.76]$, $[0,.76]$, $[-2.11,2.11]$, with $\delta_0$ fixed for $n\ge9$. For $n=7,8$ use $[-.80,.80]$, $[0,.80]$, $[-2.71,2.71]$, still with $\delta_0=0$. For tangencies the constant $\alpha-\pi/n$ is enclosed with six units to spare in the linear relation between $x$ and $q$. The other end uses the ordinary expansion. The code takes upper bounds on $\beta$ using the range endpoints. In "expansion" the cosine bound is downwards and sine upwards on $[0,1.33]$, and every division for an upper bound adds at least one unit. In "reach" use the smallest $q$ and the smallest possible absolute angle argument since $\rho$ decreases and all these cosines are positive. For (1) take the current maximum slack and restrict each left-side variable in turn by that slack, using the other variables' most favorable endpoints. Four passes suffice for the calculation. More passes are unnecessary for validity.
* "phase" evaluates the cosine through degree 16 and sine through degree 17. On $|t|\le2.11$ the alternating remainder is less than one unit. The stored square costs less than one unit. For a term of degree $j$ obtained by recurrence, the new error in units is bounded by one plus $(2.11^2 E+|T|)/(j(j-1))$, with $E$ the preceding error in units and $T$ the preceding true term in ordinary coordinates. Starting with $E=0$ at degree zero or one gives at most two units per term (use $|T|\le2.3$). Thus each coordinate costs below 20 units. For $n=7,8$ use degrees 20 and 21, with $|t|\le2.71$. The remainder again costs less than one unit and the same recurrence gives at most three units per term. For degrees two and three use the exact starting terms and thereafter $|T|\le3.7$. Thus the coordinate cost is below 32 units, and below 20 on $|t|\le1.33$ by the smaller argument bound (terms beyond degree three cost less than 1.5 units each). This covers also the angle estimates in the geometry tests, where 100 units are used on the trigonometric factors or on $\rho$. The constants $a,\pi/6$ are stored within one unit. The input count constants are checked by the rational script.
* The error in the vector $B$ from rounding is below 200 units, by two complex products of trigonometric factors and the division by $2a$. A center $C$ costs below 250, the multiplier below 120, and each evaluation costs below 1100 including complex product truncation since the inputs relative to the centers have norm below 6. Indeed the first input is in a host, $|C_0|\le R_0+1.16$, and a second step for a competing return starts only at a nominal interior point. The extra 4000 units cover both steps, rounding of all radii and margins, and the scalar norms tested by squaring. Probe tests only run for $M\le1/6$, so the lower radial thresholds remain positive. All products and squared norms are below $4(20\cdot10^7)^2<2^{63}$.
* Exactly as in the other certificates the grid supplies strict witnesses. A failure to find one requires further subdivision. The split includes the midpoint in both closed children. Weighted widths only affect search order. Reaching the depth or width stop on any unresolved box prints its center and returns failure.

### Replay

Use Python 3.9+ and a C++17 compiler. The [output](check_annulus.txt) lists group, sign index, whether slot zero is a lower tangent, node visits, deletions by inequalities, deletions by probes, and maximum depth. For unsplit rows twice the sum of the two deletion counts equals visits plus the number of roots (one in ordinary mode, nine with a distinguished tangent). The listed cases exit successfully. For the two ordinary sign classes 2 and 3 at $n=7$ the following conventions modify this count.

In the all-minus class at seven sides, take $x_0\le x_1,x_2$ by simultaneous cyclic relabeling and resetting the angular origin to the new $b_0$. The $x_i$ are relative angles, and the bounds on $\delta_i$ apply to any cyclic start. In both split classes, the four runs have identical traversal down to level 17 before any probe is used. Number the nodes encountered there in depth-first order, starting at zero and counting before trimming. Run $j$ takes exactly those with index congruent to $j$ modulo four. Its row starts with "part", $j$, the number $V$ encountered, and the number $O$ taken. The $V$ values agree within each class (7700 and 7198 respectively), and the four $O$ values sum to $V$. Here visits plus one equal twice the sum of the deletion counts **plus** $V-O$, accounting for skipped subtrees. All 66 rows together have 2,112,083,410 visits, including repeated upper trees. The maximum depth is 61, below the failure limit of 74.

~~~sh
python3 constants.py
g++ -std=c++17 -O3 check_annulus.cpp -o band
for s in 0 1; do ./band 7 "$s" 0 || exit 1; done
for s in 2 3; do
    for j in 0 1 2 3; do ./band 7 "$s" 0 "$j" || exit 1; done
done
for g in 8 9 10 11 14 18; do
    for s in 0 1 2 3; do ./band "$g" "$s" 0 || exit 1; done
done
for g in 7 8 9 10; do
    for s in 0 1 2 3 4 5 6 7; do ./band "$g" "$s" 1 || exit 1; done
done
~~~
