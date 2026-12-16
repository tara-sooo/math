# Exact sharpness example for vertical LEVEL-FLUX and the new scalar tests

**This is not a dissection.** The example lies in an orientation that [R25's exact two-way point cover](../round-25/nearby_small_period_orientations.md) excludes for every placement and shift. Its purpose is to show that even the all-phase vertical transport relaxation, together with the new continuum scalar tests, is not enough in this family.

## Exact data

Use period units: one vertical translation step is \(1\), and the original unit-side hexagon has physical \(d=3/\sqrt{5616}=1/\sqrt{624}\). Take the R06 arithmetic shape \((J,Y,k)=(72,12,12)\), of norm \(N=J^2+3Y^2=5616\). Put
\[
 r=\sqrt3,\qquad U=\sqrt{936r-144},\qquad
 (x,u,v)=(24,18,6),\qquad (p,q)=(U,12).
\]
The square has \(H=(U+12)/2\), \(K=(U-12)/2\), and area \(A'=936r=U^2+144\), equal to the hexagon's. Choose hexagon and square vertical centers
\[
 c=\frac54,\qquad C=\frac{79-2U}{4},
 \qquad e=C+H-c-x=\frac12.
\]
This specifies no horizontal shift or ownership function on the plane. It does specify the vertical graph in its entirety.

The source width at \(y\) is the R08 piecewise-linear formula with \(z=|y-c|\), \(d_0=A'/3\):
\[
 P(y)=
 \begin{cases}
 2d_0/x,&z\le v,\\
 d_0(x+u-z)/(xu),&v\le z\le u,\\
 d_0(x-z)/(uv),&u\le z\le x,\\
 0,&z\ge x.
 \end{cases}
\]
The target width is \(Q(y)=A'\min(q,(H-|y-C|)_+)/(pq)\). The min break is at \(K\). Each host vanishes outside \((-27,27)\) in these period coordinates.

## Check of all transverse phases

For \(0\le t\le1/2\) keep the formally distinguished slots \(y_n=n+t,-y_n\), including the endpoints \(t=0,1/2\). Define
\[
 F_n(t)=\sum_{j\le n}\big(P(y_j)+P(-y_j)-Q(y_j)-Q(-y_j)\big).
\]
R08 §1's complete weighted matching condition is equality of total mass and the four nonnegative slacks
\[
  F_n+P(-y_{n+1}),\quad F_n+Q(-y_n),\quad
  P(y_n)-F_n,\quad Q(y_{n+1})-F_n .
\]
They suffice: take rightward g flow \(\max(F_n,0)\) along the plus edge, leftward g flow \(\max(-F_n,0)\) along the reverse minus edge, then match equal residual masses in each complete two-by-two id/h column. This constructs a vertical weighted allocation for each phase, not a plane matching.

Every slack and total discrepancy is continuous and piecewise affine in \(t\). The only possible breakpoints come from folding the vertex heights modulo \(1\) to \([0,1/2]\). Source heights \(c\pm24,c\pm18,c\pm6\) all fold to \(1/4\). Target upper tip and shoulder have heights \(C+H=103/4\), \(C+K=55/4\), which fold to \(1/4\). Lower tip and shoulder differ by the integer \(12\) and fold to \(155/4-U\). Exact comparisons give
\[
 0<\tfrac14<155/4-U<\tfrac12 .
\]
The four phases to check are therefore \(0,1/4,155/4-U,1/2\). The bound on supports lets one check \(n=-28,\ldots,28\), with zero tails.

The exact checker [level_flux_sharpness.js](level_flux_sharpness.js) uses field tuples for \(a+b r+c U+e r U\) over a positive rational denominator. It does not use a floating comparison in any assertion. Indeed \(\mathbb Q(r)\) signs follow by comparing the rational squares \(a^2,3b^2\) when the summands disagree in sign. The real quadratic extension has \(U^2=936r-144>0\), not a square in \(\mathbb Q(r)\) because its conjugate is negative. For \(A+B U\), if \(A,B\) have opposite signs, its sign is \(\operatorname{sgn}(A)\operatorname{sgn}(A^2-B^2 U^2)\); otherwise its sign is immediate. Thus BigInt addition, multiplication and rational sign tests give all inequalities exactly.

The executed result is \(4\cdot57\cdot4=912\) nonnegative slacks, of which 106 are exactly zero; the least positive slack is
\[
 (-941616r+39039U+2002rU)/12072>0.
\]
All four total discrepancies are zero identically as field elements. Affine interpolation proves every phase, not just the tested points. The endpoint formal double slots are valid one-sided limits since there are no horizontal rim jumps here. Equivalently, measurable arcwise choices of the above flow, integrated over \(t\), meet the older folded and signed central-band constraints.

## New scalar constraints do not remove it

The same exact program checks the cap inequality for either arithmetic branch, the shoulder capacity, both denominator-cleared sheared-tip and mixed-hole inequalities, and both sides of the one-label second-moment inequality. All are strict. For clarity the moment variance in period units is \(624(5/24)=130\); possible square-root comparisons are reduced to signs by taking the nonnegative part before squaring. A nonpositive cap length or mixed-height lower bound is treated as a vacuous necessary inequality, as in the proofs.

The four support maxima/minima also have the necessary signed envelope, directly from \(c+x=101/4\), \(C+H=103/4\), \(c-x=-91/4\), \(C-H=55/4-U\). The date-stamped physical exclusion in R25 is independent and stronger for this orientation; it is not derived from these sectional capacities. This example therefore separates vertical fractional transport, even with the added scalar geometry, from physical plane cover.

Reproduce with `node level_flux_sharpness.js`. The source was executed natively and saved and reread byte for byte; no Lean verification or new GitHub action is asserted.

## Robust open family, not a single-center accident

In period units the entire rectangle
\[
  1.24\le c\le1.26,\qquad .49\le e\le .51
\]
passes exact all-phase LEVEL-FLUX. The target center remains \(C=c+x-H+e\). Throughout this rectangle the interior phase breakpoints are
\[
 a=c-1,\qquad b=2-c-e,\qquad \gamma=c+e+37-U.
\]
The first two stay in \([.23,.27]\); the last stays in \([.29,.34]\), because \(38.43<U<38.44\) (square these rational bounds). Thus the only internal phase-order wall is \(a=b\), namely \(2c+e=3\). On each of the two resulting closed center polygons a width evaluated at a phase breakpoint is an affine function of \((c,e)\): any change of a width's linear branch can happen only at that breakpoint order wall, since all events were included and each endpoint remains on its indicated side of the interval \([0,1/2]\). The formulas agree at a wall by continuity. The same applies to every slack and total discrepancy. It therefore suffices to check the four rectangle corners and the two intersections of the wall with \(e=.49,.51\), where \(c=1.255,1.245\) respectively.

The exact [rectangle checker](level_flux_sharpness_rectangle.js) confirms all six vertices, totaling 6,384 capacity inequalities, of which 740 are exactly zero. All other slacks are strictly positive. All total discrepancies again vanish. Interpolation first over the chamber polygons and then over the phase intervals proves the whole rectangle. Since the new R26/27 scalar inequalities are strict at its center, a neighborhood of that center passes them at once as well. No quantum of approximate acceptance is needed.
