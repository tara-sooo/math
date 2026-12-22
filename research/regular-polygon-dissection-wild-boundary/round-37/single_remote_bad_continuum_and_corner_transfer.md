# One remote triangle core: its triple continuum and a forced reentrant-corner transfer

**Scope.** In a hypothetical three-core dissection of the unit-area equilateral triangle \(S\) and the unit square \(Q\), at most one core meets its opposite true triangle side [by the two-remote exclusion](triangle_square_at_most_one_opposite_contact.md). Here assume that one does. This note gives physical necessities, **not** the exclusion of the remaining case. It makes no orientation, area-zero boundary, accessibility, or finiteness assumptions. It does not apply to arbitrary fractional allocations.

As usual \(A_a=\overline{U_a}\) are the three regularized materials in the triangle, \(U_a=\operatorname{int}A_a\) their disjoint connected open interiors, \(F_a=\partial A_a\), and \(B_a\) their intrinsic closed bad sets. At a good frontier point there is a two-sided local Jordan chart. The material isometries are \(f_a\) and \(A'_a=f_aA_a\subset Q\); \(v_a\) is the true triangle tip exclusive to \(A_a\), \(y_a=f_a v_a\). Write \(L=2/3^{1/4}\) for the triangle side, \(h=3^{1/4}\) for its altitude. An **actual remote** \(i\) has \(A_i\cap[v_j,v_k]\ne\varnothing\). Geometric contact of the square mask alone is not enough.

## 1. The entire source triple continuum is bad for the remote material

Write \(K=A_i\cap A_j\cap A_k\). The [source arm theorem §§2–3](triangle_square_physical_source_arms.md) gives \(A_j\cap A_k=K\) in the remote case, and every member of \(A_i\cap[v_j,v_k]\) is bad for \(i\). In \(\operatorname{int}S\setminus A_i\) the two other open colors form a disjoint partition. Suppose \(q\in K\cap\operatorname{int}S\) is good for \(i\). Choose its two-sided local Jordan chart inside \(\operatorname{int}S\). Its open side outside \(A_i\) is connected and is contained in \(U_j\sqcup U_k\). It meets both of these, since \(q\in\overline{U_j}\cap\overline{U_k}\) and neither open color meets \(A_i\). This is impossible. Thus all the interior triple points are bad for \(i\). A true rim triple point on one of \(i\)'s *incident* sides would make the remaining label remote; a true vertex is exclusive. All rim triple points are therefore on \([v_j,v_k]\). The quoted bad-opposite-contact result completes
\[
                     A_j\cap A_k=K\ \subset B_i.                    \tag{1}
\]
The three exclusive source vertices and the [R14 ledger](../round-14/finite_contact_ledger.md) give one compact connected \(K\). If the source triple-bad locus contains no nondegenerate continuum, the [R34 finite-tree dichotomy](../round-34/genuine_triple_bad_dichotomy.md) says that \(K\) is a point or a finite tree with at most three arms, whose nondegenerate color intervals require different good labels. By (1) there are at most two such labels: \(K\) is then a point or a single compact Jordan arc, possibly split into two colored intervals. In this case \(K\cap\partial S\) is exactly one point. Indeed the rim counts \(r_i,r_j,r_k=2,1,1\), with three exclusive arcs, give one nonempty connected rim trace. The relative interior of any straight full-triple rim subinterval is bad for every color: a good local Jordan arc containing that line would occupy the only possible bank and exclude the other colors near such a point. A nondegenerate rim trace would therefore contradict the finite-tree regime. This last singleton statement is for **\(K\cap\partial S\)**, not for the possibly larger \(A_i\cap[v_j,v_k]\).

## 2. An adjacent foreign square vertex identifies a specific compulsory color

The [remote cap lemma](remote_caps_and_actual_unit_triple_bar.md) puts the apex and the opposite contact in diagonally opposite corner tiles. Let \(b\) be a square corner owned by \(A'_i\) adjacent to the apex's **near** corner. Use square symmetries to place the near corner at \((0,0)\), \(b=(1,0)\), and write \(Q=[0,1]^2\), \(y_i=(x,y)\). In this section use \(f_i\)-coordinates, writing \(\widetilde S=f_iS\), \(V=f_i v_j\) for the *lower* other triangle tip, \(W=f_iv_k\) for the upper one. This just chooses names \(j,k\), and includes a reflected \(f_i\). Let \((\cos\theta,\sin\theta)\) be the axis pointing inside \(\widetilde S\) from \(y_i\). Both coordinates are positive. Because \(b\) lies in the cone from \((x,y)\), \(\theta\le30^\circ\). Because the axis reaches altitude \(h\) in \(Q\), \(\cos\theta+\sin\theta\ge h\), and \(\sin\theta>(.399)\), \(\theta>23^\circ\), by the [elementary width estimate](triangle_square_no_three_opposite_hits.md). In particular
\[
  x\cos\theta+y\sin\theta\le \cos\theta+\sin\theta-h,\quad
  0\le x<.059,\quad 0\le y<.13.                                  \tag{2}
\]
For the displayed coarse bounds one may use \(h>1.316\), the increasing maximum \(\cos30^\circ+\sin30^\circ\) and \(\cos\theta\ge\sqrt3/2\).

Put \(\delta=30^\circ-\theta\); first suppose \(\delta>0\). The lower ray meets the bottom support at \(a=(t,0)\), where
\[
 t=x+y\cot\delta,\quad x\le t\le1,\qquad
 V=(X,Y)=(x+L\cos\delta,\ y-L\sin\delta),\quad X>1,\ Y<0 .
\]
The bound \(t\le1\) is precisely that the lower-ray half-plane contains \(b\). A true open tip collar also forces \(y>0\) here. The true triangle side opposite \(y_i\) meets \(X_1=1\) at \(z=(1,z_*)\), where
\[
 z_*=y+\frac{h-(1-x)\cos\theta}{\sin\theta},\qquad
                  2h-\sqrt3\ \le z_*\le 1.                         \tag{3}
\]
The upper bound is remoteness. The lower bound follows because \((h-\cos\theta)/\sin\theta\) decreases up to \(30^\circ\) in this range (derivative \((1-h\cos\theta)/\sin^2\theta<0\)). This is the segment \([V,W]\), not merely its supporting line: \(X>1\) and the other tip \(W\) must have first coordinate \(<1\), since \([V,W]\) meets \(Q\) but neither \(V\) nor \(W\) belongs to \(Q\). Thus \(z\in\widetilde S\cap Q\). In particular \(a,b,z\) all lie in \(\widetilde S\). The true triangle edges from \(y_i\) have positive first component and its far base reaches \(X_1=1\) just at \(z\).

Every point of \(\widetilde S\setminus Q\) satisfying \(X_1>1\) **or** \(X_2<0\) is in the same actual \(j\) cap: both violated supports have \(V\) on the exterior side, and each individual open half-plane cap of the triangle is connected. At ordinary interior points of those caps the material is genuinely \(f_i U_j\), even if the inverse-square mask of material \(k\) allows the same point. Consequently
\[
              [a,b]\ \cup [b,z]\ \cup\{V\}\ \subset f_i A_j.        \tag{4}
\]
Indeed every point on the indicated pieces is a limit of at least one of the two caps, using closure at their ends. This also follows by taking convex combinations with \(V\) for points on \(X_1=1\) or \(X_2=0\). The inclusion does **not** assert that the portions on the two square supports are all owned by \(A'_i\), or that the two segments are everywhere on \(F_j\). It does assert that this entire right angle and \(V\) must fit the **same** unit square \(D=f_i f_j^{-1}Q\). If \(i\) owns the far square corner as well, \(z=(1,1)\): its image triangle contains that corner while the altitude is attained in \(Q\), forcing equality in the maximizing direction. In this case (4) gives a complete unit side in material \(j\) in these coordinates, whether or not its relative interior belongs to material \(i\).

## 3. Exact area obstruction, including a restriction on the remote axis

Every triangle in a unit square has area at most \(1/2\): its signed doubled area is affine in each of its three vertices separately, so the maximum of its absolute value occurs for corner vertices. Apply this to \(a,z,V\) using (4). The signed doubled area is positive in the indicated order up to an overall orientation, giving the exact necessity
\[
              (X-t)z_*-Y(1-t)\ \le1.                               \tag{5}
\]
Equivalently, the two compulsory lengths at the true tip \(V\), towards \(a,z\) on its two true sides, satisfy
\[
 \frac{\sqrt3}{2}
 \left(L-\frac{y}{\sin\delta}\right)
 \frac{x+L\cos\delta-1}{\sin\theta}\ \le1.
\]
Their angle at \(V\) is \(60^\circ\). Formula (5) is useful even when (4) has only one positive wing at \(b\).

In particular \(t>.39\), and if \(i\) also owns the far corner then \(t>.50\). Indeed \(Y<0,\ z_*\ge 2h-\sqrt3>.9\) and \(X\ge L\cos7^\circ>1.507\); these bounds alone prove the first strict assertion, and \(z_*=1\) proves the second. For elementary rational checks \(1.31607<h<1.31608\), \(\sqrt3<1.73206\), \(L>1.519\), and \(1-(7\cdot22/(7\cdot180))^2/2>.9925\).

We obtain a short new actual-exclusion interval:
\[
        \boxed{25^\circ<\theta\le30^\circ.}                         \tag{6}
\]
If instead \(\theta\le25^\circ\), (2) has right-hand side at most \(\cos25^\circ+\sin25^\circ-h<.0131\). As \(\delta\ge5^\circ\), (2) bounds \(t\) from above by
\[
 .0131\,\max\{1/\cos\theta,\ 1/(\sin\theta\tan\delta)\}
 < .0131/(.399\cdot .087)<.38,
\]
contradicting \(t>.39\). The crude inequalities \(\cos25^\circ<.9064,\ \sin25^\circ<.4227,\ \tan5^\circ>.087\) follow, for example, from \(333/106<\pi<355/113\) and the ordinary alternating Taylor bounds (cosine through degree four, sine through degree five at \(25^\circ\), and \(\tan u>u\)). No numerical search or approximate feasibility verdict is used.

## 4. The reentrant \(270^\circ\) corner is a *physical* transfer; tangent and clipped cases

Let \(q=f_i^{-1}b\). If \(q\in\operatorname{int}S\), put \(d=\operatorname{dist}(q,\partial S)>0\). Inside the radius-\(d\) disk at \(b\) in the above coordinates, all points exterior to the closed northwest quadrant of \(Q\) at \(b\) are in those two violated support caps. Thus the entire punctured open \(270^\circ\) sector of that radius is in \(f_iU_j\), with the specific color \(j\) as in §2. This is not asserted to be the only part of \(U_j\). In particular \(q\in A_i\cap A_j\) and \(p=f_jq\in\partial A'_j\). The transported open sector about \(p\) is physically \(j\)'s own interior. The convex square contains its closure; the convex hull of a radius-\(d\) disk less an open quadrant contains the concentric disk of radius \(d/\sqrt2\) (the only missing circular cap is bounded by the chord between the two quadrant endpoints). Hence
\[
    \operatorname{dist}(p,\partial Q)\ge d/\sqrt2>0,\qquad
             p\in A'_j\cap(A'_i\cup A'_k).
\]
Any different material approaching \(p\) locally does so from the complementary closed \(90^\circ\) cone, in the precise orientation given by \(f_j f_i^{-1}\). If the original corner \(b\) is *exclusive* to \(i\) in the square, a sufficiently small northwest quarter-disk at \(b\) is filled by \(A'_i\). In that event at \(q\) the germs are exactly \(90^\circ\) of \(i\), \(270^\circ\) of \(j\), with no \(k\). The reflex germ survives under \(f_j\); the complement in the square need not be filled by just one color.

For \(\delta>0\) the alternative \(q\in\partial S\) occurs precisely when \(t=1\): the base height at \(b\) is strictly below the base at \(z\), and the upper ray lies above \(b\). Locally, the triangle half-plane has direction angles \([-\delta,\pi-\delta]\). Its strictly exterior-to-\(Q\) part adjacent to \(b\) gives an open sector of angle \(90^\circ+\delta\) of \(j\); the northwest quarter-disk is **not** all available to \(i\), as a positive sector of angle \(\delta\) of that quarter lies outside the triangle. Thus in this clipped case the square corner \(b\) cannot be exclusive to \(i\); it has another actual square owner by closedness. No interior-\(q\) conclusion is applied here.

Finally \(\delta=0\) requires \(y=0\) since \(b\) lies in the cone. The lower true side is tangent to the bottom side. The interval \([y_i,b]\) is then actually owned by \(A'_i\): both ends are owned and its preimage lies on the incident true side where the remote material's trace is a single tip prefix by [the exact source rim ledger](triangle_square_physical_source_arms.md). Its length is \(1-x>.94\) by (2). Beyond \(b\), the remaining lower true side belongs to the compulsory \(j\) cap; \([b,z]\) is in its closure as before. This endpoint case satisfies (6); no exit parameter \(y/\sin\delta\) is assigned to it.

## 5. Stationary current on the remote bad set, with an exact small convex test

There is also an exact relation, pointed out by the square-topology researcher:
\[
                    B_i=B_j\cup B_k\qquad\text{in }S .               \tag{7}
\]
Every point of \(B_j\) is bad for another label by WILD-LOCUS. If this other label is not \(i\), the point is in \(K\), and (1) puts it in \(B_i\) anyway. The argument for \(k\) is identical. Conversely every point of \(B_i\) requires another bad label. This equality of **entire** closed sets does not assert \(B_j=B_k\), or the analogous relation in the square.

Normalize coordinates by label \(i\) and set \(g_l=f_i^{-1}f_l\) for \(l=j,k\), \(B=B_i\). At every \(x\in B\), its target site \(f_i x\) is bad for \(i\) and hence for at least one other label \(l\). The site \(x'=f_l^{-1}f_i x\) belongs to \(B_l\subset B\), with \(g_lx'=x\). Thus every point of the nonempty compact \(B\) has a backward two-move continuation in \(B\), **using a genuine bad incidence on both tags**. Choose an infinite backward trajectory and take a weak subsequential limit of its empirical probabilities, retaining the labels on individual steps. Compactness and the telescoping endpoint discrepancy \(O(1/N)\) give finite nonnegative measures \(\mu_j,\mu_k\) such that
\[
  \mu_j+\mu_k=(g_j)_*\mu_j+(g_k)_*\mu_k,\quad
  \mu_j(B)+\mu_k(B)=1,\quad
  \operatorname{supp}\mu_l\subset B_l\cap g_l^{-1}B .
\]
No area is assigned to a frontier, and the two masses need not both be positive. Loops, periodic paths and point masses are allowed.

Put \(V=S\cap f_i^{-1}Q\), \(H_l=V\cap f_l^{-1}Q\cap g_l^{-1}V\). Each \(H_l\) is a computable compact convex polygon, possibly a segment, point or empty. The preceding support is in \(H_l\). With the squared norm taken about any chosen common origin, form
\[
     T_l(z)=\big(g_l z-z,\ |g_l z|^2-|z|^2\big)\in\mathbb R^3 .
\]
Although the potential is quadratic, **this vector is affine in \(z\)** for every rigid map, including a reflection or glide. Integrating the two coordinate functions and the squared norm in the preceding balance gives
\[
            0\ \in\
          \operatorname{conv}\bigcup_{l=j,k}
                   T_l\big(\operatorname{vert}H_l\big).             \tag{8}
\]
Empty polygons contribute nothing; a point or a segment contributes its extreme points. Thus one finite fixed-pose convex-hull test (three unknown separating coefficients) can disqualify a candidate without knowing any mass or length of its boundary. A witness to failure is a potential \(a\cdot z+b|z|^2\) whose increase under both legal moves is strictly positive on their respective polygons. Formula (8) is only necessary. The use of \(g_l^{-1}V\) is important: it is the return of a bad point to \(B\), not a generic square-mask hit. Tighter finite polygonal outer approximations to the same actual sites can also be used when they are proved.

For example, if both \(g_l\) are nonidentity direct rotations with different centers \(c_j,c_k\) and angles \(\gamma_j,\gamma_k\), set \(d=c_j-c_k\). For a positive-mass label \(l\), its input barycenter \(\bar z_l\) belongs to \(\operatorname{conv}(B_l\cap g_l^{-1}B)\subset H_l\) and necessarily
\[
          \bar z_l\in c_l+R_{-\gamma_l/2}\mathbb R d .
\]
Indeed the two integrated displacement vectors sum to zero, while the difference of the two quadratic moments is twice the sum of their inner products with their rotation centers. Each integrated displacement is therefore perpendicular to \(d\). The linear map \(R_\gamma-I\) is a nonzero scalar times \(R_{\gamma/2+\pi/2}\), giving the line stated. If only one mass is positive then its barycenter is exactly its rotation center. These are pose restrictions on the actual one-remote branch, not claims of recurrence of a specific true corner, absence of finite orbits or sufficiency for dissection.

**Boundary of the result.** The argument eliminates adjacent-corner remote axes at or below \(25^\circ\), forces an explicitly colored two-arm cap and gives a finite geometric test (5) on the surviving open angular range. It does not show that an admissible axis or a surviving nominal pose has a three-piece dissection. The cases of a single remote core and of no remote core are not closed here.