# For three strictly interior tips the remaining single-adjacent lower domino must be direct relative to the remote

Consider the triangle–square model with a unique actual remote \(i\), its only actual square vertex the adjacent \(c=(1,0)\), near vertex \(O=(0,0)\), and **all three actual triangle tips strictly inside the square**. Write \(F=(1,1), C=(0,1)\) and use \(i\)'s placement as the common coordinates when discussing the sign of an isometry. By [the opposite cap exclusion](adjacent_remote_upper_cap_cannot_have_foreign_domino.md) and [the western-domino result](remote_lower_west_domino_forces_horizontal_remote_wing.md), the lower nonremote \(Z\) owns \(C,F\); the upper nonremote \(W\) owns \(O\). All four true square vertices are exclusive. Here we prove that **the movement of \(Z\) relative to \(i\) preserves orientation**. This does not constrain the sign of \(W\)'s movement or exclude the direct lower movement.

## Physical segments and a fixed division of the west side

The top side belongs wholly and exclusively to \(Z\). The west side has a true two-color split at height \(t\), with \(W\) below and \(Z\) above: \(i\)'s one exclusive open arc contains \(c\) and cannot pass \(C\) or \(O\); relative-only endpoints and the true crosscut argument give the real switch. The same bottom-mark reasoning as in the western-domino proof gives the **actual** bottom prefix \([O,(s,0)]\subset A'_W\), where \((s,0)\) is the remote triangle’s lower-ray/bottom crossing, \(s>.39\). Indeed the triangle misses the bottom before that point, \(Z\) has no exclusive point on this side, and closure gives its endpoint. Strictly interior remote apex implies \(0<\delta=30^\circ-\phi<5^\circ\), by the [adjacent cap theorem](single_remote_bad_continuum_and_corner_transfer.md). No source-ray overlap at \(\delta=0\) is used.

Each of these true **nonremote-owned** closed portions pulls back inside \(S\cap D_i\) and actually into \(A_i\). For the marked foreign vertices use the pointwise foreign-corner gate. For an interval its supporting line cannot be a true source support: a nonremote cannot touch its opposite triangle side, and an incident supporting line would put its apex on the square rim, excluded here. Thus its relative interior is at interior-host physical frontier points of that material; each meets the remote because \(A_W\cap A_Z\subset A_i\). Apply closure at both ends. In particular the inverse full top bar belongs to the genuine remote material.

Use the fixed source coordinates
\[
 V=(0,h),\ W=(-r,0),\ Z=(r,0), \qquad
 D_i=O_*+[0,1]a+[0,1]b,\quad O_*=da+eb,
\]
where \(a=(\cos\phi,\sin\phi), b=(-\sin\phi,\cos\phi)\), \(h=3^{1/4}, r=1/h\), and \(G_i(q)=O_*+(1-q_y)a+(1-q_x)b\) is the inverse remote isometry. Thus its determinant is **negative** in these fixed source coordinates. Write \(G_l\) for the other inverse motions and \(D_l=G_lQ\). Let \(X=G_i(c)\), \(T=G_i(s,0)\in [V,Z]\), \(E=G_i(1,z)\in[W,Z]\) at the true right-cap/baseline intersection, \(0\le z\le1\).

### The upper cannot own nine tenths of the west

Suppose \(t\ge .9\). Write \(P=G_W(O)\), \(u,n\) for the inverse right/up unit directions. Then
\[
  V,P,P+su,P+.9n\in D_i,\qquad X,T,P,P+su,P+.9n\in S,\qquad W\in D_W.
\]
The true upper (source) cap beyond the top support has its two edge ends \(A=O_*+t_1b\in[V,W]\), \(B=O_*+t_2b\in[W,Z]\) in \(S\cap D_W\), \(0\le t_1,t_2\le1\). These are actual closure points of its upper cap. In remote coordinates the upper tip is above the top and to the left of the right support, the lower tip to the right of the right support and below the bottom, and the baseline meets \(Q\); the upper incident ray has angle between \(55^\circ\) and \(60^\circ\) and reaches the top strictly before the right. Hence both upper intersection ends are on the unit top edge. The [upper-wing checker 43bda314](https://github.com/tara-sooo/math/blob/43bda314be02a2e4176f8666411932237f1c0359/research/regular-polygon-dissection-wild-boundary/round-37/check_top_domino_upper_west_limit.py) excludes these conditions in all eight closed angular charts. It slightly *reduces* .9 to its lower \(2^{-18}\) grid value, which is a genuine point of the assumed closed wing. Thus
\[
                         t<.9.                                    \tag{1}
\]

### A return of the entire lower bar

If the lower isometry relative to \(i\) reverses orientation, parameterize it in fixed source coordinates by
\[
 G_Z(q)=P+q_xu+(1-q_y)n,\quad u,n\text{ unit perpendiculars}.
\]
Here \(\det(u,n)=-1\): in fixed source coordinates \(\det G_Z=-\det(u,n)\) and \(\det (G_i^{-1}G_Z)=\det(u,n)\). In particular \(P=G_Z(C)\) is the *inverse top-left*, not the inverse near corner, and belongs to \(S\).

The vertices \(P,P+u,P+.1n\) all belong to \(S\cap D_i\): the first two give the full top bar \(H\), and the third is on the actual upper end of the west side, by (1). Also \(V\in D_i\); \(Z,X,T,E\in D_Z\) by the genuine source lower caps. Identify the true **open right cap**
\[
 {\cal C}=\operatorname{int}S\cap\{b\cdot X_0<e\}\subset U_Z
\]
using \(X_0\) as its variable point. Its closure is the triangle with vertices \(Z,E,R\), where \(R=O_*+\rho a\) is the other intersection of the right support with \([V,Z]\). In remote coordinates the ordinate of \(R\) is \(-(1-s)\tan\delta\), so \(1\le\rho\le 1+\tan5^\circ<2\). Its three closed defining half-planes are \(b\cdot X_0\le e,\ (X_0)_y\ge0,\ \sqrt3(X_0)_x+(X_0)_y\le h\). The upper incident side does not cut this triangle: only tip \(Z\) is strictly beyond the right support.

The whole \(H=[P,P+u]\) is a physical subset of the remote. Send it forward using the remote isometry and back using the lower isometry. Its resulting segment
\[
                         H'=G_ZG_i^{-1}H
\]
must miss \({\cal C}\): otherwise \(G_i^{-1}H\subset A'_i\) would meet the open target \(U'_Z\). For a nondegenerate segment to miss the interior of a nondegenerate triangle, either both segment ends are weakly beyond a common one of the triangle's three supporting half-planes, or all three triangle corners are in one of the two closed half-planes of the segment line. This exhaustive five-way separation follows, for example, by the elementary separating-axis test on the Minkowski difference of the segment and the triangle: its possible supporting edge directions are just the four directions of their edges. It allows shared endpoints and coincident support lines.

The [fixed lower-return checker 685414ac](https://github.com/tara-sooo/math/blob/685414acbbdb11e1a350f290e2d6afeef30ee9a9/research/regular-polygon-dissection-wild-boundary/round-37/check_top_domino_reflected_lower_return.py) rules out (1) and these five possible separations. It tests the inverse .1 wing reduced by its last \(2^{-18}\) digit so the tested point is available. For the last two separating alternatives, pulling \(Z,E,R\) back to the original top-bar line uses the **downward coordinate** of \(G_Z^{-1}G_iG_Z^{-1}\) at those points. It is zero on the transferred line after changing from the target ordinate \(q_y\) to \(1-q_y\). The sign alternatives include both sides.

Both fixed files import the [integer Bernstein routines 1da37ddf](https://github.com/tara-sooo/math/blob/1da37ddf68e006e1948abb351a72c95f725d0de6/research/regular-polygon-dissection-wild-boundary/round-37/check_remote_zero_corner_bad_segments.py). For the upper system the seven affine coordinates are \(P_x,P_y,d,e,s,t_1,t_2\); for the lower one they are \(P_x,P_y,d,e,s,z,\rho\). Endpoints are in the true host, \(|d|,|e|<3\), \(s,z,t_1,t_2\in[0,1]\), \(\rho\in[0,2]\). Since \(\phi>25^\circ\) and \(\phi\le30^\circ\), the code conservatively retains \(0.42\le\sin\phi\le.5\). The bidegrees after clearing positive half-angle denominators are \((2,2)\) and \((4,4)\); the second file uses the corresponding degree-four midpoint weights and floor allowance \(2+4k+4l\) at coordinate subdivision depths \(k,l\). The radical rounding stays within \(40/2^{18}\): only \(h,r,\sqrt3\) enter, all coordinate changes are exact isometries, and the checked twice-moved endpoints lie in \(D_Z\), a unit square through \(Z\), so even non-host points used in the weak half-plane tests have norm \(<3\). The \(R\) parameter itself is exact and bounded; the approximate .1/.9 points only shorten genuine intervals. As before only nonnegative bounded integer Farkas weights with a verified positive lower Bernstein margin may close a box.

Fixed results: 8 upper charts contain 1,064 nodes and 536 certified leaves (maximum depth 16); 20 lower charts contain 3,128 nodes and 1,574 certified leaves (maximum depth 17). The lower node matrix in order the three cap facets and the two segment normals is
~~~
q0   221  133  683  975  191
q1   135   53   63   73   61
q2    17   33   59   37   17
q3    59   43  121  101   53
~~~
Both fixed code paths exit successfully only after the entire stated continuum has been covered. This is an orientation exclusion on the top-domino, three-interior-tips lane, not on the unrestricted full pair.