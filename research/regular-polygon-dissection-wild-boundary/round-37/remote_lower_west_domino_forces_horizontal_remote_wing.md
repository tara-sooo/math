# With the lower cap on the west domino, the remote apex is tangent to the bottom

**Theorem.** In the one-remote equilateral-triangle/square model normalize as in [the upper-cap obstruction](adjacent_remote_upper_cap_cannot_have_foreign_domino.md): \(O=(0,0)\) is the near square corner, \(c=(1,0)\) the remote's only actual (adjacent) corner, \(F=(1,1)\), \(C=(0,1)\). Assume the four actual square vertex lists are singletons. If the lower nonremote \(Z\) owns \(O,C\), then **the remote apex is on the bottom side and one of its true incident edges is tangent to that side**. Thus when every true apex is in the interior of the square, the only surviving one-remote single-corner arrangement has the *lower* nonremote on the top domino \(C,F\) and the upper nonremote at \(O\). This paper does not exclude that other arrangement or the stated tangential endpoint.

## Two compulsory interpretations of the same bottom mark

Use the remote's placement as common coordinates in the square \(Q\), so its material is unchanged; its forward isometry is the identity. Write \(\widetilde S=f_iS\), \(Y=(x,y)\) for its tip. By the [adjacent-corner cap estimates](single_remote_bad_continuum_and_corner_transfer.md), its inward axis is at angle \(\theta\), \(25^\circ<\theta\le30^\circ\), \(0\le x<.059,\ 0\le y<.13\). Let \(\delta=30^\circ-\theta\). When \(\delta=0\), containing \(c\) in the true cone forces \(y=0\), proving the announced conclusion. Suppose \(\delta>0\). The lower incident source edge meets the bottom at \(T'=(s,0)\), \(s=x+y\cot\delta\in[0,1]\), and the true baseline meets the right at \(E'=(1,z)\), \(z\in[0,1]\). Lower-cap geometry gives
\[
             T',c,E'\in A_Z\quad\text{in the source placement }
                       \widetilde S.                              \tag{1}
\]
This is the closure of the lower compulsory caps beyond the bottom or right support, not an identification of entire portions inside \(Q\).

In the **target** square the entire bottom is covered by the near owner \(Z\) and the corner owner \(i\): the third material's connected exclusive rim arc contains \(F\) and cannot enter the open bottom without passing its absent endpoints \(O,c\). The open bottom from \(O\) to \(T'\) is outside \(\widetilde S\), hence inaccessible to material \(i\). It follows that
\[
                        [O,T']\subset A'_Z .                       \tag{2}
\]
Here \(s>.39\) by the same cap estimate; positivity would suffice to identify the supporting line. Also the opposite endpoints \(O,C\) are both exclusive to \(Z\), so \(Z\) owns the full west side, and both of its inverse endpoints lie in the actual remote core by the [foreign-corner gate](single_far_corner_excluded.md). Crucially, (1) and (2) require the **same** value of \(s\) in the two different placements.

## The full bounded placement tests

Use fixed source coordinates \(V=(0,h)\), \(W=(-r,0)\), \(Z=(r,0)\) for the remote, upper and lower tips respectively. Keep \(D=O_*+[0,1]a+[0,1]b\), \(O_*=da+eb\), \(a=(\cos\phi,\sin\phi), b=(-\sin\phi,\cos\phi)\). With that preceding orientation the inverse remote-source points of \(c,T',E'\) are
\[
 X=O_*+a,\qquad T=O_*+a+(1-s)b,\qquad E=O_*+(1-z)a .
\]
Take \(G(X_1,X_2)=P+X_1u+X_2n\) for the inverse lower motion, with \(n\) either unit perpendicular to \(u\); \(D_Z=GQ\). Put \(P_2=P+n,\ L_1=P+su\). There exists a true source switch \(p=(w,0)\in K\) on the baseline. Equations (1)–(2) give the following joint necessary conditions:
\[
 \begin{gathered}
 V,P,P_2,p\in D;\qquad P,P_2,X,T,E,L_1\in S;\\
 Z,p,X,T,E\in D_Z;\qquad T\in[V,Z],\quad E_y=0,\quad 0\le s,z\le1 .
 \end{gathered}                                                     \tag{3}
\]
If the inverse of the nondegenerate target arm (2) is **not** on a true source supporting line, then its relative interior lies in \(\operatorname{int}S\). The arm is a true lower frontier there and every such frontier point belongs to \(A_i\) by one-remoteness (the other pair shares \(i\) everywhere). In particular
\[
                            L_1\in D .                              \tag{4}
\]
If the arm is on a true supporting line it cannot be on \(Z\)'s opposite side, by nonremoteness. If on the baseline \([W,Z]\), then \(u_y=0\) and \(Z\) lies on \(G(\mathbb R\times\{0\})\):
\[
                   u_y=0,\quad (G^{-1}Z)_y=0 .                     \tag{5}
\]
The [fixed checker 7955b1d0](https://github.com/tara-sooo/math/blob/7955b1d0a8b3f9972249656aed09a85cc84f3cb3/research/regular-polygon-dissection-wild-boundary/round-37/check_lower_west_domino_forced_tangency.py) excludes (3)+(4) and (3)+(5) independently with [the same immutable Bernstein helper](https://github.com/tara-sooo/math/blob/1da37ddf68e006e1948abb351a72c95f725d0de6/research/regular-polygon-dissection-wild-boundary/round-37/check_remote_zero_corner_bad_segments.py). The affine unknowns are \(P_x,P_y,d,e,s,z,w\), with enclosing absolute bounds \(1,2,3,3,1,1,1\); the actual coordinates \(P_x,P_y,w\) use the tighter triangle box. All products have bidegree at most \((2,2)\) in the two quarter-turn half-angle coordinates after clearing the positive denominators. \(X,T,E,L_1\) are true host points in any realization, and the input radical floors still fit well within the \(40/2^{18}\) true-row margin. Per-operation integer enclosures and nonnegative bounded dual weights, not numerical LP output, finish the charts.

Visited node pairs (negative/positive perpendicular) for \(u\)'s four quadrants:
~~~
                  q0       q1       q2         q3
(3)+(4)        131/79    41/43    117/123    1541/517
(3)+(5)         17/89     7/7      37/15       17/111
~~~
For (4) there are 2,592 nodes, 1,300 certified leaves, depth at most 17. For (5) there are 300 nodes, 154 certified leaves, depth at most 14. Each fixed replay covers the full four quadrant and both orientation choices. The only remaining alignment of \(Z\)'s true edge is along \([V,Z]\).

## A single forced right-cap collision eliminates that alignment

Return to the common remote coordinates \(\widetilde S,Q\) and put \(e_0=(\cos\delta,-\sin\delta)\), \(n_0=(\sin\delta,\cos\delta)\), \(L=2/3^{1/4}\). The lower tip is \(Z_0=Y+Le_0\). The aligned lower tip in the target is \((b_0,0)\) and points left toward its owned foreign corner \(O\). It owns \(C\) as well, hence \(1/\sqrt3\le b_0\le1\) by the \(60^\circ\) aperture at this tip. Orientation in the common coordinates is now forced:
\[
     G_0(z)=P_0+z_x e_0+z_y n_0,\qquad P_0=Y+(L-b_0)e_0 .
\]
Indeed the inverse leftward ray leads from \(Z_0\) toward \(Y\), and the inverse positive ordinate must point into \(\widetilde S\), since \(G_0(C)\) is also a true point of the lower label and \(P_0\) lies in the relative interior of \([Y,Z_0]\). The gate at \(O\) gives \(P_0\in Q\). **The whole source segment \([Y,P_0]\) actually belongs to \(i\)**: its interior precedes \(G_0(O)\) on the lower inverse-square boundary line, so is outside \(G_0Q\), and this true side is covered by its two endpoint materials. Since the remote is fixed, the segment belongs to \(A'_i\) in the target as well.

Choose \(R\) in the relative interior of \([Y,P_0]\) so that \(d_0=L-b_0+R_x=1.02\). The range contains this value strictly: the lower endpoint is \(L-b_0+x<1.52-.577+.059<1.002\), while the upper endpoint is \(x+(L-b_0)(1+\cos\delta)\ge(L-1)(1+\cos5^\circ)>1.03\), using \(L>1.519,\ \cos5^\circ>.996\). As \(P_0\in Q\) and \(\delta>0\), we have \(0<R_y<.13\). Now
\[
                    G_0(R)=Y+d_0 e_0+R_y n_0
\]
is strictly inside the source triangle: in these coordinates the positive normal depth is bounded above by \(\sqrt3\min(d_0,L-d_0)>.8\). Its first global coordinate is at least \(1.02\cos5^\circ>1\). Thus \(G_0(R)\) lies in the **open compulsory lower right cap** \(\operatorname{int}\widetilde S\cap\{X_1>1\}\subset U_Z\). Transport gives \(R\in U'_Z\), impossible for \(R\in A'_i\). No boundary point has been treated as area-bearing and no access arc through a bad contact has been invoked. This finishes the exclusion for \(\delta>0\).