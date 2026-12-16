# Exact polygonal tail caps and a shear-slope obstruction

**Paper result for the proper-nondiscrete lane.** Use the already proved square/hexagon direct/reflected normal form, with the hexagon as source \(S\), square \(T\), and actual moves
\[
  1,\qquad g(x,y)=(x+a,y+d),\qquad h(x,y)=(x+b,-y),\qquad d>0.
\]
Let \(S_{\min},S_{\max},T_{\min},T_{\max}\) be the minimum and maximum heights of the two parents. Their full reflection-direction families are disjoint by [Round 04](../ROUND-04.md). No piece-boundary measure assumption is used.

## 1. Two geometric tail caps are tame, including asymmetric extensions

Put \(K_0=\max(-S_{\min},-T_{\min})\), \(L_0=-\max(S_{\max},T_{\max})\), and \(v=(a,d)\). Exclude the countable word saturation of all core and host boundaries, a meager set since every individual regular-closed boundary is nowhere dense. On its complement the closed-owner cover identities are ordinary Boolean matching identities \(s=1_S,\ t=1_T\); write \(u_0,u_g,u_h\) for the three source ownership indicators. For \(y>K_0\) the reflected edge is unavailable in both margins; the source and target identities therefore give
\[
 s(p)=u_0(p)+u_g(p),\quad
 t(p)=u_0(p)+u_g(p-v),\quad
 u_g(p)=\sum_{j\ge1}\bigl(t(p+jv)-s(p+jv)\bigr).
\]
The last expression telescopes upward and is uniformly a finite sum because the hosts are bounded and \(d>0\). The same identity, telescoped downward on \(y<L_0\), gives
\[
 u_g(p)=\sum_{j\ge0}\bigl(s(p-jv)-t(p-jv)\bigr).
\]
These formulas use only the absence of \(h\) at each height of the telescoping ray. The other source and target indicators follow from \(u_0=s-u_g\), the stationary label identity and the target cover. On each open cell of the finite arrangement of translated parent-side lines these expressions are constant, where initially defined on the dense generic set. Regular closure forces the whole relatively open cell into or out of each corresponding core according to that value: an opposite assignment on a nonempty open set would meet the generic set. Local closures across the finitely many arrangement sides are polygonal, so there are no closed bad points in either of these open caps.

They can be extended asymmetrically. On the source side above \(y>\max(-T_{\min}, K_0-d)\), the source reflected label is unavailable and its \(g\)-indicator equals the target \(g\)-indicator at \(p+v\), in the common upper cap. On the target side below \(y<\min(-S_{\max}, L_0+d)\), its reflected label is unavailable and its \(g\)-indicator equals the source one at \(p-v\) in the common lower cap. Thus the bad sets are contained respectively in the closed height bands
\[
 [L_0,\max(-T_{\min},K_0-d)]\quad\hbox{and}\quad
 [\min(-S_{\max},L_0+d),K_0] .
\]
This statement concerns the compact cores of the dissection, not a polygonal approximation. It does not show the middle bands tame.

## 2. Apex slopes and the direction of the direct move

Consider a parent with a unique highest vertex, and a relative-interior point of an incident apex side at a height above its highest other vertex. In the source also require \(y>K_0\), or in the target require the stronger \(y>K_0+d\). Consider its finite actual two-probe contact path supplied by [Round 05](../ROUND-05.md) on the dense generic side parameters. Any initial upward path in the cap must alternate \(1,g\), ascending by \(d\) every two steps until a terminal true rim point. Unaligned rims are excluded on the generic parameters (including parallel directions of the other host by the disjoint-family theorem). A terminal on the same side has the same signed horizontal jump and cannot be the other endpoint. Its opposite parallel side is below the highest-other-vertex height, and hence not an upward endpoint. Thus the path starts downward. For a source seed the first leg is \(1\), followed by \(g^{-1}\), and returns to \(p-v\) in \(S\). For a target seed the first leg is \(g^{-1}\); the extra \(d\) in the cap threshold ensures that the intermediate source point is still in the common upper cap, so the next leg is again direct, namely \(1\), and \(p-v\in T\). Forgetting this extra \(d\) would not be justified. Extend this implication to the whole indicated side portion by closure.

Write \(\lambda_{P,L},\lambda_{P,R}\) for the derivatives of the left and right horizontal endpoints of the upper tip of parent \(P\) as functions of height. Applying the preceding pointwise inward test to both tip sides gives
\[
                   \lambda_{P,R}\ \le\ \mu=a/d\ \le\ \lambda_{P,L}
\]
whenever their indicated common cap portions are both nonempty. There is no need to know the arithmetic class of \(a/d\).

## 3. Simultaneous shear-slope exclusion

Let \(u_S,u_T\) now denote the highest non-apex heights (not centered heights). Put \(z=\max(K_0,u_S,u_T)\) and
\[
 \ell_T=\max(0,\min(S_{\max},T_{\max}-d)-z),\qquad
 \ell_S=\max(0,\min(S_{\max},T_{\max})-d-z).
\]
If either is positive, both apex portions in §2 exist (in particular \(T_{\max}>K_0+d\)). In shear coordinate \(\xi=x-\mu y\) the direct moves preserve \(\xi\), and both upper-tip fiber intervals \(I_P(y)\) are nested as \(y\) increases: their left slope is \(\lambda_{P,L}-\mu\ge0\) and their right slope is \(\lambda_{P,R}-\mu\le0\). For the interval defining \(\ell_T\), geometric covering with no \(h\) for source \(y\) and target \(y+d\) then gives
\[
                        I_T(y+d)\subset I_S(y)\subset I_T(y).
\]
For example a source point at \(y\) goes to \(T\) at \(y\) or \(y+d\), whose sheared intervals are nested. A target point at \(y+d\) came from source \(y+d\) or \(y\), likewise nested (empty upper slices cause no problem). Over the shorter interval for \(\ell_S\) the same reasoning gives
\[
                        I_S(y+d)\subset I_T(y+d)\subset I_S(y).
\]

Let \(M_\lambda=|\lambda_{S,L}-\lambda_{T,L}|+|\lambda_{S,R}-\lambda_{T,R}|\).
For the first inclusion chain the difference of the two left affine endpoints has range contained in \([0,d(\lambda_{T,L}-\mu)]\), and the analogous right range has length \(d(\mu-\lambda_{T,R})\). The variation of these differences over the whole interval is their absolute slope difference times \(\ell_T\). Adding removes the unknown shear. The second chain similarly removes the shear in favor of the source slope width. Thus every candidate must satisfy both exact inequalities
\[
 \ell_T M_\lambda\le d(\lambda_{T,L}-\lambda_{T,R}),\qquad
 \ell_S M_\lambda\le d(\lambda_{S,L}-\lambda_{S,R}) .
\]
They are automatic if the corresponding common interval is empty. This is a continuous shape/placement obstruction: it does not discretize the center or bound any horizontal shift.

For direct integration with algebraic interval arithmetic, choose the reduced hexagon phase \(0\le\theta\le\pi/6\), put \(x=\cos\theta,t=\sin\theta,u=(x+\sqrt3t)/2,v=(x-\sqrt3t)/2\), and let \(p\ge q>0\) be the absolute two vertical square-side projections. The ordered absolute tip slopes are \((\sqrt3x+t)/(2v),(\sqrt3x-t)/(2u)\) and \(p/q,q/p\), respectively. Relative tilt signs can be safely forgotten by taking the **minimum** mismatch, obtained by pairing the ordered magnitudes, by the elementary rearrangement inequality for absolute differences. If \(v>0\), multiplying by \(2uvpq>0\) gives the equivalent necessary weaker pair
\[
 \ell_T M\le 2duv(p^2+q^2),\quad \ell_S M\le d\sqrt3pq,
\]
where \(M=up|q(\sqrt3x+t)-2vp|+vq|p(\sqrt3x-t)-2uq|\).
For a closed interval box reaching \(v=0\) use only valid outward inequalities or rely on the separately excluded horizontal phase, rather than divide by zero. The two bounds apply without an area-zero frontier hypothesis and are not at this point a proof of a uniform numerical period threshold.
