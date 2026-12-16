# Direct caps exclude simultaneous opposite side pairs

**Paper-level continuum obstruction in the proper-nondiscrete square–hexagon lane.** Normalize the hexagon side to one, its equal-area square as target, and the three actual moves to
\[
                    1,\quad g(x,y)=(x+a,y+d),\quad h(x,y)=(x+b,-y),
                 \qquad d>0,\quad a/b\notin\mathbb Q .
\]
No assumption on rectifiability, measure of the seams or physical orbit finiteness is used. The direction families of the two hosts, also after reflection, are disjoint by [R04](../ROUND-04.md). This result restricts continuous centers and orientations without an angle census or a horizontal bound on \(a,b\).

Let \(c,C\) be the signed heights of the hexagon and square centers, \(x,H\) their vertical halfheights, and \(v,K_Q\) the smaller positive centered shoulder height of the hexagon and the square's intermediate centered vertex height. In the usual phase coordinates,
\[
 v=(x-\sqrt3\sin\theta_H)/2,\quad H=(p+q)/2,\quad K_Q=(p-q)/2,
 \qquad p\ge q>0
\]
with \(p,q\) the absolute vertical components of the two perpendicular square sides. At heights above \(c\) a pair of opposite nonhorizontal hexagon faces has both of its upper endpoints at or above \(c+v\), one at that lower value. Likewise the square has an opposite face pair whose upper endpoints are at \(C+K_Q\) and \(C+H\). This follows by listing the cyclic vertex heights \(x,u,-v,-x,-u,v\) and \(H,K_Q,-H,-K_Q\). The stated opposite faces are the two side bands joining a positive intermediate vertex to the opposite negative intermediate vertex.

## 1. A finite direct-cap path test

Put \(K_0=\max(x-c,H-C)\). At every point of either placement with \(y>K_0\), the reflected edge is impossible, in both directions: it would have height \(-y\) below the other polygon. A perpendicular two-probe owner difference at a generic point of an actual side in that cap can therefore use only the two direct labels as long as it stays in the cap. This finite path observation has the following consequence:

> For a side \(E\), suppose no actual nonzero power of \(g\) sends its supporting line onto its opposite line. Then every relative-interior side point at height \(y>K_0\) in the **source**, or \(y>K_0+d\) in the **target**, has its translate by \(-(a,d)\) in the same host.

Here are details, so no bounded full graph orbit or measurable germ return assumption is needed. At an ordinary point \(z\) of \(E\), choose two nearby generic probes, one on each side of the true rim, with the inside assignment designated positive. Generic points avoid the actual countable saturation of the compact piece and host frontiers, so their framed arrays each satisfy the exact one-owner matching. Compare their arrays: an edge where the assignments differ gives a signed difference, directed according to its sign between the source and target copies. A vertex with the same host bit in the two probes has equal entering and leaving difference degrees, at most one each. A vertex with different host bits is a degree-one endpoint with its sign fixed by the placement and the host-bit difference. The rim starting point is such an endpoint.

At an internal cap vertex, nonbacktracking forces the other of the two available direct labels. An upward continuation advances the height by \(d\) at every two steps and hence cannot escape indefinitely inside the bounded hosts, or leave this upper cap through its lower cut. A terminal vertex would have to be on a true rim. The only possible frames in this upward sequence are actual powers of \(g\) with placement tags. Generic side parameters avoid all their intersections with nonparallel true sides and vertices: each nonparallel intersection eliminates at most one parameter for each word. Parallel target sides are forbidden by the earlier direction theorem. A terminal occurrence at the same source side has the same sign as the starting endpoint, because these frame maps are translations, and is therefore impossible; a terminal occurrence at the opposite parallel side is excluded by hypothesis. The identical reasoning holds with target and source roles switched for a target-side seed. More concretely one only needs a finite prefix length to get above both hosts, and takes the original perturbations sufficiently small to preserve all of its indicated high-cap clearances and host-bit decisions.

The path must consequently start downward. From a source seed the first edge is the identity, so its intermediate target vertex has the same cap height. From a target seed the first edge is inverse \(g\), so the extra \(d\) in the target threshold is needed to keep its intermediate source vertex in the cap. At that intermediate vertex there is no terminal (no parallel rim of the other host and generic nonparallel avoidance), so the second edge is forced to be the other direct label. The returned coordinate is \(z-(a,d)\) in the original placement. This position may be below the cap in the source-seed case. Pass to the limit of the probes, then use closure to include all side parameters with the indicated strict cap height. This proves the test.

If both opposite faces of one host have open portions above its respective threshold and the no-power hypothesis holds, \(-(a,d)\) points into both their supporting half-planes. The two opposite inequalities thus force \(g\)'s displacement tangent to these sides.

## 2. The arithmetic dichotomy

Work temporarily in period units, so the displacement is \((a/d,1)\). Write \(\mathbb K=\mathbb Q(\sqrt3)\).

* All scaled hexagon vertices have horizontal coordinate in \(\sqrt3\,\mathbb Q\) and vertical coordinate in \(\mathbb Q\), by the generic \((J,Y)\) description of [R06](../ROUND-06.md), §3.2. This also holds for the symmetric vertex-up phase, and for the horizontal-sided phase with its established period relation. Its centered apothem-diameter normals \(n\) are sums of consecutive vertices and belong to \(\mathbb K^2\). For a nonhorizontal side \(n_x\ne0\). A power of the direct shift identifying this supporting line to its opposite would give \(k\,n\cdot(a/d,1)=\pm |n|^2\) for a nonzero integer \(k\). Neither this nor tangency is possible if \(a/d\notin\mathbb K\).
* A distinguished square side is \((U,k)\) up to coordinate signs, with \(k\) a nonzero integer, \(U^2=A/d^2-k^2\), and \(\mathbb K\ni A=3\sqrt3/2\). [R05](../ROUND-05.md), §5.1, gives this actual-side condition, and the established vertical arithmetic gives \(d^2\in\mathbb Q\). Thus \(U\notin\mathbb K\) because \(U^2\) has a negative conjugate. The two unnormalized face normals are \((U,k),(-k,U)\), up to signs or reversing the square orientation. If \(a/d\in\mathbb K\) and \(a\ne0\), neither normal dot product with \((a/d,1)\) lies in \(\mathbb K\); hence neither tangency nor a power sending a supporting line to its opposite is possible (the separation in unnormalized dot products is \(p^2/d^2+q^2/d^2\in\mathbb K\)).

Combine with the direct-cap test:
\[
 \begin{array}{ll}
 a/d\notin\mathbb K:& K_0-c\ge v,\\
 a/d\in\mathbb K:& K_0+d-C\ge K_Q.
 \end{array}                                                     \tag{2.1}
\]
For otherwise the two specified opposite faces are high, and the test forces tangency in the arithmetic class where it is impossible. This works even when \(K_0\) is below a center or there are arbitrary wild orbits elsewhere. It does not require a quantitative bound on the direction of \(g\).

## 3. Signed-center reduction and explicit continuum bounds

A normalization with \(c>0>C\) is impossible. Let \(r_S=x+c\), \(r_T=H-C\) be the far support distances at the positive source and negative target ends. The source top must have a mate, giving \(r_S\le r_T\) since every inverse move has vertical output at most \(r_T\). The target bottom must have a preimage, giving \(r_T\le r_S\) since both direct moves preserve or increase height and the lowest reflected height available is \(-r_S\). Thus \(r_S=r_T\). Above a signed height \(z\) strictly between \(\max(C+H,x-c)\) and \(r_S\), a source point has only \(h\) as a geometric option. Below \(-z\) a target point has only \(h^{-1}\) as an option. Exact closed covers then identify the two nonempty open-ended caps by reflection and translation. A source true side subinterval inside its cap would have to match a reflected target side subinterval, contradicting disjoint reflection-direction families. This argument also works for caps whose outer tip is a horizontal side.

For a second valid normalization postcompose target moves by \(g^{-1}\), so the old second label is now fixed. Recenter the new reflection line \(y=-d/2\) and negate the vertical coordinate, giving the same upward-step form, with
\[
          (c',C')=(-c-d/2,\,-C+d/2),\qquad (a/d)'=-a/d .
\]
The center pair can be chosen with \(c\ge-d/2\), \(C\ge0\): if \(C<0\), the first exclusion forces \(c\le0\), and the second normalization works; if \(c<-d/2\) with \(C\ge0\), the second normalization would have forbidden signs unless \(C\le d/2\), in which case it again works. Thus the arithmetic class of the two cap tests is unchanged when applying both normalizations. In original coordinates the second cap left sides are
\[
 K_0'-c'=\max(x+2c+d,H+c+C),\qquad
 K_0'+d-C'=\max(x+c+C+d,H+2C).
\]

In the chosen \(c\ge-d/2,C\ge0\) normalization the exact signed support inequalities give
\[
              C+H=c+x+e,\qquad 0\le e\le d .
\]
Indeed \(S_{\max}\le \max(T_{\max},-T_{\min})=T_{\max}\), and \(T_{\max}\le\max(S_{\max}+d,-S_{\min})=c+x+d\) because \(c\ge-d/2\). Put
\[
 z=x-H+e,\qquad k_0=\max(x,2H-x-e).
\]
Then \(C=c+z\), \(K_0=k_0-c\), and the branchwise cap bound (2.1) implies the simple single inequality
\[
                  2c\ \le\ k_0+\max(-v,\ q-x-e+d).                 \tag{3.1}
\]
The geometric overlap required for label \(h\) gives also \(c\le H-e/2\) by \(c+C\le x+H\). Both bounds are analytic in continuous phase/placement data, with no rounding of periods or centers.

Finally the supported fractional allocation of [R08](../ROUND-08.md) gives a useful **one-label** second-moment bound, sharper than spending \(d\) on all folded area. Put \(\sigma_H^2=5/24\) and \(\Delta=\sqrt3/8-\sigma_H^2>0\). The difference of raw target and source vertical second moments is exactly \(2cz+z^2+\Delta\). Only label \(g\) can change \(y^2\), by \(2dy+d^2\). Bounding its unknown density by one and the source positive/negative first moments by Cauchy–Schwarz gives, for any \(D\ge d\),
\[
 -D(\sqrt{c^2+\sigma_H^2}-c)
 \ \le\ 2cz+z^2+\Delta
 \ \le\ D(\sqrt{c^2+\sigma_H^2}+c)+D^2 .                         \tag{3.2}
\]
For the lower side use \((-(2dy+d^2))_+\le2d(-y)_+\); for the upper use \((2dy+d^2)_+\le 2d y_++d^2\). Both capacities are monotone as \(d\) increases to \(D\). This bound, (3.1), and the four [signed Hall cuts](../ROUND-08.md), §5.1, are necessary on a reduced continuum parameter box \((\theta_H,\theta_Q,c,e)\) with the last parameter in \([0,d]\). No uniform numerical improvement is claimed here without a separate certified proof. In particular this does not complete exclusion of periods near \(0.04\).
