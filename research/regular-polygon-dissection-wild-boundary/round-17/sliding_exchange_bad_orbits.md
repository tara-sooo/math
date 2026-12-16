# Exact same-square infinite bad orbits on a single straight triple continuum

**Obstruction model, not a distinct-host counterexample.** There is an exact same-square dissection with three regular closed non-Jordan cores and connected interiors and complements, with no good-owner leakage on the bad locus, such that each placement has just one closed triple-contact continuum, a straight segment, and there are infinite **bad-only physical orbits**. Each full bad union is a single straight segment as well. The relative group consists of horizontal translations with nondiscrete closure in that line, not a full-plane-dense group.

## 1. The moving upper window

Take a square \(P=[0,W]^2\), \(0<y_0<W\), and choose \(a,b>0\) with \(a/b\) irrational and \(L=a+b\). Choose \(u,v\) satisfying
\[
               0<u<v,\qquad v-u>2L,\qquad v+L<W .
\]
For \(y_0<y\le W\), take a continuous \(p(y)\in[u,v]\) with full oscillation range near \(y_0\), for instance the midpoint plus half-amplitude times \(\sin(1/(y-y_0))\). The positive-height open source colors 2 and 3 are the strips
\[
 \{\,y_0<y<W,\ p(y)<x<p(y)+b\,\},\qquad
 \{\,y_0<y<W,\ p(y)+b<x<p(y)+L\,\}.
\]
The open color 1 consists of the open lower strip, both open upper margins to the left and right of the moving window, and the two open seam corridors at \(y=y_0\) with \(0<x<u\) or \(v+L<x<W\). These seam corridors are locally open in the plane in the union because the window endpoints stay inside \([u,v+L]\). Take the regular closures of the three open colors.

The upper colors are connected by continuous horizontal graph coordinates; their widths are fixed positive numbers. Each upper margin of color 1 is connected to the lower strip through its corresponding fixed corridor. The regular closures have exactly those open interiors: points on the moving graphs have other colors arbitrarily close, and at a point on \(y=y_0\) within the possible window one has both upper-window points and the lower domain approaching when appropriate. Points on the true rim are not ambient interior. Exact closed coverage follows from density of the union of the three open colors. Each complement is connected: for the complement of color 1 the open moving window above \(y_0\), including its internal split, meets the outside via an open top-rim interval. For the complement of color 2 or color 3, the lower strip reaches the outside at the bottom, and the other upper strip reaches the outside at its own top interval. Every open complementary component meets one of those connected domains by density, so none is hidden in the moving boundary.

Use \(f_1=\mathrm{id}\), \(f_2(x,y)=(x+a,y)\), \(f_3(x,y)=(x-b,y)\). At each positive-height level the two strips simply reorder: target color 3 has interval \((p(y),p(y)+a)\), and target color 2 has interval \((p(y)+a,p(y)+L)\). The moving window and color 1 are fixed. The same connectedness and exact-cover arguments apply in the target. Thus the regular closed sets transport by the original prescribed translations, not merely by a measure matching.

## 2. Closed bad and triple traces

All frontiers are locally finite Jordan walls away from the horizontal slit \(y=y_0\). On the slit the source traces of colors 2 and 3 are respectively
\[
       [u,v+b]\times\{y_0\},\qquad [u+b,v+L]\times\{y_0\},
\]
and color 1 is a frontier there throughout \([u,v+L]\times\{y_0\}\). The analogous target traces follow by changing the order as above. Every point in the relative interior of each described trace is an actual point of non-local connectivity of its indicated frontier. Here is a direct check, to distinguish actual from merely closed bad membership.

For each indicated frontier and interior trace coordinate \(x\), one of its graph endpoints \(p(y)+c\) ranges over \(x\) at a phase with \(p\) strictly between \(u,v\). This uses \(v-u>L\), so the two graph-endpoint ranges for each color overlap and cover the interior of its trace. Choose another phase for \(p\) at which **all** graph endpoints of that same frontier avoid \(x\); there are only finitely many forbidden values of this phase. In a small fixed ball about \((x,y_0)\), arbitrarily low intervals of heights above \(y_0\) have two end heights at that other phase (so there is no frontier in the ball there) and an intermediate height at the passing phase, giving a frontier point tending to \((x,y_0)\). The intervening relatively clopen strips of the frontier in the ball omit \((x,y_0)\) but accumulate there, preventing local connectivity. Endpoints belong to the closed bad sets by closure. Conversely away from the displayed traces the frontier is either absent there or locally an ordinary graph or straight segment. This proves that the displayed traces are exactly the individual closed bad loci in the source, and similarly in the target.

The total bad union is \([u,v+L]\times\{y_0\}\) in both placements, and every closed owner of a point in that union is bad there. The full closed triple contacts, which equal the triple bad sets in this example, are exactly
\[
                    [u+b,v+b]\times\{y_0\}\quad\text{and}\quad
                    [u+a,v+a]\times\{y_0\}.
\]
There is no triple point off the slit since the three moving graph levels are strictly separated at every positive height.

## 3. Actual infinite bad orbits

Choose \(p_0\) with \([p_0,p_0+L]\subset(u+L,v)\). On that whole interval at height \(y_0\), all three labels are closed-bad in both placements. Start at any source point with \(x=p_0+r\), \(0\le r<L\). If \(r<b\), apply label 2 to the target; otherwise apply label 3. Return to the source along the label 1 identity edge. The resulting \(r\)-coordinate is \(r+a\pmod L\) in \([0,L)\), and all intermediate points remain within the same triple-bad interval. Since \(a/L\) is irrational, this walk visits infinitely many distinct physical points, with no good-owner edge. These walks occur for uncountably many starting points.

Thus “one connected full triple contact”, even when it is a straight interval and the *entire* bad support is on a straight line with no leakage, cannot by itself yield finite physical bad orbits. The example has no nonzero affine line charge from distinct parent geometry: the hosts are literally the same square and the motions are purely collinear translations. It is consistent with the charged-orbit and interior-straight necessities from Round 16.
