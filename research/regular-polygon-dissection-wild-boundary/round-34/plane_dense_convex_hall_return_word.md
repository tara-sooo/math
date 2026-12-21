# Exact three-motion fractional Hall with plane-dense relative translations and no BV label

**Main result (convex, *not regular*, hosts).** There exist two equal-area convex polygons with respectively 10 and 9 sides and three specified orientation-preserving maps \(1,g,h\) with the following properties:

1. The closure of the subgroup of relative **translations** is the full plane.
2. There are Borel densities \(0\le p_i\le1\) with exact a.e. source and target indicator marginals, supported on the three **original** matching graphs. Thus even all-depth fractional geometric Hall is feasible.
3. No one of the three densities can be BV, for *any* such feasible allocation. The polygons are noncongruent, and affinity of the group, not a disguised common rotation center, is essential to property 1.

The result strengthens the [common-center convex control](convex_three_rotation_hall_without_bv.md) (fixed commit 7ca5e2cb3288a6dddf0fd452a5bbf161dadb016d). It makes the failure of automatic BV regularization real in the plane-dense lane. It does **not** give a fractional matching for two different regular polygons, a compact dissection, or labels with connected interiors. A positive return word realizes a rank-two concentric *subsystem* through genuine changes of radius, not a theorem that arbitrary perturbations of a rotation center preserve feasibility.

## 1. A positive return word with space to unfold

Use complex coordinates. Set
\[
 g(z)=u z,\qquad h(z)=v z+t,\qquad v=e^{ix},\quad
 A(x)=\arccos[-1/(4\cos(x/2))],\quad a(x)=A(x)-3x/2,\quad u=e^{ia(x)}.
\]
Use \(x\) near \(x_0=2\pi/3\). Take the chronological word
\[
 (k_1,\ldots,k_7)=(h,h,g,h,g,h,h),\qquad B_0=1,\quad B_j=k_j\circ B_{j-1}.
\]
The offset of \(B_7\) is \(t(1+v+uv^2+u^2v^3+u^2v^4)\). Dividing the bracket by \(uv^2\) gives
\[
 1+2\cos(a+x)+2\cos(a+2x)=1+4\cos(x/2)\cos(a+3x/2)=0.
\]
Thus \(W=B_7\) is exactly a rotation about zero, with multiplier \(u^2v^5\). The macro generators \(g,W\) have angles (in turns)
\[
 s=a(x)/(2\pi),\qquad f(s)=(2a(x)+5x)/(2\pi).
\]

At \(x_0\), \(a=-\pi/3\) and \(a'=-1\), while \((2a+5x)'=3\). Moreover \(a''=A''>0\) nearby: \(A'=\sec(x/2)\tan(x/2)/(8\sqrt{1-\sec^2(x/2)/16})\) is increasing there with strictly positive derivative. The numerator of the derivative of the slope is \(2a''a'-(2a'+5)a''=-5a''\). Hence on a smaller nonempty compact interval with room to both sides, \(s\) is a smooth coordinate, and both \(|f'|\) and \(|f''|\) have positive upper and lower bounds (i.e. bounded above and away from zero). By §2 we may and do take \(x\) with \(1,s,f(s)\) rationally independent and with the dyadic rectangle discrepancy estimated there.

Take momentarily \(t=1\). At \(x_0\), the intermediate positions \(B_1(0),\ldots,B_6(0)\) alternate between \(1\) and \(e^{i\pi/3}\). They all remain strictly inside a sector of angular width less than \(90^\circ\) on our short interval, for example angles strictly between \(-5^\circ\) and \(65^\circ\). They can be taken distinct and nonzero. Indeed the six analytic functions extend along the same branch to \(x=0\), where their values are
\[
                1,\quad 2,\quad 2u,\quad 1+2u,\quad -2,\quad -1.
\]
Here \(2u^2+u+2=0\) and \(u\) is nonreal. They are distinct and nonzero at that point, so their exceptional coincidences/zeros have measure zero on our short interval. Choose such an \(x\) satisfying §2 simultaneously; it need not be specified by a decimal.

For general complex \(t\), the six centers are these same values times \(t\). Rotate by \(195^\circ\) so their directions lie strictly inside the open southwest quadrant. Take \(|t|\) large enough that the seven closed discs
\[
             D_j=B_j\{|z|\le2\},\qquad 0\le j\le6
\]
are pairwise disjoint and all discs except \(D_0\) lie well inside that southwest sector. In particular the projections of those six discs on the positive east and north axes are strictly negative. This remains true on all sufficiently small fixed angular neighborhoods of those two axes. The same \(t\) will be used for all three original matching graphs. Notice \(B_7D_0=D_0\), but \(D_7\) is not counted among the disjoint intermediate discs.

## 2. A metric estimate on the prescribed return-angle curve

A planar full-measure discrepancy assertion cannot simply be restricted to a prescribed curve. Here is a direct bound that suffices. On a compact parameter interval with the hypotheses on \(f\) just checked, for a.e. \(s\) and all sufficiently large dyadic \(N\),
\[
 \sup_{\theta,I}\left|N^{-2}\sum_{i,j=0}^{N-1}
       1_I(\theta-is-jf(s))-|I|\right|\le C_s N^{-1-1/100}.              \tag{2}
\]
Here \(I\) is any interval of the unit circle and \(|I|\) is its normalized length. Essential supremum also suffices. Rational independence of \(1,s,f(s)\) is automatic a.e.: a nonvertical line intersects this strictly convex/concave graph in at most two points unless parallel to the \(s\)-axis with the same conclusion; the identically constant linear forms in \(s,f(s)\) with nonzero integer coefficients are impossible. There are countably many candidate relations.

Write \(e(w)=\exp(2\pi i w)\). First, with constants uniform on a slightly enlarged compact parameter interval, for \(0<X,Y\le1\), integer \(\ell\ge1\),
\[
 \big|\{s:\|\ell s\|_{\mathbb R/\mathbb Z}\le X,\ \|\ell f(s)\|\le Y\}\big|
       \le C\{XY+\min(X,Y)\ell^{-1/6}\}.                                  \tag{3}
\]
Here is a proof. For \(j/\ell\) on the enlarged interval the count satisfying \(\|\ell f(j/\ell)\|\le Y\) is \(O(\ell(Y+\ell^{-1/6}))\). Indeed, for the phase \(F(j)=k\ell f(j/\ell)\), \(1\le k\le\ell^{1/3}\),
\[
            \left|\sum_j e(F(j))\right|
                 \le C(\sqrt{k\ell}+\sqrt{\ell/k}).                        \tag{4}
\]
For completeness, the derivative is monotone, has variation \(O(k)\), and has derivative in absolute value between \(ck/\ell\) and \(Ck/\ell\). The at most \(O(k+1)\) blocks where \(F'\) lies within \(d=\sqrt{k/\ell}\) of an integer cover \(O((k+1)(1+d\ell/k))\) integer indices; changing constants handles bounded \(\ell\). On each intervening block discard at most two endpoint indices and use the monotone differences \(F(j+1)-F(j)\), separated by \(d\) from the integers. Summation by parts of
\(e(F(j))=(e(F(j+1))-e(F(j)))/(e(F(j+1)-F(j))-1)\) gives \(O(1/d)\) on each block: the reciprocal has constant real part \(-1/2\) and monotone cotangent imaginary part of total variation \(O(1/d)\). This proves (4).

Majorize a circle interval by its usual outside linear ramp of width \(\epsilon=\ell^{-1/6}\) (or the constant 1 if it nearly fills the circle). The integral error is \(O(\epsilon)\); nonconstant Fourier coefficients are bounded by \(C\min(1/k,1/(\epsilon k^2))\), by one or two integrations by parts (piecewise-linear corners). Frequencies \(k>\ell^{1/3}\) have total \(O(1/(\epsilon\ell^{1/3}))\). The other terms from (4), divided by \(\ell\), total
\(O(\sqrt{\ell^{1/3}/\ell}+\ell^{-1/2})\). This proves the counting assertion, also for subintervals of the expanded parameter interval. If \(X\le Y\), cover the first condition of (3) by intervals \(|s-j/\ell|\le X/\ell\). The second gives \(\|\ell f(j/\ell)\|\le Y+C X\); multiply the count just obtained by \(2X/\ell\). If \(Y<X\), change variables to \(f(s)\), using the bounded Jacobian and the same derivative bounds on the inverse graph, since \((f^{-1})''=-f''/(f')^3\). This gives (3) in both orders. For finitely small \(\ell\) or clipped endpoints the constants can be enlarged.

Put \(b_N(w)=N^{-1}\sum_{j=0}^{N-1}e(jw)\), of magnitude at most \(\min(1,1/(2N\|w\|))\). Split both distances at the dyadic levels \(\min(1,2^i/N)\), \(0\le i\le\lceil\log_2 N\rceil\), bounding each layer by a constant times \(2^{-i}\). Equation (3) gives
\[
 \int |b_N(\ell s)b_N(\ell f(s))|\,ds
 \ \le C\big((\log(2N)/N)^2+\ell^{-1/6}/N\big).
\]
For the error term use \(\sum_{i,j\ge0}2^{-i-j}\min(2^i,2^j)<\infty\).
Bounding intervals both above and below by ramps now with width \(N^{-2}\), the supremum discrepancy is at most
\[
 C N^{-2}+C\sum_{\ell\ge1}\min(\ell^{-1},N^2\ell^{-2})
                  |b_N(\ell s)b_N(\ell f(s))|.                            \tag{5}
\]
Small or nearly full intervals use the one-sided constant ramp when appropriate. For a.e. \(s\), both distances \(\|\ell s\|\), \(\|\ell f(s)\|\) are at least \(c_s\ell^{-2}\) for all \(\ell\): the two bad sets have length \(O(\ell^{-2})\), so use Borel–Cantelli and adjust the finitely many exceptions, deleting rational coordinate values. Thus frequencies \(\ell\le N^{1/8}\) contribute \(O_s(N^{-2}\sum\ell^3)=O_s(N^{-3/2})\) pointwise in (5). The integral of the remaining positive sum is
\[
 O\big(N^{-2}\log^3(2N)+N^{-1}(N^{1/8})^{-1/6}\big)
             =O(N^{-1-1/48}) .
\]
Use Markov's inequality at threshold \(N^{-1-1/100}\) and Borel–Cantelli on the dyadic sequence. This proves (2). The weaker exponent compared with the usual two-dimensional generic-angle estimate still gives a summable dyadic tail. The proof invokes no equidistribution assumption for an unspecified deterministic pair.

## 3. Bounded convex masks with space for all six transit discs

Use \(e_y=(\cos y,\sin y)\) for a unit normal at angle \(y\). Choose a dyadic \(N\) so large that the finite honeycomb repair of [the common-center construction, §§3–4](convex_three_rotation_hall_without_bv.md#3-a-local-unit-capacity-repair-on-the-honeycomb) works with (2): for all circle masks below the number of interval endpoints is uniformly bounded by a constant for polygons with at most 10 sides each. In that proof the raw correction bound is now
\[
 \epsilon_N\le 1/(6N^2)+C_s'\sum_{J=N,2N,\ldots} J^{-1/100},
\]
not a square-root rate. Still choose \(5\epsilon_N<1/6\).

*After* fixing \(N\), choose \(\eta=\pi/M\), \(M\) a large integer, so small that the windows of angular radius \(2\eta\) about east and north, and all their translates by the finitely many recipe shifts \(is+jf(s)\) with \(|i|,|j|\le100N+100\), are separated, except for identical tagged-center and shift. We may separate all four cardinal directions as in the reference. Independence of \(1,s,f(s)\) ensures the finitely many distinct centers do not coincide modulo one. Require also \(\eta<\pi/16\) and that the six transit discs have strictly negative projection along all directions of angular distance \(\le\eta\) from east or north, as allowed by §1.

Take the intersection \(H\) of the four near half-planes
\[
       z\cdot e_y\le1,\qquad y=-\eta,+\eta,\ \pi/2-\eta,\ \pi/2+\eta,
\]
and the two far half-planes \(-\operatorname{Re} z\le L,\ -\operatorname{Im}z\le L\), with \(L\) sufficiently large. This is a bounded convex hexagon, containing the six transit discs in its interior; fix \(L>3\) beyond their coordinate extents. To check all six constraints have facets: the four distinct near normals touch the unit disk at their respective, strictly separate contact points, satisfying the other five inequalities strictly. For large \(L\) the west and south sides are witnessed near the diagonal point \((-L,-L)\); for instance \((-L,-L+1)\) and \((-L+1,-L)\) satisfy all near inequalities strictly. Boundedness also follows from the west/south cuts and the southeast/northeast-facing near normals. The east and north near pairs have short tips of radius \(s_0=\sec\eta\) on their corresponding axes. Their adjacent local wedges are exact quarter-turns of one another; global symmetry of the far cuts is not needed.

Put \(a_0=\eta/3\). At each selected tip use local positively rotated coordinates \((X,Y)\), with \(+X\) its cardinal direction, and introduce both cuts
\(X\le\rho-Y\tan L_0,\ X\le\rho-Y\tan U_0\) at \((\rho,0)\), where \(1<\rho<s_0\) is sufficiently close to \(s_0\). The normals have angles \(L_0,U_0\) relative to the coordinate \(X\). Use the same cuts as before:
\[
\begin{array}{c|cc}
   &\hbox{east }(L_0,U_0)&\hbox{north }(L_0,U_0)\\ \hline
 S&(-a_0,0)&(0,a_0)\\
 T&(-a_0,a_0)&(0,0).
\end{array}
\]
Every cut has positive offset in its outward normal coordinate, so the six negative-projection transit discs are unaffected. Since the two short tips are exposed only by their local wedge, removing these caps sufficiently close to each tip affects only its two adjacent old sides. The short pieces on those two sides have radius decreasing from \(s_0\) toward their unit normal feet. We can take the cut endpoints before reaching either foot and the caps in arbitrarily small neighborhoods where \(1<|z|\le s_0\); containment in that upper disc follows by convexity from the old tip, the new vertex, and the cut/edge intersections. Distinct new lines are both active: the negative-\(Y\) side uses \(L_0\), the positive-\(Y\) side \(U_0\); when equal just one new edge is present. All six old sides survive. The counts are therefore \(6+4=10\) and \(6+3=9\).

Outside the band \(1<r\le s_0<2\) the masks are identical. Inside, failure of a near constraint requires distance at most \(\eta\) from its normal and hence distance at most \(2\eta\) from the relevant cardinal; the far constraints never fail. Cap constraints change membership only in the same windows. The negative halves of the east/north windows are identical between the two hosts. On the positive halves the \(0\) and \(a_0\) cuts have simply been interchanged at two quarter-rotated congruent tip neighborhoods. Consequently the source-only and target-only missing angular masks at *every* radius are quarter-rotates, and their angular measures are equal. Their Boolean step complexity is uniformly bounded, as are the common holes. In particular \(S,T\) have exactly equal area.

For clarity, here is exactly the fractional result imported from the preceding proof. At each active radius the allowed macro maps are the three rotations \(1,g,W\). Put weight \(1/3\) on the honeycomb with source \(z\in\mathbb Z^2\) incident to targets \(z,z+e_1,z+e_2\). Delete source-only or target-only holes and displace the lost unit along six disjoint arms (weight \(1/6\) each, except pairwise shared root edges) to uniform \(N\)-box endpoints; clear common holes by four local alternating paths. Separated windows prevent different finite patterns from overlapping. The normal edges have slack \(\ge1/6\), and the two surpluses \(P,Q\) satisfy \(Q-P=A_N F\), where \(A_N\) is the rectangle average in (2) and \(F\) is a bounded-complexity mean-zero signed sum of translated masks. The identity
\[
 A_NF=(I-U_s)w_1+(I-U_{f(s)})w_2,\qquad
 \max_i\|w_i\|_\infty\le\sum_{J=N,2N,\ldots}(J/2)\|A_JF\|_\infty
\]
(with \(U_d\) translation of the *argument* by \(-d\)) leaves a raw marginal adjustment with all coordinates bounded by \(\epsilon_N\). At each missing cluster the raw correction has zero divergence; reroute the terminal imbalances along the fixed local tree, using at most \(5\epsilon_N\) on any allowed edge, zero on forbidden ones. The arm paths, tree, shifted-mask formulas, the measurability and null-set handling are supplied in [§§3–4 of the fixed control](https://github.com/tara-sooo/math/blob/7ca5e2cb3288a6dddf0fd452a5bbf161dadb016d/research/regular-polygon-dissection-wild-boundary/round-34/convex_three_rotation_hall_without_bv.md#3-a-local-unit-capacity-repair-on-the-honeycomb). That proof uses no other hypothesis on the hosts; the only change in its convergence calculation is the displayed tail above. This yields nonnegative exact macro densities, strictly positive on every allowed active-band edge off a countable saturation of a null set. Put the identity allocation alone on all other radii. In particular the macro \(W\)-density \(\chi\) is measurable, \(0\le\chi\le1\), supported in the central band. The macro allocation is not yet using just the three original prescribed maps; the following step is essential.

## 4. Unfold along genuine moves without increasing the number of labels

On central \(D_0\), replace the outgoing \(W\)-density \(\chi\) by the same outgoing \(h=k_1\) density, retaining the macro \(1,g\)-densities. On \(D_j\), \(1\le j\le6\), the macro assignment had been pure identity of weight one, since these are filled transit discs disjoint from \(D_0\). For \(y=B_j z\) with \(z\in D_0\), put \(\chi(z)\) on \(k_{j+1}\) and retain \(1-\chi(z)\) on the identity. There are no conflicts between these seven definitions. Outside their union, retain the original identity allocation. Modify on null sets if necessary.

All weights are now on \(1,g,h\). Each changed source sum is unchanged. At each intermediate \(B_jz\), the incoming mass \(\chi(z)\) from the previous disc and the retained \(1-\chi(z)\) restore the full target indicator. At the last step the deleted macro mass is reinserted at **exactly** \(B_7z=Wz\) in \(D_0\); the other original central target terms are intact. Every changed edge with positive weight has its endpoints in the correct hosts, since all six transit discs lie inside both hosts and the old macro targets were legal. Thus
\[
 p_0+p_g+p_h=1_S,\qquad p_0+p_g\circ g^{-1}+p_h\circ h^{-1}=1_T
 \quad \text{a.e.}
\]
The densities can be chosen Borel by the preceding construction. These identities imply the integral Hall inequalities for every measurable subset in either host. Off a countable group saturation of an area-null set, they give a fractional perfect matching on each countable bipartite orbit graph; finite Hall in both tags and local finiteness give an abstract integral perfect matching there. This last sentence makes **no** simultaneous measurable integral choice and produces no compact connected label.

## 5. The two obstructions and the remaining distinction

The commutator \(g h g^{-1}h^{-1}\) is translation by \((u-1)t\ne0\). Its conjugates by \(g^j\) are translations by \(u^j(u-1)t\); \(s\) is irrational. Their closure contains the entire circle of vectors of radius \(|u-1||t|>0\). Sums of two vectors on this circle fill a disc around zero, hence the closed translation subgroup is all \(\mathbb R^2\). Thus the excursion really changes radii and this is not the zero-translation common-center example.

Independence of \(1,s,f(s)\) and \(f(s)=2s+5x/(2\pi)\) implies independence of \(1,s,x/(2\pi)\). The angular group generated by the *original* \(g,h\) has no nontrivial rational turn. All host side normals have rational turns, including the two far cardinal normals. The east positive-half side with normal \(e_{a_0}\) occurs only in \(T\) and has positive length, with no antipodal side in either polygon. Its orbit and the antipodal orbit therefore detect an imbalance of signed normal lengths. By the [single-BV affine jump theorem](affine_jump_currents.md#1-a-single-bv-density-forces-marked-affine-edge-balance) (or its angular corollary), if *any one* original label of *any* allocation were BV those signed normal lengths would balance. This proves assertion 3 for the actual allowed motion list.

The argument also supplies legal infinite **geometric** orbit graphs in the fractional region, not just ambient infinite groups. For example choose a radius in the active band and a generic angle with the above identities simultaneously along all macro shifts. The angular holes in the \(\mathbb Z^2\) lattice give isolated missing source/target nodes or isolated adjacent pairs, with their fixed detour neighborhoods disjoint by the finite separation in §3. The full honeycomb minus these clusters is connected on the remaining nodes: follow any finite path and, for each removed cluster it meets, route through the bounded connected detour of its neighbors described in the reference. It is infinite, since sparse, uniformly separated finite clusters cannot exhaust the honeycomb. Every normal macro edge has positive weight, and each macro \(W\) edge with positive weight is realized via the original maps: between successive moving edges at a filled transit point the reverse identity edge is geometrically legal. Thus it gives infinitely many physical central sites in a connected original geometric feasibility orbit (injective angular shifts at a nonzero radius). This is not an orbit of three specified **compact actual owners**.

**What is open.** The two hosts were purposely arranged to have the same radius-by-radius profile about the chosen return center, and large filled regions to contain the excursions. None of that is automatic for unequal regular polygons. These examples refute a general reduction from convexity, plane-dense relative translations and full fractional Hall to one BV density. They do not refute regular-host impossibility or prove any lower bound for compact pieces. No Lean verification, complete wild-boundary theorem or universal stability under center shifts is claimed.
