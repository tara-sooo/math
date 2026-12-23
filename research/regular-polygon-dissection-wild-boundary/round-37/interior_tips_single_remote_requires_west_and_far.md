# One actual remote, all triangle tips strictly interior: no lower top domino

**Conclusion.** Suppose three regularized connected cores realize the unit-area equilateral triangle and the unit square, allowing arbitrary isometries. Assume there is an actual remote core \(i\) (it meets its own opposite side), and *all three* triangle tips land in the interior of the square. The remote cannot own just one true square corner. If it owns two, label them \(c,F\) as below; the lower nonremote must own the *west* marks \(O,C\), and the upper nonremote the far mark \(F\). In particular the alternate allocation of the opposite end of the square to the lower nonremote is excluded, even though \(F\) may then be a shared, inaccessible point.

The new calculation is only for the lower **top** domino. The older results used to get the first conclusion are the [pointwise gate and sole far exclusion](single_far_corner_excluded.md), [adjacent-corner incidence counts](adjacent_remote_upper_cap_cannot_have_foreign_domino.md), [western domino for a sole adjacent corner](remote_lower_west_domino_forces_horizontal_remote_wing.md), and [orientation of a top domino](interior_tips_top_domino_lower_must_be_direct.md). We do not use the stationary bad-measure test here. We do not exclude the west domino in the **two**-corner case or the case of no remote material. There are no accessibility or null-boundary assumptions on the original compact pieces.

## 1. Which four corners and which actual segments?

Normalize the target square as \(O=(0,0), c=(1,0), F=(1,1), C=(0,1)\), with \(O\) the near corner of the unique remote. Its apex \(Y=(x,y)\) lies strictly above and right of \(O\); that corner is outside its forward triangle. The [cap angle and height bounds](single_remote_bad_continuum_and_corner_transfer.md) apply when the remote holds the adjacent \(c\). Interchanging the axes treats the other adjacent corner. Denote the other true tips by \(W\) (upper incident ray) and \(Z\) (lower). The only cases considered by the new calculation are
\[
\begin{array}{c|ccc}
 & i & Z & W\\\hline
 {\rm sole} & c & C,F & O\\
 {\rm far\ also} & c,F & C,F & O.
\end{array}
\]
This table lists all *actual* corner labels under the strictly-interior-tip condition. In the second row \(F\) is shared; \(O,C,c\) are not. Allowing \(Z\) instead to hold the west pair \(O,C\) gives the other configurations in the old incidence counts. The previous western-domino theorem excludes that option for a sole \(c\) when every tip is interior. The remote cannot own a pair of opposite corners. Nor can it own both non-near adjacent-to-\(O\) marks \(C,c\), which are opposite. A sole far mark was excluded already. Thus the cases here imply the stated conclusions.

Write \(G_l:Q\to\mathbb R^2\) for the ambient inverse material motion in fixed source coordinates, \(f_l=G_l^{-1}\) for its forward, \(D_l=G_lQ\), \(A_l,U_l\) for a closed source core and its connected open interior, and primes for the corresponding target objects. One-remoteness gives \(A_W\cap A_Z=K\subset A_i\); any interior-host frontier point of a nonremote is in \(A_i\). Indeed it must meet some other closed core by coverage/regular closure, and the only possible other nonremote also forces \(i\). Each square-rim segment owned by a nonremote has inverse contained in \(A_i\) (if of positive length): its line is not an incident true support, as that would put the nonremote's apex on its own square rim, and cannot be an opposite support because that material is nonremote. Its relative interior is thus in \(\operatorname{int}S\) and on the genuine frontier of its owner; take closure. For an isolated foreign square corner use the earlier pointwise gate.

In both rows of the table:
* The **whole** top \([C,F]\) belongs to \(Z\). In the first row this is the true rim segment between exclusive \(Z\) endpoints. In the second row use the no-inversion crosscut directly: if \(p\) of the open top lacked \(Z\), then \(p\) and at least one of the other square corners \(O,c\), both missing \(Z\), have a common non-\(Z\) owner \(a\) (whichever of \(i,W\) owns \(p\) has its own such anchor). Connect \(p\) and that anchor in the square avoiding \(A'_Z\) by short positive-clearance endpoint stubs and a path in \(U'_a\). This interior crosscut separates \(C,F\), both in the connected \(A'_Z\), a contradiction. This proof uses neither exclusivity at \(F\) nor uniqueness of \(W\)'s connected rim trace.
* There is a switch of height \(t\) on the west with \(W\) owning \([O,(0,t)]\) and \(Z\) owning \([(0,t),C]\). On the west, \(i\) cannot be exclusive since its connected exclusive rim arc contains \(c\) and cannot pass \(C,O\). Thus \(W,Z\) cover the west. The relative anchors \(O,C\) and the no-inversion crosscut give one common switch (shared subintervals are permitted). With the full top and the source common baseline switch \(p\in K\), the [half-hook lemma §1](remote_zero_corner_forces_true_tangency.md) gives \(t>1/2\); the hypothesis on the three hook points uses the pullback just proved, since the nonremote apex is strictly interior. The [upper west estimate](interior_tips_top_domino_lower_must_be_direct.md) gives \(t<.9\); its geometric proof needs only the real west and bottom arms, not a good far corner.
* Write \((s,0)\) for the true forward-\(i\) lower incident ray's bottom intersection, \((1,z)\) for its baseline/right intersection. The closed bottom prefix \([O,(s,0)]\) belongs to \(W\): before \(s\) the forward \(i\) triangle is absent; \(Z\) cannot be exclusive on the bottom (its connected exclusive arc meets \(C\) and neither \(O\) nor \(c\)). Similarly the terminal right \([(1,z),F]\) belongs to \(Z\): above \(z\) the forward \(i\) triangle is absent, and \(W\) has its exclusive arc at \(O\) and neither right endpoint. At \(z=1\) use just the given ownership of \(F\).
* The reflected lower-motion contradiction of [the top orientation proof](interior_tips_top_domino_lower_must_be_direct.md) applies to both rows. It needs the whole top, the last tenth of the west, the true lower source cap, and the entire inverse top carried by \(i\). None uses goodness at \(F\). Thus \(Z\) relative to \(i\) is **direct**; \(W\) remains completely unrestricted.

## 2. Fixed source chart and 13 real scalar unknowns

Put \(V=(0,h), W=(-r,0), Z=(r,0)\), \(h=3^{1/4},r=1/h\), \(a=(\cos\phi,\sin\phi)\), \(b=Ja\) (positive quarter-turn). Write
\[
G_i(q)=(d+1-q_y)a+(e+1-q_x)b,\qquad
G_Z(q)=P+q_x u+(1-q_y)n,\qquad G_W(q)=B+q_x v+q_y k.
\]
Both \(u,v\) vary over the full circle. Relative directness says \(n=Ju\), because \(G_i\) reverses the fixed orientation and the downward coordinate already reverses one axis in \(G_Z\); \(k=\pm Jv\). Define \(I(l,m)=(l+d)a+(m+e)b\), \(I^{-1}(p)=(a\cdot p-d,b\cdot p-e)\). We use the following exact geometric parameters:
\[
 X=I(1,0),\quad T=I(1,1-s),\quad E=I(1-z,0),\quad R=I(\rho,0),
 \quad A=I(0,t_1),\quad D=I(0,t_2).
\]
Here \(T,R\) are on \([V,Z]\), \(E,D\) are on the baseline, \(A\) is on \([V,W]\); all these points and \(X\) are in \(S\). In fixed source coordinates the closed forced lower cap has vertices \(Z,E,R\); its interior is the true open cap \(b\cdot p<e,\ p_y>0,\ \sqrt3 p_x+p_y<h\), physically in \(U_Z\). The upper forced cap has vertices \(W,A,D\) and open facets \(a\cdot p<d,\ p_y>0,\ -\sqrt3 p_x+p_y<h\), in \(U_W\). This is the [opposite-cap geometry](interior_tips_top_domino_lower_must_be_direct.md), not an assertion about a mere geometric-mask overlap.

Use the unknown list \((P_x,P_y,B_x,B_y,d,e,s,z,\rho,t_1,t_2,t,w)\), where \((w,0)=p\in K\) is an actual source common baseline switch. Multiplying the bounds by 16 gives the lower and upper rows
~~~
-13  0 -13  0  -8  2   6 14 16  3 0  8 -13
 13 22  13 22  -3  5  16 16 18  9 1 15  13
~~~
In the far row \(z=1\) exactly; consequently the only point in \(D_i\) on the true source baseline is \(E=G_i F\), so \(E=p\in D_W\). In both rows the bounds follow from \(25^\circ<\phi<30^\circ,\ 0<x<.059,\ 0<y<.13,\ .39<s\le1,\ 2h-\sqrt3\le z\le1\), and
\[
\begin{split}
d&=h\sin\phi+y-1,\qquad e=h\cos\phi+x-1,\\
\rho&=1+(1-s)\tan(30^\circ-\phi),\\
t_1&=1-x-(1-y)\cot(\phi+30^\circ),\qquad
t_2=(1-z)\tan\phi .
\end{split}
\]
The coordinates of \(P=G_Z C,B=G_W O,p\) use the true source triangle box.

## 3. Actual restrictions encoded

The common linear-in-position constraints are those just listed; the seven inverse endpoints of the top bar, the two opposite west wings, the compulsory bottom prefix and the right terminal are all in \(S\cap D_i\) (the common switch has two preimages). Also \(V,p\in D_i\), \(Z,p,X,T,E\in D_Z\), \(W,p,A,D\in D_W\). The forced \(0.09\) tip arms in each owner's inverse square follow since the other tips are at distance \(2r\) and each square has diameter \(\sqrt2<2r-.09\): the \(0.09\)-neighborhood of a source tip cannot meet any other closed core.

The checker adds the following **finite alternatives**. The true positions fix the same 13 variables *across* all alternatives.
1. Let \(H=G_Z[C,F]\), \(J=G_W[O,(0,t)]\), \(L=G_W[O,(s,0)]\). Each is physically in \(A_i\). For each \(K_0=H,J,L\), the entire segment \(G_Z f_i K_0\) avoids the true open lower cap. Otherwise an actual point of \(A'_i\) would lie in \(U'_Z\). The five separating alternatives are both segment endpoints outside or on a single cap facet, or all true cap vertices on either chosen side of the segment line. These exhaust weak separation by the edge normals of a segment minus a triangle (including collinearity).
2. **Sole only:** neither \(J\) nor \(L\) may cross \(H\) transversely in relative interiors. They are actual support arcs of different source labels \(W,Z\). Both ends of \(H\) are locally good for \(Z\), being exclusive true square corners for \(Z\) with full corner germs. The [physical crossing lemma](crossing_support_arms_inaccessible_tails.md) would make an inward endpoint of \(H\) bad. Enumerate the four weak possibilities for one pair of endpoints to lie on the same side of the other line. Endpoint touches and coincidence survive. **Both restrictions are omitted in far mode.**
3. The **interiors** of the two transported true cap triangles have different target labels, so are disjoint. One of the three supporting facets of one relative cap must weakly separate them. The six possibilities evaluate the other cap's three true vertices in the affine coordinates of this cap. The open interiors are nonempty in the stated \(\phi\)-range.
4. Consider each quarter, half, or three-quarter point \(S_j\) of \(H\). It is shared by \(i,Z\) at source, so \(f_i S_j\in\partial A'_i\). In fact \(f_i S_j\) is in \(\operatorname{int}Q\). If any interior point of this unit straight segment touched the rim, its whole image would be a true square side. For a sole \(c\) the remote cannot hold its two endpoints. In far mode the only full side it could hold is \([c,F]\); \(f_iG_ZQ\), which has that whole side as one edge, is then \(Q\) or \([1,2]\times[0,1]\). Both miss the lower source-tip image \(f_iZ\), whose ordinate is strictly negative by the cap geometry, although \(Z\in G_ZQ\). Contradiction. Thus \(f_i S_j\) must have a second target label \(l=W\) or \(Z\); \(G_l f_i S_j\) is in \(\partial A_l\). Such a point is either in \(S\cap D_i\) (all interior-host frontier sites) or on one of the three actual source sides. All eight closed possibilities are retained at each tested parameter.
5. Ordinary solid cover is tested at two rational target points \((1/4,3/4),(3/4,1/4)\), and at three source points with barycentric numerators \((1,1,2),(0,2,2),(2,0,2)\) in the order \(V,W,Z\), denominator 4. These do not assert a fractional transport is sufficient.

No condition asserts positive area or finite length of a physical interface. All events that use area-bearing open points use only disjointness of the original regularized connected open cores.

## 4. Integer continuum certificate

The [self-contained checker at 54cf4d5b](https://github.com/tara-sooo/math/blob/54cf4d5bf159e32c705ef9dadc61f82efb1a6969/research/regular-polygon-dissection-wild-boundary/round-37/check_interior_top_domino_three_angles.py) runs with Python 3, NumPy and SciPy. Three angles are parametrized by positive-denominator quarter-turn half-angle charts \(((1-p^2),2p)/(1+p^2)\); the remote \(p\) lies in the union of the neighboring closed cells \([7/32,8/32]\), \([8/32,9/32]\). All \(4\cdot4\cdot2=32\) choices of the two complete quadrants and the upper determinant are covered in each mode. After clearing the same positive denominator \((1+p_i^2)^2(1+p_Z^2)^2(1+p_W^2)\), the 14 affine coefficients of every row are trivariate polynomials of multidegree \((4,4,2)\).

For radical input use \(F_0=2^{18}\) (unrelated to the square far corner). The exact integer floors of \(h,r,\sqrt3\) times \(F_0\) and the direction displacements are used. Subtract \(64/F_0\) from every raw inequality before common-denominator multiplication. Only the arguments originating in \(V,W,Z\), their \(0.09\) tips, and three rounded barycentric probes approximate an input position: these are all within \(4/F_0\) of the true position, including any integer divisions. Isometric compositions preserve this error; all remaining translations, axes and angular parameters in the polynomial rows are exact. The three source half-plane rows use additionally the floored \(\sqrt3,h\), with \(|X_x|<9\) for any tested point evaluated on a genuine candidate: the only transfers from the fixed caps/probes before a true-host test are a move to the unit square frame followed by its inverse from another chart; the input is a true point of a closed cap or of a physical segment, or a true probe. The chart inverse of a point of \(Q\) has norm \(<4\) since its anchored source endpoint \(B\) or \(P\) is in \(S\), and for \(G_i\) use the contained tip \(V\). Even in separation tests the cap vertices and actual endpoints are being tracked by unit isometries with origins in these bounded charts. Thus \(64/F_0\) dominates both evaluation and row-normal errors, regardless of the sign of a true separation inequality.

Power-to-Bernstein conversion applies an exact rational nonnegative matrix in each direction (rounding down after each axis; row sum can exceed one, so see below). After downscaling to \(H_0=2^{21}\), the initial error in any Bernstein coefficient is \(<2\) units: for axis degree \(d\le4\) the conversion row sum is at most \(d+1\); the three integer floors add less than \(1+3+3\cdot5=19\) units at scale \(F_0^2\), and \(F_0^2/H_0=32768\). A floor at each midpoint interpolation increases the error by at most the degree in that direction. Hence at local depths \(k,l,m\) it suffices to use
\[
                        \epsilon=2+4k+4l+2m
\]
on every affine coefficient, regardless of its sign.

A numerical LP proposes nonnegative integer row weights with total \(D\le1,000,020\). For every Bernstein multi-index the verifier minimizes the weighted affine sum by the exact signed integer bounds for the 13 variables (outward floor at the final /16). If the minimum over all multi-indices exceeds \(D\epsilon(1+\sum W_j)\), with \(W_j\) the enclosing integral absolute bounds, the cell is impossible. Weighted integer arrays do not overflow: each encoded coefficient is checked \(<3\cdot10^{10}\), subdivision is a convex average with a floor, and \(D(3\cdot10^{10})(1+\sum W_j)< 2^{63}\). All sums/divisions forming weighted range minima use the exact quotient/remainder path; raw polynomial construction uses unbounded integers. An LP failure or an unpromising proposal cannot certify. Disjunctive recursion can close a box only if it supplies such a certificate for **every** alternative of a selected disjunction. Otherwise the two closed half-cells are both checked; an unclosed depth-32 cell raises an exception. Each chart has two initial remote subintervals, so the independently counted nodes and leaves must satisfy \(N=2L-2\).

Run:
~~~
python check_interior_top_domino_three_angles.py --jobs=3
python check_interior_top_domino_three_angles.py --far --jobs=3
~~~

| exact mode | full angle roots | visited nodes | certified leaves | maximum summed depth | unresolved |
|---|---:|---:|---:|---:|---:|
| sole adjacent \(c\) | 32 | 3324 | 1694 | 17 | 0 |
| adjacent and far \(c,F\) | 32 | 2018 | 1041 | 17 | 0 |

Both complete runs exited 0. Their branching statistics are not part of the mathematical test: numerical proposals may vary by optimizer build, but any accepted leaf requires the explicit integer bound. This is a mathematical, computer-assisted exclusion of the stated actual-material lanes, not a Lean formalization or a proof of the full triangle–square case.