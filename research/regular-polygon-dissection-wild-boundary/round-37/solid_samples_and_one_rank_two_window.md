# A triangle–square angular neighborhood is impossible even for fractional area transport

This is a hypothesis reduction of the [connected-rim angle certificate](bilateral_angle_neighborhood_all_translations.md), not a second disjoint set of angles. **At the same angular radius and for all translations, there need not be any pieces, connected interiors, well-behaved boundaries, switches along the rim, or common triple point.** Even area allocation by three isometries is impossible here. One disk window and 54 single-point tests suffice. The separate family with other angles remains open.

## Statement

Normalize area to one. Put \(h=3^{1/4}\), \(r=h^{-1}\). The equilateral source \(S\) has ordered vertices \(V_0=(0,h),V_1=(-r,0),V_2=(r,0)\), and \(Q=[0,1]^2\). Write \(f_i(x)=Y_i+U_i(x-V_i)\). The vertex assignment is important: it is the map indexed \(i\) that is geometrically eligible at \(V_i\). In any hypothetical fractional solution the images \(Y_i\) lie in \(Q\) after naming the maps this way. Indeed a.e. source coverage gives coverage of the whole closed source by the three closed inverse masks; no inverse square can contain two vertices since \(2r>\sqrt2\). Three vertices and three maps then give the unique assignment. **The theorem concerns angles after that assignment, not every permutation of the three angles relative to the three tips.**

Let
\[
 U_i^0={1\over 1000^2+A_i^2}\begin{pmatrix}
 1000^2-A_i^2&-2000 A_i e_i\\
 2000 A_i&(1000^2-A_i^2)e_i
 \end{pmatrix},
 \quad (A_0,A_1,A_2)=(10754,478,-567),\quad(e_0,e_1,e_2)=(-1,1,-1).
\]
For every independent choice \(\|U_i-U_i^0\|_\mathrm{op}\le 1/200\) and for **every** three positions \(Y_i\in Q\), no nonnegative area densities \(u_i\) on \(S\), carried by their named maps into \(Q\), can have both marginals equal to unit area density on the two hosts. The conclusion for unrestricted compact dissections with these three moves follows. If a different indexing is used, relabel both the displayed tip and its associated angular condition together.

The [checker at aeba9868](https://github.com/tara-sooo/math/blob/aeba9868f87efa8afbd10379b787b21e7ffedb0b/research/regular-polygon-dissection-wild-boundary/round-37/check_solid_samples_and_one_rank_two_window.py) uses only standard Python integers and fractions. It has no LP solver, polygon library, random numbers or external project dependencies. A numerical search proposed the decision tree; the verifier trusts none of its geometry, prunings or signs.

## 1. How a fixed point cuts the translation space

Area allocation implies that **every** source point has a feasible image and every target point a feasible preimage. A missing point has positive distance from a union of finitely many closed masks; its relative host neighborhood has positive area. This is geometric, not an assertion that a fractional color is defined at the point.

Suppose the remaining possible positions have the form \(P_0\times P_1\times P_2\), with the \(P_i\) closed convex polygons in the position planes. Start with three copies of \(Q\). For a fixed source probe \(x\), at least one \(i\) has \(Y_i+U_i(x-V_i)\in Q\). For that \(i\) clip *only* the polygon \(P_i\) by the four translated square half-planes. For a fixed target probe \(y\), at least one \(i\) has \(V_i+U_i^\mathsf{T}(y-Y_i)\in S\); now clip \(P_i\) by the corresponding three half-planes instead. Always branch over all three labels, including those found later to be impossible. In either case every child is another product of three polygons. No vertex color order or connectedness is implicit in a product test.

In the code use the nominal matrices and relax the unit-normal signed inequalities by \(8\eta/5\) for a source probe, \(3\eta/2\) for a target probe, \(\eta=1/200\). These dominate respectively \(\eta\operatorname{diam}S=2r\eta\) and \(\eta\operatorname{diam}Q=\sqrt2\,\eta\). The true \(h,r,\sqrt3\) are enclosed between consecutive millionths using exact powers. Function \(\mathtt{linear}\) pushes twice the *sum* of all coefficient rounding errors into the outer constant, valid on the whole candidate box. Thus **untransformed** probe coordinates may be fixed in the true hosts, not in a nominal triangle with slightly different area. The resulting clipping inequalities are directed rational outer tests.

The frozen finite tree uses 16 source probes, specified by barycentric coordinates on or inside the triangle, and 38 target probes with rational coordinates. They are selected by index from the deterministic list in \(\mathtt{sample\_points}\). Branches may reuse probes. Clipping a closed polygon keeps its closed side, includes both endpoints when on the clipping line and inserts the rational line crossing when their signs differ. Segments and singletons are kept; a facing boundary alone is never declared empty.

## 2. The single receiver-window pattern

Let \(\rho=1/1000\). At every nonempty final leaf and **for each position tuple there** the certificate finds existence of a receiver center \(y\). Its locations may differ across the same leaf. The true points \(x_1=f_1^{-1}y\), \(x_2=f_2^{-1}y\) satisfy:
* the open radius-\(\rho\) disks at \(x_1,x_2\) are contained in \(S\) and the one at \(y\) is contained in \(Q\);
* \(f_0x_1\) and \(f_0x_2\) are at least \(\rho\) below \(Q\); \(f_2x_1\) is at least \(\rho\) above \(Q\), and \(f_1x_2\) is at least \(\rho\) to its right;
* \((x_2)_1-(x_1)_1\ge2\rho\), where the subscript denotes the horizontal coordinate.

Thus these two disjoint open source disks can use only 1 and 2 respectively. Their images are the *same* disk of area \(\pi\rho^2\), too small for \(2\pi\rho^2\) of incoming mass.

For completeness, to verify existence rather than guess the center, impose square, triangle, separation and escape inequalities first at the nominal matrices. Shrink every signed inequality by \(\rho\) plus an angular loss. There is no loss in \(y\in Q\). Each own inverse changes by at most \(\sqrt2\,\eta<3\eta/2\), so the triangle margins and the half-separation predicate cost at most \(3\eta/2\). Once the true inverse lies in \(S\), its rival forward image versus the nominal two-step image changes by at most \((\sqrt2+2r)\eta<3\eta\). This ordering avoids assuming an unknown rival image is feasible. The lower-directed signed inequalities with integer coefficients imply all the true inequalities; explicit coordinate bounds \(|y_j|\le2\) validate their rounding.

For rows \(a_j\cdot y+b_j(Y)\ge0\), eliminating the two coordinates of \(y\) is exact. By Farkas' lemma it suffices to test \(\sum \lambda_j b_j(Y)\ge0\) for the nonnegative dependencies \(\sum\lambda_j a_j=0\). The extreme rays of this cone have minimal support of size at most three: a zero normal, an opposing collinear pair, or a triple with common strict sign of cyclic determinants. Normalizing their rational weights and deduplicating gives 205 rows in \(Y\). Hence there is no continuous receiver search in the verifier. Each row's minimum on \(P_0\times P_1\times P_2\) is its constant plus the three *independent* minima at the vertices of the respective closed polygons. This proves the quantifier order \(\forall Y\ \exists y\), not the stronger and unnecessary \(\exists y\ \forall Y\).

## 3. Certificate, scope and reuse

A fresh run from the pinned content returns:

~~~
used 54 by tag (0 source, 1 target) {1: 38, 0: 16}
branches empty rank2 maxdepth [140, 199, 82, 33]
exact minimum normalized row margin
30079308042673325283229/77869574440879963029750000
~~~

Thus \(199+82=2\cdot140+1\), as required for a complete ternary tree. This excludes the entire closed neighborhood, not merely the nominal matrices or a grid of translations. A failed guess, missing child or empty-cell misclassification aborts the checker. The positive example for [cyclic marked rims](proof_strategy_audit_bilateral_rims_and_defect_budget.md) uses the nominal matrices here; accordingly the current exclusion is not an emptiness test for geometric rim order alone.

**Reusable distinction.** For any finite collection of named motions of two convex polygonal hosts with fixed angular data, coverage of a prescribed point, after its carrier label is chosen, restricts only that one translation by affine half-planes. A tree of these necessary choices consequently preserves a Cartesian product and can be checked without subdivision of translation axes. The projected one-receiver window tests the original capacities rather than merely supports. More patterns, other receivers or actual material restrictions could be necessary at other angles; no global finite depth, uniform angular radius or classification of all triangle–square isometries follows here.
