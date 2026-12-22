# A three-angle family of triangle–square poses is impossible for every translation

This implements the [independent strategy audit](proof_strategy_audit_bilateral_rims_and_defect_budget.md). The exact control there has feasible rim switches and two convex covers but cannot transport area. Here, for a **nonempty open angular neighborhood** of its three linear parts, we exclude **all** translations, not just perturbations of the example's six translation coordinates. The proof discards the proposed common-point variables altogether; it also allows a two-color target rim, not just a fully active three-color rim. It gives no conclusion for general angles outside this family.

## Statement

Take the source equilateral triangle and target unit square
\[
 v_0=(0,h),\quad v_1=(-r,0),\quad v_2=(r,0),\qquad Q=[0,1]^2,\qquad h=3^{1/4},\quad r=1/h.
\]
Their areas both equal one. In a putative witness of total interior-component count at most three, use the standard three-core reduction and label the unique donor at \(v_i\) by \(i\). In particular the triangle side \(2r\) exceeds the diameter of the square, so different source tips have different labels. A three-core counterexample has all the required pair contacts by the preceding reductions. Put
\[
   f_i(x)=U_i(x-v_i)+Y_i,\qquad
   U_i^0=\begin{pmatrix}c_i&-e_i s_i\\ s_i&e_i c_i\end{pmatrix},
   \qquad (e_0,e_1,e_2)=(-1,+1,-1).
\]
To specify the reference rotations set \(B=1000\), \((A_0,A_1,A_2)=(10754,478,-567)\), and \((c_i,s_i)=((B^2-A_i^2),2A_iB)/(B^2+A_i^2)\). **If each \(\|U_i-U_i^0\|_{\rm op}\le1/200\), the witness is impossible, with no restrictions on any \(Y_i\)**. In particular the angles can turn independently by up to \(1/200\) radians in either direction. The condition is on the normalized linear parts, not on a guessed correspondence of target corners or on where the tips land. A global rigid change of coordinates or permissible symmetry transports this statement.

The conclusion also holds for an area allocation posited *together with* the rim and corner hypotheses used below; those hypotheses are justified for a three-core witness, not asserted for every fractional allocation.

## 1. Weak geometric inputs, and the 60 alternatives

Only the following inputs from the physical theory enter the angular test.

* The [source side rule](triangle_square_physical_source_arms.md), or [cyclic rim selection](cyclic_three_arc_rim_selection.md) applied with the three exclusive triangle tips as anchors, gives one switch \(p_i\) on \(v_iv_{i+1}\). Its two closed subsegments belong to the two endpoint colors in order. Test only that the two incident switches of each color land in \(Q\), plus \(Y_i\in Q\); convexity controls the intervening straight segments.
* On the target, if all three colors have an exclusive true-rim point, the same cyclic lemma gives three arcs, one per label. If a color is suppressed, the other two give two arcs covering the whole rim, with no constraint that the unused one comes to a switch, or even to the rim. We handle both alternatives. In particular the expensive separate theorem that suppression is impossible is **not** required here.
* No color can own two opposite square corners. When its apex \(Y_i\) is neither endpoint of a square diagonal, the angle subtended by those endpoints at \(Y_i\in Q\) is at least \(90^\circ\) (the square is in the disk with this diameter), whereas the true triangle tip's cone opens only \(60^\circ\). If \(Y_i\) itself is one endpoint, its little solid tip sector must fit the \(90^\circ\) square corner. Its bisector is at most \(15^\circ\) from the diagonal, so the opposite corner has axial depth at least \(\sqrt2\cos(15^\circ)=(1+\sqrt3)/2>h\), outside the finite triangle. This uses only the mandatory local source tip sector.

Enumerate square edges counterclockwise from \((0,0),(1,0),(1,1),(0,1)\). Record the edge of the preceding switch for the first label, \(s=0,1,2,3\), and the cyclic list of counts of encountered true vertices on each selected arc. A three-label order is \((0,1,2)\) or \((0,2,1)\), up to cyclic shift. Counts in \(\{0,1,2\}\) summing to four give six possibilities. These are 48 alternatives. With two labels choose the omitted one in three ways, order the two remaining labels by index (their cyclic rotation is immaterial); both counts have to be two. These are 12 more. The condition of no opposite corners justifies the count upper bound. A switch at a true corner can be represented using the outgoing edge and counting that vertex in the arc ending there. Prescribing both endpoints of every assigned arc retains closed ownership there, also in coincidences. A zero-corner arc on one edge has increasing switch parameters. An empty geometric mark on the suppressed color is not turned into an extra target constraint.

The linear base uses only those rim vertices and switches: the three \(Y_i\)'s (six reals), the three source switches and at most three target switches (six more). In two-label alternatives one target coordinate is a harmless dummy. All twelve coordinates lie in \([0,1]\). Four zero columns left over from an earlier/common-point formulation can be set to zero. There are **no** common-center conditions, no guessed sign of an affine rim defect, no uniform-center condition, and no classification of any bad component in the rest of this computation.

## 2. Uniform angular relaxation and an area obstruction with a movable center

Write \(F_i^0(x)=U_i^0(x-v_i)+Y_i,\ G_i^0=(F_i^0)^{-1}\). The translations \(Y_i\) are the unknowns, not fixed numerical sample translations. In each base row use \(F_i^0\) or \(G_i^0\). For the mapped source marks relax all unit-normal square guards by \(8\eta/5\); for the pulled-back target marks relax all unit-normal triangle guards by \(3\eta/2\), \(\eta=1/200\). These are outward bounds: for \(x\in S,\ y\in Q,\ Y_i\in Q\) the relevant errors are at most \(|x-v_i|\eta\le 2r\eta<8\eta/5\) and \(|y-Y_i|\eta\le\sqrt2\eta<3\eta/2\). The unperturbed requirement \(Y_i\in Q\) is imposed exactly. The three triangle guards are \(x_2,(h-x_2-\sqrt3 x_1)/2,(h-x_2+\sqrt3 x_1)/2\). Their normals are unit. The four square guards, in order, are \(x_1,1-x_1,x_2,1-x_2\).

For every marked pose not already ruled out by the base, the system finds some \(y\in Q\); **\(y\) may depend on the translations**. Put \(x_i^0=G_i^0(y)\) for \(i=1,2\). Seek the following 15 strict-margin conditions at the nominal matrices.

1. The four guards of \(y\) are at least \(\rho=1/1000\).
2. All six triangle guards of \(x_1^0,x_2^0\), and \(((x_2^0)_1-(x_1^0)_1)/2\), exceed or equal \(\rho+3\eta/2\).
3. For \((i,j)=(1,0),(1,2),(2,0),(2,1)\), respectively require the negatives of square guard no. 2, 3, 2, 1 (zero-based) of \(F_j^0(x_i^0)\) to be at least \(\rho+3\eta\).

The true \(x_i=f_i^{-1}y\) differ from \(x_i^0\) by at most \(\sqrt2\eta\). Since the nominal points are in \(S\), replacing \(F_j^0(x_i^0)\) by \(f_j(x_i)\) costs at most \((\sqrt2+2r)\eta<3\eta\). Thus the two distinct source open disks of radius \(\rho\) about \(x_1,x_2\) are disjoint and lie in \(S\). Both alternative moves at each disk miss \(Q\); their only possible receiving disk is the single radius-\(\rho\) disk at \(y\). This violates the necessary open area inequality by \(\pi\rho^2\). If closed, strictly separated disks are desired take radius \(\rho/2\). This is not merely a collision of isolated closed sites.

## 3. Two finite exact dual calculations

At fixed reference matrices every expression above is affine in the base variables \(v\) and the two receiver coordinates \(y\). The [stand-alone certificate](https://github.com/tara-sooo/math/blob/5af7065bb033227d68115faeb844fae1455ce583/research/regular-polygon-dissection-wild-boundary/round-37/check_bilateral_angle_neighborhood.py) uses Python's standard library and exact rational arithmetic only. There is no call to an optimizer or a trigonometric approximation. It isolates \(h,r,\sqrt3\) in rational brackets of width \(10^{-6}\), checked by powers, and builds the affine coefficients using outward interval arithmetic.

* To make a base inequality necessary, round its nonconstant coefficients to the nearest \(10^{-6}\) and **increase** its constant by the total interval error. For an obstruction inequality round them likewise and **decrease** its constant instead to make it sufficient. Each coefficient error is multiplied by 2, a bound on the absolute values of all coordinates. Explicit \([-2,2]^2\) bounds on the existential receiver coordinates ensure this is not circular. Normalize the resulting integer rows by positive common factors.
* For the sufficient system \(a_j\cdot y+L_j(v)\ge0\), use the elementary theorem of alternatives: there is a receiver \(y\) iff every \(\lambda\ge0\) with \(\sum\lambda_j a_j=0\) satisfies \(\sum\lambda_jL_j(v)\ge0\). The extreme positive dependencies of vectors in \(\mathbb R^2\) have just one zero vector, two opposite vectors, or three with a strictly positive barycentric relation. This follows by taking a support-minimal positive dependency, or by normalizing \(\sum\lambda=1\) and counting the independent constraints. The checker enumerates them using integer \(2\times2\) determinants; repeated inequalities can be removed. There are 205 resulting inequalities. A preselected finite grid of possible centers would not verify this projection.
* An embedded dual certifies each remaining implication. For integer affine rows \(R_j(v)\ge0\) in the outer base and a target inequality \(p(v)\ge0\), the file supplies nonnegative rational weights. It subtracts \(\sum\lambda_j R_j\) from \(p\); if the residual constant is greater than twice the sum of the absolute residual nonconstant coefficients, the implication holds on \(|v_l|\le2\). For an impossible base, use \(p=0\): the same strict check would force \(0>0\). The weights need not be exact LP optimizers; this certificate never relies on a numerical LP verdict.

The fixed file was read back from its commit and the research branch (identical blob `055a7d066cc3391be89fe0282556b8ce4cf6925c`) and independently executed from the fixed content, exit 0. Output:
```
square rim charts: 60 empty via exact duals: 58 remaining charts barred by two disks: 2
projected receiver inequalities per remaining chart: 205 spectral-norm radius: 1/200 disk radius: 1/1000
PASS: all translations and all cyclic marked-rim assignments
```
The only two linear bases for which the receiver implication rather than a contradiction was supplied are \(((0,1,2),s=0,(1,1,2))\) and \(((0,1,2),s=3,(2,1,1))\). This is a verified open region and a test of a method; it is not a measure estimate of the full remaining angle space. The comparison of the full fixed 3-angle range with this region, or proof that an absolute two-site test suffices, remains open.
