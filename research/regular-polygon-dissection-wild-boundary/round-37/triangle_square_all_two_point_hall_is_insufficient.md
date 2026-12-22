# The equilateral triangle and square can pass every two-point Hall test

**Counterexample to a proof strategy, not to the dissection conjecture.** There are three explicit isometries for the unit-area equilateral triangle and square such that every set of one or two **distinct physical points** in either closed host has at least that many possible geometric images in the other. This includes all exceptional rim, vertex, and coincident-map sites; it is stronger than absence of generic two-disk tests. Nevertheless three disjoint square disks of radius \(1/20\) can use only **two** triangle disks of radius \(1/20\). Hence not even fractional area transport is possible.

The same pose has a geometrically exclusive positive rim patch for all three labels in *each* host, admits a cyclic selection of three closed geometric rim arcs in each host, and has open common intersections of the three masks in both placements. Exactly one transported triangle apex lies on the square rim, ordinarily and tangentially, and its mask contains the entire tangent prefix to the forward corner. The normalized group of relative motions has plane-dense translations. None of these assertions gives actual connected pieces, no third-order test bound is claimed, and no assertion here says that every all-interior pose passes two-point Hall. The obstruction matters even after eliminating non-tangent or multiple rim apices.

## 1. The explicit pose

Set \(h=3^{1/4}\), \(r=1/h\), \(S=\operatorname{conv}\{(0,h),(-r,0),(r,0)\}\), \(Q=[0,1]^2\). Write these triangle vertices \(V_i\) in the displayed order. For a rotation \(R_\phi\) put
\[
 f_i(x)=Y_i+R_{\phi_i}\operatorname{diag}(1,e_i)(x-V_i).
\]
Use
\[
\begin{array}{c|c|c|c}
i&Y_i&e_i&\phi_i\\\hline
0&(1,39/40)&-1&5\pi/6\\
1&(1/10,1/40)&+1&2\arctan(7/20)\\
2&(39/40,1/40)&-1&2\arctan(-11/20).
\end{array}
\]
All coordinates, rotations and predicates lie in the ordered field \(K=\mathbb Q(h)\). Shape normalization fixes the reference for directions; there is no numerical perturbation in the claim.

For a subset of \(S\), count *distinct points* among its images \(f_i(x)\) that belong to \(Q\); for a subset of \(Q\) use \(f_i^{-1}\) in the same way. Multiple feasible labels with the same geometric image count only once. The [standard-Python certificate](https://github.com/tara-sooo/math/blob/501cc2a3d14c056237ca672003fce3faa868e835/research/regular-polygon-dissection-wild-boundary/round-37/check_triangle_square_two_point_hall_control.py) checks the next statements directly. It does not depend on the prior no-two-*maps* theorem, on an angular box algorithm, or on a finite grid of test sites.

## 2. Finite exact tests for all points, including singular incidences

The polygons are represented by closed affine half-planes. To miss a polygon a point must strictly violate at least one supporting inequality. Thus a point of the closed host with no permissible image is found by selecting one violated facet for each of the three maps and testing feasibility. There are \(4^3=64\) choices from \(S\) and \(3^3=27\) choices from \(Q\), none feasible.

For two points, any violation after the one-point test has a single common neighbor \(y\) in the other **closed** host. Choose two different labels \(i,j\) witnessing two distinct preimages \(x_i,x_j\) of \(y\); the same isometry cannot carry distinct points to \(y\). These are affine functions of the two coordinates of \(y\). Include the closed host inequalities on \(y,x_i,x_j\). Necessarily the \(j\)-image of \(x_i\) and the \(i\)-image of \(x_j\) are both *outside* the receiving host. Indeed, neither can equal \(y\) by injectivity, so either would furnish a second neighbor if it were in the host. These strict outside conditions themselves ensure \(x_i\ne x_j\).

Let \(l\) be the third label. There are exactly three possibilities for a violation:
1. Its images of both \(x_i,x_j\) are outside the receiver.
2. It also sends \(x_i\) to \(y\), and its image of \(x_j\) is outside the receiver.
3. It also sends \(x_j\) to \(y\), and its image of \(x_i\) is outside the receiver.

The last two impose equality \(x_l=x_i\) or \(x_l=x_j\) by two coordinates (each encoded as two weak inequalities). This detail prevents treating an ordinary almost-everywhere statement as an all-point result. The controls enumerate all three unordered pairs of labels and all violated-facet choices. With \(y\in S\) the count is \(3(3^4+2\cdot3^3)=405\); with \(y\in Q\) it is \(3(4^4+2\cdot4^3)=1152\). No system is feasible.

Here is the complete underlying feasibility rule. A list of selected weak and strict affine half-planes in \(y\) has bounded closed relaxation, as the host constraints are included. Enumerate intersections of pairs of nonparallel boundary lines. Filter for all the selected **weak** inequalities, treating the strict ones as weak in this step. A nonempty bounded closed relaxation, even a segment or a point, contains a vertex so obtained. The original mixed system is feasible if and only if this set of surviving candidates is nonempty and every required strict row is positive at **some** surviving candidate. For sufficiency average one such point for each strict row; for necessity optimize each strict row over the bounded closed relaxation. It is safe to precompute a superset of the candidate intersections using the boundary lines of all alternatives. Extraneous feasible points are still points, and all actual vertices appear.

Intersections are represented homogeneously by \(2\times2\) minors. To order the field, reduce modulo \(h^4=3\). A zero vector of four rational coefficients is exactly zero, by Eisenstein at 3. For a nonzero cubic expression bound each power of \(h\) using positive rational isolating intervals with denominators successively squared; eventually the sign is strict. Thus exact tangent branches, coincident facet lines, rank-one affine equalities and weak boundary hits cause no tolerance decisions. The certificate returns zero violations in all \(64+27+405+1152=1648\) systems.

## 3. An explicit positive-area failure at the next rank

Work backwards from the square and put
\[
 q=(47/100,24/100),\quad s_2=f_2^{-1}q,\quad s_0=f_0^{-1}q,\quad
 q_2=f_1(s_2),\quad q_0=f_1(s_0).
\]
The root \(q\) can use just labels 2 and 0. Each of \(q_2,q_0\) can use just label 1, and their inverse images are respectively \(s_2,s_0\). In fact the following strict inequalities all hold with \(\rho=1/20\):
* \(q,q_2,q_0\) have distance \(>\rho\) to the boundary of \(Q\) and pairwise distance \(>2\rho\);
* \(s_2,s_0\) have distance \(>\rho\) to the boundary of \(S\) and distance \(>2\rho\) from each other;
* \(f_1^{-1}q\) and all \(f_j^{-1}(q_k)\) for \(j=0,2,\ k=0,2\) violate a triangle supporting half-plane by distance \(>\rho\).

These checks use exact squared distances and the exact triangle unit normal factors \(1,1/2,1/2\) in the defining inequalities. Three open square disks of total area \(3\pi/400\) must therefore be sent inside two triangle disks of total area \(\pi/200\). **The difference is \(\pi/400\).** For orientation only, \(s_2\) is near \((.308,.311)\), \(s_0\) near \((.091,.415)\); these rounded coordinates are not used in the proof.

## 4. What other necessary tests this pose passes

* On the oriented source edges \(V_iV_{i+1}\) choose switches at the fractions \(3/5,1/2,3/10\), respectively. At each switch both adjacent-label forward masks are legal, and each \(V_i\) goes into \(Q\). Thus convexity gives the six full selected geometric arms. All three true source vertices have a uniquely eligible label because \(2r>\sqrt2\), hence geometrically exclusive patches.
* With the square corners \(A=(0,0),B=(1,0),C=(1,1),D=(0,1)\), take \(p=(1/5,0),\ t=(1,39/40),\ w=(0,17/20)\). The three consecutive square chains \(p\!-\!B\!-\!t,\ t\!-\!C\!-\!D\!-\!w,\ w\!-\!A\!-\!p\) belong to geometric masks \(0,1,2\), respectively. Their endpoints are checked by closed inequalities. At each of \(B,C,A\) the other two masks have strictly positive distance. The tangent at the sole rim apex \(t\) points down the true side to \(B\). Thus this pose cannot be dismissed merely by testing geometric existence of the forward prefix or the cyclic arcs. These are not a proposed physical assignment along the seams.
* A small open neighborhood of \((0,3/10)\) is common to all three source masks, and one of \((1/3,1/3)\) to all three target masks. All the underlying host inequalities are strict.
* In the source plane \(f_0^{-1}f_2\) is a rotation with angle \(\phi_0-\phi_2\) modulo \(2\pi\). Since \(\cos\phi_2=279/521\), \(2\cos\phi_2\) is rational and not integral, impossible for a rational multiple of \(\pi\) by the algebraic-integer property of roots of unity. Thus this is a genuine irrational rotation. The square of \(f_0^{-1}f_1\) has identity linear part and exactly nonzero translation, checked in \(K\). The closure of its translation vectors under conjugation by powers of the rotation contains a full circle; differences fill a disk, so the translation subgroup is dense in the entire plane.

Unlike a nonregular control, or controls with many sides, this is the same \(3,4\) host pair that remains to be excluded. The [three-angle projection](three_angle_projection_for_two_disk_hall.md) therefore cannot yield a universal contradiction using these two ranks alone; its pass set is actually nonempty, even with the elementary rim-mask requirements above. It remains useful for pruning poses or for larger forced collections. This example does **not** imply that rank three suffices in all poses, that the all-interior apex stratum passes rank two, or that a positive-area allocation is possible.
