# Explicit unconditional triangle family: every regular target with at least 200 sides

**Theorem.** For every integer \(m\ge200\), an equilateral triangle and an equal-area regular \(m\)-gon cannot have a three-motion fractional area allocation, even allowing arbitrary rotations and reflections. In fact at least one of the two geometric covers fails on an open disk, or two disjoint open disks on one side have just the same single admissible preimage disk on the other side. Thus every dissection of the original kind for these pairs has **at least four interior components in total**. The proof does not require any boundary smoothness, local connectedness, area-zero seams, or angular arithmetic. This is an upper bound on a sufficient threshold, not its minimum and **not the full regular-polygon theorem**.

The [earlier argument](triangle_disk_and_large_regular_hosts.md) excluded a limiting disk and proved an unspecified threshold by compactness. The [two-dimensional shield certificate](equilateral_disk_two_to_one_shield_certificate.md) showed that already two-to-one witnesses suffice at the limit. Here we use a different, direct finite computation to cover a quantitatively controlled neighborhood of the disk. The full continuous pose space is covered, not just a sample of isometries. All final box decisions use integer predicates.

## 1. Geometric normalization

Normalize the target \(T\) to circumradius 1 centered at zero, let \(r=\cos(\pi/m)\), and put \(\varepsilon=1-r\). Then \(B_r\subset T\subset B_1\), and for \(m\ge200\)
\[
 0<\varepsilon\le \tfrac12(\pi/200)^2<.000124 .
\]
Use the complex source vertices \(v_i=R V_i,\ V_i=e^{2\pi\mathrm i i/3}\) and \(a_i=2\pi i/3\). Here
\[
 R^2=\frac{2m\sin(2\pi/m)}{3\sqrt3},
 \qquad R_0=1.555,\qquad |R-R_0|<.0002 .
\]
The last bound follows for the full range from \(1-x^2/6\le\sin(x)/x\le1\) at \(x=2\pi/m\), \(3.14159<\pi<3.14160\) and \(1.73205<\sqrt3<1.73206\). In particular the altitude exceeds 2, and \(s-2>.65\) for the true side length \(s=\sqrt3 R\).

Assume the two closed geometric covers hold; if not, there is a strict missed open disk. The three motions can be indexed so that \(y_i=f_i v_i\in T\): each inverse target contains at most one vertex. Both rays of the true sector at \(v_i\), to length \(d=.65\), must use \(i\), since any other inverse target lies in the radius-2 ball about its own vertex. In the unit disk the image triangle equals its true \(\alpha=\pi/3\) cone at \(y_i\) (the opposite side has distance \(>2\)). Let \(J_i\) be its forward outer-circle arc, omitting a possible isolated own apex. Its length \(\ell_i\le2\alpha\). If the apex is interior, the angle of \(X-y_i\) as \(X\) traverses the unit circle has derivative
\[
 (1-y_i\cdot X)/|X-y_i|^2\ge1/(1+|y_i|).
\]
Consequently \(1-|y_i|\le(2\alpha-\ell_i)/\alpha\le2\alpha-\ell_i\). For a boundary apex this radial inequality is immediate; the arc inequality follows from the same inscribed-angle formula away from the apex. No part of the argument treats a boundary apex as just an ordinary point of its own forward arc.

All true \(m\) vertices belong to the union of the three arcs and at most three isolated apices. Its complement on the outer circle has at most six intervals, each no longer than \(2\pi/m\). Thus its total angular length is at most \(\eta_0=12\pi/m\). Since \(\sum\ell_i\le2\pi\), the individual deficits \(2\alpha-\ell_i\), and \(1-|y_i|\), are at most \(\eta_0\). These coarse estimates also ensure every arc is a genuine positive-length arc.

## 2. A second-order bound using the *whole* inner circle

For each bounding direction \(u\) of the true cone, \(|y_i+d u|\le1\). Hence if \(1-|y_i|\le\eta\) then
\[
  -y_i\cdot u\ \ge\ \frac{d^2-2\eta}{2d}.
  \tag{1}
\]
When the right-hand side is positive this holds for *every* unit direction of the cone: express it as a positive linear combination of the two extreme directions, whose coefficients have sum at least 1. For initialization use the slightly sharper numerator \(d^2-(2\eta_0-\eta_0^2)\): \(\eta_0\le12\pi/200<.18850\) gives \(-y_i\cdot u>.06\).

Here is one inner-to-outer iteration. Suppose \(a=-y_i\cdot u\ge a_*>0\) for all these directions. The intersections of \(y_i+t u\) with the two radii satisfy
\[
 t_1=a\pm b,\quad t_r=a\pm\sqrt{b^2-(1-r^2)},\qquad
 b=\sqrt{a^2+1-|y_i|^2}\ge a_* .
\]
For the values below, \(a_*^2>2\varepsilon\). Every nonnegative inner root differs from the corresponding outer root by at most
\[
 {2\varepsilon\over a_*+\sqrt{a_*^2-2\varepsilon}} .
 \tag{2}
\]
For the plus root the associated outer point belongs to \(J_i\); for the minus root the outer root is nonpositive, so the inner point is within the same bound of \(y_i\). In the latter case use its radial projection \(\widehat y_i=y_i/|y_i|\). Specifically if the inner point is \(rX\) with \(|X|=1\), and its distance to a point \(w\) of the respective kind is at most \(L\), its circular angular distance from \(w/|w|\) is at most \(\arcsin(L/r)\): use the distance from \(rX\) to the line through \(0,w\); their dot product is positive since \(L<r\). This estimate avoids counting a radial displacement a second time.

Every inner-circle point belongs to some true cone. Thus the angular enlargements of each \(J_i\) and each singleton \(\widehat y_i\) by that distance cover the whole outer circle. If the distance is at most \(k\varepsilon\), the angular length missed by \(\bigcup J_i\) is at most \(12k\varepsilon\). This is also an upper bound for the sum of the three arc deficits, for any pairwise overlap, and for each \(1-|y_i|\). Indeed \(\sum\ell_i\le2\pi\).

For clarity, the following elementary outward bounds in (1), (2) cover all \(m\ge200\).
* From \(a_*=.06\), (2) and \(\varepsilon<.000124\) give angular distance \(<18\varepsilon\). Therefore use \(\eta_1=216\varepsilon\) in (1), obtaining \(a_*>.28\).
* With \(a_*=.28\), the angular distance is \(<(11/3)\varepsilon\). Now \(\eta_2=44\varepsilon\) gives \(a_*>.315\).
* With \(a_*=.315\), the angular distance is \(<(10/3)\varepsilon\). Hence we may use
\[
             \eta=40\varepsilon<.00496
 \tag{3}
\]
for the sum of all deficits, all uncovered length, each overlap, and every apex radial error. The inverse sine comparisons follow, e.g., from \(\arcsin x\le x/\sqrt{1-x^2}\) at these bounds; \(r>1-.000124\). In contrast, the first estimate based on the individual outer vertices alone was only first order in \(1/m\).

## 3. Three parameters, with no angular approximation in the linear parts

Order the arc midpoints cyclically, with arguments \(b_i\). Their consecutive gaps are between \(2\alpha-2\eta\) and \(2\alpha+4\eta\): smaller angular separation of a pair would give overlap greater than \(\eta\), since both arc lengths are at least \(2\alpha-\eta\). They therefore have this cyclic order also at their endpoints. More precisely let \(g_i\) be the *signed* gap between the end of \(J_i\) and the start of \(J_{i+1}\). Then \(|g_i|\le\eta\): a negative gap is an overlap, and a positive gap is uncovered, as the third arc cannot reach the interval between these adjacent endpoints (it would have to pass a neighboring midpoint, which is farther than its half-length). Writing \(d_i=2\alpha-\ell_i\), the phase increment is
\[
 b_{i+1}-b_i-2\alpha=g_i-(d_i+d_{i+1})/2
     \in[-1.5\eta,\eta] .
\]
Lift the three errors \(b_i-a_i\) to a common interval. Their pairwise differences are these increments or their negatives, because the three increments sum to zero. Rotate the target by the midpoint of the maximum and minimum errors, obtaining
\[
                      |b_i-a_i|\le .75\eta .
 \tag{4}
\]
Independently choose coordinates in the source by its full equilateral symmetry so the matching source vertices are \(RV_i\). Cyclic permutations of indices remain available; the four sign triples \(+++, -++, --+, ---\) therefore represent all possible determinants of general rigid motions.

Write \(\psi_i\) for the direction of the actual inward **bisector** at \(y_i\). The two far endpoints \(q_+,q_-\) of \(J_i\) are on the respective true bounding rays, at distances at least \(d=.65\) from \(y_i\). The all-direction inequality \(-y_i\cdot u>0\) shows that \(\widehat y_i\) is outside the entire forward arc. This includes the boundary-apex case: both tangent directions are strictly excluded, so the forward arc is separated from the isolated apex. Replacing \(y_i\) by \(\widehat y_i\) changes each endpoint chord direction by at most \(\arcsin(\eta/.65)<1.55\eta\). The *average* of those two chord directions at the radial apex is the direction of the chord to \(e^{\mathrm i b_i}\). This is the inscribed-angle formula on one continuous branch away from the apex; it does **not** have an error involving the actual length of \(J_i\). If \(\varphi_i=\arg\widehat y_i\), this gives, modulo a full turn,
\[
       |\,2\psi_i-b_i-\varphi_i-\pi\,|\le3.10\eta .
\]
Choose \(t_i=\psi_i-a_i\) on the inward branch. Then
\[
 \left|y_i-Y_i\right|<4.85\eta,\qquad
             Y_i=-V_i e^{2\mathrm i t_i}.
 \tag{5}
\]
Indeed the angular error in (5) is at most \(3.10\eta+.75\eta\), and the radial error at most \(\eta\). Moreover \(|t_i|\le\pi/3\). To see the branch and margin explicitly, both circular distances of \(\widehat y_i\) to the endpoints of \(J_i\) are at least \(d-\eta>.64\) (chord length is at most angular distance). It is on the exterior side, so it remains separated by more than .63 in angle from the ideal arc \([a_i-\alpha,a_i+\alpha]\), whose ends differ by at most \(1.25\eta\). For that ideal arc and the radial apex the inward bisector \(a_i+\widetilde t_i\) has \(|\widetilde t_i|\le\pi/3-.63/2\), by the same inscribed-angle formula. The actual \(\psi_i\) differs from it by at most \(1.55\eta+.75\eta/2<.01\). This proves the stated parameter range with room to spare.

For \(s_i=\det f_i\) write \(z^{[+]}=z,\ z^{[-]}=\bar z\) and define the orthogonal linear part \(Q_i(t)\) by sending the source bisector \(a_i+\pi\) to \(a_i+t\) with sign \(s_i\). In complex form it multiplies \(z^{[s_i]}\) by \(-e^{\mathrm i t}\) for \(s_i=+\), by \(-V_i^2 e^{\mathrm i t}\) for \(s_i=-\). The actual linear part of \(f_i\) is **exactly \(Q_i(t_i)\)**. Thus changing the apex using (5), then replacing the source radius by \(R_0\), costs only translation error \(4.85\eta+.0002\), not this quantity times the source diameter.

## 4. Exact interval cover and its local Hall decisions

Put \(h_i=\tan(t_i/2)/\sqrt3\), so \(h_i\in[-1/3,1/3]\). Cover by closed cells \(|h_i-q_i/Q|\le1/(2Q)\) with integer indices. On such a cell the angular error relative to its center is \(\le\sqrt3/Q\). At rational \(h\), \(e^{\mathrm i t}=(1-3h^2+2\mathrm i\sqrt3 h)/(1+3h^2)\); hence every center model
\[
        F_i z=-V_i e^{2\mathrm i t}+
                      Q_i(t)(z-R_0 V_i)
\]
has coefficients in the rational quadratic plane. On the fixed model triangle \(S_0=R_0\operatorname{conv}\{V_i\}\), the additional forward error from replacing \(t_i\) by a cell center is \((2+\sqrt3 R_0)\sqrt3/Q<8.14/Q\). The additional inverse error on the unit disk is at most \(4\sqrt3/Q\) by subtracting the two inverse formulas. The Hausdorff distance between the images of the true and model triangles adds at most .0002 to the forward bound. Corresponding strict margins \(1-r<.000124\) in the target and \(d_H(S_0,S)<.0002\) in the source are allowed for as well.

The checker uses scale \(D=10^6\) and outward allowances
\[
   A=\lceil 8.5D/Q\rceil+25000,\qquad C=2A+1000 .
\]
In particular \(4.85\eta<4.85\cdot40\cdot.000124=.024056\). The .025 term still leaves room for **both** source-radius errors, the target inradius gap, and the fixed-point roundoff described below. A positive test on a source probe uses only a point at signed true-side margin \(>.001\) in \(S_0\); a target probe has model radius \(<.999\). These probes are strictly in the corresponding actual hosts.

* A source cover failure is detected if all three model images lie strictly outside radius \(1+A/D\). A target cover failure is detected if all three inverse images are strictly outside the model triangle by supporting-line margin \(A/D\).
* A source probe supplies a slot \(i\) when its model image lies strictly within radius \(1-A/D\). Its target image is unique to that slot if for **both** others \(j\), the inverse through \(F_j\) of that image is strictly past a supporting side of \(S_0\) by \(C/D\). Having two such distinct slots gives a two-to-one obstruction. In the true maps their target images are distinct since each is excluded from the other's true image triangle. Shrink the source ball to obtain disjoint image balls with the same uniquely legal preimage.
* In the reverse test an inner-circle target probe supplies a slot if its model inverse lies inside \(S_0\) by \(A/D\); for each competitor the forward image of that point must be strictly outside radius \(1+C/D\). Two such slots are the reversed two-to-one obstruction. The double comparisons only matter on the intersected single-slot **allowed** bits: on those slots the intermediate actual point is in the actual host. Equivalently the forward direction compares the actual target image to \(F_j(S_0)\), using a motion error on the first slot plus the Hausdorff error of the competing triangle, while the reverse direction compares the two images of the matched actual source point. Thus no global \(A/D\) assertion for unrelated far-away test points is needed.

[check_triangle_regular_uniform_rank_two.py](check_triangle_regular_uniform_rank_two.py) is fixed at 97d1bcd4e0b73da75d47cbf226c04cbd1478e06d, blob 7d35fe228de10743adfafb501554095bde0c3fbd. It floors the two real coefficients in \(x+\mathrm i\sqrt3y\) of the unit multiplier and of the translation apex to integers divided by \(D\). Each such complex error is at most \(2/D\). A forward or inverse application floors the output coordinates once more. At source/target probes, including the intermediate probes in a composed exclusion, every operand distance from its local base is below 10. Each approximate application therefore has Euclidean error \(<(2+20+2)/D\); a composition has error \(<50/D\) since the exact intermediate motion is an isometry. This is dominated by the fixed margins above. All array arithmetic uses signed 64-bit *integers*: coordinate magnitudes at the tested operations are below \(10D\), so the product/sum and squared-norm tests are below \(10^{15}<2^{63}\). Rational coefficient initialization uses arbitrary-precision arithmetic. Supporting distance tests use \(2D\) times the minimum of the three signed distances to true-side lines of \(S_0\); circle tests compare exact squared norms. Numpy bit packing only implements intersections of finite sets of witness probes.

The initial grid denominator is 48. A surviving triple box at \(Q\) is covered by its 27 children centered at indices \(3q_i-1,3q_i,3q_i+1\) with denominator \(3Q\). Children entirely outside the true cube may be omitted. The table lists the surviving boxes **after** the corresponding full stage, not candidate homeomorphisms or samples.

| determinant signs | \(Q=48\) | \(Q=144\) | \(Q=432\) | \(Q=1296\) |
|---|---:|---:|---:|---:|
| \(+++\) | 19546 | 2873 | 340 | 0 |
| \(-++\) | 19988 | 15525 | 4 | 0 |
| \(--+\) | 20166 | 15953 | 67 | 0 |
| \(---\) | 19938 | 6934 | 412 | 0 |

Thus all isometries have an open rank-one or rank-two failure for **every \(m\ge200\)**, for every orientation of the regular target. This finite certificate is independent of the curved boundary of any compact pieces. The passage from a putative three-core dissection to the necessary fractional transport is the [audited supported-allocation reduction](../round-14/fractional_degeneracy_compactness.md), not an assumption of disjoint measurable *closed* piece masses. The finite computation has not been formalized in Lean; the remaining smaller side counts and all other first polygon types require separate arguments.
