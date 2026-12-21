# Equal-area equilateral triangle and disk: two-to-one disks already suffice

Independent Round 34 supplement to [the triangle/disk proof](triangle_disk_and_large_regular_hosts.md), §§1–2 (fixed version dfc7e2eeb5fe64a1c48feb9f7871f258655b8e6a). For the *equilateral* triangle, a GIS/plot, numerical optimizer or a many-variable quantifier-elimination run is not needed. A short exact integer computation in two real variables rules out the triple-shield alternative before using a curvature-area contradiction.

**Theorem.** Fix the equal-area equilateral triangle and unit disk. For *each* choice of three Euclidean isometries in either orientation, either the geometric covers already fail on an open disk, or there are two distinct target open disks whose only legal source preimages lie in the same source disk, with equal radii. Hence throughout a neighborhood of the disk among equal-area convex targets, and in particular for every sufficiently many-sided equal-area regular target, at most a two-to-one local Hall witness is needed. This is an unconditional family of obstructions to the original compact dissection. The preceding paper already proved the nonexistence of fractional transport here. The improvement is the rank, and an explicit two-dimensional certificate ruling out the only higher-rank limiting geometry. No numerical threshold for the target side count follows from the checker alone.

## 1. What remains after imposing the cover and the two-to-one tests

Write the complex source vertices as \(v_i=R V_i\), where \(a_i=2\pi i/3,\ V_i=\exp(\mathrm i a_i)\) for indices \(i=0,1,2\) modulo three, and
\[
R^2=\frac{4\pi}{3\sqrt3},\qquad \kappa=\frac{R^2}{3}=\frac{4\pi}{9\sqrt3}.
\]
The minimum altitude exceeds 2. The cited paper, §§1–2, uses only both geometric covers and the exclusion of strictly open two-to-one collisions to prove the following. Each \(v_i\) has its own unique permissible motion \(f_i\), \(y_i=f_i(v_i)\) is on the unit circle, and the three 120-degree forward arcs \(J_i\) cut out by the image triangle cones partition this circle, with their own apices separated from them. There must be a common interior point \(p\) of the source triangle with \(f_i(p)=y_{\rho(i)}\), where \(\rho\) is a fixed-point-free three-cycle and \(y_{\rho(i)}\) lies strictly inside \(J_i\). In particular this is a statement about the *same physical point* in all three equations. To recall why two-to-one suffices up to this point: two crossing cap boundaries in the open triangle must both be shielded by a different image apex. Otherwise, just into the two disks near a tangent direction outside any shielding apex cones, both target neighborhoods are each uniquely supplied by the same source neighborhood. The target images in this construction are distinct: they are near points in the disjoint interiors of different forward arcs. The connected cap overlap graph and only three available apex incidences then force exactly the single \(p\) above.

All these tests are unaffected by fixed, independently chosen source and target congruences, including reflections, and by reindexing the triples. Choose unit complex coordinates for which the midpoints of the target forward arcs are \(V_i\) and the corresponding source vertex is \(RV_i\). These coordinate choices are possible because *every* permutation of three equilateral vertices is induced by an isometry. Reverse the cyclic enumeration in both planes if necessary to make \(\rho(i)=i+1\). Write
\[
 y_i=e^{\mathrm i(a_i+\pi+2t_i)} .
\]
The apex lies outside its own closed arc, so the representative has \(-\pi/3<t_i<\pi/3\). Its being in \(J_{i-1}^\circ\) further gives \(0<t_i<\pi/3\). The target bisector of the inward cone is in direction \(a_i+t_i\): its two bounding chords join the apex to \(e^{\mathrm i(a_i\pm\pi/3)}\), and the chord to the midpoint has that bisecting direction. The source bisector has direction \(a_i+\pi\). Set \(s_i=\det f_i\in\{-1,+1\}\). Acting on directed angles, the linear part of \(f_i\) therefore sends
\[
 a_i+\pi+\theta\ \longmapsto\ a_i+t_i+s_i\theta .
\]
No assumption that the three signs agree is used.

## 2. Three equations on the source point alone

The nonzero vector \(y_{i+1}-y_i\) has direction \(a_i+t_i+t_{i+1}-\pi/6\) modulo \(2\pi\) and length \(2\sin(\pi/3+t_{i+1}-t_i)\). The sine is positive since \(0<t_i,t_{i+1}<\pi/3\). Let \(\xi=p/R\) and \(h_i=(V_i-\xi)\overline V_i=|h_i|e^{\mathrm i\beta_i}\). None of the \(h_i\) vanishes, since \(p\) is interior. The equation \(f_i(p)-f_i(v_i)=y_{i+1}-y_i\) gives
\[
 \beta_i=s_i(t_{i+1}-\pi/6),\qquad
 R|h_i|=2\sin(\pi/3+s_i\beta_i-s_j\beta_j),\quad j=i-1.
\]
The arguments are taken in the continuous ranges supplied by the source cone (or just as identities modulo \(2\pi\)).

In real coordinates \(\xi=x+\mathrm i\sqrt3\, y\), represent \(V_i=(a+\mathrm i\sqrt3 b)/2\) with
\[
 (a,b)=(2,0),\ (-1,1),\ (-1,-1)
\]
in that order. Write
\[
 H_i=1-\tfrac12(ax+3by),\quad Z_i=\tfrac12(bx-ay),\quad
 h_i=H_i+\mathrm i\sqrt3 Z_i,\quad U_i=|h_i|^2=H_i^2+3Z_i^2.
\]
Multiplying the sine equation by \(|h_i|\,|h_j|\) and expanding \(\sin(\pi/3+\theta)\), we obtain the three necessary polynomial equations
\[
 \begin{split}
 M_i&=H_iH_j+3s_is_jZ_iZ_j+s_iZ_iH_j-s_jH_iZ_j,\\
 \kappa U_i^2U_j&=M_i^2\qquad (j=i-1).
 \end{split}
\]
Squaring may introduce spurious candidates; we prove that even this *relaxation* is empty.

There is a simple a priori box. Using \(|y_i|=1\) and \(\sum V_i=0\),
\[
 3R^2(1+|\xi|^2)=\sum_i|p-v_i|^2
   =\sum_i|y_{i+1}-y_i|^2=9-\Big|\sum_i y_i\Big|^2\le9.
\]
In particular \(|\xi|<1/2\) because \(\kappa>4/5\). The closed square \((x,y)\in[-1/2,1/2]^2\) only enlarges the search. The elementary bounds \(3.1415<\pi<3.1416\) and \(1.7320<\sqrt3<1.7321\) give \(805/1000<\kappa<807/1000\). The bound for \(\pi\), if desired, follows from the alternating arctangent series in \(\pi=16\arctan(1/5)-4\arctan(1/239)\) through the first omission smaller than \(10^{-6}\). The checker uses the *entire closed* interval for \(\kappa\).

## 3. Integer-only certificate and audit trail

See [check_equilateral_three_shields.py](check_equilateral_three_shields.py), fixed commit c1fdd1a90066fa5ff92ee43430335f497049c224, blob 0c0a75c789502110b8a12e691f1be9015cdb35ac. It is self-contained Python with no libraries except the standard-library product iterator; run it directly. Every quantity in the rejection loop is an integer endpoint. On a rectangular cell with integer coordinate numerator intervals and denominator \(N\), the computed interval variables are \(h=(2N)H,z=(2N)Z,u=(2N)^2U,m=(2N)^2M\). The necessary intersections are exactly between the outward interval enclosures
\[
 [805,807]u_i^2u_j,\qquad 1000(2N)^2 m_i^2.
\]
A cell is discarded only if the two closed enclosures are strictly disjoint for at least one row. Exact endpoint addition, four-product multiplication, interval squaring including zero at a sign change, and exact rescaling/subdivision cover all parent cells without gaps. A nonempty remaining cell at the cutoff raises an exception rather than counting as proved.

| signs \(s_0s_1s_2\) | cells tested | last common denominator |
|---|---:|---:|
| −−− | 1173 | 128 |
| −−+ | 1737 | 512 |
| −+− | 1553 | 512 |
| −++ | 797 | 128 |
| +−− | 1597 | 512 |
| +−+ | 705 | 128 |
| ++− | 665 | 128 |
| +++ | 309 | 128 |

All 8536 cells encountered in the eight complete subdivision runs were covered by these rejections or subdivided; no surviving cell. These are integer inequalities, not an approximation to the roots or an assumption about the measure of the solution set.

## 4. Strict perturbation and scope

If a closed geometric cover fails, there is an interior open ball in the missed region (and positive clearance after shrinking). In the other case the crossing test in §1 provides a small closed source ball strictly inside the triangle with two distinct, strictly target-interior images, each having all competing inverse preimages strictly outside the source. Shrink the ball once to make the two images disjoint. Such rank-two witnesses persist under small perturbations of the source/target convex shapes and isometries: one can shrink the ball and, after perturbation, take its images under the new motions rather than keeping the two original target centers fixed. There are no seams or claimed boundary-null facts about an unknown dissection here.

For a sequence of equal-area convex targets tending to the disk with *neither kind* of witness, each motion must cover a different source vertex (diameter eventually less than the vertex separation). Thus offsets stay bounded; any converging subsequence of poses inherits cover tightness and cannot have a strict two-to-one witness at its limit. This contradicts §§1–3. In particular the rank-two conclusion holds for all sufficiently large regular targets. The elementary two-dimensional computation above does **not** itself evaluate how close the convex targets must be. It does not show that a finite angular grid tests all finite-gon poses, or settle bounded side counts. No Lean implementation of this certificate is claimed.
