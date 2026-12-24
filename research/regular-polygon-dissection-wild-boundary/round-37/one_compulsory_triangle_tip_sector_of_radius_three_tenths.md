# A compulsory triangle-tip sector of radius \(3/10\) in every fractional triangle-to-square pose

Normalize the square to circumradius 1. Suppose the three rigid movers, each of arbitrary determinant, admit a fractional allocation of the two uniform area marginals on the true closed equal-area regular triangle and square. Then there exists a source tip \(V_t\) such that
\[
 \min_{j\ne t}\operatorname{dist}(f_j V_t,Q)>3/10 .
\]
In particular the source's radius-\(3/10\) sector at this tip can be transported only by its own mover; the sector's open interior is physically exclusive in any genuine three-core dissection (closed rays are assertions of membership). In unit-side square normalization the radius is \(3/(10\sqrt2)>0.2121\). It is a bound for *one* tip, not the minimum of the six ordered tip distances. No dissection boundary regularity is assumed. One protected \(60^\circ\) sector has forced area \(3\pi/200\) in circumradius-one units, or \(3\pi/400\) in unit-side units.

## Closed chart reduction

Keep the [all-tip proof and quarter-radius reduction](large_geometrically_protected_source_tip_in_every_triangle_square_pose.md), not an upper bound deduced from sampled poses. If all three tips had some foreign inverse square within \(\rho=.30\), form arrows \(i\to j\) for all such distances. For each arrow its wing lies within \(8^\circ\) of a radial square axis: the support distance bound
\[
 (L/\sqrt2)(\cos\delta+\sin\delta)-\sqrt2
\]
already exceeds .30 at \(\delta=8^\circ\) (using, for example, \(\cos x\ge1-x^2/2,\sin x\ge x-x^3/6\), \(3.14159<\pi<3.14160\) and \(L/\sqrt2>1.5196\)). The \(60^\circ\) pair of source wings cannot both lie within \(8^\circ\) of multiples of \(90^\circ\). Thus the arrows form the same three-cycle, the first radial axis can be fixed, and \(4\cdot4\cdot8\) closed roots retain every orientation and reflection.

Each bisector makes an angle strictly greater than \(22^\circ\) from **every** radial square axis. Hence the width of the closed square along it is at most \(2\cos22^\circ<h=\sqrt{2\sqrt3}\): no inverse mask intersects the corresponding opposite true infinite line. In this particular contradiction regime, therefore, the exclusive source prefixes and their one-sided areas are purely geometric. Using a fractional hypothesis here does not rely on any theorem about proper crossings of irregular actual compact pieces. An exact \(60^\circ\) cap at a source vertex is always positive-area compulsory at a common radius (the diameter difference suffices).

At a prospective arrow write \(z\) for its radial axis and as in the quarter-radius proof set \(Y=z(-1+p+iq)\), \(d=z(c+is)\), \(c+is=(1+it)^2/(1+t^2)\). The near condition is \(\operatorname{dist}(Y+Ld,Q)\le \rho\). We have
\[
 |t|\le.075,\quad 0\le p\le .18,\quad |q|\le p.
\]
Indeed \(p\le2+\rho-L\cos8^\circ<.18\). Necessary linear side-support tests improve individual box bounds by
\[
    p\le 2+\rho-Lc,\qquad p\pm q\le2+\sqrt2\rho-L(c\pm s).
\]
The first is a support in axial direction; the latter are the two adjacent facial supports in this radial chart. Within the stated small interval \(c+s\) increases and \(c-s\) decreases; \(c\) is minimized at the endpoint of largest absolute value. The fixed implementation rounds the resulting scalar bounds outward (45 or 50 scale units); the stored \(\sqrt2\) is rounded upward for the right side.

## Two compact convex compulsory witnesses in each chart

For each source tip \(V_i\) lower-bound its compulsory radius by the minimum of its distances from the two foreign closed inverse squares, capped just below \(h\). In the implementation a safe lower estimate for each foreign distance is the maximum of \(1/7\) rounded *down*, the negative minimum square-side slack and the largest absolute Cartesian coordinate minus 1, all in circumradius-one units. Subtract the box's map error plus two position pads from the computed support excesses before taking their maximum with \(1/7\); the latter is separately below the unconditional diameter difference \(L-2\). Thus, with \(r_i\) the chosen minimum bound, the closed radius-\(r_i\) tip sector has no other candidate in its interior. Its axial point as well as its two wing endpoints and vertex must map into \(Q\). Its **open inscribed equilateral triangle**, with those two wing endpoints and the tip as vertices, is completely forced in the target. Two such open triangles cannot overlap: each is the compulsory image, at unit density, of a disjoint source tip region. The source interiors are in fact disjoint since each has only its own candidate there and the forward solid cover holds. Boundary equality is never used as a strict overlap.

For completeness the two-triangle overlap rejection uses only six normal directions. Pull the three opponent vertices back to the source chart of one inscribed triangle; for each of its three facets require *at least one* of those vertices to be strictly in its interior half-plane by more than the box errors and four pads. Repeat with labels interchanged. If all six require positive slack, the interiors overlap. For disjoint interiors the separating-axis theorem for two convex polygons gives one of these six facets with the entire opponent on its exterior weak side: equivalently use a facet of their Minkowski difference separating zero. In a chart of radius \(r_i\) the two wing half-planes are the corresponding true triangle half-planes; the small base's signed slack is \((\sqrt3/2)r_i+E_i\cdot x-R\). No vertex outside a sector's closed host or lying on a common edge alone causes this rejection.

The [exact fixed verifier](check_large_tip_sector_three_tenths.cpp) at c3d631bc633286587e016dd8df922f04581b4c90 uses integer midpoint rotations, outward boxes and the same \(D=10^7\), per-mover norm error \(\max(dp,dq)+.42\min(dp,dq)+4.31\,dt+640/D\), and 8,500-unit composition/sign pad as the preceding quarter-radius checker. Its header inherited from that checker is not an input restriction: the tested parameter is \(\texttt{lowrad=3000000}\); the three-cycle argument above is what makes the area-only claim valid. For all remaining square/triangle side and local area tests see that proof. One-sided source true-arm collisions are checked only in the no-geometric-hit contradiction regime established above.

Compile with standard C++17 and run each \(\texttt{./check axis1 axis2 sign}\), \(0\le\) axes \(\le3,\ 0\le\) sign \(\le7\). The [128 fixed full rows](three_cycle_large_tip_three_tenths_128_runs.txt), commit a9e4aa5025f577eaa246981741a4635dca24b74b, record **32,138,364** node visits, **2,655,484** geometry and **13,413,762** other contradiction leaves, depth at most **34**, all **128/128** with zero unresolved. For each root \(1+\#\text{nodes}=2\#\text{leaves}\). There are no probabilistic assumptions or rank-cutoff extrapolations. The source, table and text were separately read back from their immutable SHAs and the dedicated remote branch. No claim of full impossibility or Lean verification is made.