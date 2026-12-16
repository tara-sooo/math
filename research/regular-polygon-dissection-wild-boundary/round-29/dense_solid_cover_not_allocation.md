# A full-plane-dense triangle–square solid cover fails actual area Hall

**Exact countermodel to cover sufficiency, not a dissection.** Put the equal-area hosts at the common center, with \(S\) the regular triangle of unit side and vertices \((-1/2,-\sqrt3/6),(1/2,-\sqrt3/6),(0,\sqrt3/3)\); let \(T\) be the axis-aligned square with half-side \(3^{1/4}/4\). Use three direct isometries \(f_i(p)=R_{\theta_i}p+t_i\) with
\[
 \tan(\theta_i/2)=(610,199,-1172)_i/10000,\quad
 t_i=(1602,1786),\ (-2087,-62),\ (986,-2582)\quad\hbox{in units }1/10000.
\]
These maps satisfy both complete inclusions \(S\subset\bigcup_i f_i^{-1}T\), \(T\subset\bigcup_i f_i S\). Nonetheless they admit no fractional allocation and no physical dissection.

## Exact certificates

The [BigInt outward checker](dense_solid_cover_certificate.js) triangulates each host and subdivides until a terminal triangle is positively contained in one eligible convex polygon. A vertex check suffices for its entire closed triangle. The forward check uses 21 visited nodes at maximum depth 4; reverse uses 62 at depth 6. The same [replay](dense_solid_cover_certificate.log) verifies the following exact, strictly margined Hall obstruction.

Let \(q=(1,-8)/100\), let \(Q\) be the square \(q+[-7/1000,7/1000]^2\), and put \(H=f_0^{-1}Q\cup f_1^{-1}Q\). These are two disjoint rational squares inside the source. Their nondesignated images lie strictly outside \(T\), and their designated images coincide exactly with \(Q\subset T\). The assertions are first verified for the larger radius-\(1/100\) disks with strict side slacks and center separation. The exact source deficit of the two rational squares is \(|H|-|Q|=49/250000>0\). All rotations and translations in \(f_i\) are rational matrices/vectors, despite the host scale and vertices.

The relative orthogonal rotation from \(f_0\) to \(f_1\) has rational cosine strictly between \(0.9966\) and 1, hence is of infinite order: for any finite-order rotation \(2\cos\theta\), if rational, is an integer. The checker verifies that the translation parts of the products of the two direct relative generators in opposite orders differ, making their commutator a nonzero translation. Its conjugates by the irrational rotation accumulate on a full circle of translation vectors; differences of this circle fill a disk and the closed translation subgroup is the whole plane. Thus this example is precisely in the full-plane-dense group setting, not a discrete or proper-nondiscrete control.

## Independent larger-area cut and a separate numerical near-fit

The [integer grid cut certificates](grid_hall_cuts.json) and [solver-free verifier](verify_grid_hall.py) give an independent larger source Hall deficit for the solid-cover control. They also reject a separate all-direct rational pose obtained by rounding the best of 24 local numerical trials that penalized solid coverage gaps and forced two-point collisions. That starting floating pose had nonnegative area loss about \(1.21\cdot10^{-6}\) in the stated objective; this was never a certification of exact cover or exact two-point feasibility.

For each exact pose test, a source grid square is included only when its whole closure is inside a rational inner triangle. A target grid square is eligible whenever the closed conservative axis-aligned bounding box of an allowed moved source cell can meet it in an outer rational square. Hence the possible true neighbors of the tested source union are contained in the enumerated grid union. The verifier uses only exact integers and fractions, not an optimization library. Control at grid 128 gives 989 source cells with at most 727 target neighbors, exact deficit \(131/8192\). The near-fit pose at grid 256 gives 3,608 source cells with at most 3,354 target neighbors, exact deficit \(127/32768\). Its coarser grid 128 had no discovered deficit; coarse acceptance is not evidence of an allocation. The numerical search served only to identify a difficult-looking candidate, and both displayed deficits are theoretical obstructions for the concrete exact poses.
