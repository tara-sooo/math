# A narrow same-host collinear exchange cannot have positive-area infinite bad orbits

**Classical, exact same-host obstruction.** Let both hosts be the same rectangle \([0,W]\times[0,H]\), with an exact cover in each placement by three regular closed cores with disjoint connected nonempty interiors. Label 1 is fixed; labels 2 and 3 move by \((a,0)\) and \((-b,0)\), where \(a,b>0\) and \(a/b\) is irrational. Put \(L=a+b\). If
\[
                              W<L+\max(a,b),
\]
then every infinite physical closed-owner orbit lies at a vertical height in a set of at most four points. In particular the infinite-bad-orbit locus is plane null. No boundary-area, finite row interval, no-good-leakage or local connectedness hypothesis is imposed. The same rectangle and collinear motions are substantive; this is not a distinct-regular-host exclusion.

## 1. Compulsory unique-lift corridor

Let \(C=A_2\cup A_3\) in the source. This is \(\overline{P\setminus A_1}\): the complement of \(A_1\) in the host is covered by \(C\), and every \(U_i\) for \(i=2,3\) is disjoint from \(A_1\) by regular closure and disjoint interiors, so its closure lies in the stated closure. Thus the moved union in the target is precisely the same \(C\).

At any active height \(y\), meaning \(C_y\ne\varnothing\), project \(C_y\) onto the circle of circumference \(L\). Both nonidentity shifts induce the same rotation \(R:r\mapsto r+a\pmod L\). Exact equality of the moved unions implies that this compact projected set is invariant under \(R\). Irrationality makes it the whole circle. If \(W<L\) this is impossible at any active height, so in an actual cover \(W\ge L\).

Write \(Y\) for the projection of \(C\) to the vertical axis. Each closed core is connected, so \(Y\) is the union of at most two compact intervals. Its boundary has at most four points. For
\[
                         J=(W-L,L)
\]
viewed as an open arc of the circle modulo \(L\), each residue has exactly one physical lift in \([0,W]\). Full circle coverage therefore implies \(J\times Y\subset C\) in these physical representatives. In particular \(J\times\operatorname{int}Y\) is an open corridor in \(C\) disjoint from \(A_1\): any point of \(A_1\) in the open corridor would be approached by \(U_1\), which is disjoint from \(C\).

If \(r\in J\cap R^{-1}J\), there is also exactly one target lift for the common moved residue. The two shifted outputs of the unique source lift \(r\) differ by \(L\), so precisely one is in the host. At that source position and any height in \(\operatorname{int}Y\), only its one geometrically possible moved label can occur. The exact closed cover then puts the point in the **open** interior of that label (both other closed cores are absent). Its mate is also an open interior point. Hence its entire physical owner orbit is a single edge.

The intersection \(J\cap R^{-1}J\) contains a nondegenerate open arc when \(|J|>\min(a,b)\): rotate by the smaller unsigned displacement and overlap the two equal arcs. Here \(|J|=2L-W\), so the strict width premise gives the desired open arc. If \(W=L\), the same statement follows by omitting the single double-lift residue. Use a smaller arc \(I\) in the intersection.

## 2. A horizontal infinite orbit cannot avoid the corridor

Every physical owner orbit stays at one height. At a height outside \(Y\), the only owner is the fixed label, so its orbit is finite. At a height in \(\operatorname{int}Y\), suppose a physical owner component were infinite and take a simple infinite path (the graph is locally finite). Follow its successive source vertices, omitting a possible initial target vertex. Their residues change in each two-step move by \(0,+a\), or \(-a\) modulo \(L\): a moved forward edge shifts by \(+a\) modulo \(L\), a moved reverse edge by \(-a\), and the fixed edge by zero. Thus one integer index has successive increments in \(\{-1,0,1\}\).

If that index were bounded, only finitely many residues and boundedly many physical lifts would occur at source vertices, contrary to simplicity. It is unbounded in at least one direction, so its attained indices contain an integer half-line, and the corresponding irrational residues are dense. Some source vertex therefore has residue in \(I\). There is only one source lift there, and §1 gives its physical orbit as a single edge, impossible. The only heights left are the finite set \(\partial Y\).

This applies to arbitrary wild attempts to thicken a single-row exchange inside a narrow same host. It does not rule out one exceptional infinite bad row, as in the [sliding exchange fixture](../round-17/sliding_exchange_bad_orbits.md), or positive-area infinite rows in a sufficiently wide host.
