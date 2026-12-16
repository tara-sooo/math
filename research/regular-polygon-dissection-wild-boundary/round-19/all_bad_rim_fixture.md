# An entirely bad true rim with only four full triple points

**Exact same-host fixture, not a distinct-host counterexample.** The condition that the full triple set is finite does not ensure an exclusive good interval anywhere on the true rim. There is a three-wild-core exact decomposition of one square with every true rim point covered by at least two closed bad labels and with just four full triple points. This is independent of the motion or arithmetic obstructions in Round 19.

This is the angular fan of the [Round 14 contact-ledger sharpness example](../round-14/finite_contact_ledger.md), in a symmetric phase parametrization. Here we spell out the closed bad rim and add the distinct-motion hexagon version.

In the open unit disk divide into three open radial sectors with angular intervals
\[
                    \bigl(j\omega,(j+1)\omega\bigr),
                    \qquad j=0,1,2,\quad \omega=2\pi/3,
\]
and use the homeomorphism of the open disk given in polar coordinates by
\[
 H(r,\theta)=\left(r,\theta+\frac{\omega}{2}\sin\frac{1}{1-r}\right),
 \quad 0<r<1,\qquad H(0)=0 .
\]
Continuity at the origin follows from preservation of the radius; the inverse subtracts the same radius-dependent angle. Let \(U_j\) be the image of the open sector and \(A_j=\overline{U_j}\) in the plane. In the open disk the homeomorphism gives connected interiors, disjoint opens with dense union, and a single full triple point at the origin. Taking closures covers the closed disk and does not add extra interior, including on the true rim, where every neighborhood meets the outside of the disk.

The true rim trace of \(A_j\) is exactly the closed angular interval
\[
           [\,j\omega-\omega/2,\ (j+1)\omega+\omega/2\,]\pmod {2\pi}.
\]
The cluster values of the twist are exactly \([-\omega/2,\omega/2]\), and sector endpoints are allowed in forming the closure. Each trace is an arc of length \(2\omega\). Exactly two of these closed traces cover each point except the three mid-angle cut points \(\omega/2,3\omega/2,5\omega/2\), where all three meet. Each \(A_j\) has connected complement: inside the open disk its complement is the homeomorphic image of a connected open angular complement of the corresponding closed sector (with the center removed); outside the disk is connected; and each missing true rim point has a ball avoiding \(A_j\), joining those two opens. This proves the two-domain property.

Identify the closed disk with a square by the usual radial embedding preserving the cyclic rim order, extended to a homeomorphism of the ambient plane by multiplying each radial distance by the positive continuous distance from the square's center to its rim in that angle. This preserves the interiors, exteriors, frontiers and local connectedness conditions. In the square the relatively open two-owner boundary arcs are all bad for their incident labels: a good local Jordan collar of either would agree locally with the shared true rim arc, fill the inward side, and exclude the neighboring core's interior approaching the same point. Equivalently apply the known R15 shared rim signature. The endpoints and vertices are included by closedness of the bad tags. Each label has a nondegenerate such arc, so its core is non-Jordan. Use the same partition and the identity placement maps in both copies of this square.

A regular hexagon version even has three different actual direct moves. Use the radial identification with the regular hexagon, which commutes with the rotation through \(\omega\), as does the twist. Take the motions on \(A_0,A_1,A_2\) to be the identity and rotations by \(+\omega,-\omega\), respectively. They fix \(A_0\) and interchange \(A_1,A_2\), giving the same host while retaining all four full triple points. These three motions have a common center, so this strengthens the static obstruction only, not a distinct-host lane.

In this fixture bad rim coverage is not caused by a large full triple set or a disconnected interior. It does **not** have distinct hosts or a nonzero D3 line charge; it only rules out a purely static inference from finite triple contact to good rim dominance.
