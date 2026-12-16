# An exact three-to-two Hall window at a nonhorizontal hexagon–square placement

**Executed regular-geometry test.** A small-period nonhorizontal regular hexagon and square with explicit actual motions passes every singleton neighbor check on a radius-two actual word window in both placements, yet fails a three-source Hall inequality. All membership, lattice and robustness claims below were checked with exact algebraic arithmetic. This excludes one placement and an explicit open neighborhood of motions/centers, not the remaining parameter family. In particular passing the arithmetic tests listed below is not an assertion that the datum survived all earlier filters.

## 1. Exact geometry and actual moves

Use units of the transverse period, so the vertical step is one. For \(J=72,Y=16,D=J^2+3Y^2=5952\), the source hexagon is centered at \((0,-29/4)\) with centered vertices obtained by successive rotations by \(\pi/3\) of
\[
                    v_0=(\sqrt3 Y/3,\ J/3).
\]
The side length in these coordinates is \(\sqrt D/3\), so in unit-hexagon-side coordinates the actual period is \(d=3/\sqrt D\). No source side is horizontal. Its area in the normalized coordinates is \(A'=\sqrt3 D/6\). Let the square, centered at \((5,-11)\), have side vectors \( (U,33),(-33,U)\) where \(U=\sqrt{A'-33^2}>0\). The actual normalized moves are
\[
  \mathrm{id},\qquad g(x,y)=(x+a,y+1),\qquad
  h(x,y)=(x+b,-y),\qquad
  a=2\sqrt3,\quad b=\frac{U+35a}{66}.
\]
The ratio \(a/b\) is irrational because \(U^2\) has a negative conjugate under \(\sqrt3\mapsto-\sqrt3\), so \(U\notin\mathbb Q(\sqrt3)\). The translation closure is proper nondiscrete. Indeed the vertical translations remain integral and the horizontal translations \(2a,2b\) generate a dense subgroup of their horizontal line. These are distinct actual moves.

The actual translation group contains \((m a+2r b,n)\) when \(m,r,n\) are integers and \(m\equiv n\bmod2\). This follows from \(g,hgh^{-1}\), and \(h^2\). For all three hexagon apothem-diameter vectors \(v_j+v_{j+1}\), their horizontal coordinates are integer multiples \(m a\) with \(r=0\), and their vertical coordinates are corresponding integers \(n\) of the right parity. The selected square side \((U,33)\) uses \(m=-35,r=33,n=33\). Moreover the **actual** shear \(\lambda=(-32a+32b,16)\) has
\[
             \det((U,33),\lambda)=496a=A' .
\]
Thus the datum obeys these lattice/side/shear tests; the Hall failure is at the level of the original three individual labels, not of abstract orbit lengths.

## 2. The open finite witness

Use the orbit base point \(p=(-107/8,-83/8)\). An actual frame \((m,r,n)\) takes it to
\[
                  (p_x+m a+r b,\ (-1)^r p_y+n).
\]
The radius-two word ball is generated using \(g^{\pm1},h^{\pm1}\); it has 17 actual frames. At these frames the source has 15 required points and the target has seven. Each required point has at least one eligible mate under the three permitted label moves; these mate checks allow actual neighbors **outside** the radius-two ball. But in the source the following three points and the indicated full target neighborhoods give a Hall deficit:
\[
\begin{array}{c|l}
  \text{source frame} & \text{eligible target frames}\\ \hline
  (0,-1,0) & (0,0,0)\\
  (0,0,0) & (0,0,0),\ (1,0,1)\\
  (1,-1,-1) & (1,0,1)
\end{array}
\]
The source frames are \(h^{-1}p,p,h^{-1}gp\), respectively. The target frames are \(p,gp\). Thus the center point \(p\) has two options, but each option is already demanded by one of its two neighbors, with no alternative move for those neighbors. This subset is inclusion-minimal. It is a strict example against singleton coverage **on that finite radius-two window**, not against all unit-forcing procedures: unit forcing already detects this particular three-point deficit, and no claim is made about singleton coverage on the entire orbit.

All absolute signed host half-plane slacks at the 47 radius-three frames are strictly greater than one (using the source edge determinants and the target side-vector dot products as in the exact code). This verifies that all required membership decisions are strict, including the outside-ball mates of every radius-two point. The same Hall deficit therefore refutes an exact dissection: perturb the base point within a sufficiently small open neighborhood to a generic point for any hypothetical parts. All finitely many geometric eligibility statements persist, and its three actual source interiors would have to map injectively to just two actual target interior points.

There is also an explicit robust motion/center box in these scaled coordinates. Perturb \(a,b\) and each of the four center coordinates independently by less than \(1/1000\), leaving the orientations, transverse step and reflecting line fixed. At any of these radius-three frames the relative displacement is at most \(4/1000\) horizontally and \(1/1000\) vertically. The source side length is less than 26 and both square dot-product coefficients are at most 33, so the absolute perturbation of each checked unnormalized inequality is strictly less than one. All strict decisions persist. The three demanded source points have distinct vertical coordinates, as do the two possible target points; small perturbation does not turn this into a coincidence-based spurious deficit. This box is not a claim that its other parameters still obey all lattice arithmetic.

## 3. Two full lift layers and exact reproduction

For a full two-layer window in the actual orbit, start at \(h^{-1}p\). Subtract ten copies of \((a,1)\), then reduce horizontal coordinate modulo \(2a\). Its transverse phase is \(3/8\). The two required source counts are \(248,248\) and the two target counts are \(250,247\). Allow the true neighboring glide lifts at the two open ends of the finite window as optional. Direct and glide matches are a finite bipartite flow with unit capacities. To require an interior source vertex, place lower bound one on its supply edge; to require an interior target vertex, place lower bound one on its demand edge. Boundary glide mates have lower bound zero. Add an arc from demand sink to supply source and use the standard reduction of lower-bound feasibility to saturating the positive balance demands at a supersource. This is equivalent to a matching covering all required finite-window vertices by integrality. The transformed required flow is \(993\); the computed reachable cut has exact capacity \(925\), deficit \(68\). This full window also contains isolated mandatory vertices, so the smaller word-ball witness is the separate singleton-strict example.

Run [nonhorizontal Hall code](nonhorizontal_regular_hall.py) with Python 3. It uses rational arithmetic in \(\mathbb Q(\sqrt3,U)\), with certified signs by comparing squares in the quadratic subfield and no floating-point boundary decisions. It replays the small witness, its margin test, and the two-layer integral max-flow/cut test; it asserts the cut equals the reported maximum flow. Several other exact finite windows on the same regular shape data with a different choice of horizontal parameters serve as additional code checks only. [The archived horizontal datum regression](horizontal_torus_regression.py) independently runs the fixed-phase automaton on already-excluded Round 04/05 hexagon motions, not on the remaining nonhorizontal family.

The candidates here are actual regular host geometry and true generators, but these finite witnesses exclude only the stated sampled motions/centers and the certified small box. No claim is made that any open residual family or all small pitches have been excluded.
