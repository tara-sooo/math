# D — Independent countermodel audit and geometric obstructions (2026-12-03 JST)

Base plan: [README at ce1a6553](https://github.com/tara-sooo/math/blob/ce1a6553c7e75635cebe9fc40a7b1fe8ba72c2f2/research/dudeney-reflections/README.md).
Scope: reflection-inclusive triangle-to-square, three pieces, normalized triangle side 2; square side a=3^(1/4), diameter D=sqrt(2)a. Results below are independent mathematical derivations from the plan's geometric definitions, not literature priority claims or kernel-checked Lean theorems. No external preprint lemma, solver, finite vertex bound, or orientation-preserving hypothesis is used. No actual common three-piece dissection is constructed.

## D1. Odd directional boundary measure: universal obstruction to relative linear maps

Theorem. Suppose T (equilateral triangle) and S (square) admit a common three-piece polygonal dissection. After applying the inverse of the first majority-sign piece isometry to the target, write the relative linear parts as I, R_theta, M_phi, where R_theta is rotation and M_phi is reflection in a line of direction phi. Translations are arbitrary (in particular a reversing affine isometry may be a glide). Then at least one of the following holds:

(i) R_theta has finite even order;
(ii) for some integer k, R_theta^k M_phi is reflection in a line parallel to a side of T.

Equivalently, if theta/(2 pi) is irrational or rational of odd denominator (in lowest terms, including zero), there must be a side direction psi of T and an integer k such that phi+k theta/2 = psi mod pi. The statement is necessary, not sufficient. In particular, in the translation-majority case R_theta=I, the reversing map's linear mirror line must be parallel to a triangle side. No restriction on its translation vector is needed.

Proof. For a regular closed finite union of triangles P, define a finite signed atomic measure on the unit circle

    nu(P) = sum over boundary segments E of |E| (delta_{n_E} - delta_{-n_E}),

where n_E is the outward unit normal at the relative interior of the segment. This is independent of subdivision. To see existence and additivity even for nonconvex pieces, take the finite line-segment arrangement of the input triangles, splitting at all intersections and endpoints (including collinear overlap endpoints). Off the vertices each elementary segment has a well-defined occupied/unoccupied open half-neighborhood on each side. If both sides are occupied it is not a boundary segment; if exactly one side is occupied it contributes with the indicated normal; if neither is occupied, regular closedness excludes a spurious isolated edge. For a partition with disjoint interiors and union P, at most one piece occupies either side. Two occupied sides of different pieces contribute opposite measures, which cancel; a single occupied side contributes once. Thus nu(P)=sum_i nu(P_i). This argument only uses regular closed polygonal sets and does not require connected boundary, edge-to-edge matching, generic position or an upper bound on the number of segments.

For any affine Euclidean isometry x -> Ox+t, nu(gP)=O_*nu(P). This is true for det O=-1 as well: use outward normals, not a clockwise tangent convention. Opposite edges of a square cancel, so nu(S)=0. Therefore, writing mu_i=nu(P_i),

    nu(T)=mu_1+mu_2+mu_3,
    0=mu_1+R_*mu_2+M_*mu_3.

Let G=<R,M> act on the circle. For any orbit O of G, even if infinite or dense, evaluation of a finite atomic measure on O means summing the finitely many atoms lying in O. This functional is G-invariant. Applying it to the two equalities gives nu(T)(O)=0. No integration over a closure of an orbit is involved. If n_0,n_1,n_2 are the outward unit normals of T, its measure is 2 sum_i (delta_{n_i}-delta_{-n_i}). The orbit of n_0 must contain at least one -n_j to balance its positive mass.

The linear relation M R M = R^{-1} puts every group element in the form R^k or R^k M, including degenerate R=I. If R^k n_0=-n_j, then k theta = pi+2 pi j/3 mod 2 pi, a rational multiple of 2 pi of even reduced denominator. This forces theta/(2 pi) rational with even reduced denominator (multiples of rational numbers with odd denominator still have odd denominator). Conversely finite even order contains -I and makes the orbit condition automatic. If R^k M n_0=-n_j, writing the normal directions as beta+2 pi i/3, we get

    2 phi + k theta - beta = beta + 2 pi j/3 + pi mod 2 pi,
    phi+k theta/2 = beta+pi/2+pi j/3 mod pi.

The three possibilities modulo pi are exactly the three side directions. This proves the theorem. Moreover such a reflection maps the whole normal triple onto its negative, so the orbit-balance condition for all orbits is equivalent to the stated dichotomy. This last equivalence concerns the orbit-balance condition only, not physical realizability or solvability by boundary measures of actual pieces.

Corollary: if the two majority-sign piece maps agree as affine isometries, a dissection is impossible even without D1. Each of the three pieces must contain exactly one triangle corner: no piece can contain two corners at distance 2 because its target lies in a square of diameter D<2; finite cover and pigeonhole give the assertion. Two pieces with identical maps would place their respective corners in S at distance 2. Thus R=I remains possible only with nonzero relative translation, and D1 restricts M to three linear axes.

Removed obligations: D1 holds for arbitrary bends, intersections, coincident labels, partial-edge overlaps, translations and glides. It bypasses the terminal-path enumeration and works equally on any square orientation. It eliminates all mixed-sign linear configurations outside the stated dichotomy, not all physical dissections. No affine group relation beyond the orthogonal linear relation is asserted. For irrational theta there are countably many permitted phi modulo pi for fixed theta; these may be dense, so no positive angular margin follows. The even-order case is not eliminated.

## D2. An explicit local cut graph with coincident marks, and an unbounded-bend family

Use T with vertices B=(0,0), C=(2,0), A=(1,sqrt(3)). Put h=sqrt(3)/2, P=(1/2,h), Q=(3/2,h), M=(1,h), Z=(1,0). Pieces are the closed polygons

    U=(A,P,Q),
    L=(B,Z,M,P),
    V=(Z,C,Q,M).

They cover T, have disjoint interiors, connected interiors and connected complements (each is a convex polygon), and are finite unions of closed triangles. U has a maximal straight side PQ of length 1 with both endpoints on external boundary roots and M strictly inside that side; M is a cut T-junction. Every piece has maximum edge length 1: the other sides of L,V have lengths 1, 1/2, sqrt(3)/2, 1. Their diameters are sqrt(7)/2 (maximum pairwise vertex distance); U has diameter 1. Both are < D since 7/4<2sqrt(3). Consequently neither the corner allocation nor the diameter bound nor a maximum-edge mark assumption forbids these coincidences. This refutes an isolated-mark requirement if asserted for all local cut graphs satisfying those hypotheses, not a theorem specifically about common dissections. D3 below actually excludes this example as a common dissection.

Unbounded variant: retain U and PQ. For each integer N>=2, replace ZM by the piecewise linear graph through

    z_j=(1+e_j, j h/N), 0<=j<=N,
    e_0=e_N=0; e_j=(-1)^j/8 for 0<j<N.

Each internal z_j is a genuine bend: its consecutive horizontal increments differ (including endpoints). At height y in [0,h], T has horizontal slice [y/sqrt(3), 2-y/sqrt(3)]; the graph lies strictly inside since x in [7/8,9/8] and the left endpoint is <=1/2, right endpoint >=3/2. Define L and V by the two closed parts of each slice separated by the graph. These are simple polygons: the monotone graph meets the remaining boundary only at its endpoints. They are regular closed finite unions of triangles (triangulate each horizontal strip into trapezoids/triangles), their interiors are path connected (continuous midpoint curve of the open slices), and their complements are connected (simple polygon exterior). Their union with U is exactly T and interiors are disjoint. Their bounding rectangles have width <=9/8 and height h, so diameters squared <=129/64<2sqrt(3)=D^2. Each has its own triangle corner. This is an exact family with arbitrarily many genuine material-angle vertices, while exceptional root/junction counts stay fixed. It does not refute a bound on a compressed core or a vertex bound proved specifically for actual common dissections.

## D3. Complete exclusion of a straight parallel-crosscut family (both signs)

Theorem. Cut T along a straight segment parallel to its base at height 0<h<sqrt(3), joining the two sloping sides. From a point M strictly inside that segment cut by a straight segment to a point Z strictly inside the base. The resulting upper equilateral triangle and two lower quadrilaterals cannot be reassembled into an equal-area square by arbitrary isometries, including reflections. No assumptions on equality of pieces or on location of M or Z beyond the stated strict incidences.

Proof. Write L0=2(1-h/sqrt(3)) for the upper equilateral triangle's side. Its three angles are 60 degrees. The lower quadrilaterals each have one original 60-degree corner and one 120-degree corner at a sloping-side cut endpoint. Their remaining four corners are formed by the straight arm and the two parallel lines. If the arm is oblique, these four angles consist of two copies of alpha and two copies of 180-alpha for some 0<alpha<90 degrees. The only available material angles <=90 are therefore five 60-degree angles and two alpha angles (count occurrences, including when alpha=60). At each square corner, the material sectors from pieces there must partition a 90-degree wedge; all have positive angle and none can be flat or obtuse. A sum made entirely of 60-degree angles cannot equal 90. Thus each of four square corners must consume at least one of the two alpha occurrences, impossible. This argument permits split square corners and arbitrary reflections.

If the arm is perpendicular to the base, the four remaining angles are exactly 90. With only 60 and 120 otherwise, each square corner requires one of those four right angles, and all four must be used, unsplit. The two right angles of each lower quadrilateral are endpoints of its arm edge, hence their distance is h. Their images must be distinct square corners. Thus h=a or h=D. Since h<sqrt(3)<D (3<2sqrt(3)), h=a. Each quadrilateral's arm maps onto one whole side of the square, and these two sides must be opposite, because the four square corners are all distinct. Each lower quadrilateral lies on the inward side of its arm.

Put Z=(x,0), M=(x,h), so h/sqrt(3)<x<2-h/sqrt(3). The two inward widths at the endpoints of the left arm are x and x-h/sqrt(3); for the right arm they are 2-x and 2-x-h/sqrt(3). After placing the arms on opposite square sides, their endpoints may be reversed independently. On the two remaining square sides, the lower quadrilaterals cover intervals starting from the opposite endpoints with precisely these lengths (isometries preserve their parallel and perpendicular sides).
- If the longer widths occur on the same remaining side, their sum is 2>a; their interiors overlap along a positive-length boundary interval and, by the polygon interiors lying inward, also in a neighborhood inside the square. Contradiction.
- If the longer widths occur on opposite remaining sides, the sum of widths on each is 2-h/sqrt(3)=2-a/sqrt(3), strictly less than a. Indeed a>13/10 since (13/10)^4<3, and sqrt(3)<7/4, so a(1+1/sqrt(3))>143/70>2. Both remaining square sides have a nonempty open uncovered interval. The upper equilateral triangle would have to meet both opposite sides of the square and would have diameter >=a. But its diameter L0=2-2a/sqrt(3)<a, since a>1 and sqrt(3)<2 imply a(1+2/sqrt(3))>2. Contradiction.

The argument covers both signs and the degenerate right-angle placement without relying on signed matching paths. It does not cover an arm with bends, a nonparallel crosscut, or incidences with original triangle vertices.

## D4. A general angle resource bound and the nonparallel straight T case

For simple polygon pieces let A90 count material corner occurrences with angle strictly between 0 and 90 degrees, and R90 count occurrences with angle exactly 90 degrees. Any square assembly requires

    A90 + 2 R90 >= 8.

Proof: each square corner consumes either one right angle, or at least two acute angles; a material corner occurrence can be used at most once. Assign weight 1 to acute and 2 to right; sum over four square corners. No premise that square corners are unsplit is needed. This bound is not sufficient; D3's sharper oblique argument uses the actual angle values.

For a general straight T-cut with crosscut joining two sides of T and one straight arm from an interior point of that cut to the third side (all roots strictly inside their sides), the three polygons have three original 60-degree angles, and four supplementary angle pairs at the two crosscut roots, arm root and T-junction. The unsplit straight edge on the other side of the T-junction is not a true corner. If none of these pairs is (90,90), each contributes exactly one acute and zero right angles; hence A90=7, R90=0, impossible. At least one of the four cut incidences must therefore be perpendicular. This covers nonparallel crosscuts as well, but does not exclude the perpendicular subcases. At a nonstraight bend new angle occurrences may appear, so the numerical bound on available angles is not a general bound.

## Status and remaining tasks

D1 is a universal necessary condition for all mixed-sign physical dissections under the geometric definitions; D3 rules out a particular continuous family, and D4 reduces the straight T family to perpendicular incidences. D2 witnesses failure of local generic-position and vertex-count inferences. The actual general mixed-sign impossibility, remaining straight nonparallel cases, bent cases, and even-order rotation case remain open. The orbit condition alone cannot distinguish linear configurations satisfying (i) or (ii); it is not a sufficiency statement about dissection. Next: use the exact signed normal-measure equation, not only its orbit quotient, together with the corner incidence and diameter constraints; separate the nonzero-translation majority case and the perpendicular nonparallel straight-T cases. Test further abstract relaxations with exact witnesses and do not extrapolate D2 to a common dissection.

Verification: symbolic paper derivations above, checked by direct inspection of angle lists, coordinate bounds and orbit relations. No Lean source or build, no imported upstream target or external source priority check. The plan's target equivalence/pinning, full four-piece witness, and final kernel proof are outside this round. No lease/submission, shared branch merge, root import or CI modification.
