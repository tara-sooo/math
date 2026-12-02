# B — independent finite-graph reduction, round 1 (2026-12-03 JST)

Status: independently derived mathematical lemmas (paper proofs, not Lean checked). No claim of literature novelty or resolution of three-piece impossibility. Base plan: ce1a6553c7e75635cebe9fc40a7b1fe8ba72c2f2, research/dudeney-reflections/README.md. Definitions used are those described in the plan; direct upstream source fetch in this round returned HTTP 429, so exact source pin/license/Lean equivalence remain pending. No external literature claim imported. Both orientations, arbitrary finite bends, coincident marks, repeated incidences allowed.

## 1. Physical graph without a local Jordan-boundary assumption

Let X be a convex polygon (triangle or square); three regular closed pieces P_i, each finite union of closed nondegenerate triangles, with nonempty connected interior, cover X and have disjoint interiors. The reasoning also works if a finite union includes degenerate triangles, because regular closedness discards unsupported isolated lower-dimensional features. A closed piece with nonempty interior is implicit in the three-piece case: all three triangle corners require distinct pieces by diameter, and a finite union of triangles with empty interior that is regular closed is empty; hence none can be empty.

Take G = union of piece boundaries and exterior polygon boundary. It is a finite straight-line embedded graph after splitting at all endpoints, intersections, overlap endpoints and target corners, and removing duplicate coincident segments. To see finiteness and that no isolated points remain: overlay the finitely many triangle edges; locally on each open 2-cell the piece membership is constant. Regular closedness says the piece is the closure of its occupied open cells. Its boundary is precisely the interfaces of occupied/unoccupied cells, including their endpoints. An isolated boundary point would have a punctured disk of uniform membership and regular closedness rules it out. The same argument gives no interior degree-one vertex: the punctured disk minus one radial slit has a single sector, so it cannot have two different occupancy labels on opposite sides of that slit. Every edge inside X separates two distinct piece interiors; a boundary of any other piece cannot lie in int(P_i), because regular closedness gives arbitrarily nearby interior points of that other piece. The components of R² minus G are exactly the three int(P_i) and the connected exterior of X. Thus F=4, without assuming G connected, that individual boundaries are Jordan curves, or that all junctions are triple.

Define c=# components of G, J=interior vertices of degree at least 3, R=boundary vertices incident to at least one internal edge, r_v=# internal rays at v∈R. Other vertices have degree two, including original polygon corners without cuts. Euler V−E+4=1+c and degree sum yield

    H := sum_{v in J}(deg(v)-2) + sum_{v in R} r_v = 6−2c ≤ 4.

Thus |J|+|R|≤4 in either configuration. Across both, at most 3+4+8=15 exceptional physical points (counting coincident target corner/root only once). This proves the required bound without connectedness or upper-degree assumptions. Higher degree consumes extra budget rather than invalidating the model.

### Triangle strengthening: cut-only forest

Normalize triangle side 2, square side a=3^(1/4), diagonal sqrt(2)a<2. Equal area follows from area additivity (polygon boundaries null) and isometry. Each triangle corner belongs to exactly one piece: diameter precludes a piece containing two, and coverage uses all three pieces. Closedness of the other two implies a small relative neighborhood of each corner belongs entirely to its owner; no interior cut ray reaches a triangle corner.

Let C be the graph of internal cut edges including their boundary endpoints; omit outer edges. Any cycle in C contains a simple polygonal Jordan cycle. No triangle corner can be on or inside it: corners are extreme points of the triangle and no cut edge contains one. Its bounded interior is contained in the triangle (convexity), contains a point off G, hence a piece-interior point. A connected open piece interior containing that point must also contain interior points arbitrarily near its triangle corner, outside the cycle. Such a path would meet G, impossible. So C is a forest. It is nonempty and every component has a boundary leaf (indeed at least two leaves). Consequently G is connected on the triangle side. If q=#components of C, the forest degree identity gives

    H = 2|R|−2q = 4,
    |R| = q+2 ≥ 3,
    sum_{J}(deg−2) ≤ 1.

The only possibilities for the cut forest (suppress internal degree-two bends) are: q=1, |R|=3, either a trivalent interior vertex and three valence-one boundary roots, or no interior junction and one valence-two boundary root; q=2, |R|=4, no junction and four valence-one roots. The latter follows from H=4, the former from R-valence sum >=3. No orientation, genericity, bound on bends, or piece simple-boundary hypothesis. This argument eliminates all triangle interior cycles and all multiple interior junctions directly. In the square, if R=∅, the nonempty internal graph gives c≥2 and H≤2; otherwise sum_J(deg−2)≤3. Thus |J_T|≤1, |J_S|≤3 and total |J|≤4. No proof of square cut-graph connectedness is needed.

## 2. Angle model: exact finite integer reduction of the angle-only relaxation

Use local material sectors: at a physical vertex of G, each open angular sector belongs to its adjacent piece (outside sector omitted), adjacent sectors with the same piece would not be separated by a genuine cut edge. A piece may occur more than once at a point; each sector occurrence is counted separately. Isometry matches sector occurrences in its two configurations, even when other pieces introduce extra subdivision points. Ignore flat sectors (angle π); include all other sectors α in units π/6, 0<α<12. Matching by isometry preserves α, including reflection. At a degree-two interior bend there are exactly two nonflat sectors, sum 12. At degree-two straight interior points there are no nonflat sectors. At every other physical point form a VD vertex if there are nonflat sectors; exceptional points all have at least one. Matching sectors creates one edge per occurrence, bipartite T/S. Parallel edges retained. Set s_v=+1 on T, −1 on S. d_v = # nonflat sectors, ω_v = sum of their angles. Define

    w_v = s_v(6d_v−ω_v),
    f(v,e) = s_v(6−α_e).

Then f(v,e)=-f(u,e), |f|<6, and sum_e f(v,e)=w_v. Dropping flat sectors changes neither 6d−ω nor the equation. Including them temporarily shows w explicitly:
- triangle corners (no cuts): +4;
- square corners with r internal rays: −(3+6r);
- other boundary roots: s_v·6r;
- interior junctions of degree k: s_v·6(k−2);
- ordinary bends: 0.

All weights are integers, including arbitrary irrational material angles. In either configuration total magnitude = 12+6H, so VD balance also forces H_T=H_S and c_T=c_S. Since triangle G connected by section 1, square G is connected as well. This proves connectedness for any common dissection, not for an arbitrary square partition. Every component has total weight zero. Modulo 6, 4t−3s≡0 where t,s count triangle and square target corners (count physical corner once regardless of multiplicity). Hence all 3 triangle corners lie in the same VD component and each component contains an even number of square corners. If that component has s square corners, its junction/root excess on S minus T equals 2−s/2.

Compress each maximal path through ordinary zero-weight degree-two vertices, retaining endpoints, multiplicity, loops, and the parity of the original path. Orient each compressed edge arbitrarily; the signed through-flow is constant along the path. A component containing only ordinary bends is a cycle and contributes no condition to this angle-only test. Conversely any through-flow in (−6,6) lifts to edge angles in (0,12) along its path using the actual bipartite signs, so this compression is exact for the linear angle relaxation (not for actual planar geometry, cyclic boundary words, piece length or endpoint incidence). A self-loop contributes opposite incidences at its single vertex and must retain both incidences. Path parity and piece labels should be retained as metadata for future geometry.

Bound compressed edge count: exceptional half-edge count in a configuration with n target corners is at most
    n + sum_R r + |R minus target corners| + sum_J deg
    = n + H + |R minus target corners| + 2|J|.
Since H≤4 and |R|+|J|≤4, this is ≤n+12. Across both ≤31, and each compressed edge consumes two half-edges, so m≤15. Sharpen with |J_T|≤1, |J_S|≤3: ≤n+8+|J|, total ≤27, m≤13. In the common-dissection case H=4 on each; further bounds may be possible. No bound on ordinary cycles or original bends required.

### Theorem: all strict angle inequalities can be replaced by bounded integers

For an arbitrary finite core multigraph with integer w, the following are equivalent:
(A) real antisymmetric edge flows |f|<6 and vertex divergences w;
(B) for every U subset of vertices, W(U)=0 if δ(U)=∅, otherwise |W(U)|≤6|δ(U)|−1;
(C) if m≥1, integer antisymmetric g with |g|≤6m−1 and divergence m w.

Here δ counts crossing edges with multiplicity; loops never cross. For m=0 use w=0. A→B follows by cancellation and integrality. For B→C, use capacity C0=6m−1 in each direction of every nonloop edge, add a source with capacity m w_v to each positive vertex and a sink arc of capacity −m w_v from each negative vertex. Sum w=0 by B for the full set. A cut with vertex subset U on source side has capacity at least total source supply iff m W(U)≤C0 |δ(U)|. This holds: for nonempty δ of size k≤m, m W(U)≤6mk−m≤6mk−k. Empty δ follows by zero balance. Integral max-flow/min-cut yields integer arc flows saturating all supply/demand, and their directed differences give g (each in [−C0,C0]); assign loops zero. C→A divide by m. Thus no irrational angle arithmetic and no real solver needed to decide the entire strict linear flow system. With m≤13, |g|≤77. Finite cut enumeration (≤2^15 vertex subsets before component factoring) or integer maxflow is exact. Cut criterion suffices only for this explicitly defined relaxation; further geometry can still exclude its solutions.

## 3. Exact angle-only survivor (even per-piece angle multisets)

This is NOT a common dissection. It consists of two actual, independent convex polygon partitions, matching all per-piece angle multisets. It proves that even exact angle-only feasibility with local geometry and piece labels cannot refute all abstract instances.

Triangle side 2: connect centroid to all 3 side midpoints. Each quadrilateral around a triangle corner has angles (2,3,4,3) in units π/6. Angles follow from the 60° triangle corner, perpendicular bisectors, and 120° centroid sectors.

Square use normalized side 1 for coordinates, then scale by a (does not affect angles). Cut along y=1/4+x/√3 from x=0 to x=1. It stays inside the square since 1/4+1/√3<1. From x=1/2 on this line cut vertically upward to y=1. Three pieces: bottom quadrilateral, upper left quadrilateral, upper right quadrilateral. At long-cut left and right endpoints, bottom angles respectively 4 and 2; upper angles 2 and 4. At the interior T-junction upper-left sector is 4, upper-right 2, bottom flat 6 (ignored). Top root splits into 3 and 3. Bottom piece has two target square corners 3,3; upper pieces each one target corner 3 and one top root angle 3. Each of all three quadrilaterals therefore has angle multiset {2,3,3,4}. Assign any bijection of triangle pieces to square pieces, match equal angles in each (two choices for 3). This constructs an exact VD and actual local angles satisfying all above flow/cut constraints, including per-piece turn sums. Cyclic angle order of bottom square piece has adjacent 3s, unlike triangle piece, so the two are not congruent even ignoring side lengths. This explicitly identifies the missing invariant: angle order/side incidence or lengths. Do not interpret a survivor as an actual counterexample to a(3)=4.

## 4. Separate length graph: finite bound even with partial matching

This uses material side occurrences, not the 52 key models or a claim about the literature's ED definition. On each piece boundary, follow a straight side through any point where that local piece sector is flat; stop at true corners. Local sectors suffice even if a piece visits a point multiple times. Each occurrence has a positive length and is mapped bijectively by the piece isometry into the second configuration. A straight side on the convex outer polygon stays wholly on one outer side: a supporting line of the convex polygon cannot continue into its interior. No flat material sector at a genuine boundary root or original target corner (there the occupied sectors have total ≤π and are split if there is a cut). At an interior degree≥3 junction at most one sector is flat, as total 2π with other positive sectors. Let F_X be number of these flat sectors, F=F_T+F_S. Then F≤|J_T|+|J_S|≤4. Ordinary straight degree-two subdivisions can be removed.

Construct multigraph L with one vertex for each intrinsic material side occurrence (identify its T and S copies). In each configuration, an internal elementary cut interval gives an edge joining the two intrinsic side vertices that share that interval. Boundary side occurrence gives an edge to a new terminal vertex, marked by the target polygon side on which it lies. Every edge has a positive interval length; color it T or S. Split an internal side whenever the other side changes at a genuine junction; bends terminate sides. Each side is partitioned into these intervals. At a material-side vertex the sum of T edge lengths equals the sum of S lengths (both equal its intrinsic side length). There is at least one incidence of each color, so degree≥2. Every additional incidence beyond one per color is exactly one interior flat sector on that side in that configuration. Therefore
    sum over material vertices (deg−2) = F.
This holds for partial overlaps, collinear junctions, higher valence, and coincident endpoints, because the graph uses actual positive intervals and side occurrences, not equalities between mismatched maximal sides.

Boundary terminal count B = 7 + |R_T minus target corners| + |R_S minus target corners| ≤15−F, from H≤4 per side and F_X≤|J_X|. Each degree-two material vertex has one edge of each color and forces equality of their lengths. Suppress those vertices, retaining endpoint incidence signs (T=+1, S=−1 at material vertices), path order/parity/side labels when needed, and multiedges/loops. Pure degree-two cycles can be discarded for this length-budget-only test. Let b be # material branch vertices (degree≥3), b≤F. Their total incidence count =2b+F≤3F. Thus the number of remaining independent path-length variables is
    M=(B+2b+F)/2 ≤ floor((15+2F)/2) ≤11.
This is a bound on variables in this new incidence relaxation, not a claimed improvement to a particular ED theorem; its semantics differ. It avoids proving F_T+F_S≤2 or an 18-terminal path classification before forming a bounded length system. The 11 bound counts only positive-length paths touching a boundary or branching vertex; geometry of pure cycles not bounded.

At each remaining material branch vertex, the signed sum of incident path lengths is zero (both incidences of loops counted). For each of the seven outer target sides, sum of the incident terminal path lengths is 2 (triangle) or a (square). Merge terminal rows by their target side; each column now has exactly two signed incidence contributions, possibly at the same row; terminal contributions are +1. Thus A x = b with x>0, A an integer signed incidence matrix, ≤11 columns and ≤11 rows (7+b). This is necessary for an actual dissection, independent of orientation. Pure cycles may have arbitrary positive length in this relaxation. Additional constraints from actual side order, paired endpoint exchange, angles and straight-line embedding are not captured.

### Direct irrationality obstruction without solving real lengths

The row graph of A has seven target-side nodes and at most four branch nodes; each variable gives an edge with a sign at each endpoint. A loop may cancel its own row entries. A left-null vector y satisfies σ_u y_u + σ_v y_v=0 on each edge. Along a connected component, all values are determined up to scale by one vertex; either an inconsistent sign cycle forces all values zero, or there is a nonzero vector with entries ±1 on that component. This includes isolated nodes and loops. Call the latter components balanced (definition specific to these endpoint signs).

In a balanced component, multiplying A x=b by y gives
    2 sum_{triangle side nodes} y_i + a sum_{square side nodes} y_j=0.
Because a=3^(1/4) irrational (if rational p/q reduced, p^4=3q^4 implies 3 divides p and then q), both integer sums must vanish. In particular each balanced component contains an even number of triangle sides and an even number of square sides, with opposite signs paired in each class. Since there are three triangle sides, at least one unbalanced component has an odd number of triangle sides. This is an exact combinatorial rejection test, independent of positivity; sign propagation is enough to test real linear consistency, with positivity still a separate requirement. More generally rational left nullspace and irrationality separate the two target length classes.

## 5. Residual / next attempt

- Established on paper: physical exception bound without connectivity/triple assumption; triangle forest classification (at most one junction); connectedness of both graphs in a common dissection via angle balance; ≤13 compressed angle edges and exact bounded-integer flow criterion; exact angle-only survivor; ≤11 compressed length path variables and signed row graph irrationality obstruction.
- These are mathematical proofs in the model described above, not yet independently audited, Lean-checked or verified against exact upstream source. The general square cut topology and actual target equivalence still need audit. No assertion of literature novelty.
- Next: couple the bounded angle and length cores by actual local cyclic sector/side incidences (including repeated labels, flat-sector endpoints and endpoint exchange bits). Characterize unbalanced length row components with an odd triangle-side count, then see whether their required terminal topology contradicts angle and piece incidences. Exploit the three triangle cut-forest types before enumerating any square cases. Avoid asserting that all ordinary side/angle paths can be coupled with independent endpoint bits; need a necessary joint model. An abstract positive solution is not a dissection.
- No Lean source, CI changes, public submission, or claim of a(3)=4 in this round.
