# Curved Dudeney — α, round 01
2026-12-04 JST · Independent topology research · proof manuscript (not Lean).
Plan pin: [README](https://github.com/tara-sooo/math/blob/64ad78594d49b3e69d501db60c38a13a83f3ead5/research/dudeney-curved/README.md).

## Results
A1: Every finite partition of a closed Jordan disk by closed Jordan disks with disjoint interiors has a finite embedded boundary graph, with no differentiability, length, measure-zero, or finite-intersection hypothesis.
A2: Exact junction budget, and six possible unlabelled internal-network types for three disks (three on the triangle side of Dudeney).
A3: A half-boundary indicator is additive almost everywhere, even for positive-area Jordan boundaries. Thus total area is preserved under arbitrary isometries. For three pieces, each pair's interface area is individually preserved. This resolves the variable-square-side reduction in the plan.
A4: A simultaneous finite marking on the intrinsic boundary circles has at most 26 marked occurrences for the hypothetical triangle-to-square dissection; it does not necessarily close under interface transport.

These are independently derived necessary results, not a proof that three pieces are impossible. No novelty/priority claim. All statements below include reflections and arbitrary translations/glides because no restriction on isometries is used.

## 1. Setup and standard topology

Let D be a closed Jordan disk, C0 its boundary, and P1,...,Pk closed Jordan disks covering D with disjoint open interiors. Write Ci=boundary(Pi), Ui=int(Pi) for i>=1. Jordan-Schoenflies gives Pi=closure(Ui), Ci a topological circle, and complement(Ci) consists of its interior and exterior. Each Ci has empty interior. If x in Ui and x in Pj for j != i, density of Uj in Pj contradicts disjoint interiors. Therefore every piece intersection is in both boundaries. Each Ci is contained in D, and C0 meets only piece boundaries. These facts require no measure assumption.

Set K=C0 union C1 union ... union Ck. Its complement is exactly the disjoint union of the k connected Ui and the connected unbounded exterior of D, since every point of D outside K lies in an interior and conversely. Thus F(K)=k+1, where F counts connected complementary domains. The boundary of every such domain is a Jordan circle, namely one of the Ci (including C0 for the exterior).

The only standard planar-topological tools used below are Jordan-Schoenflies, connectedness/compactness, and Euler's formula for finite connected graphs embedded in the plane, including multigraphs and loop edges. Euler applies to topological embeddings, not only straight or differentiable edges (the usual spanning-tree proof uses Jordan separation). No theorem about finite intersection sets is assumed.

## 2. A1 — finite boundary graph theorem

**Theorem.** K is a connected finite topologically embedded graph. Every Ci is a subgraph after a finite subdivision. In particular each pairwise boundary intersection is a finite union of compact Jordan arcs and points, or a whole circle if the boundaries coincide.

**Proof.** The intersection graph of the pieces is connected: if it disconnected, grouping its vertices into two nonempty parts would express the connected D as the union of disjoint nonempty compact sets. Intersecting pieces share boundary points by Section 1. Also C0 intersects at least one Ci by the cover. Hence the circles can be ordered beginning with C0 so that each subsequent circle intersects the union of the previous ones. The union of any initial segment is connected.

Start with the single circle C0 (a finite graph, e.g. one loop at an auxiliary vertex). Inductively suppose H is the union of previous circles and is a finite connected embedded graph. Let C be the next Jordan circle, meeting H. Under a homeomorphism from S^1 to C, the open set C minus H has components which are open intervals on the circle. Each component has closure an embedded arc whose two endpoints lie in H, except when C intersects H in exactly one point, in which case its closure is a loop attached at that point. Different component closures meet only possibly at endpoints in H. If C is contained in H, nothing must be added.

Choose any m distinct such components. Their closures, together with H, form a finite connected embedded graph H_m: subdivide H at their finitely many endpoints and add the m edges (loop allowed). Subdividing leaves E-V unchanged; adding each edge increases E-V by one. Euler gives F(H_m)=F(H)+m.

Each complementary domain of H_m contains some point outside K because it is nonempty and open while K is a finite union of nowhere-dense Jordan circles. Distinct domains cannot belong to the same connected component of complement(K), since H_m is contained in K. Consequently F(H)+m <= F(K)=k+1. This bounds m independently of the choice of components, so C minus H has finitely many components. Adding all of them constructs the desired next finite graph. Induction proves the claim for K.

For the subgraph claim, each Ci is an embedded circle in K. In the relative interior of an edge of K, its intersection with Ci is closed and also relatively open: a locally injective path along the circle through an interior-edge point must contain a neighborhood of that point in the edge (use the edge's interval coordinate and injectivity). Thus it contains either the entire open edge or none of it. Add existing graph vertices as marks on Ci. This proves the finite-subgraph and intersection conclusions. Alternatively, the total number of new open arcs added in this ordered construction is exactly k-1, from the telescoping Euler face increases from 2 to k+1. This last count is an insertion count, not necessarily the number of final interface edges. QED.

This argument rules out a Cantor set of isolated contacts, infinitely many disconnected pair contacts, or infinitely many genuine junctions in a finite Jordan-disk partition. An individual interface arc may still be wild, oscillatory, nonrectifiable, or positive-area; finiteness here is topological only.

## 3. Local incidence and A2 — exact junction budget

Suppress vertices of degree two, except temporary marks such as polygon corners. K has no degree-one vertices: each edge belongs to a circle, which passes through every vertex on it with two distinct edge germs (a loop contributes two). If k>1, K is not a single circle, so suppression yields a graph with genuine vertices of degree >=3.

At an interior point x of an edge e of K, choose a containing Ci. Jordan-Schoenflies straightens Ci topologically, and compactness of the finite graph allows a small coordinate disk around x meeting K only along an arc of e. The two sides belong to distinct complementary domains: one is the inside of Ci and the other outside, for i=0 as well. There are no other incident domains, so precisely two face-boundary circles contain e. In particular an outer edge is incident to one piece and the exterior; an internal edge is incident to two different pieces.

At a vertex v, count incidences (edge germ, face-boundary circle). Each edge germ is on two such circles. Each circle containing v uses exactly two germs there, because it is a simple closed curve and a subgraph. Hence

    deg(v) = #{face boundaries containing v}.

This avoids assuming tangents or a geometric angle partition. Interior vertices have degree <=k, boundary vertices <=k+1. In the three-piece case an interior junction has degree 3 and all three pieces meet there; a boundary junction has degree 3 or 4 and belongs to respectively two or three pieces. All triple meetings occur at vertices, never along open edges.

Euler and the handshaking identity yield

    sum_v (deg(v)-2) = 2(E-V) = 2(k-1).

For k=3, write b3,b4 for boundary vertices of respective degrees 3,4 and t for interior vertices (degree 3). Then

    b3 + 2 b4 + t = 4.                      (1)

Two auxiliary facts justify the exhaustive enumeration:

* Every boundary junction is an actual change of the piece adjacent to the outer boundary. If both outer germs at v belonged to the same piece, their union with v would be a neighborhood arc of v on that piece's boundary circle, and on C0. By compactness and Jordan-Schoenflies both circles locally coincide along that arc and there are no other local portions of either circle. Their interior sides agree since the piece lies in D. Thus a relative neighborhood of v in D belongs to that piece and no other piece can meet v (density of its interior). This contradicts degree >=3. Conversely, a change of boundary-adjacent piece requires a junction.
* No internal edge can be a loop after degree-two suppression. A loop edge forms a whole Jordan circle; each of its two incident face boundaries contains this circle and hence equals it (an embedded circle cannot properly contain another circle). Both incident faces are bounded, since the edge is internal. They would be the same bounded Jordan domain, contrary to distinctness.

Let b=b3+b4. For k=3, b>=2. If b=0, the whole C0 would be on a single piece boundary, forcing equality of circles and of disks, impossible. If b=1, the single open outer edge would have a single adjacent piece and no change at its endpoint, contradicting the first auxiliary fact. Thus 2<=b<=4.

Remove the outer edges from K but retain all junction vertices; call the resulting internal multigraph N. Boundary vertices have internal degrees 1 (b3) or 2 (b4), interior vertices degree 3. It is loopless, and every component meets the outer boundary since K is connected. Equation (1) now gives the following complete list of necessary unlabelled incidence types (the embedding/cyclic order and piece labels are extra data).

| Type | b3 | b4 | t | Internal graph N |
|---|---:|---:|---:|---|
| Y | 3 | 0 | 1 | three arcs from one interior junction to distinct boundary endpoints |
| V | 2 | 1 | 0 | two arcs from one boundary triple junction to two other boundary endpoints |
| II | 4 | 0 | 0 | two disjoint crosscuts, four distinct boundary endpoints |
| L2 | 2 | 0 | 2 | two parallel arcs between the two interior junctions, each junction with a stem to a distinct boundary endpoint |
| L1 | 1 | 1 | 1 | two parallel arcs between an interior junction and a boundary triple junction, and a stem from the interior junction to the remaining boundary endpoint |
| L0 | 0 | 2 | 0 | two parallel arcs between the two boundary triple junctions |

Exhaustiveness proof: for b=4 equation (1) forces b4=t=0, giving a matching of four leaves. For b=3 either t=1 and b4=0 (loopless graph forces all three leaves attached to interior vertex), or t=0 and b4=1 (path through the degree-two boundary vertex). For b=2, t=2-b4. If b4=0, the leaves cannot be joined directly since the two remaining interior vertices would be disconnected from the boundary. They cannot both attach to one interior vertex, since the other interior vertex would then require a loop to reach degree 3. Hence each attaches to a different interior vertex and two edges remain between them. If b4=1, the degree-one vertex cannot attach to the degree-two boundary vertex since the interior vertex would then require a loop. It attaches to the interior vertex, leaving two parallel edges. If b4=2 there are just two vertices each of degree two, joined by two edges. This proves the list.

The three L-types contain a lens bounded by the two parallel arcs. The union of these two arcs is a Jordan circle; its bounded interior lies within D (any exterior point of D has a path to infinity outside D), and no other graph edge runs inside the lens: each stem ends on C0 away from the lens, so cannot cross its boundary; the outer curve cannot run inside it. Thus the lens is exactly one piece, with no outer boundary arc. The two remaining pieces occupy the two outer intervals and are distinct by the boundary change rule. Their mutual contact consists of the two stems in L2, one stem and the opposite triple boundary point in L1, or two boundary points in L0. These are two disjoint connected components in each case. The lens piece meets each remaining piece along one of the parallel arcs. In Y, all three pairs meet along one arc each; in V, two pairs meet along one arc each and the third only at the triple boundary point; in II, two pairs meet along one arc each and the third is disjoint. The latter statements follow by Jordan separation of the crosscuts and by the two-face incidence of edges: in Y, three sectors incident at the central vertex must have three distinct piece labels; in V, the two boundary arcs from the triple vertex adjoin different pieces, with the third between the two internal arcs; in II the two disjoint crosscuts each separate one cap from the remaining connected region. These are topological assertions, not metric ones.

### Triangle-specific constraints

Once the equal-area square side a=3^(1/4) is fixed (or obtained by A3 below), every piece has diameter <=sqrt(2)*a<2. Each piece can contain at most one triangle vertex. With k<=3, the three vertices must be covered, so k=3 and each vertex belongs to exactly one piece. By compactness of the other two pieces, some neighborhood of each triangle vertex relative to T lies in its unique piece. It has an open outer-boundary arc containing the vertex, and the vertex is not a junction. All three pieces therefore appear on outer arcs, implying b>=3 by the boundary change rule.

Only Y, V, II are possible on the triangle side. All source pair intersections are connected or empty; the disconnected-pair L-types are excluded on that side. On the square side all six types remain candidates. It would be incorrect to impose source incidence on target incidence: pieces move independently, so pairs need not stay adjacent. These exclusions are unconditional under the plan's Jordan hypotheses, not merely polygonal.

## 4. A3 — exact additive half-boundary indicator and area

For any closed Jordan disk P define the measurable function

    w_P(x) = 1_int(P)(x) + (1/2) 1_boundary(P)(x).

It takes values 0, 1/2, 1 and belongs to L^1 (compact support). By A1 and the two-face incidence rule, outside the finitely many vertices of K:

* At an interior face point there is exactly one piece interior.
* On an open internal edge there are exactly two piece boundaries and no piece interior.
* On an open outer edge there is exactly one piece boundary.
* Outside D all pieces vanish.

These cases prove the identity

    w_D = sum_i w_Pi   almost everywhere.                (2)

It is also pointwise off the finite vertex set, regardless of the areas of the arcs. At a vertex the exact correction w_D - sum_i w_Pi is (2-deg(v))/2: for an interior vertex w_D=1, deg(v) pieces contribute 1/2 each; for an outer vertex w_D=1/2, deg(v)-1 pieces contribute 1/2 each. Thus (2) does not rely on the ordinary boundary indicators being a.e. zero.

Integrate (2). If D is a polygon, its boundary is null, hence

    area(D) = sum_i [area(int(Pi)) + (1/2) area(boundary(Pi))].

The right side is invariant under independent arbitrary plane isometries. The same theorem applies to a second partition D'=union g_i Pi, so area(D')=area(D) whenever both outer boundaries are null. In general Jordan-to-Jordan partitions the invariant is weighted area int(D)+half boundary(D), not necessarily the closed-set area of D. In particular for any square of variable positive side a and triangle side 2, a^2=sqrt(3), so a=3^(1/4). Together with the diameter argument this rules out k=1,2 even with variable square side. No need to assume finite perimeter, length or null piece boundaries.

For β and γ: the exact L^1 partition equations for polygonal outer shapes are

    1_T = sum_i w_Pi,      1_S = sum_i U_gi w_Pi   a.e.,
    (U_g f)(x) = f(g^{-1}x).

These give the usual linear distribution/Fourier equations with a bounded three-valued density, not ordinary characteristic functions. In distributional form D 1_T = sum D w_Pi and similarly for S. This alone does not establish finite Radon derivative measures. Nonnegative weighted area and all isometry-invariant functionals of individual w_P are available to the other roles; no smoothness input. Neither closed-set nor open-interior indicators alone are being claimed additive.

### A3b — pair interface area invariant for three pieces

Let B_i=area(boundary(Pi)) and M_ij=area(Pi intersect Pj), i != j, in one placement. All intersections are boundary intersections. Outer polygon boundary and triple intersections are null (the latter finite). Every piece boundary point is on an outer edge or shared with another piece, apart from the finite vertices. Therefore for three pieces

    B_1 = M_12+M_13,  B_2 = M_12+M_23,  B_3 = M_13+M_23.
    M_ij = (B_i+B_j-B_l)/2  where {i,j,l}={1,2,3}.      (3)

Each B_i is preserved by the piece motion. Hence each labelled pair's total intersection AREA M_ij is separately invariant between the two placements, even if the arcs themselves are not matched as sets. This is stronger than the scalar area result and uses k=3 crucially for uniqueness. In particular if a source pair has only a point contact or is disjoint (V or II), the corresponding target pair has zero total interface area even if target adjacency changes; if all three pair areas are positive, the triangle cut network must be Y. In L0 the non-lens pair has zero area, giving an additional exclusion when all source pair areas are positive. A pair of positive-area arcs cannot disappear entirely under reassembly. It does not follow that any of these areas is actually positive or zero a priori.

## 5. A4 — simultaneous intrinsic finite marking, and the remaining bridge

Work on the disjoint union of the three intrinsic boundary circles Ci. Mark all source junction occurrences on each incident piece circle and all source polygon-corner occurrences there. Also mark the inverse images under g_i of target junctions and target polygon corners on g_i Ci. These marks exist and are finite by A1-A2; no coordinate regularity.

In any placement with three pieces the number of junction occurrences across the piece circles is 2 b3 + 3 b4 + 3 t (boundary degree minus one; interior degree). In the source it is at most 9 (Y=9, V=7, II=8); the three triangle corners add 3, hence at most 12. In the target it is at most 10 (L2=10, L1=8, L0=6; Y=9,V=7,II=8). A square corner at an ordinary edge adds one occurrence; at a junction its occurrences were already marked. Thus at most 14 target marks pulled back. Total <=26 intrinsic marked occurrences (duplicates removed). Each source piece has at least one mark by its triangle corner. Cutting each intrinsic circle at its marks gives at most 26 open intervals in total. Each lies within one edge of each placement and does not meet a polygon corner in either. Each such interval is therefore either exterior-exterior, exterior-interior, interior-exterior, or interior-interior. In the first three cases its actual geometric image in intrinsic coordinates is a straight open line segment: one exterior side suffices and isometries preserve lines.

On an ordinary internal edge in placement T, each intrinsic point has a unique partner in the other incident piece, at the same planar position. In placement S, its partner is determined by g_j^{-1}g_i (the copies are distinguished by label). These are partial involutions on the disjoint union of the intrinsic circles, locally defined along arc intervals; orientations may reverse. All non-straight ordinary germs must have a partner in both placements unless a mark is reached. This gives a finite initial set of interval domains, with partial rigid maps along them.

**Remaining bridge:** The 26-mark initial subdivision is not asserted closed under either partial involution. Transporting an endpoint may land in the interior of another marked interval and iterating may create an infinite orbit. The finite graph theorem for each placement, and even a finite initial simultaneous marking, do not by themselves imply that all matching constraints can be straightened equivariantly. Nor do they imply finite length, tangent angles, or a polygonal common dissection. The straightening step would need a genuine finite transport-closure result or an argument that avoids it. In particular no polygonal impossibility theorem is transferred here. This is the precise distinction between a finite topological skeleton and a finite metric common-dissection model.

## 6. Sources, scope and validation
- The pinned launch plan above defines the exact Jordan-piece model; all mathematical arguments here are independent of earlier polygonal-round artifacts.
- Standard dependencies: Jordan curve and Jordan-Schoenflies theorems; Euler formula for connected finite plane topological multigraphs; elementary compactness, connectedness and Lebesgue integration. A1 is proved explicitly rather than importing a graph regularity assumption.
- Sloane & Theobald, *On Dissecting Polygons into Rectangles*, arXiv:2309.14866v1, 2023-09-26, abstract at https://arxiv.org/abs/2309.14866 (accessed 2026-12-04 JST), explicitly allows turning pieces over and simple-curve cuts; this wording does not by itself settle the full Jordan/positive-area definition. Only the abstract was inspected; no theorem used. OEIS A110312 direct retrieval failed; the pinned LtS Lean statement fetch was rate-limited. Their exact scope was not independently audited in this round. No literature novelty or full precedence survey claimed.
- No numerical computation, search enumeration program or Lean proof was used. Enumeration in Section 3 is an analytic integer/graph case proof. The four-piece upper witness remains to be verified by the integrator as specified by the plan.
- Unresolved: k=3 at the forced equal area, even in rectifiable/piecewise smooth subclasses. Arbitrary Jordan case has a finite topological skeleton and exact weighted additivity, but no common metric polygonalization and no three-piece impossibility/counterexample yet.
- Suggested round 2: exploit the finite initial marks and partial rigid interval maps to bound or classify terminal/infinite transport orbits, or derive an obstruction from boundary germs on the six topological types. β/γ should audit and use (2)-(3) immediately. δ should audit A1 and the distinction in A4 before transferring polygonal results. Integrator should independently audit the monotonic face-count argument, local incidence at vertices, and L-type classification.
