# Independent regular-polygon dissection constructions — Round 01

## 0. Outcome and scope

Date: 2026-12-11. This branch starts at main commit 10c4e7ac86a561cc9d2b330f5eb8f54b86959979, independently of the lower-bound branch. All pieces are closed Jordan regions; arbitrary Euclidean isometries, including reflection, are permitted. The exact constructions below use polygons. They do not depend on any lower-bound theorem.

**No new upper-bound improvement or minimum has been obtained in this round.** Three classical upper-bound witnesses were independently reconstructed in algebraic coordinates and verified by exact arithmetic. Three one-merge obstructions and two stronger fixed-motion obstructions were established. A separate paper proof excludes a four-straight-ray fan in both placements of a square/octagon four-piece dissection, with no symmetry assumption. A finite numerical search explored convex four-ray fans for triangle/hexagon and square/hexagon, and a completed-tessellation phase search explored hexagon/dodecagon. The numerical results are not lower bounds.

| Pair | Pinned paper lower bound | Upper bound | Result of this round |
|---|---:|---:|---|
| 3,6 | 4 | 5 | Exact reconstruction; one-merge and fixed-motion obstructions; fan search |
| 4,6 | 4 | 5 | Exact reconstruction of translation construction; one-merge and fixed-motion obstructions; fan search |
| 4,8 | 4 | 5 | R06 witness retained; four-ray fan theorem |
| 4,12 | 5 | 6 | Exact reconstruction; one-merge obstruction |
| 6,12 | 5 | 6 | Numerical completed-tessellation phase search |

The bounds are fixed paper inputs, not independently refereed or Lean-verified. No new minimum is asserted. The remaining C17 pairs were not searched in this round.

## 1. Fixed inputs and sources

Read-only inputs, retrieved at the six requested commits:
- R01: [8df2ee86](https://github.com/tara-sooo/math/blob/8df2ee86f87b8aafe61d18b28c48362abf310c8b/research/regular-polygon-dissection-bounds/ROUND-01.md)
- R02: [0b7627ef](https://github.com/tara-sooo/math/blob/0b7627efe171387d3a88182441cff7c454a94933/research/regular-polygon-dissection-bounds/ROUND-02.md)
- R03: [8a3a60a6](https://github.com/tara-sooo/math/blob/8a3a60a6c0c1405c766506129361263c27db3162/research/regular-polygon-dissection-bounds/ROUND-03.md)
- R04: [5312e2a3](https://github.com/tara-sooo/math/blob/5312e2a3ae663ba4b4cc9fc53d54bd478cddf301/research/regular-polygon-dissection-bounds/ROUND-04.md)
- R05: [c52c534d](https://github.com/tara-sooo/math/blob/c52c534d68cf80b8758e04b5265b6fb65fa8d6fb/research/regular-polygon-dissection-bounds/ROUND-05.md)
- R06: [6d00444a](https://github.com/tara-sooo/math/blob/6d00444a1a3aa0c7e34cccbf0986f82b4d549372/research/regular-polygon-dissection-bounds/ROUND-06.md)

Use CLASS3, C17, EX10 and the pinned R06 square/octagon construction as inputs. Do not assume the four-piece uniqueness conjecture. No attempt is made to absorb the R06 central square into unchanged outer pentagons. No repetition of the R05 §7.3 primitive translation-lattice overlay for triangle/hexagon.

Sources inspected:
- Gavin Theobald, [Triangle](https://www.gavin-theobald.uk/HTML/Triangle.html), [Square](https://www.gavin-theobald.uk/HTML/Square.html), [Hexagon](https://www.gavin-theobald.uk/HTML/Hexagon.html), [Dodecagon](https://www.gavin-theobald.uk/HTML/Dodecagon.html), [TT2](https://www.gavin-theobald.uk/HTML/TT2-Dissections.html), [Completed Tessellations](https://www.gavin-theobald.uk/HTML/CompletedTessellations.html).
- Theobald [4-6 drawing](https://www.gavin-theobald.uk/HTML/LargeImages/4-6.pdf), [4-6 overlay](https://www.gavin-theobald.uk/HTML/LargeOverlays/4-6.pdf), [4-12 drawing](https://www.gavin-theobald.uk/HTML/LargeImages/4-12.pdf): visually inspected. The 4-6 reconstruction is the all-translation construction, not a reconstruction of the separate Busschop arrangement.
- The specified 3-6 SVG, drawing and overlay were not recovered, despite web and direct network attempts. The alternate diagram was recovered in Brian J. McCartin, *Mysteries of the Equilateral Triangle* (2010), [PDF](https://www.m-hikari.com/mccartin-2.pdf), printed p.107, Figure 4.7(b), together with the construction description by Oscar Lanzi in [Dissecting using a ruler and compass](https://mathoverflow.net/questions/149911/dissecting-using-a-ruler-and-compass). These suffice to reconstruct the Lindgren five-piece layout.
- The 6-12 catalogue entry and completed-tessellation method were inspected, but the actual enlarged 6-12 drawings were not retrieved. The alternative curved construction was not reconstructed.
- [OEIS A110000](https://oeis.org/A110000), [A110312](https://oeis.org/A110312): search records available; direct retrieval failed. Do not interpret sequence values as proved minima. Do not conflate a perforated dodecagon with a full one.

No claim of priority for the restricted obstructions beyond the literature inspected. The reconstructions are explicitly not new upper bounds.

## 2. Exact reconstruction of triangle/hexagon

Let h=√3/2. Source: the unit-side hexagon with clockwise vertices
A=(-1,0), B=(-1/2,h), C=(1/2,h), D=(1,0), E=(1/2,-h), F=(-1/2,-h).
Define O=(0,0), G=(h-1/2,h), H=(1-h,-h), J=((1+√3)/4,(√3-3)/4), I=(-1/2,0).
Target triangle: vertices O, U=(√3,√3), R=((3+√3)/2,(√3-3)/2). Set K=U+J-D. Its side is √6, and its area equals that of the unit hexagon.

Each bracket denotes the closure of the interior of the polygon in cyclic vertex order. Indices start at zero. Write g_i(x)=M_i x+b_i; Id denotes the identity.

| i | source vertices | M_i | b_i |
|---:|---|---|---|
|0| A,B,O | Id | K-B |
|1| B,G,J,I,O | Id | R-J |
|2| G,C,D,J | -Id | U+J |
|3| A,I,J,H,F | -Id | J |
|4| D,E,H | Id | K-D |

This is an algebraic reconstruction from the recovered five-piece diagram and construction description, not a measurement of pixels. The target vertices, source pieces and their images are checked in the exact certificate of §5. Both arrangements have disjoint interiors and cover their respective polygons; each piece is a simple polygon of positive area. In particular the nonconvex piece P1 is admissible.

See [3-6.svg](3-6.svg).

## 3. Exact reconstruction of square/hexagon

Set a=√(3√3/2), z=3-√3 a, h=√3/2.
Source square vertices A=(0,a), C=(a,a), D=(a,0), K=(0,0).
Define B=(1,a), E=(a-z,0), F=(1-z,0), P=(3/2,a-h), W=(3/2-z,h).
Target unit hexagon vertices (0,2h),(1,2h),(3/2,h),(1,0),(0,0),(-1/2,h).
The square area is a²=3h, the hexagon area.

| i | source vertices | translation b_i |
|---:|---|---|
|0| A,B,P | (0,2h-a) |
|1| B,C,P | (-3/2,h-a) |
|2| A,W,F,K | (z,0) |
|3| C,D,E | (z-a,0) |
|4| F,W,P,E | (z-3/2,h) |

All M_i=Id. Exact certificate: §5. This reconstruction reproduces the translation layout in the enlarged 4-6 drawing. It is not a claim that every Busschop configuration is equivalent to this one. See [4-6.svg](4-6.svg).

## 4. Exact reconstruction of square/dodecagon

Set h=√3/2, A=(3+√3)/(2√2), r=(1+√3)/(2√2), t=1/√2, b=1+h, d=1/2+h.
Source square [-A,A]². Target vertices V0,...,V11 clockwise:
(-1/2,b),(1/2,b),(d,d),(b,1/2),(b,-1/2),(d,-d),(1/2,-b),(-1/2,-b),(-d,-d),(-b,-1/2),(-b,1/2),(-d,d).
The target side is 1, source side 2A, common area 6+3√3.

Let Rθ be counterclockwise rotation through θ degrees, F=diag(-1,1).
P0 has vertices (-A,A),(A,A),(r,r),(0,t),(-r,r).
For i=1,2,3 set P_i=R(90i)P0.
P4=[(-t,0),(0,-t),(-r,-r)].
P5=[(-t,0),(-r,r),(0,t),(r,r),(t,0),(r,-r),(0,-t)].
For i=0,1,2,3 use respectively
M0=R255, M1=R75 R(-90), M2=F R255 R(-180), M3=F R75 R(-270).
Let (s0,s1,s2,s3)=(V0,V8,V1,V5); translations b_i=s_i-M_i(first listed vertex of P_i). For P4 and P5 use M=R45 and translations (0,b+1/2), (0,1/2-b), respectively.
All these rotations are algebraic (cos75=(√6−√2)/4, sin75=(√6+√2)/4).

These pieces reproduce the six-piece Lindgren layout. The chosen correspondence uses reflection in two cases, which is permitted here. The exact certificate below proves the construction without reliance on catalogue accuracy. See [4-12.svg](4-12.svg).

## 5. Independent exact verification of §§2–4

Run `node verify-round01.mjs`; add `--svg` to regenerate drawings. The same core verifier was executed during this round, and the results are preserved in [verification-results.json](verification-results.json). No floating point arithmetic is used to decide the certificate. Floating point numbers are used only for drawing.

The coordinate fields are Q(θ) with θ=√2+√3, θ⁴=10θ²−1, √2=(θ³−9θ)/2, √3=(11θ−θ³)/2, and Q(a) with a⁴=27/4, √3=2a²/3. Elements are polynomials of degree at most three with rational coefficients, reduced modulo the defining quartic. Both degrees are four: the first follows from the biquadratic field, the second from the negative norm of 3√3/2 in Q(√3), which cannot be a square there. Dyadic root intervals of width at most 2^-64, integer arithmetic and interval signs certify all comparisons; a sign not separated by the interval raises an error. Zero is checked algebraically.

The proof procedure is:
1. Check simple nondegenerate boundaries, including absence of crossings and overlaps, and orient all polygons positively. Each is a closed Jordan region.
2. Check positive-area convex regular source and target (equal lengths and equal successive cross and dot products).
3. Check M_i^T M_i=Id exactly and construct image vertices algebraically.
4. In each placement, form the oriented sum of all piece boundaries minus the parent boundary. Split every segment at every listed vertex lying on it, and cancel reversed elementary directed segments. The resulting chain is zero.
5. For any point away from all edges, winding number of a simple positively oriented polygon is its interior indicator. The zero chain therefore proves sum of interior indicators equals the parent indicator at all such points. If two interiors intersect, their open intersection contains a point away from the finite edge set, contradiction. Likewise no piece interior can lie outside the parent. The finite union of the closed pieces contains the dense subset of the parent interior off the edges; it is closed, hence contains the entire parent. Each piece is the closure of its interior, so it lies in the parent. Thus both covers are exact, interiors disjoint.

The check proves an exact witness for each of the three known upper bounds without using any lower-bound argument or a tolerance-based polygon overlay.

## 6. One-merge obstruction, including arbitrary rematching

For each of §§2–4, enumerate all unordered pairs of distinct pieces independently on both sides. Test whether their union is a Jordan polygon by exact cancellation of common directed edge segments. The remaining directed boundary must form a single simple cycle. Because the original pieces have disjoint interiors, winding numbers then prove the union equals the polygon of that cycle. Pairs with disconnected union, pinch points or holes do not qualify.

Delete collinear subdivision vertices. Two resulting simple polygons are congruent iff one cyclic or reversed cyclic boundary correspondence preserves every squared vertex distance. Necessity: an isometry preserves true vertices and cyclic order up to reversal. Sufficiency: a noncollinear triple determines a Euclidean isometry, and distances to that triple determine every other vertex. Compare the multiset of polygon congruence classes after one eligible merge in each placement, allowing arbitrary piece rematching and reflections.

| Pair | Eligible source pairs | Eligible target pairs | Combinations | Congruent multisets |
|---|---:|---:|---:|---:|
|3,6|6|7|42|0|
|4,6|6|6|36|0|
|4,12|11|7|77|0|

The exact verifier performs this enumeration; no approximate shape signature is used. This excludes every one-pair coarsening of each of these **fixed two arrangements**, even if a different pair is merged on the two sides and the remaining pieces are reassigned. It is not a prohibition of moving a seam, or of an unrelated four-/five-piece dissection.

## 7. Exclusive-point certificate: fixed-motion inverse design

**Lemma.** Let P,Q be closed Jordan regions and g_0,...,g_(k-1) prescribed isometries. If x lies in int(P) and g_i(x) lies in int(Q), but g_j(x) is outside Q for every j≠i, then any dissection using a subset of these motions requires g_i. Similarly, a point y in int(Q) with g_i^-1(y) in int(P) and every other g_j^-1(y) outside P requires g_i. Proof: exact coverage of the respective placement forces a piece containing that point. No other motion can map such a point into the other parent. Strict inequalities also persist in an open neighborhood of the entire motion tuple. If every motion has a certificate, no nearby tuple can be shortened by omitting any entry; this holds even for arbitrary curved Jordan pieces and arbitrary redesign of their boundaries.

A useful search design condition follows: for any proposed shortened tuple of motions, require P to be covered by the inverse images of Q and Q to be covered by the forward images of P. An exclusive point for an omitted motion disproves one of these necessary conditions. These are only necessary conditions, not a sufficient dissection certificate.

The following rational points were verified exactly by oriented half-plane tests. S denotes a source witness, T a target witness. Coordinates refer to §§2–4, not the drawing coordinate system.

| Pair | Motion i | Side | Witness |
|---|---:|---|---|
|3,6|0|T|(7/5,4/5)|
|3,6|1|T|(43/20,-9/20)|
|3,6|2|T|(5/3,3/2)|
|3,6|3|T|(3/5,1/5)|
|3,6|4|T|(17/20,7/10)|
|4,6|0|T|(79/100,167/100)|
|4,6|1|S|(29/25,303/200)|
|4,6|2|T|(47/50,3/50)|
|4,6|3|T|(4/25,1/20)|
|4,6|4|S|(31/25,1/10)|
|4,12|1|S|(-4/3,17/20)|
|4,12|3|S|(36/25,-107/100)|
|4,12|4|T|(0,179/100)|
|4,12|5|T|(0,-179/100)|

Consequently all five motions are individually indispensable in both reconstructed five-piece witnesses, and this property is open in the space of ordered motion tuples. Neither arbitrary redistribution of the existing small pieces nor alteration of cutting curves can yield a four-piece dissection using only those motions (or a subset of a sufficiently small perturbation of them). This is strictly stronger than §6 for these witnesses, but leaves globally different motions and large perturbations open. For 4,12 only four motions have been certified indispensable; no claim about the other two is made.

## 8. A new restricted theorem: square/octagon four-ray fans

**Theorem.** An equal-area square and regular octagon cannot be dissected into four congruently corresponding pieces if, in each placement, the cut consists of four distinct straight segments from a single strictly interior point to four distinct boundary endpoints. No symmetry, fixed direction set or orientation-preserving restriction is imposed. Reflex or flat sectors at the interior point are allowed.

Proof. Normalize octagon side to 1 and square side to a=√(2(1+√2)), so 2<a<1+√2.

For a fan in an n-gon let t be the number of endpoints at original vertices, and f=1 if a central sector has angle exactly π, and 0 otherwise. At most one such sector exists because all four sectors have positive angle. Count true vertices across the four pieces: n-t unsplit polygon tips, eight endpoint incidences, and 4-f true center incidences. There are no other flat incidences: segments from a strictly interior point are not collinear with a supporting side. Thus the total is n+12-t-f. Congruence of corresponding pieces gives
`4=t_O-t_S+f_O-f_S`,
where O and S denote octagon and square. In particular t_O≥3. If t_O=4, all four unsplit octagon tips have both incident original unit sides intact. If t_O=3, there are five unsplit octagon tips; the single endpoint on a side spoils at most two. In either case at least three piece-corners have angle 135 degrees and both adjacent true edges of length 1. Call these C-corners.

First dispose of the flat-center case on the square: if f_S=1, the displayed equation forces t_O=4, t_S=0 and f_O=1. The octagon sector with flat center is a half-octagon bounded by a diameter between opposite octagon vertices and four full sides. It has five true vertices, three with angle 135 degrees and two with angle 67.5 degrees. A square fan piece cannot have these five angles. Any such piece has at most three true vertices other than unsplit original square tips (its two endpoints and possibly its center). Thus a five-vertex piece has at least two 90-degree square tips, which the half-octagon does not have. This is a contradiction, independent of edge lengths. In the rest of the proof f_S=0, so no radial edge of a square piece is prolonged through a flat center.

We show the square fan has at most two C-corners. A C-corner cannot be at a square tip. At a boundary endpoint on a side, one adjacent edge is a radial segment of length 1, and the perpendicular distance from the center to that side is e=1/√2 (from the 135-degree angle). Unit radial endpoints cannot occur on opposite square sides, since a>2. On one side there cannot be two boundary C-corners: their endpoints would be the two intersections of the side with the unit circle, separated by √2. Their unit boundary edges cannot both lie within that intervening segment because its length is less than 2 (and the endpoint separation is not 1). At least one must extend outward, requiring side length at least 1+√2>a. Thus there are at most two boundary C-corners and, if two, they lie on adjacent sides.

With no boundary C-corner, at most two central sectors can have angle 135 degrees by the sum 360. Suppose there is a boundary C-corner on x=0 (rotate and translate the square if needed). Its center has x=e. Every unit radial endpoint on x=0 has vector (-e,±e) relative to the center. If a central C-corner uses such a ray, the other ray of length 1 has direction (1,0) or (0,±1), by the 135-degree angle. The inward normal (1,0) cannot reach the opposite side at unit length because a-e>1, and cannot hit either parallel side. A parallel ray (0,±1) can hit only an adjacent side at distance exactly 1. That side is tangent to the unit circle and has only one possible unit endpoint; the opposite adjacent side is farther than 1. The two possible rays on x=0 differ by 90 degrees, and the parallel ray makes 135 degrees with at most one of them. Consequently at most one central C-corner uses these endpoints, and no further central C-corner can use two rays on the other side because it has only one possible endpoint. If no central C-corner uses a ray on x=0, all its unit endpoints are on at most one adjacent side (unit endpoints cannot lie on opposite sides), with at most two circle intersections, again allowing at most one central C-corner.

Finally, if there are two boundary C-corners, the center has distance e to two adjacent sides. After reflection if necessary, all available unit endpoint vectors belong to {(-e,-e),(-e,e),(e,-e)}; opposite sides are farther than 1. No two vectors make 135 degrees (their smaller angles are 90 or 180). Thus there is no central C-corner. In all cases the square has at most two C-corners, contradicting the octagon count of at least three. QED.

This excludes non-symmetric as well as symmetric four-ray fans, including reflection correspondences. It is not a general four-piece impossibility theorem: fans in only one placement, multiple interior junctions, disjoint chords, bent cuts and curves are not covered. The argument is independent of the pinned R06 obstruction, and of the classical five-piece layout.

## 9. Numerical four-ray search for triangle/hexagon and square/hexagon

Search class: four straight rays from one interior center on each side, with four strictly convex pieces in each placement. Degenerate flat angles and reflex pieces were not included in this numerical class. No symmetry of a placement imposed. Dihedral symmetry is used only to quotient endpoint patterns, not to require symmetric solutions.

For each n-gon, encode the endpoint positions by slots 0,...,2n-1 (even: vertex; odd: side, repetitions allowed on a side). Enumerate cyclically ordered endpoints modulo dihedral action. For 3,6 the entire source side cannot occur in any piece (√6>2); each side therefore needs at least one interior endpoint. For 4,6 a piece cannot contain two opposite square tips (a√2>2). These diameter filters are independent elementary necessary conditions.

Enumerate piece bijections, cyclic/reversed vertex bijections and matching true vertex counts. Reject matching an unsplit polygon tip to a different-angle unsplit tip. Identify equal angular variables via the bipartite incidence graph and require component angle-sum equality. Identify matching edge-length classes and impose exact rational Gaussian-elimination compatibility of the side equations with RHS in the two-dimensional Q-span of 1 and the irrational source side a. This is a necessary condition, not a sufficient length certificate.

Strictly positive angles smaller than 180 degrees can be tested by integer max flow: each angle variable is a bipartite edge, vertex demands are integer angles, and the relaxed bounds are 0≤angle≤180. If strictly feasible, integrality of network-flow polytopes gives, for each of E edges, an integral feasible solution with that edge ≥1 and another with that edge ≤179. Averaging 2E such solutions gives all bounds with margin at least 1/(2E). Thus integer scaling N=2E+1, lower bound 1, upper bound 180N-1 gives an equivalent test of the strict system. Parallel edge capacities may be summed after subtracting lower bounds. Following the exact angle/length compatibility filters, positive length classes ≤2 are tested by floating LP; fixed vertex chord mismatches are screened numerically.

Finally for every retained model, parameterize both center coordinates and all side fractions, and equate every pairwise squared vertex distance between corresponding pieces. Minimize normalized residuals (squared-distance differences divided by 4) by least squares with analytic Jacobian, three random starts per model, seed 20261211, at most 70 evaluations per start. Post-check interior centers, strictly ordered side endpoints and positive turns. This is an unconstrained nonlinear fit followed by a geometric validity test, not an exhaustive proof about feasible nonlinear systems.

| Stage | 3,6 | 4,6 |
|---|---:|---:|
| Endpoint-topology pairs | 4 | 69 |
| Vertex correspondences | 25,920 | 248,256 |
| Component angle balance | 12,004 | 47,220 |
| Exact length-rank compatibility | 868 | 3,483 |
| Strict angle flow | 406 | 1,965 |
| Floating positive length and chord filters | 162 | 767 |
| Least-squares starts | 486 | 2,301 |
| Geometrically valid fits | 416 | 1,501 |
| Residual below 1e-8, even before geometry filter | 0 | 0 |
| Best maximum absolute normalized residual among valid fits | 0.09790706063732807 | 0.02689714265876486 |

The best residual is a value attained, not a certified global lower bound. No numerical candidate for an exact four-piece dissection was found. In particular neither pair has been excluded even in this fan class. The search scripts use NumPy and SciPy; the exact and floating stages are explicitly separated.

## 10. Hexagon/dodecagon: completed-tessellation phase exploration

This exploratory construction principle is different from the four-ray search and from the primitive triangle/hexagon overlay excluded in R05.

Let h=√3/2, b=1+h, d=2b, L=√(2+4/√3). Take lattice generators u=(0,d), v=(hd,d/2). Let D be the unit dodecagon centered at 0 as in §4. Take regular hexagon H of side L, initially vertices (±L,0),(±L/2,±hL), rotated by
`(1/d) [[√3 L,-1],[1,√3 L]]`.
This is orthogonal since d²=3L²+1. The triangular center-cell (0,u,v) has a triangular gap for each polygon packing in the numerical model; the second gap is its point inversion about (u+v)/2. Each gap has numerical area √3/4, corresponding to a unit equilateral triangle. The numerical polygon intersections and gap calculations are in the exploration script.

Overlay the two periodic systems with relative phase s. Require each triangular gap of either system to be wholly contained in, or have no positive-area intersection with, the other central polygon. In the whole-gap model, the intended pieces are positive-area H/D translate intersections and two exchanged unit triangles. This makes a direct test for a potential reduction to three polygon overlaps plus two hole exchanges.

Sample s=(i/151−1/2)u+(j/151−1/2)v for 0≤i,j<151, with shifts indexed -2,...,2 in both lattice directions; use polygon intersection area tolerance 10^-7. Of 22,801 phases, 4,054 passed both numerical whole-gap tests. Every such phase had four positive H/D overlaps, giving six intended pieces, not five. For s=−(u+v)/2 the four overlap areas were approximately 0.7165063509461091, 4.448557158514987, 4.448557158514987, 0.7165063509461083.

This is a numerical reconstruction of the completed-tessellation principle, not an exact verification of Freese's published drawing. The whole-gap screen and sampled phases do not prove tiling, Jordan covers, or impossibility for continuous phases; it is necessary to reconstruct an exact witness before claiming a new independent proof of the six-piece bound. No result excludes changes to the gap subdivision, other periods, additional rotations, or curves.

## 11. Conclusions and next research directions

The exact constructions are established independently of the lower bounds. The one-merge and exclusive-point certificates explain why retaining the recovered classical arrangements, or retaining their entire relative-motion tuples in a small neighborhood, is not an effective route to a one-piece reduction in 3,6 or 4,6. The octagon theorem rules out a broad but specific alternate cutting topology. Numerical searches in two further classes have not produced a near-zero four-/five-piece candidate.

For subsequent exploration prioritize nonfan topologies with multiple interior junctions or disjoint chords, genuinely different relative-motion sets, and outer-boundary matching before interior extension; the exclusive-point test is an inexpensive necessary screen for such sets. In 6,12, derive the half-period witness exactly and study continuous phase regions and alternatives to whole-gap exchange. The Busschop alternative, curved 6,12 layout, and other C17 pairs remain unsearched. There is no Lean formalization, external referee verification, or general lower-bound extension claimed.

Artifacts: exact code, verified output and original SVGs are committed on this branch. The bounds branch and other projects were not changed or merged. No Context state was updated.
