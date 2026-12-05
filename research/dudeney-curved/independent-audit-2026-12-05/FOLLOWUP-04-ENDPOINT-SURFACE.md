# Follow-up 04: exterior endpoint holonomy and a bounded-genus surface

2026-12-05 JST. Parent audit c99ed49e6bdfe2548f3c838388e5d906d18278c0.
Compression pin 7c6333b9a859903d23d6d8aa7310a9a4ff391139.
Use only the two-cut local Jordan topology and FOLLOWUP-03-STRAIGHT-RETURN.md's finite exterior first-return theorem in §§1–4. No residual saturation, full corner graph, finite cover/pairing search or regularity of the Jordan boundary is needed here. Paper proof.

## 1. Refined exterior endpoint graph

Use the original three arbitrary closed Jordan disks, disjoint ambient interiors, exact covers, arbitrary isometries including reflections. Normalize T to side 2 and S to side a=3^(1/4). Gauge by an original motion so all actual congruences are relative group words. The exterior return theorem partitions the two polygon boundaries into finitely many intervals, at most two additional cut points beyond the actual exterior junctions. Each interval has a distinct partner, with the same length and one actual affine relative word transporting the entire interval including both endpoints. There is a positive-length T-to-S pair.

Give T its positive (counterclockwise) boundary order and S the negative of its positive order. Call these the global orders. Each interval endpoint is a flag of its original physical exterior vertex, labeled start (+) or end (-) in global order. Each physical vertex, including any added flat cut, has exactly two incident flags, one of each label. Identify paired interval endpoints using the actual relative word, not coordinate coincidences between unrelated sites or placements.

Form the multigraph on all physical exterior vertices (tagged by placement) with one edge for each pair of corresponding endpoint flags. Loops count twice in the degree. Every vertex has degree two. Each component is therefore a cycle, including a possible one-vertex loop and a two-vertex cycle of parallel edges; denote its endpoint class by C. It is distinct from a component of the older full corner graph. Let m be the number of refined exterior INTERVAL PAIRS, and c the number of endpoint classes. There are 2m exterior intervals, 2m physical exterior vertices, and 2m graph edges.

For a paired interval word g with determinant delta, the first-return orientation formula implies that its endpoint map changes the global flag label by -delta. In the same placement this is because a preserving return is reversed and a reversing return forward. Across placements the global order of S is reversed, so the same rule holds. On an individual interval, the ray from an endpoint into the interval is carried exactly to its partner ray.

## 2. Exact affine holonomy around each endpoint class

At a vertex p let theta_p be the target polygon interior angle (π/3 at a T tip, π/2 at an S tip, π at every open-side vertex). This is the entire outer wedge, not a single owner's sector. Put eps_p=+1 in T and -1 in S. If the incoming flag label in the traversal is s in {+1,-1}, switching to the other flag at this vertex rotates its unit ray through eps_p s theta_p modulo 2π. This is elementary from the two chosen global boundary orientations.

Traverse an endpoint cycle once, switching flags at each vertex and then using the corresponding actual paired endpoint map to go to the next vertex. Let its paired words in order be g_1,...,g_k (use inverses where necessary), A_j their linear parts, delta_j their determinants, and s_j the flag label just before switching at vertex p_j. Then

    s_(j+1)=delta_j s_j,
    product delta_j=1.

Indeed the switch reverses the label, and the pair changes it by -delta_j; the final flag equals the starting flag. The affine product g_C=g_k ... g_1 fixes p_1, since every pair maps the actual physical vertex to its next vertex and a local switch stays at the same point. Its linear part is a rotation.

For the ray computation let R_alpha be a rotation. The product of alternating corner rotations and paired linear maps is

    A_k R_(eps_k s_k theta_k) ... A_1 R_(eps_1 s_1 theta_1)
      = (A_k ... A_1) R_(s_1 sum_j eps_j theta_j).

To verify this, move each intervening rotation to the right of all preceding A's using R_alpha A = A R_(det(A) alpha). The factor multiplying eps_j s_j theta_j is delta_1...delta_(j-1)=s_j/s_1, so its product with s_j is s_1. The alternating product returns the starting ray to itself and has determinant +1, hence is the identity linear map. Therefore

    A(g_C)=R_(-s_1 sum_(p in C) eps_p theta_p).                 (H)

Each vertex of the degree-two cycle is visited once (a loop or parallel pair is handled in the same way). This is an actual affine group relation, including the fixed point, not just an angle-congruence test for a hypothetical combinatorial cover.

Write t_C,s_C for the numbers of T and S tips, and j_T(C),j_S(C) for the numbers of all open-side vertices (both original and added). The angle in (H), up to sign, is

    π/6 * [2 t_C - 3 s_C + 6(j_T(C)-j_S(C))].

The denominator of its rotation order must occur in the orientation-preserving relative linear subgroup H^+.

### Consequences

* If H^+ contains no finite-order rotation whose order is divisible by 3, then every endpoint class has t_C divisible by 3. All three T tips belong to one endpoint class. In particular they lie in one actual affine G-orbit through exterior endpoint words, stronger than the old corner-component congruence.
* If H^+ has no finite-order rotation whose order is divisible by 4, every endpoint class contains an even number of S tips.
* If H^+ has no nonidentity finite-order rotation, the bracket in (H) is zero modulo 12, and the actual affine product g_C is IDENTITY (its linear part is identity and it fixes p_1). In particular no endpoint class is a singleton: none of the possible single exterior wedge angles is a multiple of 2π. This applies to mixed determinant signs with an infinite-order relative rotation, where H^+=<lambda>.
* In that last case all three T tips are in one class C_T, the S tip count of any class is even, and the additional parity rule is j_T(C)-j_S(C) ≡ s_C/2 - t_C/3 (mod 2). The class C_T has at least four vertices. If it has no S tips, it must include an odd nonzero number of flat vertices; if it has S tips, it has at least two. If a class outside C_T contains exactly two S tips, it must include at least one flat vertex.
* Consequently in the torsion-free H^+ case c<=m-2. Proof: every class has size at least two. If C_T has zero S tips its size is at least four, contributing at least two to sum_C(|C|-2), and the four S tips elsewhere contribute at least two more (one class of four, or two classes each of size at least three). If C_T has two S tips its size is at least five, and the class with the other two contributes at least one. If C_T has all four S tips its size is at least seven, contributing at least five. Since the total deficit is 2m-2c, the bound follows in all cases.

These constraints are residual-free and apply to the refined exterior intervals, not only to old maximal-carrier leaf pairs.

## 3. An actual surface made from the three boundary annuli

For each original Jordan piece P_i take the topological annulus boundary(P_i) x [0,1]. Its lower boundary is the source copy of that piece's boundary circle, and its upper boundary the corresponding target circle transported by the actual isometry. This construction needs only the Jordan parametrizations; no geometric ruled surface, rectifiability or area-zero boundary is asserted.

In each of the two placements, glue the annulus boundary arcs on each actual internal seam to the other owner's corresponding boundary arc by point identity in that placement. Include their endpoints. The true seam system is a finite topological graph of the two crosscuts and their junctions; any curved seam is a topological arc. At an ordinary seam point two half-disk neighborhoods of annuli are glued along their boundary intervals, giving a disk. At an interior triple the three owner's half-disk neighborhoods are glued in the actual cyclic local link, also giving a disk. At an exterior junction the local owner link is a chain, giving a half-disk; at an unsplit exterior point only one owner is involved. These are exactly the local topology supplied by R2; they prove that the quotient M is a compact surface, with boundary the two exterior polygon circles. The quotient is Hausdorff, for example by the finite closed equivalence relation on the compact disjoint annuli (at most three boundary occurrences at a physical site). It is connected because the source piece adjacency along internal seams is connected.

Euler characteristic: the annuli initially have total χ=0. In one placement let q be the number of interior triples, b the total exterior port count, so b+q=4. The internal seam graph, split at true marks, has (3q+b)/2=q+2 edges (if ordinary subdivision vertices are retained, they add one edge and one merged vertex each). Identifying an edge pair decreases the edge count by one, and identifying vertices decreases the vertex count by 2q+b. Indeed each triple merges three vertices to one, and a p-port exterior site merges p+1 vertices to one. Hence the change of Euler characteristic in that placement is

    (q+2)-(2q+b)=-2.

A finite CW structure suffices: the two boundaries of each annulus may use different finite subdivisions, which extend to a finite cellulation of the annulus; there is no need to propagate the true marks along C. Perform both placement gluings, disjoint on the two levels. Then χ(M)=-4. Capping its two boundary circles with disks gives a closed connected surface Mhat with χ=-2.

Orientability: choose orientations of all annuli so that their T boundary traversal agrees with the positive piece traversal. Every T shared seam joins opposite traversals, and T adjacency is connected; any orientation of M would have to use these choices or reverse all of them. At S, the boundary traversal of an annulus has sign -det(g_i) relative to the positive traversal of its placed piece. If all original determinants agree, S seam gluings are compatible too, and M is orientable. With mixed signs, S adjacency is connected, so a shared seam joins two owners of different determinants. Their annulus boundary traversals agree rather than oppose along that seam, making the orientation inconsistent. Thus M is nonorientable exactly in the mixed case. Capping does not change orientability. By the classification/Euler formula for compact surfaces, Mhat has orientable genus 2 or nonorientable genus 4.

## 4. Embed the exterior first-return graph and bound the number of endpoint classes

Each regular return interval itinerary gives an actual strip through the annuli: for each C step use the intrinsic interval x [0,1] in that annulus; for each I step glue its end interval to the next strip across the actual seam. Choose one direction for each paired interval and a closed subinterval strictly inside it; transport this subinterval along the entire finite return itinerary. It avoids every singularity and carrier endpoint. The concatenated rectangles give an embedded band with its ends on the two paired exterior subintervals. More explicitly, each rectangle's interior is disjoint from all other such rectangles: otherwise the two point itineraries share an actual C edge, and by uniqueness of the point graph paths they are the same exterior pair and the same position on that interval (up to reversing the chosen whole path). Within one itinerary no point-state repeats, and the branch maps are one-to-one. Different selected closed subintervals avoid shared endpoint limits. Thus the m chosen bands have disjoint interiors and can be taken with disjoint end intervals.

Inside each cap disk join the band ends by disjoint radial strips to a small central disk, in their cyclic boundary order. Equivalently use a graph with the two cap centers as vertices and one edge, possibly a loop, for each exterior return band. The graph Gamma embeds in Mhat by the disjoint core paths; it is connected since some T-to-S return exists. Let N be the compact regular neighborhood obtained by the two vertex disks and these m bands. Its Euler characteristic is 2-m. Its boundary circuits are exactly the exterior endpoint classes: following a side of a band implements the endpoint identification at that end of the interval (including its actual reversal/forward bit); following the next boundary gap of a vertex disk implements the switch between two adjacent exterior intervals. Truncating the intervals to strict subintervals does not change the cyclic order or the endpoint correspondence. This gives the degree-two flag cycles of §1, so N has c boundary components.

Let e(N) be its Euler genus (twice orientable genus, or number of crosscaps). Then

    2-m=2-e(N)-c,     e(N)=m-c.

Because N embeds in Mhat, e(N)<=4. Here is a direct Euler proof. The closure of the complement of a sufficiently small regular neighborhood is a union of compact surfaces with nonempty boundary (unless the complement is empty, in which case the conclusion is immediate). If their boundary counts are b_j>=1, they sum to c and χ_j<=b_j, with equality only for a disk. Add Euler characteristics along their boundary circles:

    -2=χ(Mhat)=χ(N)+sum χ_j <= 2-m+c.

This proves m-c<=4, without an orientability assumption.

There is a sharper bound when the original signs are mixed but ALL exterior return words preserve orientation. In that case N is orientable: orient the two cap vertex disks with boundary orders T positive and S negative (reverse both if necessary). Every band reverses global endpoint order, exactly the consistency condition for orienting a rectangle along its two attaching sides. This uses the actual side correspondence of each band. Equivalently one can orient each band at one end and the opposite end matches the other vertex disk because the return determinant is +. Thus e(N) is even. If e(N)=4, the preceding Euler inequality is equality, so every complementary component is a disk. Filling disks into an orientable surface gives an orientable closed surface, contrary to Mhat being nonorientable. Therefore e(N)<=2 in this case.

We obtain the new necessary inequalities:

    c >= m-4                            (all sign patterns),
    c >= m-2,  c≡m mod 2                 (mixed, all exterior returns preserving).

In the uniform-sign case N is orientable as a subsurface of Mhat, so c≡m mod 2 also holds. The mixed all-preserving case includes the entire remaining finite-rotation family with mu outside the rational cyclotomic field: after exterior alignment all reversing linear maps send E0 directions out of E0. Hence for that family N has genus 0 or 1, and c is exactly m or m-2.

For mixed infinite-order relative rotation the earlier return theorem gives a T-to-T forward pair with reversing linear part. This is a twisted loop at the T cap, so N itself is nonorientable (an orientation of that vertex disk cannot extend consistently across the two attaching ends of this loop). By §2 there are no singleton endpoint classes and c<=m-2. Thus

    2 <= e(N)=m-c <=4

for this remaining infinite-order mixed family. This is a bounded-topology reformulation, not an exclusion of all three Euler genera.

The entire surface argument is independent of finite residual saturation or any finite curved-arc partition. The annuli are topological, and the graph uses only the finite exterior return strips. No assumption that the original dissection pieces are polygonal or that the straight return paths have uniformly bounded word length is made.

## 5. What the exterior-only restrictions do not yet prove

For illustration, an abstract exterior pairing with only I and a reflection R across the horizontal direction as linear maps can satisfy the length, endpoint holonomy and surface Euler-genus constraints while violating a known actual corner-graph capacity.

Take T vertices A,B,C in positive order with A->B horizontal, one midpoint J0,J1,J2 on each of its sides. Pair B->J1 with C->J2 forward and J1->C with J2->A forward (R swaps the other two T tangents). Take S vertices D,E,F,G positive with D->E horizontal and one split K0 on D->E, K2 on F->G, at distance 1 from D,F respectively. Pair A->J0 with D->K0 forward (I), J0->B with F->K2 reversed (R), K0->E with K2->G reversed (I), E->F with G->D reversed (I). Equal lengths are 1,1,1,1,a-1,a. There are m=6 pairs. Its two endpoint classes are J1,J2 and A,C,B,F,G,K0,J0,K2,E,D (follow the endpoint edges cyclically). Their signed angles are 2π and -2π. Thus the torsion-free holonomy congruence is satisfied and e(N)=4 is within the surface bound. The pair maps themselves exist as individual plane isometries, but this is NOT a realization by the two relative generators or by three pieces.

Indeed its big endpoint class contains all seven unsplit polygon tips. In the actual full corner graph (in this f=0 example) all paired endpoint flags stay in the same component, which would then have at least seven degree-one vertices but at most three degree-three vertices in the entire graph. The identity l=2-2 beta+d3 rules it out. See the companion synchronized-refinement file for the extension of this actual capacity to the refined endpoint graph. The example illustrates why the present exterior-only constraints, despite being strictly stronger than a bare length pairing, do not by themselves replace all geometric constraints.

No universal Half/Anchor implication or complete lower bound is claimed by these results.
