# Triangle–hexagon: the whole true-vertex-anchor stratum is impossible

**Scope.** Let a regular triangle and regular hexagon have equal area. Use three arbitrary plane isometries, each allowed to reverse orientation. Suppose the three triangle vertices have legal images at true hexagon vertices (not necessarily distinct). The original three edges of the transport graph admit no fractional allocation of the two area measures. More precisely there is an open violation of Hall of rank at most three. The angle parameters are continuous: there is no crystallographic or discrete linear-part hypothesis. This is a proper pose stratum. In particular the result does not assume or prove that a triangle vertex must map to a hexagon vertex in the original problem.

The finite verification is in [the integer interval checker](triangle_hexagon_vertex_anchors_all_angles.py), immutable source commit `b6566057738ef4baa59e6452bc41e7a3052a394a`. It uses Python and NumPy integers. Nothing here infers measurable existence from a finite positive Hall test: every terminal test is a strict *negative* certificate for an entire parameter box. The earlier cyclotomic probe involved only discrete linear parts and is not needed here.

## 1. Reduction to 72 closed parameter boxes

Identify the plane with the complex numbers. The triangle S has vertices v_i=(1+i)ω^i for ω=exp(2πi/3), i=0,1,2. (Here the i in 1+i is the imaginary unit.) The hexagon T has vertices u_j=exp(πij/3). Both areas are 3√3/2. Triangle edges have length √6; its altitude is 3/√2; the hexagon diameter is 2.

In any candidate with the correct area marginals the closed masks cover the two hosts (a missed point of a convex host forces a missed relative neighborhood of positive area). No one map can have two triangle vertices in its inverse hexagon mask. Thus there is exactly one map for each vertex; all other masks miss a sufficiently small neighborhood of that vertex. Its full 60-degree tip cone is mandatory, not simply a nonempty legal sector.

Assume the three anchors f_i(v_i) are u_{j_i}. The inward radial bisects both the source 60-degree cone and target 120-degree cone. Their bisector mismatch t_i must belong to [-π/6,π/6]. Set C_+(z)=z, C_-(z)=conj(z). With σ_i=±, each map is
`
f_i(z)=u_j + A_i C_{σ_i}(z-v_i),
A_i=exp(i t_i) u_j conj(C_{σ_i}(v_i/√2)).
`
All of O(2) is retained. If all three anchors coincide, two compulsory open 60-degree sectors overlap in a target sector of angle 120 degrees: an open two-to-one violation. If exactly two anchors coincide, either an identical violation exists or their closed sectors partition that full 120-degree sector. In the latter case the tilts are -π/6,+π/6 in one of the two orders.

The triangle symmetries realize every permutation of its vertices. Hexagon rotations/reflections and those relabelings reduce distinct anchor triples to (0,2,4),(0,1,3),(0,1,2), corresponding to the three circular-gap partitions of 6 into three positive integers. For a repeated anchor use (0,0,1),(0,0,2),(0,0,3). All eight choices of determinant signs are tested for each family. Including the two orders of endpoint tilts in repeat families gives 72 root boxes in total.

Write s=tan(t/2). Its endpoints are ±(2-√3), with 0.26794<2-√3<0.26796<0.268; these comparisons follow by squaring positive rationals. The closed start boxes enclose the exact ranges, including the two forced endpoint boxes. Bisections always include the middle point on both sides.

## 2. What each leaf proves

The two copies of the plane are tagged. A map from S to T is f_i and on the opposite tag it is f_i inverse; an edge is allowed only if both physical endpoints lie in the closed hosts. Strict membership/absence in the predicates below means membership in the open interior/exterior of the indicated polygon.

1. **Missing hexagon direction.** A hexagon vertex missed by all inverse shapes gives a missed positive-area neighborhood. At a vertex reached as the tip of exactly one prescribed tip map, it suffices that the other maps miss it strictly: the sole remaining 60-degree source cone cannot cover a target 120-degree corner neighborhood. In the common-apex case the latter test is applied only to vertices of multiplicity one.
2. **Uncovered interior.** An interior test point whose three images are strictly outside the other tag gives an open neighborhood with no legal image.
3. **Two forced preimages at one root.** From an interior root z, two distinct labels reach interior nodes. At each of those opposite nodes both other return labels strictly miss the root host. Thus these two nodes are different (if they coincided, both inverse labels at each node could reach z). Small disjoint equal-radius disks about those opposite nodes must both go into a single disk about z. The test is used in both tag orders.
4. **Fork (three to two).** At a source z, exactly two labels i,j are available with target images w_i,w_j in the hexagon interior; the third image is strictly outside. Find an additional source z_i=f_a inverse(w_i) and z_j=f_b inverse(w_j) in the triangle interior, each forced to its displayed target (both other images strictly outside). The three source centers are certified pairwise distinct and so are the two target centers. Shrink equal-radius disks preserving all strict inequalities and disjointness on both sides. Three source disks then have total image available in just two target disks. This is an open Hall violation even for arbitrary nonnegative fractional densities.

No finite-area conclusion is drawn from the isolated vertex or the individual test points without the indicated neighborhood argument.

## 3. Reproducing and checking the bounded integer arithmetic

Run `python triangle_hexagon_vertex_anchors_all_angles.py`; NumPy is used only to batch ordinary bounded integer and Boolean operations. Coordinates are in units 1/B, B=2^22. All certifications use strict comparisons. For clarity the following bounds are generous; all tolerances quoted as integers are in the scaled units.

- `rt(k)` is floor(B√k) by integer square root. Rounding a complex product down in both components costs <2 Euclidean units. For the true hexagon vertices the stored error is <2 units; the stored multiplier ω has error <2. The stored triangle vertices are obtained by at most two rounded rotations, giving Euclidean error <10 (each step increases the bound by at most 2√2+2). Their normalized vectors v/√2 and their negatives have Euclidean error <12 after division by the truncated square root and component flooring. The hexagon normals have error <2, both apothems error <2.
- At the center of a box [l/B,h/B], `mat` uses n=l+h, d=2B. The unit rotation is exactly ((d²−n²)+2ind)/(d²+n²), rounded to <2 Euclidean units. Two rounded complex products (hexagon unit, normalized triangle unit, center rotation) have total Euclidean multiplier error <40 units. The same applies to the adjoint for the inverse map, whether reflected or direct.
- An input grid point is designated to be its actual stored dyadic location. The other starts, namely actual target vertices, differ from their stored locations by <2 units. The starting points have norm <2.13. A stored move or inverse changes the bound on the norm from M to at most (1+40/B)M+2.42. Compositions used in a test have at most three edges; every tested point has norm <10, and each input before its last move has distance <9 to its stored anchor. Thus at fixed center parameter, applying the nominal map to a stored input versus the true map at the same location costs <400 units: multiplier error at most 40×9, anchor errors <12 and <12, and component flooring <2. At each stored point the discrepancy between `gap` and the true signed minimum of the supporting unit-normal half-plane slacks is <160 units (normal error <12 times norm <10, plus truncations). The true minimum is 1-Lipschitz.
- The exact multiplier as a function of s has derivative norm 2/(1+s²)≤2. Between box center and any parameter in the box the multiplier varies by at most (h−l)/B. Applied at an input whose stored value is z and stored anchor a, its change is bounded by that factor times (||z−a||₁+12/B). An actual isometry carries prior Euclidean error forward with no amplification. Consequently adding
  `floor((h-l)*(abs(z_x-a_x)+abs(z_y-a_y)+700)/B)+700`
  in scaled units contains the prior error plus geometric variation plus fixed-center map error, leaving more than 160 units of spare at the final step for `gap` (even allowing the <2-unit starting-vertex error). This is `rad`. The strict tests for `gap > radius` and `gap < -radius` therefore certify signs on the full box. `apart` uses a strict sup-norm separation greater than the two radii plus tolerance, so distinctness is rigorous too. Roots are first checked inside with tolerance 700.
- The largest Cayley products are pure arbitrary-precision Python integers. The batched signed int64 paths operate on point coordinates of norm <10B, unit coefficients <2B, widths <B, and squared-coordinate-sized products bounded well below 100B² < 2^63. All signs, stops and splits are integer operations; no outward floating-point rounding assumption or external solver result is needed.

Interior probes are the displayed fixed denominator-24 grid; ten additional fixed fork centers are listed in the code. Their sufficiency is precisely the exhaustiveness of the search, not a covering assumption about a sampling mesh. The following are counts of **parameter boxes**, not counts of actual placements:

|anchor indices|internal splits|vertex|uncovered|two-to-one|fork|height|
|---|---:|---:|---:|---:|---:|---:|
|0,2,4|15314|393|4407|10522|0|24|
|0,1,3|3905|928|1036|1949|0|17|
|0,1,2|1909|988|212|717|0|15|
|0,0,1|107|0|55|59|9|8|
|0,0,2|75|0|32|58|1|4|
|0,0,3|58|0|32|42|0|3|
|total|21368|2309|5774|13347|10|24|

Every one of the 72 exhaustive root boxes is exhausted with no unresolved leaf. 21440 terminal boxes = 21368 splits + 72 roots. This completes the claimed exclusion.

## 4. A uniform geometric consequence

If any equal-area triangle/hexagon poses admit a three-map fractional allocation in the above normalization, there is δ>0, depending only on these fixed hosts, such that **some** triangle vertex's unique legal image is at distance at least δ from *every* hexagon vertex. To see this, suppose otherwise and choose a sequence with all three distances tending to zero. Relabel by the three source vertices. Orthogonal parts and offsets are precompact since each map sends its own fixed vertex into the compact hexagon. A subsequence converges to three isometries having true-vertex anchors, repetitions allowed. The source submeasures 0≤μ_i≤Lebesgue restricted to S have a weakly convergent subsequence. The source sum is unchanged and, by uniform convergence of the maps on S, their pushforwards still sum to the target area measure in the limit. This contradicts the exclusion. No explicit numerical δ is asserted; a single anchored tip, or tips on the relative interiors of target sides, are not prohibited by this argument.
