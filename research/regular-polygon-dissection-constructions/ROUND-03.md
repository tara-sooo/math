# Independent construction research — Round 03
## Multiple-motion inverse design, alternative lattices, and cyclic cutting graphs

2026-12-12 JST. Continue the independent construction branch only. The model remains exact equiareal dissection into nonempty closed Jordan disks with pairwise disjoint ambient interiors, arbitrary Euclidean isometries including reflections. Polygonal constructions must have exact covers, congruences, and Jordan boundaries. The lower-bound manuscripts are fixed mathematical inputs, not independently refereed or Lean-verified.

## 0. Results and status

**No new numerical upper bound or minimum was obtained.** The primary objective of a five-piece hexagon/dodecagon witness (or another upper improvement) remains open in this work. This round does not merely repeat the whole-gap phase grid or the old four-fan-vs-four-fan search.

New results:
1. Exact multiple-motion propagation (MFPROP), with a constructive terminal test and a nonexhaustive ownership-branching method. Unlike R02 FPROP it allows multiple competing nonlattice motions. It operates on finite regularized polygon unions and uses exact field arithmetic. Given the six R02 motions as input, it reconstructs the six pieces without prescribing any cuts, using two ownership choices; exact data comparison shows the result is the same R02 witness, not a new layout or upper bound.
2. Ten five-motion hexagon/dodecagon tuples, each with three old lattice translations and two additional motions, are rigorously excluded. Four of these pass the initial bidirectional cover but fail after forced-domain reasoning (three forced collisions and one propagated leak). No whole-gap assumption is used. The exclusions apply even to arbitrary closed Jordan pieces.
3. Actual new-motion searches: boundary-anchor set cover for (3,6), (4,6), (6,12); independent source/target dihedral conjugates of R02 motions; and changed lattice spacing/orientation/phase with two or three intact intersection pieces. All tested tuples either fail numerical checks or remain untested after solver limits. No validated low-residual upper-improving candidate.
4. Complete topology classification of cyclic **straight, simple-root, no-degree-two-internal-vertex** cut graphs with four disk faces and both distinct convex parents. In addition to the R02 forests, the only cyclic types are a central triangle with three spokes (Y) and a quadrilateral with a diagonal, two spokes attached at the other vertices (D).
5. Six exact graph-pair exclusions in the stated nonflat incidence model, three by direct true-vertex/diameter arguments and three by complete finite enumeration with integer dual certificates. The latter: (3,6) Y→F, (4,6) Y→F, (4,6) D→T. All 324 length-rank survivors in those enumerations have a certified contradiction to strictly positive edge lengths, without using numerical LP rejection as proof.
6. Sixteen actual graph-pair runs with cyclic and one-bend shapes, including different types in the two placements. 202 nonlinear least-squares starts, zero geometrically valid fitted pairs and zero residuals below 1e-8. Nine of the runs are capped, and even a completed correspondence traversal with numerical fitting is not a nonexistence proof.

| Pair | Fixed paper interval | After this round | Constructive delta |
|---|---|---|---|
|3,6|4–5|4–5|new-motion and cyclic/bent search|
|4,6|4–5|4–5|new-motion and cyclic/bent search|
|4,8|4–5|4–5|not searched specifically|
|4,12|5–6|5–6|not searched specifically|
|6,12|5–6|5–6|multi-motion inverse method, exact restricted obstructions, changed-lattice and symmetry-pool search|

No independent referee or Lean verification, and no claim of a general four- or five-piece impossibility theorem.

## 1. Fixed inputs

- [Construction R02](https://github.com/tara-sooo/math/blob/a77b8cb06881c36344b95440611851c07803360c/research/regular-polygon-dissection-constructions/ROUND-02.md), blob 8831e072c1f7b614eb662be87563cea94d8500da.
- [Bounds R08](https://github.com/tara-sooo/math/blob/46146b489a72e01c5996decc426321573fcaf404/research/regular-polygon-dissection-bounds/ROUND-08.md), blob 42e7fa0282838e5821f9b06d05dc01c6d46dcade.
- Reuse [R02 exact verifier](https://github.com/tara-sooo/math/blob/a77b8cb06881c36344b95440611851c07803360c/research/regular-polygon-dissection-constructions/verify-round02.mjs), blob 918af1e7d54bb14f3e699ddd8b21007b6d5e05f2, [exact 6-12 data](https://github.com/tara-sooo/math/blob/a77b8cb06881c36344b95440611851c07803360c/research/regular-polygon-dissection-constructions/6-12-data.json), blob c5fe992aa42bfd2a8a63be46e2fe6a3c1c0463e0, and [R02 nonfan.py](https://github.com/tara-sooo/math/blob/a77b8cb06881c36344b95440611851c07803360c/research/regular-polygon-dissection-constructions/nonfan.py), blob 801c789c5f4556705900c8bfc15738d370ce31c4, its R01 fan routines, and their necessary-condition approach.

The construction branch was initially exactly at a77b8cb06881c36344b95440611851c07803360c. R08's interval-certified paper exclusion of (6,10) leaves C15=C17 minus {(3,10),(6,10)}, including Dudeney. Neither this exclusion nor the uniqueness conjecture is needed by our constructive certificates. None of the five priority intervals changes. We do not claim that our cyclic graph constraints exhaust the exterior-return profiles of R08. R08 octagon W=2 analysis is not used as a construction realization.

All five known upper endpoints are retained as independently certified by construction R01/R02 and bounds R06 §1. No further external literature search or existing-diagram reconstruction was undertaken in this round.

## 2. Exact multiple-motion inverse construction (MFPROP)

### 2.1 Domain propagation theorem

Let S,T be convex polygon parents. Fix a candidate tuple of isometries g_i, 0≤i<k. There is no restriction on the number of distinct rotations, translations, or reflections. We do not assume that their generated group has finite orbits or that the intersection domains are disjoint.

For a set X let Reg(X)=closure(int(X)), using ambient interior. Start with the closed regular polygonal domains

    D_i = Reg(S ∩ g_i^-1(T)),       I_i = g_i(D_i).

They are necessary domains: any proposed Jordan piece E_i with motion g_i satisfies E_i⊆D_i because int(E_i) is open and lies in the intersection, and E_i=closure(int(E_i)). Degenerate zero-area allowed intersections cannot contain a Jordan disk. Maintain D_i as finite unions of closed nondegenerate polygon cells, with disjoint cell interiors within each domain. At every step I_i=g_i(D_i).

The bidirectional coverage conditions S⊆∪D_i and T⊆∪I_i are necessary. If either fails on a nonempty open set, reject the entire tuple.

Define forced source domains

    F_i = Reg(D_i \ ∪_(j≠i) D_j)
          ∪ g_i^-1 Reg(I_i \ ∪_(j≠i) I_j).

Both terms are necessary subsets of E_i. Indeed every point in the open uniquely accessible part of S must belong to E_i by exact coverage and the maintained domain bounds; E_i is closed, so it contains the closure. The same argument applies in T and can be pulled back. Consequently int(F_i)⊆int(E_i). If two distinct F_i overlap in their interiors, or their images overlap in their interiors, the tuple is impossible. This conclusion needs no assumption that the unknown Jordan boundaries have zero area.

For every i prune

    D_i' = Reg(D_i \ (∪_(j≠i) F_j ∪ g_i^-1(∪_(j≠i) g_j(F_j)))).

This is still a necessary domain for E_i: int(E_i) avoids int(F_j) and g_i^-1(int(g_j(F_j))). Since these forbidden sets are finite polygon unions of regular closed regions, their boundaries have empty interior, and the open set int(E_i) is contained in the closure of its points avoiding those closed forbidden sets. Taking closures proves E_i⊆D_i'. This proves the invariant by induction. The implementation computes the equivalent regularized set differences using convex cells, never deletes a positive-area part of a feasible piece through an unverified numerical sign.

Repeat until one of:
- **Strict leak:** a positive-area cell in the regularized uncovered region; impossible.
- **Forced collision:** positive-area intersection of two forced domains in one placement; impossible.
- **Constructed:** the necessary domains cover both parents with disjoint interiors, every domain is a nonempty Jordan polygon, and exact boundary-chain verification succeeds. Set E_i=D_i. This is a sufficient construction certificate.
- **Stable ambiguous:** no strict pruning, but ownership not determined; not a rejection.
- **Cap or arithmetic exception:** unresolved, not a rejection.
- **Non-Jordan terminal:** the full domains do not give the required Jordan pieces; report this separately, not as an unconditional general obstruction.

When both covers hold and the sum of all allowed domain areas equals the parent area, finite polygon unions have disjoint interiors: any open overlap contributes positive area. This is a test on known polygons, not a hypothesis on unknown Jordan boundary area. The exact final boundary-chain and Jordan tests are still required.

This generalizes FPROP in R02 §4 beyond a single additional motion. It accepts specified tuples of several new motions and reasons about all competing ownership domains simultaneously; it does not by itself solve a continuous symbolic search over all unknown isometries.

### 2.2 Constructive branching

If the domains stabilize ambiguously, one can make a **trial choice** of a full allowed domain D_j as the jth moving region, then remove its interior from competing source domains and its image from competing target domains, as in the pruning formula. Continue propagation and final validation. A contradiction after a trial rejects only that trial, not the original tuple. This simple branch rule is not exhaustive: a successful construction may require taking a proper part of D_j. A more general exact finite-cell search may branch on individual positive-area cells; the existence of a finite invariant refinement cannot be assumed.

The new solver is implemented in [verify-round03.mjs](verify-round03.mjs). It reuses R02's degree-four field K=Q(t), t>0, 3t^4+12t²−4=0, exact sign checks, polygon clipping, isometry verification and oriented boundary chains. New operations:
- exact convex half-plane splitting and regularized polygon subtraction, union by disjoint convex cells;
- simultaneous source and target pruning, exact intersection certificates;
- assembly of each terminal domain into a single simple boundary cycle by cancellation of directed segments. A disconnected component, pinched boundary, hole, or non-simple cycle cannot be accepted as a Jordan piece;
- final exact R01/R02 winding-number cover check in both placements.

All sign decisions used in proof certificates are exact (rational polynomial arithmetic and separated dyadic signs); approximate area numbers in the output are for reporting only. Cell cap 1200, finite iteration limits; no assumption of finite termination. Terminal polygon verification is independent of any lower bound.

### 2.3 Positive inverse test

Use the six motions from UP612 of R02 §2.3 with the same parents H and T=D+s. Pass only parent polygons and the motion tuple to the inverse solver, not the six specified piece boundaries.

Pure propagation stabilizes at iteration 3 with the four translation domains still convex and two ambiguous domains each containing 16 convex cells. Approximate areas of the two ambiguous domains are about 9.978 each (large overlaps are possible even for a feasible tuple).

Try assigning all of allowed domain 0 at iteration 3. After further propagation, choose all of domain 1 at iteration 13. The terminal domains at iteration 17 have the six respective areas

    0.716506350946..., 4.448557158515..., 4.448557158515...,
    0.716506350946..., 0.433012701892..., 0.433012701892....

The exact Jordan and boundary-chain checks succeed. Each source and target vertex set, after canonical exact field encoding, was independently compared with the corresponding R02 data and is identical. Thus this is a genuine positive test of inverse piece generation, **not a new dissection shape**. The initial motion tuple is reused from an already known construction. Starting instead with ownership choice 5 fails after one subsequent propagation step; that is a failure of the trial choice alone, consistent with the proven six-piece witness.

See [round03-exact-results.json](round03-exact-results.json), including source and target vertices, motion matrices and translations, iteration histories and failure polygons. [six-reference-greedy.svg](six-reference-greedy.svg) shows the recovered witness. The SVG is illustrative; the exact verifier, not the drawing, certifies the result.

## 3. Three translations and two nonlattice motions for (6,12)

Use R02 H,D, u,v and s=−(u+v)/2. Write f_i(x)=x−λ_i for i=0,1,2,3, with λ_i respectively 0,v,u,u+v. Use h_4,h_5 for the two known triangle isometries of R02. They are not required to move intact triangles in the present tests.

### 3.1 Four five-motion subsets

For each i omit f_i and keep the other three translations and both h_4,h_5. Run MFPROP without trial choices. All four are impossible:

| omitted translation | initial cover | exact obstruction |
|---:|---|---|
|0|fails|strict source leak|
|1|holds|forced collision after one pruning|
|2|holds|forced collision after one pruning|
|3|fails|strict source leak|

The initial source leaks are each approximately 0.0567638841 area. For omitted 1 and 2 the collision is between the two remaining nonlattice motion domains (indices 3,4 of the shortened tuple). These latter tests genuinely require simultaneous multi-motion reasoning, rather than a single exclusive point of the original tuple. No shape of either gap is retained by hypothesis.

### 3.2 Six genuinely modified tuples

Keep f_0,f_1,f_2 and replace the two triangle motions with

    g(x)=Mx+s+(1/3,1/2),
    h(x)=Mx+s−(1/3,1/2).

Take M∈{R60,R90,R(cos=4/5,sin=3/5)}, and also each of these matrices multiplied on the right by F=diag(-1,1). Thus both new motions vary and the missing original f_3 is not used. No assumption of a full-gap exchange.

| M | exact result |
|---|---|
|R60|initial strict source leak|
|R60 F|initial strict source leak|
|R90|initial strict source leak|
|R90 F|initial cover, forced collision (owners 1 and 3)|
|R(4/5,3/5)|initial cover, strict target leak after one pruning|
|R(4/5,3/5) F|initial strict source leak|

Together §§3.1–3.2 give ten strict obstructions, of which four are beyond the initial bidirectional cover. Proof certificates use positive-area polygon cells, verified exact field signs and no speculative branch. These are ten *specified tuples*, not a continuous parameter exclusion or all three-translation/two-nonlattice possibilities. The exact tests and data are in the same verifier and results file as §2.

## 4. Search with different lattice spacing, orientation and phase

To move beyond the fixed R02 triangular-gap completion, use a triangular lattice with spacing p sampled at 3.2,3.4,...,4.4. Let its basis be

    u=p(cos θ,sin θ),    v=p(cos(θ+π/3),sin(θ+π/3)),

where θ=0°,6°,12°,18°,24°. Fix H with one tip on the positive horizontal axis, and rotate D by φ=0°,3°,6°,9°,12° from the same tip convention. Phase αu+βv uses α,β∈{−0.4,−0.2,0,0.2,0.4}. These directions and periods are not the fixed R02 completion. No whole-gap condition, triangular hole requirement, or completed-tiling assumption is imposed.

For each parameter choice take the nearest two or three lattice centers to H's center, searching integer lattice indices −2,...,2. Retain the complete positive overlap polygons H∩(D+c_i), moved by −c_i. Screen for nonoverlap in both placements. Let U,V be the residual regions of H,D after the selected overlap polygons have been removed. Try to match their polygonal connected components as whole Jordan pieces, allowing rotations, translations and reflection by testing every cyclic/reversed true-vertex correspondence of equal-sized boundary vertex lists. If there are r translation pieces, at most 5−r residual components are permitted. This models arbitrary shapes of leftover regions rather than entire equilateral gaps; it is a restricted constructive recipe because the selected overlap pieces are kept intact and connected leftover components are not further subdivided.

All operations in this search are numerical (Shapely intersections, areas, component counts, distance matrices). Tolerance 1e-7 for positive overlap and 1e-8 for degenerate areas. Near-congruence would require exact subsequent verification; none was obtained.

| Stage | Count |
|---|---:|
|parameter/overlap-count tests|8,750|
|degenerate/empty overlap|466|
|numerical overlap conflicts|4,592|
|retained disjoint-overlap patterns|3,692|
|too many residual components|12|
|unequal number of residual components|5|
|comparable residual component inventories|3,675|
|matching true-vertex counts allowing correspondence|660|
|squared-distance residual below 1e-8|0|

Best attained maximum squared-distance difference among comparable finite correspondences: 5.904669642587898 (two translations, one residual component on each side, p=4.4, θ=24°, φ=12°, α=0.4, β=0). Not a close dissection candidate or lower bound. This demonstrates an actual different-spacing/direction/period attempt, but does not cover nontriangular lattices, all possible center choices, splitting residual connected components, or reallocation of overlap material. Those remain open. Code: [lattice_search.py](lattice_search.py).

## 5. Independently chosen isometries from exterior anchors

The inverse generator does not require a physical cut graph. It chooses isometries first, using exterior vertices, side midpoints, and centers as anchors. Both parents are centered regular polygons, with equal-area scales and one tip at angle zero. For each pair of anchors x,y and orthogonal matrix M (rotation angle every 15°, both determinant signs), create g(x')=Mx'+y−Mx. Deduplicate identical numerical motion parameters; discard tiny domains and candidates covering fewer than eight points of the two sampled parents. These are heuristic screens, not exact necessary conditions for all conceivable dissections.

Build a binary coverage matrix for both placements, using a barycentric radial mesh of denominator 6 (vertices included). For each tuple choose exactly k motions via MILP set cover on the finite samples. The objective initially favors larger allowed domains with randomized tie-breaking; no-good constraints exclude previously returned tuples. Time limit 2 s per MILP, relative gap 0.1; seed 303. Then apply the polygonal floating analogue of MFPROP to each returned tuple, for at most seven pruning rounds, tolerance 1e-7 and transformed coordinate precision grid 1e-9. A candidate must eventually pass independent exact verification to be a mathematical result. The finite coverage mesh alone is very weak.

| Pair | Pool | Active candidates | Source/target sample count | Tested tuples | Outcome |
|---|---:|---:|---:|---:|---|
|3,6|4,368|3,216|64/127|5|all numerical leaks after 1 or 2 pruning steps|
|4,6|5,616|4,464|85/127|5|all numerical initial leaks|
|6,12|15,600|13,296|127/253|1|initial numerical leak; next MILP time limit without tuple|

The 6,12 initial numerical uncovered area was about 0.0000865506561. This indicates only a near-cover of the two parents, not a near-dissection; propagation and Jordan constraints were not satisfied. The initial run's full candidate record was overwritten by the subsequent fine-pool run of the same output filename; the observed leakage and solver status are preserved in the summary, not an exact certificate for that specific tuple.

A modified 6,12 pool with 7.5° directions, smallest-domain representative per sample mask, minimum total domain area objective, and 3 s MILP limit generated 31,200 distinct motions and 23,048 active representatives. The solver returned no tuple before its time limit. This is unresolved, not infeasibility.

Code: [motion_pool.py](motion_pool.py), [motion_pool_fine.py](motion_pool_fine.py). The runs are approximate and time-limited; a repeat may differ. The code is not an exhaustive isometry parameter search.

### 5.1 Dihedral-conjugate pool for hexagon/dodecagon

Normalize the R02 target center back to zero. For each of the six known isometries g and independent symmetries U∈D6 of H and V∈D12 of D, form V g U^-1. The motion of one piece need not be related to that of any other by the same symmetries. These motions permit different lattice directions, translations, rotations and reflected correspondences from the original tuple. No particular three/four translations are forced.

Deduplication at the numerical parameter level produced 864 motions. A denser denominator-8 sample mesh gave 217 source and 433 target points. Select five motions with the same bidirectional finite-sample set-cover principle, now favoring small total allowed-domain area. MILP limit 1.5 s per iteration; seed 303, at most twelve tuples attempted.

Eight distinct tuples were returned and tested: seven numerical initial leaks and one after one propagation step. Initial leak areas among those seven were approximately 0.0386–0.0498; the propagated leak was about 5.1225. The next solve timed out without a new tuple. No exact exclusion of the 864-motion pool as a whole is claimed. Code: [symmetry_pool.py](symmetry_pool.py).

## 6. Cyclic cut graphs and one-bend variants

### 6.1 Exact topology inventory for a restricted straight graph class

Extend the R02 resource identity. Assume a finite planar straight-segment cut graph, every connected cut component meets the outer boundary, each root is distinct with exactly one incident cut edge, all internal vertices have degree at least three (no degree-two bends), no multiple edges or loops, and the pieces are disk faces. Straight segments with the same endpoints would coincide and count as one edge. A degree-three physical vertex can have a flat sector, but our numerical/correspondence model below additionally excludes any flat incidence.

For each connected component let r be its root count, I its internal vertex count, e its cut-edge count and β=e−I−r+1 its cycle rank. Its contribution to k−1 is j=e−I=r−1+β. Thus sum j=3 and

    sum_internal(deg−2)=r−2+2β.

For a cyclic component with j≤2 the only possibilities are (r,β)=(1,1),(2,1),(1,2). In the first two cases I≤r≤2, impossible for a simple internal cycle (boundary roots have degree one). In the third I≤3 but the internal edge count is I+1, exceeding the simple-graph maximum I(I−1)/2. Therefore a cyclic component consumes all j=3 and is the sole cut component.

Now r+β=4. For β=1,r=3, I≤3 and a cycle needs at least three vertices, so I=3, all trivalent. The internal graph is a triangle; each vertex has one spoke to a boundary root. This is type Y.

For β=2,r=2, I≤4 and e_internal=I+1 imply I≥4, hence I=4, all trivalent. The internal graph is K4 minus one edge. Its two vertices of internal degree two must each receive a root spoke. Both have to be accessible on the outer face of the internal graph, so the two bounded inner faces are triangles with a shared diagonal in a four-vertex outer cycle. This is type D.

For β=3,r=1, one piece owns the entire outer boundary except possibly the root, and by closure the whole boundary. Its image in the other convex equal-area parent contains the convex hull of the image boundary, i.e. an isometric copy of the whole source polygon. Equal area of convex parents then forces equality of the polygons, contrary to their different side counts. Thus this case is impossible. No cyclic component with r=0 is allowed by the stated model.

Combined with R02 forest classification:

| Symbol | Roots | Internal graph/branches |
|---|---:|---|
|F|4|one 4-valent center|
|T|4|two trivalent centers joined by an edge|
|M|5|Y tree and separate chord|
|C|6|three independent noncrossing chords|
|Y|3|central triangle and three spokes|
|D|2|two central triangles sharing one diagonal and two spokes|

This completes the graph inventory **only in the stated straight simple-root class**. With degree-two bends, suppression can create parallel edges or loops, so this inventory must not be asserted as a classification of all polygonal/Jordan dissections. For a first bend search, prefix B denotes insertion of one nonflat degree-two vertex on any one seam of a listed graph. This tests one-bend variants of those types, not all possible one-bend graphs.

### 6.2 True vertex counts and three immediate exclusions

When all piece incidences at roots, internal branches and bends are true nonflat vertices, let t be the number of roots that are original parent tips, n the number of parent sides. The total across the four piece boundaries is

    n−t+2r+sum_internal deg.

Thus F,T,M,C,Y,D give respectively n+12−t, n+14−t, n+13−t, n+12−t, n+15−t, n+16−t. An inserted nonflat bend adds two vertices.

Normalize the hexagon side to 1. Each triangle side of length √6>2 must contain an open root or one piece would contain its two endpoints. A square piece cannot contain opposite tips because its diagonal is >2.

Consequences:
- (3,6) Y→D: the source Y has r=3 and all roots on open sides, t=0, vertex total 18. Target D has at least 6+16−2=20. Contradiction.
- (4,6) D→Y: source D has two true triangular central pieces. Target Y has only one triangular face (all three outer faces have at least four vertices). Contradiction.
- (4,6) BY→F: source BY total 4+15−t+2≥18, target F total 6+12−t'≤18. Equality forces source t=3 and target t'=0. Three split square tips include a boundary arc between roots passing through the fourth tip, with opposite square endpoints; its owner cannot fit the hexagon. Contradiction.

These arguments assume nonflat incidences as stated. They do not exclude a graph-pair topology after allowing collapsed true vertices or additional bends.

### 6.3 Exact finite positive-length exclusion (three further graph pairs)

Generate root slots alternating original tips and open sides, with repetitions allowed for distinct roots on one open side, quotienting parent cyclic rotations. For Y, three root-to-central-triangle spokes are in cyclic order. For D, two roots attach to the two nondiagnonal vertices of the four-cycle. Enumerate forest templates as in R02. Insert one bend on each seam in turn for B variants. Generate the four boundary cycles. Actual embeddings, convexity and orientation are checked later, not assumed from combinatorial generation.

Match pieces by vertex counts and every cyclic/reversed cyclic true-vertex correspondence. The following necessary conditions are exact:
- Diameter filters as above. A matched pair of distinct original source tips cannot correspond to two original hexagon tips: triangle squared tip distance 6>4, or square squared tip distance a² or 2a² irrational, whereas hexagon squared tip distances are 1,3,4.
- Unsplit corner angles must agree; a positive split incidence is strictly less than its physical angle sum. Identify corresponding angle incidences and impose physical sums, first by component balance, then exact integer network flow. This allows reflex angles. Use scale N=2E+1 (E the number of matched angle incidences) with integer bounds 1 to 360N−1, by integral bipartite flow and the R01 averaging argument. Even permitting a 180° solution to this relaxed angle system is safe for exclusion.
- Identify corresponding edge lengths including common seams. Each original side gives a row of a nonnegative integer matrix M. If a is the source side and hexagon side is 1, all columns represent strictly positive edge lengths ℓ, and
      M ℓ = a b_S + b_H,
  where b_S,b_H are the source/target row indicators. a is irrational (√6 or √(3√3/2)), so exact Fraction elimination must give compatibility separately for b_S,b_H.

New final filter: a row vector y with entries in {-1,0,1} satisfying

    y^T M ≥ 0 (entrywise),
    a y^T b_S + y^T b_H < 0,

or with the last expression zero and at least one strictly positive coefficient in y^T M, contradicts all strictly positive ℓ. This is a direct multiplication of the length equations; no numerical LP, numerical rank or interval tolerance is part of the certificate. For q a+r with integers q,r, decide the sign exactly by comparing the positive source scale to the rational -r/q: a²=6 for triangle, a⁴=27/4 for square. The sign algorithm handles q=0 and both signs of q.

For the following three complete graph-pair classes, first numerical LP suggested exclusions. Then an independent exact ternary-ray enumeration actually found a certificate for **every** length-rank survivor. The final verifier does not run floating LP.

| Pair/type | Locally admitted correspondences | Exact angle-flow survivors | Exact rank survivors | Certified nonpositive/inconsistent lengths | Distinct matrices |
|---|---:|---:|---:|---:|---:|
|3,6 Y→F|7,776|1,896|168|168|144|
|4,6 Y→F|19,584|1,164|12|12|12|
|4,6 D→T|5,184|608|144|144|128|

All 324 survivors are certified. For each case enumerate ternary rays of length n+6 (at most 3^10), filter by exact sign of the right-hand side, check nonnegative integer products and the strict/zero condition, then independently check each accepted certificate with scalar integer/Fraction arithmetic. NumPy int64 multiplication here has small bounded entries and no overflow; SciPy maximum flow uses bounded integer capacities. Found respectively 43,9,16 distinct selected ternary rays. Exact code: [verify_cycle.py](verify_cycle.py), importing graph enumeration and rational/angle routines from [cycle_search.py](cycle_search.py). Run the verifier to regenerate individual selected rays and counts. The actual complete exact run was performed in this session and is summarized in [round03-search-summary.json](round03-search-summary.json).

The exclusions are finite straight, simple-root, nonflat model results. They do not cover arbitrary Jordan dissections, arbitrary added cuts, bends, flat occurrences or coincident roots. They do not assume any paper lower bound or uniqueness conjecture.

### 6.4 Actual cyclic and bent numerical search

For other models passing the same exact local/angle/rank filters, apply numerical positive-length LP (lengths at most 2), then quadratic squared-distance equations of corresponding vertex positions with analytic Jacobian, two starts per model, seed 303, 80 function evaluations per start. Center coordinates and side fractions are affine unknowns; no convexity restriction imposed. Geometric post-check: centers strictly inside parents, ordered side fractions, nonzero turns, simple positively oriented polygons, exact-cover approximation by union and area sum. This is unconstrained least squares followed by validity checks. No geometric impossibility is inferred from the optimizer's failure.

The search stops at 30 accepted LP models or before processing local candidate number 20,001. Complete=true refers to reaching the end of the specified discrete correspondence traversal, not a continuous global solve.

| Pair/type | Local candidates counted | Rank survivors | LP survivors | Starts | Discrete traversal |
|---|---:|---:|---:|---:|---|
|3,6 Y→F|7776|168|0|0|complete; exact exclusion above|
|3,6 Y→T|20001|53|6|12|capped|
|3,6 Y→M|20001|291|0|0|capped|
|3,6 Y→C|20001|742|0|0|capped|
|3,6 Y→Y|797|30|30|60|capped|
|3,6 Y→D|0|0|0|0|complete; vertex counts|
|3,6 Y→BF|20001|0|0|0|capped|
|3,6 Y→BT|20001|12|12|24|capped|
|4,6 Y→F|19584|12|0|0|complete; exact exclusion above|
|4,6 Y→T|20001|25|5|10|capped|
|4,6 Y→Y|1962|30|30|60|capped|
|4,6 D→T|5184|144|0|0|complete; exact exclusion above|
|4,6 D→Y|0|0|0|0|complete; vertex counts|
|4,6 D→D|9216|16|16|32|complete discrete, numerical fits only|
|4,6 BY→F|0|0|0|0|complete; vertex/diameter|
|4,6 Y→BF|20001|15|2|4|capped|

All 202 starts failed to yield a valid fitted pair; none had maximum absolute normalized residual below 1e-8 even before geometric post-validation. In particular D→D remains open despite complete discrete traversal. All measured numbers and explicit caps are preserved; no low-residual configuration was available for algebraic recovery. The angle/length routines are adapted from R01/R02 with new graph templates, not a repetition of their previous fan/forest search.

## 7. Reproducibility, verification boundary, and next constructive routes

Run from this research directory:
- `node verify-round03.mjs` (add `--write` to regenerate exact data and SVG). Exact field/geometry core executed during this session.
- `OPENBLAS_NUM_THREADS=1 python verify_cycle.py`. Exact ternary certificates were actually rerun; it regenerates cycle-exact-results.json.
- `OPENBLAS_NUM_THREADS=1 python cycle_search.py 3 Y:F Y:T Y:M Y:C Y:Y Y:D Y:BF Y:BT`.
- `OPENBLAS_NUM_THREADS=1 python cycle_search.py 4 Y:F Y:T Y:Y D:T D:Y D:D BY:F Y:BF`.
- `python lattice_search.py`.
- `OPENBLAS_NUM_THREADS=1 python motion_pool.py 3 6 4 5`, likewise `4 6 4 5` and `6 12 5 5`; then `python motion_pool_fine.py 6 12 5 4`.
- `OPENBLAS_NUM_THREADS=1 python symmetry_pool.py`.

Python runs used NumPy, SciPy 1.17.0, Shapely 2.1.2. Source files were copied to GitHub and their remote blob IDs matched the locally executed files after normalization of scratch output paths (and removal of an unreachable expression in symmetry_pool.py). Numerical solver time limits and library behavior can affect repeated numerical counts. The exact code's outcomes are separated from these exploratory computations. The summary file preserves actual measured counts and the initial 6,12 small numerical leak, not every numerical candidate's full coordinates. All exact motion tuples, recovered coordinates, and failure polygons are preserved in the exact JSON. Note that base and fine motion-pool runs write the same output filename for a pair; preserve separate copies when rerunning.

The next construction work should not revisit R02's fixed whole-gap phase grid. Most promising unclosed routes are:
- Search continuous, genuinely different three-or-fewer-translation and two-or-more-nonlattice motion sets with bidirectional domain constraints, rather than maximizing coverage on a coarse mesh alone. Use the exact MFPROP terminal test, and branch on selected cells only when a finite refinement is justified. The positive six-piece test proves the inverse algorithm can generate pieces; it does not yet show a five-piece solution.
- Split and reassign residual components while changing lattice period and direction, or use a nontriangular lattice. §4 retained whole overlap polygons and did not explore those further degrees of freedom.
- Improve cyclic/bent coordinate fitting by choosing feasible embeddings before optimization; add bends allowing multiedge/loop topologies, and allow flat sectors explicitly. The graph-pair exclusions in §6 can prune these *restricted* models but cannot be carried over to the enlarged class without proof.
- The square/octagon R08 residual profiles, square/dodecagon five-motion designs, and other C15 candidates remain available but were not specifically searched here.

This round adds only construction-research files on its independent branch. No changes or merges to bounds, Dudeney, equivalence or formalization branches, and no Context writeback. No new upper bound or minimum is asserted.
