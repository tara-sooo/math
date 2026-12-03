# Route A — round 9: finite area certificate, exact clipping, and octagon exclusions

2026-12-03 JST. Continue research/dudeney-reflections-a. Independent paper proofs and executed exact finite checks; no new Lean kernel declarations.

## 0. Input ledger and scope

Read round-09-synthesis.md at 70423eaaabb17b2c079ed7130dd734b273c4b918, tara-sooo/math; actual relevant round-8 inputs: A eb656eeba712df0ca7531a84db3249a3af8a735f route-a-round-08.md (A34–39); B e52d4cbe398172cd39a517f666513ec5ac8a2f97 B/round-08/geometry-bridge.md and README.md (B8.1–3/6); C b6e224c9dc60756adab08779593ae9e978527b02 C-round-08.md (C44); D 91acb5b4b18a9c0aabe5fc48c0c93f3cc20a0b50 D-round-08.md (D46); E c68bcdeac7ffe70f4dddb7c6941feaaf508e6726 E/AreaBridge.lean and E/GeometryIncidence.lean; F 74719ae4ee269e77ba1104f58b299e8bbda3460a F-round8.md (F25). Paths relative to research/dudeney-reflections/. A29/A32 at 13caea1edbe105ea0880469def671216c72e154d route-a-round-07.md, A24/A25 at d3d7692a8df7eeca4dc578bfd78153637173f043 route-a-round-06.md. S9 records E's unified ResourceData bound and 102 standard-axiom reports, strict lint failure; this is input status, not a new CI observation. B8's 19 octagon profiles are its necessary inventory count, not physical realizations. No independent replay of its whole generator. C44/D46 need audit per S9 and are NOT premises for new exclusions. F28.2 motion theorem also unnecessary. No external complete proof, Kish theorem, source import or novelty claim.

Domain: finite unions of closed triangles, regular closed, connected interiors and complements, disjoint interiors and exact covers, isometry equivalences including reflections. Retain nonempty pieces (A34 handles empty indices if permitted). Geometry is for this explicit model and E's local definitions, not a new literal import of upstream OMA. Earlier upstream fetch 429; no blind repeat. Actual local command -v lean/lake returned no executables. No new Lean source/CI edits, E remains implementation owner. No bulk checkout. Companion exact checker route-a-round-09-check.js at 551c6c86a1d1a4510aed3fe6765ad8073ccb0fbc, blob 00924a34d1dea4ef168d1182e4f2d7132ee2a122, exact readback; verify function executed in JS runtime. Reproduce with node. The proofs below do not rely on numerical optimization or finite physical shape enumeration.

## A40. G9d: missing regularHull volume > 2 premise via rational rectangles, without fan area or disk-volume formula

**Theorem.** For n>=5, K=conv{v_i : 0<=i<n}, v_i=(cos(2pi*i/n),sin(2pi*i/n)), has area >=12828/6400>2. In fact K contains the closed disk of squared radius 13/20. For E's actual regularHull n this supplies the missing premise ENNReal.ofReal 2 < volume (regularHull n) of regular_dissection_no_opposite. It is only a LOWER bound, not the exact fan area. It avoids a new triangle-volume theorem and any assumption of a pinned disk-volume API. Reuse checked E rectangle_volume, isometry_volume_image and volume_union_of_disjoint_interiors.

### A40.1. Uniform inner disk
Let c=cos(pi/5)>0. Since 3pi/5=pi-2pi/5, double/triple-angle identities give
    4c^3-3c=-(2c^2-1),  (c+1)(4c^2-2c-1)=0.
Thus c=(1+sqrt(5))/4 and c^2=(3+sqrt(5))/8>13/20, since sqrt(5)>11/5 (square comparison). For n>=5, 0<pi/n<=pi/5, so cos(pi/n)>=c>sqrt(13/20). Exact, no approximate trig constants.

For every unit u there exists i with u dot v_i>=cos(pi/n). Write u=(cos(theta),sin(theta)), theta in [0,2pi); choose j=floor(n*theta/(2pi)+1/2), i=j mod n. Difference from 2pi*j/n in absolute value <=pi/n. Periodicity, evenness and monotonicity of cos prove assertion. Polar representation can be proved by arccos of the first coordinate and sign of second; no claim of a specific unverified Mathlib API.

Compact convex support lemma: if nonempty compact convex K has for every unit u a point y in K with u dot y>=r, r>=0, then closedBall(0,r) subset K. Otherwise choose x in disk outside K and a nearest p in K by compactness. Minimality at p+t(y-p) for 0<=t<=1 gives
    -2t(x-p) dot (y-p)+t^2||y-p||^2>=0.
A sufficiently small positive t forces (x-p) dot(y-p)<=0. For u=(x-p)/||x-p||, all y in K satisfy u dot y<=u dot p<u dot x<=||x||<=r, contradiction. Strict inequality uses x!=p. Compactness of finite convex hull follows as continuous image of compact simplex of nonnegative coefficient vectors summing1. This support lemma does not need full dimensionality; useful in finite-dimensional real inner-product space generally. Apply to regularHull n with r=sqrt(13/20). No fan-area computation needed. A37.3 fan remains relevant for exact area and eventual feasible witness.

### A40.2. Exact rectangle certificate
N=80, list h_i for i=1,...,64:
    64,64,64,64,64,64,64,64,63,63,63,63,63,62,62,62,62,
    61,61,61,60,60,60,59,59,59,58,58,57,57,56,56,55,54,
    54,53,52,52,51,50,49,48,48,47,46,45,44,43,41,40,39,
    38,36,35,33,32,30,28,26,23,20,17,13,8.
These are floor(sqrt(4160-i^2)), but implementation can use the explicit list without square roots/floor. h_i>0, i^2+h_i^2<=4160=(13/20)*80^2, sum h_i=3207 (actual checked integers). Define 128 rectangles
    R_i^+=[(i-1)/80,i/80] × [-h_i/80,h_i/80],
    R_i^-=[-i/80,-(i-1)/80] × [-h_i/80,h_i/80].
Every point has x^2+y^2<=4160/6400=13/20 and lies in K. Distinct interiors disjoint (open x intervals disjoint); boundaries can touch. Each rectangle translated E rectangle of width1/80 and height2h_i/80; measure ofReal(2h_i/6400) by checked rectangle_volume and isometry_volume_image. Difference from interior null by checked finite_convex_union_null singleton convex case (or convex frontier null). E volume_union_of_disjoint_interiors and null equality volume(rectangle)=volume(interior rectangle) yield volume union=ofReal(4*3207/6400). Measure monotonicity yields volume K>=ofReal(12828/6400)>ofReal 2. Exact rational certificate, not quadrature approximation. No claim rectangles cover K.

### A40.3. Minimal implementation interface
Actual E/AreaBridge.lean at pin has regularVertex, regularHull, point2, rectangle, regularVertex_norm, regularHull_in_unit_disk, regularHull_dist_le, image_no_opposite, regular_dissection_no_opposite. The last uses actual covers, polygonal_dissection_volume and square_volume to deduce equal-area square side squared>2 from the missing hull volume hypothesis. Thus no other new metric premise once A40 implemented. Proposed named declarations (specifications, not checked syntax):
- cos_pi_five_sq_gt: 13/20<cos(pi/5)^2 by factorization and positivity. Monotone cos extends to n>=5.
- regularVertex_support: for each unit u exists i : Fin n, dot(u,regularVertex n i)>=cos(pi/n), nearest grid proof.
- closedBall_subset_of_support: compact nonempty convex K with support >=r for every unit u implies disk inclusion; minimizing proof above.
- regularHull_contains_inner_disk: combine previous, finite hull compactness.
- rectangle_certificate_in_disk: explicit h list length64, integer inequalities/sum; index Fin 64 × Bool, translate E rectangles. Coordinate squared norm formula already used in regularVertex_norm; interior subset of open x interval follows by ball crossing at boundary. No assumption of disjoint CLOSED sets.
- regularHull_volume_gt_two: measure_mono and already checked area/additivity facts, exact rational arithmetic.
For certificate use kernel reduction, norm_num or decide, not unreviewed native_decide axiom. Only integer arithmetic executed here; real-plane and measure assembly paper. This removes the need for exact fan volume before per-dissection lower bound. Feasible set nonempty is still a separate G5 proof (A37 construction, not kernel checked). No claim of compiling A40.

## A41. G9b: actual clipping and dual reachability primitives for B8/F25 finite mesh

S9 chooses B8/F25 finite convex-cell parity/cycle-space route over general Jordan theorem. A34 removes degenerate triangles, A35 independent parity separation remains alternative. The following explicit analytic induction provides exact geometric inputs rather than assuming Euler. E GeometryIncidence actual checked fiber_sum, incidence_angle_balance, corner_graph_rank, incidence_cycle_identity, corner_free_cycle and arc_incidence_packing can be reused once extraction is implemented.

### A41.1. Convex cells and clipping
Maintain a compact full-dimensional convex cell C with finite cyclic list of distinct boundary marks, consecutive nonzero segments whose union is boundary(C); collinear marks allowed. Also finite closed affine halfplane description. Start target convex polygon (A37.3 supporting chord proof) or bounding rectangle with target support lines added. Mesh edges meet only at common endpoints, consistent shared edge lists on adjacent cells.

For nonconstant affine form L, zero line Z, H±={±L>=0}, on [a,b] we have L((1-t)a+tb)=(1-t)L(a)+tL(b).
- Both strict same sign: no intersection.
- Both zero: whole edge in Z, no new mark.
- Exactly one zero: reuse that endpoint.
- Opposite strict signs: unique interior crossing t=L(a)/(L(a)-L(b)) in (0,1). Insert in both incident cell lists (or one exterior list).
These exhaust cases without dividing by zero. Distinct new interior points of different old edges cannot coincide (embedding invariant); coincident vertex hits use one physical point.

If Z meets int C, C∩Z is compact nondegenerate interval by convexity, compactness and interior ball. Endpoints u,v lie in boundary C, and open chord lies in int C: combine an interior ball at a point on Z with either endpoint using positive weights; covers the open chord. Hence u,v are only boundary intersections and Z contains no full boundary edge. They are already marks after edge splitting. Two boundary arcs between them have constant opposite strict signs (connected, no zero except endpoints; both signs attained by extending a short transverse segment inside convex C until boundary). C±=C∩H± compact convex with nonempty interiors, interior exactly int C∩{±L>0} by interior of finite intersections and halfplane interior. Each is regular closed: approach any point by convex combination with interior point and its ball. Boundary consists exactly of old closed arc of its sign plus [u,v]: old boundary points in cell cannot become interior; interior points on Z have both signs nearby; all other points interior. Cyclic mark list is old arc plus closing chord, old halfplane list plus one inequality. Cells cover C with disjoint interiors. Chord interior in old cell interior, hence disjoint from old mesh edges and new chords of other old cells. Chords can share endpoint, not interior.

If Z misses int C, C lies in one closed halfplane: otherwise density of int C (regular closure of convex full-dimensional C) gives two strict opposite sign interior points, their segment contains interior zero. No split, even if tangent to vertex, coincident with boundary edge, or disjoint. Reuse existing marks. This covers concurrent intersections, parallel and repeated lines, collinear subdivisions, and tangent/zero-area cuts.

Induction: first mark strict crossings on old edges (+1V,+1E each, preserve cell count). Then split each old cell whose interior meets Z (+1E,+1cell each, no vertex). Each operation maintains embedding, shared incidence lists and primal connectivity (subdivision preserves connectivity, chord joins existing endpoints). Start V=E, cells1, giving E+1=V+cells by finite induction, not assumed planar Euler. Dual connectivity of all cells+exterior preserved: split cell yields two adjacent cells, each old neighbor retains some positive-length shared edge with at least one child. Optional interior fan triangulation: add one interior point, join to each of m boundary marks, gives m positive triangles, +1V,+mE,+(m-1)cells, since convexity/ray intersection covers old cell. Can omit fan when parity basis works directly on convex polygon cells (F25). Exact constructors: splitMarkedEdge, properCellChord, clipCell, refineByLine, refineAll. These are proposed theorem interfaces with explicit geometric inputs, not checked Lean code.

### A41.2. Generic polygonal paths give BOTH induced dual connectivities
Use all nondegenerate input triangle support lines and target lines; open final cells are strict sign classes. Triangle membership constant there; cover/disjoint interiors imply unique owner. Regular closure/density off finitely many lines give owner exactly union of closures of its cells (A34/B8). Genuine cut edges are precisely different adjacent labels, including exterior, not all input triangle edges.

For connected open O, polygonal reachability from a point relatively clopen by small convex balls, so all O reachable (A35.2). Endpoints chosen in open cells off all mesh support lines. Compact polygonal path in O has positive clearance from closed complement (arbitrary positive if complement empty). Insert at least one intermediate point if none. Perturb every intermediate vertex by <epsilon smaller than clearance. Convex combination estimate ensures segments stay within epsilon of corresponding original segments, hence in O. Successively choose each vertex in small open ball avoiding finitely many lines: all mesh supporting lines; all lines through previously chosen vertex and mesh vertex; for last intermediate vertex also all lines through final endpoint and mesh vertex. Finite lines have empty interior; thus such choices exist. Both endpoints off mesh lines, no path segment hits mesh vertex or runs along mesh edge. Every crossing transverse in open edge; finite crossings. No perturbation of actual piece geometry or input lines. A direct segment with inserted midpoint handled too. In target-only mesh use actual target boundary lines; for complement route stop at first exit to exterior (or enclosing rectangle).

Take O=int P_i, endpoints in any two owned open cells. No other owner interior can be entered, yielding dual path in i cells. Take O=R² minus P_i, connected open, initial nonowner cell, final outside bounding rectangle/target. No i cells entered; each nonowner cell reaches exterior through nonowner dual cells. These derive BOTH B8/F25 parity support hypotheses from actual topology. Adjacency requires shared positive interval, never just point contact.

### A41.3. Local order, angular rows and bridge
Incident nonzero ray directions at a mesh vertex distinct by embedding. Sort arguments in fixed half-open 2pi range. Small disk avoiding nonincident edges/lines shows successive open wedges each in one incident cell, positive angles sum2pi including exterior. Convex cell angles <=pi (straight mark pi allowed). A34 homogeneous signs give exact local membership. B8/F25 minimal boundary mask proof using both induced dual reachabilities gives one simple cycle per owner; at boundary vertex exactly two transitions between owner/nonowner in circular labels, hence one contiguous occupied sector. No transition means full or empty, no corner. Merge adjacent same label wedges; remove artificial interfaces and true straight angle pi occurrences. Target corner available angle (n-2)pi/n follows from consecutive side normals rotating 2pi/n (A37.3 supports); open-side pi, interior2pi. At most one sector >=pi at interior d>=3. Thus actual local rows:
    trueDegree + targetCornerIndicator + noncornerRootIndicator + flatIndicator = resource+2,
    sum(1-alpha/pi)=resource+(2/n_X)*targetCornerIndicator.
Isometries match actual true material corners; physical vertex tag + point and corner occurrence owner+point retain parallel edges. B8/F25 parity graph Euler G9a and G9c constructor still to be kernel implemented by E; A41 supplies geometric inputs and induction with all degeneracies. No checked theorem invented. No need to also formalize A35's Jordan parity in this route.

## A42. Octagon: ALL flat-free three-piece candidates excluded

**Theorem.** No actual common three-piece octagon-square dissection has zero interior flat sectors. Arbitrarily many ordinary bends/reflex corners and arbitrary isometries allowed. This covers seven prior B8.6 flat-free inventories, not seven physical configurations. No motion group assumptions or external theorem.

Normalize S side1, P regular area-one octagon side l with l²=1/[2(1+sqrt(2))], so 0<l<1/2 (side-one area2 cot(pi/8)). R=4. A32 components A=(4,0;1,2), B=(2,1;1,1), C=(0,2;1,0), L=(4,2;2,2), H=(2,3;2,1), (t,s;p,q). Every exceptional component tree, arbitrary pure ordinary cycles retained. A32.1 excludes A+2B+C,4B,L+2B flat-free by whole S side colors. A29.3 gives exactly two whole S sides, paired to each other, in flat-free case. Full ED paths pair distinct equal-length terminals, joint endpoint colors preserved, both endpoint traces nonempty nonbacktracking walks in true VD. Use A39 incidence consequence: two terminals sharing a physical endpoint in a tree cannot pair if colors force it to itself. This does not need same-line normals or half-turn. No partial terminals if F=0.

### A42.1. 2A+2C
A1,A2 each four P corners; C1,C2 each two unsplit S corners. C p1,q0,b1 forces exactly one P simple noncorner root r_i in each (no flats). Four small trees each b1, total B_P+B_S=4; B_S>=2 -> B_P=B_S=2. Thus S two roots one in each A, on distinct sides since exactly two whole sides. Whole S sides opposite because unsplit corners, paired. Four remaining proper S intervals each C-A. P all original corners A-colored.

If r1,r2 on same P side, middle interval colors C1C2 has no mate: other P C intervals touch A, all remaining S proper intervals C-A, whole S already consumed. Thus distinct P sides. Each r_i incident to two P intervals C_i-A. These cannot mate each other: different other endpoint colors forbid matching; same other color forces r_i->r_i in tree C_i. No other P C_i terminals. Hence all four P intervals must mate the four proper S intervals. Sums are respectively 2l and 2 (two entire rooted sides in each placement), contradiction. No unit inward cut geometry required.

### A42.2. H+A+B
Total b=2 (H0,A1,B1); B_S>=2 -> B_P=0,B_S=2. Two S roots colors A,B. S corners H,H,H,B, B unsplit by A32. The paired whole S sides cannot be opposite (odd multiplicities H^3,B^1 incompatible with equal unordered endpoint pairs), hence adjacent at split H, both other endpoints H. Remaining two S sides join H to B, each one root (two total). Four proper S intervals have four DISTINCT color pairs HA,AB,HB,BB. Cannot pair each other, whole sides consumed, no partials. Every P exterior side whole length l since B_P=0. Each S proper interval must mate a P side and equal l, giving each rooted S side 2l<1 instead of1. Contradiction.

Together with A32.1 this proves flat-free exclusion independently of B8's inventory generator or tree-angle DP. Arbitrarily many ordinary cycles cause no issue.

## A43. Octagon: entire A+2B+C signature excluded, including F=1,2

**Theorem.** No actual three-piece octagon-square dissection realizes A+2B+C, even with flats. Covers the other three prior B8 inventories of that signature (one F1, two F2). Uses A19 partial length charge, A32 saturation, A39 paired-endpoint tree condition. No motion assumptions or reflex cutoff.

Use B1,B2 singleton square corner components; C two S corners and no P corners, A no S corners. All S corners unsplit by A32. No two whole S sides pair: they would be opposite, combined colors C,C,B1,B2 contain singletons. U>=1 whole sides (A29.3). Every whole S side must match distinct length1 partial terminal, <=F by A19.1. Four small trees each b1, hence B_P+B_S+F=4; U>=4-B_S. Thus U=F=4-B_S, B_P=0. B_S>=2 -> F1/2. S rooted sides distinct one root each. Source roots only at target corners; A29.1 packing J_P>=3 -> I_P<=1 and F_P<=1. C p1,q0,b1 must have P flat f (B_P=0), so F_P=1, any second flat in S. Each placement at most one flat, hence elementary long plus two complete shorter material sides partitioning it: stopping inside long or extending beyond endpoint would create second flat, impossible. This derives elementary decomposition rather than assuming it for two interacting flats.

All P exterior terminals have colors from A,B1,B2, never C. A,B1,B2 each b1 consumed by one S noncorner root or S flat. Thus F1 roots have distinct colors A,B1,B2; F2 S flat g has color X in {A,B1,B2}, roots the other two distinct colors. No S root C. Inspect ONLY terminals touching C: every such terminal must pair another with same unordered pair, and no forced return at same physical endpoint in any of these trees. P exterior never supplies one.

### A43.1. F=1
One whole S side must pair length1 partial. If matched short, its long>1 has no possible mate (all exterior<=1, shorts smaller, no other flat). Thus virtual long length1 mates whole side, remaining shorts join flat color C to its two endpoint colors.
- Whole side CC: both shorts CC; two adjacent rooted S sides each one C corner, distinct root colors. Each C-root pair has no mate.
- Whole side CB_i: exactly one CC short, no other CC terminal (root colors not C).
- Whole side B1B2: two C corners adjacent on a rooted side. Its two proper intervals have colors CY at common root Y != C. Other roots different; two shorts offer at most one CY. If one, odd multiplicity; if none, two intervals must pair each other -> forced closed return at root in tree Y.
All impossible.

### A43.2. F=2
Two opposite whole S sides, match one length1 partial at each flat (A19.1 charge at most one per flat since piece diameter<2). Either both virtual longs length1 or both genuine unit shorts. If a charged short length1, long>1. Maximal terminal length >1 must occur twice to pair; only the two virtual longs can be maximal above1 (shorts strictly shorter than respective longs, exterior<=1). Thus both longs equal >1 pair each other, both charges shorts. Do NOT infer remaining shorter shorts pair each other.

Both virtual longs length1:
- Whole sides CB1,CB2: P flat C mates one, produces one CC short. S flat X != C cannot produce CC, roots not C, no other CC.
- Whole sides CC,B1B2 with P long mating CC: P shorts CC, S shorts no C, distinct rooted sides C-B_i each one C-root interval unmatched.
- Whole sides CC,B1B2 with S long mating CC: two XC shorts at same physical S flat g, P shorts CB1,CB2. Root colors different from X. If X=B1 or B2 then exactly three XC terminals, odd. If X=A then only the two shorts at g have pair XC, forced g->g in tree X.
All impossible.

Both charges genuine unit shorts, longs pair at equal length>1:
Unit P short touches C, unit S short touches X. X not A because no S corner A; X=B1 or B2. Call u,u' colors of respective other endpoints of unit shorts; v,v' colors of other endpoints of remaining shorter shorts. Paired longs require {u,v}={u',v'}. In each following layout u!=u', so v=u',v'=u. No independent endpoint swap assumption.
- Whole sides CC,B1B2: P unit short CC, u=C; S unit short B1B2, u'=B_j the singleton other than X. Thus remaining shorts C B_j and X C. Two rooted S sides each one C corner; root labels A,B_j. C-A proper interval has no mate.
- Whole sides CB1,CB2: S unit short C X, u'=C, P unit short C B_j, u=B_j!=C. Then v=C, remaining P short CC without mate.
All impossible. No missing same-placement two-flat interaction in this signature: at most one flat per placement proved. Other signature 4B can have two S flats, NOT covered.

### A43.3. Exact finite regression
Companion check executed verify: enumerate all distinct permutations [B1,B2,C,C] for S corners; rotate whole side to0 (or opposite whole sides0,2), assign root colors, S flat color and whole-side mates. Form remaining C-touching terminals, giving actual square corners, roots, flat and long endpoints IDs. Unknown coincident endpoints treated distinct (relax necessary conditions); check all pairings with equal colors and an endpoint bijection avoiding physical self-return. All colors trees. P exterior none C; consumed pairs removed. For both-short branch derive endpoint colors via u!=u' and assert no missed equal case. Results:
    F1 virtual: 72 layouts, zero matchable
    F2 virtual: 144 layouts, zero matchable
    F2 unit shorts: 48 eligible layouts, zero matchable
240 exact finite color layouts, not physical shapes. Same check verifies 64 rectangle integer inequalities and sum3207. All assertions passed. Script at pinned commit in section0; reproduce node route-a-round-09-check.js. Paper arguments independent of test exhaustiveness. Scratch Python matching search for 4B had survivors, no scratch counts asserted as theorem.

## A44. Handoff, residual and status

A42 excludes all flat-free; A43 all A+2B+C. At B8.6's 19 retained necessary records, seven F0 and three A+2B+C F>0 covered, leaving at most NINE prior records: 2A+2C one F1, 4B four F1 and four F2. No B8 count re-computation claimed; not nine physical candidates. For 2A+2C F1, B_P+B_S+F=4 and C divides imply one P flat and one P root, B_S2, whole S sides pair; previous unit arm at flat but long length not established. For 4B, B_P0,U=F<=2, F_P<=1, singleton S colors, F1 virtual long1 by maximal mate logic; F2 may have two flats same S placement, must address partial overlaps. C44/D46/F28.2 may help after audit; no reliance on them. No unconditional a(8)>=4 yet, no exact minimum claim. Other n5/n6 cases not advanced here.

Geometry priority: A40 direct missing metric premise for E regular_dissection_no_opposite by finite rectangles; avoids exact fan formula for per-dissection bound. A41 exact clipping and generic path inputs for B8/F25, no black-box planar Euler. Actual Lean G9a/c constructor and real-plane extraction remain E's implementation; A37 paper nonempty construction remains separate. No newly kernel-checked declarations, no E/shared CI edits, no external mathematical dependency. F can audit A40/A41 and A42/A43; B can use direct exclusions in future profiles. Preserve pure ordinary cycles in remaining algebraic work. No public submission, priority claim, or root changes.
