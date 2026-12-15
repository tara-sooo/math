# Wild-boundary Round 07 — complete proper-nondiscrete triangle–square exclusion; compressed hexagon pruning

2026-12-15 JST. Paper proof plus executed exact integer-arithmetic certificates. Continuation of [R6]. All results concern the original arbitrary compact-label model, exact closed covers and pairwise disjoint ambient interiors on both placements, reflections permitted. N_int is the total number of interior connected components. No assumption of null boundary area, Jordanity, rectifiability or finite physical multi-sites is added. No new Lean verification or independent referee certification.

## 0. Results

**TRANSVERSE-TRIANGLE-EXCLUDED.** No three-component dissection between distinct equal-area regular triangle and square can have a proper nondiscrete relative translation closure. This completes the 435-candidate program of [R6] for that pair, for ALL horizontal coefficients and all parent placements, not a search over a finite sample of those coefficients. The proof uses the established Round 01–06 reductions, exact finite vertical-level Hall inequalities with all three actual allowed labels, unique vertex ownership, a finite exact two-direction point-cover certificate, and a final connectedness obstruction.

The executed reduction:
- 435 initial unsigned vertical geometries.
- 6 geometries after projected Hall and the mandatory distinct vertex owners: (N,k)=(2,1),(3,1),(3,2),(4,1),(4,2),(5,3). All N>=6 excluded.
- 1 after bidirectional geometric point cover, including all three mandatory tip labels: (N,k)=(2,1).
- 0 after an analytic tight-slice / connected-interior argument.

The final obstruction uses the WHOLE closed horizontal segment in a target slice, forced by exact equality of the base length with the sum of two allowed slice widths. One core separates the required interior of another into two sides. In particular it does not assume a Jordan boundary, a finite horizontal seam, or any uniform bound on the non-Jordan contact paths.

**HEX-ANGULAR-PRUNING.** For square–hexagon, combine the compressed integer parametrization of [R6] with bulk angular interval exclusions using actual-move folded-distribution Hall inequalities. Three fully executed filters for d<=1/200,1/500,1/1000, each on 384 closed angular bins and all compact vertical placement parameters, remove 4,522,522,018 of the 5,882,152,704 unsigned full geometries. Retained count: 1,359,630,686 (approximately 23.11% of the initial list; approximately 76.89% removed). No individual expansion of the billions of square angles. The count iterates the 2,743,252 parent period/hexagon-angle data and evaluates entire integer intervals of square angle indices by exact fourth roots. These are necessary upper counts only. In this calculation every period/hexagon-angle entry still has at least one square angle; the reduction is in FULL geometries, not the count of distinct periods.

The proper nondiscrete regime now has ONLY square–hexagon as a possible pair. The latter has not been completely excluded. The full-plane dense regime is unchanged and still open (including triangle–square there). The unrestricted main theorem N_int>=4 is NOT claimed. No genuine noncongruent-host three-core example is constructed. No horizontal denominator or general contact-length bound is proved; the triangle exclusion bypasses that bottleneck.

## 1. Normalization and exact finite domain for triangle–square

Use [R1–R6], in particular [R4] TRANSVERSE-TWO, [R5] FINITE-VERTICAL and [R6] explicit period bound/enumeration. Reverse the direction of the dissection if necessary, so the source is the triangle. Choose a vertical sign so its apex is above its horizontal base. Two of the three individual isometries have the same orientation sign. Normalize the target by the inverse of one of those two, choosing which one so the other direct relative motion has positive vertical translation. This is possible because their vertical difference is nonzero in the proper nondiscrete regime with positive d. The common reflection direction is horizontal. Translate the vertical origin to the glide axis of the third motion. The canonical motions in physical coordinates are id, g(x,y)=(x+a,y+d), h(x,y)=(x+b,-y), exactly as in [R5] §1. Changing the base motion does not change the relative group; taking inverses when reversing the dissection and renormalizing likewise preserves the group type and the previously necessary conditions. Horizontal reflection of the entire coordinate frame, if necessary, makes the distinguished square side have positive horizontal and vertical components. The triangle base midpoint's horizontal coordinate is set to zero.

Normalize triangle side to 1, then measure ALL lengths in units d. In these coordinates:
    d_physical=sqrt(3)/(2N), 2<=N<=34,
    1<=k, 3 k^4<N^4,
    B=N/sqrt(3), U=sqrt(N^2/sqrt(3)-k^2)>0.
The triangle vertices are (-B,z),(B,z),(0,z+N). Its base height z=j/2, j integer, by the horizontal jump result of [R4]. The square has adjacent side vectors (U,k),(-k,U), and center (x_T,c). Its area in these units is U^2+k^2=N^2/sqrt(3)=BN, the same as the triangle. The square horizontal halfwidth and vertical halfwidth are both (U+k)/2, denoted W_h.

The id and h owners have nonempty interiors. As in [R5] §4, their overlap feasibility implies that both vertical center heights (triangle centroid and square center in original physical units) have absolute value <=R_triangle+R_square. After rescaling, |z+N/3| <= (R_triangle+R_square)N/(sqrt(3)/2), with R_triangle=1/sqrt(3) and R_square=sqrt(sqrt(3)/4)/sqrt(2). The coefficient on N is < 5/3, so |z|<2N, and it suffices to check -4N<=j<=4N inclusive. For the source graph levels later, the whole triangle height interval is within [-2N,3N], so the finite index range [-4N-4,4N+4] is more than sufficient.

The 435 (N,k) candidates here exactly match [R6] §3.1; no angle or placement is silently sampled. The two base labels and the apex label must be distinct and unique: the square diameter in physical units is sqrt(sqrt(3)/2)<1, whereas any two triangle tips are distance 1. Thus no core contains two tips. Exact cover and three cores imply a bijection between tips and owners; no additional owner can share a tip because it then contains two. Compactness of the other two cores gives a whole relative triangle neighborhood of each tip in its unique owner. We will use the neighborhood in §4.

## 2. VERTICAL-LEVEL-HALL and the 435-to-6 exact exclusion

### 2.1 Derive a capacity graph from actual moves

In d-normalized coordinates each allowed vertical map is exactly y->y, y->y+1, y->-y. Write w_S(y),w_T(y) for the horizontal widths. We can divide both widths by the original triangle base length in these rescaled coordinates, 2B, without changing any Hall inequality. Let t belong to (0,1/2). Use formal level labels (n,epsilon) with n integer, epsilon in {-1,+1}, at height n+epsilon t. These are distinct. The allowed edges of the projected two-placement graph go from (n,epsilon) on the source to (n,epsilon),(n+1,epsilon),(-n,-epsilon) on the target. Capacities are the normalized source and target widths at the corresponding heights.

For EVERY finite subset of source levels, the sum of source widths is at most the sum of the target widths of its graph neighbors. Proof: apply [R5] AREA-HALL to the source region in the union of disjoint height strips of radius eta about those levels. Each of the three maps sends such a strip to a strip of radius eta about its allowed destination level. The actual horizontal images are contained in these target strips, so the target AREA-HALL capacity is bounded above by the entire areas of those strips. Divide by 2 eta and let eta tend to zero at continuous width heights. There are no restrictions on the widths of the individual cores or on their boundaries. Source and target vertices with zero width may be omitted from the finite flow graph. Taking limits from inside (0,1/2) gives valid necessary inequalities also at t=0+ and t=1/2-. IMPORTANT: the two formal slots are kept distinct at these limits, even when their numerical limiting heights coincide, since the corresponding strips were distinct at every prelimit t. At the triangle base take the one-sided width from the appropriate branch. At the apex the width tends to zero. Square widths are continuous because both vertical side projections are nonzero.

The normalized width formulas are
    source: 1-(y-z)/N on (z,z+N), zero elsewhere;
    target: N/(2 k U) min(k,U,max(0,(k+U)/2-|y-c|)).
The latter follows from the convolution of uniform interval densities of lengths k and U for the square's two independent side coordinates. Its area before width normalization is BN and dividing by 2B gives total N/2. This graph has the actual THREE directed allowed moves, not every possible group element.

### 2.2 Initial bounds for the square center, with unique tip owners

For each (N,k,j), there are three apex-label possibilities i=0,g,h; the two other labels belong to the base tips in either order. Their three target heights are those of the two base points under their labels and the apex under its label. Write these three numbers as v_i. A necessary condition is
    max_i v_i-W_h <= c <= min_i v_i+W_h.
Moreover the target's entire vertical support must be inside the union of the three allowed source image supports; in particular
    min(z,z+1,-z-N)+W_h <= c <= max(z+N,z+N+1,-z)-W_h.
This preliminary interval bound does not assert that the union covers all intermediate heights, only a safe necessary condition. It does not depend on horizontal shifts. The program uses an outward enclosure of W_h, using its upper bound in the tip constraint and lower bound in the support constraint. Every genuine witness is retained at this stage.

### 2.3 Certified interval maximum flow

The complete executed code is [round-07/vertical_hall.cpp](round-07/vertical_hall.cpp). It uses Q=2^24 fixed-point height units and M=2^30 capacity units. The exact floor integer square root is implemented by a floating seed followed by integer corrections a^2<=n<(a+1)^2, as in [R6]. If rt=floor(Q sqrt(3)), then
    ul=floor sqrt(floor(N^2 Q^3/(rt+1))-k^2 Q^2),
    uu=floor sqrt(floor(N^2 Q^3/rt)-k^2 Q^2)+1
enclose Q U. The positive lower bounds for all 435 candidates were checked by assertions in the executed run. All products involving the square-root radicands and capacities use signed 128-bit intermediate integers, with magnitudes well within their range.

For each square center interval [l/Q,r/Q], at each target level y (stored in Q units) set
    dist=max(l-y,y-r,0),
    H2=min(2 k Q,2 uu,max(0,k Q+uu-2 dist)).
Then the integer upper capacity
    ceil(M N H2/(4 k ul))
dominates M times the true normalized square width at that level for ALL c in the interval and all U in the enclosure. Source capacities are the exact floor of M times the limiting or ordinary triangle width. The selected test phases are t=0+,1/2-,1/4,1/8,3/8. This finite selection is ONLY a sufficient exclusion method: passing a test phase does not claim full Hall feasibility.

Construct the directed finite flow network with a super-source edge of each lower source capacity, the three graph edges from every source site each of capacity the total lower source mass, and a target-to-super-sink edge of each upper target capacity. If its integer maximum flow is less than the total lower source mass, the max-flow/min-cut identity gives a deficient finite Hall set: the cut cannot sever a middle edge of total-mass capacity, so its deficient source subset has total lower mass larger than its available upper target mass. That excludes every true parameter in the interval. The code uses a standard integer Dinic augmenting algorithm (successive level graphs and residual integral flow); no LP solver tolerances occur. Zero lower source capacities can be omitted without losing the validity of an exclusion. The widths bound even at limit phases has just been proved, so the integer tests are rigorous.

For each nonempty preliminary interval, recursively bisect it into inclusive subintervals until either one test excludes it or its length is <=1/512 in normalized units. EVERY unexcluded leaf at that cutoff is written to the survivor CSV. No unproved leaf is discarded.

Reproduce in the round-07 directory:
    g++ -O3 -std=c++17 vertical_hall.cpp -o vhall
    ./vhall 34 > tri_survivors.csv 2> tri_log.txt

Actual executed results:
    TOTAL geoms=435 prelim_j=19379 branches=29657 boxes=33261 survivor_boxes=1601 survivor_geometries=6
    2,1 3,1 3,2 4,1 4,2 5,3

The complete intermediate survivor file and log are included. The prelim_j count counts triples (N,k,j) with at least one nonempty apex-label interval; branches counts those intervals separately. This is a proof of exclusion of the other 429 vertical geometries, with arbitrary horizontal shifts/relative horizontal placement. The remaining 1601 intervals are an upper set, not feasible motion data.

## 3. POINT-COVER: from six to one with actual planar geometric constraints

The next check uses all 1601 survivor intervals and both base-owner permutations. All horizontal motion parameters are still allowed; we avoid bounding their number-field denominators.

### 3.1 Free horizontal translation variables with mandatory tip constraints

Let r_0=-x_T, r_g=a/d-x_T, r_h=b/d-x_T in the d-normalized frame, where x_T is the normalized square center and a,b denote the original canonical horizontal shifts. These three independent real variables describe the horizontal locations of the three source images relative to the square center. Relaxing any arithmetic relation among them can only enlarge the feasible set.

Let W_0=(U^2+k^2)/2. For a source point (x,y), label i has allowed horizontal shift r_i exactly when
    |U(x+r_i)+k(Y_i-c)| <= W_0,
    |-k(x+r_i)+U(Y_i-c)| <= W_0,
where Y_0=y,Y_g=y+1,Y_h=-y.
Since U,k>0 this is a closed interval in r_i:
    max((-W_0-k(Y_i-c))/U,(-W_0+U(Y_i-c))/k)-x
       <= r_i <=
    min((W_0-k(Y_i-c))/U,(W_0+U(Y_i-c))/k)-x.
The three triangle tips MUST belong to their specified owners. This imposes a domain interval on each r_i by the corresponding tip formula, not just a disjunctive cover of all three tips.

Conversely a target point in center-relative coordinates (x,y) (horizontal coordinate relative to its center, vertical coordinate absolute in the normalized frame) can be covered by label i only if its inverse source height fraction
    p_i=(y-z)/N, (y-z-1)/N, (-y-z)/N
respectively is in [0,1], and
    x-B(1-p_i) <= r_i <= x+B(1-p_i).
This is the exact interval for the horizontal center of the allowed image triangle at that height.

### 3.2 Fixed geometric test points and outward rounding

Use ALL 45 triangle barycentric-grid points with weights a/8,b/8,1-(a+b)/8 for nonnegative integers a,b and a+b<=8. Use ALL 81 square grid points with side coordinates alpha,beta in {-1/2,-3/8,...,+1/2}. Their positions are
    source x=B(b-a)/8, y=z+N(8-a-b)/8;
    target x=alpha U-beta k, y=c+alpha k+beta U.
These are exactly 126 points on the actual closed parent polygons for every permissible value of U,c; the grid is NOT a grid approximation of the unknown shifts. A failure of even one necessary point-cover constraint suffices for exclusion.

For each survivor interval and each apex/base-owner assignment, evaluate the interval formulas above with outward fixed-point interval arithmetic at scale Q. The code [round-07/point_cover.cpp](round-07/point_cover.cpp) contains all operations:
- addition/subtraction by endpoint sums and differences;
- multiplication by the minimum/maximum of the four endpoint products with directed integer floor/ceiling;
- division by a positive interval similarly with four quotients and directed floor/ceiling.
All divisions have strictly positive denominators (U,k,N,sqrt(3)). Use the previous ul,uu enclosure for U and the exact integer-root enclosure for sqrt(3). For the target point intersect the fraction interval with [0,1]; an empty intersection gives no possible label, otherwise use an outward enclosure of the shift interval. For each mandatory tip take the outward enclosure of its permitted shift interval for its assigned label. Intersect every relaxed point-label interval with its label domain. Every actual feasible r_i for any center in the box is retained by these operations. Dependency between parameters is relaxed, never asserted as an equality after independent interval operations.

For each label choose an arbitrary real r_i in its relaxed domain. Its set of covered sample indices can be enlarged (or kept unchanged) by moving r_i to one of the finitely many closed interval endpoints: if it lies in a collection of intervals, their intersection with its domain is nonempty and its maximum left endpoint lies in all of them. If it covers none, any domain endpoint suffices. Thus it is enough to compute the bit mask at each such endpoint and check whether the OR of one mask per label covers all 126 points. Remove masks contained in another mask of the same label, an exact monotone reduction. The code uses 128-bit masks and exhaustive finite combinations of the remaining masks. If no combination covers every index, there is no feasible choice of THREE REAL horizontal shifts for ANY center in the original interval, even under the relaxed coverage constraints. This proof uses exact closed cover of both parents, not just sample feasibility of some guessed shifts.

Reproduce:
    g++ -O3 -std=c++17 point_cover.cpp -o cover
    ./cover tri_survivors.csv > tri_cover_survivors.csv

Executed output:
    tested=3202 surviving=32 geometries=1
    2,1

The 32 surviving label/center boxes all have N=2,k=1,j=-2, apex_label=0. In particular their union satisfies
    3229268/Q <= c <= 3705945/Q,
and U is enclosed by [19198011/Q,19198012/Q]. These bounds are taken from the actual 32 output rows (included), not from the preliminary floating-point exploration. They imply the simpler strict rational bounds
    19/100 < c < 23/100, 114/100 < U < 115/100.
There are no remaining data with any other base height, apex label or (N,k). The point-cover certificate does not assert these 32 boxes contain realizable assignments. It deliberately avoids the full geometric interior-sector inclusion constraints until the final analytic step.

## 4. TIGHT-SLICE-SEPARATOR: analytic exclusion of every remaining box

For the surviving configuration use the d-normalized coordinates:
    z=-1, N=2, k=1, B=2/sqrt(3),
    triangle vertices (-B,-1),(B,-1),(0,1),
    square side vectors (U,1),(-1,U),
    area A=U^2+1=4/sqrt(3)=2B.
Its vertical halfwidth is W_h=(U+1)/2. The strict bounds of §3 show
    -1<c-W_h<0,   1<c+W_h<2.
Thus the only integer height levels in the square are 0 and 1, and both meet its interior. The square's normalized (here NOT divided by base length) horizontal width w_T satisfies
    w_T(0)+w_T(1)=A=2B.                                 (4.1)
Proof: the uniform square area projected onto the vertical coordinate is the convolution of uniform interval densities of lengths 1 and U multiplied by A and shifted by a constant. Periodizing the length-one density at period one gives the constant 1 almost everywhere, so the periodization of the convolution is constant A. The resulting width is continuous (both side projections nonzero), and the locally finite periodization is continuous; consequently equality holds at ALL levels, including zero. At integer heights only 0 and 1 contribute. This proves (4.1). This is an equality of the entire parent-slice widths, not an area assumption on the boundaries of the pieces.

Write A_0,A_g,A_h for the three compact regular closed cores in the source, and K=[-B,B] x {-1} for the triangle base segment. Because the target bottom is strictly above -1, the id piece cannot meet K. Thus
    K=(K intersect A_g) union (K intersect A_h).
The two compact subsets are mapped by their individual motions to horizontal compact subsets of T at heights 0 and 1, respectively, preserving one-dimensional length. They are bounded in length by the two slice widths in (4.1). Since the base segment has length 2B and its two subsets cover it, their summed lengths are at least 2B. By (4.1), the upper bound is exactly 2B. Therefore BOTH slice capacities are attained with equality. A closed subset of a nondegenerate closed interval with full interval length is the whole interval (any missing point has a relatively open missing neighborhood of positive length). We conclude in particular
    h(A_h) contains the ENTIRE horizontal target slice T intersect {y=1}.  (4.2)
The same holds for g(A_g) at y=0. No finiteness assumption about the base subsets, nor any boundary measure zero hypothesis, was used.

Now g(int A_g) is a connected open set. It meets the part of int T below y=1: g owns one of the two base tips uniquely by §1, and the whole relative triangle neighborhood of that tip belongs to A_g. Interior points arbitrarily near the tip map to interior points of g(A_g) at heights just above 0 and strictly below 1. On the other hand g(int A_g) also meets the part of int T above y=1: this is a nonempty open region, and both the id source image and the reflected source image h(S) have maximum height 1. Hence every point of that open target region must belong to g(A_g), and the whole open region belongs to its interior.

Because the target cores are regular closed and have pairwise disjoint interiors, the interior of g(A_g) is disjoint from the WHOLE core h(A_h): if a point of the latter were in the former open set, density of the interior in h(A_h) would give a point in both interiors. By (4.2), g(int A_g) therefore avoids y=1. A connected set with a continuous y-coordinate cannot meet both y<1 and y>1 while avoiding y=1. Contradiction.

This last step is genuinely topological and needs interior connectedness. It also uses the actual mandatory vertex ownership, not merely the fact that three vertices have some images in the target. It is unaffected by arbitrary positive-area/non-locally-connected seams. Combining §§1–4 gives TRANSVERSE-TRIANGLE-EXCLUDED for all proper nondiscrete groups. Combined with the earlier exclusions, a hypothetical three-component triangle-square counterexample would now require full-plane dense relative translation closure. We do not claim to exclude that case here.

## 5. Hexagon–square: bulk angular and arithmetic pruning without billions of records

Keep the Round 06 compressed list and unit hexagon side. We use a different form of finite computational geometry, not an individual candidate motion search. Every d^2 in that list is rational. Let theta_h be the reduced hexagon angle from vertical of a highest vertex, in [0,pi/6], and theta_s the reduced square side phase in [0,pi/4]. Write t_h=sin(theta_h), t_s=sin(theta_s). Their ranges are contained in [0,1/2] and [0,3/4]. By central symmetry of each polygon's centered height distribution, the folded distribution is unchanged by independently replacing its center height by its absolute value. Thus for folded Hall tests we may put both center heights in [0,3], as in [R6]. This is only a relaxation, not independent reflection of actual owner motions.

### 5.1 Angular bin certificates for small periods

If d<=D_0, the actual-move folded CDF inequalities of [R6] §1 imply
    F_H(r)<=F_Q(r+D_0), F_Q(r)<=F_H(r+D_0).
They also imply that the support maxima and the RMS norms differ by <=D_0. Partition the angle rectangle into closed bins
    t_h in [i/32,(i+1)/32], i=0,...,15,
    t_s in [j/32,(j+1)/32], j=0,...,23.
For each such bin and ALL placement heights, use the exact fixed-point CDF, support and RMS interval tests of [R6] §2. Their derivation (fan triangle CDFs, exact corrected square roots, directed probability rounding, barycentric coupling and explicit Lipschitz bounds for vertex height errors) is unchanged; the relevant routines in the new sources are the same. A bin is marked excluded only if all subboxes in its closed parent parameter box are certified impossible. If a computational budget or minimum interval width is encountered at an unexcluded box, mark the ENTIRE bin retained. Retained means unknown, NOT feasible.

In the two stronger filters, reduce the independent center variables using the support-maxima necessary condition. With nonnegative centers c_H,c_Q and centered vertical halfwidths H_H,H_Q, folded support maxima are c_H+H_H and c_Q+H_Q. Therefore
    c_Q=c_H+H_H-H_Q+e, |e|<=D_0.
Replace the independent square center by e as a fourth parameter, enclosed initially by [-D,D] in Q units, where D=ceil(Q D_0). At each subbox compute approximate centered halfwidths H,S via the exact R6 fixed-point shape routines with center zero; their errors are bounded by ac.e,bc.e in Q units, respectively. If ee=ac.e+bc.e, the derived square center interval is the intersection of [0,3Q] with
    [ c_H,lo + H-S+e_lo-ee, c_H,hi + H-S+e_hi+ee ].
An empty interval excludes the subbox. Otherwise apply the old CDF/support/RMS tests to this outward interval and the hexagon center interval. This parameter substitution is exact as a necessary cover of all feasible data, and avoids splitting an independent center over length three when the support difference is tiny. It is a geometric reduction, not a numerical fit of the center.

Executed programs and runs (in round-07):
    g++ -O3 -std=c++17 hex_filter.cpp -o hex_filter
    ./hex_filter 200 32 3000 > hex_filter.csv
    g++ -O3 -std=c++17 hex_filter_support.cpp -o hex_filter_support
    ./hex_filter_support 500 32 10000 > hex_support_500.csv
    ./hex_filter_support 1000 32 10000 > hex_support_1000.csv

Actual completed outputs (all 384 bins in each CSV):
    D_0      excluded retained  tested boxes
    1/200         177      207      839546
    1/500         283      101     1486018
    1/1000        295       89     1394520

The node limit is checked on unresolved boxes, so an execution that continues to exclude boxes may test more than the nominal per-bin budget. This affects runtime only, not soundness. A separate exploratory run of the first method for D_0=1/500 was interrupted; none of its results is used in the reported exclusion/count. The above three files are complete. No data are removed just because a box was difficult, and the masks combine independently certified exclusions.

### 5.2 Exact count by arithmetic intervals rather than square-angle expansion

For the generic hexagon data of [R6] §3.2,
    D=J^2+3Y^2, d^2=9/D, t_h^2=3Y^2/D,
so the hex bin can be assigned exactly by integer square root of floor(32^2*3Y^2/D), clamped at 15. At the two symmetric phases use bin 0 and bin 15 respectively. At bin boundaries, selecting either closed bin containing the point is conservative; our deterministic convention is floor and clamp. All unsigned square geometries have k=1,...,kmax from the Round 06 list.

Write d^2=P/Q0 as an exact rational (Q0 here is NOT the fixed-point scale). The squared vertical projection fraction of the distinguished square side is
    R=(kd/s)^2=2P k^2/(3 sqrt(3) Q0),   s^2=3sqrt(3)/2.
The reduced square phase has sin^2(theta_s)=min(R,1-R), since interchanging the two side directions and reflecting the square gives its reduced phase. For k>0 the number R is irrational. Thus comparison with any rational threshold A/B0 is exact:
    R<A/B0  iff  4 P^2 B0^2 k^4<27 Q0^2 A^2
for A>=0,B0>0. The count of indices satisfying that inequality is
    min(kmax, floor fourth-root((27 Q0^2 A^2-1)//(4 P^2 B0^2)))
for A>0, and zero for A=0. A fourth root is two exact integer square roots. For the bin thresholds use A=j^2 or 32^2-j^2, B0=32^2, also R=1/2 to split into disjoint ascending and descending branches. There can be no equality with a positive rational threshold, so all endpoint conventions are harmless. This gives the number of retained indices k for an entire union of consecutive allowed square bins by subtracting integer prefix counts. For each parent period/angle, union the excluded masks from all thresholds 1/den with P den^2<=Q0; for larger periods do not apply that threshold's mask. This is precisely the necessary implication of the geometric tests, with no pruning of d outside their proved range.

The executed Python source [round-07/count_hex.py](round-07/count_hex.py) processes the compressed Round 06 CSV and the three completed mask files, using only exact Python integers. It loops over the 2,743,252 distinct (d,hex reduced orientation) entries in the compressed list, not their billions of k values. All k values per bin are counted by interval lengths, not expanded. Precompute allowed contiguous square-bin runs for each threshold combination and each hex bin. No large expanded candidate file is produced.

Reproduce:
    python3 count_hex.py ../round-06/vertical_candidates.csv hex_filter.csv hex_support_500.csv hex_support_1000.csv

The actual executed output (columns: initial parent data, initial full geometries, retained parent data, retained full geometries):
    hex-vertex-up 17994 29002775 17994 9661335
    hex-side-horizontal 6926 11164749 6926 969280
    hex-generic 2718332 5841985180 2718332 1349000071
    TOTAL 2743252 5882152704 2743252 1359630686

In total 4,522,522,018 full geometries are excluded, 76.885... percent of the Round 06 upper list. Note that ALL parent-period/hexagon-angle entries still have at least one retained k. This is NOT a reduction to 1.36 billion distinct periods or any claim of physical Hall feasibility. No actual horizontal parameters or connected-core assignment are enumerated for the hexagon. The compressed source list plus the three finite masks and exact count rules reconstruct all remaining upper-list entries without materializing them.

## 6. Status, limitations, and next proof target

The triangle-square proper nondiscrete class is closed by a computer-assisted exact exclusion of its finite vertical list followed by the analytic tight-slice separator. This relies on the previous R1–R6 paper results and on reproducible finite integer computation; it has not been formally checked in Lean or independently refereed. It is not an exclusion of full-plane dense translation closure for that pair.

For square–hexagon the new angular and arithmetic pruning removes over three quarters of the unsigned full vertical geometries. The remaining list is still large, and no uniform horizontal-denominator or actual seam-path upper bound follows. A promising next approach is to derive a tighter actual-move VERTICAL-LEVEL-HALL criterion for centrally symmetric parents, compress it using the integer period/angle parameters, and seek a general tight-slice connectedness obstruction analogous to §4. The square vertex constraints (opposite corners cannot have one owner) and exact allowed image cover from [R5] §7.2–8 may be added without expanding the k values. These extensions have not been completed here. No statement that the full-plane dense case or the unrestricted main theorem is solved.

## 7. Sources, exact artifacts, and persistence

Project inputs:
- [R1] [ROUND-01.md, 0df4e47baa567ccbaa30d21eb673a4b9ef44b59b](https://github.com/tara-sooo/math/blob/0df4e47baa567ccbaa30d21eb673a4b9ef44b59b/research/regular-polygon-dissection-wild-boundary/ROUND-01.md), regularization and generic orbit injection, common-center and two-motion exclusion.
- [R2] [ROUND-02.md, 9f3f27edeb8765ec788c3fc2e4b232b32f3c6526](https://github.com/tara-sooo/math/blob/9f3f27edeb8765ec788c3fc2e4b232b32f3c6526/research/regular-polygon-dissection-wild-boundary/ROUND-02.md), discrete and proper-nondense classification.
- [R3] [ROUND-03.md, 4930f4eca545ecfac044546ed38f7e59182600f7](https://github.com/tara-sooo/math/blob/4930f4eca545ecfac044546ed38f7e59182600f7/research/regular-polygon-dissection-wild-boundary/ROUND-03.md), finite transverse contact graphs and rim interval matching.
- [R4] [ROUND-04.md, 4eac6cda6439be8f27b400b91c6bed31843b7ba1](https://github.com/tara-sooo/math/blob/4eac6cda6439be8f27b400b91c6bed31843b7ba1/research/regular-polygon-dissection-wild-boundary/ROUND-04.md), TRANSVERSE-TWO and triangle horizontal base/jump control.
- [R5] [ROUND-05.md, 7660410763d7ceb146e5fce88bfbad1e81f67e4b](https://github.com/tara-sooo/math/blob/7660410763d7ceb146e5fce88bfbad1e81f67e4b/research/regular-polygon-dissection-wild-boundary/ROUND-05.md), §§1–2 actual motions and compact AREA-HALL; §4 center bounds; §5 triangle d=H/N, actual square translation and k; §7 unique tip ownership and tight Hall connectivity.
- [R6] [ROUND-06.md, a222b4d8c6a8508e14c9d02973d211365a3a9a67](https://github.com/tara-sooo/math/blob/a222b4d8c6a8508e14c9d02973d211365a3a9a67/research/regular-polygon-dissection-wild-boundary/ROUND-06.md), §§1–3 certified folded CDF bounds and integer enumeration; executed verify_gap.cpp and compressed vertical_candidates.csv in round-06. This round uses those exact 435 triangle geometries and hexagon upper list. No earlier finite Jordan physical graph imported.
- [DG] [Dudeney generalization ROUND-02-ELEMENTARY.md, f7e66a300a38ffb1a2acf980a3a45d7296ab4325](https://github.com/tara-sooo/math/blob/f7e66a300a38ffb1a2acf980a3a45d7296ab4325/research/dudeney-curved/generalization/ROUND-02-ELEMENTARY.md), §2 tip ownership (reproved here by diameter).

Executed artifacts (Git blob IDs, exact local original bytes reproduced in remote blob readback):
    vertical_hall.cpp            0f1b491dd95dc3c9855e072abc897ca51ea11a5a
    point_cover.cpp              61aa8a6d05253bb82a283d8bc7f3ec672fe6b2ed
    tri_survivors.csv            053994c8ed7cdd3a8616a9e0990be06594847d4c
    tri_cover_survivors.csv      20ec2cf1c671163f718e42296a187a030098dc53
    tri_log.txt                  be6ae294fa2267a24bd3e34bf248e245fc24e20a
    hex_filter.cpp               4bdc3042faf4194e0e0d4a7f6ec645178f873d90
    hex_filter_support.cpp       3cb27615093b3ce1a707798197e98f7557c00e90
    hex_filter.csv               3472e38824ed4d0cbd27b47bcce22e66b124cc15
    hex_support_500.csv          297602bb05c6c1109ef866ea9f27ea133fbd0444
    hex_support_1000.csv         2115484ede890b9ada7eccfb4a64e03a6567bb65
    count_hex.py                 eaa45d1ac70632b7ef2bdf19198244540ba95c8a
    hex_count.txt                c5f3725956c7f3f4c4614e32639c759efa5d7523

Exploratory floating-point geometric checks were used to choose the finite tests and guide the proof, not to certify any excluded candidate. Every reported exclusion rests on exact inequalities and the executed integer code. All residual/unknown intervals were conservatively retained until explicitly eliminated, including the final triangle leaf family by §4. The complete Round 06 base is preserved; only ROUND-07.md and its twelve associated artifacts are added. No changes to other branches or ChatGPT-Context.
