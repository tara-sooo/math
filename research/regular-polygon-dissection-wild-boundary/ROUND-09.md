# Wild-boundary Round 09 — horizontal-sided hexagon: 2265 to 8; exact phase tests and saturated separators

2026-12-15 JST. Continuation of [R8], with exact interval computations and paper proofs. Original model unchanged: finite compact labels, exact closed covers, pairwise disjoint ambient interiors, individual Euclidean isometries including reflection, total interior component count N_int. No boundary area, Jordanity, rectifiability or finite physical rim-site hypothesis is added.

## 0. Results and status

Restrict to the proper nondiscrete relative translation-closure case, with square–hexagon, and specifically the regular hexagon having horizontal sides in the canonical axis coordinates. All prior reductions are taken as established paper results. Hexagon side length is 1 before rescaling, and common area A=3sqrt(3)/2. Put m=sqrt(3)/d, so the original hexagon height is m d. By R8 m is a positive integer. Its horizontal-sided list contains 2265 unsigned full period/square-phase data, 241 distinct periods, 2<=m<=242. Let k be the positive integer vertical projection of the distinguished square side in d units.

**EDGE-OWNER / EDGE-CAPACITY.** If the signed hexagon center height in d units is c>=0, the whole top horizontal edge belongs to the identity core. If c<=-1/2, the whole bottom edge belongs to the direct-translation core. In the middle interval -1/2<c<0 the bottom edge can have only two positive-length image capacities, giving the sharp bound used here k U <=3m, where U=sqrt((sqrt(3)/2)m^2-k^2). In the two outside cases the stronger k U <=3m/2 holds. The uniform bound alone excludes 1519 of the 2265 candidates by exact integer comparison.

**ALL-PHASE-LEVEL-FLUX.** In this horizontal phase family, for every fixed center pair the entire projected Hall test of R8 reduces to the two one-sided limits at a fixed short list of affine phase expressions in the centers. A certified interval algorithm over ALL center positions, evaluating these phase expressions (not a sample mesh of transverse phases), excludes 723 further geometries. It keeps every unresolved center box, so it is an exclusion algorithm, NOT an exact characterization of the feasible center set of the remaining geometries.

**EDGE-COVER / VERTEX.** Exact interval evaluation of 112 closed-host sample points, the actual three real horizontal shifts, required ownership of whole horizontal edges, and forbidden vertex pairs removes 15 more geometries. Final list:
    (m,k) = (2,1), (3,1), (3,2), (4,1), (5,1), (6,1), (8,1), (10,1).
In particular EVERY candidate with m>=11 in the original R8 horizontal family is excluded. This is an exact exclusion over all center and horizontal shift values, not an assertion that any remaining geometry is feasible.

**SEPARATOR-COVER / RIM-ALTERNATION / SYMBOLIC-FLUX-SEPARATOR.** Implement the connected-interior obstruction of R8 for full slices forced by eligibility and for exact algebraic equality F_n=one of its four capacities. Also impose alternating unique rim-owner constraints. On the 4250 prior residual boxes refine to 12616 unresolved smaller boxes. A subsequent exact symbolic equality pass finds 102120 saturation cut events with two nonempty sample sides in 12198 of these boxes, including 27760 new mask cuts by the program's event counter. It removes NO further boxes or geometries at the chosen resolution. In particular detecting saturation is NOT the same as deriving a contradiction; these constraints were actually tested, not merely proposed.

**VERTICAL-RELAXATION-DATUM.** For (m,k)=(2,1), signed centers c=0 and C=1/3 in d units satisfy the exact all-phase LEVEL-FLUX conditions. Each of the three labels has a connected interval of heights on which positive vertical allocation is possible, and a simultaneous measurable vertical allocation with those positive-support intervals exists. This is only a datum for the projected fractional relaxation; no physical shifts or compact connected pieces are certified. It shows that neither projected Hall nor connectedness of the projected support, alone or in combination, suffices to eliminate this datum.

The horizontal-sided class is NOT fully closed: 8 geometries and continuous center/shift possibilities remain. The other hexagon phases and full-plane dense regime are not studied further here. No genuine dissection witness or main theorem N_int>=4 is claimed. No Lean verification or independent refereeing. In particular we do not promote unresolved interval boxes to feasible centers, or projected saturation to a separator conflict without proof.

## 1. Exact parameter domain and reproduction of the 2265 list

Use R1 regularization, R2 classification, R4 TRANSVERSE-TWO, R5 actual translation group, R6 enumeration, R7 triangle exclusion, R8 endpoint arithmetic and masks. Reverse placements if necessary so source S is hexagon, and normalize the same-orientation pair as id and g, with g positive vertical translation. The remaining reversing motion h is a glide along the horizontal axis, whose axis is moved to y=0. Reversing placement and changing the base same-orientation motion preserves the proper nondiscrete class and the horizontal phase. Since the hexagon has horizontal reflection symmetry in its centered axes, a simultaneous horizontal-axis-coordinate reflection x->-x makes the chosen square side's horizontal and vertical components positive after choosing its sign. No relative phase is lost.

Use d units for both coordinates unless width is explicitly specified otherwise. Then
    g(x,y)=(x+a',y+1), h(x,y)=(x+b',-y),
    H=m/2, B=m/sqrt(3), U=sqrt((sqrt(3)/2)m^2-k^2),
    W=(U+k)/2, K=|U-k|/2.
Hexagon centered vertices are (B,0),(B/2,H),(-B/2,H),(-B,0),(-B/2,-H),(B/2,-H). Its center is (0,c), square center (x_T,C), and square side vectors (U,k),(-k,U). In particular square height is 2W. R8 gives c in 1/4+Z/2 if m is odd; even m leaves c continuous. The initial k is nonzero and U>0. Both widths are nonnegative and positive at interior heights. The width formulas below keep width in ORIGINAL units (hexagon side=1) and height in d units:
    p(r)=2-|r|/H for |r|<H, zero for |r|>H, inside one-sided rim width 1,
    q(r)=3m/(2kU)*min(k,U,max(0,W-|r|)).
Here r is measured from each center. A/d=3m/2, giving the square formula by uniform side-coordinate convolution. Both are even centered width profiles; q is continuous, p has jumps at +/-H.

Nonempty id,h cores imply overlap of the relevant vertical supports:
    |c-C|<=H+W, |c+C|<=H+W,
so |c|+|C|<=H+W. Folded CDF Hall (R6) implies
    ||C|+W-(|c|+H)|<=1.
Parametrize c_abs=|c|, e=|C|+W-c_abs-H. Then
    0<=c_abs<=W+1/2, -1<=e<=1, |C|=c_abs+H-W+e>=0.
Use both signs of each center independently. If m is odd enumerate c_abs=1/4+j/2. These are compact outer domains; no sample of actual horizontal coefficients or center signs is taken as exhaustive.

The file [round-09/list.py](round-09/list.py) reproduces just the horizontal R8 data using the R6 compressed list, R7 three completed angular masks, R8 four completed refined masks, endpoint N even (N=2m), exact d>1/140 and outer slice bound min(R,1-R)<=32d^2, where R=k^2 d^2/s^2. Comparisons use integer fourth-power inequalities. It expands only this small horizontal family, NOT the hundreds of millions of other-phase data. Output candidates.csv has exactly 2265 rows. The path-portable final source was rerun and its output compared byte-for-byte with the original list used in every test. All output files cited in this record are in the verified results archive (§8).

## 2. EDGE-OWNER and stronger capacity inequality

Write L=c-H, R=c+H for source vertical endpoints. Let target endpoints l=C-W,r=C+W. Actual cover T subset S union gS union hS forces
    l>=min(L,-R), r<=max(R+1,-L).

If c>=0, then R>=-L, hence l>=-R and r<=R+1. For a point of the source top edge y=R, its h-image lies at y=-R, at or below target bottom; its g-image lies at y=R+1, at or above target top. The tilted square has singleton slices at extrema, so each of these two labels can own at most one point of the horizontal edge. All the other points must belong to the id core. Closedness gives the ENTIRE edge in that core, including its endpoints. All but at most two points are uniquely owned, a fact used in the cyclic-rim test below. No assumption of finite general exterior return sites is made. Its image length 1 must fit in target slice y=R.

If c<=-1/2, then -L>=R+1, so l>=L and r<=-L. For the source bottom edge y=L, id and h can each own at most one point (the images are at/outside the two respective target extrema). Thus the entire bottom edge belongs to g, and its image fits in slice y=L+1. At c=-1/2 the same endpoint argument is valid.

If -1/2<c<0, l>=L and r<=R+1; the id-image of the bottom edge has zero length capacity. The other two images have capacities no greater than the square ramp slope times 1 and 1+2c respectively: at y=L+1 the distance from l is <=1, and at y=-L the distance below r is <=1+2c. For any square slice its width is at most 3m/(2kU) times either distance from an extremum (zero outside). Thus in the middle case the two image capacities must sum to at least 1. In the outside cases the forced one image is within height distance 1 of a square extremum. We have obtained
    kU <= 3m/2                 if c>=0 or c<=-1/2,
    kU <= (3m/2)(2+2c) <3m     if -1/2<c<0.
For the universal weak necessary bound kU<=3m, substitute U^2=(sqrt(3)/2)m^2-k^2 and square the equivalent comparison of positive reals. This yields
    3 k^4 m^4 <= 4 (k^4+9m^2)^2.
The exact integer comparison reduces 2265 to 746 (1519 excluded). In the interval algorithm also use the actual top/bottom slice sum upper bounds at their three permitted heights, and the single-image capacity when the whole center interval is in an outside case. These constraints derive from actual closed cover and ordinary interval lengths; even if the subsets of the edge overlap, their lengths sum to at least the edge length. No additivity of arbitrary piece boundaries is assumed.

## 3. All-phase LEVEL-FLUX: exact finite breakpoint reduction and executed interval certificate

### 3.1 Exact phase expressions

For any real t with 2t not an integer, use the two formal slots n+t and -(n+t), n integer. Source widths
    P_n^+=p(n+t-c), P_n^-=p(n+t+c),
and target widths
    Q_n^+=q(n+t-C), Q_n^-=q(n+t+C).
Use R8 LEVEL-FLUX:
    D_n=P_n^++P_n^--Q_n^+-Q_n^-,
    F_n=sum_(j<=n) D_j,
    sum_n D_n=0,
    -min(P_(n+1)^-,Q_n^-)<=F_n<=min(P_n^+,Q_(n+1)^+).
When t approaches a phase where the two slots coincide, retain distinct formal slots and evaluate from each side. The thin-strip derivation of R7 and R8 establishes the necessary inequalities at all one-sided limits. Conversely on the ordinary phases these inequalities suffice for a projected weighted allocation (R8 §1). Each separate linear capacity inequality is affine between width breakpoints.

Changing t by an integer just reindexes n. Changing t to -t reverses columns and interchanges plus/minus slots. In detail D'_n=D_-n and, using total zero, F'_n=-F_(-n-1); upper and lower capacities interchange. Thus it suffices to test one of each reflected breakpoint pair, with BOTH one-sided limits. Source breaks modulo 1 are c, c+H and their negatives: c-H congruent c+H because 2H=m integer. Square breaks are C+/-W,C+/-K and their negatives. Since either W-K=k or W+K=k, these last residues reduce to C+W,C-W and their negatives.

Therefore the seven phase expressions used by the code
    0, 1/4, 1/2, c+H, c, C+W, C-W
include representatives of EVERY possible phase breakpoint for any center pair (the first three are redundant or useful boundary tests). Checking all cuts at both limits of each expression is equivalent to checking all projected Hall phases, for exact scalar evaluation. This is not a grid of fixed sample phases. In particular the horizontal width jumps are tested at their true varying phase.

### 3.2 Exact interval calculation over centers

The executed source [round-09/level_all.cpp](round-09/level_all.cpp) uses Q=2^24 for center heights and width numerators, signed 128-bit arithmetic for products, and integer floor/ceiling. The sqrt seeds are corrected by integer square comparisons. Let rt=floor(Q sqrt(3)). Enclose Q U by rounding the floor square root of (rt m^2 Q/2-k^2 Q^2) downward to an even integer ul, and the floor sqrt of ((rt+1)m^2 Q/2-k^2 Q^2) upward by rounding its value plus 2 downward to even uu. Thus ul<=Q U<=uu, both positive. Integer division in the lower/upper radicands preserves outward enclosure; the extra two units cover the upper floor. Rounding U endpoints to even units makes both enclosing halfheight endpoints integral in Q units.

For square widths construct two pointwise bounding profiles. The lower shape uses ul/Q in all three geometric minima and the denominator uu/Q in 3m/(2kU); the upper shape uses uu/Q and denominator ul/Q. Since both halfheight and the min(k,U,...) are nondecreasing in U, these are valid bounds. For p use the exact rational tent with horizontal edge jumps, taking the correct directional limit when the offset is fixed. Otherwise include BOTH limits at a possible uncertain break. At every rational evaluation floor the lower width and ceil the upper width in Q units.

For each of the seven phase expressions, and each sign of approach, construct four offset intervals for n+t-c,n+t+c,n+t-C,n+t+C. Preserve identities such as t=c+H implying t-c=H EXACTLY; for other correlations outward interval relaxation is safe. Subtract an integer phase shift to keep indices small. Choose the integer range containing all occupied slots for every offset in its interval, with extra zeros at ends. Each cumulative sum of a centered width profile w evaluated at j+x for j<=n is piecewise affine in x, possibly with jumps, with breakpoints from the fixed shape's width breakpoints minus integers. Further, prefix sums satisfy S_n(x+1)=S_n(x)+w(n+1+x)>=S_n(x) (all omitted left-tail terms zero). Suffix sums obey the reversed inequality. Hence to bound BOTH prefix and suffix extrema on any interval of x, it suffices to check its first and last unit subinterval, including every width breakpoint and both one-sided limits there. Evaluate the bounding profiles at those finitely many rational points and round sums outward. For a singleton source offset use exactly the specified direction; for a nonsingleton interval including both limits at endpoints is a safe enlargement. For the piecewise-affine bounding profiles, extrema occur at these limits; integer floor/ceiling of each summand provides outward extrema bounds.

For each cut, use the prefix bounds on F_n and also the negative suffix bounds (actual total D is zero). Intersect the two outer intervals. A lower bound on F_n greater than an upper allowed positive capacity, or an upper bound less than a lower allowed negative capacity, excludes the entire center box. Empty interval for F_n also excludes. Individual capacity upper bounds use the nearest possible offset to zero, with the exact source jump direction for singleton offsets. Total zero is justified by the R8 projected Hall condition, not asserted of arbitrary tested candidates.

The center rectangle is recursively bisected with inclusive endpoints, checking vertical overlap, signed support envelopes, edge capacity, and every phase expression. For even m initially all c_abs in [0,W_upper+1/2]; odd m use all discrete quarter-odd values in that interval. The error parameter e lies in [-1,1]; both center signs included. Intersect the derived target center magnitude with its allowed nonnegative support bound. Every unresolved box at the specified cutoff is OUTPUT, never silently excluded. The executed method is rigorous all-center exclusion whenever it succeeds, and tests ALL relevant phase breakpoints, but does not exactly classify the unknown center points inside surviving boxes. An exact alternative would split center space along the affine hyperplanes where these breakpoint expressions enter a width branch, including lower-dimensional coincident-breakpoint strata, then solve the linear inequalities on each such stratum over the real algebraic field. The optional exact 1D odd-center mode in exact_flux.py was started but interrupted; no completion claim for that mode is made.

### 3.3 Completed results

All five complete runs cover disjoint m ranges. Commands and outputs in RUNS.txt and results.tar.gz. Columns: original candidates, passing the integer edge bound, processed center boxes, unresolved boxes, unresolved geometries:
    2..30       268 100 135112 33074 23
    31..100     683 216  53922     0  0
    101..169    641 209  65192     0  0
    170..205    334 109  43720     0  0
    206..242    339 112  50460     0  0
    TOTAL      2265 746 348406 33074 23
The first range uses box-width cutoff 1/64, the others 1/32, in d units. An earlier unsplit full run was interrupted; its partial output is NOT used in these totals. Every range above completed. The 23 residual geometries are
    2,1; 3,1; 3,2; 4,1; 5,1; 6,1; 7,1; 8,1; 9,1; 10,1; 11,1;
    12,1; 12,2; 12,11; 13,1; 13,2; 13,12; 14,1; 14,2; 14,13;
    15,1; 15,2; 16,2.

## 4. EDGE-COVER and VERTEX: all real horizontal parameters, 23 to 8

Use [round-09/edge_cover.cpp](round-09/edge_cover.cpp), with the same interval routines and the 33074 residual center boxes. The horizontal shift variables in separate parent-centered coordinates are r_0=-x_T, r_g=a'-x_T, r_h=b'-x_T. We relax all arithmetic correlations between these three real variables. Every actual nonempty owner has |r_i|<=B+W by horizontal support overlap. This gives a compact outer domain for each.

For a source point (x,y) relative to the source center, vertical coordinates in the target centered frame are Y_i=y+c-C, y+c-C+1, -y-c-C. Square membership gives two linear inequalities
    |U(x+r_i)+kY_i| <= (U²+k²)/2,
    |-k(x+r_i)+U Y_i| <= (U²+k²)/2.
Solving for r_i gives a closed interval. Conversely a target point (x,y) has a possible preimage in the source under label i iff its vertical difference from that image hexagon's center v_i=c-C,c+1-C,-c-C has absolute value <=H and
    |x-r_i| <= B-|y-v_i|/sqrt(3).
The hexagon's horizontal reflection symmetry makes this formula valid also for h. All expressions are outward interval evaluated for the entire center box and U enclosure. A true permissible shift is never lost.

Use 31 hexagon samples (24 quarter-edge points, center, six half-radius points) and 81 square samples (the 9x9 side-coordinate grid). These 112 points belong to the actual closed host polygons for every parameter, not a discretization of unknown shifts. Impose coverage of all samples by at least one label. Additionally intersect label 0's domain with the five top-edge sample intervals when c>=0 throughout the box, and label g's domain with the five bottom-edge sample intervals when c<=-1/2 throughout, by EDGE-OWNER. These are mandatory ownership samples, not merely optional coverage.

For any pair of hexagon vertices whose transformed difference strictly exceeds one square difference-body bound, forbid that pair for that label. For any pair of square vertices whose inverse difference is outside the hexagon difference body, likewise forbid it. In particular opposite square vertices are incompatible with every label by their diameter >2. Use only outward interval strict violation certificates. A sample's permissible interval is intersected with the domain of its label. For each endpoint of these finite closed intervals, take the mask of all sample indices it covers. Any actual shift's covered subset is contained in such a mask (take maximum left endpoint of its covered intervals). Split masks containing a forbidden vertex pair into the two possibilities removing one or the other; preserve mandatory edge samples. This retains a superset of every possible actual owner set. Discard a mask contained in another of the same label, since larger masks only relax coverage/forced-ownership restrictions. If no triple of masks has union all sample indices, no three-shift closed cover satisfying the actual owner constraints can exist anywhere in that center box.

Run ./edge_cover head.csv 64 >cover.csv 2>cover.log. All 33074 input boxes processed, 4250 retained, 8 geometries:
    (2,1) 2448 boxes
    (3,1)   37
    (3,2)    5
    (4,1)  841
    (5,1)   17
    (6,1)  546
    (8,1)  305
    (10,1)  51
No horizontal shift coefficient denominators are bounded or enumerated. Closed point-cover necessity is used, not a claim of sample coverage sufficiency.

## 5. SATURATED-FLUX-SEPARATOR with connected interiors: implemented, no final contradiction

### 5.1 Full slices from support and cyclic rim constraints

The next source [round-09/separator_cover.cpp](round-09/separator_cover.cpp) adds connectedness tests. In either placement form outward eligibility intervals on its vertical coordinate: the three whole-host allowed images or inverse images have known center intervals and halfheights. If exactly one possible label is eligible on an open height interval strictly inside the host, its whole closed slice at an interior height belongs to that label by actual cover. The program subdivides the guaranteed interior height interval at the endpoints of the three outer eligibility intervals and chooses the midpoint of every single-eligible interval. The outer intervals are conservative, so any sole-label conclusion holds for every actual configuration in the center box. This is the support-forced special case of a saturated slice.

For a full interior slice in one regular closed core, each other core's connected interior avoids the slice and lies entirely on one side. Its closure therefore cannot own two sample points on STRICTLY opposite sides. For every such cut use the two masks of sample points proved strictly below/above it (outward sample coordinate intervals). Split any other label's mask meeting both into the two choices deleting the below mask or the above mask. This preserves every actual closed-core ownership, regardless of shared seams. It is the actual connected-interior contradiction of R8 when no mask triple survives, not an assertion that projection-connectedness alone guarantees physical connectedness.

Also check cyclic rim alternation: if A and B each uniquely own two distinct rim points in alternating cyclic order, their relative neighborhoods and connected interiors give a crosscut in A joining its two points with interior in int host and int A. A polygonal path inside the connected open interior, plus two short relative-neighborhood connections, can be simplified to an arc. This separates the two B neighborhoods in the host disk, contradiction. Boundary point uniqueness here follows only when all other label masks exclude the point (actual closed cover). For EDGE-OWNER use the forced edge sample order as unique for this test: all but at most two points of that edge are actually unique, so each distinct marked edge sample can be replaced by an arbitrarily nearby unique point in the edge preserving cyclic order. Its endpoints are certainly in the required owner, and no other uniquely owned marked point can equal one of them. No uniqueness is inferred for other vertices merely from assigning a mask. Enlarge masks conservatively and check alternation only at forced unique points; this cannot remove an actual owner choice. For each pair of labels count cyclic changes after ignoring all other labels: at least four changes gives alternating points.

Run ./separator_cover cover.csv 128 >separator.csv 2>separator.log. Refine all unknown boxes to width <=1/128 in the center parameters. Result: 4250 input, 27890 processed, 12616 unresolved finer boxes, same 8 geometries. The number of boxes increases because subdivision is finer; it is not a count of new candidates. By geometry: 7148,72,8,2751,28,1658,866,85 in the order of §4.

### 5.2 Exact nontrivial LEVEL-FLUX equality detector

The further source [round-09/flux_separator.cpp](round-09/flux_separator.cpp) directly implements the general R8 SATURATED-FLUX implications, not only sole eligibility. The phase and all height offsets are affine in c,C,U with rational coefficients of denominator at most four. Store four times a height offset as integer coefficients of 1,U,c,C. For any box and phase one-sided sign, if the width's branch is guaranteed throughout the box, represent the width exactly after multiplication by the common positive factor 8 k m U. A source width on its interior branch becomes
    16 k m U - 16 k U |offset|,
and a square width becomes
    12 m^2 min(k,U,max(0,W-|offset|)).
Thus each scaled width on a fixed branch is a polynomial of degree at most two in U times the three affine monomials 1,c,C; store its nine integer coefficients. For source horizontal jumps use the correct one-sided branch when the offset is identically +/-H, and otherwise decline classification if the branch may vary; do not assume continuity across jumps. For a square width the branch formulas agree on their shared boundaries; classify only when interval bounds or exact height-expression equalities justify it. All tested residual U enclosures separate U from k. Unknown branches are not assigned fictitious affine expressions.

Use exact symbolic prefix sums or negative suffix sums wherever every contributing width is classified; total D=0 is necessary for a witness. For each cut compare coefficients for each of the four possibilities
    F_n=P_n^+, F_n=Q_(n+1)^+, -F_n=P_(n+1)^-, -F_n=Q_n^-.
Only exact coefficient equality counts, never a floating or interval near-equality. Skip identically zero capacities. By R8 §2.2 such equality in a positive-width one-sided limit forces the corresponding WHOLE closed source/target slice in the g core, including with arbitrary positive-area boundaries. Use the actual affine cut-height interval to form strictly below/above sample masks. If both are nonempty, the cut is at an interior height of the host for every actual parameter in the box. Split label 0 and h owner masks on either placement as above. This handles true cumulative equalities even if more than one label is geometrically eligible.

Run:
    g++ -O3 -std=c++17 flux_separator.cpp -o flux_separator
    ./flux_separator separator.csv 128 >flux_separator.csv 2>flux_separator.log
Result:
    TOTAL input=12616 boxes=12616 survivors=12616 geoms=8
    symbolic_boxes=12198 symbolic_cut_events=102120 new_mask_cuts=27760
The output CSV is byte-for-byte identical to separator.csv. The events count detected positive-width equality cuts with two nonempty opposite sample sides, across phase/sign/cut repetitions; not a count of distinct physical slices or disjoint cases. The new-mask counter counts a detected split not already in the current label-0 cut list. Repeated cut events do not change soundness. No additional geometry is excluded by this particular equality/connectedness integration. The remaining obstacle is obtaining further genuinely physical restrictions on how the interiors connect AROUND the forced slices or other actual seams, or detecting saturation only on lower-dimensional feasible-center loci that are not identically equal over a box. It is not permissible to infer these contradictions solely from the count of detected cuts.

## 6. Exact projected relaxation datum with connected positive-support intervals

Use m=2,k=1, c=0,C=1/3, with
    U=sqrt(2 sqrt(3)-1), H=1, W=(1+U)/2.
The code [round-09/exact_flux.py](round-09/exact_flux.py), mode witness, uses exact rational arithmetic in the field Q(sqrt(3),U). U^2 has a negative conjugate in Q(sqrt(3)), so U is not in that field. Elements are stored as A+B U with A,B in Q(sqrt(3)). The sign of a+b sqrt(3) with opposite-signed terms is determined by the sign of a^2-3b^2 and the sign of a. For A,B of opposite signs similarly compare A^2-B^2 U^2 in Q(sqrt(3)); zero cases and common signs are direct. No numerical comparison is used. Inversion uses the quadratic norm; these operations exactly decide scalar inequalities. Use every phase expression of §3.1, each one-sided limit and all cuts, with a generous finite index range including all occupied levels. The executed exact output:
    m=2,k=1,c=0,C=1/3: exact LEVEL-FLUX True constraints 3166 negative 0.
This is a rigorous datum satisfying the entire projected vertical Hall relaxation, not a claim that physical cover or other R1–R8 necessary arithmetic on a,b is realized by some motions.

More is possible at this datum. For a source plus slot at height y=n+t, let F=F_n, F_prev=F_(n-1), p=p(y-c), q=q(y-C), q_h=q(-y-C), and use p_minus_next=p(-y-1-c). The maximum possible outgoing g mass is
    M_g=min(p, q(y+1-C), F+p_minus_next, F+q_h),
by A_n-B_(n+1)=F and the local endpoint bounds. The minimum outgoing g mass is max(F,0), and the minimum incoming direct g at target y is max(F_prev,0). The minimum incoming g at target -y is max(-F,0). These minima can be attained together at the relevant cut pairs. Once the g masses are fixed, the residual column is a complete 2x2 nonnegative matrix with prescribed row/column masses. An individual entry can attain the lesser of its row and column sums. Consequently
    M_id=min(p,p-F,q,q-F_prev),
    M_h=min(p,p-F,q_h,q_h+F).
These are exact maximum possible masses for that source slot and each allowed label, in the projected relaxation. There is no use of an arbitrary group element rather than an actual label. The other cut choices can independently satisfy R8 (choose minimal pairs).

For fixed datum, all displayed min-arguments are affine between finitely many width breaks of y+n plus/minus centers. The exact script [round-09/witness_support.py](round-09/witness_support.py) partitions at these breaks and intersects each affine strict-positive inequality with its interval, evaluating joins on BOTH sides. Its actual exact output gives the following connected open intervals of source heights with possible positive mass (endpoints interpreted as inside one-sided support, not arbitrary physical ownership of a horizontal edge):
    id : (-1/6-U/2, 1),
    g  : (-1, -1/6+U/2),
    h  : (-1,  1/6+U/2).
Decimal approximations printed only for reading are respectively (-0.95154,1), (-1,0.61821), (-1,0.95154). For each ordinary phase the graph is finite, and a feasible allocation maximizing each individual positive-capacity edge exists by the formulas above and the 2x2 filling rule. Averaging one such allocation per edge yields an allocation positive simultaneously on all edges of positive maximum (zero on the others). The formulas can be chosen piecewise affine on the finite refinement of phases and thus measurably, or use a fixed ordering of greedy residual choices. Accordingly a projected vertical fractional allocation exists with each of these connected positive-support intervals; the image height intervals are their translates or reflections, also connected.

This is a precise obstruction to a proposed proof based solely on LEVEL-FLUX and disconnectedness of the allowed vertical projection. It is NOT a counterexample to the original dissection theorem or to SATURATED-FLUX-SEPARATOR: actual physical slices have horizontal positions, full connected interiors may require specific paths and side ownership, and the datum has not been shown to admit compatible horizontal coefficients or actual piece allocation. It explains why actual contact geometry remains important even after all vertical phases have been rigorously tested.

## 7. Status and concrete remaining target

Out of 2265 prior horizontal geometries 2257 are now excluded (99.6468%). The small-period subfamily is completely settled for m>=11, independent of all horizontal coefficients and parent placements. The remaining 8 geometries have c,C constrained by the exact outer boxes in separator.csv, but these boxes have not been converted to an exact feasible-center decomposition in all dimensions. In particular the requirement of exact all-center classification of every surviving geometry is not fulfilled; this round proves exact all-center EXCLUSIONS of the eliminated geometries and an exact feasible projected datum. The attempted odd-mode exact arrangement run and a denser exploratory cover run were interrupted and not used in any exclusion count. No physical-dissection witness or universal contradiction for the final 8.

A focused terminal step is to keep the horizontal positions of the saturated slices, not merely their height. For each remaining geometry solve the finite piecewise affine center constraints exactly, including coincident-breakpoint strata, then couple saturated whole slices with their actual images/preimages and label-specific finite physical Hall forced regions. A full source or target slice has a precise interval of horizontal positions; the inverse/image of that interval may join other forced boundary sets to make crosscuts even when it is not itself a full opposite-placement slice. Such actual separator paths can impose much stronger restrictions than a connected height projection. This route does not require expanding the other-phase hundreds of millions of candidates. None of these proposed remaining steps is reported as completed.

## 8. Reproducible files and persistence ledger

Research base [R8] 68eca8866e6dea2fc70afd487df9fec2c04f933b. Prior inputs, exact commits on this branch:
- [R1] ROUND-01.md, 0df4e47baa567ccbaa30d21eb673a4b9ef44b59b, core regularization and generic Hall.
- [R2] ROUND-02.md, 9f3f27edeb8765ec788c3fc2e4b232b32f3c6526, proper nondiscrete group classification.
- [R3] ROUND-03.md, 4930f4eca545ecfac044546ed38f7e59182600f7, transverse width and actual rim pairing.
- [R4] ROUND-04.md, 4eac6cda6439be8f27b400b91c6bed31843b7ba1, TRANSVERSE-TWO and direction isolation.
- [R5] ROUND-05.md, 7660410763d7ceb146e5fce88bfbad1e81f67e4b, actual translation subgroup and square translation side.
- [R6] ROUND-06.md, a222b4d8c6a8508e14c9d02973d211365a3a9a67, explicit gap and original compressed list.
- [R7] ROUND-07.md, 96ecb0dfcb9ec6be69c463ee3c145fb0beebbb51, triangle proper-case exclusion and original angle masks.
- [R8] ROUND-08.md, 68eca8866e6dea2fc70afd487df9fec2c04f933b, LEVEL-FLUX, core-supported allocation, saturated flux separator, horizontal phase arithmetic and masks.

New files under round-09/:
    list.py               4e1fc30c289d812193a059273a09d46039539a72
    level_all.cpp         7ef6cbaf0f3b3990f235c767a2435aba107eefee
    edge_cover.cpp        48abd2dd1a51b9988310232288dc47ef0f67c169
    separator_cover.cpp   1c3b5d4f5b626ff75e775fe9fc27d87fe06537d5
    exact_flux.py         dd9aca32aae64a1d48982ab4411672734cbe0472
    witness_support.py    2075cce7fababc574f1ffbb201cd23a10d01ba1b
    RUNS.txt              a009a6467aa1dc6d6d8708694e6315f07204cc43
    results.tar.gz        a5584fce47bef6d4bbe26d56722e6e1dabb05b92
    flux_separator.cpp    c57d2810190d342f145f253e3e4d54792eeb8044
    flux_separator.log    d0e68a4d9276ddcabbdce9cb5ddfb35ec5b1c069
Archive SHA-256 8e14bee49b289812feb23d177b095fbacffd052d0f8ecca20318345127bc8f2b, 217489 bytes. It contains actual complete candidates.csv, all five level interval CSVs and logs, cover.csv and log, separator.csv and log, and both exact witness outputs; all entries were compared against original local bytes after compression. Extract with tar -xzf results.tar.gz. Then reproduce using RUNS.txt; the additional symbolic command is in §5.2. Its CSV is identical to the archived separator.csv, so not stored twice. The supplemental flux_separator.log is stored separately. Incomplete exploratory runs, temporary binaries, and unexecuted hypothetical computations are not included as certified outputs. Text code and logs were verified by exact remote blob readback; archive object ID matched the local Git blob. The committed binary archive was independently fetched with base64 encoding and compared exactly with the complete local base64 bytes (whitespace stripped). Only ROUND-09.md and the ten round-09 artifacts are added to the previous branch. No other branches or ChatGPT-Context are changed.
