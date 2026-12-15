# Wild-boundary Round 06 — certified transverse bounds, exact compressed enumeration, and the horizontal-word bottleneck

2026-12-15 JST. Continuation of [R5]. Paper proofs plus executed integer-arithmetic interval certification and enumeration. No Lean kernel verification or independent referee report. No complete exclusion of the two remaining pairs is claimed.

## 0. Results and limitations

For a hypothetical three-component compact dissection in the proper nondiscrete regime, retain all previous restrictions. The two unordered side-count pairs are triangle–square and square–hexagon. Normalize the nonsquare side length to 1. Normalize the actual motions as in [R5]:
    id, g(x,y)=(x+a,y+d), h(x,y)=(x+b,-y),
with a/b irrational and d>0. No assumption of null piece boundary area, rectifiability, or finite physical multi-sites is made.

**EXPLICIT-TRANSVERSE-GAP.** Triangle–square requires d>1/40=0.025. Square–hexagon requires d>1/2000=0.0005. These bounds are certified over continuous compact parent-geometry boxes by an executed interval subdivision algorithm, using exact fixed-point integer CDF comparisons and support/RMS tests. The tests follow from actual-move AREA-HALL. The floating-point square-root seed in the implementation is corrected by integer comparisons before it can affect a decision; no floating-point tolerance is used in the certificates. The bounds are not asserted optimal.

**ENUM-VERTICAL.** The exact necessary unsigned vertical-geometry list from the new bounds and strengthened actual endpoint conditions is enumerated and saved as round-06/vertical_candidates.csv, with 30,947 data rows encoding all candidates by integer intervals. For triangle the list has 33 periods and 435 unsigned full (period, square orientation) geometries. For hexagon it has 2,743,252 (period, hexagon orientation) data and 5,882,152,704 unsigned full geometries including square orientation. The total unsigned full count is 5,882,153,139. This is a necessary upper list, not a feasibility list, and not a count of distinct values of d alone for hexagon. Sign orientations and placements are accounted for as described in §3. It is compressed because writing billions of expanded records is not useful. Every record is recoverable exactly by the integer formulas.

**RETURN-RIGIDITY.** The square's side t in the actual translation subgroup has perpendicular companion w outside even the real line through w intersected with the rational translation space: no nonzero real multiple of w belongs to V. Therefore every actual same-rim return between w-parallel opposite sides is exactly translation by +/-t. For the other direction there is an explicitly finite set of possible return maps, bounded independently of the horizontal coefficients. More generally the number of possible aligned nonhorizontal return MAPS has a uniform bound. A bound on map types is not a bound on the length of their words in the three permitted moves.

**HORIZONTAL-SEPARATION.** Using compactness of fractional area allocations and the host-only discrete obstruction from [R2], for the finite vertical list the compact fractional-feasible parameter set avoids every rational horizontal shift ratio, including vanishing a or b. For each fixed nonzero integer pair (m,n), |ma+nb| has a positive uniform lower bound on that compact set, provided the set is nonempty. This also gives a uniform irrational-rotation hitting time for any prescribed positive gap size. It does NOT give a bound on rational denominators of a,b in their two-dimensional number-field basis, or a uniform gap size in actual boundary projections.

**CAPACITY-NOT-WORD-BOUND.** An elementary irrational circle example has uniformly bounded integer chain capacities, only four forcing jump points, and required jump-pair displacement of unbounded exponent. Thus a general inference from quotient capacities and the number of forcing jumps to a word-length bound is false, even for a fixed irrational rotation. This is a counterexample to a proposed abstract bound, not a regular polygon dissection witness.

The requested uniform bound on horizontal coefficient denominators or actual contact-path length has NOT been proved. No exhaustive test of all listed vertical geometries against physical Hall and connectivity has been carried out. No genuine noncongruent-host witness is known here. The proper nondiscrete case still has the two side-count possibilities; the full-plane dense case remains outside this round's scope.

## 1. A stronger actual-move displacement inequality

Let A be the common area and define
    F_P(r)= area(P intersect {|y|<=r})/A, r>=0,
the CDF of |y| under normalized uniform area on host P. For negative r define F_P=0.

The three permitted motions change |y| by at most d, as do their inverses. AREA-HALL for compact labels, established in [R5] §2 by the generic finite group-index injection and polygonal approximation of measurable test sets, therefore implies
    F_S(r)<=F_T(r+d),    F_T(r)<=F_S(r+d)             (1.1)
for every r>=0. Indeed the full allowed neighborhood of the source subset {|y|<=r} is contained in the corresponding target subset {|y|<=r+d}. Use the reverse Hall inequality for the other direction. This reasoning does not integrate piece indicators whose boundaries might have positive area.

The inequalities are stronger than the Lipschitz-test bound of [R5] §2. In particular if d<=D, then (1.1) holds with D. They imply quantile displacement at most D: for 0<u<1, define the generalized inverse quantile q_P(u)=inf{r:F_P(r)>=u}. From the two inequalities and right-continuity, q_S<=q_T+D and conversely (or first use u away from plateaus and then pass to limits). Pair the distributions by the common uniform u. Consequently their support maxima differ by <=D, and the difference of their L2 norms is <=D by the triangle inequality on quantile functions. We use these two necessary quick tests as well as (1.1).

### 1.1 Compact orientation and placement boxes

Both id and h owners are nonempty. Let c_S,c_T be the vertical center coordinates and R_S,R_T the circumradii. As in [R5] §4,
    |c_S-c_T|<=R_S+R_T, |c_S+c_T|<=R_S+R_T.
Thus both center coordinates have absolute value <=R_S+R_T.

For triangle side 1 the altitude is H=sqrt(3)/2 and its horizontal base is forced by [R4]. Apex below is equivalent to changing all height signs for the folded distributions. Take base height c in [-2,2]; this includes every base height since R_triangle+R_square+H/3<2. The square center can be taken nonnegative and in [0,2], because its centered projected distribution is even. The square phase is represented by t=sin(theta) in [0,3/4], containing the reduced angle range [0,pi/4]. Write p=s sqrt(1-t^2), q=s t with s^2=sqrt(3)/4. Its cyclic vertex heights relative to center are (p+q)/2,(p-q)/2,-(p+q)/2,-(p-q)/2.

For hexagon side 1 the center coordinates of both parents have absolute values <3; each folded distribution is unchanged by changing its center sign individually. Use both in [0,3]. By hexagon symmetries use theta in [0,pi/6] measured from the vertical of a highest vertex, t=sin(theta) in [0,1/2]. Put x=cos(theta), y=sqrt(3)sin(theta), u=(x+y)/2, v=(x-y)/2. The cyclic vertex heights relative to center are x,u,-v,-x,-u,v. This includes horizontal sides and coincident heights. The square side is s with s^2=3sqrt(3)/2, and its same reduced phase interval [0,3/4] suffices. The folded comparisons do not require a particular relative horizontal placement or sign of the two parent orientations. These boxes are supersets of the allowable configurations; enlarging them is safe.

## 2. Exact interval certificate and reproduction

The complete executed source is [round-06/verify_gap.cpp](round-06/verify_gap.cpp). Compile and run, e.g.:

    g++ -O3 -std=c++17 verify_gap.cpp -o verify_gap
    ./verify_gap 3 40
    ./verify_gap 6 2000

The arguments are nonsquare side count and the denominator of the proposed lower bound. Successful output from the actual runs:

    CERTIFIED pair=3 d=419431/16777216 tested=44125 leaves=22063
    CERTIFIED pair=6 d=8389/16777216 tested=14037469 leaves=7018735

The code rounds the proposed D upward to a multiple of 2^-24, so proving violation for that larger value proves d>1/40 or d>1/2000 respectively. Earlier independent runs with weaker bounds also finished, including triangle 1/1000 and hexagon 1/10000; the above are the bounds used for enumeration.

### 2.1 CDF evaluation

For a uniform point in a triangle with vertex heights l<=m<=u, its height CDF is 0 below l, 1 above u, and on the lower/upper intervals
    (r-l)^2/((m-l)(u-l)),
    1-(u-r)^2/((u-l)(u-m)).
This follows from similarity of the clipped triangle at either extreme, or from barycentric coordinates. If adjacent heights coincide, the empty branch is not used. None of the triangles in the computation has all three projected heights equal: for the original shapes, triangle altitude is positive, and adjacent regular square/hexagon radial vertices cannot both have zero projection along with the center. Quantization errors are much smaller than their uniform nonzero minimum spread. The implementation also handles equality at interval endpoints by its outer comparisons.

A square or hexagon decomposes into four or six equal-area triangles formed by center and consecutive vertices. Its normalized height CDF is the arithmetic mean of these triangle CDFs. The folded CDF is CDF(r)-CDF(-r); there are no atoms because a two-dimensional uniform polygon has no area on any horizontal line. The approximation uses the same uniform barycentric weights with quantized heights, whether or not those quantized heights are realized by an actual geometric polygon.

### 2.2 Rational boxes, quantization, and explicit margins

Use Q=2^24 for fixed-point heights and parameters and M=2^26 for probabilities. Each box is specified by inclusive integer endpoints for its two center/base heights and two sine parameters (one sine coordinate fixed at zero for triangle). Midpoints are rounded to an integer; the maximum coordinate distance from that midpoint to either endpoint is used, so no even-width assumption is needed.

The function root(n) returns the exact integer floor of sqrt(n): its floating-point seed is corrected until a^2<=n<(a+1)^2. All radicands are nonnegative and small enough for the checked integer operations; signed 128-bit products are used for CDF fractions and squared heights. The approximate sqrt(3) is floor(Q sqrt(3))/Q. The approximate cosine is floor(sqrt(Q^2-t_int^2))/Q. Square side approximation is obtained by the integer floor square root of the corresponding scaled area. Its error is <2/Q for both squares: the area error is at most (6/4)/Q plus <1/Q^2, and the square root difference is that error divided by the sum of the true and approximate side lengths, followed by <1/Q rounding. For triangle area the smaller coefficient 1/4 gives the same bound. Each product p,q is rounded by <1/Q; vertex midpoints by <1/Q. Thus the square's midpoint vertex quantization errors are less than 8/Q. The hexagon's cosine, sqrt(3)t and halves yield errors less than 5/Q. The triangle altitude approximation error is less than 2/Q.

For t<=3/4 and s<2, the derivative magnitude of each square relative vertex height s(sqrt(1-t^2) +/- t)/2 is less than 3, since t/sqrt(1-t^2)<=3/sqrt(7). For hexagon t<=1/2 each relative vertex height derivative has magnitude less than 2 (use |d sqrt(1-t^2)/dt|<=1/sqrt(3)). Consequently every true vertex height in a box is within e/Q of its approximation, with e=ce+3te+8 for square, ce+2te+5 for hexagon, ce+2 for triangle, where ce,te are the integer midpoint coordinate radii. The center height of each fan triangle also obeys the bound. Couple exact and approximate distributions using the same fan-triangle index and barycentric coordinates. This gives a pointwise absolute height difference <=e/Q, also for |height|. Thus the true folded CDF at r is between the approximate folded CDF at r-e/Q and that at r+e/Q.

The code triCDF computes the exact floor of M times the approximate triangle CDF by integer division (the upper branch subtracts an integer ceiling). The difference of two floors approximates the corresponding folded CDF numerator with error <1; average the fan numerators and truncate once, giving total error <2 units of M. Therefore a strict comparison of integer folded CDF values separated by more than 4 units is a valid strict comparison for the true distributions with the indicated radius margins. In particular check(a,b,D,r) certifies violation of one of (1.1) for every parameter in the box whenever it returns true.

The quick support test uses the maximum absolute approximate vertex height, which differs from the true support maximum by at most e/Q. The quick RMS test uses
    E(height^2)=(l^2+m^2+u^2+lm+lu+mu)/6
on a uniform triangle, obtained by the barycentric second moments; average the fan values. Integer floor square root of the integer-quotient numerator gives the exact floor of Q times approximate RMS. The true RMS differs by <=e/Q by the barycentric coupling and the L2 triangle inequality. The additional 2 units in the quick comparison safely cover integer flooring. Hence either quick test also certifies violation of a necessary consequence of (1.1).

All quantities stay far below signed 128-bit bounds: Q times heights in these boxes and tested radii are O(10 Q), products for CDF numerators are O(M (10Q)^2), and RMS numerators are sums of at most six quadratic terms of that size. The floating-point seed has no evidential role; the root loops enforce the exact integer result. The only other floating output is a diagnostic on failure.

### 2.3 Exhaustiveness

Start from the entire compact box. For a box test the support/RMS conditions, then the inherited radius, approximate vertex radii, and the fixed rational radius grid with spacing 1/32 from 1/32 to 5. The radius search is only a means of finding a sufficient exclusion: there is no assumption that this grid captures an extremum. If no certificate succeeds, bisect one nonzero coordinate range at an integer midpoint into two inclusive closed boxes with union the parent. The code fails explicitly if it cannot split a nonexcluded box. A successful termination means every leaf was excluded by one of the rigorous inequalities; overlap at box faces causes no coverage gap. The printed counts satisfy tested=2 leaves-1, as expected for a completely processed binary subdivision. This is a finite computational proof with a reproducible checker, not a floating-point optimization or a Lean-checked theorem.

## 3. ENUM-VERTICAL: executed exact enumeration

The generator [round-06/enumerate_vertical.py](round-06/enumerate_vertical.py) was executed with Python exact integers and Fraction arithmetic. It creates [round-06/vertical_candidates.csv](round-06/vertical_candidates.csv) (1,176,116 UTF-8 bytes, 30,947 data rows plus header). Reproduce:

    python3 enumerate_vertical.py vertical_candidates.csv

The CSV is an exact compressed necessary list, using only the displayed bounds and arithmetic filters below. Other [R4–R5] constraints can further remove entries. No candidate is claimed feasible merely by occurring in the CSV.

For each row first reconstruct d and the nonsquare orientation; choose k from its indicated range. The distinguished square side t=(+/-sqrt(s^2-k^2 d^2),k d) lies in the actual translation subgroup for any actual witness, by [R5] §5.1. We choose its sign so t_y>0. The square's other side is a perpendicular vector of equal length. Both signs of t_x may be included when reconstructing oriented configurations. The nonsquare orientation can be reduced as stated below up to polygon symmetries and a simultaneous reflection of the whole coordinate frame; reconstruct both signs of the square angle relative to that frame. Translation of either parent is not listed; it is still continuous (triangle base residue additionally constrained). Counts are unsigned geometries parameterized by k, not counts of feasible oriented placements or motions.

Every candidate below has d^2 rational in the chosen normalization. Because s^2 is a positive rational multiple of sqrt(3), cos(2 theta_square)=1-2 k^2 d^2/s^2 has a conjugate >1. If theta_square were a rational multiple of pi its doubled-angle cosine would be a real cyclotomic element all of whose conjugates are in [-1,1]. Thus these square orientations are automatically irrational angles; equality k d=s or zero horizontal component cannot occur. The integer conditions use strict k d<s.

### 3.1 Triangle

[R5] gives d=H/N=sqrt(3)/(2N), N a positive integer, and k positive integer with k d<s. The explicit bound requires N<20sqrt(3), so N<=34. The square condition is exactly
    3 k^4<N^4.
For each N the maximum k is floor fourth-root((N^4-1)//3), computed using two integer square roots. N=1 has no k. Thus the periods present are N=2,...,34, and the number of unsigned full geometries is 435. The CSV triangle rows give N and the complete k interval. Triangle orientation has horizontal base and either apex direction (global sign). No relative base position is inferred.

### 3.2 Hexagon with non-reflection-invariant side directions

Here reduce its phase to 0<theta<pi/6 as in §1.1; put X=cos(theta)/d, Y=sqrt(3)sin(theta)/d. Then 0<Y<X.

Strengthen [R5] §5.3 in this open angle range. The hexagon direction set is disjoint from its reflected direction set, since their equality would require theta=0 or pi/6 in the reduced range. The full direction families of the two parents are disjoint by [R4]. Hence every nonhorizontal interval match of the hexagon stays within that hexagon and is a translation in the ACTUAL Lambda of [R5] §1. For each direction the opposite-edge endpoint equation in the group algebra on R^2/Lambda is
    (delta_[v]-delta_0)(delta_[n]-delta_0)=0
for its side vector v or apothem-diameter normal n. In any abelian group, even with torsion, this particular two-factor equation implies [v]=0 or [n]=0: it says the positive two-atom multisets {[v+n],0} and {[v],[n]} are equal. The occurrence of zero on the first side forces it on the second. Thus v or n ITSELF belongs to Lambda, not just a multiple. Its vertical projection is in dZ.

Using the cyclic vertex heights x,u,-v,-x,-u,v of §1 (here v denotes the scalar height, not the side vector), the three direction pairs of possible absolute vertical projections divided by d are
    (X-Y)/2 or (3X+Y)/2,
    X or Y,
    (X+Y)/2 or (3X-Y)/2.
For each pair at least one option must be an integer. If X is an integer, the first or third pair forces Y integer of the same parity. If X is not an integer, Y must be integer by the middle pair, and only the normal choices in the other pairs are possible, forcing 3X integer of the same parity as Y. In either case write J=3X, then J,Y are positive integers with J congruent Y mod 2 and 3Y<J. Conversely these integer restrictions are exactly the listed VERTICAL option restrictions (not the horizontal option requirements).

Put D=J^2+3Y^2. From cos^2(theta)+sin^2(theta)=1,
    d^2=9/D,
    cos(theta)=J/sqrt(D), sin(theta)=sqrt(3)Y/sqrt(D).
The period bound is D<9*2000^2. The square condition is 12 k^4<D^2. For each J the possible Y values are one parity interval, restricted by 3Y<J and D<=9*2000^2-1, with any initial kmax=0 values removed (kmax is monotone in Y). Thus a row stores J, first and last Y, step 2, number of Y values and sum of their kmax. For each Y in the row take k=1,...,floor fourth-root((D^2-1)//12). This is a disjoint compressed enumeration, not a rounding of an angle grid. The pair (d,theta) determines J,Y uniquely. Counts: 5,994 rows, 2,718,332 (d,theta) entries, 5,841,985,180 unsigned full geometries.

### 3.3 Hexagon at the two reflection-symmetric phases

At theta=0 (highest vertex vertical), X=1/d,Y=0. The [R5] actual endpoint multiplier <=4 is retained because reflected and original direction sets now coincide. From the first direction option, there is m in {1,2,3,4} with m X/2 or 3m X/2 integer. Both possibilities are contained in
    X=2n/(3m), n positive integer, m=1,...,4, X<2000.
The generator enumerates the reduced rational numbers without duplicates. With X=P/Q in lowest terms, d=Q/P and square condition 4 k^4 Q^4<27 P^4. (Q here is the denominator, unrelated to the fixed-point scale of §2.) Store P,Q and the complete k interval. Counts: 17,994 periods, 29,002,775 unsigned full geometries. This deliberately uses a superset of the simultaneous multiplier restrictions for this endpoint phase.

At theta=pi/6 (horizontal sides), X=Y=sqrt(3)/(2d). The horizontal jump control of [R4] §2.1 gives apothem diameter sqrt(3) in (d/2)Z, hence 4X=N integer. Thus
    d=2sqrt(3)/N,   N^2<12*2000^2,
    64 k^4<3 N^4.
Store N and the complete k interval. Counts: 6,926 periods, 11,164,749 unsigned full geometries. Again this is a necessary list, not a test of all other direction conditions.

### 3.4 Executed results and CSV contract

The actual generator output is:

    triangle 33 33 435
    hex-vertex-up 17994 17994 29002775
    hex-side-horizontal 6926 6926 11164749
    hex-generic 5994 2718332 5841985180
    total 30947 2743285 5882153139

Columns are number of compressed rows, number of (d,nonsquare reduced orientation) entries, number of unsigned full geometries. For generic hexagon the CSV second_min,second_max,step specify Y, and k is recovered by the formula in §3.2. For the other three families second_min,max,step specify k directly; first,den give N or P,Q as defined above. All arithmetic is exact; expanded records would be billions, so the complete CSV is stored in this compact interval form. The exact count of unsigned hexagon full geometries is 5,882,152,704, and the triangle count is 435. Sign choices, actual group shifts and placements are not included in those counts.

## 4. RETURN-RIGIDITY: uniform map types, not uniform word length

For both pairs every d^2 is rational by §3, and s^2 is a positive rational multiple of sqrt(3). Write the square side t=(u,kd) in Lambda, with k>0 and u!=0, and its perpendicular side w=(-kd,u). Set U=u/d. Then
    U^2=s^2/d^2-k^2=gamma sqrt(3)-k^2
with positive rational gamma. The conjugate in K=Q(sqrt(3)) is negative, so U not in K and U^2 not rational. From [R5] §5.4 the horizontal Q-span is Q u+Q c for a nonzero nonsquare horizontal component c. In the triangle case c=1/2 and c/d in K. In the hexagon case the selected vector's vertical coordinate system and the formulas of §3 also give c/d in K, since cos(theta)/d and sqrt(3)sin(theta)/d are rational and all normalized vector components in vertex axes are in K. Put C=c/d in K, nonzero. Thus V/d has horizontal coordinate space Q U+Q C and vertical coordinate space Q.

Suppose rho w belongs to V for a real rho. Its normalized vertical component r=rho U is rational. If r!=0 then its horizontal component -r k/U belongs to Q U+Q C, implying 1/U=alpha U+beta C for rationals alpha,beta. Multiplying by U gives 1=alpha U^2+beta C U. If beta!=0 then U belongs to K, contradiction. If beta=0 then U^2 is rational, contradiction. Thus r=0, and rho=0. We have proved V intersect R w={0}, stronger than w not in V.

By [R4] the square's reflected directions are disjoint from its own directions and from the other parent family. For an actual finite return between nonhorizontal square rim intervals as in [R3,R5], the map is therefore a translation between the opposite sides. For the w-parallel pair its offset is +/-t+rho w and belongs to Lambda subset V. Hence rho=0. EVERY such return map is exactly +/-t, with the same endpoint position along the side. This statement does not require a uniform contact word or continuity of which word realizes the return.

For the t-parallel opposite sides choose orientation of the return so its displacement is w+rho t. An overlap of the relative interiors of the two equal-length intervals requires |rho|<1. The vertical component is j d for an integer j, so
    rho=(j-U)/k,
    displacement/d = ((j/k)U - s^2/(k d^2), j).
In particular |j-U|<k, giving fewer than or equal to 2k+1 possible translations (the nonempty interval overlap case even allows the slightly sharper bound). The period lower bound and k d<s bound this number uniformly over all data. These are potential offsets; membership in Lambda and actual realization still require checks.

There is also a coarse uniform bound on actual aligned nonhorizontal affine maps between ANY ordered pair of host sides. With nonsquare side 1, both y centers are bounded by R_S+R_T<3, all vertex heights have absolute value <6, and the maps have y-> +/-y+jd. If they align and overlap the bounded segments, |j|d<12, hence |j|<24000 by the weaker of the two explicit bounds. For each vertical sign and j the nonhorizontal line equation fixes the horizontal shift uniquely. There are finitely and uniformly many such affine maps per side pair. This concerns only map types, not the number of possible group words or length of the actual alternating paths.

### 4.1 Why a map count does not yet give a denominator bound

For example in triangle the square side u and the triangle horizontal vertex difference c=1/2 are Q-independent. For any genuine witness both are actual integer combinations of a,b (u from t in Lambda and c from actual triangle vertex orbits). Write u=p a+q b, c=r a+s b, p,q,r,s integers, with ps-qr nonzero. Then a,b are rational combinations of u,c with denominators dividing |ps-qr|. A uniform bound on those exponents would give a denominator bound immediately, but knowing that the physical return map is one of finitely many maps with bounded displacement does not bound its exponents in an irrational horizontal shift group. [R5] CONTACT-PATH gives a LOWER bound on the number of edges in terms of the exponents, not an upper bound.

## 5. HORIZONTAL-SEPARATION and the remaining uniform-gap obstacle

This is an additional compactness restriction on the allowed horizontal data. Fix one enumerated vertical geometry and sign choices. Choose horizontal origin at the source center. Nonempty id, g and h cores imply bounded target horizontal center, |a|,|b|<=2(R_S+R_T), and the vertical center bounds already used in §1. Consider the compact parameter box with these bounds, retaining only data admitting a FRACTIONAL area allocation for id,g,h. The finite directions in this box are those of the fixed geometry; if their full reflection families intersect discard it first by [R4]. The fractional criterion of [X1] §3 (extended to compact labels by [R5]) is necessary for an actual witness.

This fractional-feasible set is closed. In fact represent the allocation by three positive finite measures mu_i supported on the source host, with sum the Lebesgue area measure restricted to that host and sum of their individual pushforwards equal to the target area measure. All are supported in a fixed compact rectangle and have masses <=A. Given converging parameter data, pass to a weakly convergent subsequence of these three measures (compactness of bounded positive measures on a compact set). The parent area measures converge weakly by the continuous dependence of a fixed regular polygon on rotation/translation. The maps converge uniformly on the rectangle, so the pushforwards also converge weakly. Nonnegative limiting measures have the two required sums and are automatically dominated by source area. This is again a fractional allocation, possibly with some zero labels. Thus closedness does not require persistence of connected interiors.

No data in this fractional-feasible compact set can have ma+nb=0 for any nonzero integer pair (m,n). Such a relation, including a=0 or b=0, makes the relative group discrete, because its horizontal shifts are a discrete cyclic subgroup (or zero) and vertical affine parts are +/-y+jd with d>0. Its translation lattice has rank one or two. Fractional allocation gives equality of the locally finite HOST orbit sums a.e.: sum the two allocation identities over the discrete group, reindex each label by its actual motion, and use domination by host area to interpret densities. No boundary regularity of a limiting piece is needed.

The full reflection direction families of the two hosts are disjoint for the retained fixed geometry. Distributional gradients of the two locally finite host sums separate by directions exactly as in [R2] §§2–3; hence each sum individually has zero gradient and is constant. Rank one is impossible by bounded transverse support. In rank two the group has reflection linear part R and the periodic projected-area identity and reflection trace argument of [R2] §3.4.1 and §3.4.3 apply. They concern the constant host orbit sums alone, not the number or connectivity of limiting allocation labels. They force the squared side ratio to be totally positive in a real cyclotomic field. Neither (3,4) nor (4,6) is a scale exception of [CORE] §6, so this is impossible. The argument applies also if an allocation label in the limit has zero mass; the group of the specified maps still yields the orbit-sum identity.

Consequently the compact fractional-feasible set, if nonempty, is separated by a strictly positive distance from each fixed closed relation ma+nb=0. There are finitely many vertical geometries and sign choices, so for each fixed nonzero (m,n) the same statement is uniform across that finite union. In particular |a|,|b| have positive lower bounds there. No numerical evaluation of these horizontal separation constants is supplied. The statement is stronger than simply assuming a/b irrational pointwise, but the constants depend on (m,n), and no uniform lower bound over ALL integer pairs is possible for an irrational ratio.

Moreover, for any fixed eta>0, irrational rotations by b/a mod 1 throughout this compact feasible parameter set admit a uniform finite hitting-time bound for intervals of circle length eta. Indeed each individual irrational rotation has a finite initial orbit that is eta/2-dense; this strict coverage property persists for nearby rotation numbers. Compactness gives a finite subcover, hence a uniform maximum of the initial orbit lengths. The lower bound for |a| makes b/a continuous on the compact set.

This yields a conditional contact-path bound: if one could find, on the transverse orbits needed for the independent return offsets, a horizontal projected boundary gap of circle length at least a fixed eta>0 uniformly across witnesses, then SLICE-FINITE [R3] would bound the range of the b-exponent uniformly by that hitting time. The number of possible m indices per fixed b-exponent is uniformly bounded by the bounded host x ranges and the positive lower bound for |a|; the number of transverse levels is uniformly bounded by the explicit d lower bound. Multiplying these bounds and the two placement tags would bound the size of actual contact components and the alternating-path length, hence the relevant exponent determinants as in §4.1. But SLICE-FINITE supplies only a gap for each witness and each good transverse orbit, not a uniform positive gap across witnesses. Connectedness alone has not yet been converted into that missing uniform gap or an alternative word-length bound. No such unconditional bound is asserted.

## 6. CAPACITY-NOT-WORD-BOUND: a limitation of an abstract quotient argument

The following example shows why simply counting jumps and bounding the integer capacity in TORUS-CHAIN-HALL cannot by itself prove a word bound. It is an abstract circle-chain example, not a regular parent geometry or a dissection.

Fix the irrational rotation alpha=sqrt(2)-1 on R/Z. For arbitrarily large even q choose coprime integers p,q with |alpha-p/q|<1/q^2. Explicitly take P+q sqrt(2)=(3+2sqrt(2))^r, r>=1, and p=P-q. Then P^2-2q^2=1, q even, P odd, gcd(P,q)=1 and the approximation inequality follows by rationalizing the difference. Let I be the indicator of the half-circle [0,1/2), and put
    N_q(x)=sum_(j=0)^(q-1) I(x-j alpha).
For the rational rotation p/q, the q distinct samples form a uniform grid and their half-circle count is exactly q/2 (q even). Each irrational sample differs from the corresponding rational sample in circle distance by <1/q. A change in the half-circle count requires a rational sample within distance 1/q of one of its two endpoints; each such neighborhood contains at most three grid points (for very small q the same bound is safe). Thus |N_q-q/2|<=6 uniformly in q and x.

Set C_q=N_q-q/2+6, so it is integer-valued with 0<=C_q<=12. The telescoping difference is
    C_q(x)-C_q(x-alpha)=E_q(x):=I(x)-I(x-q alpha).
Take P_q=12, Q_q=12-E_q. Both are nonnegative integer capacities, and C_q is a solution of the chain equation and capacity bounds of [R5] §6.1 (with alpha as one forward step). Yet E_q has four jumps. Their positions 0 and q alpha form one actual rotation orbit, and 1/2 and 1/2+q alpha form another; the two orbits are disjoint since alpha irrational. Each orbit has a positive and a negative jump, and its pair displacement requires exponent exactly +/-q by irrationality. Hence the necessary orbit-pair exponent can be arbitrarily large despite fixed rotation, fixed bound 12 on C, and only four forcing jumps. The example does not satisfy the specific polygonal lifted geometry and does not show unbounded word length in actual regular-polygon witnesses. It proves that the abstract finite capacity criterion needs additional geometric/connectedness information before it can furnish the desired uniform bound.

## 7. Status and concrete next proof target

The explicit bounds and exact compressed enumeration fulfill the first quantitative finite-vertical task. They do not complete the horizontal finite reduction. The 435 triangle geometries are now a relatively small list for a next exact physical-move study; the hexagon upper list is much larger, and further arithmetic/Hall pruning should precede full expansion. Use exact finite vertical-level Hall (thin neighborhoods of the levels t+jd and -t+jd with id,g,h adjacency), actual parent positions, and the mandatory unique three triangle tip cones. For hexagon use opposite square-corner ownership and actual difference-body coverage. None of those tests has yet been exhaustively performed on this new list.

The new map rigidity of §4 and compact horizontal separation of §5 give a precise missing ingredient for a word-bound route: a uniform gap in actual contact projections or another geometric bound on the relevant alternating-path exponent counts. The abstract example in §6 rules out inferring this only from a bounded integer chain capacity and a bounded number of forcing jumps. No actual path bound, horizontal denominator bound, complete elimination of either side-count pair, or noncongruent-host counterexample is claimed.

## 8. Source and persistence ledger

- [R1] [ROUND-01.md, 0df4e47baa567ccbaa30d21eb673a4b9ef44b59b](https://github.com/tara-sooo/math/blob/0df4e47baa567ccbaa30d21eb673a4b9ef44b59b/research/regular-polygon-dissection-wild-boundary/ROUND-01.md), regularization, generic group-index injection.
- [R2] [ROUND-02.md, 9f3f27edeb8765ec788c3fc2e4b232b32f3c6526](https://github.com/tara-sooo/math/blob/9f3f27edeb8765ec788c3fc2e4b232b32f3c6526/research/regular-polygon-dissection-wild-boundary/ROUND-02.md), §§2–3 host-only discrete orbit sums, periodic projected area and reflection trace; §§4–5 WILD-LOCUS and proper nondiscrete group.
- [R3] [ROUND-03.md, 4930f4eca545ecfac044546ed38f7e59182600f7](https://github.com/tara-sooo/math/blob/4930f4eca545ecfac044546ed38f7e59182600f7/research/regular-polygon-dissection-wild-boundary/ROUND-03.md), §§2–3 SLICE-FINITE and actual nonhorizontal interval pairing.
- [R4] [ROUND-04.md, 4eac6cda6439be8f27b400b91c6bed31843b7ba1](https://github.com/tara-sooo/math/blob/4eac6cda6439be8f27b400b91c6bed31843b7ba1/research/regular-polygon-dissection-wild-boundary/ROUND-04.md), TRANSVERSE-TWO, isolated direction families, horizontal jump controls.
- [R5] [ROUND-05.md, 7660410763d7ceb146e5fce88bfbad1e81f67e4b](https://github.com/tara-sooo/math/blob/7660410763d7ceb146e5fce88bfbad1e81f67e4b/research/regular-polygon-dissection-wild-boundary/ROUND-05.md), §§1–7 canonical motions and actual translation subgroup, area Hall, compact parameter bounds, FINITE-VERTICAL, TORUS-CHAIN-HALL, CONTACT-PATH. New §2 uses exact CDF inequalities instead of evaluating its 20-moment minimization.
- [CORE] [ROUND-02-AUDITED-PROOF.md, 7c81e7f8259201c8be2b99eb5747b91df483d434](https://github.com/tara-sooo/math/blob/7c81e7f8259201c8be2b99eb5747b91df483d434/research/regular-polygon-dissection-core/ROUND-02-AUDITED-PROOF.md), §6 negative-conjugate test.
- [X1] [Breakthrough ROUND-01.md, b3d9265ae2b6d92f660348950c5caf67cb36e84f](https://github.com/tara-sooo/math/blob/b3d9265ae2b6d92f660348950c5caf67cb36e84f/research/regular-polygon-dissection-breakthrough/ROUND-01.md), §§2–3 AREA-HALL and fractional allocation.

Executed artifacts in round-06:
- verify_gap.cpp: Git blob f0e69dc0d592332b9ff6d23838a872e0765d7a5d; SHA-256 c47b63abb0fa53744f7ecea807b245d7b65fe7ac325e9d90059ba8253d164ba8.
- enumerate_vertical.py: Git blob 943f873406866c465f301a21f6088c14ea79e1fc; SHA-256 06b23e7286787d2f00900536e5b37c206cf9c7171935b9d67e18ac932852fa8e.
- vertical_candidates.csv: Git blob 9492f816f20c4a42035c5ca4ccc2af1ca70e0859; SHA-256 7c63032f93e041a61c8dd61631528cd1833041c50e3f77590556f83a5f730c31. Independently regenerated through exact integer operations before GitHub blob write; its blob hash matched the local Python output and full remote blob readback.

Exploratory floating-point optimizations were used only to choose possible gap thresholds, not in any proof. Successful integer certification and enumeration were actually executed; the code, complete compressed data and proof are included. The entire preceding branch at 7660410763d7ceb146e5fce88bfbad1e81f67e4b is preserved. Only the Round 06 file and its three dependent artifacts are added; no changes to other branches or ChatGPT-Context.
