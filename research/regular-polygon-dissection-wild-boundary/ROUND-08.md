# Wild-boundary Round 08 — exact vertical flux, saturated-cut separators, and symmetric hexagon pruning

2026-12-15 JST. Paper proofs and executed exact integer interval certificates. Continuation of [R7]. The model remains finite compact labels, exact closed covers, disjoint ambient interiors in both placements, individual Euclidean isometries including reflections, and total number N_int of interior connected components. No null-boundary, Jordanity, rectifiability or finite physical seam assumption is added.

## 0. Results and exact status

Restrict to the only remaining proper nondiscrete translation-closure pair, square–hexagon. Normalize hexagon side to 1, common area A=3sqrt(3)/2, square side s=sqrt(A). Normalize the actual three motions, with hexagon as source, to id, g(x,y)=(x+a,y+d), h(x,y)=(x+b,-y), d>0, a/b irrational, as in [R5,R7]. All three interiors are connected and all three cores regular closed after [R1]. The R7 triangle-square proper nondiscrete exclusion is unchanged.

New results:
1. **LEVEL-FLUX.** Exact necessary and sufficient inequalities for the VERTICAL projected fractional Hall graph: collapse the reflected two-level columns and test one cumulative flux against two local capacities. This is a linear-time test in the number of levels, with no maximum-flow solve; for fixed geometry and centers it suffices to test finitely many phase breakpoints and one-sided limits. Sufficiency is for the vertical capacity relaxation only, not for physical allocation.
2. **CORE-SUPPORTED-ALLOCATION and SATURATED-FLUX-SEPARATOR.** An actual compact dissection admits a fractional area allocation supported on the actual closed cores, even if their boundaries have positive area. An exact saturated nonzero vertical flux can therefore force a whole physical closed slice in the direct-translation core, in either placement. This is a genuine separator for the other two connected interiors. Vertex ownership and local cones can then be used without Jordan boundary assumptions. A jump version applies to the horizontal-sided hexagon.
3. **HEX-ENDPOINT-ARITHMETIC and HEX-NORMAL-LATTICE.** Sharper exact period restrictions for the two reflection-symmetric hexagon phases and their center residues; for the generic hexagon every apothem-diameter normal vector belongs to the ACTUAL translation subgroup, hence its standard triangular tiling lattice is contained therein. This does not identify the whole nondiscrete translation group with that lattice.
4. **OUTER-SLICE-CAPACITY.** A center-independent algebraic inequality bounds the square phase by the hexagon's outer shoulder width and d. In the horizontal-sided hexagon family it proves the uniform strict period bound d>1/140 (unit hexagon side) by an elementary second-moment argument, and sharply restricts k. No computational enumeration is needed for this theorem.
5. **BULK-REFINE.** Central symmetry yields an exact variance and support constraint, permitting analytic contraction of the center interval. One-sided symmetric-band Hall cuts plus refined angular boxes and the new arithmetic bounds reduce R7's 1,359,630,686 unsigned full geometries to **667,399,121**, a further 692,231,565 removals (50.9132%). The horizontal-sided family falls from 969,280 to 2,265 (99.7663% removed). Parent-period/hexagon-angle entries actually fall to 2,093,969, from 2,743,252. These are compressed upper-list counts, not feasible motions or distinct period counts.
6. An executed diagnostic on all 14 remaining large-period unsigned geometries d>=1/2 (after the new endpoint arithmetic) combines sampled LEVEL-FLUX, exact two-way 112-point cover and vertex-pair ownership incompatibilities. At cutoff 1/16 in d-normalized center variables it leaves 4,684 boxes and all 14 geometries. No geometry is declared excluded by this diagnostic. Its code and all residual boxes are preserved.

No mandatory nontrivial saturated cut has been proved to exist for every residual square-hexagon witness, so the structural separator has NOT closed the pair. No uniform horizontal word/denominator bound, actual witness, or unrestricted main theorem N_int>=4 is claimed. Full-plane dense relative groups are outside this round. New mathematics is paper proof and reproducible exact integer computation, not Lean verification or independent refereeing.

## 1. LEVEL-FLUX: exact projection criterion for three moves

Let S be hexagon and T square in the canonical relative coordinates. Denote their horizontal section widths by w_S,w_T. Fix t in (0,d/2), put y_n=nd+t for integers n, and form the two distinct slots y_n and -y_n in column n. All the vertical levels of this dihedral transverse orbit occur once; signed labels are kept separate. Let
    P_n^+ = w_S(y_n),  P_n^- = w_S(-y_n),
    Q_n^+ = w_T(y_n),  Q_n^- = w_T(-y_n).
Both arrays have finite support. The allowed moves id and h stay in the same column (id preserves the sign, h swaps it); g advances the plus slot n to n+1 and the minus slot n to n-1.

As in R7 §2, applying the actual-move AREA-HALL of R5 to disjoint narrow height strips and letting their width tend to zero gives the finite projected weighted Hall inequalities for every finite subset at continuous width heights. One-sided limits apply at horizontal rim jumps. Reverse Hall likewise holds, so the total masses are equal. The finite weighted matching criterion follows from max-flow/min-cut; alternatively it is the following exact elementary formula.

Define
    D_n=P_n^+ + P_n^- - Q_n^+ - Q_n^-,
    F_n=sum_(j<=n) D_j,
    L_n=min(P_(n+1)^-,Q_n^-),
    U_n=min(P_n^+,Q_(n+1)^+).
The graph admits a nonnegative real-capacity allocation if and only if
    sum_n D_n=0,       -L_n<=F_n<=U_n  for all n.             (1.1)
Proof: let A_n be g mass from plus n to plus n+1, B_n be g mass from minus n to minus n-1. The column balance is
    D_n=A_n+B_n-A_(n-1)-B_(n+1).
Sum from below the support: F_n=A_n-B_(n+1). The individual source and target slot capacities give (1.1). Conversely take A_n=max(F_n,0), B_(n+1)=max(-F_n,0). Each respects both its endpoint capacities. After subtracting outgoing and incoming g flows, in each column both remaining source and remaining target masses are nonnegative with the same sum. The complete two-by-two matrix of allowed id/h edges can distribute them (greedy nonnegative row/column filling). This proves sufficiency, independently of the existence of actual horizontal matching or connected pieces.

The functions P,Q and F are piecewise affine in t, with finitely many breakpoints at the vertex height residues (including reflected ones). For a fixed configuration all inequalities in (1.1) are linear on intervals between these breakpoints: replace each min bound by its two separate inequalities. It is necessary and sufficient to check both one-sided endpoint limits on each interval, and the equality of total masses there. At t=0,d/2 the slots may coincide physically; use formal distinct slots in the prelimit, not identification of their limiting numbers. Thus no phase sampling is needed in the exact theoretical criterion. For fixed orientations and period, the breakpoints are affine functions of the two center heights modulo d. In a bounded center rectangle, a finite polyhedral refinement fixes their order and their integer period indices, and each breakpoint test then gives linear inequalities in centers (slopes are fixed algebraic coefficients). This gives an exact all-center vertical relaxation algorithm; it has not been exhaustively run on the remaining list.

## 2. Actual cores, equality cases and internal connectedness

### 2.1 CORE-SUPPORTED-ALLOCATION

An ordinary fractional allocation supported only in S intersect f_i^-1 T need not tell us anything about the actual wild cores. We prove the stronger statement: if closed regular cores C_i form an actual dissection, there are positive measures mu_i dominated by area, supported in C_i, such that
    sum_i mu_i = area|S,   sum_i (f_i)_*mu_i=area|T.
In particular their Lebesgue densities give a measurable allocation with the same individual allowed maps; densities are 1 a.e. in the respective core interior. This does not say that the overlapping boundaries have zero area.

Use the dense invariant generic set of R1 §2 and the Følner sets of R5 §2. For compact A subset S define the closed restricted neighborhood N(A)=union_i f_i(A intersect C_i). For a compact polygonal test A the finite generic injection yields
    sum_(g in F) 1_A(gx) <= sum_(q in union_i f_i F) 1_N(A)(qx).
Away from the finitely many transformed boundaries of A, the left side is locally constant; the right side is upper semicontinuous, being a finite sum of indicators of closed sets. Density therefore extends the inequality off those null polygon boundaries, even if N(A) has a positive-area boundary. Integrating and taking the Følner ratios gives area(A)<=area(N(A)). For arbitrary compact A take nested compact dyadic square unions intersected with S decreasing to A. Their neighborhoods decrease to N(A): for membership in every nested neighborhood, compactness and finitely many labels supply a limiting preimage with one fixed label. Continuity of finite measure from above proves the compact Hall condition.

For completeness construct the coupling on the closed compact relation
    R = union_i {(x,f_i x): x in C_i}.
Partition S,T into finite half-open dyadic cells with zero-area cell boundaries, using their closures for the relation test. Put an edge between cells whenever their closures have a pair in R. Any union of source cells has the same area as its closure; the preceding compact Hall condition supplies enough area capacity in its neighboring target cells. Finite transportation gives a full nonnegative flow (real capacities, max-flow/min-cut). On each edge take the product of the two normalized cell area measures with mass the edge flow. The resulting coupling has exact area marginals; its support lies within O(mesh) of the closed relation. Take a weak limit on the compact product: marginals remain unchanged and the limit is supported in R. Split it among the three graphs (they are disjoint here, since 0,a,b are distinct horizontal shifts); first marginals of the split measures are mu_i. Since their sum is area|S, each is dominated by area and supported in its closed core. This proves the claim. No integration over a possibly measure-zero dense generic set was used.

### 2.2 SATURATED-FLUX-SEPARATOR

Integrate the densities of §2.1 on horizontal slices. Fubini and the target marginal equation yield actual nonnegative level flows for almost every phase t and all finitely many occupied slots. They satisfy F_n=A_n-B_(n+1) and the bounds used in §1. If at a phase or one-sided limiting phase t0 a positive capacity is saturated, the following implications hold:
    F_n=P_n^+>0     => C_g contains the whole source slice y_n;
    F_n=Q_(n+1)^+>0 => g C_g contains the whole target slice y_(n+1);
    -F_n=P_(n+1)^->0 => C_g contains the whole source slice -y_(n+1);
    -F_n=Q_n^->0     => g C_g contains the whole target slice -y_n.        (2.1)
For a one-sided limit the indicated slice is the limit of the corresponding host slices from the tested side. At an interior height this is the physical entire closed slice. At a horizontal supporting edge approached from inside it is likewise the entire edge.

For instance F_n=P_n^+ at the limit forces A_n>=F_n and A_n<=P_n^+ on generic phases, so its mass tends to the full width. Were an interval of positive length in that limiting host slice missing from C_g, closedness would give a small open rectangle missing from C_g and meeting nearby host slices in length bounded away from zero. This follows from continuity of convex polygon slice endpoints at interior heights, and from the inside limit at a horizontal edge. The support and domination of mu_g would contradict full limiting width. Any missing point of a nondegenerate closed interval provides such a relative subinterval, even at an endpoint. The other three cases use the same argument on the image allocation or opposite slot. A zero-width saturation gives no separator. This is why the new conclusion is valid even for positive-area wild seams; simply treating the length of all overlapping closed core slices as additive would not suffice.

If a full interior-height slice of one host is contained in one regular closed core, each of the other two connected interiors lies entirely on one side. Indeed their interiors avoid the whole blocking core by regular closedness and disjoint interiors, and a continuous y-coordinate on a connected set cannot cross the missing height. Their closures cannot contain a point strictly on the other side. Hence:
- if a specified other label is forced by coverage or vertex ownership on both sides, contradiction;
- if there are forced nonblocking points on both sides, exactly one of the other two labels can occur on each side;
- in the latter situation, two required nonblocking vertices on the same side whose pair is incompatible with any one remaining label give a contradiction.

For the square, opposite vertices cannot be in one core because their distance sqrt(3sqrt(3)) exceeds the unit hexagon diameter 2. More generally a pair of vertices can share a label only if its transformed difference lies in the corresponding difference body of the other host (and the original difference lies in its own). A uniquely-owned vertex has a whole relative host neighborhood in its closed core by compactness of the other cores. Thus its full local cone after the specified motion must lie in the receiving host cone. In particular a uniquely-owned 120-degree hexagon vertex cannot be sent to a 90-degree square corner. These constraints combine with (2.1) without treating all vertices as uniquely owned. There is no triangle-style unique ownership of all six hexagon tips.

### 2.3 Jump cuts and the remaining terminal problem

At a discontinuity in the limiting width data define F_n^-,F_n^+, etc. from the two sides. Necessarily
    F_n^+ - F_n^- <= U_n^+ + L_n^-,
    F_n^- - F_n^+ <= U_n^- + L_n^+.
Equality forces saturation on the two respective sides of the cut, and any positive width yields (2.1) when the corresponding slice limit is physical. In the horizontal-sided hexagon with top-bottom separation an integer multiple of d, a base-level crossing at a non-self-negative phase causes a jump +1 in cumulative F through the intervening columns (the opposite rim eventually cancels it). This gives exact additional local capacity restrictions; if the negative sheet also crosses a rim use the signed sum of the two jumps, not +1 unconditionally.

This is a structural route to a terminal exclusion of some configurations. We have NOT shown that every residual configuration forces a nontrivial saturated cut, nor found a uniform separator argument closing any full remaining hexagon phase family. In particular a strict projected Hall inequality at an interior cut is not a separator. Our actual large-period diagnostic in §6 still retains all 14 geometries.

## 3. Sharper actual arithmetic for the hexagon

Keep [R6] notation for its reduced phase theta in [0,pi/6] from the vertical of a highest vertex. Write x=cos(theta), u=(x+sqrt(3) sin(theta))/2, v=(x-sqrt(3) sin(theta))/2, so x=u+v. The centered vertex heights are x,u,-v,-x,-u,v up to cyclic orientation. Let c be its signed center height and d_0=sqrt(3)/2.

The square has a distinguished side t=(U d,k d) in the ACTUAL translation subgroup Lambda of R5, with k positive integer and U^2=A/d^2-k^2. Both vertical projections are nonzero and its width periodization by d is constant A/d: convolution of the length-kd uniform interval density with the other side projection, then periodize by d. The folded periodization is consequently constant 2A/d, and by R3 the same is true for the hexagon.

### 3.1 Symmetric phases: exact endpoint arithmetic

If theta=0 (vertex vertical), x=1,u=v=1/2. Its centered width is constant on [-1/2,1/2] and linear to zero at +/-1. Its second derivative is a positive constant times
    delta_1+delta_-1-delta_(1/2)-delta_(-1/2).
Fold and periodize after center shifts c and -c. Evaluate the zero second derivative on the circle R/dZ against the integer Fourier characters. For every integer l,
    cos(2 pi l c/d) [cos(2 pi l/d)-cos(pi l/d)] = 0.
Put X=1/d. If the bracket at l=1 vanishes, X belongs to (2/3)Z. Otherwise cos(2 pi c/d)=0 and the bracket at l=2 must vanish, forcing X in (1/3)Z. Thus 3X is integer, and when 3X is odd, c/d is in 1/4+(1/2)Z. These conditions are sufficient for the folded WIDTH invariant alone (for even l the bracket vanishes when X is an integer third, for odd l the indicated center cosine vanishes or X is an even third). They do not suffice for actual dissection.

If theta=pi/6 (horizontal sides), x=u=d_0,v=0 and the centered width is 2-|y|/d_0 on |y|<d_0, with jumps of size one at the supporting edges. Its second derivative has delta part
    (delta_(d_0)+delta_(-d_0)-2delta_0)/d_0
and delta-prime part delta'_(-d_0)-delta'_(d_0). Fold/periodize about centers +/-c. Delta and delta-prime coefficients at the distinct atoms must vanish separately (test values and derivatives independently). All positive delta atoms at c+/-d_0 and -c+/-d_0 must be at the negative atoms c,-c modulo d. Unless d_0/d is integer, both c+d_0 and c-d_0 must equal -c modulo d, forcing 2d_0/d integer and c/d in 1/4+(1/2)Z in the half-odd case. Thus R6's N=4d_0/d must be even. The delta-prime terms then cancel within each periodized copy, and the delta terms cancel under these center conditions. Again this is exact for WIDTH only.

The new compressed count uses only 3X integer and N even; the center restrictions can further constrain future exact tests. In the vertex-up row with X=P0/Q0 reduced, retain 3P0 divisible by Q0. In the horizontal-sided row retain even N. We do not assume the centers satisfy any such restriction in the generic phase.

### 3.2 HEX-NORMAL-LATTICE for 0<theta<pi/6

By R4 and R6 the hexagon's three unoriented directions are disjoint from all square directions and from its own reflected directions. Every actual opposite-edge interval pair is then a translation in Lambda. For each direction the endpoint multiset equality implies either its side vector or its apothem-diameter normal vector is itself in Lambda (R6 §3.2). In coordinates with vertices 1,zeta,zeta^2,..., zeta=exp(i pi/3), denote three successive side vectors by v0,v1,v2 and normal diameters by n0,n1,n2. Suppressing their common physical scale and rotation,
    v0=zeta-1, v1=-1, v2=-zeta, v1=v0+v2;
    n0=-v0-2v2, n1=v0-v2, n2=2v0+v2.
If any tangent option is selected, cyclic relabeling permits v0. A tangent in a second direction immediately gives v2 and v1; a normal n1 or n2 in another direction also gives v2 by the displayed integer equations. Thus all tangents and hence all normals are in Lambda. If all options were normals, the conclusion is immediate. The normal vectors generate the ordinary hexagon tiling lattice Lambda_H=Z n0+Z n1, covolume A (lengths sqrt(3), angle pi/3).

In fact this hexagon is a fundamental tile of Lambda_H: if a nonzero lattice vector m n0+n n1 lay in int(2H) for the centered hexagon H, the three strip inequalities would give |2m+n|,|m+2n|,|n-m|<2. Checking the integer values -1,0,1 of the first two and solving for m,n leaves only the zero solution once the third is imposed. Thus translated interiors are disjoint, and equal tile area and lattice covolume imply exact coverage (any missing point from the locally finite closed cover would have an open missing neighborhood of positive area). This stronger exact lattice inclusion may be useful for a physical quotient matching, but it does not itself exclude the generic phase; the full Lambda is nondiscrete.

All R6 periods d^2 are rational and x/d rational, including symmetric phases. The square halfheight (k+U)d/2 has irrational ratio to d since U^2=A/d^2-k^2 is irrational. For example, if both parent centers are on the reflection axis y=0, the source top must map into the target by one of id,g,h, forcing target halfheight >= source halfheight. The target bottom must be reachable by one of the three maps, forcing the reverse inequality. Exact equality is impossible by these arithmetic facts. This rules out that centered configuration, not arbitrary center positions.

## 4. OUTER-SLICE-CAPACITY: center-independent algebraic pruning

Write the positive square vertical side projections p=k d, q=sqrt(A-p^2); both are nonzero. Its width at height y, with signed center c_Q, is
    w_Q(y) = A/(p q) min(p,q,max(0,H_Q-|y-c_Q|)),
    H_Q=(p+q)/2.
Put r_Q=|c_Q|+H_Q, r_H=|c_H|+x. The folded CDF Hall inequalities of R6 imply |r_H-r_Q|<=d by support maxima.

The hexagon width at the outer shoulder height +/-u relative to center is d_0/u. To see this, the width as a function of the nonnegative distance r from its center is
    2d_0/x                           0<=r<=v,
    d_0(x+u-r)/(x u)                  v<=r<=u,
    d_0(x-r)/(u v)                    u<=r<=x
with zero beyond x, for v>0. The formulas follow by the adjacent edge slopes (or from the width second derivative in R5 §3.2). At v=0, use the middle formula on (0,x), and inside limit at the horizontal support x=u=d_0; width there is one. At theta=0 the first two thresholds coincide; the formulas have consistent values.

Select the shoulder on the side farther from the reflection axis (use either if the center is zero). Its absolute height is r_H-v. Thin-strip AREA-HALL for that source level requires width d_0/u no greater than the sum of target widths at its three actual permitted image heights. This includes the one-sided inside limit for the horizontal rim. The absolute heights of the id and h images are r_H-v; the absolute height of the g image is at least r_H-v-d. Since w_Q(y)<=A/(p q) max(0,r_Q-|y|), the three capacities sum to at most A/(p q)(3v+4d). We obtain
    p q/A <= (3v+4d)u/d_0.                              (4.1)
This uses the individual actual maps; an arbitrary relative group element would not satisfy the same bound. If the chosen outer shoulder is positive, the constant 4d can be improved to 2d, but we use the uniform bound.

Let R=p^2/A. Then R(1-R)=(pq/A)^2, and min(R,1-R)<=2R(1-R). Consequently
    min(R,1-R) <= B_tail := 2 ((3v+4d)u/d_0)^2.          (4.2)
Every B_tail in the R6 list is rational. For generic J,Y, d^2=P/Q0, u/d=(J+3Y)/6,v/d=(J-3Y)/6, the expression is
    B_tail = ((J-3Y+8)(J+3Y)P)^2/(54 Q0^2).
For vertex-up X=P0/Q0 it is (3P0+8Q0)^2/(6P0^2) (no restriction if >=1/2), and for horizontal-sided it is 32 d^2.

### 4.1 A uniform elementary bound for the horizontal-sided family

In this family (4.2) yields sin(theta_s)<=4sqrt(2)d for the reduced square phase theta_s. Suppose d<=1/140. Then sin(theta_s)<0.041 by sqrt(2)<1.415. Since 1.61<s<1.62 and 0.866<d_0<0.867, the square halfheight obeys
    0.805 < H_Q <= (s/2)(1+sin(theta_s)) <0.84321.
Let C=|c_H| and z=|c_Q|-C. Support proximity gives z=d_0-H_Q+e, |e|<=d, hence
    z>0.866-0.84321-1/140>1/140>=d,
    z<0.867-0.805+1/140<0.07.
The centered vertical variances of unit hexagon and equal-area square are respectively 5/24 and sqrt(3)/8, independent of phase. For hexagon use sixfold symmetry (second moment tensor is scalar), and average the six fan triangles at theta=0, with uniform triangle second moment (a^2+b^2+c^2+ab+ac+bc)/6; this gives 5/24. Square is a sum of independent uniform side coordinates, variance s^2/12=sqrt(3)/8.

Put Delta=sqrt(3)/8-5/24=(3sqrt(3)-5)/24>0.00816. By the actual folded quantile displacement bound of R6 §1, the difference of the second moments is bounded above in absolute value by d(E|y_H|+E|y_Q|), using the common quantile coupling and the factorization of squared differences. Each centered standard deviation is <1/2; by Cauchy-Schwarz and the triangle inequality,
    |2 C z+z^2+Delta| <= d(2C+z+1).
But
    2 C (z-d)+z^2+Delta-d(z+1)>0
since C>=0,z>d, and Delta>0.00816>1.07/140. Contradiction. All displayed decimal constants are terminating rational bounds; their radical comparisons follow by squaring (e.g. sqrt(3)>1.732). Thus d>1/140 for every actual witness of this phase. This is independent of the interval computation. It excludes all horizontal-sided periods below that threshold, and (4.2) also restricts k at larger periods.

## 5. BULK-REFINE: central symmetry reduces the center search, then exact count

### 5.1 Stronger one-sided Hall and center contraction

The allowed vertical maps give more than the symmetric folded CDF inequalities of R6. For every r>=0 and upper bound D>=d, actual-move AREA-HALL implies the following (write area probabilities for intervals):
    S([-r,r]) <= T([-r,r+D]),
    T([-r,r]) <= S([-r-D,r]),
    T([-r+D,r]) <= S([-r,r]),       if 2r>=D,
    S([-r,r-D]) <= T([-r,r]),       if 2r>=D.
For the first pair take the central symmetric interval: g adds capacity only on the upper side, inverse g only on the lower. For the second pair take its exterior tails, use complement and equal total area. The unions of actual image levels are contained in the indicated one-sided enlarged sets; no assumption about allocations along the horizontal direction. The signed support envelopes also follow directly from the three maps:
    T_max <= max(S_max+D,-S_min), T_min >= min(S_min,-S_max),
    S_max <= max(T_max,-T_min), S_min >= min(T_min-D,-T_max).
Use all sign choices of c_H,c_Q, not an unwarranted simultaneous assumption that both are nonnegative in these signed tests.

Use C=|c_H|, C_Q=|c_Q|, z=C_Q-C=x-H_Q+e with |e|<=D. Nonempty id and h cores imply |c_H-c_Q| and |c_H+c_Q| <= x+H_Q by vertical support overlap; therefore C+C_Q<=x+H_Q, equivalently C<=H_Q-e/2. Also C>=0,C+z>=0. The same second-moment argument of §4.1 gives
    2C(z-D)+z^2+Delta-D(z+1)<=0,
    2C(z+D)+z^2+Delta+D(z+1)>=0.                       (5.1)
These are linear inequalities in C for fixed z. For a box enclosing x,H_Q,e, enclose z in [zl,zh]. Since C>=0, replace the left-hand expression of the first by its lower coefficient and lower constant, and the second by its upper coefficient and upper constant; solve the resulting two relaxed linear inequalities to contract the center interval, with outward rounding. This is a rigorous necessary shrink even if z and C are correlated. It is not a numerical estimate of center location. The CDF/quantile checks are still made on the remaining whole box.

### 5.2 Executed angular interval filters

The source [round-08/hex_refine.cpp](round-08/hex_refine.cpp) retains R6/R7 exact integer routines for fan CDFs, barycentric height-error coupling, support/RMS and folded Hall, and adds the center contraction (5.1) and the one-sided cuts. For CDF bands a lower bound uses the approximate band contracted by the vertex-height error, an upper bound the expanded band. The exact integer triangle CDF floors and averaging give <2 units of probability-scale error for a band, so comparisons separated by >4 units are safe. All fixed-point division in center contraction uses outward floors/ceilings, sqrt seeds are corrected with exact integer square checks, and 128-bit products handle all scaled quantities. The signed support tests use the summed vertex height errors. The four signed center combinations must all fail before a box is excluded by the signed test; the folded checks are sign-independent. To reduce runtime the signed test is only attempted on sufficiently small boxes, which cannot cause a false exclusion. The original R7 coarse exclusions are inherited only where their bound D_old is at least the current bound and their full parent angular bin contains the refined bin.

Divide [0,1/2] x [0,3/4] of the two sine parameters into 32 by 48 closed bins (scale 64, 1536 total). If a subdivision hits its box budget or minimum width while unresolved, retain the whole bin, never discard it. All complete runs:
    g++ -O3 -std=c++17 hex_refine.cpp -o hex_refine
    ./hex_refine 200 64 1000 ../round-07/hex_filter.csv > refine_200.csv 2>refine_200.log
    ./hex_refine 500 64 3000 ../round-07/hex_support_500.csv > refine_500.csv 2>refine_500.log
    ./hex_refine 1000 64 3000 ../round-07/hex_support_1000.csv > refine_1000.csv 2>refine_1000.log
    ./hex_refine 1500 64 3000 ../round-07/hex_support_1000.csv > refine_1500.csv 2>refine_1500.log

    denominator   excluded retained tested
    200            1071      465     551592
    500            1300      236     912216
    1000           1354      182     753420
    1500           1377      159     710877

Each CSV has all 1536 rows; the tested count includes newly tested boxes, not inherited exclusions. Preliminary interrupted runs are not used. The code still depends on R6 exact CDF/height-error lemmas and R7 angular-mask validity. It is not an exhaustive individual-geometry test.

### 5.3 Compressed counting with new exact arithmetic

The executed [round-08/count_final.py](round-08/count_final.py) reads the compressed R6 CSV and the three R7 and four R8 complete masks. Map each R7 bin to its four scale-64 children, union only masks whose threshold contains the actual d (compare P den^2<=Q0 exactly for d^2=P/Q0). For vertex-up and horizontal endpoints use the exact arithmetic of §3.1. For generic phases reconstruct each J,Y interval entry and assign its exact hexagon sine bin via integer square root, as in R7. Then count whole integer k ranges, not individual square angles.

As in R7, R=2P k^2/(3sqrt(3) Q0) is irrational; for positive rational a/b,
    R<a/b iff 4P^2 b^2 k^4<27Q0^2 a^2.
So the count of k with R below a/b is
    min(kmax, floor fourth-root((27Q0^2 a^2-1)//(4P^2 b^2))).
Use the two monotone branches of min(R,1-R) separated at R=1/2 and consecutive runs of allowed square bins. Further restrict the ascending branch to R<B_tail and descending branch to R>1-B_tail if B_tail<1/2, using the same exact prefix formula. Equality at positive rational thresholds is impossible. Apply d>1/140 for horizontal-sided rows. All calculations are Python integers/isqrt, no floating-point k expansion. The generic formula for B_tail is rational as in §4.

Run:
    python3 count_final.py ../round-06/vertical_candidates.csv ../round-07/hex_filter.csv ../round-07/hex_support_500.csv ../round-07/hex_support_1000.csv refine_200.csv refine_500.csv refine_1000.csv refine_1500.csv

Actual output (pairs of columns: R6 parent/full; after endpoint arithmetic parent/full; after masks parent/full; after outer-slice bound and horizontal gap parent/full):
    hex-vertex-up 17994 29002775 5998 9666522 5998 2111477 5998 2111477
    hex-side-horizontal 6926 11164749 3463 5583178 865 75762 241 2265
    hex-generic 2718332 5841985180 2718332 5841985180 2090668 666522590 2087730 665285379
    TOTAL 2743252 5882152704 2727793 5857234880 2097531 668709829 2093969 667399121

R7 comparison: 9,661,335 vertex-up, 969,280 horizontal-sided, 1,349,000,071 generic; total 1,359,630,686. The new total is 50.913205...% fewer. Horizontal-sided reduction 99.766321...%. The count loops over R6 parent-period/angle data and sums k intervals, never expands billions of full geometries. Distinct period values may have multiple angle entries, so parent-entry counts are not distinct period counts. None of the survivors is asserted realizable.

## 6. Executed large-period diagnostic combining actual level Hall and vertex ownership

This is a limited test to check how far the new finite flux/vertex constraints go, not a new complete exclusion. For d>=1/2 only 29 unsigned R6 geometries existed. Endpoint arithmetic reduces them to 14 (and the small-period masks do not apply). The executed generator [round-08/large_candidates.py](round-08/large_candidates.py) restricts the compressed list before expanding these few k. Use normalized length units d and set hexagon center magnitude C and support-max difference e=(C_Q+H_Q)-(C+x) in [-1,1]. Use the two independent center signs and two hexagon phase signs (for symmetric endpoints only one phase sign needed after global reflection fixing square t=(U,k) positive). Center overlap implies 0<=C<=H_Q+1/2. Bounds are outward intervals; signed support envelopes and g overlap are also tested.

The code [round-08/level_cover.cpp](round-08/level_cover.cpp) represents all constants by fixed-point interval arithmetic Q=2^24, floors/ceilings by signed 128-bit integer operations, square roots by integer-corrected seed. In d units x,u,v are rational from R6, d_0 rescales to sqrt(3)/(2d^2), A'=3d_0. Section widths use the piecewise formulas of §4 and square convolution, branching conservatively over every intersected range. Evaluate (1.1) at phases 0+,1/2-,1/4,1/8,3/8 (normalized), using outward widths and allowing both limiting values at horizontal jumps. Prefix and negative-suffix interval intersections bound the true flux. This is a safe sampled test, NOT all-phase verification; theoretical finite endpoint checking in §1 is stronger.

Then test two-way cover of 112 closed-host sample points with actual three labels, all real horizontal shifts independent. The 31 hexagon points are its vertices and edge quarter samples, center, and six half-radius points; the square has the 81 side-coordinate grid points with coordinates -1/2,-3/8,...,1/2. In d units, the square inequalities are
    |U X+k Y|<=A'/2, |-k X+U Y|<=A'/2.
Each hexagon sample image at fixed vertical shift therefore gives a closed interval of permissible horizontal shift for a label. Conversely for each centered hexagon neighbor-pair normal n_i (sum of adjacent vertices), the hexagon is cut out by |n_i dot z|<=3/(2d^2); a square sample preimage yields a shift interval by solving these inequalities, flipping its vertical coordinate for h. If a horizontal normal coefficient interval includes zero, omit that constraint conservatively. Outward interval operations and intersection with the horizontal support overlap bound preserve every possible actual label interval.

For every actual pair of source vertices that would have transformed difference violating the square difference body, mark the pair incompatible in that label, using strict interval lower bounds. Likewise for square target vertex pairs use inverse-transformed difference and the hexagon difference body; opposite square vertices are incompatible for every label by the diameter proof. For each candidate horizontal shift endpoint form a bit mask of all covered sample indices; if it includes an incompatible vertex pair, split the mask into the two alternatives omitting either of that pair. Any actual owner assignment is retained by this relaxation. Keep only inclusion-maximal masks. The interval endpoint argument of R7 §3.2 applies: each collection of intervals with nonempty intersection is covered by its maximum left endpoint. If no OR of one mask per actual label covers all 112 samples, no true three-real-shift cover exists anywhere in the center box. This does not infer unique ownership at every vertex or impose a fixed radius of its local cone; §2.2 gives the exact local-cone/connectedness terminal obstruction when ownership is forced.

Bisect center/support-error boxes until excluded or their side lengths <=1/16. Keep ALL unresolved boxes. Reproduce:
    python3 large_candidates.py 2 ../round-06/vertical_candidates.csv > large2.csv
    g++ -O3 -std=c++17 level_cover.cpp -o level_cover
    ./level_cover large2.csv 16 > large2_cover.csv 2>large2_cover.log
Actual output:
    TOTAL candidates=14 boxes=25070 survivor_boxes=4684 surviving_geoms=14
Thus none of these 14 geometries is completely excluded by the diagnostic. It is not a proof that any passes the full projected Hall graph, the full physical graph, local cone compatibility or connectivity. Earlier exploratory floating-point optimization and incomplete/coarser runs were not used in the reported count. The exact residual boxes and log are saved, so future tests can focus on them.

## 7. Remaining proof problem

The proper nondiscrete class is still square–hexagon only. The strongest new conceptual step is the ability to derive a whole blocking slice from a saturated actual vertical capacity without any assumption about the area or local connectivity of boundaries. The unresolved step is proving a mandatory saturation plus conflicting forced vertex/interior requirements, or another complete physical matching obstruction, uniformly over all allowed placements. The generic normal lattice suggests studying the physical Hall graph modulo the actual hexagon tiling lattice, retaining all lift and owner labels. Merely passing LEVEL-FLUX, or the interval masks, does not supply such a matching. The horizontal-sided family is now a small compressed upper list of 241 parent entries and 2,265 full unsigned geometries; the jump-cut equality and exact center residue restrictions of §§2.3,3.1 are particularly relevant there. No exhaustive structural terminal argument for that family or the generic family has been completed.

## 8. Source and persistence ledger

Research base [R7] 96ecb0dfcb9ec6be69c463ee3c145fb0beebbb51. Related files, all on the same wild-boundary research branch:
- [R1] ROUND-01.md, 0df4e47baa567ccbaa30d21eb673a4b9ef44b59b, §§1–2 regularization and generic group-index injection.
- [R2] ROUND-02.md, 9f3f27edeb8765ec788c3fc2e4b232b32f3c6526, discrete/proper group classification and wild locus.
- [R3] ROUND-03.md, 4930f4eca545ecfac044546ed38f7e59182600f7, transverse WIDTH and finite nonhorizontal rim pairing.
- [R4] ROUND-04.md, 4eac6cda6439be8f27b400b91c6bed31843b7ba1, TRANSVERSE-TWO, isolated directions.
- [R5] ROUND-05.md, 7660410763d7ceb146e5fce88bfbad1e81f67e4b, canonical motions, area Hall, width formula and translation subgroup.
- [R6] ROUND-06.md, a222b4d8c6a8508e14c9d02973d211365a3a9a67, exact period lower bounds, compressed vertical list, quantile coupling and return rigidity.
- [R7] ROUND-07.md and round-07 artifacts, 96ecb0dfcb9ec6be69c463ee3c145fb0beebbb51, triangle exclusion and original coarse hexagon masks.

New executed artifacts (Git blob IDs, exact content verified in remote blob readback):
    hex_refine.cpp       b963871951d090fdaeb4f2b81b529c5e4434ccf3
    count_final.py       7bef92db331b9f72723aa345c70c95e198c1f60a
    count_final.txt      5837b0f434ce7370daa0067e1335d47f46d01648
    large_candidates.py  b0e4ea66958262cad7b4e1a0be8c6ca32e093e97
    large2.csv           8c9ca5b2dd715eafffbe0b2a111d78faf69e4e0e
    level_cover.cpp      80e65bad3661a7f4324b5cc99cc7537588ec4848
    large2_cover.csv     02cb9175078781def1aa88482f7f63db5b1eace6
    large2_cover.log     d000616ab63fe92f90956cb467167f5c9a8ec4ae
    refine_200.csv       a7c504bd3001da140a8fc3a641b114364c1acfdd
    refine_200.log       e847efa261f21bbeacee3c3580f76594d4992043
    refine_500.csv       f8ace710c005236d595ce4b5ecc068035cb03f02
    refine_500.log       9ada4dc22f0826341e6eb9c0fb291275bdf51ddc
    refine_1000.csv      3d791ada57e019bec4a6c94967793567c452bc0d
    refine_1000.log      636cbc3783e09d676cec0002ba619d30b8bde5e4
    refine_1500.csv      f60c26d7e123abb46cf52fa29b75eb7d617f7d3c
    refine_1500.log      bb7f96df6ca186585345deda9713494026b49ffc

All are in round-08/. Only this new ROUND-08.md and its sixteen related artifacts are added, preserving all preceding work, other branches and ChatGPT-Context. No new independent literature priority claim is made. The actual computations reported here terminated successfully; unresolved interval boxes were always retained. No Lean kernel verification is claimed.
