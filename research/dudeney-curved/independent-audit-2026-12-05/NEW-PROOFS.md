# Independent alternative proofs

## A. Strict positive metric feasibility by integral maximum flow

Let B=2/3^(1/4), 3/2<B<2. The finite pairing produces columns with two signed row incidences (possibly the same row and/or opposite signs). Demands are b=(B,B,B,1,1,1,1,0,...). The equation is the sum of these columns weighted by strictly positive lengths. Duplicate columns can be coalesced by summing lengths and recovered by equally splitting the positive aggregate. Use one vertex for each signed literal (i,+),(i,-), with complement denoted by bar. For each column with literal endpoints a,b put two directed arcs a→bar(b), b→bar(a), with multiplicity (even when equal). On literal vertices prescribe divergence d(i,+)=b_i, d(i,-)=-b_i, where divergence is outflow minus inflow.

A positive length solution puts that length on each of its two arcs, and has divergence d. Conversely, suppose a strictly positive flow has divergence d. The complement-and-reversal involution exchanges the two arcs of each column. Acting by this involution on the flow preserves divergence because d(bar(v))=-d(v). Average the original and transformed flows. Positivity remains and the two arcs of each column have equal values; divergence at positive row vertices is exactly the original metric system. This includes zero columns, loops and repeated literals.

For any finite directed multigraph with total divergence zero, nonnegative flows of prescribed divergence exist iff every forward-closed vertex set N (no arc leaving N) has d(N)≤0. Proof: add a source connected to all positive-demand vertices by their demands, a sink from negative-demand vertices by their absolute demands, original arcs of capacity total positive supply. A cut of capacity less than the supply cannot cross an original arc; for such a cut the capacity condition is precisely the inequality on its forward-closed set. Max-flow/min-cut gives equivalence. With strict positivity the criterion becomes d(N)≤0 for every forward-closed N, strictly negative if at least one arc enters N. Necessity follows by summing divergence. For sufficiency subtract a common small positive lower bound ε from each arc; the residual demand at a closed set is d(N)+ε·in(N). There are finitely many sets, so ε>0 can be chosen to preserve every inequality. Apply the nonnegative result and restore ε. Self-loops are harmless.

Each d(N) is uB+v, integers |u|≤3, |v|≤4. A nonzero expression cannot have a root strictly between 3/2 and 2: if |u|=1, no integer ratio strictly between; if |u|=2, possible bounds are 3 and 4 with no integer strictly between; if |u|=3, the numerator must exceed 4.5, contrary to |v|≤4. Thus every closed-set sign, including equality, is unchanged replacing B by 7/4. The strict feasibility problem is equivalent to demands q=(7,7,7,4,4,4,4,0,...) and their negatives, after scaling by 4. This replacement is for feasibility only, not equality of actual lengths.

Let A be the number of directed arcs. Multiply integer demands by M=A+1 and require each arc to carry at least 1. For a forward-closed N, the residual divergence sum after subtracting this unit lower bound is M q(N)+in(N), with signed-literal interpretation of q. If q(N)<0 this is at most -M+A<0. If q(N)=0, it is nonpositive exactly when in(N)=0. If q(N)>0 it is positive. Therefore the usual nonnegative max-flow cut criterion on the residual graph is equivalent to the exact strict criterion. Integer capacities suffice. Restore unit flow, symmetrize, and rescale for the rational demand; existence for the original B follows from the same cut signs. This proves the algorithm in flow_metric.inc both sound and complete, without ternary-dual enumeration, floating point, or solving any algebraic-real LP.

Implementation notes: original columns are deduplicated before the flow call. Parallel arcs may be merged by adding residual capacities; loops do not change divergence and can carry their unit lower bound. Each non-loop arc with capacity total supply is sufficient since cycles can be removed from a nonnegative solution. The Edmonds–Karp augmenting search is integral. The implementation only targets the pinned generator's small row and leaf bounds. Its exact result is feasibility, not a heuristic. The original R3 cover/pairing enumerator consumes this result, so this eliminates the inner metric enumeration but not the entire finite search.

A future non-enumerative theorem may target this equivalent statement directly: every admissible missing-event actual pairing has a forward-closed set with positive demand or zero demand and an incoming arc. This audit has not proved that universal combinatorial statement without searching pairings.

## B. Common-center obstruction by radial moments (no finite diagram)

Theorem. Let the equilateral triangle T of side 2 and square S of side a=3^(1/4) be partitioned into at most three closed Jordan disks, with exact closed covers and pairwise disjoint interiors. Suppose piece motions g_i are arbitrary plane isometries, including reflections. If there exist points p,q of the plane such that g_i(p)=q for every i, the dissection is impossible. No location assumption on p,q.

Use R2's elementary two-crosscut lemma (or its zero/one-cut version) only for the measure identity. At every point of T except its exterior boundary and finitely many triple points, the sum over pieces of the weight w_i=1_int(P_i)+(1/2)1_boundary(P_i) is one. Likewise in S. This holds even for nonrectifiable and positive-area Jordan boundaries. The exceptional set has measure zero. Isometries carry the weights into the corresponding target weights, and preserve Lebesgue measure. Therefore for every bounded measurable radial test function F on the range of distances in these compact sets,
 integral_T F(|x-p|) dx = integral_S F(|y-q|) dy.
Indeed sum the weighted integrals on pieces and change variables separately using g_i(p)=q. In particular the laws of squared distances under normalized area measures must have the same first two moments.

Write h=√3, a²=h. Let X_T and X_S denote centered uniform points (subtract their respective centroids). Set d_T=|p-c_T| and d_S=|q-c_S|. The covariance matrices are scalar by threefold and fourfold rotational symmetry respectively; E[X|X|²]=0 by the same symmetries. For any displacement vector v, Z=|X-v|² has
 E Z=E|X|²+|v|²,
 Var Z=Var(|X|²)+4 vᵀ Cov(X) v,
because the mixed third moment vanishes.

For T use coordinates (0,0),(2,0),(1,h), centroid (1,h/3). By symmetry around x=1, for k=1,2,
 E|X_T|^(2k) = (2/h) integral_{x=0}^1 integral_{y=0}^{hx} ((x-1)²+(y-h/3)²)^k dy dx.
Integrating gives 1/3 and 8/45, respectively (use h²=3); hence Var(|X_T|²)=1/15 and Cov(X_T)=(1/6)I. These integrals were also checked independently by symbolic integration.

For S, centered coordinates are independent uniform variables on [-a/2,a/2]. E x²=a²/12 and E x⁴=a⁴/80 by elementary integration. Thus E|X_S|²=a²/6=h/6, Cov(X_S)=(h/12)I and Var(|X_S|²)=2(a⁴/80-a⁴/144)=a⁴/90=1/30.

Consequently
 E Z_T=1/3+d_T²; E Z_S=h/6+d_S²,
 Var Z_T=1/15+(2/3)d_T²; Var Z_S=1/30+(h/3)d_S².
Equality of means forces d_S²=d_T²+(2-h)/6. Substitution gives
 Var Z_T - Var Z_S = (9-5h)/45 + ((2-h)/3)d_T² > 0,
since 9²>25·3 and 2>h. Contradiction.

Corollary: the group generated by g_0^{-1}g_i cannot have a bounded orbit. If it had one, its compact closure is invariant under all group elements; the unique center of its smallest enclosing disk is fixed by all. Uniqueness follows from the parallelogram identity: the midpoint of two distinct minimizing centers has strictly smaller maximal squared radius. This gives p fixed by every relative motion and q=g_0(p), excluded by the theorem. In particular a compact relative motion group is impossible, with no restriction on rotation orders or reflection axes.

This is a conditional direct impossibility result, not a proof that every putative three-piece dissection must have a common center. Groups without bounded orbits, such as groups containing nonzero translations, remain. It needs neither straight-skeleton construction nor residual saturation nor finite combinatorial classification nor algebraic projection, and treats the current arbitrary Jordan/reflection hypotheses without adding regularity assumptions.
