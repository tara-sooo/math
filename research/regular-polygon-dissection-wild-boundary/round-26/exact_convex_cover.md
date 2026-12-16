# Exact continuous convex-cover obstruction for fixed orientations

Use the proper-nondiscrete normal form with hexagon \(S\) and square \(T\) in period units, both centered in their own coordinates. The forward maps are \((X,Y)\mapsto(X+r_0,Y+s),(X+r_g,Y+s+1),(X+r_h,-Y+e)\). A strict bound \(B\) on the two summed half-widths and on the two summed half-heights bounds all five real variables of any actual witness: every label is nonempty, hence the corresponding moved hosts overlap. For \(s,e\) use the identity and reflected labels. Both complete host-to-union inclusions are necessary, not sufficient for a dissection.

For one inclusion let \(P\) be the host and \(C_i=P\cap f_i^{-1}(P')\), three compact convex sets. For reverse inclusion use the inverses with the roles interchanged. The exact condition \(P=\bigcup_i C_i\) is equivalent to:
- Every closed edge is covered. Parameterize it by \([0,1]\). Each clipped label gives a possibly empty interval with affine lower and upper bounds and direct affine tests for zero coefficients. The interval-overlap graph must have a path of at most three distinct intervals from one containing 0 to one containing 1.
- Some pair \(C_i,C_j\) is disjoint, **or** the triple shares a point.

A triple intersection makes the union star-shaped and radial reach to the boundary suffices. If some pair is disjoint, the nerve is a forest. Each leaf can be retracted to its convex intersection with its only neighbor by interpolation to nearest-point projection, fixing all other members by closed gluing. Each component is then contractible; a bounded hole, which would be enclosed by a nonzero-winding loop in the finite polygonal union, is impossible. Conversely, if all pairs meet and the triple is empty, choose \(p_i\) in the opposite pair. They form a nondegenerate triangle, since coincident points or the middle point of a collinear triple would be in all three sets. Every side belongs to its corresponding \(C_i\). If its whole triangle were covered, the continuous map into the standard simplex given by the barycentric coordinates
\[
   \operatorname{dist}(x,C_i)/\sum_j\operatorname{dist}(x,C_j)
\]
would map into its boundary, carrying each edge into itself and vertices to themselves. This degree-one boundary map cannot extend from a disk to the circle. Thus there is an uncovered point.

Feasibility of any closed polygon intersection of these sets is an exact two-coordinate linear test. For its fixed normals \(\nu_j\) and affine right sides \(b_j\), Farkas gives feasibility exactly when \(\sum\lambda_j b_j\ge0\) for all generating positive circuits \(\lambda\ge0,\sum\lambda_j\nu_j=0\). Minimal supports have size at most three. Opposite pairs and positive triples found by cyclic determinants suffice. Emptiness is the OR of strictly negative circuit scalars. This yields a finite Boolean combination of linear inequalities with fixed algebraic coefficients, including continuum interior holes.

[Implementation](exact_convex_cover.py): supports exact algebraic SMT-LIB, and rational outer or inner motion-box relaxations. In the outer mode scale each coefficient and compute its exact lower integer via the inherited algebraic field. On the whole stated motion box the unrepresented coefficient error is bounded by one unit for each rounded constant and \(B\) units for each rounded variable coefficient. This error is added on the feasible side, and strict tests are weakened. All atoms occur positively, so an *outer rational UNSAT is an exact exclusion*. SAT is not even necessarily exact convex cover, and UNKNOWN proves nothing. The inner mode subtracts the full error and preserves strict comparisons. The dependency is the local exact rational SMT library, or use the emitted SMT-LIB for independent replay. One algebraic SMT attempt on the control \((68,+14,7)\) returned UNKNOWN after 15 seconds; its rational outer run returned UNSAT.

For \(145\le D\le1600\), R25's exact sample-mask checker excludes **2,966 of 2,990** signed entries (915,522 terminal-run visited boxes and 459,244 exact rejection leaves across the 2,966); 24 were retained. The exact rational outer convex-cover method excludes 11 more, produces 7 SAT and 6 UNKNOWN statuses. Thus **\(437\le D\le1600\)** is a complete excluded generic annulus of 2,666 signed entries. Exactly these 13 smaller entries are not excluded by the combined tests:

| J | Y | k | D | Outer test |
|--:|--:|--:|--:|:--|
|11|3|1|148|SAT|
|12|2|1|156|UNKNOWN|
|12|2|2|156|UNKNOWN|
|13|1|2|172|SAT|
|13|1|3|172|UNKNOWN|
|13|3|1|196|SAT|
|14|2|2|208|SAT|
|14|4|1|244|UNKNOWN|
|15|3|1|252|UNKNOWN|
|15|3|2|252|UNKNOWN|
|16|4|1|304|SAT|
|17|3|2|316|SAT|
|19|5|1|436|SAT|

See [raw sampled run 1](low_norm_samples_1.txt), [raw sampled run 2](low_norm_samples_2.txt), and [exact-outer solver statuses](convex_cover_results.txt). Replay the sample run with Python round-25/cover_small_period_shapes.py 145 1600, and a solver case with Python round-26/exact_convex_cover.py J Y k --mode outer --seconds 20. Group completion order and timeouts are not mathematical conclusions. The symmetric vertex-up case is not included in these counts.

A next test is exact two-point physical Hall: inverse-map a shared target through two different labels. If the two genuinely distinct source points are in the host and all their other allowed images fall outside, they have only one neighbor. Existence of such a collision is a finite disjunction of strict planar halfplane tests and it can similarly be projected by positive circuits. This test is not included in the numerical claims above.
