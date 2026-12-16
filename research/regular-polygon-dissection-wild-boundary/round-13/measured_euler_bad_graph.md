# Measured Euler–Følner constraint on triple bad loci

**Paper theorem.** For almost every triple bad point with respect to planar Lebesgue measure, its actual physical bad-edge component contains at least two independent finite cycles. This holds for arbitrary compact cores in the regularized R2 class, even when the triple set has positive planar area and without a discrete relative group. A quantitative finite-word bound is given below. The same-square dense model is sharp at cycle rank two.

Use the physical bipartite graph with a vertex for each point in
\[
D_S=\bigcup_i B_i,\qquad D_T=\bigcup_i f_iB_i,
\]
in disjoint source/target copies. A label-\(i\) edge carries \(p\in B_i\) to \(f_i p\). By WILD-LOCUS its physical degrees, counting labels, are either two or three. Let \(Q_S,Q_T\) be the degree-three (triple) strata. Remove the invariant exceptional set in common normalized coordinates consisting of fixed loci of all nonidentity actual \(g\in G\). This is a countable union of null points or lines. Thereafter distinct frames give distinct points within each placement and every returned word of a finite physical cycle is an actual identity isometry.

A measurable restriction \(X\) of the combined vertex space is called saturated if with every vertex it contains all its actual neighbors. Write \(D_S^X,D_T^X,Q_S^X,Q_T^X\) for the corresponding restrictions, and \(B_i^X\) for departure points of its label-\(i\) edges. Put \(|Q^X|=|Q_S^X|+|Q_T^X|\), using planar area on each placement. All sets measured below are integrable because the hosts are bounded.

## 1. Finite word Euler count

Let \(F\subset G\) be finite nonempty. At a base point \(x\) form the finite induced graph of actual frames \(g\in F\) in both placements, including vertex \((g,\text{source})\) when \(gx\in D_S^X\) and similarly in the target; keep label-\(i\) edges with \(gx\in B_i^X\) and both \(g,f_i g\) in \(F\). Let \(v_F(x),e_F(x)\) denote its vertex and edge counts. Changing variables under each actual isometry gives
\[
\int v_F\,dx=|F|(|D_S^X|+|D_T^X|),\qquad
\int e_F\,dx=\sum_i|F\cap f_i^{-1}F|\,|B_i^X|.
\]
Saturation and edgewise area preservation give the exact degree identity
\[
2\sum_i |B_i^X|=2(|D_S^X|+|D_T^X|)+|Q^X|.
\]
Consequently, with \(\varepsilon_i(F)=|F\setminus f_i^{-1}F|/|F|\),
\[
\frac1{|F|}\int(e_F-v_F)\,dx
=\frac12|Q^X|-\sum_i\varepsilon_i(F)\,|B_i^X|. \tag{1}
\]

Call a connected graph a *pseudoforest component* if it has at most one independent finite cycle, i.e. every finite subgraph is a pseudoforest. A vertex whose component is not a pseudoforest has a finite connected witness made of two distinct independent cycles and an actual connecting path. Existence of such a witness is Borel, by the countable list of finite label words and actual frames; in the free coordinates the distinct-vertex tests are combinatorial. Thus the vertices in the pseudoforest components define a measurable saturated restriction \(X\).

For that \(X\), every induced finite graph above satisfies \(e_F\le v_F\). Take left Følner sets in the actual isometry group as in D2 §5.1: this group is amenable by its abelian translation kernel and virtually abelian orthogonal image. Then \(\varepsilon_i(F)\to0\) for the three motions and (1) gives \(|Q^X|=0\). This is the asserted almost-everywhere obstruction. It excludes a positive-area triple stratum routed entirely through trees or unicyclic components without requiring the component sizes to be bounded. It says nothing about individual exceptional triple points of area zero.

## 2. Quantitative finite-window test

For any saturated \(X\), let \(M_F^X\) be the set of base points whose finite \(F\)-graph contains a component with at least two independent cycles. Off \(M_F^X\), \(e_F-v_F\le0\). On it, maximum degree three and \(v_F\le2|F|\) imply \(e_F-v_F\le |F|\). Formula (1) gives
\[
|M_F^X|\ \ge\ \tfrac12|Q^X|-\sum_i\varepsilon_i(F)\,|B_i^X|. \tag{2}
\]
The two-cycle witnesses in (2) have at most \(2|F|\) vertices, so no unbounded-word approximation is used for this bound. One can replace the actual bad graph in \(M_F^X\) by the larger exact closed-host support graph on the same finite frames to get a computable geometry-only **upper** bound for its area. The presence of multiple cycles in the overgraph is not sufficient for any bad site. In particular, positive measured triple area requires actual identity-return cycles in the same components, not just abstract relations in the group or arbitrary approximate frame returns.

A related global estimate uses \(R_i\subset B_i^X\), the points whose actual label-\(i\) edge lies on some finite cycle of the restricted graph. These sets are Borel for the same finite-word reason. Delete these edges in every finite \(F\)-graph. The remaining graph is a forest. If \(e_F^{\mathrm{cyc}}\) is the number of deleted edges, \(e_F-v_F\le e_F^{\mathrm{cyc}}\); changing variables and letting \(F\) be Følner gives
\[
\tfrac12|Q^X|\ \le\ \sum_i|R_i|.
\]
No cancellation of signed cyclic transport is inferred from this inequality.

The same counting proof works for an isometry-invariant Borel measure with finite masses on the two bad spaces after restriction to the free set, provided the framed counts are compared on that set. No statement of freeness with respect to general one-dimensional measures is needed for the planar-area theorem.

## 3. Sharp example and scope

At a point of the positive-area central triple arc in the R12 same-square construction, the actual orbit component has the central position and five satellites in each placement. There are six identity C edges, four A-rotation edges and three B-rotation edges. The component is connected, with 12 vertices and 13 edges, so its cycle rank is exactly two. The two cycles share the central identity edge; after degree-two suppression this is the theta graph with path lengths 1, 7, 5 between its opposite central vertices. It has exactly three perfect matchings, one for each choice of the odd path matching both central vertices. This is compatible with strict Hall and every edge being switchable under the tame-signature theorem. In particular the Euler conclusion cannot be strengthened to rank at least three by closed-cover topology and full-plane density alone.

Neither the counting identity nor the example provides a noncongruent-host counterexample. They isolate an obstruction specific to actual bad-graph realizations, and the finite-window form can be used alongside host-sensitive support and area bounds rather than assuming that the whole closed boundary has zero area.
