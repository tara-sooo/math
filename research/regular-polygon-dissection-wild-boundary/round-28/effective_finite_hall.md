# Effective finite Hall certificates for noncollapse of three moves

**Classical computability corollary, not a numerical bound.** Fix distinct side counts \(n,m\), area-normalize the regular hosts to one, and fix the source regular \(n\)-gon \(S\) with algebraic vertices. Vary the regular \(m\)-gon target \(T\) in a computably semialgebraic compact pose set and the allowed moves in a computably semialgebraic compact subset of the Euclidean isometry parameters. For instance normalize one motion to identity and take a closed translation bounding box including all such poses: existence of a supported point for each motion bounds its translation by the parent radii and the normalized target center displacement. The full statement can also use arbitrary poses of the two separately remaining motions in that bounding box.

[R14 fractional noncollapse](../round-14/fractional_degeneracy_compactness.md) shows, by host-only invariants (R01 radial distributions and R02 rank-one discrete orbit sums), that no supported area coupling exists with only two allowed motions for distinct equal-area regular hosts. It concludes existence of uniform positive minimum label masses and normalized move separation for the three-motion problem. Here we show that finite explicit source cuts with rational vertices and rational positive margins can in principle be **computed**. R13's finite local frame-window tests are a different boundary ambiguity criterion.

## 1. A strict source cut from incompatible marginals

For fixed two motions \(f_1,f_2\), the permitted relation
\[
 R=\{(x,y)\in S\times T:\ y=f_i(x)\text{ for some }i=1,2\}
\]
is compact. The two projections of probability measures on \(R\) give a compact convex family in the weak topology. If it is empty, the full source is already a strict cut. Otherwise the pair of uniform area probabilities \((\mu,\nu)\) is outside this family. Continuous weak separation gives \(a\in C(S),b\in C(T)\) with \(a(x)\le b(y)\) on \(R\) and \(\int a\,d\mu>\int b\,d\nu\): use a separating sum of the two marginal test functions and subtract its supremum over \(R\) from one side. Add a common constant to both to make them nonnegative. By layer cake there is a threshold \(t\) such that \(B=\{a>t\}\) satisfies \(\mu(B)>\nu(\{b>t\})\). Its two-move neighbor set \(N(B)=T\cap(f_1(B)\cup f_2(B))\) is contained in \(\{b>t\}\).

The relative open set \(B\cap\operatorname{int}S\) has the full area of \(B\), since the parent rim has area zero. Approximate it from inside by finite unions \(H\) of closed rational dyadic squares. Their area can be made arbitrarily close to \(|B|\), while their two-move neighbor areas never exceed \(|N(B)|\). Thus there is a finite rational polygon union \(H\subset S\) with an actual positive source deficit
\[
        F_H(T;f_1,f_2)=|H|-|T\cap(f_1(H)\cup f_2(H))|>0 .
\]
This also covers the empty-relation case by any nonzero-area source square.

## 2. Compactness gives finitely many cuts; exact geometry makes them effective

For a fixed polygonal \(H\), each such deficit is continuous in the target and move parameters. Under isometry parameter convergence the finitely many polygon indicators converge off the limiting polygon sides and vertices, so dominated convergence applies to the requisite union/intersection in a common bounded box. Each successful \(H\) and half its local deficit therefore applies to an open parameter neighborhood. Compactness gives a finite list \(H_1,\ldots,H_s\) and one rational \(\delta>0\) such that for every two-move parameter in the given box some \(F_{H_j}\ge\delta\).

There is an exact terminating search: enumerate finite sets of rational dyadic source-square unions with interiors in \(S\), and positive rational proposed \(\delta\)'s. The deficit of each listed cut is a semialgebraic function of the parameters. One can use polygon intersection plus finite inclusion–exclusion: on finitely many branches choose intersections of supporting lines satisfying all halfplane inequalities, separate singular determinant cases, order valid vertices cyclically and use signed determinant area. Zero-area branches contribute zero. All coefficients are real algebraic. Exact quantifier elimination decides the universal OR of the deficit inequalities on the input parameter set. Dovetail enumeration; existence of a successful list and margin proves termination. This is an effective theorem in principle, not a claim that a practical QE run or an efficient list has been produced.

## 3. Effective three-move consequences

For any genuine three-move supported area coupling, omit a label \(i\) and apply the same finite test family to the remaining two moves in an explicitly large enough pose box. For the successful \(H_j\), those two moves transport at most their neighbor area of its source mass, while the third label transports the remainder. Hence its measure on \(H_j\) and therefore its total transported mass are at least \(\delta\). This bounds the *supported allocation mass* and, when supported in a closed dissection core, also the area of that closed core; it does not bound the area of the core's open interior.

The same finite family makes motion separation computable. Use any algebraic coefficient metric comparing the two orthogonal matrices and translation vectors. On the equality subspace for a given pair of the three moves, the three-move union reduces to a two-move union, so some listed cut has deficit at least \(\delta\). Continuity and compactness give a positive rational neighborhood of each equality subspace where some same cut still has three-move deficit at least \(\delta/2\). Enumerate rational metric radii, and use the same exact universal OR test on the subdomains where the pair distance is at most the given radius; the search terminates. Thus a lower bound on each pairwise motion distance is effectively obtainable. No general three-move exclusion, value of \(\delta\), or runtime bound for QE is asserted here.
