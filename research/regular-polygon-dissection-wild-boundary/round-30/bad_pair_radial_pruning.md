# Pair-only bad rays and an exact radial pruning rule

Continue the actual closed bad sets of R02, which transfer to at least one different bad owner at every placement and are circle-free in an all-three-non-Jordan witness. This is a topological strengthening of the geometric nonbacktracking route screen. It is **not** a complete pruning of the dense phase.

## Infinite relative order and compulsory label changes

If a nonbacktracking actual bad route eventually uses just two fixed labels \(i,j\), they alternate. Upon returning to one placement every two steps, its positions are the successive iterates of one fixed relative isometry \(f_i^{-1}f_j\) or its inverse. If the relative isometry is a nonzero translation or a glide reflection of nonzero drift, this is unbounded and impossible for a compact host. If it is an irrational-angle rotation, a noncentral point gives a dense circular orbit in the same closed bad tag after each return; this contradicts circle-freeness. The only infinite-order pair-only exception is the rotation center itself, giving the two-label pivot cycle. A finite-order alternating tail also eventually repeats its physical sites. Thus every infinite physically nonrepeating actual bad ray uses all three labels infinitely often, with or without a finite-order pair; the restrictions on relative order matter for possibly periodic routes. A direction rooted off the relevant pivot must be able to reach the third label before any infinite alternating extension. This is not a claim that an actual bad point at a pivot must leave its pivot cycle.

For one actual witness the same argument, using compactness of all tagged closed bad sets and excluding a fixed positive-radius neighborhood of the pivot, gives a uniform bound on the number of consecutive two-label steps from such a restricted start. Otherwise take a convergent subsequence of starting sites with lengths tending to infinity, fix the initial frame/label, and pass to the limit for each finite prefix. The resulting infinite alternating orbit contradicts the preceding dichotomy. The bound need not be uniform over different poses or different witnesses.

## Radius intervals and finite exceptional circle sites

Suppose the relative pair normalizes to \(1,g\), with irrational rotation \(g\) about \(o\), and the omitted label is \(h\). Work in the normalized plane, with source \(S\), target \(T\). Its geometrically eligible regions in the two placements are the two compact convex polygons
\[
         P_k=S\cap h^{-1}T,\qquad Q_k=hS\cap T .
\]
For radius \(r>0\) define \(L_r=(P_k\cup Q_k)\cap \{x:|x-o|=r\}\). If the \(g\)-orbit of a point of this circle misses \(L_r\), that point is not in any actual closed bad tag (source or target): only the fixed pair could be followed forever there, forbidden by the preceding argument. In particular a whole noncentral circle can be removed if \(L_r\) is empty, even if the geometry permits a full alternating circle.

The possible radii of a nonempty compact convex polygon form one closed interval, exactly [distance from \(o\) to the polygon, maximal vertex distance from \(o\)]. The minimum is attained either at \(o\) or at an edge projection or vertex; the maximum at a vertex. Thus empty \(L_r\) is a finite interval predicate. If \(L_r\) is finite, actual closed bad points on that circle can lie only in its countable saturation under \(g\). In particular there is no nondegenerate bad continuum contained in that circle. This applies at an exposed minimum or maximum radius whenever the other eligibility polygon supplies no circular arc there. It does not conclude that the countable saturation is empty or discrete.

The [second exact dense cover](viable_disk_dense_cover.md) shows a limit on this pruning: every relative pair is infinite, but a positive-area geometric candidate subsystem has an indefinite route using all three labels each block. That geometric configuration still fails area Hall, so no actual circle-free bad supports or actual dissection have been constructed.
