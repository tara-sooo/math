# Quantitative exclusive vertices and a whole exclusive side with two corners

**Two-placement necessity; classical, not a dissection exclusion.** Use the R1 regularized three-core cover by nonempty connected interiors with connected complements, inside distinct equal-area regular polygons. An exclusive point belongs to exactly one **closed** core. Let the two side counts be \(m>n\), let \(E_m,E_n\) count the exclusive true vertices in the corresponding placements, and put \(h=\lfloor n/2\rfloor\). Then
\[
 E_m>m\!\left(\frac{3(h-1)}{n}-1\right),\qquad
 E_n\ge 2n-3\lceil n/2\rceil.
\]
In particular the more-sided host has an exclusive **vertex**, not just a point of a side, if \(n=6\) or \(n\ge8\). The less-sided host has an exclusive vertex for every \(n\ge4\); for \(n=3\) use its larger diameter as in R33. If \(n\ge16\), **each of the two placements** has an entire exclusive side with both of its corner endpoints exclusive to the same label. These two labels need not be the same. A small true-rim segment beyond each endpoint is also exclusive to that label, giving a polygonal arc with two genuine convex turns.

## More-sided host: missing Gauss intervals

Write \(P\) for the centered regular \(m\)-gon with rim \(R\). For each \(i\), the actual core \(A_i\) is contained in a rigid copy \(Q_i\) of the other, regular \(n\)-gon. The inradii at fixed area satisfy \(r_n<r_m\), since \(k\tan(\pi/k)\) strictly decreases as \(k\) increases. Reflections and arbitrary translations are allowed. Let \(X_i\) be the indices of true vertices of \(P\) **not** in \(A_i\). It cannot be empty: \(Q_i\) would contain every vertex of \(P\), and convexity plus equal area would imply \(P=Q_i\), impossible. The case \(X_i\) equal to all \(m\) indices is allowed below.

For proper \(X_i\), let \(q_i\) be its number of cyclic consecutive blocks. Then \(q_i\le2\): by [R14](../round-14/finite_contact_ledger.md) the rim contact of \(A_i\) consists of at most two closed arcs/points, so its complement has at most two open gaps. A gap contains a consecutive (possibly empty) block of missed vertices. If \(q_i=2\), both gaps are nonempty in vertices, and **every vertex of \(X_i\) is exclusive**. Here is the separation argument. The frontier \(F_i=\partial A_i\) is a continuum and \(F_i\cap R=A_i\cap R\). Two points, one from each of two distinct gaps, cannot be in the same component of \(P\setminus F_i\). Otherwise a path in that relatively open locally path-connected set could, by its positive clearance from \(F_i\), be pushed into the interior and trimmed to a proper crosscut with the given rim endpoints. The two complementary rim arcs between these endpoints both contain \(F_i\)-points; the crosscut separates them in \(P\), contrary to the connectedness of \(F_i\). Each gap belongs to a complement component meeting the connected open interior of every owner of any gap point, by a relative half-neighborhood missing \(F_i\) and regular closure. Neither gap has owner \(i\); if either had both other colors, the other gap could have no owner. Thus each gap has just one owner throughout. This argument concerns the actual closed cores, not a choice between eligible containers.

Let \(N_i\subset S^1\) be the directions for which the exposed face of \(P\) has **all** of its vertices indexed by \(X_i\). For proper \(X_i\), this is exactly the union of \(q_i\) disjoint open arcs of total angle \(2\pi |X_i|/m\). Indeed the open normal cone of each missing vertex has angle \(2\pi/m\); an edge-normal endpoint is included precisely when both neighboring vertices are missing. These are *normal-fan* intervals, not radial intervals about the host center.

Let \(c_i\) be the center of \(Q_i\) in the \(P\)-coordinates. For each side normal \(u\) of \(Q_i\) with \(c_i\cdot u\le0\),
\[
 h_{Q_i}(u)=r_n+c_i\cdot u\le r_n<r_m\le h_P(u).
\]
No support vertex of \(P\) at \(u\) can be in \(A_i\), so \(u\in N_i\). There are at least \(h\) distinct such side normals, since they are equally spaced and the nonpositive directions form a closed semicircle (or the whole circle if \(c_i=0\)). An open arc containing \(s\ge1\) distinct such normals has width strictly greater than \((s-1)2\pi/n\); an empty open arc trivially satisfies the same bound for \(s=0\). Summing over the \(q_i\) arcs gives
\[
                    |X_i|>\frac{m(h-q_i)}{n}.
\]

If any \(q_i=2\), its missed vertices are all exclusive, so \(E_m\ge|X_i|>m(h-2)/n\). This implies the displayed bound because \(n+1\ge2h\). Otherwise all proper \(X_i\) have one block, thus \(|X_i|>m(h-1)/n\) for all labels, also trivially for any \(X_i\) equal to the full vertex set. With \(T_m\) the number of triply owned vertices, exact counting gives \(\sum_i |X_i|=m+E_m-T_m\): an exclusive vertex contributes two misses, an exactly-double vertex one, a triple vertex none. This proves the assertion. At \(n=6\) and every \(n\ge8\), the expression in parentheses is nonnegative; strict inequality matters at \(n=6,9\).

## Less-sided host and the two-corner conclusion

The circumradius \(R_k\) at fixed area strictly decreases with \(k\): \(k\sin(2\pi/k)\) increases since \(\sin x/x\) decreases on \((0,\pi)\). Each core in the \(n\)-gon fits in the smaller closed circumscribed disk of the other host. If that disk has center \(c\) measured from the \(n\)-gon center, every covered vertex \(v\) satisfies
\[
  2c\cdot v\ge R_n^2+|c|^2-R_m^2>0 .
\]
All covered vertices for one label therefore lie in an open semicircle, at most \(\lceil n/2\rceil\) vertices. The total incidence count is at least \(2n-E_n\), which proves the bound stated. For \(n=3\), the area-one triangle diameter exceeds the square diameter, which is the largest circumdiameter at \(m\ge4\); no label can own two triangular tips.

For even \(n\ge16\), \(m(1/2-3/n)\ge17(1/2-3/16)>4\). For odd \(n\ge17\), \(m(1/2-9/(2n))\ge18(1/2-9/34)>4\). The less-sided lower bound is at least seven throughout. Each placement therefore has at least five exclusive vertices. The exclusive rim loci have at most four open-arc components in total by [R14](../round-14/finite_contact_ledger.md): when all pairs meet, each label has at most one; in the missing-pair chain the center can have two and each leaf at most one. Thus two of the exclusive vertices lie in the same connected exclusive open arc. Ordered along it, consecutive polygon vertices in that arc bound an entire exclusive side; both endpoints lie strictly inside the open arc. This gives genuine, nonflat endpoint directions under the inherited rigid placement, but says nothing by itself about whether a transported bent arc continues through a bivalent switch or meets a triple owner.
