# Algebraic projection rank imposes a fractal dimension bound on infinite dynamics

**Paper theorem.** Work on one actual D3 oriented affine-line orbit with finite actual orthogonal image. Suppose the projected translation subgroup has rational rank \(r\ge2\), and after multiplying all its coordinates by one nonzero common real constant a \(\mathbb Z\)-basis is algebraic. If there is positive escaping mass, the bounded union of carrying frontier sets **restricted to points of infinite physical closed-owner orbit** has lower Minkowski dimension at least
\[
                            1+\frac1{r-1}.
\]
The same conclusion holds for the closed bad tags restricted to infinite physical bad-only orbit when there is a positive-mass bad-only escape class. In rank two the [area theorem](rank_two_planar_area_flux.md) is stronger. In rank three this dimension threshold is \(3/2\); in rank four it is \(4/3\), without a boundary area or mismatch assumption. The bound is on the finite union, not automatically the lower dimension of each tag.

## 1. Line spacing from an algebraic projected basis

Use the finite linear representatives and projected increments of [the rank-two argument](rank_two_planar_area_flux.md). On the word ball of radius \(N\) from the finitely many true side seeds, after undoing one linear representative all considered lines from that family are parallel, with heights
\[
                         c+\sum_{j=1}^r m_j\alpha_j,\qquad |m_j|\le C(N+1).
\]
The same reference offset can be used for all seed occurrences in the orbit by incorporating finitely long words from the reference; alternatively take finitely many seed families. Spacing is needed only within each of these finitely many parallel families. There is no claim of uniform separation between lines with different normals.

For any \(s>0\) for which
\[
     \left|\sum_{j=1}^r p_j\alpha_j\right|\ge c_s\|p\|_\infty^{-s}
                         \qquad(p\in\mathbb Z^r\setminus\{0\}),
\]
the distinct heights in each family have separation at least a fixed positive multiple of \(N^{-s}\). An elementary such exponent is \(s=D-1\), where, after the common scaling, the coefficients lie in a degree-\(D\) number field. Clear denominators so the nonzero sum is an algebraic integer. Its nonzero integer norm has absolute value at least one, and each nondistinguished conjugate has size \(O(\|p\|_\infty)\). This gives the bound at the distinguished real embedding.

For arbitrary real algebraic \(\mathbb Q\)-independent coefficients, Schmidt's [archimedean subspace theorem](https://doi.org/10.2307/1970824) gives this separation for every \(s=r-1+\varepsilon\), \(\varepsilon>0\). For clarity apply the theorem in dimension \(r\) to the independent algebraic forms \(L=\sum\alpha_j p_j,p_2,\ldots,p_r\) (after the common scaling). If \(|L|<\|p\|_\infty^{-(r-1+\varepsilon)}\), their product is smaller than \(\|p\|_\infty^{-\varepsilon}\); all such integer points lie in finitely many proper rational subspaces. On the integer lattice of each such subspace, use a basis and equivalent norms. The restricted coefficients remain rationally independent because \(L\) has no nonzero rational vector in its kernel. Induct on dimension with \(\varepsilon/2\) to give a stronger exponent \(d-1+\varepsilon/2\) in dimension \(d<r\), and hence only finitely many exceptions in each subspace. The rank-one induction is elementary. Taking the minimum over the finitely many remaining nonzero normalized values supplies the needed multiplicative constant. No effective cutoff is claimed for the Schmidt improvement.

## 2. The disjoint-strip estimate counts the selected infinite orbit support

As in the rank-two theorem, arclength almost every escaping true-side root has an actual point stabilizer of size at most two, so distinct tagged frame times give infinitely many physical orbit points. Every later visited vertex is in that same infinite physical orbit. This statement uses actual legal edges, not abstract group orbits. Fix the selected positive-mass escaping subset and let \(E\) be the corresponding finite union across placements and labels of bounded carrying frontier points of infinite physical orbit (or closed bad tag points of infinite physical bad-only orbit for a bad-only class). These sets may be just Borel; thickening them or their closures gives the same open neighborhoods. Projection of D3's disjoint escaping layers gives
\[
 Nm\ \le\ \sum_{P}\sum_{(\ell,\nu_\ell)\in\mathcal O_N}
                  \mathcal H^1(E_P\cap\ell)
\]
up to an irrelevant fixed count of the first layer, where \(m>0\) is the chosen escape mass.

Within each fixed parallel family at depth \(N\), choose \(\delta_N=cN^{-s}\) with \(c>0\) small enough for strips of radius \(\delta_N\) from distinct lines to be disjoint. Thickening each \(E_P\cap\ell\) by \((-\delta_N,\delta_N)\) in the normal direction gives area exactly \(2\delta_N\mathcal H^1(E_P\cap\ell)\) by product measure. Each thickened slice lies in \((E_P)_{\delta_N}\), its open Euclidean \(\delta_N\)-neighborhood. Summing over the finitely many families, and allowing the fixed placement multiplicity, yields
\[
                    |E_{\delta_N}|_{\rm area}\ \ge\ c'\,m\,N\delta_N .
\]
This holds for all sufficiently large integers \(N\). The scales \(\delta_{N+1}/\delta_N\to1\) and monotonicity of neighborhood area give \(|E_\delta|\gtrsim\delta^{\,1-1/s}\) at all sufficiently small \(\delta\). In dimension two this implies lower Minkowski dimension at least \(1+1/s\). First use the elementary field degree bound if desired, then let \(\varepsilon\downarrow0\) in the Schmidt bound to obtain \(1+1/(r-1)\). A fixed \(\varepsilon\) has its own constant; no critical-scale content estimate is inferred after taking this limit.

If a pair of actual labels has finite-order relative motion, D3's bounded-gap circulation forces any escaping ray to meet the remaining label in a fixed positive fraction of depths. Counting those marked layers gives the same lower dimension bound for the infinite-orbit part of that one frontier, since its two placements are isometric. Otherwise the finite union may have large lower dimension without any individual tag having the same lower bound (although at least one attains the corresponding upper dimension bound).

Thus a smaller box-dimension bound on the relevant frontier union can exclude escape at higher algebraic projection rank even when the total arclength is infinite. For \(r>2\), plane-null frontiers may still have box dimension above the threshold, so this particular estimate does not exclude them. No positive-area conclusion is asserted there.
