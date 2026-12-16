# Triple bad strata have uniformly bounded exits to two-owner strata

**Paper theorem.** The conclusion uses only the actual isometries on a bounded exact three-core cover, WILD-LOCUS from Round 02, and absence of a common fixed point of the relative motions (forced for the noncongruent regular-host problem by Round 01). It has no side-count, period, or boundary-area restriction and does not require separated triple sites.

Let the source be \(S\) and target \(T\), and let \(B_i\) be the compact closed bad loci (closures of actual points of non-local-connectivity). In separate source and target planes form the physical bad sets
\[
D_S=\bigcup_i B_i,\qquad D_T=\bigcup_i f_i B_i.
\]
Let \(Q_S,Q_T\) be the triple intersections and \(P_S=D_S\setminus Q_S,\ P_T=D_T\setminus Q_T\). Every point of \(P_S,P_T\) has **exactly two** bad labels, by WILD-LOCUS. These are statements about the closed bad loci, not assertions of actual non-local-connectivity at every point of them.

At a source point a transition of label \(i\) applies the actual \(f_i:S\to T\) and requires that the current point lie in \(B_i\); a target transition applies \(f_i^{-1}\) and has the analogous requirement for \(f_i B_i\). At a triple point all three labels are legal. A legal step always lands in the bad set of the other placement, even when it ceases to be triple.

## 1. A fixed word with bounded first exit

Postcompose the target by \(f_1^{-1}\), so \(f_1\) is the identity in the normalized coordinates. In the relative group \(G=\langle f_2,f_3\rangle\), the kernel of the linear-part map to \(O(2)\) contains a nonzero translation. For if that kernel were trivial and \(G\) had a nonidentity direct element, this element would be a rotation about some point \(o\). The direct subgroup would be abelian by its injection into \(SO(2)\), so its elements would fix \(o\). Any reversing element conjugates the rotation to a direct element whose center is the image of \(o\), which must again be \(o\). If there is no nonidentity direct element, the group has at most two elements and any reversing element has order two, hence is a reflection. In both cases \(G\) has a common fixed point, a contradiction.

Choose \(w\in G\) a nonzero translation by \(v\), and a fixed letter expression of \(w\) of length \(L\) in \(f_2^{\pm1}, f_3^{\pm1}\). Each letter is realized from \(S\) back to \(S\) by two alternating transitions, inserting the label-1 identity at the needed end. It is equally realized from \(T\) back to \(T\) by inserting that identity at the other end. Even for bad vertices, these sequences use actual labels, not elements of the closure. Choose any integer \(m\) with \(m|v|>\max(\operatorname{diam} S,\operatorname{diam} T)\).

For either starting placement, take the predetermined alternating word for \(w^m\) of length \(M=2Lm\). For every triple starting point, follow it until the first nontriple point. At every preceding stage the required label is legal. If all \(M\) steps remained triple, their endpoint would be the translated point \(p+mv\) in the same host, contradicting the diameter bound. The first nontriple point is still bad and therefore has exactly two bad labels. **Every triple point has an actual two-owner bad exit within the same fixed finite list of prefixes.**

A fortiori there is no nonempty compact triple-only subsystem closed under all available edges. This does not imply that every path exits the triple stratum: it specifies at least one short exit, and an orbit may return to triple points or follow a different infinite path.

## 2. Isometric stratification and consequences

In a chosen placement let \(W_j\) be the \(j\)-step prefix isometry, interpreted on coordinates even if the route is not legal, and let \(\epsilon_j\) name the reached placement. Define compact survival sets in its starting triple locus \(Q\):
\[
Q_0=Q,\qquad Q_j=Q\cap\bigcap_{k=1}^j W_k^{-1}Q_{\epsilon_k}.
\]
They are nested with \(Q_M=\varnothing\). For \(p\in Q_{j-1}\setminus Q_j\), all earlier labels are legal and \(W_j p\in P_{\epsilon_j}\). Consequently
\[
Q =\bigcup_{j=1}^M(Q_{j-1}\setminus Q_j)
  \ \subset\ \bigcup_{j=1}^M W_j^{-1}P_{\epsilon_j}.
\]
The pieces of this finite partition are locally closed; the first-exit index is locally constant off the union of the relative boundaries of the finitely many \(Q_j\). In any compact subspace \(K\subset Q\) use the boundaries relative to \(K\); each is nowhere dense, so the first-exit index is locally constant on a relatively dense open subset of \(K\). On such a patch \(K\) maps by one fixed isometry into a genuine two-bad-owner stratum. If \(K\) is a nondegenerate continuum, every nonempty relatively open patch contains a nondegenerate compact subcontinuum with this fixed-exit property: pick a locally constant subpatch, intersect \(K\) with a small closed ball there, and take its component through the center, which reaches the ball boundary by the elementary compact boundary-bumping argument in R2 §4.2.

Thus any isometry-invariant hereditary property closed under finite unions that holds of the two-owner strata automatically holds of the triple strata. In particular the Hausdorff dimension of the union of the two triple strata is at most that of the union of the two two-owner strata, and the corresponding \(s\)-dimensional Hausdorff measures satisfy the finite-cover bound by the sum over the stated prefixes (combine both starting placements for the union). A null-area hypothesis on both two-owner bad strata would also imply null area of the triple strata, but this theorem supplies no such measure hypothesis.

The finite cover tracks actual points and transports; it does not make the entire branch partition clopen, imply a global finite itinerary graph, or transport a whole arbitrary triple continuum by **one** rigid motion without subdivision. [The exact same-square dense example](triple_slit_dense.md) realizes short exits from its triple slit onto the two-owner satellite slits even when two-owner bad supports accumulate back onto it. That fixture has congruent hosts and is not a counterexample to the noncongruent-host theorem.
