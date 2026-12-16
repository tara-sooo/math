# Measured bridge-block dichotomy and exact finite-cut portal germs

**Round 29, classical.** Use the regularized exact three-core model and the actual physical graph of closed bad edges on the two tagged placements. Work on the free planar-conull set (discard fixed loci of all nonidentity actual maps and their actual word images). WILD-LOCUS gives physical bad degrees \(2,3\); R13 tame-signature switching excludes any bad bridge with a finite side. The actual Euclidean group is amenable, and planar measure on the two placements is invariant under all partial actual-edge isometries. This note has two different measure scopes: the graph theorem is **planar-a.e.**; the local portal identities are pointwise at the stated framed roots. In particular a D3 escaping arclength ray need not satisfy the planar generic graph theorem.

## 1. Measured bridge-block dichotomy on infinite bad components

Delete all bridges (edges that lie on no finite cycle). The connected components of the remaining graph are called **blocks**, with singleton blocks allowed. For planar-almost every vertex whose full bad component is infinite, that component is either:

* one **infinite bridgeless** block; or
* a **bi-infinite chain of finite blocks**, each with exactly two incident bridges.

There is no mixed finite/infinite-block component on a positive-area set. In a finite block of the second type, the number of its degree-three vertices of the original bad graph equals twice its internal cycle rank. The conclusion does not rule out positive-area infinite branching inside one bridgeless block.

Here is the finite-window proof. All graph tests used below are Borel: finite cycles are a countable collection of word witnesses, block connectivity is counted by finite nonbridge paths, and block cardinalities and the condition of an infinite full component can be tested by finite witnesses. Restrict first to the actual-edge-saturated infinite bad components \(X\), with their tagged planar area. For finite nonempty \(F\) in the actual group, induce the framed graph on both tags over frames in \(F\). Write \(e_F^{\mathrm{br}}\) for its number of edges that are bridges in the original full graph, and \(c_F^{\mathrm{int}}\) for the number of connected components after deleting those edges in the finite induced graph. Contracting the latter components leaves a forest: a cycle in that contraction would give a path avoiding some original bridge between its original endpoints. Thus \(e_F^{\mathrm{br}}\le c_F^{\mathrm{int}}\).

For a vertex \(x\in X\), write \(b_r(x)\) for the number of vertices in the radius-\(r\) ball in its nonbridge block. Counting each finite induced component by the reciprocal of its size at every vertex, the contribution at a frame is at most \(1/b_r(x)\) whenever all actual words of length at most \(r\) from that frame remain in \(F\), and at most \(1\) otherwise. The words with that length form a finite set. Changing variables by each actual affine frame and taking left Følner sets, the latter frame-boundary loss tends to zero for each fixed \(r\). Hence
\[
      \limsup_F |F|^{-1}\int c_F^{\mathrm{int}}\,dx
           \le \int_X b_r(x)^{-1}\,dx .
\]
Let \(r\to\infty\) and use dominated convergence; the right side tends to \(\int_X |B(x)|^{-1}\,dx\), taking the reciprocal as zero for infinite blocks. As in R13 the integral of \(e_F^{\mathrm{br}}\) divided by \(|F|\) tends to the total area of bridge edges (one source area per edge label), so
\[
                   |\mathcal E_{\rm br}|\le
                    \int_{\{|B(x)|<\infty\}}|B(x)|^{-1}\,dx.
\]

Choose the lexicographically least tagged vertex of each finite block as its representative. This is Borel by finite-word enumeration. Transport to the representative by a canonical actual legal word (choose the first among countably many realizing words); piecewise isometry and counting give
\[
  \int_{\{|B|<\infty\}} |B(x)|^{-1}\,dx
            =|\{\text{finite-block representatives}\}|.
\]
For the same reason, total planar area of bridge endpoints, counted with multiplicity, in finite blocks is the integral over these representatives of the number of incident bridges per block. Every finite block in an infinite component has at least two such bridges: zero would make it the full finite component, and a sole bridge would cut off this finite side. Thus finite-block endpoint area is at least twice the representative area. But endpoint area of **all** bridges is \(2|\mathcal E_{\rm br}|\), at most that same bound. Equality follows: almost every finite block has two bridges and almost no vertex in an infinite block is a bridge endpoint. Saturate the exceptional null sets under the countably many actual moves. Typical infinite components now cannot mix finite and infinite blocks; an infinite block has no bridge and is the whole component; in the finite-block case the contracted tree has degree exactly two and is a doubly infinite chain. Finally for a finite two-portal block \(B\), if \(v,e,q\) are its vertex count, internal edge count and original degree-three vertex count, then \(2v+q=2e+2\), so \(q=2(e-v+1)\).

If all closed owners in such a component are bad (e.g. on the saturated no-good-leakage straight locus), all actual closed-owner matchings are bad matchings. At a free rim-avoiding root the actual graph is matching-covered by regular closure and generic framed matching limits. Thus each portal bridge can be used and can be avoided in some matching (some other incident edge at its endpoint is also allowed). Inside any finite two-portal block, if the endpoint signs are \(\sigma_L,\sigma_R\in\{+1,-1\}\) according as they are in source or target, the two portal bits satisfy
\[
          \sigma_L b_L+\sigma_R b_R=|B_S|-|B_T|.
\]
Same-sign endpoints force exactly one portal used, and opposite-sign endpoints force both or neither; both permitted patterns occur. These two-state equality/xor constraints give exactly two bridge-bit assignments on the infinite chain (internal block matchings may have further choices). The block imbalance is \((\sigma_L+\sigma_R)/2\), so the imbalance of every consecutive finite interval of blocks is \(0\) or \(\pm1\) by telescoping opposite signs across each bridge. Without the no-good-leakage hypothesis, this paragraph is not a claim of perfect matching saturation **within** the bad graph; the preceding measured bridge theorem still applies.

## 2. General finite-cut portal identity as a local equality of generic probes

At a free tagged root, take any finite set \(W\) of vertices of its actual full closed-owner component, represented by their actual frames. Choose a common small base disk so every unlisted closed owner at every tested frame remains absent by clearance. If all those host positions lie in open hosts, shrink to keep their host membership fixed. For generic nearby base points the exact planar allocation gives a matching, and internal selected edges cancel in the difference of matched vertex counts. Thus on the dense generic set there is the exact local equality
\[
                  \sum_{e\ {\rm portal}}\sigma_e\, b_e
                                  =|W_S|-|W_T|. \tag{1}
\]
Here portals are actual listed closed edges crossing \(W\), \(\sigma_e\) is the sign of their endpoint in \(W\), and \(b_e\) is the open owner indicator pulled back by the frame of that endpoint. These open owner germs are **regular open** (interiors of regular closed cores, restricted to the open test disk). The equality is on generic points, not a planar-a.e. identity to be integrated over the disk; omitted frontiers can have positive area.

In particular for a finite two-portal block with no good leakage, (1) and variation of both portal bits force equality or XOR of the open portal indicators. Equality on the dense set implies equality of the regular-open germs (take closure and then interior relative to the open disk). In the XOR case the regular opens are disjoint with dense union, hence each is exactly the exterior of the other's closure relative to the disk. This gives coincidence of the **whole frontier germ** under the actual affine portal-to-portal map. A regular-open equality transports full and absent half-sides and tangent balls without changing status; regular-open complementation swaps full and absent. Clip the radius so the corresponding entire test ball lies inside the common disk. Thus the block's internal triple vertices need not have positive individual half-side guards.

## 3. Aligned rims and good leakage for a generic D3 through-block passage

This is a conditional statement about an **actual** D3 escaping arclength ray meeting actual two-portal finite blocks. The planar-a.e. block theorem does not license assuming this for every escaping root.

First remove one countable arclength-null seed exception to obtain local straight carriage at **every** actual closed-owner visit, including off the selected ray. On each of the countably many actual orbit lines and each nondegenerate full straight interval component of a labelled frontier slice, the closed trace of any other label is a finite union of intervals/points by R16. Exclude all their endpoints/isolated points and carrier tips, pulled back by all actual words. At a generic true-side start every initial closed owner has a two-sided straight germ on its side line by the finite rim signature. Induct along any legal word: the current refraction line is transported by the chosen owner move, and every next incident label carries its germ by the trace exclusion. Distinct paths to a common vertex give the same actual frame because the root is free. Also discard all word preimages of host vertices and true-rim intersections transverse to the transported line; these are countable. Thus any centered rim encountered in a tested block is collinear with its transported line, and any good closed-owner collar there or in the interior is exactly the corresponding straight germ locally (a two-sided segment in one local Jordan arc).

Take a free tested D3 ray that passes through a finite bad block via **both** portals of its actual bad graph. In a sufficiently small common disk the host-presence bits at its finite framed vertices are constant on each base half-disk, giving counts \(\Delta_\pm\). A possible outside good-owner edge has a local straight good collar, so its selection bit is likewise constant on each half-disk (it equals its actual open-owner half-side membership there); let \(\Gamma_\pm\) be their signed sums. Internal good edges cancel in the count of matched framed vertices. On each half of the disk the generic matching therefore gives
\[
               \sigma_L b_L+\sigma_R b_R=\Delta_\pm-\Gamma_\pm . \tag{2}
\]
Both portal edges occur in the same directed D3 difference path, entering and leaving the block. Their **signed** plus/minus bit differences cancel. The D3 infinitesimal probe configurations at these framed states have the specified host/collar bits: for a local straight interior wall or rim the normal probes select its two known half-sides. Thus (2) has the **same** right-hand side on both halves. The same equality/complement conclusion now holds across the full common disk, including the central line by regular closure, with no no-good-leakage hypothesis for such a through passage. If a block contains the starting endpoint of a D3 ray and has only an exit on that ray, this cancellation need not hold; if its two half-side right-hand sides differ, one of the two-bit sums is at an extreme, which forces both portal bits on that half and can initialize a full/absent opening there. Otherwise one needs a separate positive opening before using compressed transport.

A compressed sequence of actual through-block passages can therefore carry a previously initialized positive full/absent tangent opening, with status determined by Eq/Xor and clipped by the local test-disk radii. The unique-nearest-point rods of the tangent-ball argument apply not only to a full owner (rods inside \(U_i\)) but also to an absent owner (rods disjoint from \(A_i\)); after clipping by a fixed global maximum all rods stay in a bounded host neighborhood. On actual D3 samples the clipped radii at such portal visits are summable by the same finite-tag/normal multiplicity and arclength budget. Thus a ray to which these conditional compressed transfers apply indefinitely cannot have all of its block-test clearances uniformly positive. This is not asserted to locate the vanishing guard at a portal triple point, since guards also include internal framed vertices, absent good labels and good collar radii within the finite block.

The graph dichotomy does not supply finite cycle blocks on an arclength law automatically, does not force infinite physical components to be trees or theta graphs, and does not exclude the separate infinite bridgeless-block regime.
