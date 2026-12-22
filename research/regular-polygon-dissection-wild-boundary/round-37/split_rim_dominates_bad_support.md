# A split true rim forces one material to contain every bad point

**General three-core theorem.** In the alleged unrestricted counterexample, work in either placement of the three regular closed materials. Write \(P\) for its polygon, \(A_i=\overline{U_i}\) for the three connected-interior cores, \(F_i=\partial A_i\), \(B_i\) for their intrinsic **closed** bad loci, and \(D=\bigcup_iB_i\). If \(A_i\cap\partial P\) is disconnected, then
\[
                         B_i=D=B_j\cup B_k.                    \tag{1}
\]
All three materials are wild in this reduction. A good point means there is an actual local Jordan-wall chart for its material (with open sides), as in R2. We use no differentiability, boundary-length, area, or global local-connectedness hypothesis. The statement applies in particular to polygons of any side counts and motions of either determinant. It is not the general four-component bound.

There are two useful consequences. If at least one true-rim trace splits in **each** placement, then the set of dominant materials (those whose whole closed bad locus equals the union) is the **same set of names** on the two sides. There are at most two such names. Whenever two names occur, their relative motion has finite order, and the triple bad set is the entire bad locus of the remaining label, a set containing a nondegenerate continuum in each placement. For a single split in just one tag one already obtains, independently of the other tag, a two-map stationary polygon test, including a finite linear test with arbitrary finite word memory below.

## 1. A separated interior determines the rim germs too

By the [R14 finite contact ledger, §2](../round-14/finite_contact_ledger.md), each closed rim trace consists of at most two compact arcs or points. It has two components exactly when \(v_i=0\): there is no interior contact of the other two materials off \(A_i\). Then
\[
 \operatorname{int}P\setminus A_i=U_j\sqcup U_k .
\]
In particular \(P_{jk}=A_j\cap A_k\subset A_i\) **also on the true rim**. A point there missing \(A_i\) has a small relative polygon neighborhood with connected two-dimensional interior avoiding \(A_i\). That interior could not approach both \(U_j\) and \(U_k\), since it is partitioned by the two disjoint opens above. Points in the closures of both interiors would force both to enter it.

We claim \(B_j\cap B_k\subset B_i\). An alleged exception \(p\) belongs to the full triple by the last paragraph, but is a good point of \(i\). In the interior of the host the outside half of its Jordan chart is a connected open set partitioned by \(U_j,U_k\), both of which must approach \(p\); this is impossible.

At a true rim point the outside of \(A_i\) *inside the host* need not be connected, so do not use the same argument. In a neighborhood of \(p\), the Jordan wall of \(i\) and the true polygon boundary each have two arms. Their intersection there is just the local rim trace of \(A_i\) (as \(A_i\subset P\)), which by R14 is locally either the point, a single shared rim arm, or both rim arms. After shortening the arms there are no other crossings. Their finite union is an embedded finite star, where shared arms are counted once. A small topological disk cuts each surviving arm once and has precisely the intervening open sectors. This is the ordinary planar finite-star/Jordan-Schoenflies fact; it does not require a positive angle between two different arms. Equivalently one can first straighten the true boundary, then slit the host half-disk along the incident inner Jordan branches. Both unshared arms of \(F_i\) lie inside the host, and the \(U_i\) side of the wall cannot contain any point of the open exterior of \(P\). There are at most two remaining local sectors inside \(P\) but outside \(A_i\): two only if both inward wall arms are unshared. By \(v_i=0\), each entire such connected sector is \(U_j\) or \(U_k\). Both colors approach \(p\), so there are exactly two sectors and exactly one of each color. In a smaller chart the closure of each such color is the closure of its single sector, by regular closedness. Its two bounding half-arms form a local Jordan wall with the two open sides. Thus both \(j,k\) are good at \(p\), contrary to the chosen point. True vertices, tangencies and cusps cause no further case.

Every closed bad point has at least two bad owners (WILD-LOCUS, R2). If a point of \(B_j\) were missing \(B_i\), it would belong to \(B_j\cap B_k\), already ruled out. Symmetrically for \(k\); and WILD-LOCUS gives the reverse inclusion \(B_i\subset B_j\cup B_k\). This proves (1). It does **not** assert every full triple point on the rim is bad for \(i\); an isolated three-good sector fan does not violate the general argument. For the special triangle with one actual remote, [the single-remote proof](single_remote_bad_continuum_and_corner_transfer.md) has additional information about the whole full triple.

## 2. Identify dominant names across tags

Fix any isometry-invariant strictly inclusion-increasing weight on nonempty compact sets, for instance the integrated area of their radius-\(r\) neighborhoods with weight \(e^{-r}\), as in [the earlier center theorem](dendrite_centers_and_indecomposable_bad_obstructions.md). Strictness follows from a ball about a point of the larger compactum at positive distance from the smaller. Write \(w_i=w(B_i^S)=w(B_i^T)\). In any placement with at least one dominant material, the set of dominant names is exactly
\[
                      M=\{i:w_i=\max_j w_j\}.                  \tag{2}
\]
Indeed all the other supports lie inside a dominant support, so equality of weights there means equality of the compact sets, not merely equality of an area. Thus whenever there is a split in each tag all split names, even from different tags, belong to this *same* \(M\), and (2) describes the entire dominance profile in both tags.

If \(M=\{1,2,3\}\), the three bad sets are equal in both placements. Each relative motion would preserve the same nonempty compact source support. The relative group cannot then have plane-dense translations, contrary to the earlier [proper-group exclusion](../round-28/complete_proper_nondiscrete.md). If \(i,j\in M\) are distinct, \(g=f_i^{-1}f_j\) preserves their common compact source bad locus \(B\). It has finite order: translation and glide without fixed point cannot preserve a nonempty compactum, and a rotation of infinite order would put the entire circle through any noncentral point into \(B\). The bad set is nonempty and perfect, so such a point exists. A Jordan circle in this bad subset of a single wild core's two-domain frontier is impossible by [R16, §1](../round-16/slit_contact_dynamics.md) (a proper compact subset cannot separate, and a Jordan entire frontier is not wild). Thus \(M\) has size at most two. If it has size two, the triple bad set in *each* tag is the bad set of the remaining material; it is nonempty perfect, not finite, hence contains a nondegenerate continuum by [the R34 dichotomy](../round-34/genuine_triple_bad_dichotomy.md). We do not infer that this continuum is locally connected.

In particular, when every pair of relative motions has infinite order and each tag has a split, there is one and the same unique possible split name on both sides. Two different split names in one tag force there to be no split in the other under this infinite-order hypothesis. If one tag has three equal bad sets, its opposite has no inclusion between *any pair* of bad sets: they are congruent compacta, so a containment is equality, the third lies inside by WILD-LOCUS and is also equal by congruence, which was ruled out. Thus in this case all opposite rim traces are connected or empty, and by the [independently proved common-support theorem](common_bad_support_forces_opposite_triple_continuum.md) the opposite triple-bad set still contains a nondegenerate continuum.

## 3. The stationary obstruction for any single split

Only (1) on the source is required here. After applying \(f_i^{-1}\) to the target the named maps are \(1,g_j,g_k\). Write \(T\) for this normalized target and set
\[
 V=S\cap T,\qquad H_l=V\cap g_l^{-1}V,\quad l=j,k.
\]
They are compact convex polygons (possibly lower dimensional or empty). In particular \(B_i^S\subset V\). At every \(x\in B_i^S\), take the actual \(i\)-edge (identity) to the target. That target point has another bad label \(l\), so \(y=g_l^{-1}x\in B_l^S\subset B_i^S\). Thus \(y\in H_l\) and \(g_l y=x\). Iterating **backwards**, starting at *any* prescribed point of \(B_i^S\), yields an infinite sequence of actual edges \(x_{d+1}\stackrel{g_{l_d}}{\longmapsto} x_d\) inside \(V\); no claim of distinct physical points is made. Its empirical edge measures have, along a subsequence, weak limits \(\eta_l\) of total mass one, supported on \(B_l^S\cap H_l\), satisfying
\[
        \eta_j+\eta_k=(g_j)_*\eta_j+(g_k)_*\eta_k .            \tag{3}
\]
This is a probability on the bad orbit, **not** the area allocation. It may be supported on only one label or on finitely many points. One can restrict all limiting supports to the tail cluster of the chosen sequence. The proof is telescoping for continuous functions on the compact orbit closure. This generalizes the [single-remote stationary test, §5](single_remote_bad_continuum_and_corner_transfer.md).

For \(g_l x=R_l x+t_l\), the functions \(x\mapsto (g_l x-x,|g_lx|^2-|x|^2)\) are affine. Consequently zero belongs to the convex hull of these three-coordinate vectors evaluated at the vertices of the two \(H_l\). A nonempty lower-dimensional \(H_l\) contributes its endpoints or its singleton. If both \(H_l\) are empty, there is no such orbit in the first place.

**Finite-word refinement.** For a word \(w=l_1\ldots l_N\) in chronological *forward* order, let \(G_a=g_{l_a}\cdots g_{l_1}\) for \(1\le a\le N\), \(G_0=1\), and define the polygon of feasible starts \(H_w=\bigcap_{a=0}^N G_a^{-1}V\). The empirical distribution of length-\(N\) windows of the same backwards-built ray (read the edges inside each window in forward direction) has, on a common subsequence, edge masses \(p_w\ge0\) and unnormalized first moments \(m_w\in p_w H_w\), with \(\sum_w p_w=1\). For an empty polygon set \(p_w=0,m_w=0\). For each context \(u\) of length \(N-1\), the overlap of consecutive windows gives
\[
       \sum_{a=j,k}p_{ua}=\sum_{b=j,k}p_{bu},\qquad
       \sum_{a=j,k}m_{ua}=\sum_{b=j,k}(R_bm_{bu}+p_{bu}t_b).
\]
These are just the mass and start-position of occurrences of \(u\), tallied by extending at its end or at its beginning; only the two end windows of a finite sample are unpaired. Telescoping squared norm gives in addition
\[
 \sum_{w=l_1\ldots l_N}\bigl(2t_{l_1}\cdot R_{l_1}m_w+
 |t_{l_1}|^2p_w\bigr)=0 .
\]
All these are finite linear tests: assign nonnegative weights to the finitely many vertices of each \(H_w\) with sum \(p_w\) and weighted sum \(m_w\). They may be strengthened by retaining in the window a state in any finite quotient of the linear group, updated along each step. Use the same overlap equations separately for the initial state of \(u\); an extension at the beginning sends its initial state through the named first map. The backwards sequence can consistently be assigned such states starting from any terminal state because the actions on the finite quotient are invertible.

Neither this compact two-map viability test nor its finite relaxations construct the materials or decide the remaining dense-group cases. In particular an unsplit tag may have all three interior pair-only contacts, and a closed bad orbit does not in itself produce a regularized counterexample.
