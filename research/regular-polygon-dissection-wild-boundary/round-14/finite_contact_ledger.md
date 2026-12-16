# A finite continuum ledger for actual closed contacts

**Paper theorem in one placement, valid for arbitrary wild compact frontiers.** In the exact three-core cover of a closed Jordan polygon \(S\), assume the R1/R2 regular closed, nonempty connected-interior and connected-complement conditions. Write \(A_1,A_2,A_3\) for the cores, \(U_i=\operatorname{int}A_i\), and \(P_{ij}=A_i\cap A_j\). Put \(K=A_1\cap A_2\cap A_3\). These are the **closed physical contacts**, not the closed bad loci. In particular this result does not bound the number of components of the triple bad locus as a closed subset of \(K\).

1. Each nonempty pair contact has at most two continuum components. If all three pairs meet, \(K\) has exactly \(4-\sum_i u_i\) components, where \(u_i=1\) if label \(i\) has an exclusive rim point and \(0\) otherwise. If some pair is absent, the other two pair contacts are connected, all \(u_i=1\), and the triple contact is empty.
2. For each core its closed contact with the true host rim is the union of at most two closed rim arcs or points (or is empty). This holds even for positive-area wild frontiers. Hence the **closed owner signature** on the rim is constant on a finite collection of open side subintervals; the closed bad membership can still vary inside such an interval.
3. Contact blocks are nonseparating, and finite simultaneous contact words made from chosen compact blocks across both placements have a finite continuum-component bound. It concerns membership in closed blocks, not the Boolean differences needed to isolate general bad itineraries.

We use standard Alexander duality and Mayer–Vietoris for compacta in \(S^2\), with \(\mathbb Q\)-valued Čech cohomology; see the explicit compact-set versions recorded in [Pardon, §2](https://web.math.princeton.edu/~jpardon/manuscripts/08_hilbertsmith.pdf). In degree zero, finite \(\dim \check H^0(E)\) is the number of connected components of a compact \(E\) (zero for the empty set); this follows because components and quasicomponents agree. If there were arbitrarily many components, finitely many of them can be distinguished by clopen sets, giving arbitrarily many independent locally constant functions. In degree one the Betti number \(b_1(E)\) counts bounded complementary components for a compact \(E\) in the plane, by duality. Thus nonseparating compacta have \(b_1=0\). All steps here concern closed compact sets, not a cell complex of the original seams.

## 1. Pair-contact and triple-contact counts

The complement of \(A_j\cup A_k\) has at most two components. Inside the host it is exactly \(U_i\) on \(\operatorname{int}S\), since a point missing both other closed owners has a small ball wholly in \(A_i\). Outside \(S\) the exterior is connected. The only remaining points are on the rim. If a rim point misses the other two cores, a ball there in the complement connects the interior \(U_i\) and exterior of the host. Conversely if there is no such point, the pair union contains the entire rim and separates them. Therefore
\[
b_1(A_j\cup A_k)=1-u_i .
\]
If \(P_{jk}\ne\varnothing\), the pair union is connected. Apply reduced Mayer–Vietoris, using connected \(A_j,A_k\) and their connected complements:
\[
\widetilde{\check H}^{0}(P_{jk})\cong \check H^{1}(A_j\cup A_k),\qquad
c(P_{jk})=2-u_i .
\]
If \(P_{jk}=\varnothing\), the disconnected union cannot contain the connected rim unless one of its cores alone contains the whole rim. That would trap another nonempty interior in its complement, contrary to hole-freeness. So \(u_i=1\) in the empty-pair case.

The frontier of each \(A_i\) is a two-domain common frontier. Any proper compact subset of it is nonseparating: at a missing frontier point a small ball avoiding the subset joins the two complementary domains, and each other missing frontier point attaches by a small ball as well. No pair contact can equal the whole frontier of either core, since if \(\partial A_i\subset A_j\), the open interior \(U_i\), disjoint from \(A_j\), would be trapped in a bounded component of the complement of \(A_j\). Thus each pair contact is nonseparating.

Suppose all pairs meet. Write \(J=(A_1\cup A_2)\cap A_3=P_{13}\cup P_{23}\). Mayer–Vietoris for \(S=(A_1\cup A_2)\cup A_3\) gives \(c(J)=1\): both sets in the cover are connected, and the disk has trivial \(\check H^1\). Also \(J=\partial A_3\) exactly when \(u_3=0\). Indeed every interior-host frontier point shares another owner by exact closed cover and finite closedness, and a rim point fails to share precisely when it is exclusive. Hence \(b_1(J)=1-u_3\), as a whole two-domain frontier separates into two, and a proper compact subset does not. For \(J=P_{13}\cup P_{23}\), the unreduced degree-zero portion of Mayer–Vietoris now gives
\[
 c(K)=c(P_{13})+c(P_{23})-c(J)+b_1(J)=4-(u_1+u_2+u_3).
\]
In particular the nonempty triple contact has at most four compact connected components.

If \(P_{12}=\varnothing\), both \(P_{13}\) and \(P_{23}\) are nonempty (otherwise the full cover is disconnected). Their disjoint union is \(J\). The same degree-zero sequence for the disk cover, now with \(c(A_1\cup A_2)=2\), gives \(c(J)=2\). Thus the two remaining pair contacts are connected and the preceding formulas give all three \(u_i=1\). The triple contact is empty.

## 2. Exact finite rim incidence

Adjoin the closed exterior \(A_0=S^2\setminus\operatorname{int} S\), a connected nonseparating compactum. Fix \(i\), and write \(j,k\) for the other two core labels. The complement of \(A_0\cup A_i\) is \(\operatorname{int}S\setminus A_i\). It has one or two open components because every component meets \(U_j\) or \(U_k\) by density and those interiors are connected. They join if and only if there is an interior-host point of \(P_{jk}\) outside \(A_i\). Indeed such a point has a small ball avoiding \(A_i\) and meeting both interiors. If there is no such point, every interior-host point outside \(A_i\) belongs to exactly one of the other closed cores and then lies in that owner's own open interior. Thus the complement is precisely the disjoint union \(U_j\sqcup U_k\). Write \(v_i=1\) in the joined case and \(0\) otherwise. Then \(b_1(A_0\cup A_i)=1-v_i\). The same pair Mayer–Vietoris identity yields, when the rim contact is nonempty,
\[
 c(A_i\cap\partial S)=2-v_i .
\]
An empty rim contact forces \(v_i=1\) by disjointness and duality. The contact cannot be the whole rim (that again traps another core's interior). Each compact connected proper part of the rim circle is a closed arc or a point. This proves the finite incidence assertion. There are at most twelve component-endpoints in the union over the three labels, in addition to polygon vertices needed to make the open rim pieces straight. No local connectedness of \(A_i\) on its contact arcs is inferred.

There is a sharper optional statement for the open exclusive loci. If \(P_{jk}\ne\varnothing\), any two exclusive rim points of \(A_i\) can be joined by an interior crosscut in \(U_i\) except at its endpoints (use the full local clearance and a simple path in the connected interior). The other two interiors must lie on the same side of the crosscut, since their closed sets cannot meet the crosscut even at its exclusive endpoints, but do meet each other. The unused side and its rim arc are therefore exclusively of \(A_i\) by regular closedness and exact cover. Hence every nonempty exclusive locus is one open rim arc when all pairs meet. In the missing-pair case the two leaves of the pair-contact chain still have one exclusive arc each; the center core has at most two. Indeed three supposed distinct exclusive components can be joined by a simple internal triod (trim a polygonal tree within its open material to the exclusive endpoints). Each of the three complementary cells between successive endpoints must contain another interior, or its corresponding rim arc would be exclusive to the center. Two remaining connected interiors cannot occupy three disjoint cells.

There are also exact rim component counts. Let \(R_i=A_i\cap\partial S\), \(r_i=c(R_i)\), and \(e_i\) be the number of components of the exclusive rim locus of \(i\), zero if absent. Treat the finite arrangement of rim arcs as a finite one-dimensional cell structure. The union \(R_j\cup R_k\) is the complement in the rim circle of the exclusive \(i\) arcs, so its Euler characteristic is \(e_i\), also when \(e_i=0\) and the union is the whole circle. All the \(R_i\) and their nonempty intersections are proper closed subsets with Euler characteristic equal to their component count. Thus additivity gives
\[
 c(R_j\cap R_k)=r_j+r_k-e_i,\qquad
 c(K\cap\partial S)=\sum_i r_i-\sum_i e_i.
\]
In the all-pair case, \(c(K)-c(K\cap\partial S)=4-\sum_i r_i\), which when positive is a lower bound on the number of triple components disjoint from the rim. For triangle to equal-area square, the smaller diameter of the square forces each triangular tip to be exclusively held by a different label (one core cannot contain two tips). Therefore every exclusive source rim locus is one arc around its own tip, with two straight arms, and if all source pairs meet each source pair contact is connected and the triple contact is one compact continuum. If some core misses a host rim entirely, the other two must each own some rim exclusively, since they cover the circle by two proper closed contacts; their pair contact has two components, the triple contact has exactly two components, and both are strictly interior.

### Exactly how many triple continua avoid the rim

Let \(G_v\) be the graph on the three labels with an edge \(jk\) when \(v_i=1\), and let \(k_0\) be the number of cores missing the rim. In either the all-pair or the missing-pair case,
\[
 \#\{\text{components of }K\text{ disjoint from the rim}\}
   =\beta_1(G_v)+k_0 .
\]
Here \(\beta_1(G_v)=|E(G_v)|-3+c(G_v)\) is 0 or 1, and \(k_0\le1\). There can therefore be at most two interior triple continua, or at most one if every core meets the rim.

For the proof, the components of \(\operatorname{int}S\setminus K\) correspond exactly to the components of \(G_v\). Each pair-only contact has a small ball avoiding the third core and connects the two named interiors. Conversely at a point outside \(K\) the set of present owners has size one or two; its \(G_v\)-component is locally constant, because near the point no absent owner can enter. Every open component meets a core interior by density. Now let \(L=K\cup\partial S\) and \(t_0\) be the number of \(K\)-components meeting the rim. The complement of \(L\) has \(c(G_v)\) bounded components, so \(b_1(L)=c(G_v)\). The rim is a circle, \(K\) is nonseparating, and \(K\cap\partial S\) is a proper finite union of rim arcs and points. Mayer–Vietoris and \(c(L)=1+c(K)-t_0\) give
\[
 b_1(L)=1+c(K\cap\partial S)-t_0 .
\]
Thus the number \(c(K)-t_0\) sought is \(c(K)-c(K\cap\partial S)-1+c(G_v)\). In the all-pair case \(c(K)-c(K\cap\partial S)=4-\sum r_i\) as above, and \(\sum r_i=6-|E(G_v)|-k_0\): a core missing the rim has \(v_i=1\) and contributes zero rather than \(2-v_i=1\). This proves the formula. In the missing-pair case \(K=\varnothing\), all three cores meet the rim, and \(G_v\) has no cycle, so the formula also holds. In the triangle source of the Dudeney pair, all cores meet the rim and the all-pair triple continuum is strictly interior precisely when \(G_v\) has all three edges.

### Exactly how many pair blocks avoid the rim

For any nonempty pair contact \(P_{jk}\), the number of its components disjoint from the rim equals the number of its two labels \(j,k\) whose cores do not meet the rim. In particular **if every core meets the rim, every full pair-contact block reaches the rim**. To see this, \(\operatorname{int} S\setminus P_{jk}\) has \(3-v_j-v_k\) components by the same local-label argument: the only possible bridging edges are the two exclusive-pair links to label \(i\). Replace \(K\) by \(P_{jk}\) in the preceding Alexander–Mayer–Vietoris computation; each is nonseparating, and the rim intersection is again a proper finite-arc set. This gives the count of interior pair blocks as
\[
 c(P_{jk})-c(P_{jk}\cap\partial S)-1+(3-v_j-v_k)
 =4-u_i+e_i-(r_j+v_j)-(r_k+v_k).
\]
Here \(e_i=u_i\) in the all-pair case and also when the omitted label \(i\) is the leaf of a missing-pair chain, which is the only case to check for a surviving pair. Each term \(r_j+v_j\) is 2 if label \(j\) meets the rim and 1 otherwise. This proves the assertion. It concerns **full** pair contacts. In particular a closed bad subcontinuum of a pair that reaches the rim need not itself reach the rim, and a tame enclosing chart does not follow.

## 3. Finite contact blocks, incidence and simultaneous words

Call the finitely many connected components of the \(P_{ij}\) **pair blocks**. If all pairs meet, each pair block meets \(K\), because at either endpoint label its union with the other pair contact is a connected \(J\) as above, and the pair blocks are a finite disjoint compact family. Each connected triple component sits in one block of each pair. The finite incidence graph between the pair blocks and the triple components is connected: if it were not, the resulting disjoint compact unions of blocks would disconnect the full pair contact union, which is connected since the three connected \(J\)'s meet on \(K\). Its cycle rank is
\[
 3c(K)-\bigl(c(K)+\textstyle\sum_{i<j}c(P_{ij})\bigr)+1
   =3-\sum_i u_i .
\]
For the contacts of a fixed core, instead take the block graph on its two families of pair blocks and an edge for each common triple component. It is a connected tree if \(u_i=1\) and has cycle rank one if \(u_i=0\). This is an incidence graph of compact continua, not a claim that the boundary itself is a finite graph.

Any two intersecting subcontinua of a proper compact subset of \(\partial A_i\) have connected intersection: both and their union are nonseparating, so apply the pair Mayer–Vietoris identity. Thus a pair or triple block is hereditarily unicoherent (intersecting subcontinua have connected intersection), and within a compact connected block two points have a unique smallest joining subcontinuum, by compactness of nested finite intersections. This does not assert it is an arc or locally connected.

Pull target contact blocks for \(f_i A_i\) back by \(f_i^{-1}\). In the source \(\partial A_i\), any nonempty intersection of a source block and such a pulled-back target block has one component, unless the two blocks cover the whole \(\partial A_i\), in which case it has exactly two. Both blocks are proper nonseparating subcontinua; apply the same identity to their connected union. One can include the individual rim blocks in this statement, since they too are proper subcontinua of \(\partial A_i\). For a finite actual contact word choosing a particular pair or rim block at every successive vertex, transport and intersect inductively in the intermediate core frontier. Each current component and the next block are continua there; their intersection has at most two components by the preceding argument (if the current component already happens to be a whole frontier, the intersection with the new block is connected). Thus a word imposing \(k\) chosen block memberships has at most \(2^{k-1}\) compact continuum components of feasible initial points. This is a finite **closed-support** bound. It does not hold by this argument for removing unlisted contacts, open membership classes, or infinite words, and it does not imply finite bad-orbit supports.

## 4. Sharpness of four triple contact components

Take a round disk. At radius \(0<r<1\) cut it into three equal angular sectors with endpoints \((j+s(r))2\pi/3\), \(j=0,1,2\) modulo 3, where \(s(r)\) is continuous, constant near zero, takes values strictly between 0 and 1, and has full cluster interval \([0,1]\) as \(r\uparrow1\). A direct choice near 1 is \(1/2+r\sin(1/(1-r))/2\). Take the three regular closures of the open sectors. Open interiors are connected by the polar angle coordinate change. Within the open disk the complementary two angular sectors of a selected closed sector join along their common seam. They attach to the open exterior through the strict interior of the opposite pair's rim sweep arc where the selected color is absent; any other rim point outside the selected closed color attaches as well by local clearance. Thus each closed sector has connected exterior. The cover is exact and their ambient interiors are disjoint.

On each of the three open rim sweep arcs exactly the adjacent two colors occur; at its endpoints all three occur (approach with the varying angle from appropriate sides). No color exclusively owns a rim point. The triple contact is the center plus the three sweep endpoints, giving four components. The same witness and forbidden phase argument as for R13's slit gives non-LC of each adjacent pair at interior points of a shared rim sweep: use a small angular interval inside the sweep, bounding rays away from the chosen point, and a sequence of positive-radius annular cells whose bracketing radii omit the tested color. All three pieces are non-Jordan. An ambient disk-to-square homeomorphism gives an exact **same-square** example using identity motions. This verifies sharpness of the topology, not full-density or a noncongruent-host counterexample.

The finite rim ownership and finite closed-block graph constrain actual frame transport at the level of closed contacts. They do not cap the total complexity of the bad subsets inside their blocks. The upper bound and its sharp example show why an argument eliminating triple bad branching must use specifically bad dynamics or the relative Euclidean placement constraints, not just a putative simple incidence topology of each cover.
