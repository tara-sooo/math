# Positive-area triples: actual-word area matching and real bad-cycle recurrence

**Scope.** These results concern the planar Lebesgue measure of **actual** closed-owner or closed-bad triple contacts in a hypothetical genuine three-wild-core witness. Boundaries are permitted positive area throughout. No conclusion here that a nondegenerate continuum must have positive area or that a zero-area triple is tame. There is no angular, orientation, common-support, nonzero-signed-defect or finite-holonomy hypothesis.

1. In the two tags the full triple sets \(K_P=\bigcap_i A^P_i\) have the same area **on every Borel union of full physical components**. Up to null subsets there is a measure-preserving bijection from \(K_S\) to \(K_T\), pieced together from countably many **actual finite full words**. Thus almost every positive-area full-triple root actually reaches an opposite full triple, not just a limit of its component.
2. On every such full-saturated family the source-minus-target difference in genuine triple-bad area equals **twice** the difference in area of bivalent good-good seam. If \(Z_S=\bigcap_iB_i^S\) has positive area and \(Z_T\) has zero area, almost every root in \(Z_S\) reaches both an opposite full triple good for one material and a source bivalent good-good site by actual finite full words. One fixed word transfers a positive-area subset into a positive-area Jordan subarc of the opposite **true triple**, good for exactly one and bad for the other two on its relative interior. This is not a transfer into \(Z_T\), and the Jordan arc need not be rectifiable.
3. In the separate graph of **actual bad-only edges**, almost every genuinely triple-bad root belongs either to a finite component of cycle rank at least two, or to an infinite component having **one or two graph ends and infinitely many independent finite cycles** (§5). For the infinite case, whenever its triple roots have positive area, then for each specified \(r\) one finite legitimate rooted bad-word diagram of rank at least \(r\) is realized on a common positive-area subset of true triple roots. Quantitatively, in every bad-component-saturated family the mass of bad edges lying on finite cycles is at least half the total area of its two genuine triple-bad sets (§4). These statements alone do not promise a positive-area or even a nonempty \(Z\) in an arbitrary pose.

Here \(A_i=\overline {U_i}\) are the actual regularized cores, \(F_i=\partial A_i\), and \(B_i\) the closed bad sets. The open material interiors are disjoint and preserved by the named moves. The true polygon rims have area zero; **no** material boundary or seam is discarded as null. The two copies of the plane stay tagged.

## 1. An identity supported on the real seam

Let \(P\) be either true host. Off the polygon rim there is the a.e. pointwise identity
\[
     {\bf1}_{K_P}=\sum_{i=1}^3({\bf1}_{A_i^P}+{\bf1}_{U_i^P})-2{\bf1}_P. \tag{1}
\]
At an open interior site its only closed owner is that same open color. At an interior seam point there are two or three closed owners, since an interior site with just one closed owner has a full neighborhood in that material. This proves (1), including zero outside the host.

Take the supported area densities \(0\le p_i\le1\) of [R8](../ROUND-08.md); their source sum is \({\bf1}_S\) and their true rigid pushes have sum \({\bf1}_T\) a.e. Write \(f_i{}_\#\) for the action of the actual source-to-target motion on densities. Then
\[
 {\bf1}_{K_S}-{\bf1}_{K_T}
       =\sum_i\big(s_i-f_i{}_\#s_i\big),\qquad
 s_i={\bf1}_{A_i^S}+{\bf1}_{U_i^S}-2p_i.                              \tag{2}
\]
In the single coordinate display tags are compared in the same plane; pull back the tests in the usual two-tag fashion. The coefficients vanish a.e. outside \(F_i^S\): \(p_i=1\) a.e. on \(U_i^S\) by the support condition and disjoint open ownership. On its seam \(|s_i|\le1\). Thus (2) is a bounded signed current on genuinely allowed seam edges, not a fictitious reallocation by the whole ambient group.

If \(E\) in the two tagged planes is Borel and saturated under actual full words, \({\bf1}_{E_S}(x)={\bf1}_{E_T}(f_i x)\) on each real \(A_i^S\). Integrating the two-tag version of (2) gives
\[
                           |K_S\cap E_S|=|K_T\cap E_T|.                \tag{3}
\]
In particular (3) includes the global area equality, but also forbids positive mass from accounting for an opposite true triple in *unrelated* full components.

Here is the area matching from (3). Enumerate all finite words from source to target, using edge inverses in the other tag and retaining their actual closed guard domains. At each word match the still-unmatched Borel source roots in \(K_S\) in its domain for which the image remains unmatched in \(K_T\). The map on each matched part is its genuine rigid isometry; the parts and images are Borel, disjoint on each side. After the enumeration no word connects two unmatched opposite roots (they would have been matched at its step). Saturate the unmatched source set by all actual full words, a Borel set since the group of words is countable and each restriction is an isometry on Borel sets. In this saturated set the previously matched pieces have equal area but there are no unmatched target roots. By (3) the unmatched source has measure zero. The target assertion follows also by taking global areas. This is a countable piecewise actual-word bijection off null sets, not a bounded-length word uniform in the root.

## 2. The good seam balancing triple badness

Ignore the true rims, and if using component saturations their null countable saturations too. At a bad site there are at least two closed bad owners by WILD-LOCUS. A bivalent seam is therefore either two good or two bad. Away from a null set, a full triple is either three bad or exactly one good and two bad. Indeed two good and one bad contradicts the two-bad rule. An all-good triple can only be a singleton component of \(K_P\): in a neighborhood all three frontiers are locally Jordan, and any nondegenerate full-triple subarc there would coincide locally with the three walls on its relative interior, impossible with three disjoint open materials on two banks. For clarity a component \(C\) through such a point has, in a closed chart disk straightening one of the good walls and cutting it in two boundary points, only interval/point components on that wall; if \(C\) extends outside the disk each component of its intersection meets the disk boundary by boundary bumping. Thus a nondegenerate \(C\) supplies a nondegenerate subarc locally or is contained in this chart as an interval. The [true contact ledger](../round-14/finite_contact_ledger.md) gives finitely many components, so only finitely many singleton components occur.

Let \(H_P\) be the set of interior bivalent sites good for both closed owners and \(J_P\) the full-triple sites good for exactly one. Since each \(F_i\setminus B_i\) is exactly motion-intrinsic, its area restricted to a full-saturated \(E\) is preserved on that edge. Adding the three such incidences gives
\[
             2|H_S\cap E|+|J_S\cap E|
                =2|H_T\cap E|+|J_T\cap E|.
\]
Use \(|K_P\cap E|=|J_P\cap E|+|Z_P\cap E|\) and (3) to obtain
\[
          |Z_S\cap E|+2|H_T\cap E|
                 = |Z_T\cap E|+2|H_S\cap E|.                          \tag{4}
\]
The same greedy argument as in §1 applies with two abstract copies of each \(H\), listing the start/end tag/copy choices and all admissible even or odd words. A marked dictionary on the left (one \(Z_S\), two \(H_T\)) thus matches almost everywhere by actual full words to the right (one \(Z_T\), two \(H_S\)). This does not give a bijection of \(Z_S\) alone with \(Z_T\).

If \(Z_T\) is null, (4) sends almost all \(Z_S\) sites to actual bivalent good-good sites of their **own** tag, with multiplicity at most two. By (3) these very roots also reach \(K_T\), at almost every such root in \(J_T\) since word images preserve null sets. Where one owner on a nondegenerate \(K_T\) component is good, its local Jordan chart and the boundary-bumping argument above cover the triple trace locally by finitely many subarcs/points. Countably many charts suffice. On interiors of these nontrivial arcs no second owner can be good, by the two-bank argument. Removing their endpoints does not cost area, and they can be exhausted by closed subarcs remaining in the charts. Therefore at positive \(|Z_S|\) one fixed actual matching word and one closed such Jordan triple subarc receive positive area of \(Z_S\); if desired take a compact positive-area subset of the Borel preimage by inner regularity. A Euclidean Jordan arc can have positive plane area. This is a stringent geometric necessity, not a regularity contradiction.

## 3. A finite averaging computation for actual bad cycles

Write \(D_P=\bigcup_i B_i^P\). The bad graph is bipartite with an edge of label \(i\) exactly from \(x\in B_i^S\) to \(f_i x\in B_i^T\). Degrees are 2 or 3, with the latter exactly \(Z_P\). Let \(E\) now denote a Borel family saturated only for this **bad-only** graph, which need not be saturated for full edges. Put
\[
 e_E=\sum_i|B_i^S\cap E_S|=\sum_i|B_i^T\cap E_T|,\quad
 v_E=|D_S\cap E_S|+|D_T\cap E_T|,\quad
 z_E=|Z_S\cap E_S|+|Z_T\cap E_T|.
\]
Double counting degrees gives the **exact** equality \(e_E-v_E=z_E/2\).

Normalize one true motion to the identity and denote by \(G\) the countable group generated in these coordinates. There are nonempty finite sets \(F\subset G\) with \(|F\triangle sF|/|F|\) arbitrarily small simultaneously for the three named isometries. For an elementary justification: a countable abelian group has this finite-set property by boxes in the finitely generated subgroup of the prescribed steps. The property passes to an extension of a normal subgroup by a quotient having it. First pick a finite quotient set of good relative boundary, and a representative \(\gamma_d\) for each of its cosets \(d\). For steps \(s\) and cosets staying in this set write \(s\gamma_d=\gamma_{sd}a_{s,d}\). In the normal subgroup choose one finite set with small relative boundary under these finitely many \(a_{s,d}\). The union of its copies at \(\gamma_d\) then has the required relative boundary up to the sum of the two errors. Apply this to the translation kernel, and to the rotational subgroup of the linear image with its at-most-two orientation quotient. No discreteness of the group in its plane topology is assumed.

For each \(x\) in the plane use tagged frames \((g,P)\), \(g\in F\), with \(gx\in D_P\cap E_P\) as vertices. Include the true individual edge from \((g,S)\) to \((f_i g,T)\) if \(gx\in B_i^S\cap E_S\) and \(f_i g\in F\). The target condition is automatic by saturation. For almost every \(x\) all its same-tag frame sites are physically distinct: the countable union of fixed loci of nonidentity plane isometries is Lebesgue null. Thus a finite frame subgraph is an actual physical subgraph there (tag coincidences are intentionally kept separate). Integrate the numbers of vertices and edges over \(x\) in the plane. Only finite integrals occur:
\[
  \int\#V_x\,dx=|F|v_E,\qquad
  \int\#E_x\,dx=\sum_i |F\cap f_i^{-1}F|\, |B_i^S\cap E_S|.
\]
After division by \(|F|\), the integrated edge-minus-vertex count tends to \(z_E/2\). If the actual components in this family were pseudoforests (at most one independent finite cycle per connected component), then \(\#E_x\le\#V_x\) almost everywhere for every finite frame set. Therefore **\(z_E=0\) on the entire pseudoforest family.** This is not a deduction merely from an abstract Cayley graph containing short relators: all counted individual edges satisfy the actual bad guards.

There is a useful quantitative form. Let \(e^{\rm cyc}_E\) be the analogous one-tag sum of areas of individual edge guards whose edge lies on at least one finite simple cycle in the actual bad graph. These are Borel by enumeration of finite physical walks. Delete all those edges, keeping all vertices in the same \(E\). Every graph remaining is a forest, so the same integration gives \(e_E-e^{\rm cyc}_E\le v_E\). In particular
\[
                          e^{\rm cyc}_E\ \ge\ z_E/2.                  \tag{5}
\]
This bound is on edges counted with their actual label, not a planar area bound on a single triple component.

## 4. Infinite components, finite distinguished sets and shared diagrams

Here are the measure details sharpening pseudoforest exclusion. The relation of lying in the same bad component is a countable union of graphs of partial rigid isometries with Borel domains. On the finite-measure space \(D_S\sqcup D_T\) it satisfies mass transport:
\[
 \int\sum_{y\sim x}m(x,y)\,dx=\int\sum_{x\sim y}m(x,y)\,dy
\]
for every nonnegative Borel \(m\). Enumerate the partial words, retaining on their graphs only pairs not previously listed. Each resulting graph still comes from an injective measure-preserving map on a Borel subset, so the formula follows by addition and monotone convergence. Component properties used here are Borel: existence of a connected finite subgraph with a specified lower bound on cycle rank is a countable union of finite word/guard/equality tests, and countable intersections handle infinitude.

A positive-measure family of infinite components cannot carry a nonempty finite distinguished Borel set in each such component. On the contrary, if the finite marked set has size \(a\), send \(1/a\) from each vertex of the class to each mark. Outgoing mass is at most the finite total area, while every mark receives infinity. If the marks had zero area, their countable word saturation would be null; otherwise incoming mass is infinite. Either way such a family has measure zero.

In an infinite locally finite component of finite positive cycle rank, the set of vertices on finite simple cycles is a nonempty finite distinguished set. For instance a finite basis of the finite-cycle space over \(\mathbb F_2\) has finite union of supports, and the support of every other finite cycle lies there. So almost no bad site lies in these components. In a finite component containing a degree-three site, the minimum degree two already gives at least two independent cycles by the finite degree sum. Together with §3 on the acyclic/pseudoforest part, this proves the stated almost-everywhere alternative for actual triple-bad roots.

In any positive-area subset of the infinite triple roots left by this alternative, for each \(r\) a finite connected bad subgraph of cycle rank at least \(r\) can be taken to contain the given root by adding finitely many connecting paths. Enumerating finite labeled rooted word diagrams, one such diagram occurs on a common positive-area Borel subset. After removing the null fixed loci of nonidentity group elements, all its return words are genuine affine identities of the **same** matrices and offsets, and all represented unequal sites really are unequal. A compact positive-area subset can be retained. In particular on such a set there is no need to substitute abstract commutation for the bad-membership checks: every edge of the diagram is actually realized. The conclusion gives neither bounded lengths uniform in the pose nor positive-area witnesses at true rim roots, whose own planar measure is zero.


## 5. A physical infinite bad graph has almost surely at most two ends

For a locally finite graph, ends here refer to its usual *graph* ends, not prime ends or limits in the plane. With respect to tagged plane area, almost no bad site belongs to a component having three or more ends. This sharpens the infinite alternative of §4 to: **one or two graph ends and infinitely many independent finite cycles**, at almost every genuinely triple-bad root in an infinite component. This is a measure statement, not a prohibition on exceptional zero-area components with many ends.

We give the finite estimate, which again retains every real guard. Write \(W_r\) for bad sites \(z\) for which deleting the closed graph ball of radius \(r\) about \(z\) from its own component leaves at least three infinite components. This is Borel: enumerate the vertices just outside the finite ball by finite words; two representatives lie in different components after deletion iff no finite word path in the complement connects them, and infinitude is equivalent to existence of simple paths of arbitrarily large finite length. Every infinite remaining component touches the deleted ball by an edge.

Take the near-invariant finite frame sets \(F\) from §3 and include full inverses of the named generators amongst the tests. Set \(F^\circ_r=\{g\in F:wg\in F\text{ for every ambient group word }|w|\le r+1\}\); its relative deficit goes to zero at each fixed \(r\). Put \(\partial F=F\setminus F^\circ_0\). For an almost surely free root \(x\) in the plane, form the finite induced bad frame graph \(G_x(F)\) as in §3 with all actually occupied sites. Let \(N\) count its marked candidate vertices \((g,P)\) where \(g\in F^\circ_r\) and \(gx\in W_r\) in that tag. A maximal subset of candidates pairwise farther than \(2r\) in **actual bad-graph distance** has size at least \(N/M_r\), where \(M_r=1+3\sum_{j=0}^{2r-1}2^j\) is the universal ball-size bound for degree three. This is a pointwise choice on a finite set; the final quantities integrated below do not depend on how ties are resolved.

The full radius-\(r\) balls of the selected candidates are connected, mutually disjoint, contained in the frame graph, and contain no vertex belonging to a frame in \(\partial F\). Contract these balls to marked single vertices. In the finite component of each marked vertex, deleting it separates at least three **occupied boundary vertices**, i.e. vertices with a frame in \(\partial F\). Indeed each of three distinct infinite branches outside its original ball has a path, starting at a neighbor of that ball, to an exit of \(F\). The last vertex before its first exit is occupied, outside the ball and at a boundary frame. The three last vertices remain in different components after deleting the ball; contracting any of the other disjoint connected balls cannot join different components of this complement. This argument only follows actual bad edges and does not presuppose that an infinite branch spends all its time in \(F\).

In each finite connected component of the contracted graph choose a spanning tree, then its minimal subtree spanning all occupied boundary vertices. Every mark in this component remains, of degree at least three in this subtree, because removing it separates three boundary vertices even in the original finite graph. A finite tree has at most as many degree-at-least-three vertices as leaves, and all leaves of the minimal subtree are occupied boundary vertices. Components with no marks cause no problem. Therefore pointwise
\[
    N\ \le\ M_r\,\#\{(g,P):g\in\partial F,\ gx\in D_P\}.
\]
After integration, the left side is \(|F^\circ_r|(|W_r^S|+|W_r^T|)\); the right side is \(M_r|\partial F|(|D_S|+|D_T|)\). Divide by \(|F|\) and pass to near-invariant finite sets. This proves \(|W_r^S|+|W_r^T|=0\) for each \(r\).

Finally, if an actual component has at least three ends, removal of some finite vertex set separates three infinite branches. Around **any** vertex choose a graph ball containing that finite set; deleting its finitely many additional vertices still leaves an infinite component of each of those three branches, by local finiteness. Thus every vertex of every such component belongs to some \(W_r\). The countable union is null as claimed. No bound on the number of Euclidean limit points, or on bad components seen from one-dimensional rim measure, follows from this plane-area argument.
