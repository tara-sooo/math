# Uniform escape from a trivalent sheet at subexponential motion growth

**Zero-defect as well as nonzero-defect theorem.** Given a three-core pose with subexponential-growth normalized relative group (in particular **any finite angular image**), there is an integer $R$ depending on the pose, not on a seam point or its stabilizer, with the following property. From any tagged true seam site, either an actual full-owner word of length at most $R$ reaches a true rim, or there are actual words of length at most $R$ reaching a strictly bivalent **full-owner** site in each of the two tags. The two stopping words need not agree. From a bad starting point these are bad-only words up to the additional alternative of reaching a good-owner incidence at a bad site. There is no signed-flux, parity, half-turn, mirror, positive-area or regularity premise.

Consequences include:

* From every indecomposable nondegenerate frontier continuum $E$, a word on the **whole continuum** goes to each tag where the transported $E$ is wholly in precisely two owners, not wholly in the third. It has length at most $R$ from the prescribed start. The true pointwise third contact on that $E$ is then confined to finitely many proper subcontinua.
* If one tag has $B_1=B_2=B_3=B$, its common locus is contained in a **finite** family of actual word images of true rims and of locally Jordan arcs of the other tag. Consequently $B$ cannot contain **any** nondegenerate indecomposable subcontinuum in the subexponential case. This removes all maximal-component, equality-of-shape and finite-multiplicity tests for that assertion. It does not assert that the original frontiers are locally connected or rectify these possibly nonrectifiable arcs.
* Without a growth restriction, a *finite* graph of whole frames on an indecomposable packet has exactly as many bivalent source frames as bivalent target frames. In particular the one-common-tag situation forbids a finite whole graph on even one such packet. In **every** group, a common bad support containing an indecomposable test continuum of finite rigid multiplicity is therefore impossible, irrespective of the multiplicity.

## 1. The actual frame graph, and local finite Hall

Let $A_i=\overline{U_i}$ and $F_i=\partial A_i$ denote the established regular closed cores and their frontiers. Consider a point $x$ of the union of the three frontiers in its starting tag; a full step with label $i$ is allowed exactly when its present point belongs to $A_i$. A seam point is in no open material. Each allowed move preserves membership in its material's frontier, so every reached point is on the seam. Any such point not on the genuine rim belongs to at least two closed materials: otherwise the lone material would fill an open host neighborhood and the point would not be on its frontier. All degrees away from true rims are 2 or 3.

Use **tagged complete isometries** $g$ reached by these actual words, not just the number of distinct physical images $gx$. The graph is bipartite according to tag. Each material gives a distinct neighboring frame (the three plane motions are distinct), and all edges reverse. Let $V_r$ be its ball about the initial frame, $v_r=|V_r|$, $s_{r+1}=v_{r+1}-v_r$, and $n_P(r)$ the number of its frames of tag $P$. If all sites of $V_r$ avoid the true rims, then
\[
             |n_S(r)-n_T(r)|\le s_{r+1}.                                      \tag{1}
\]
Here the perturbation implementing Hall is essential: an arbitrary group word or abstract closed-mask graph need not supply (1).

Indeed the finitely many $gx$, $g\in V_r$, are in the interiors of the respective hosts. A closed label absent there remains absent in a small neighborhood. Perturb $x$ to a common body point $y$ in a small disk so that all $gy$ avoid the material walls (finite union of pullbacks of nowhere dense sets). Each $gy$ then has a unique actual open owner, among the labels that are legal at $gx$. Its mate at $f_i^{\pm1}g y$ has the same uniquely determined owner. These choices inject the source frames of $V_r$ into the target frames of $V_{r+1}$: equality of two output frames gives equality of their points at $y$, hence the same target open owner and then the same incoming frame. The reverse injection on the other side holds likewise. We do **not** perturb the given pose, or count the potentially coincident values $gx$ as different physical points. This proves (1), including for a rotation or mirror stabilizer of $x$.

Write $b_P(r)$ for the number of degree-two vertices of tag $P$ in $V_r$, using the full graph degree. If $V_r$ misses the rims, the degree-sum difference is
\[
  3(n_S(r)-n_T(r))-(b_S(r)-b_T(r)).
\]
Internal edges cancel and there are at most $3s_{r+1}$ boundary edges, counted at their outside ends. Thus
\[
                        |b_S(r)-b_T(r)|\le6s_{r+1}.                         \tag{2}
\]

## 2. Uniform access to a missing label, and the growth contradiction

There is an even material word from each tag to itself whose unrestricted product sends its entire bounded host off itself. Indeed the residual group has full-plane-dense relative translations, so choose a translation of length larger than both host diameters, represent it with the normalized generators as a tag-preserving word using the identity label, and use conjugacy by the base motion for the other tag. Only the existence of an unbounded same-tag orbit in this translation form is used below. Let $L\ge1$ bound both word lengths. From every reached frame some site within $L$ steps has a missing label: try the word of its current tag until its first unavailable step. Thus if $V_r$ misses the rims and $r\ge L$, every member of $V_{r-L}$ is within $L$ of a bivalent vertex in $V_r$. Since the degree is at most three, a coarse uniform upper bound $C_L=3^{L+1}$ for an $L$-ball gives
\[
                         b_S(r)+b_T(r)\ge v_{r-L}/C_L.                     \tag{3}
\]

Normalize the target by the base motion. Let $G$ be the group of complete Euclidean motions generated by the remaining two, and $\gamma_G(N)$ its ordinary symmetric word-ball size. Uniformly in the initial site $v_N\le2\gamma_G(N)$: a material step adds at most one normalized generator or its inverse, and the tag costs the factor two. If the whole ball through radius $N$ has no true rim and one tag lacks any bivalent vertex, (2)–(3) imply
\[
              v_{r+1}\ge (1+(6C_L)^{-1})v_{r-L}\qquad (L\le r<N).
\]
If $G$ has subexponential growth, choose $q\ge1$ with
\[
              2\gamma_G(q(L+1))<(1+(6C_L)^{-1})^q
\]
and put $R=q(L+1)$. Iteration gives a contradiction if the stated alternatives all fail on $V_R$. For arbitrary $G$ the same lower growth estimate is still valid at every purported one-sheet region of that finite depth. A finite angular image makes $G$ virtually abelian: the finite-index translational kernel is finitely generated and abelian. Thus the bound exists there even when its actual plane translation subgroup is dense, and even in the exceptional square–dodecagon arithmetic case. This is a structural exclusion of one-sheet patterns, not an exclusion of all square–dodecagon poses.

If the starting site is bad, first stop a full word if it reaches a genuine rim or a bad point where some incident full owner is good. Prior to that event every full move from a visited bad site is a bad move; by transport its mate is bad too. Thus in the absence of either event through radius $R$ the bivalent conclusions of both tags apply already to bad-only words, with two actual bad full owners at the endpoints.

## 3. Indecomposable packets and support profiles

For an indecomposable nondegenerate $E\subset F_i$, choose one parameter outside the exceptional countable union of proper subcontinua in [the packet theorem](indecomposable_packets_and_rim_localization.md). All its full words and incidences agree exactly with those on the whole $E$. They are bad and none reaches a rim. Apply §§1–2: bivalence in either tag is real on that parameter and exactly the two corresponding labels contain the entire packet. The transported packet's intersection with the other closed core is a finite union of proper subcontinua by the packet theorem. In particular a hypothesized pattern in which every whole occurrence in one tag is trapped entirely in its full triple cannot persist at subexponential motion growth.

If the whole-frame graph is finite, this same generic parameter gives $s_{r+1}=0$ when the ball is large enough to exhaust the graph, so (1)–(2) show both total tag counts and total bivalent counts agree, **without** a growth hypothesis. If one tag has $B_1=B_2=B_3=B$ and $E\subset B$ is indecomposable, every reached frame in that tag has all three whole incidences. Finiteness would force all three also at every opposite frame, contradicting the escaping translation word. If a given such $E$ occurs only finitely many times up to equality of image **as a rigidly congruent subset of** $B$, its whole-frame graph would be finite: at each of the finitely many images there are only finitely many possible full frames taking $E$ there. The rigid stabilizer of $E$ is finite, since its unique smallest-disk center is fixed, and an infinite compact subgroup of $O(2)$ preserving it would force a full circle into a non-Jordan wall. The neighboring frames on the other sheet are at most three per frame. This proves the arbitrary-finite-multiplicity exclusion.

Finally suppose $G$ is subexponential and the target has the common closed bad support. Starting at any $x\in B$, the bounded bad-only stopping form in §2 must reach a true rim or a good owner at a bad source site by depth $R$: a bad target site is always full trivalent, and never has a good owner. By [the common-support component ledger](common_bad_support_crystallization.md), all material bad sets then have finitely many components in both tags. Thus the good parts of the source walls form only finitely many open Jordan arcs by [R34 finite exterior return, §1](../round-34/finite_bad_components_exterior_return.md). There are only finitely many words of length $\le R$ and finitely many polygon edges. The inverse images of those arcs and edges along those words cover the common $B$. We claim containment, not that each entire geometric image is itself a legal packet.

This containment independently rules out any nondegenerate indecomposable $E\subset B$. Each of the finitely many open arcs is a countable union of compact subarcs. If a compact arc $J$ had intersection with $E$ of nonempty relative interior in $E$, shrink a straightened arc chart about a point in that open part so that $E$ in the disk is wholly in $J$, not all of $E$ lies in the disk, and the arc intersects its boundary in at most two points. Boundary bumping gives at most two proper compact intervals/points covering a relative open piece of $E$, impossible. A Baire argument on $E$ therefore precludes the cover. No arclength, area-null or local-connectedness property of wild walls is inferred from being covered by open Jordan arcs.

**Limits.** A uniform *escape* to some rim, leakage or two-owner sites does not bound arbitrary bad-only or full components, force every physical orbit to hit the rim, solve arbitrary motion angles or contradict the existence of any three-core witness by itself. In particular, this uses no universal Hall witness rank, which is known to be impossible.