# Testing a four-translation square–hexagon construction as a three-isometry witness

**Classical finite-family exclusion with an exact replay.** No triple drawn from the 384 independently symmetry-conjugated moves of the published four-translation construction works, **even on arbitrary new measurable supports**. In fact a fixed, explicit neighborhood of every such triple fails fractional area transport. The original four-translation construction remains valid; this is not an exclusion of arbitrary triples for the square and regular hexagon.

The source is [the paper](https://github.com/kanicoro0/regular-polygon-four-translations/blob/78c2bb806cd3a7f0906d1ee198c0c29d89ad4eb8/paper/main.tex) and its [exact square/hexagon data](https://github.com/kanicoro0/regular-polygon-four-translations/blob/78c2bb806cd3a7f0906d1ee198c0c29d89ad4eb8/FourTranslations/Data.lean) at upstream commit \(\texttt{78c2bb806cd3a7f0906d1ee198c0c29d89ad4eb8}\). It uses four **distinct translations**, with possibly disconnected colored batches; neither the direction of its lower bound nor its method automatically counts connected components under arbitrary isometries. The purpose here was to test a concrete route to the first three-motion Hall-feasible distinct-host example, **not** to apply a polygonal theorem to a wild frontier.

## 1. Finite family, allowed arbitrary new supports

Use the placement of the paper with square \(S\), regular hexagon \(H\) of side 1 centred at the origin, and the four printed translations \(t_i:z\mapsto z+v_i\), \(i=A,B,C,D\), in that order. Let \(D_4,D_6\) denote the **full** isometry groups of the positioned square and hexagon, including their reflections. Set
\[
                \mathcal M=\{\,u^{-1}t_i s: s\in D_4,\ u\in D_6,\ i=A,B,C,D\,\}.
\]
There are 384 distinct isometries. Indeed \(d_i=c_S+v_i\), the image of the square centre under \(t_i\), has four distinct nonzero squared norms (the code checks them in the exact coordinate field). Equality for a fixed \(i\) and different symmetry pairs would give a common orthogonal part of \(D_4,D_6\) fixing \(d_i\). Their only common rotations are \(I,-I\); they have no common reflection. In fact a square vertex direction \(\theta\) has \(\tan\theta=(3+\sqrt3W)/(3-\sqrt3W)\), \(W=\sqrt{2\sqrt3-3}\). Since \(1<\sqrt3W<3/2\), this tangent is between 2 and 3 and \(60^\circ<\theta<75^\circ\). A common mirror axis would instead put \(\theta\in15^\circ\mathbb Z\). The only common linear part fixing a nonzero displacement is therefore \(I\).

Define the two-sided pose distance on isometries by
\[
 d_{S,H}(f,g)=\max\{\sup_{x\in S}|fx-gx|,\ 
                            \sup_{y\in H}|f^{-1}y-g^{-1}y|\}.
\]
It is unaffected by a common precomposition by a square symmetry and common postcomposition by a hexagon symmetry. Write \(\tau=1/2048\) in the above units.

**Theorem.** Suppose \(f_1,f_2,f_3\) are any isometries and each has \(d_{S,H}(f_j,m_j)\le\tau\) for some \(m_j\in\mathcal M\). Then there are no measurable \(p_j\ge0\) with \(\sum_jp_j=1_S\) and \(\sum_jp_j\circ f_j^{-1}=1_H\) almost everywhere. In particular there is no actual compact dissection with these effective isometries. The \(m_j\)'s can repeat; this covers shorter lists by padding. No restriction to the original four color regions, 64 triangles, or any other prescribed pieces is placed on the \(p_j\)'s. For a hypothetical compact dissection with fat boundaries the existence of a supported fractional allocation is the earlier [closed-owner allocation implication](../ROUND-08.md), not area additivity of the original closed pieces.

### Exact two-way cover filter; why it is exhaustive

Choose one occurrence of the least original color \(i\) among the \(m_j\)'s. Common host symmetries normalize that occurrence to \(t_i\) and leave all colors of the other occurrences unchanged and their two symmetry indices unrestricted. A necessary solid cover is \(S\subset\bigcup f_j^{-1}H,\ H\subset\bigcup f_jS\). Even for fractional marginals a point strictly outside the other three **closed** copies rules out the matching: a neighborhood in its own host has positive area.

For each host with centre \(c\) and successive vertices \(w_j,w_{j+1}\), test all labelled points
\[
       (a w_j+b w_{j+1}+(8-a-b)c)/8,\qquad a,b\ge0,\quad a+b\le8 .
\]
Here \(a,b\) are integers. The square has 180 and the hexagon 270 tests with allowed repetitions. For the source, the possible image \(u^{-1}t_i s x\) belongs to the hexagon precisely when \(t_i s x\) does; the output symmetry preserves that host. In the reverse direction the analogous membership depends only on \(i,u\). Use a **relaxed** test for the ideal motion, allowing every CCW side determinant to be as small as \(-2\tau\) in unscaled coordinates. Every side length is strictly below 2, so any point inside after a displacement of at most \(\tau\) passes this relaxation.

Order the two remaining indices arbitrarily on each tag, allow repetitions, and retain all triples passing the finite masks with the first occurrence fixed as above. This gives 67 source lists and 5 target lists. To combine them, test **both** possible pairings of the second and third entries and require the source and target original colors to coincide edgewise. There are 78 resulting normalized triples after discarding identical tuples. These are an exhaustive **outer** list, not 78 proved solid covers. They need not be different orbits under all symmetries.

### Strict Hall failure on the survivors

Seven source test points suffice:
\[
       z=(a,b)/12,\quad(a,b)=(3,7),(7,-3),(-2,-3),(-4,3),
                                      (-3,-4),(-4,-4),(2,6).
\]
For each of the 78 triples the checker finds a \(z\in\operatorname{int}S\) and distinct labels \(i,j\) with the following margins. The ideal images \(y_i=m_i z,y_j=m_j z\) have every hexagon side determinant \(>2\tau\), and \(|y_i-y_j|>2\tau\). For each \(k=i,j\) and each competing \(l\ne k\), some source side determinant of \(m_l^{-1}y_k\) is \(<-4\tau\). The first successful point counts, in the listed order, are \(34,17,9,8,4,4,2\), summing to 78.

For the genuinely perturbed moves, \(\tilde y_k=f_kz\) are still two distinct target-interior points. A competing inverse can move at most \(2\tau\):
\[
 |f_l^{-1}\tilde y_k-m_l^{-1}y_k|
      \le|\tilde y_k-y_k|+|f_l^{-1}y_k-m_l^{-1}y_k|\le 2\tau
\]
because \(y_k\in H\) and \(f_l\) is an isometry. The strict side-determinant margin and side length \(<2\) leave that inverse outside \(S\). In particular choose two disjoint disks of the same sufficiently small radius around \(\tilde y_i,\tilde y_j\), in \(H\), with all competing preimage disks outside \(S\). Both can draw only on the **same** disk about \(z\), via their respective labels. Twice its area would have to be supplied by that single disk. This is a strict reverse area-Hall violation, not a phenomenon confined to two boundary points.

## 2. Original mesh and original colored supports: separate checks

If source and target must use the specified mesh triangles as atoms with triangles mapped to triangles, many source triangles are scalene and have a squared-side-length multiset occurring only once in the target mesh. Such a triangle forces its original translation, since the corresponding scalene triangle has trivial isometry stabilizer. Per color there are \(19,12,18,9\) such triangles, respectively; hence all four original translations are forced in this more restrictive test.

Even dispensing with mesh triangles and permitting arbitrary subsets of independently symmetry-transformed *original paired color regions* does not reduce to three moves. The uniqueness in §1 means a given motion cannot borrow a second, different symmetry representation of an original pair. All four color areas are \(<3/8\) of the square, and \(B,D\) have area at most \(1/6\); thus any three using \(B\) or \(D\) have total available area \(<1\) square. For \(A,C\), use the eight points \(2/5,3/5\) along each square side. The four original closed color batches contain \(2,3,2,1\) of these marks, respectively. As the set of eight marks is \(D_4\)-invariant, any three \(A/C\) batches cover at most six. An absent mark is separated from the three closed available supports, so even an a.e. cover fails. These checks explain why merely recoloring the artifact fails; §1 did **not** assume these supports.

## Reproduction and limits

Run [four_translation_refit.py](four_translation_refit.py) with standard Python 3, without optimization flags. The exact coordinate/sign code works in \(\mathbb Q(\sqrt3,\sqrt{2\sqrt3-3})\), carrying a common integer denominator for each point. It checks both host symmetry actions on all vertices, inverse maps on the witnesses, field inequalities, relaxed masks, and the strict two-to-one certificates. Passing the upstream [Data.lean](https://github.com/kanicoro0/regular-polygon-four-translations/blob/78c2bb806cd3a7f0906d1ee198c0c29d89ad4eb8/FourTranslations/Data.lean) as an optional argument additionally checks its Git blob ID, every printed source/target triangle correspondence, and the separate assertions of §2. A verified run returned:

    two-way necessary grid counts: 67 5
    paired normalized triples: 78 strict reverse-Hall witnesses: [34, 17, 9, 8, 4, 4, 2]
    unresolved normalized triples: 0; uniform two-sided pose-metric tolerance: 1 / 2048
    uniquely forced scalene triangles per color: [19, 12, 18, 9]
    batch incidences on eight 2/5 or 3/5 rim marks: [2, 3, 2, 1]

This is a continuous open-family exclusion around a finite source of candidates. The test does not quantify over all rotations, reflection axes or translation offsets. A different placement, a substantially different motion, or an unrelated three-motion input remains outside its conclusion. No general three-motion obstruction or distinct-host fractional-feasible example has been obtained from this construction, and the result is a classical certified calculation, not a Lean proof.