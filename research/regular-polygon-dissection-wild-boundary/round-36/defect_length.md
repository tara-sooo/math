# A length bound for an affine defect and an infinite sequence of necessary contacts

Here is one way to weaken "exclude every infinite continuation". It suffices to bound lengths on certain **locally Jordan** frontier arcs, even when large parts of the remaining frontier have infinite length. This note concerns a necessary condition for a hypothetical three-component dissection. It is conditional on the finite-chart arguments of Round 35.

Use tagged positions and normalize one motion to the identity. Let $\mathcal L$ be an invariant countable family of affine lines, for example the union of the orbits of all true side lines under the normalized group. Take a bounded Borel odd test of cooriented flags, invariant under that group, supported on these lines, of absolute value at most one. Write $\Delta$ for the absolute difference of the two signed rim integrals in the convention of [Round 34](../round-34/finite_rim_flag_flux.md). The term "line" below always means a member of $\mathcal L$.

In either tag the material frontier is $F_i$ and the closed bad locus is $B_i$. Let $J_i$ consist of the points of $F_i\setminus B_i$ that lie in the relative interior of a nondegenerate straight segment on a line contained in $F_i\setminus B_i$ (the segment, not the entire line, must be contained there). This set is Borel, being the union of the corresponding relative open sets in countably many lines. Count its length by $\mathcal H^1$, separately for the named material occurrences in the two tags. Write $\mathcal D$ for sites with infinitely many distinct tagged frames in the bad-only graph of [Round 35](../round-35/localized_bad_accumulation.md). Frames count isometries including the tag, not just physical endpoints.

## 1. A bound for any finite set of centers

Let $C$ be a finite tagged set containing $\mathcal D$ and saturated under bad-only edges. At a center $p\in C$ call label $i$ outgoing if $p\in F_i$ and its material mate $f_i^{\pm1}(p)$ lies outside $C$. Such a label is good at $p$. For every sufficiently small $r>0$ one has
\[
 \boxed{\quad
 \Delta\ \le\ \mathcal H^1(\text{true rims}\cap N_r(C))+
        \sum_{p\in C}\ \sum_{i\ {\rm outgoing\ at}\ p}
                 \mathcal H^1(J_i\cap B(p,r)) . \quad}         \tag{1}
\]
All balls are open, in the indicated tag. In particular if $\Delta>0$ some outgoing incidence already has infinite indicated length in **every** neighborhood of its center. Indeed the first term tends to zero. Each of the finitely many other terms tends to zero if finite at any positive radius, by continuity from above and zero singleton length.

### Proof

Use the nested guards of [the localization argument, §1](../round-35/localized_bad_accumulation.md). These are closed subsets of the actual material frontiers containing $B_i$ and within $1/k$ of it. Their complements consist of finitely many retained good arcs. Use the following three properties from that argument and [the finite-chart proof](../round-35/finite_bad_frames.md).

1. Away from the open $r$-balls, compactness gives a guard index $k$ and frame bound $N$ for **all** sites there. We may increase $k$ at will. Mark a site safe when its guarded component has at most $N$ frames. This is constant on each guarded component. All unsafe sites are inside the balls.
2. On safe components there is, up to finitely many cuts, a piecewise isometric involution on the doubled external occurrences (rims and retained arcs). It connects sites by actual guarded words and reverses the indicated signed sides. The separate retained-material involution is still available at a retained occurrence, even when its opposite site is unsafe.
3. From safe doubled rim leaves, alternating these matches ends at a rim or at the first unsafe occurrence except for finitely many cut preimages. There are finitely many subarcs of constant itinerary, and each piece is transported isometrically throughout. In particular the path is reversible up to a terminal occurrence. A complete rim pair cancels in the signed integral.

Choose the balls disjoint within each tag and sufficiently small for the following finite clearances. If a frontier does not contain a center it misses that ball. If the center is off a closed bad locus, take the ball small enough, and $k$ sufficiently large, that its corresponding guard misses that ball. Thus **every guarded edge** with an endpoint inside takes its whole incident portion to the ball at its mate in $C$, at the identical radius. This follows from bad saturation at the center, even though the edge at the nearby site need not be bad. In particular chart matches preserve being inside or outside. A retained-material edge which crosses from outside to inside must arrive at an outgoing incidence in (1). Otherwise its central mate would be in $C$ and its outside endpoint would itself be inside a ball.

Ignore the rim portions inside the balls at the cost of the first term. Follow the remaining doubled leaves only up to the first entry into a ball, using the **already constructed** finite itineraries. If no entry occurs, the terminal leaf is an outside rim occurrence, and its reverse path has no entry either. Their signed integrals cancel. Each first entry is along a retained edge as just proved. On every open itinerary the image of a rim interval is a straight interval on a line of $\mathcal L$. At the entry it lies in a retained good arc. Thus apart from endpoints the inside occurrence is in $J_i$.

The first-entry map is injective on doubled leaves into doubled named retained occurrences. Indeed at the entry the incoming edge is the retained-material match. Trace backwards to the outside leaf by inverse uniqueness, with no intervening leaf. The two directions of even a path joining two outside rims through the balls cannot both first enter on the same directed edge. Measure on these straight subarcs is preserved by each word. The entry decision gives Borel subsets of the finite itineraries. No finite intersection theorem for a Jordan arc and a circle is being used. Each named occurrence is counted at most twice, which cancels the initial doubling. This proves (1).

## 2. What must happen if all bad-only components are finite

Assume $\Delta>0$ and that every bad-only physical component is finite. Then $\mathcal D$ is finite by [finite-center descent and localization](../round-35/localized_bad_accumulation.md#1-closedness-and-a-local-uniform-bound), and nonempty by the same result. It is saturated under bad-only edges, by changing the initial frame along such an edge. It consists of finite components with infinite realized holonomy.

**First consequence.** Some site of $\mathcal D$ is in the full triple, with exactly two bad labels and a locally Jordan third label whose material mate is outside $\mathcal D$. On its third frontier the straight length counted above is infinite in every ball about that site. Indeed apply (1) to $\mathcal D$. Its sites are bad, so there are at least two bad labels there. Any outgoing incidence supplies the third, which must be good. In particular a finite collection consisting solely of triple-bad sites cannot carry the defect in this case.

**Second consequence.** Make a graph using bad-only edges and just the following additional material edges:
\[
          p\in F_i\setminus B_i,\qquad
          \mathcal H^1(J_i\cap B(p,r))=\infty\quad\text{for every }r>0.
\]
This condition is symmetric across the edge by invariance of the lines and the label motion. Some component starting in $\mathcal D$ is infinite. Otherwise the union of the components starting there is an admissible finite $C$ in (1), with no outgoing incidence of the required infinite length. This is impossible. Contract the finite bad-only components, allowing singleton classes for sites without bad edges. The resulting infinite connected graph is locally finite since the original degree is at most three and each class is finite. It has a ray through pairwise different classes, by taking a subsequential limit of simple paths to arbitrarily large distances. Thus isolated exceptions to local finiteness on a finite list of good arcs would not suffice. Infinitely many different physical sites must fail this length bound.

For the free direct angles of [Round 35](../round-35/all_infinite_free_angles.md), take a nonzero cooriented orbit test. Only **one** countable orbit of straight lines need be used. The alternative is now an infinite bad-only component or this infinite sequence of contacts. Local rectifiability near all good points would suffice to force the former. A Jordan arc may have infinite straight length near one of its own good points, so the regular-closed and connected-interior hypotheses alone have not supplied that last bound.
