# An empty opposite triple at a true equal-majority mirror leaves only four angle orders

**Theorem.** In a hypothetical arbitrary-compact three-wild-core witness, suppose the source entire bad supports are $B,B,C$, the two equal materials are moved by $1,g$ with $g$ a true line reflection in $L$, and the third by $h$. If the target genuine triple closed-bad set is empty, let $g'=h^{-1}gh$ and $L'=h^{-1}L$. The mirror lines are distinct and meet. The rotation $R=gg'$ at their intersection has order
\[
                                m\in\{4,5,6,7\}.
\]
In particular an irrational intersection angle, or any rotation order exceeding seven, is impossible. The bound is a **necessary** condition for the empty-triple alternative, not an existence assertion at one of these four orders. It is not asserted for a finite **nonempty** opposite triple. For the different hypothesis that the relative motion of the equal pair itself has infinite order, see the [infinite-order theorem](equal_majority_glides_exclude_finite_opposite.md).

## 1. A finite configuration of actual component marks

Write $Q=Z_T=\varnothing$. By the [involution trace](finite_cyclic_minority_trace_and_half_turn_exclusion.md) and the double bad cover,
\[
   I=B\cap gB,\quad A=B\setminus gB,\quad
   hC=A\sqcup gA,\quad g(hC)=hC,\quad g'C=C,\quad C\triangle gC\subset hC .
                                                               \tag{1}
\]
These are disjoint compact pieces when indicated. In particular $C\cap I$ is $g$-invariant: $I=gI$ is disjoint from $hC$. The lines $L,L'$ cannot be parallel or equal by [the same involution theorem, §3](finite_cyclic_minority_trace_and_half_turn_exclusion.md). Put $p=L\cap L'$. Both $g,g'$ fix $p$. We have $h(p)\ne p$, since otherwise the normalized original group $\langle g,h\rangle$ would fix $p$, incompatible with [plane-dense translations](../ROUND-28.md).

By the [active forest theorem](finite_order_empty_opposite_active_forests.md), $C$ consists of two, four or six nondegenerate finite-tree components, with even multiplicity in each rigid congruence type. Choose any rigid type $M$ with maximal weight for a strictly inclusion-increasing rigid-invariant Whitney function among all those components. Mark every actual source component of that type at its [rigid-invariant dendrite center](dendrite_centers_and_indecomposable_bad_obstructions.md); importantly each mark belongs to its own component. Write $P$ for the resulting finite set of marks, with $|P|=2N$, $1\le N\le3$. These are marks of **one maximal shape** and not all configurations of arbitrary points.

Every $C$ component is wholly in $I$ or $A$, since they are clopen in $B$. Any maximal copy contained in $A$ equals its entire containing component of $A$: by the one-step mirror runs in (1), every component of $A$ is congruent to a whole component of $C$, and strict inclusion would exceed maximal weight. There are precisely $N$ components of $A$ of this type: their copies and their reflected copies in $gA$ form all $2N$ corresponding components of $hC$. Separate $P=P_I\sqcup P_A$ accordingly, and put $e=|P_A|\le N$. The map $g$ preserves $P_I$, sends $P_A$ into $gA$ outside $B$, and each of the latter $e$ marks and its image lies in $hP$. Moreover $g'$ permutes $P$ **without fixed marks**, because $g$ interchanges the two disjoint parts $A,gA$ of $hC$ and the component marks are distinct. We have proved
\[
 \begin{gathered}
 g'P=P,\qquad p\notin P,\qquad
 P\triangle RP=P\triangle gP=P_A\sqcup gP_A\subset hP,\qquad
 |P\triangle RP|=2e\le 2N.                                  \tag{2}
 \end{gathered}
\]
The two elements of every $g'$-pair in $P$ have the same distance from $p$. Thus the number of marks on each occupied $p$-centered circle is positive and even.

If $|P|=6$, all six components of $C$ are these maximal copies. The full source triple has at most three connected components, each containing at most two components of $C$ [finite full-triple trace](finite_order_empty_opposite_active_forests.md#3-the-full-source-triple-is-a-finite-topological-forest-too). Each full component therefore contains exactly two. No maximal source copy can be outside $I$: it would equal an entire component of $A$, thus of $B$, whereas the full triple component containing it is wholly in one $B$ component and also contains a second disjoint maximal copy. Hence $e=0$, $RP=P$, and any noncentral mark has a rotation orbit of length $m\le6$. This excludes infinite order as well.

## 2. At most four marks

It remains to show impossibility for $|P|\le4$ and $m\ge8$ or $m=\infty$. None of the finitely occupied noncentral $R$-orbits can then be full. On each such orbit decompose the occupied indices into maximal consecutive runs. This works on a cyclic orbit of order $m$ as well as for an infinite orbit. Each run contributes exactly two points to $P\triangle RP$, its first and the first point after its last. Thus $e$ is the **total** number of runs.

If all marks have the same radius, the $2e$ points of the symmetric difference lie on the circle about $p$ with that radius and, by (2), also on the circle of the same radius about $h(p)$. These circles have distinct centers and at most two points in common. So $e=1$ and there is a single run of length $l=|P|\le4$. The chord between its two difference points spans $l$ rotation steps. Both are in $hP$, so that chord is congruent to a chord joining two distinct source marks within the run, of some gap $1\le d<l$. If the rotation angle of $R$ is $\alpha$, we obtain $\cos(l\alpha)=\cos(d\alpha)$. Thus, at finite order, $m$ divides $l-d$ or $l+d$, a positive integer at most seven; at infinite order both alternatives are impossible. This contradicts the working range.

If there are two distinct radii then $|P|=4$ with exactly two marks at each radius, by the fixed-point-free $g'$ pairing. Each radius has at least one run and $e\le N=2$, so each radius has exactly one two-point run. Here $e=N$ and the inclusion in (2) is equality:
\[
                                 hP=P\triangle RP .
\]
At an occupied radius $r$ the source pair spans one $R$ step; the two difference points on that same circle span two steps. The latter pair is a $g$-pair: one of the two original points was in $P_A$ and its $g$-mate is the other difference point, by (2) and invariance of the radius. Since $h$ conjugates $g'$ to $g$, the two source pairs are mapped bijectively to the two target pairs (possibly exchanging radii). Write $\theta$ for the angle of the two mirror axes, so the rotation angle is $\pm 2\theta$. The two chord lengths at any radius $r$ are $2r|\sin\theta|$ and $2r|\sin 2\theta|$, respectively. The product of the two output chord lengths equals that of the two input chord lengths, forcing $(2|\cos\theta|)^2=1$. The two circles are noncentral and the input chords are nonzero. Thus $R$ has order three, again contrary to $m\ge8$ or infinite order. There are no other radius distributions.

## 3. Removing the small crystallographic orders

The angle is nonzero modulo $\pi$, so $m\ne1$. Choose $p=0$ and $L$ the real axis. We have $h(0)=b\in\mathbb R\setminus\{0\}$ since $0\in L'$ and $hL'=L$. Write the linear part of $h$ as $\eta z$ or $\eta\bar z$. Because it carries the direction of $L'$ to that of $L$, $\eta=\pm e^{i\theta}$ or $\pm e^{-i\theta}$ depending on the orientation. For $m=2$ it is a fourth root of unity; for $m=3$ it is a third or sixth root of unity. Hence $g(z)=\bar z$ and $h$ preserve respectively the discrete square or triangular lattice $b\mathbb Z[i]$ or $b\mathbb Z[e^{i\pi/3}]$. Their translations cannot be dense in the plane. This removes $m=2,3$, finishing the reduction.

Neither the finite shape list nor an atomless invariant measure on an arbitrary frontier was assumed. The marks come from actual finite components derived specifically under $Q=\varnothing$. The remaining resonant configurations, the finite-nonempty-$Q$ mirror problem, and the unrestricted four-component question are not excluded by this argument.