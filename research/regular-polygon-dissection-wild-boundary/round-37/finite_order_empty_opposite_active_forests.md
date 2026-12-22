# Finite order and an empty opposite triple: exact active forests and nonlanding wall traces

**Result.** Normalize the actual motions to $1,g,h$. Suppose the source closed bad supports are $B,B,C$, the target triple of closed bad supports is empty, and $g$ has finite order $q$. There is a *specific saturated pair of finite embedded topological forests* carrying all bad-only dynamics except finite two-label cycles. Both tags' **full** (not just bad) triple contacts are finite embedded forests. Every nonlanding end of any good frontier line in either tag is an ordinary physical two-material end. These conclusions do not require all source labels to have exclusive rim, or every minority component to lie in the full-cycle part of $B$.

The effective forests are obtained from the given geometry. They impose no smoothness, finite length, or local connectedness on the complete material frontiers; their existence alone does not exclude all finite-order cases with empty opposite triple.

## 1. Exact finite active forests

By [the empty-opposite theorem](equal_majority_empty_opposite_forces_finite_order.md), $C$ is a finite compact embedded topological forest with no point components. The target pair-only sets
\[
             P_-=B\setminus gB,\quad P_0=B\cap gB,\quad P_+=gB\setminus B
\]
are mutually disjoint compact sets; $hC=P_-\sqcup P_+$. Put $I=\bigcap_{j=0}^{q-1}g^j B$ and $A=B\setminus I$. By the [finite-run argument](equal_majority_connected_triple_empty_opposite_impossible.md#1-all-source-minority-badness-lies-in-the-full-cyclic-part-of-the-majority), $I$ and $A$ are clopen in $B$. The finite run partition of $A$ expresses it as finitely many rigid images of clopen pieces of $hC$: start in $P_-$ and use the levels of the occupied $g$-run before its first exit into $P_+$. All such pieces are unions of whole components of the finite forest $hC$. Hence $A$ is a finite forest; nothing requires $I$ itself to be locally connected. The clopen conclusion uses the separated compact pair types, not a genericity assumption on point stabilizers.

Define
\[
       P=\bigcup_{j=0}^{q-1}g^j(C\cap I),\qquad
       Y_S=A\cup P,\qquad Y_T=A\cup gA\cup P.                         \tag{1}
\]
Here $C\cap I$ is a union of whole components of $C$, and $gP=P\subset I$. All the finitely many transported subtrees in $P$ lie in the same source frontier $F_1$ without a Jordan loop. Their finite union is a finite forest: two compact arcs in such a set have connected or empty intersection, and the finite list of intersection and branch endpoints subdivides all of them into finitely many edges. The union $A\cup gA\subset B\cup gB$ in $T$ has the same property, since the physical union of tagged bad supports cannot contain a Jordan loop (by [R16](../round-16/slit_contact_dynamics.md) its only possible loop would be the whole rim, which has an [exclusive point](../round-34/both_hosts_exclusive.md)). Thus both forests in (1) really are finite-edge embedded forests; they need not be polygonal or rectifiable.

The following table specifies their full restriction of the bad-only material graph:
\[
\begin{array}{c|ccc}
 &1&2&3\\ \hline
 S&Y_S&Y_S&C\\
 T&Y_S&gY_S&hC
\end{array}
\]
All entries refer to the physical coordinate sets in their respective tags. True motion carries each source entry **onto** its corresponding target entry. Every point of $Y_S$ has bad labels 1 and 2, with label 3 exactly on $C$. At each target site the two bad labels present are precisely those listed; any lone source excess is included since $hC\subset A\cup gA$. This proves saturation in both directions, not just reachability by a selected forward graph. Outside the two forests only the mutually corresponding $I\setminus P$ remains in either tag. Its sites have exactly labels 1 and 2, and its bad-only components contain at most $2q$ tagged positions, by the finite cyclic action of $g$. In particular every infinite *physical* bad-only component meets these explicit forests and is entirely contained in them. This statement does not turn infinite dynamics on a finite forest into a finite orbit.

There is also an exact finite-forest content identity. For each individual finite embedded forest $E$ put $W(E)$ equal to the class of $\big(\sum_{D\in\pi_0(E)}V_{1/n}(D)\big)_{n\ge1}$ in the real vector space of sequences modulo sequences tending to zero, using [directional persistence](directional_persistence_for_dendrite_gluings.md). A point has class zero. Subdivision or gluing an edge at a point is additive in this quotient by the uniform $2\pi/n$ error. Consequently on the finite arrangement in either fixed forest this is a rigid-invariant finitely additive edge content: subdivide at all branch and intersection endpoints. Every nondegenerate subtree has a representative bounded below by twice its positive diameter. The table and the constant two target guards now give
\[
                         2W(Y_T)=2W(Y_S)+W(C).                         \tag{2}
\]
In particular the target forest has a strict positive excess over the source in this sense. No countable additivity, invariant probability, global trace on arbitrary closed sets, or contradiction from this excess is asserted.

## 2. Removing nonlanding full-triple good walls without connected $K_S$

Every good end has eventually constant ordinary full-contact type along its maximal good-line parameter, by [the finite contact pieces on an individual arc](../round-34/finite_bad_components_exterior_return.md). A true-rim end lands. A full-triple target tail also lands because $K_T$ is a finite forest by [the genuine-triple dichotomy](../round-34/genuine_triple_bad_dichotomy.md). In the source a full-triple cofinal open line carried by good majority label 1 or 2 is impossible: on any nondegenerate full-triple subarc the other two labels are bad away from at most the slit marks; the equality of the entire two majority bad supports contradicts the carrying majority being good there. It remains to consider a cofinal full-triple source ray $\gamma$ good for 3 with a nondegenerate end limit. On its relative interior, both majority materials are bad: a second locally Jordan chart along the common arc is incompatible with disjoint open owners and the presence of all three. This is a local subarc argument, not a claim about the terminal points. Thus $\gamma\subset B$.

Since $B=I\sqcup A$ is a compact clopen split, the connected ray lies wholly in one part. No ray in the finite forest $A$ can be nonlanding: in a compact tree an injective ray cannot have two limit points, because a point separating two proposed limits would have to be crossed repeatedly. Hence $\gamma\subset I$. This is the point at which one can dispense with the former global $C\subset I$ deduction. All $g^j\gamma$ are carried in the bad frontiers of both majorities in both tags, for $0\le j<q$.

We recall the finite-trace argument to distinguish it from imposing bank regularity on an entire noncompact ray. In $T$ use the finitely many compact arc edges and isolated points of $K_T$; in both tags use the finite rim contact arcs/points in $F_1$; in $S$ use also the finitely many compact arc edges and points of $C\subset F_1$. Each catalog arc intersects a particular $g^j\gamma$ in a set whose parameter preimage is an interval or empty, by unique connecting subarcs in the applicable non-Jordan $F_1$. A cofinal interval in one compact embedded arc would force landing. Since the catalogs and phases are finite, discard one bounded prefix so that **every** phase misses the applicable catalogs. In particular both tags avoid the true rim, all target sites avoid any full triple, and source sites avoid three bad owners (though a source *good* third owner remains possible).

Take one short **compact** subarc of the remainder; do not apply a slit bound to the whole ray. Cut at the union of the finitely many pulled-back slit marks of [R16 §§2–3](../round-16/slit_contact_dynamics.md) across the $2q$ successive frames of the real alternating 1,2 cycle. At an ordinary starting parameter material 3 is good, fills one bank of the subarc and is absent on the other, which both majority owners share. At any later full-third slot the third owner is again good and gives such a vacancy. Between vacancies the two majority owners are the only ones present. Under the material motion the shared bank stays shared: an entering open owner that reaches the bank but does not fill it forces its only available partner to reach it too. On the other bank an absent incoming owner forces the outgoing majority to fill it and a full incoming owner forces the outgoing one to be absent. At the next vacancy the incoming owner has to be absent on that bank. Therefore the first subsequent vacancy occurs after an **odd** number of steps from the launch, as in the [doubled vacancy pairing](../round-35/finite_boundary_matching.md). It exists because after $2q$ steps the real authorized majority cycle has returned under the identity frame, but odd parity puts it in $T$, which was cleared of all full triples. This contradiction excludes the hypothesized nonlanding full-triple good-3 wall.

Every nonlanding end is consequently a physical bivalent good seam with a unique mate of another material in its tag; material congruence provides the other reversible matching. This says nothing about landing ends at a good-full-triple vertex.

## 3. The full source triple is a finite topological forest too

All of $C$ is in the full source triple $K_S$. The minority frontier intrinsic circle has only finitely many bad parameters, each a whole component of $C$ by the [isolated dendrite layer lemma](../round-34/dendroid_end_islands_and_coherent_hinges.md). Off them it has finitely many open good lines. On each, membership in the finitely many continuum components of $K_S$ is membership in their connected compact circle images because each good fiber is a singleton. Thus $K_S\setminus C$ is made from finitely many good intervals and points. Their endpoints inside the good coordinate are ordinary singletons; an interval that reaches an end of a maximal good line is a cofinal full-triple good-3 end, hence **lands** by §2. Closing these finitely many intervals adds only their physical endpoints. Together with the finite forest $C$ and finitely many remaining singleton points, their compact arc closures form a finite union inside the no-loop $F_3$. As in §1 this is a finite embedded forest.

In particular each nondegenerate $K_S$ component is now itself a finite tree, not merely a possible nonlocally connected carrier. The [two bad arms of a full triple dendrite](equal_majority_finite_opposite_packets.md#3-six-minority-dendrites-and-localization-of-any-infinite-majority-component-list) and the actual bridge between two minority components in one such tree give
\[
                  c(C)\le 2c(K_S)\le6,\qquad
                  1\le s\le 2c(K_S)\le6,
\]
where $s$ is the number of source minority **nonlanding** ends. Every rigid type of whole component of $C$ occurs with positive even multiplicity, by the paired endpoints of the non-full $g$-runs in $hC$. Thus $c(C)\in\{2,4,6\}$. No general finite-order contradiction is deduced here.