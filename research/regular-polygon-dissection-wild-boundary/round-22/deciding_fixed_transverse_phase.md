# A halting decision for exact lift matching at a fixed irrational phase

**Classical algorithmic result.** At fixed actual algebraic motion and fixed algebraic transverse phase, the [lifted transverse automaton](lifted_transverse_matching_automaton.md) has a finite exact decision for whether every generic point orbit admits an actual physical point matching. It halts both for failure and for success; no uniform bound on the required length over motion/phase parameters is asserted. A yes answer is pointwise on a chosen orbit, not necessarily an equivariant assignment of a single state to all phases or an exact dissection.

## 1. Finite past resets forced by a minimal-cardinality image

After pairing the two parity layers, write \(R\) for the irrational rotation of the horizontal quotient circle. Use a single finite state set \(Q\) large enough for all the possible individual-lift subsets in reduced representatives. A step is a Boolean relation \(T_{s(r)}\subset Q\times Q\), determined by the symbol of \(r\) in its finite interval partition; choices of the intermediate parity state are kept as finite witnesses in the composed transition. Ineligible subsets are simply absent from that relation. A product of relations is interpreted from left to right. Ignore the countable orbits of the interval cuts; finite words realized on the remaining phases are realized on nonempty open cylinders.

For a generic phase \(r\), define
\[
  P_N(r)=Q T_{s(R^{-N}r)}\cdots T_{s(R^{-1}r)}.
\]
Fix \(N\), partition the circle by finitely many translates of its cuts for the steps from \(-N\) through \(0\), and on every resulting nonempty open cell calculate all needed products. The test is:

1. If \(P_N(r)\) or \(P_N(r)T_{s(r)}\) is empty on some cell, return **no**, with the actual forbidden word and its open cylinder.
2. If all are nonempty and
\[
                      P_N(Rr)=P_N(r)T_{s(r)}
\]
on every cell, return **yes**, with a finite step description of the stabilized past sets.
3. Otherwise increment \(N\).

When the equality holds, nonempty past sets ensure every finite orbit block has a consistent path: for any terminal viable state of the past set, recursively use the equality to choose a predecessor in the preceding set for each step. Compactness of the finite choices then gives a bi-infinite state sequence. So a positive stopping test is sound. A negative forbidden word blocks every generic orbit, by the open-cylinder/dense-rotation argument.

To prove termination in the absence of forbidden words, among all realized finite words \(w\) choose one minimizing the **positive integer** \(|Q T_w|\), say \(k\). Whenever \(uw\) is a realized left extension, \(Q T_{uw}\subset Q T_w\); by this global minimum their cardinalities are equal, so the sets coincide. Thus an occurrence of \(w\) erases all dependence on the earlier allowed left prefix, including if a further tail follows \(w\). The cylinder where \(w\) occurs contains an open arc. Irrational rotation is minimal on the circle, so finitely many translates of this open arc cover the circle. Applying that cover at a time at least \(|w|\) in the past shows that every generic phase has a whole occurrence of \(w\) in one common finite backward window. Once \(N\) is large enough, its past image is unchanged by any further past extension. The displayed equality holds then. The negative case terminates once the tested blocks include the finite forbidden word.

For fixed algebraic parameters, every endpoint comparison is exact in an algebraic real number field. One sorts and merges equal translated endpoints, tests one algebraic interior point per open cell, and does not introduce endpoint symbols that occur only on the omitted cut orbits. This is not a numerical phase sample. The proof actually uses effective exact comparisons of the finite translated endpoints, not specifically a degree bound on the number field. Failure persists under strict open-cell inequalities; success need not be uniform near a collision of cut endpoints or across changing transverse phases.

## 2. Genuinely viable states, and the selection limitation

Run the same procedure for future domains
\[
       F_N(r)=\operatorname{dom}\bigl(T_{s(r)}\cdots T_{s(R^{N-1}r)}\bigr),
\]
or transpose the relations and reverse time. After positive stabilization, \(V(r)=P(r)\cap F(r)\) is the exact set of states appearing in some full two-sided path rooted at \(r\). Membership in \(P\) gives a compatible infinite past by finite compactness, and membership in \(F\) gives an independent infinite future that can be joined at \(r\). The restricted relation from \(V(r)\) to \(V(Rr)\) is total in both directions: a future successor lies in \(F(Rr)\) and in \(P(Rr)=P(r)T_{s(r)}\); dually a past predecessor lies in both sets. Thus an initial viable state at a specified generic phase can be extended by finite piecewise predecessor and successor rules. At a paired parity step, a finite intermediate state realizing the composed edge can be chosen as well. The test only requires a rooted path per orbit; all such choices need not agree under re-rooting.

For contrast the constant relation exchanging two states has a valid two-sided path on each orbit, but no measurable equivariant single-state selector. It would satisfy \(u(Rr)=1-u(r)\), hence be invariant under the ergodic irrational rotation \(R^2\), forcing \(u\) constant almost everywhere, which violates the exchange. This is an abstract relation test, not a regular-host geometry. In the special reset case \(k=1\), \(P(r)\) is a singleton and does yield a finite piecewise equivariant selector of the paired state. Intermediate choices can then be made by their finite witnesses, still without any connected-interior implication. Without a reset or further geometry, no such selector is inferred.

The [standalone exact Python regression](rotation_relation_decision.py) implements the generic-cell test for \(\mathbb Q(\sqrt2)\) and exercises synchronization, a permutation-only yes instance, and finite forbidden blocks. It is not a solver or a negative claim for all the remaining regular hexagon–square motion parameters.
