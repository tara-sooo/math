# Actual direct-motion stabilizers from the translation ideal

**Classical classification in several sublanes.** Normalize \(g(z)=uz\), \(h(z)=vz+t\), where \(u,v\) lie on the unit circle and are multiplicatively independent, \(t\ne0\). Use the actual group, not its closure. Put \(R=\mathbb Z[u^{\pm1},v^{\pm1}]\), \(I=(u-1)R\), and \(K=\operatorname{Frac}(R)\). For an integer \(j\), use the Laurent integer polynomial \(S_j(X)=(1-X^j)/(1-X)\) (including \(S_0=0\)).

## 1. Translation ideal and all affine cosets

The actual translation subgroup is exactly \(tI\). Indeed represent an abstract word over the formal Laurent ring: its offset is \(t A(U,V)\) and its multiplier \(U^m V^n\). A translation has \(m=n=0\) by multiplicative independence. Setting \(U=1\) specializes the word to a power \(h^n\), so \(A(1,V)=S_n(V)=0\), hence \(A\) is divisible by \(U-1\). Conversely the commutator \(ghg^{-1}h^{-1}\) translates by \(t(u-1)\); conjugating by group elements multiplies its vector by \(u^m v^n\); and finite sums give the whole ideal. The representative \(h^n g^m\) supplies the offset \(t S_n(v)\). Thus angular exponents \((m,n)\) have exactly the offsets \(t(S_n(v)+I)\).

For \(w=y/t\), the stabilizing exponents are exactly
\[
             (1-u^m v^n)w-S_n(v)\in I.                           \tag{1}
\]
The exponent map is injective on each stabilizer. Every point fixed by a nonidentity element belongs to \(tK\), since a translation cannot fix a point and for a nontrivial linear factor (1) expresses \(w\) as a quotient in \(K\).

On the set \(tR\), orbits are exactly the affine permutation orbits \(a\mapsto\bar v a+1\) on \(R/I\): \(g\) reduces to the identity, and equality modulo \(I\) is an actual translation. The stabilizer there is \(\mathbb Z\times L\), where \(L\le\mathbb Z\) is the integer period subgroup of this permutation at the residue. More generally, two candidates \(tw,tw'\in tK\) can be tested after a common nonzero clearing denominator \(d\in R\): on \(R/(dI)\), the two affine maps are multiplication by \(u\), and \(a\mapsto va+d\), starting from class \(dw\). Reachability of \(dw'\) is equivalent to actual group orbit equality.

## 2. Pair-pivot orbit and index tests

The three coincidence pivots of the original pairs, divided by \(t\), are
\[
                     0,\qquad \frac1{1-v},\qquad \frac1{u-v}.
\]
Two pivots with shared original map \(f_i\) are in the same actual orbit **iff** both differences of the corresponding linear multipliers relative to \(f_i\) are units in \(R\). To see this normalize the shared map to the identity, the first pivot to zero, and rescale by the nonzero offset of the other rotation. Then \(G0/t=S_n(v)+I\), and
\[
        (1-v)^{-1}-S_n(v)=v^n/(1-v).
\]
Membership in \(I\) is equivalent to \((u-1)(1-v)\) being a unit, equivalently both factors units. The normalized generators change the ring only by invertible monomial substitutions; the multiplier differences change by orientations/signs times units. When the two pivots coincide in orbit, an actual translation already connects them. In particular exactly two of the three differences being units merges their two corresponding pivots, and all three units merges the whole pivot list. No unit pairs means three separated pivots. This is a statement about actual orbits, not just dense closure.

Individual stabilizers can nevertheless have rank two at separated pivots. Formula (1), or renormalization at the third pivot, gives the exact tests
\[
\begin{array}{ll}
0:&S_n(v)\in(u-1)R,\\[1mm]
(1-v)^{-1}:&S_m(u)\in(v-1)R,\\[1mm]
(u-v)^{-1}:&S_{m+n}(u)\in(u-v)R .
\end{array}
\]
The other integer coordinate is unrestricted in each row. For the third row, normalize by \(g^{-1}\) and use generators \(g^{-1}h\) and \(g^{-1}\), whose exponent coordinates are \((n,-m-n)\); the identity \(S_{-j}(u^{-1})=-uS_j(u)\) removes the sign and unit. Thus the minimal positive successful scalar exponent is the index of that stabilizer in \(\mathbb Z^2\); if none exists, it is the cyclic primitive pair subgroup. Index 1 is equivalent to the corresponding principal ideal being the whole ring.

## 3. The one-transcendental, one-fixed case

Suppose \(v\) is transcendental over \(F=\mathbb Q(u)\), with \(u\) any nonroot of unity. Put \(S=\mathbb Z[u^{\pm1}]\), so \(R=S[v^{\pm1}]\). If a stabilizer has rank two, it contains \((m,0),(0,n)\) with \(m,n>0\). Equation (1) for the first implies \(w\in F[v^{\pm1}]\). For the second,
\[
                 (1-v^n)w-S_n(v)\in (u-1)S[v^{\pm1}].
\]
Compare Laurent coefficients. For indices \(j\ge0\) descend from the top using coefficient \(j+n\ge n\) (outside \(S_n\)'s support), and for \(j<0\) ascend from below using coefficient \(j\) (also outside that support). It follows that every coefficient of \(w\) lies in \((u-1)S\). Thus \(S_n\in(u-1)R\), requiring \(u-1\) to be a unit since \(S_n\) has unit coefficients.

Consequently if \(u-1\) is a nonunit, **all stabilizers are cyclic or trivial**. If it is a unit, rank-two stabilizers occur exactly at \(tR=G0\), and they have all exponent vectors \(\mathbb Z^2\); outside that orbit stabilizers are cyclic or trivial. The three pivots are always pairwise orbit-separated in this sublane: adding Laurent offsets and multiplying by a monomial preserves the finite nonzero pole set in the \(v\)-line, and the latter two pivots have distinct poles at \(1,u\), while the first has none. These two nonzero pivots have exactly the cyclic stabilizers \(\langle h\rangle\), \(\langle g^{-1}h\rangle\) (compare the pole in (1) at \(v=1,u\)).

If \(u\) is algebraic with primitive minimal polynomial \(p(X)\in\mathbb Z[X]\), then \(S/(u-1)S\cong\mathbb Z/(p(1))\); by Gauss's lemma the kernel of Laurent evaluation is generated by \(p\), and then reduce \(X\) to 1. Thus the unit criterion is \(p(1)=\pm1\). In particular for the unit-circle root of \(X^4-X^3-X^2-X+1\), \((u-1)(u^3-u-2)=1\). Its trace \(u+u^{-1}=(1-\sqrt{13})/2\) has a conjugate outside \([-2,2]\), so \(u\) is not a root of unity. This supplies exact rank-two stabilizers at one separated pivot when \(v\) is transcendental.

## 4. Both angles algebraic: no nontrivial cyclic stabilizers

If \(u,v\) are both algebraic, then \(R/J\) is finite for every nonzero principal ideal \(J\) in \(R\), even without integral units. Indeed its nonzero generator is algebraic; a primitive polynomial for it expresses a nonzero integer in \(J\). Modulo each prime dividing that integer, the four generators \(u,u^{-1},v,v^{-1}\) obey nonzero polynomial equations (primitive integer polynomials stay nonzero mod that prime). A nonzero \(\mathbb F_p\)-quotient is therefore generated by finitely many algebraic elements and is finite. Lifting prime powers by the finite consecutive quotients, and using CRT, proves finiteness. This handles denominators without assuming \(R\) itself finitely generated over \(\mathbb Z\).

For every \(w\in K\), choose \(d\ne0\) with \(dw\in R\). Reduce the affine \(\mathbb Z^2\) action on \(R/(dI)\) as in §1; the orbit is finite, so the stabilizer exponent subgroup has finite index in \(\mathbb Z^2\) (rank two). Outside \(tK\) stabilizers are trivial. There are no nontrivial cyclic stabilizers in this sublane. The same finite quotient computes all pivot orbit comparisons exactly.

As an explicit separated control take
\[
        u=(3+4i)/5=(2+i)/(2-i),\qquad
        v=(5+12i)/13=(3+2i)/(3-2i).
\]
Distinct Gaussian primes at norms 5 and 13 prove multiplicative independence. Writing \(W=4i\), their ring is \(\mathbb Z[1/65]\oplus W\mathbb Z[1/65]\): the real traces give \(1/5,1/13\), and \(5u-3=W\). All three multiplier differences are even in this ring and are nonunits. The pivot indices are \(2,2,4\). Indeed \(R/(u-1)\) is \(\mathbb Z/4\), \(W=2,v=-1\); \(R/(v-1)\) is \(\mathbb Z/16\), \(W=8,u=-1\). These follow by \(W^2=-16\) and respectively \(W=2,3W=8\), or by their rank-two integer matrices before inverting \(65\). Finally \(u-v=2(7-W)/65\), with \(7-W\) a unit because \((7-W)(7+W)=65\). Thus \(R/(u-v)=\mathbb F_2[W]/(W^2)\) with \(u=1+W\), and the first zero of \(S_j(u)\) is at \(j=4\). Every point of \(t\mathbb Q(i)\) has rank two despite the three actual pivot orbits being distinct. The alternative two-polynomial control with all three differences units gives the opposite orbit-merger behavior, not a different stabilizer rank in the algebraic lane.

## 5. A characteristic-zero specialization criterion for cyclicity

If there is a ring specialization \(R\to L\) to a characteristic-zero ring with identity carrying \(u,v\) both to 1, all point stabilizers are cyclic or trivial. For a putative rank-two stabilizer pick positive pure exponents \((m,0),(0,n)\). The first gives \(S_m(u)w\in R\) after dividing by \(u-1\) in the domain. Multiply the second by \(S_m(u)\) and specialize. The first product term vanishes, the second evaluates to \(-mn\), and the ideal on the right vanishes, a contradiction. Equivalently \(R/(u-1,v-1)R\) may be assumed of characteristic zero. This includes some algebraically dependent transcendental examples: write the two rotations as rational functions of a transcendental real tangent-half parameter, regular at parameter zero and both evaluating to 1 there. The common specialization needs only characteristic zero, not algebraic independence. A finite-characteristic specialization does not give a converse, as the one-transcendental nonunit examples show.

No claims about dissection existence follow from these orbit classifications alone.
